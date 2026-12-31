import Results.Wall.Locality.Basic
import Results.Wall.Locality.Inside

/-! Package A3: operators in disjoint regions commute. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.Loc

/-- A local operator keeps the vectors inside `U`. -/
theorem Inside.map {U : Set E3} {M : Op} (h : LocalIn U M) {j : ℕ} {ζ : Sec j}
    (hζ : Inside U j ζ) : Inside U j (M j ζ) := by
  cases j with
  | zero => trivial
  | succ j =>
    intro g hg
    have e := DFunLike.congr_fun (h j g hg).1 ζ
    simp only [ContinuousLinearMap.comp_apply] at e
    rw [e, hζ g hg, map_zero]

/-- Annihilating an electron keeps the others inside `U`. -/
theorem Inside.annihilate {U : Set E3} {j : ℕ} {ζ : Sec (j + 1)} (hζ : Inside U (j + 1) ζ)
    (f : Orbital) : Inside U j (ann f ζ) := by
  cases j with
  | zero => trivial
  | succ j =>
    intro g hg
    have e : ann g (ann f ζ) = -ann f (ann g ζ) := DFunLike.congr_fun (two_anti f g j) ζ
    rw [e, hζ g hg, map_zero, neg_zero]

/-- The creation operators of a list of modes, applied from degree `j` to degree `n`. -/
def raise : (l : List Orbital) → (j n : ℕ) → Sec j →L[ℂ] Sec n
  | [], j, n => if h : j = n then h ▸ ContinuousLinearMap.id ℂ (Sec j) else 0
  | _ :: _, _, 0 => 0
  | g :: l, j, n + 1 => cre g ∘L raise l j n

theorem raise_nil (j : ℕ) (ζ : Sec j) : raise [] j j ζ = ζ := by
  simp [raise]

theorem raise_nil_ne {j n : ℕ} (h : j ≠ n) (ζ : Sec j) : raise [] j n ζ = 0 := by
  simp [raise, h]

theorem raise_cons_zero (g : Orbital) (l : List Orbital) (j : ℕ) (ζ : Sec j) :
    raise (g :: l) j 0 ζ = 0 := by
  simp [raise]

theorem raise_cons (g : Orbital) (l : List Orbital) (j n : ℕ) (ζ : Sec j) :
    raise (g :: l) j (n + 1) ζ = cre g (raise l j n ζ) := by
  simp [raise]

/-- Only the right degree gives something. -/
theorem raise_eq_zero : ∀ (l : List Orbital) (j n : ℕ), n ≠ j + l.length → ∀ ζ : Sec j,
    raise l j n ζ = 0
  | [], j, n, h, ζ => raise_nil_ne (fun e => h (by simp [e])) ζ
  | g :: l, j, 0, _, ζ => raise_cons_zero g l j ζ
  | g :: l, j, n + 1, h, ζ => by
    rw [raise_cons, raise_eq_zero l j n (fun e => h (by rw [e, List.length_cons, add_assoc])) ζ,
      map_zero]

/-- A local operator passes through creations outside its region. -/
theorem raise_comm {U : Set E3} {M : Op} (h : LocalIn U M) :
    ∀ (l : List Orbital), (∀ g ∈ l, SuppIn Uᶜ g) → ∀ (j n : ℕ) (ζ : Sec j),
      M n (raise l j n ζ) = raise l j n (M j ζ)
  | [], _, j, n, ζ => by
    by_cases e : j = n
    · subst e; rw [raise_nil, raise_nil]
    · rw [raise_nil_ne e, raise_nil_ne e, map_zero]
  | g :: l, _, j, 0, ζ => by rw [raise_cons_zero, raise_cons_zero, map_zero]
  | g :: l, hl, j, n + 1, ζ => by
    have e := DFunLike.congr_fun (h n g (hl g List.mem_cons_self)).2 (raise l j n ζ)
    simp only [ContinuousLinearMap.comp_apply] at e
    rw [raise_cons, raise_cons, e,
      raise_comm h l (fun g hg => hl g (List.mem_cons_of_mem _ hg)) j n ζ]

/-- Annihilation of a mode orthogonal to the list passes through it. -/
theorem ann_raise (f : Orbital) : ∀ (l : List Orbital), (∀ g ∈ l, (inner ℂ f g : ℂ) = 0) →
    ∀ (j n : ℕ) (ζ : Sec (j + 1)),
      ann f (raise l (j + 1) (n + 1) ζ) = (-1 : ℂ) ^ l.length • raise l j n (ann f ζ)
  | [], _, j, n, ζ => by
    by_cases e : j = n
    · subst e; rw [raise_nil, raise_nil, List.length_nil, pow_zero, one_smul]
    · rw [raise_nil_ne (fun k => e (Nat.add_right_cancel k)), raise_nil_ne e, map_zero, smul_zero]
  | g :: l, _, j, 0, ζ => by
    rw [raise_cons, raise_eq_zero l (j + 1) 0 (by omega), raise_cons_zero, map_zero, map_zero,
      smul_zero]
  | g :: l, hl, j, n + 1, ζ => by
    rw [raise_cons, raise_cons, ann_cre, hl g List.mem_cons_self, zero_smul, zero_sub,
      ann_raise f l (fun g hg => hl g (List.mem_cons_of_mem _ hg)) j n ζ, map_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

/-- Annihilation of a mode orthogonal to the list, applied to the list on the vacuum. -/
theorem ann_raise_zero (f : Orbital) : ∀ (l : List Orbital), (∀ g ∈ l, (inner ℂ f g : ℂ) = 0) →
    ∀ (n : ℕ) (ζ : Sec 0), ann f (raise l 0 (n + 1) ζ) = 0
  | [], _, n, ζ => by rw [raise_nil_ne (by omega), map_zero]
  | g :: l, hl, 0, ζ => by
    rw [raise_cons, ann_cre_zero, hl g List.mem_cons_self, zero_smul]
  | g :: l, hl, n + 1, ζ => by
    rw [raise_cons, ann_cre, hl g List.mem_cons_self, zero_smul, zero_sub,
      ann_raise_zero f l (fun g hg => hl g (List.mem_cons_of_mem _ hg)) n ζ, map_zero, neg_zero]

/-- A creation inside can be moved to the front. -/
theorem raise_cre (f : Orbital) : ∀ (l : List Orbital) (j n : ℕ) (ζ : Sec j),
    raise l (j + 1) (n + 1) (cre f ζ) = (-1 : ℂ) ^ l.length • cre f (raise l j n ζ)
  | [], j, n, ζ => by
    by_cases e : j = n
    · subst e; rw [raise_nil, raise_nil, List.length_nil, pow_zero, one_smul]
    · rw [raise_nil_ne (fun k => e (Nat.add_right_cancel k)), raise_nil_ne e, map_zero, smul_zero]
  | g :: l, j, 0, ζ => by
    rw [raise_cons, raise_eq_zero l (j + 1) 0 (by omega), raise_cons_zero, map_zero, map_zero,
      smul_zero]
  | g :: l, j, n + 1, ζ => by
    rw [raise_cons, raise_cons, raise_cre f l j n ζ, map_smul, cre_anti g f,
      List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- The vacuum. -/
def vac : Sec 0 := slater fun i => i.elim0

theorem inner_vac : (inner ℂ vac vac : ℂ) = 1 := by
  rw [vac, inner_slater, Matrix.det_fin_zero]

/-- The sector without electrons is spanned by the vacuum. -/
theorem eq_smul_vac (ζ : Sec 0) : ζ = (inner ℂ vac ζ : ℂ) • vac := by
  refine sub_eq_zero.1 (eq_zero_of_inner_slater fun φ => ?_)
  have e : slater φ = vac := congrArg slater (Subsingleton.elim _ _)
  rw [e, inner_sub_left, inner_smul_left, inner_vac, mul_one, inner_conj_symm, sub_self]

/-- The pairing of two vectors of possibly different degrees. -/
def pr (j' j : ℕ) (ζ' : Sec j') : Sec j →L[ℂ] ℂ :=
  if h : j' = j then innerSL ℂ (h ▸ ζ' : Sec j) else 0

theorem pr_self (j : ℕ) (ζ' ζ : Sec j) : pr j j ζ' ζ = inner ℂ ζ' ζ := by
  simp [pr]

theorem pr_ne {j' j : ℕ} (h : j' ≠ j) (ζ' : Sec j') (ζ : Sec j) : pr j' j ζ' ζ = 0 := by
  simp [pr, h]

/-- Taking one electron from each side of the pairing. -/
theorem pr_ann (i j : ℕ) (f : Orbital) (ζ' : Sec (i + 1)) (η : Sec j) :
    pr i j (ann f ζ') η = pr (i + 1) (j + 1) ζ' (cre f η) := by
  by_cases h : i = j
  · subst h
    rw [pr_self, pr_self, inner_cre_right]
  · rw [pr_ne h, pr_ne (fun k => h (Nat.add_right_cancel k))]

/-- **The key identity.**  Between vectors with their electrons in `U`, dressed with modes outside
`U`, an operator local in a region disjoint from `U` sees only the modes outside. -/
theorem inner_raise {U U' : Set E3} (hU : MeasurableSet U) (hd : Disjoint U U') {N : Op}
    (hN : LocalIn U' N) (l l' : List Orbital) (hl : ∀ g ∈ l, SuppIn Uᶜ g)
    (hl' : ∀ g ∈ l', SuppIn Uᶜ g) : ∀ (j j' n : ℕ), n = j + l.length →
      ∀ (ζ : Sec j) (ζ' : Sec j'), Inside U j ζ → Inside U j' ζ' →
        (inner ℂ (raise l' j' n ζ') (N n (raise l j n ζ)) : ℂ)
          = inner ℂ (raise l' 0 l.length vac) (N l.length (raise l 0 l.length vac))
            * pr j' j ζ' ζ := by
  set c : ℂ := inner ℂ (raise l' 0 l.length vac) (N l.length (raise l 0 l.length vac)) with hc
  have hdisj : ∀ f : Orbital, SuppIn U f → SuppIn U'ᶜ f := fun f hf => by
    filter_upwards [hf] with x hx hxU
    exact hx fun k => Set.disjoint_left.1 hd k (not_not.1 hxU)
  have hperp : ∀ (f : Orbital), SuppIn U f → ∀ (k : List Orbital), (∀ g ∈ k, SuppIn Uᶜ g) →
      ∀ g ∈ k, (inner ℂ f g : ℂ) = 0 := fun f hf k hk g hg => inner_eq_zero_of_supp' hf (hk g hg)
  intro j
  induction j with
  | zero =>
    intro j' n hn ζ ζ' _ hζ'
    rw [zero_add] at hn
    subst hn
    have hz := eq_smul_vac ζ
    cases j' with
    | zero =>
      have hz' := eq_smul_vac ζ'
      rw [pr_self]
      conv_lhs => rw [hz, hz']
      conv_rhs => rw [hz, hz']
      simp only [map_smul, inner_smul_left, inner_smul_right, inner_vac, ← hc]
      ring
    | succ i =>
      rw [pr_ne (Nat.succ_ne_zero i), mul_zero]
      have key : ∀ k : ℕ, ((innerSL ℂ (N k (raise l 0 k ζ))) ∘L raise l' (i + 1) k) ζ' = 0 := by
        intro k
        refine hζ'.clm_eq_zero hU _ fun χ hχ => ?_
        show (inner ℂ (N k (raise l 0 k ζ)) (raise l' (i + 1) k (slater χ)) : ℂ) = 0
        cases k with
        | zero => rw [raise_eq_zero l' (i + 1) 0 (by omega), inner_zero_right]
        | succ m =>
          have e : ann (χ 0) (N (m + 1) (raise l 0 (m + 1) ζ)) = 0 := by
            have e1 := DFunLike.congr_fun (hN m (χ 0) (hdisj _ (hχ 0))).1 (raise l 0 (m + 1) ζ)
            simp only [ContinuousLinearMap.comp_apply] at e1
            rw [e1, ann_raise_zero (χ 0) l (hperp _ (hχ 0) l hl), map_zero]
          rw [slater_eq_cre χ, raise_cre, inner_smul_right, inner_cre_right, e,
            inner_zero_left, mul_zero]
      have key' : (inner ℂ (N l.length (raise l 0 l.length ζ)) (raise l' (i + 1) l.length ζ') : ℂ)
          = 0 := key l.length
      exact inner_eq_zero_symm.1 key'
  | succ j ih =>
    intro j' n hn ζ ζ' hζ hζ'
    obtain ⟨m, rfl, hm⟩ : ∃ m, n = m + 1 ∧ m = j + l.length :=
      ⟨j + l.length, by omega, rfl⟩
    set x := raise l' j' (m + 1) ζ' with hx
    have key : ((innerSL ℂ x) ∘L N (m + 1) ∘L raise l (j + 1) (m + 1) - c • pr j' (j + 1) ζ') ζ
        = 0 := by
      refine hζ.clm_eq_zero hU _ fun χ hχ => ?_
      show (inner ℂ x (N (m + 1) (raise l (j + 1) (m + 1) (slater χ))) : ℂ)
          - c * pr j' (j + 1) ζ' (slater χ) = 0
      rw [sub_eq_zero, slater_eq_cre χ]
      set f := χ 0 with hf
      set η := slater (Fin.tail χ) with hη
      have hfU : SuppIn U f := hχ 0
      have hηin : Inside U j η := inside_slater _ fun i => hχ i.succ
      have e1 : N (m + 1) (cre f (raise l j m η)) = cre f (N m (raise l j m η)) :=
        DFunLike.congr_fun (hN m f (hdisj _ hfU)).2 (raise l j m η)
      rw [raise_cre, map_smul, e1, inner_smul_right, inner_cre_right]
      cases j' with
      | zero =>
        rw [hx, ann_raise_zero f l' (hperp f hfU l' hl'), inner_zero_left, mul_zero,
          pr_ne (by omega), mul_zero]
      | succ i =>
        rw [hx, ann_raise f l' (hperp f hfU l' hl'), inner_smul_left,
          ih i m hm η (ann f ζ') hηin (hζ'.annihilate f), pr_ann, map_pow, map_neg, map_one]
        by_cases h0 : c = 0
        · simp [h0]
        have hlen : l'.length = l.length := by
          by_contra h
          refine h0 ?_
          rw [hc, raise_eq_zero l' 0 l.length (by omega), inner_zero_left]
        have hs : (-1 : ℂ) ^ l.length * (-1) ^ l.length = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        rw [hlen, ← mul_assoc, hs, one_mul]
    exact sub_eq_zero.1 key

/-- The vectors with electrons in `U`, dressed with modes outside `U`. -/
def dressed (U : Set E3) (n : ℕ) : Set (Sec n) :=
  {x | ∃ (l : List Orbital) (j : ℕ) (ζ : Sec j), (∀ g ∈ l, SuppIn Uᶜ g) ∧ Inside U j ζ ∧
    n = j + l.length ∧ x = raise l j n ζ}

/-- Every creation operator keeps the span of the dressed vectors. -/
theorem cre_mem_dressed {U : Set E3} (hU : MeasurableSet U) {n : ℕ} (f : Orbital) {x : Sec n}
    (hx : x ∈ Submodule.span ℂ (dressed U n)) :
    cre f x ∈ Submodule.span ℂ (dressed U (n + 1)) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l, j, ζ, hl, hζ, hn, rfl⟩ := h
    obtain ⟨fi, fo, hi, ho, rfl⟩ := exists_split hU f
    rw [cre_add]
    refine add_mem ?_ ?_
    · have hs : (-1 : ℂ) ^ l.length * (-1) ^ l.length = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have e : cre fi (raise l j n ζ)
          = (-1 : ℂ) ^ l.length • raise l (j + 1) (n + 1) (cre fi ζ) := by
        rw [raise_cre, smul_smul, hs, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨l, j + 1, _, hl, hζ.create hi, by omega, rfl⟩)
    · refine Submodule.subset_span ⟨fo :: l, j, ζ, ?_, hζ, by simp [hn, add_assoc], ?_⟩
      · exact List.forall_mem_cons.2 ⟨ho, hl⟩
      · rw [raise_cons]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem slater_mem_dressed {U : Set E3} (hU : MeasurableSet U) :
    ∀ {n : ℕ} (φ : Fin n → Orbital), slater φ ∈ Submodule.span ℂ (dressed U n)
  | 0, φ => by
    have e : slater φ = vac := congrArg slater (Subsingleton.elim _ _)
    rw [e]
    exact Submodule.subset_span
      ⟨[], 0, vac, fun _ h => absurd h List.not_mem_nil, trivial, rfl, (raise_nil 0 vac).symm⟩
  | n + 1, φ => by
    rw [slater_eq_cre]
    exact cre_mem_dressed hU _ (slater_mem_dressed hU (Fin.tail φ))

/-- A vector orthogonal to all dressed vectors vanishes. -/
theorem eq_zero_of_inner_dressed {U : Set E3} (hU : MeasurableSet U) {n : ℕ} {z : Sec n}
    (h : ∀ x ∈ dressed U n, (inner ℂ z x : ℂ) = 0) : z = 0 := by
  refine eq_zero_of_inner_slater fun φ => ?_
  have h1 : Submodule.span ℂ (dressed U n) ≤ LinearMap.ker (innerSL ℂ z).toLinearMap :=
    Submodule.span_le.2 h
  exact h1 (slater_mem_dressed hU φ)

end Results.Wall.Loc

namespace Results.Wall

open Loc

/-- Operators in disjoint regions commute. -/
theorem LocalIn.commute {U U' : Set E3} (hU : MeasurableSet U) (_hU' : MeasurableSet U')
    (hd : Disjoint U U') {M M' : Op} (h : LocalIn U M) (h' : LocalIn U' M') (n : ℕ) :
    Commute (M n) (M' n) := by
  have key : ∀ y ∈ dressed U n, M n (M' n y) - M' n (M n y) = 0 := by
    rintro y ⟨l, j, ζ, hl, hζ, hn, rfl⟩
    refine eq_zero_of_inner_dressed hU fun x hx => ?_
    obtain ⟨l', j', ζ', hl', hζ', _, rfl⟩ := hx
    refine inner_eq_zero_symm.1 ?_
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left (M n),
      raise_comm h.adj l' hl' j' n ζ',
      inner_raise hU hd h' l l' hl hl' j j' n hn ζ _ hζ (hζ'.map h.adj),
      raise_comm h l hl j n ζ,
      inner_raise hU hd h' l l' hl hl' j j' n hn _ ζ' (hζ.map h) hζ', sub_eq_zero]
    congr 1
    by_cases e : j' = j
    · subst e
      rw [pr_self, pr_self, ContinuousLinearMap.adjoint_inner_left]
    · rw [pr_ne e, pr_ne e]
  have h1 : M n ∘L M' n - M' n ∘L M n = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    have h2 : Submodule.span ℂ (dressed U n)
        ≤ LinearMap.ker (M n ∘L M' n - M' n ∘L M n).toLinearMap := Submodule.span_le.2 key
    have h3 : (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => slater φ)
        : Submodule ℂ (Sec n)).topologicalClosure
        ≤ LinearMap.ker (M n ∘L M' n - M' n ∘L M n).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (ContinuousLinearMap.isClosed_ker (M n ∘L M' n - M' n ∘L M n))
      rintro x ⟨φ, rfl⟩
      exact h2 (slater_mem_dressed hU φ)
    rw [slater_dense] at h3
    exact h3 (Submodule.mem_top (x := z))
  exact sub_eq_zero.1 h1

end Results.Wall
