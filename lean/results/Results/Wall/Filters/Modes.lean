import Results.Wall.Fields
import Results.Wall.Locality

/-! Package A4: the anticommutation relations on vectors, "no electron in the modes", and locality
of the sandwiches `a*(u) M a(v)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.FiltersAux

open ContinuousLinearMap (adjoint)

/-! ### The anticommutation relations on vectors -/

/-- `a(v) a(u) = - a(u) a(v)`. -/
theorem ann_ann (u v : Orbital) {n : ℕ} (x : Sec (n + 2)) :
    (ann v : Sec (n + 1) →L[ℂ] Sec n) ((ann u : Sec (n + 2) →L[ℂ] Sec (n + 1)) x)
      = -(ann u : Sec (n + 1) →L[ℂ] Sec n) ((ann v : Sec (n + 2) →L[ℂ] Sec (n + 1)) x) :=
  DFunLike.congr_fun (two_anti u v n) x

/-- `a*(u) a*(v) = - a*(v) a*(u)`. -/
theorem cre_cre (u v : Orbital) {n : ℕ} (x : Sec n) :
    (cre u : Sec (n + 1) →L[ℂ] Sec (n + 2)) ((cre v : Sec n →L[ℂ] Sec (n + 1)) x)
      = -(cre v : Sec (n + 1) →L[ℂ] Sec (n + 2)) ((cre u : Sec n →L[ℂ] Sec (n + 1)) x) := by
  refine ext_inner_right ℂ fun y => ?_
  rw [inner_neg_left]
  unfold cre
  simp only [ContinuousLinearMap.adjoint_inner_left]
  rw [ann_ann u v y, inner_neg_right]

/-- `a(f) a*(g) = ⟨f, g⟩ - a*(g) a(f)`. -/
theorem ann_cre (f g : Orbital) {n : ℕ} (x : Sec (n + 1)) :
    (ann f : Sec (n + 2) →L[ℂ] Sec (n + 1)) ((cre g : Sec (n + 1) →L[ℂ] Sec (n + 2)) x)
      = (inner ℂ f g : ℂ) • x
        - (cre g : Sec n →L[ℂ] Sec (n + 1)) ((ann f : Sec (n + 1) →L[ℂ] Sec n) x) :=
  eq_sub_of_add_eq (DFunLike.congr_fun (car f g n) x)

/-- The relation on the empty sector. -/
theorem ann_cre_zero (f g : Orbital) (x : Sec 0) :
    (ann f : Sec 1 →L[ℂ] Sec 0) ((cre g : Sec 0 →L[ℂ] Sec 1) x) = (inner ℂ f g : ℂ) • x :=
  DFunLike.congr_fun (car_zero f g) x

/-- `y` has no electron in the mode `w`. -/
def Killed (w : Orbital) : (n : ℕ) → Sec n → Prop
  | 0, _ => True
  | n + 1, y => (ann w : Sec (n + 1) →L[ℂ] Sec n) y = 0

/-- `a(f) a*(g) y = ⟨f, g⟩ y` if `y` has no electron in the mode `f`. -/
theorem ann_cre_of_killed (f g : Orbital) {n : ℕ} {y : Sec n} (h : Killed f n y) :
    (ann f : Sec (n + 1) →L[ℂ] Sec n) ((cre g : Sec n →L[ℂ] Sec (n + 1)) y)
      = (inner ℂ f g : ℂ) • y := by
  cases n with
  | zero => exact ann_cre_zero f g y
  | succ m =>
    have h' : (ann f : Sec (m + 1) →L[ℂ] Sec m) y = 0 := h
    rw [ann_cre, h', map_zero, sub_zero]

/-- Two electrons created in modes and removed again. -/
theorem pair_contract (f f' g g' : Orbital) {n : ℕ} {y : Sec n} (hf : Killed f n y)
    (hg : Killed g n y) (hfg : (inner ℂ f g' : ℂ) = 0) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ((ann f : Sec (n + 2) →L[ℂ] Sec (n + 1))
        ((cre f' : Sec (n + 1) →L[ℂ] Sec (n + 2)) ((cre g' : Sec n →L[ℂ] Sec (n + 1)) y)))
      = ((inner ℂ f f' : ℂ) * inner ℂ g g') • y := by
  rw [ann_cre, ann_cre_of_killed f g' hf, hfg, zero_smul, map_zero, sub_zero, map_smul,
    ann_cre_of_killed g g' hg, smul_smul]

/-! ### The number of electrons in a mode -/

/-- `num w` applied to a vector. -/
theorem num_succ (w : Orbital) (n : ℕ) (x : Sec (n + 1)) :
    num w (n + 1) x = (cre w : Sec n →L[ℂ] Sec (n + 1)) ((ann w : Sec (n + 1) →L[ℂ] Sec n) x) :=
  rfl

/-- `a*(w) a(w)` is a projection for a unit vector `w`. -/
theorem isStarProjection_num {w : Orbital} (hw : (inner ℂ w w : ℂ) = 1) (n : ℕ) :
    IsStarProjection (num w n) := by
  cases n with
  | zero => exact IsStarProjection.zero _
  | succ m =>
    constructor
    · refine ContinuousLinearMap.ext fun x => ?_
      change num w (m + 1) (num w (m + 1) x) = num w (m + 1) x
      simp only [num_succ]
      have h : Killed w m ((ann w : Sec (m + 1) →L[ℂ] Sec m) x) := by
        cases m with
        | zero => trivial
        | succ k =>
          have h := ann_ann w w x
          have h2 := eq_neg_iff_add_eq_zero.1 h
          rw [← two_smul ℂ] at h2
          exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      rw [ann_cre_of_killed w w h, hw, one_smul]
    · change star (cre w ∘L (ann w : Sec (m + 1) →L[ℂ] Sec m)) = cre w ∘L ann w
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp]
      unfold cre
      rw [ContinuousLinearMap.adjoint_adjoint]

/-- Numbers of electrons in orthogonal modes commute. -/
theorem commute_num {v w : Orbital} (hvw : (inner ℂ v w : ℂ) = 0) (n : ℕ) :
    Commute (num v n) (num w n) := by
  have hwv : (inner ℂ w v : ℂ) = 0 := inner_eq_zero_symm.1 hvw
  cases n with
  | zero => exact Commute.refl _
  | succ m =>
    refine ContinuousLinearMap.ext fun x => ?_
    change num v (m + 1) (num w (m + 1) x) = num w (m + 1) (num v (m + 1) x)
    simp only [num_succ]
    cases m with
    | zero =>
      rw [ann_cre_zero v w, ann_cre_zero w v, hvw, hwv, zero_smul, zero_smul, map_zero,
        map_zero]
    | succ k =>
      rw [ann_cre v w, ann_cre w v, hvw, hwv]
      simp only [zero_smul, zero_sub, map_neg]
      rw [ann_ann v w x, map_neg, map_neg, cre_cre v w]

/-! ### No electron in any of the modes -/

/-- `empt` of a longer list. -/
theorem empt_cons (a : Orbital) (l : List Orbital) (n : ℕ) :
    empt (a :: l) n = (1 - num a n) * empt l n := by
  simp [empt]

/-- `num w` commutes with `empt l` if `w` is orthogonal to `l`. -/
theorem commute_num_empt {w : Orbital} {l : List Orbital} (h : ∀ b ∈ l, (inner ℂ w b : ℂ) = 0)
    (n : ℕ) : Commute (num w n) (empt l n) := by
  refine Commute.list_prod_right _ _ fun M hM => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hM
  exact (Commute.one_right _).sub_right (commute_num (h b hb) n)

/-- `empt l` is a projection for an orthonormal list. -/
theorem isStarProjection_empt {l : List Orbital} (h1 : ∀ w ∈ l, (inner ℂ w w : ℂ) = 1)
    (h0 : l.Pairwise fun a b => (inner ℂ a b : ℂ) = 0) (n : ℕ) : IsStarProjection (empt l n) := by
  induction l with
  | nil => exact IsStarProjection.one _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h0
    rw [empt_cons]
    refine (isStarProjection_num (h1 a (by simp)) n).one_sub.mul
      (ih (fun w hw => h1 w (by simp [hw])) hl) ?_
    exact (Commute.one_left _).sub_left (commute_num_empt ha n)

/-- No electron is in a mode of `l` after `empt l`. -/
theorem num_mul_empt {l : List Orbital} (h1 : ∀ w ∈ l, (inner ℂ w w : ℂ) = 1)
    (h0 : l.Pairwise fun a b => (inner ℂ a b : ℂ) = 0) {w : Orbital} (hw : w ∈ l) (n : ℕ) :
    num w n * empt l n = 0 := by
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h0
    rw [empt_cons, ← mul_assoc]
    rcases List.mem_cons.1 hw with rfl | hw'
    · rw [(isStarProjection_num (h1 w (by simp)) n).isIdempotentElem.mul_one_sub_self, zero_mul]
    · have hc : Commute (num w n) (1 - num a n) :=
        (Commute.one_right _).sub_right (commute_num (inner_eq_zero_symm.1 (ha w hw')) n)
      rw [hc.eq, mul_assoc, ih (fun v hv => h1 v (by simp [hv])) hl hw', mul_zero]

/-- `a(w)` vanishes on the range of `empt l`, `w` in `l`. -/
theorem killed_empt {l : List Orbital} (h1 : ∀ w ∈ l, (inner ℂ w w : ℂ) = 1)
    (h0 : l.Pairwise fun a b => (inner ℂ a b : ℂ) = 0) {w : Orbital} (hw : w ∈ l) {n : ℕ}
    (x : Sec n) : Killed w n (empt l n x) := by
  cases n with
  | zero => trivial
  | succ m =>
    set y := empt l (m + 1) x with hy
    have h : num w (m + 1) y = 0 := DFunLike.congr_fun (num_mul_empt h1 h0 hw (m + 1)) x
    rw [num_succ] at h
    have h2 : (inner ℂ ((ann w : Sec (m + 1) →L[ℂ] Sec m) y)
        ((ann w : Sec (m + 1) →L[ℂ] Sec m) y) : ℂ) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change (inner ℂ y ((cre w : Sec m →L[ℂ] Sec (m + 1))
        ((ann w : Sec (m + 1) →L[ℂ] Sec m) y)) : ℂ) = 0
      rw [h, inner_zero_right]
    exact inner_self_eq_zero.1 h2

/-- If no electron is in the modes of `l` after `M`, then `empt l` does not change `M`. -/
theorem empt_mul_eq {l : List Orbital} {n : ℕ} {M : Sec n →L[ℂ] Sec n}
    (h : ∀ w ∈ l, num w n * M = 0) : empt l n * M = M := by
  induction l with
  | nil => exact one_mul M
  | cons a l ih =>
    rw [empt_cons, mul_assoc, ih fun w hw => h w (by simp [hw]), sub_mul, one_mul,
      h a (by simp), sub_zero]

/-! ### Locality -/

/-- `a*(u) M a(v)`. -/
def sand (u v : Orbital) (M : Op) : Op
  | 0 => 0
  | n + 1 => cre u ∘L M n ∘L ann v

/-- Orbitals with disjoint supports are orthogonal. -/
theorem inner_of_suppIn {U : Set E3} {f u : Orbital} (hf : SuppIn Uᶜ f) (hu : SuppIn U u) :
    (inner ℂ f u : ℂ) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf, hu] with x h1 h2
  by_cases hx : x ∈ U
  · rw [h1 (fun h => h hx), Pi.zero_apply, inner_zero_left]
  · rw [h2 hx, Pi.zero_apply, inner_zero_right]

/-- `a*(u) M a(v)` is local if `M`, `u`, `v` are. -/
theorem localIn_sand {U : Set E3} {M : Op} (hM : LocalIn U M) {u v : Orbital} (hu : SuppIn U u)
    (hv : SuppIn U v) : LocalIn U (sand u v M) := by
  intro n f hf
  have hfu : (inner ℂ f u : ℂ) = 0 := inner_of_suppIn hf hu
  have hvf : (inner ℂ v f : ℂ) = 0 := inner_eq_zero_symm.1 (inner_of_suppIn hf hv)
  constructor
  · refine ContinuousLinearMap.ext fun x => ?_
    cases n with
    | zero =>
      change (ann f : Sec 1 →L[ℂ] Sec 0) ((cre u : Sec 0 →L[ℂ] Sec 1)
        (M 0 ((ann v : Sec 1 →L[ℂ] Sec 0) x))) = 0
      rw [ann_cre_zero, hfu, zero_smul]
    | succ m =>
      change (ann f : Sec (m + 2) →L[ℂ] Sec (m + 1)) ((cre u : Sec (m + 1) →L[ℂ] Sec (m + 2))
          (M (m + 1) ((ann v : Sec (m + 2) →L[ℂ] Sec (m + 1)) x)))
        = (cre u : Sec m →L[ℂ] Sec (m + 1)) (M m ((ann v : Sec (m + 1) →L[ℂ] Sec m)
          ((ann f : Sec (m + 2) →L[ℂ] Sec (m + 1)) x)))
      have e := DFunLike.congr_fun (hM m f hf).1 ((ann v : Sec (m + 2) →L[ℂ] Sec (m + 1)) x)
      simp only [ContinuousLinearMap.comp_apply] at e
      rw [ann_cre, hfu, zero_smul, zero_sub, e, ann_ann v f x, map_neg, map_neg, neg_neg]
  · refine ContinuousLinearMap.ext fun x => ?_
    cases n with
    | zero =>
      change (cre u : Sec 0 →L[ℂ] Sec 1) (M 0 ((ann v : Sec 1 →L[ℂ] Sec 0)
          ((cre f : Sec 0 →L[ℂ] Sec 1) x)))
        = (cre f : Sec 0 →L[ℂ] Sec 1) 0
      rw [ann_cre_zero, hvf, zero_smul, map_zero, map_zero, map_zero]
    | succ m =>
      change (cre u : Sec (m + 1) →L[ℂ] Sec (m + 2)) (M (m + 1)
          ((ann v : Sec (m + 2) →L[ℂ] Sec (m + 1))
            ((cre f : Sec (m + 1) →L[ℂ] Sec (m + 2)) x)))
        = (cre f : Sec (m + 1) →L[ℂ] Sec (m + 2)) ((cre u : Sec m →L[ℂ] Sec (m + 1))
          (M m ((ann v : Sec (m + 1) →L[ℂ] Sec m) x)))
      have e := DFunLike.congr_fun (hM m f hf).2 ((ann v : Sec (m + 1) →L[ℂ] Sec m) x)
      simp only [ContinuousLinearMap.comp_apply] at e
      rw [ann_cre, hvf, zero_smul, zero_sub, map_neg, map_neg, e, cre_cre u f]
      exact neg_neg _

/-- The zero operator is local. -/
theorem localIn_zero (U : Set E3) : LocalIn U (fun _ => 0) := by
  intro n f _
  simp

/-- Finite sums of local operators are local. -/
theorem localIn_sum {U : Set E3} {ι : Type*} (s : Finset ι) {M : ι → Op}
    (h : ∀ i ∈ s, LocalIn U (M i)) : LocalIn U (fun n => ∑ i ∈ s, M i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using localIn_zero U
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- `a*(w) a(w)` is local. -/
theorem localIn_num {U : Set E3} {w : Orbital} (hw : SuppIn U w) : LocalIn U (num w) := by
  have e : num w = sand w w (fun _ => 1) := by
    funext n
    cases n <;> rfl
  rw [e]
  exact localIn_sand (LocalIn.one U) hw hw

/-- `empt l` is local. -/
theorem localIn_empt {U : Set E3} {l : List Orbital} (h : ∀ w ∈ l, SuppIn U w) :
    LocalIn U (empt l) := by
  induction l with
  | nil => exact LocalIn.one U
  | cons a l ih =>
    have e : empt (a :: l) = fun n => (1 + (-1 : ℂ) • num a n) * empt l n := by
      funext n
      rw [empt_cons, neg_one_smul, ← sub_eq_add_neg]
    rw [e]
    exact ((LocalIn.one U).add ((localIn_num (h a (by simp))).smul (-1))).mul
      (ih fun w hw => h w (by simp [hw]))

/-! ### No electron in the window -/

/-- The indicator of "no electron in `U`" is bounded, measurable and symmetric. -/
theorem sym_out {U : Set E3} (hU : MeasurableSet U) (m : ℕ) :
    Loc.Sym ({x : Pos m | ∀ i, x i ∉ U}.indicator fun _ => (1 : ℂ)) 1 := by
  have hmeas : MeasurableSet {x : Pos m | ∀ i, x i ∉ U} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i hU).compl
  refine ⟨measurable_const.indicator hmeas, fun x => ?_, fun π x => ?_⟩
  · exact (norm_indicator_le_norm_self _ _).trans (by simp)
  · have e : (∀ i, (x ∘ π) i ∉ U) ↔ ∀ i, x i ∉ U :=
      ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
    by_cases hx : ∀ i, x i ∉ U
    · exact (Set.indicator_of_mem (s := {x : Pos m | ∀ i, x i ∉ U}) (e.2 hx) _).trans
        (Set.indicator_of_mem (s := {x : Pos m | ∀ i, x i ∉ U}) hx fun _ => (1 : ℂ)).symm
    · exact (Set.indicator_of_notMem (s := {x : Pos m | ∀ i, x i ∉ U}) (mt e.1 hx) _).trans
        (Set.indicator_of_notMem (s := {x : Pos m | ∀ i, x i ∉ U}) hx fun _ => (1 : ℂ)).symm

/-- `out U` is self-adjoint. -/
theorem isSelfAdjoint_out {U : Set E3} (hU : MeasurableSet U) (n : ℕ) :
    IsSelfAdjoint (out U n) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => ?_
  have e : (fun x : Pos n => conj ({x : Pos n | ∀ i, x i ∉ U}.indicator (fun _ => (1 : ℂ)) x))
      = {x : Pos n | ∀ i, x i ∉ U}.indicator fun _ => (1 : ℂ) := by
    funext x
    by_cases hx : x ∈ {x : Pos n | ∀ i, x i ∉ U}
    · simp only [Set.indicator_of_mem hx, map_one]
    · simp only [Set.indicator_of_notMem hx, map_zero]
  change (inner ℂ (mulOp _ a) b : ℂ) = inner ℂ a (mulOp _ b)
  rw [Loc.inner_mulOp (sym_out hU n), e]

/-- An orbital in `U` annihilates the vectors with no electron in `U`. -/
theorem ann_out {U : Set E3} (hU : MeasurableSet U) {w : Orbital} (hw : SuppIn U w) {m : ℕ}
    (a : Sec (m + 1)) : (ann w : Sec (m + 1) →L[ℂ] Sec m) (out U (m + 1) a) = 0 := by
  change (ann w : Sec (m + 1) →L[ℂ] Sec m) (mulOp _ a) = 0
  rw [(isFld_fld _).ann_eq w]
  refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
  filter_upwards [hw, Loc.fld_mulOp (sym_out hU (m + 1)) a σ] with x h1 h2
  rw [Pi.zero_apply]
  by_cases hx : x ∈ U
  · have h3 : fld (mulOp ({x : Pos (m + 1) | ∀ i, x i ∉ U}.indicator fun _ => (1 : ℂ)) a) x σ
        = 0 := by
      rw [h2]
      refine Loc.sec_ext fun s => ?_
      have h0 : ∀ᵐ y : Pos m, wf (0 : Sec m) s y = 0 := Lp.coeFn_zero _ _ _
      filter_upwards [h0, Loc.wf_mulOp ((sym_out hU (m + 1)).cons x) (fld a x σ) s] with y e0 e1
      rw [e1, e0, Set.indicator_of_notMem, zero_mul]
      intro h
      exact h 0 (by simpa using hx)
    rw [h3, smul_zero]
  · rw [h1 hx]
    simp

/-- No electron is in a mode of `U` after `out U`. -/
theorem num_mul_out {U : Set E3} (hU : MeasurableSet U) {w : Orbital} (hw : SuppIn U w) (n : ℕ) :
    num w n * out U n = 0 := by
  cases n with
  | zero => exact zero_mul _
  | succ m =>
    refine ContinuousLinearMap.ext fun a => ?_
    change num w (m + 1) (out U (m + 1) a) = 0
    rw [num_succ, ann_out hU hw, map_zero]

/-! ### Moved orbitals -/

/-- Moving orbitals preserves inner products. -/
theorem inner_shiftOrb (p : E3) (φ χ : Orbital) :
    (inner ℂ (shiftOrb p φ) (shiftOrb p χ) : ℂ) = inner ℂ φ χ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E3 => x - p)
    (measurePreserving_sub_right volume p)).inner_map_map φ χ

/-- A moved test function lies in the moved window. -/
theorem suppIn_shiftOrb {ρ : ℝ} (p : E3) {φ : Orbital} (h : SmoothIn (win ρ 0) φ) :
    SuppIn (win ρ p) (shiftOrb p φ) := by
  obtain ⟨φ', -, -, hs, he⟩ := h
  have hmp := measurePreserving_sub_right (volume : Measure E3) p
  have h1 : shiftOrb p φ =ᵐ[volume] φ ∘ fun x => x - p := Lp.coeFn_compMeasurePreserving _ hmp
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [h1, h2] with x e1 e2 hx
  rw [e1, e2]
  change φ' (x - p) = 0
  refine image_eq_zero_of_notMem_tsupport fun hm => hx ?_
  have h3 := hs hm
  rw [win, Metric.mem_ball, dist_zero_right] at h3
  rwa [win, Metric.mem_ball, dist_eq_norm]

end Results.Wall.FiltersAux
