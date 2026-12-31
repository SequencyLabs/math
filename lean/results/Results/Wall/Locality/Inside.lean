import Results.Wall.Fields

/-! Package A3: creation operators, and the vectors all of whose electrons are in `U`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.Loc

/-- `a*(f)` puts `f` in front of a determinant. -/
theorem cre_slater {n : ℕ} (f : Orbital) (φ : Fin n → Orbital) :
    cre f (slater φ) = slater (Fin.cons f φ) :=
  isAnn_ann f n φ

/-- A determinant is its first creation operator applied to the determinant of the others. -/
theorem slater_eq_cre {n : ℕ} (φ : Fin (n + 1) → Orbital) :
    slater φ = cre (φ 0) (slater (Fin.tail φ)) := by
  rw [cre_slater, Fin.cons_self_tail]

/-- Creation operators anticommute. -/
theorem cre_anti {n : ℕ} (u v : Orbital) (x : Sec n) : cre u (cre v x) = -cre v (cre u x) := by
  refine ext_inner_left ℂ fun y => ?_
  have e : ann v (ann u y) = -ann u (ann v y) := DFunLike.congr_fun (two_anti u v n) y
  simp only [cre, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  rw [e, inner_neg_left]

/-- `a*(f + g) = a*(f) + a*(g)`. -/
theorem cre_add {n : ℕ} (f g : Orbital) (x : Sec n) : cre (f + g) x = cre f x + cre g x := by
  have h := ann_add_smul 1 f g n
  rw [one_smul, map_one, one_smul] at h
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [map_add] at h'
  exact DFunLike.congr_fun h' x

/-- `a(f) a*(g) = ⟨f, g⟩ - a*(g) a(f)`. -/
theorem ann_cre {n : ℕ} (f g : Orbital) (x : Sec (n + 1)) :
    ann f (cre g x) = (inner ℂ f g : ℂ) • x - cre g (ann f x) := by
  have e := DFunLike.congr_fun (car f g n) x
  exact eq_sub_of_add_eq e

/-- The same on the vacuum sector. -/
theorem ann_cre_zero (f g : Orbital) (x : Sec 0) :
    ann f (cre g x) = (inner ℂ f g : ℂ) • x :=
  DFunLike.congr_fun (car_zero f g) x

/-- `a*(g)` is the adjoint of `a(g)`. -/
theorem inner_cre_right {n : ℕ} (g : Orbital) (x : Sec (n + 1)) (w : Sec n) :
    (inner ℂ x (cre g w) : ℂ) = inner ℂ (ann g x) w :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

/-- `a*(g)` is the adjoint of `a(g)`, other side. -/
theorem inner_cre_left {n : ℕ} (g : Orbital) (w : Sec n) (x : Sec (n + 1)) :
    (inner ℂ (cre g w) x : ℂ) = inner ℂ w (ann g x) :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Functions with disjoint supports are orthogonal. -/
theorem inner_eq_zero_of_supp {U : Set E3} {f g : Orbital} (hf : SuppIn Uᶜ f) (hg : SuppIn U g) :
    (inner ℂ f g : ℂ) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  by_cases hx : x ∈ U
  · rw [h1 (not_not.2 hx)]; simp
  · rw [h2 hx]; simp

/-- The same in the other order. -/
theorem inner_eq_zero_of_supp' {U : Set E3} {f g : Orbital} (hf : SuppIn U f)
    (hg : SuppIn Uᶜ g) : (inner ℂ f g : ℂ) = 0 :=
  inner_eq_zero_symm.1 (inner_eq_zero_of_supp hg hf)

/-- A function is the sum of a part in `U` and a part outside. -/
theorem exists_split {U : Set E3} (hU : MeasurableSet U) (f : Orbital) :
    ∃ g h : Orbital, SuppIn U g ∧ SuppIn Uᶜ h ∧ f = g + h := by
  have h1 := (Lp.memLp f).indicator hU.nullMeasurableSet
  have h2 := (Lp.memLp f).indicator hU.compl.nullMeasurableSet
  refine ⟨h1.toLp _, h2.toLp _, ?_, ?_, ?_⟩
  · filter_upwards [h1.coeFn_toLp] with x e hx
    rw [e, Set.indicator_of_notMem hx]
  · filter_upwards [h2.coeFn_toLp] with x e hx
    rw [e, Set.indicator_of_notMem hx]
  · refine Lp.ext ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, Lp.coeFn_add (h1.toLp _) (h2.toLp _)]
      with x e1 e2 e3
    rw [e3, Pi.add_apply, e1, e2, Set.indicator_self_add_compl_apply]

/-- All electrons of `ζ` are in `U`. -/
def Inside (U : Set E3) : (j : ℕ) → Sec j → Prop
  | 0, _ => True
  | _ + 1, ζ => ∀ g : Orbital, SuppIn Uᶜ g → ann g ζ = 0

/-- Creating an electron in `U` keeps all electrons in `U`. -/
theorem Inside.create {U : Set E3} {j : ℕ} {ζ : Sec j} (h : Inside U j ζ) {f : Orbital}
    (hf : SuppIn U f) : Inside U (j + 1) (Results.Wall.cre f ζ) := by
  intro g hg
  have h0 := inner_eq_zero_of_supp hg hf
  cases j with
  | zero => rw [ann_cre_zero, h0, zero_smul]
  | succ j => rw [ann_cre, h0, zero_smul, h g hg, map_zero, sub_zero]

/-- A determinant of functions in `U` has all its electrons in `U`. -/
theorem inside_slater {U : Set E3} : ∀ {j : ℕ} (χ : Fin j → Orbital), (∀ i, SuppIn U (χ i)) →
    Inside U j (slater χ)
  | 0, _, _ => trivial
  | j + 1, χ, h => by
    rw [slater_eq_cre]
    exact (inside_slater (Fin.tail χ) fun i => h i.succ).create (h 0)

/-- The span of the vectors with an electron outside `U`. -/
def outSpan (U : Set E3) (n : ℕ) : Submodule ℂ (Sec (n + 1)) :=
  Submodule.span ℂ {x | ∃ (g : Orbital) (w : Sec n), SuppIn Uᶜ g ∧ x = cre g w}

/-- Vectors with an electron outside stay such after a creation. -/
theorem cre_mem_outSpan {U : Set E3} {n : ℕ} (f : Orbital) {x : Sec (n + 1)}
    (hx : x ∈ outSpan U n) : cre f x ∈ outSpan U (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g, w, hg, rfl⟩ := h
    rw [cre_anti]
    exact (outSpan U (n + 1)).neg_mem (Submodule.subset_span ⟨g, _, hg, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- Changing the factors of a determinant outside `U` only adds vectors with an electron outside. -/
theorem slater_sub_mem {U : Set E3} (P : Orbital → Orbital)
    (hP : ∀ f, SuppIn Uᶜ (f - P f)) : ∀ (n : ℕ) (φ : Fin (n + 1) → Orbital),
      slater φ - slater (fun i => P (φ i)) ∈ outSpan U n := by
  intro n
  induction n with
  | zero =>
    intro φ
    have e : Fin.tail (fun i => P (φ i)) = Fin.tail φ := Subsingleton.elim _ _
    have h : cre (φ 0 - P (φ 0)) (slater (Fin.tail φ)) ∈ outSpan U 0 :=
      Submodule.subset_span ⟨_, _, hP _, rfl⟩
    have h2 := cre_add (φ 0 - P (φ 0)) (P (φ 0)) (slater (Fin.tail φ))
    rw [sub_add_cancel] at h2
    rw [slater_eq_cre φ, slater_eq_cre (fun i => P (φ i)), e, h2, add_sub_cancel_right]
    exact h
  | succ n ih =>
    intro φ
    have h : cre (φ 0 - P (φ 0)) (slater (Fin.tail φ)) ∈ outSpan U (n + 1) :=
      Submodule.subset_span ⟨_, _, hP _, rfl⟩
    have h' := cre_mem_outSpan (P (φ 0)) (ih (Fin.tail φ))
    have h2 := cre_add (φ 0 - P (φ 0)) (P (φ 0)) (slater (Fin.tail φ))
    rw [sub_add_cancel] at h2
    have e : slater φ - slater (fun i => P (φ i))
        = cre (φ 0 - P (φ 0)) (slater (Fin.tail φ))
          + cre (P (φ 0)) (slater (Fin.tail φ) - slater (fun i => P (Fin.tail φ i))) := by
      rw [slater_eq_cre φ, slater_eq_cre (fun i => P (φ i)), h2, map_sub, add_sub_assoc]
      rfl
    rw [e]
    exact add_mem h h'

/-- A continuous linear map that vanishes on all determinants vanishes. -/
theorem eq_zero_of_inner_slater {n : ℕ} {η : Sec n}
    (h : ∀ φ : Fin n → Orbital, (inner ℂ η (slater φ) : ℂ) = 0) : η = 0 := by
  have h1 : (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => slater φ)
      : Submodule ℂ (Sec n)).topologicalClosure ≤ LinearMap.ker (innerSL ℂ η).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (ContinuousLinearMap.isClosed_ker (innerSL ℂ η))
    rintro x ⟨φ, rfl⟩
    exact h φ
  rw [slater_dense] at h1
  exact inner_self_eq_zero.1 (h1 (Submodule.mem_top (x := η)))

/-- The determinants of functions in `U` span a dense subspace of the vectors inside `U`. -/
theorem Inside.clm_eq_zero {U : Set E3} (hU : MeasurableSet U) {j : ℕ} {ζ : Sec j}
    (hζ : Inside U j ζ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Sec j →L[ℂ] E)
    (hT : ∀ χ : Fin j → Orbital, (∀ i, SuppIn U (χ i)) → T (slater χ) = 0) : T ζ = 0 := by
  set S : Set (Sec j) := {x | ∃ χ : Fin j → Orbital, (∀ i, SuppIn U (χ i)) ∧ slater χ = x}
    with hS
  set W : Submodule ℂ (Sec j) := (Submodule.span ℂ S).topologicalClosure with hW
  have hWT : W ≤ LinearMap.ker T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (ContinuousLinearMap.isClosed_ker T)
    rintro x ⟨χ, hχ, rfl⟩
    exact hT χ hχ
  refine hWT (?_ : ζ ∈ W)
  have : CompleteSpace W :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)).completeSpace_coe
  have hmem : ∀ χ : Fin j → Orbital, (∀ i, SuppIn U (χ i)) → slater χ ∈ W := fun χ hχ =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ, hχ, rfl⟩)
  set η := ζ - W.starProjection ζ with hη
  have hperp : η ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal ζ
  have hin : Inside U j (W.starProjection ζ) := by
    have h1 : W.starProjection ζ ∈ W := Submodule.starProjection_apply_mem W ζ
    cases j with
    | zero => trivial
    | succ j =>
      intro g hg
      have h2 : W ≤ LinearMap.ker (ann g : Sec (j + 1) →L[ℂ] Sec j).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (ContinuousLinearMap.isClosed_ker _)
        rintro x ⟨χ, hχ, rfl⟩
        exact inside_slater χ hχ g hg
      exact h2 h1
  have h0 : η = 0 := by
    refine eq_zero_of_inner_slater fun φ => ?_
    cases j with
    | zero =>
      exact Submodule.inner_left_of_mem_orthogonal (hmem φ fun i => i.elim0) hperp
    | succ j =>
      have hηin : ∀ g : Orbital, SuppIn Uᶜ g → ann g η = 0 := fun g hg => by
        rw [hη, map_sub, hζ g hg, hin g hg, sub_zero]
      choose P Q hP hQ hPQ using fun f : Orbital => exists_split hU f
      have hPf : ∀ f, SuppIn Uᶜ (f - P f) := fun f => by
        have e : f - P f = Q f := sub_eq_iff_eq_add'.2 (hPQ f)
        rw [e]; exact hQ f
      have h1 : (inner ℂ η (slater φ - slater fun i => P (φ i)) : ℂ) = 0 := by
        have h2 : outSpan U j ≤ LinearMap.ker (innerSL ℂ η).toLinearMap := by
          refine Submodule.span_le.2 ?_
          rintro x ⟨g, w, hg, rfl⟩
          show (inner ℂ η (cre g w) : ℂ) = 0
          rw [inner_cre_right, hηin g hg, inner_zero_left]
        exact h2 (slater_sub_mem P hPf j φ)
      rw [inner_sub_right, sub_eq_zero] at h1
      rw [h1]
      exact Submodule.inner_left_of_mem_orthogonal (hmem _ fun i => hP _) hperp
  rw [hη, sub_eq_zero] at h0
  rw [h0]
  exact Submodule.starProjection_apply_mem W ζ

end Results.Wall.Loc
