import Results.Wall.Fields

/-! The modes of the tests: a smooth orthonormal basis of their span, and its copies at
separated sites. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate
open D69N (E3)

noncomputable section

namespace Results.Wall.ConjFieldAux

/-- Orbitals represented by smooth functions with compact support in `U` form a subspace. -/
def smoothSub (U : Set E3) : Submodule ℂ Orbital where
  carrier := {φ | SmoothIn U φ}
  zero_mem' :=
    ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp,
      Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro φ χ ⟨φ', h1, h2, h3, h4⟩ ⟨χ', k1, k2, k3, k4⟩
    refine ⟨φ' + χ', h1.add k1, h2.add k2, (tsupport_add _ _).trans (Set.union_subset h3 k3), ?_⟩
    exact (Lp.coeFn_add φ χ).trans (h4.add k4)
  smul_mem' := by
    rintro c φ ⟨φ', h1, h2, h3, h4⟩
    have hs : tsupport (fun x => c • φ' x) ⊆ tsupport φ' :=
      closure_mono (Function.support_const_smul_subset c φ')
    refine ⟨fun x => c • φ' x, h1.const_smul c, ?_, hs.trans h3, ?_⟩
    · exact HasCompactSupport.of_support_subset_isCompact h2
        ((subset_tsupport _).trans hs)
    · filter_upwards [Lp.coeFn_smul c φ, h4] with x hx hy
      rw [hx, Pi.smul_apply, hy]

/-- A finite family of orbitals that are smooth in `U` lies in the span of a smooth orthonormal
family in `U`. -/
theorem exists_smooth_basis (U : Set E3) {ι : Type*} [Finite ι] (v : ι → Orbital)
    (hv : ∀ i, SmoothIn U (v i)) :
    ∃ (q : ℕ) (e : Fin q → Orbital), Orthonormal ℂ e ∧ (∀ i, SmoothIn U (e i)) ∧
      ∀ i, v i ∈ Submodule.span ℂ (Set.range e) := by
  set V : Submodule ℂ Orbital := Submodule.span ℂ (Set.range v) with hV
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hVs : V ≤ smoothSub U := by
    rw [hV, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv i
  set b := stdOrthonormalBasis ℂ V with hb
  refine ⟨Module.finrank ℂ V, fun i => ((b i : V) : Orbital), ?_, fun i => hVs (b i).2, ?_⟩
  · exact b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  · intro i
    have hi : v i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have h := b.toBasis.sum_repr ⟨v i, hi⟩
    have h' := congrArg (V.subtype) h
    rw [map_sum] at h'
    rw [show v i = V.subtype ⟨v i, hi⟩ from rfl, ← h']
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    simp [b.coe_toBasis]

/-- A smooth orbital in `U` vanishes a.e. outside `U`. -/
theorem suppIn_of_smoothIn {U : Set E3} {φ : Orbital} (h : SmoothIn U φ) : SuppIn U φ := by
  obtain ⟨φ', _, _, h3, h4⟩ := h
  filter_upwards [h4] with x hx hxU
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport fun hc => hxU (h3 hc)

/-- Orbitals of windows around far apart points are orthogonal. -/
theorem inner_shift_far {ρ : ℝ} {p p' : E3} (hp : 20 * ρ ≤ ‖p - p'‖) {φ χ : Orbital}
    (hφ : SuppIn (win ρ 0) φ) (hχ : SuppIn (win ρ 0) χ) :
    inner ℂ (shiftOrb p φ) (shiftOrb p' χ) = (0 : ℂ) := by
  have h1 := (measurePreserving_sub_right volume p).quasiMeasurePreserving.ae hφ
  have h2 := (measurePreserving_sub_right volume p').quasiMeasurePreserving.ae hχ
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1, h2, shiftOrb_ae p φ, shiftOrb_ae p' χ] with x a b c d
  rw [Pi.zero_apply, c, d]
  by_cases hx : x - p ∈ win ρ 0
  · have hx' : x - p' ∉ win ρ 0 := by
      intro hx'
      rw [win, Metric.mem_ball, dist_zero_right] at hx hx'
      have : ‖p - p'‖ ≤ ‖x - p'‖ + ‖x - p‖ := by
        have e : p - p' = (x - p') - (x - p) := by abel
        rw [e]
        exact norm_sub_le _ _
      have := norm_nonneg (p - p')
      linarith
    rw [b hx', inner_zero_right]
  · rw [a hx, inner_zero_left]

/-- `shiftOrb p` as a linear map. -/
def shiftL (p : E3) : Orbital →ₗ[ℂ] Orbital :=
  Lp.compMeasurePreservingₗ ℂ (fun x => x - p) (measurePreserving_sub_right volume p)

/-- The values of `shiftL`. -/
theorem shiftL_apply (p : E3) (φ : Orbital) : shiftL p φ = shiftOrb p φ := rfl

/-- Moving preserves spans. -/
theorem shift_mem_span {q : ℕ} {e : Fin q → Orbital} (p : E3) {h : Orbital}
    (hh : h ∈ Submodule.span ℂ (Set.range e)) :
    shiftOrb p h ∈ Submodule.span ℂ (Set.range fun i => shiftOrb p (e i)) := by
  have := Submodule.apply_mem_span_image_of_mem_span (shiftL p) hh
  rwa [← Set.range_comp] at this

/-- What is orthogonal to all `v i` is orthogonal to their span. -/
theorem inner_span_zero {q : ℕ} {v : Fin q → Orbital} {g h : Orbital}
    (hg : ∀ i, inner ℂ g (v i) = (0 : ℂ)) (hh : h ∈ Submodule.span ℂ (Set.range v)) :
    inner ℂ g h = (0 : ℂ) := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- `f ↦ a(f)` as a conjugate-linear map. -/
def annL (n : ℕ) : Orbital →ₛₗ[starRingEnd ℂ] (Sec (n + 1) →L[ℂ] Sec n) where
  toFun f := ann f
  map_add' f g := by
    have h := ann_add_smul 1 f g n
    rwa [one_smul, map_one, one_smul] at h
  map_smul' c f := by
    have h0 : (ann (0 : Orbital) : Sec (n + 1) →L[ℂ] Sec n) = 0 := by
      have h := ann_add_smul 1 (0 : Orbital) 0 n
      rw [one_smul, add_zero, map_one, one_smul] at h
      exact left_eq_add.1 h
    have h := ann_add_smul c f 0 n
    rwa [add_zero, h0, add_zero] at h

/-- The values of `annL`. -/
theorem annL_apply (n : ℕ) (f : Orbital) : annL n f = ann f := rfl

/-- If the `a(v i)` kill the range of `P`, then so does `a(h)` for `h` in their span. -/
theorem ann_span_comp_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {q n : ℕ}
    {v : Fin q → Orbital} (P : G →L[ℂ] Sec (n + 1))
    (hv : ∀ i, (ann (v i) : Sec (n + 1) →L[ℂ] Sec n) ∘L P = 0) {h : Orbital}
    (hh : h ∈ Submodule.span ℂ (Set.range v)) : (ann h : Sec (n + 1) →L[ℂ] Sec n) ∘L P = 0 := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hv i
  | zero => rw [← annL_apply, map_zero, ContinuousLinearMap.zero_comp]
  | add x y _ _ hx hy =>
    rw [← annL_apply] at hx hy ⊢
    rw [map_add, ContinuousLinearMap.add_comp, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [← annL_apply] at hx ⊢
    rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, hx]
    refine ContinuousLinearMap.ext fun y => ?_
    rw [smul_apply, zero_apply]
    exact smul_zero _

end Results.Wall.ConjFieldAux
