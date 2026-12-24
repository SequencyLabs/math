/-
Positively homogeneous functions of degree one: Lipschitz bound and chain rule.
-/
module

public import Determinant.Grad.Chain
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Positively homogeneous functions

Let `E` be finite dimensional and let `Φ : E → F` satisfy `Φ(c x) = c Φ(x)` for `c ≥ 0`, and let `Φ`
be `C¹` at every point `x ≠ 0`.

1. `Φ` is Lipschitz (`exists_lipschitzWith_of_homogeneous`): the derivative is homogeneous of
   degree `0` and bounded on the unit sphere, and segments through `0` are treated by
   `|Φ(x)| ≤ K |x|`.
2. If `V` has the gradient `G`, then `Φ ∘ V` has the gradient `x ↦ DΦ(V(x)) G_j(x)` where
   `V(x) ≠ 0`, and `0` where `V(x) = 0` (`HasGrad.comp_homogeneous`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Φ : E → F}

/-! ## Lipschitz bound -/

/-- A homogeneous function is `0` at `0`. -/
theorem homogeneous_zero (hom : ∀ c : ℝ, 0 ≤ c → ∀ x, Φ (c • x) = c • Φ x) : Φ 0 = 0 := by
  simpa using hom 0 le_rfl 0

/-- The derivative of a homogeneous function is homogeneous of degree `0`. -/
theorem fderiv_homogeneous (hom : ∀ c : ℝ, 0 ≤ c → ∀ x, Φ (c • x) = c • Φ x) {c : ℝ} (hc : 0 < c)
    {x : E} (hx : DifferentiableAt ℝ Φ x) : fderiv ℝ Φ (c • x) = fderiv ℝ Φ x := by
  have h1 : Φ = fun y => c • Φ (c⁻¹ • y) := by
    ext y
    rw [← hom c hc.le, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ x) (c⁻¹ • c • x) := by
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hx.hasFDerivAt
  have h3 : HasFDerivAt (fun y => c • Φ (c⁻¹ • y))
      (c • (fderiv ℝ Φ x ∘L (c⁻¹ • ContinuousLinearMap.id ℝ E))) (c • x) :=
    (h2.comp (c • x) ((hasFDerivAt_id (c • x)).const_smul c⁻¹)).const_smul c
  rw [← h1] at h3
  rw [h3.fderiv]
  ext v
  simp [smul_smul, hc.ne']

/-- A bound on the unit sphere for the values of a homogeneous function. -/
theorem norm_le_of_homogeneous (hom : ∀ c : ℝ, 0 ≤ c → ∀ x, Φ (c • x) = c • Φ x) {M : ℝ}
    (hM : ∀ x ∈ Metric.sphere (0 : E) 1, ‖Φ x‖ ≤ M) (x : E) : ‖Φ x‖ ≤ M * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [homogeneous_zero hom]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : x = ‖x‖ • ‖x‖⁻¹ • x := by rw [smul_smul, mul_inv_cancel₀ hx'.ne', one_smul]
  have h2 : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hx'.ne']
  rw [h1, hom _ hx'.le, norm_smul, norm_norm, ← h1, mul_comm]
  gcongr
  exact hM _ h2

/-- **Homogeneous functions which are `C¹` away from `0` are Lipschitz.** -/
theorem exists_lipschitzWith_of_homogeneous [FiniteDimensional ℝ E]
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ x, Φ (c • x) = c • Φ x) (hd : ∀ x ≠ 0, ContDiffAt ℝ 1 Φ x) :
    ∃ K : ℝ≥0, LipschitzWith K Φ := by
  have hs (x : E) (hx : x ∈ Metric.sphere (0 : E) 1) : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hdiff (x : E) (hx : x ≠ 0) : DifferentiableAt ℝ Φ x := (hd x hx).differentiableAt one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (f := Φ)
    fun x hx => (hd x (hs x hx)).continuousAt.continuousWithinAt
  obtain ⟨M', hM'⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (f := fderiv ℝ Φ)
    fun x hx => ((hd x (hs x hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hK (x : E) (hx : x ≠ 0) : ‖fderiv ℝ Φ x‖ ≤ M' := by
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [← fderiv_homogeneous hom (inv_pos.2 hx') (hdiff x hx)]
    exact hM' _ (by simp [norm_smul, hx'.ne'])
  refine ⟨(max M M').toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  by_cases h0 : (0 : E) ∈ segment ℝ x y
  · have h1 := dist_add_dist_of_mem_segment h0
    rw [dist_zero_right, dist_zero_left] at h1
    rw [← h1, dist_eq_norm, mul_add]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_le_of_homogeneous hom hM x).trans ?_
      gcongr
      exact le_max_left _ _
    · refine (norm_le_of_homogeneous hom hM y).trans ?_
      gcongr
      exact le_max_left _ _
  · rw [dist_comm x y, dist_comm (Φ x), dist_eq_norm, dist_eq_norm]
    have hne (z : E) (hz : z ∈ segment ℝ x y) : z ≠ 0 := fun h => h0 (h ▸ hz)
    exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => hdiff z (hne z hz)) (fun z hz => (hK z (hne z hz)).trans (le_max_right _ _))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-! ## Chain rule -/

namespace HasGrad

variable {d : ℕ} {V : Rd d → E} {G : Fin d → Rd d → E}

/-- Chain rule for a Lipschitz function `Φ` with `Φ 0 = 0` which is differentiable at every point
`y ≠ 0`.  Almost everywhere on `{V = 0}` the formula gives `0`, since `G_j = 0` there. -/
theorem comp_of_differentiableAt (h : HasGrad V G) {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (h0 : Φ 0 = 0) (hd : ∀ y ≠ 0, DifferentiableAt ℝ Φ y) :
    HasGrad (fun x => Φ (V x)) fun j x => fderiv ℝ Φ (V x) (G j x) := by
  refine h.comp hΦ h0 fun j => ?_
  filter_upwards [h.ae_eq_zero j] with x hx
  by_cases hV : V x = 0
  · simpa [hx hV] using hasDerivAt_const (0 : ℝ) (Φ (V x))
  · have h1 : HasDerivAt (fun t : ℝ => V x + t • G j x) (G j x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (G j x)).const_add (V x)
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ (V x)) (V x + (0 : ℝ) • G j x) := by
      simpa using (hd _ hV).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- **Chain rule for homogeneous functions**, short form: `∂_j(Φ ∘ V) = DΦ(V) ∂_j V`.  Almost
everywhere on `{V = 0}` the right side is `0`, whatever `fderiv ℝ Φ 0` is, since `∂_j V = 0`
there. -/
theorem comp_homogeneous' [FiniteDimensional ℝ E] (h : HasGrad V G)
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ x, Φ (c • x) = c • Φ x) (hd : ∀ x ≠ 0, ContDiffAt ℝ 1 Φ x) :
    HasGrad (fun x => Φ (V x)) fun j x => fderiv ℝ Φ (V x) (G j x) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_homogeneous hom hd
  exact h.comp_of_differentiableAt hK (homogeneous_zero hom) fun y hy =>
    (hd y hy).differentiableAt one_ne_zero

open Classical in
/-- **Chain rule for homogeneous functions**: `Φ ∘ V` has the gradient `DΦ(V(x)) G_j(x)` where
`V(x) ≠ 0`, and `0` where `V(x) = 0`. -/
theorem comp_homogeneous [FiniteDimensional ℝ E] (h : HasGrad V G)
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ x, Φ (c • x) = c • Φ x) (hd : ∀ x ≠ 0, ContDiffAt ℝ 1 Φ x) :
    HasGrad (fun x => Φ (V x)) fun j x => if V x = 0 then 0 else fderiv ℝ Φ (V x) (G j x) := by
  refine (h.comp_homogeneous' hom hd).congr ae_eq_rfl fun j => ?_
  filter_upwards [h.ae_eq_zero j] with x hx
  split_ifs with hV
  · simp [hx hV]
  · rfl

end HasGrad

end Determinant
