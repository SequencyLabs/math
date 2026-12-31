import Results.Wall.Locality

/-! Package A33: `y ↦ y + t w(y) e` is a motion for `|t| ≤ 1/2`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Molecule)

noncomputable section

namespace Results.Wall.MovedAux

/-- `push w e t` is a motion for small `t`. -/
theorem push_motion' {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} (h : IsPush U mol w e)
    {t : ℝ} (ht : |t| ≤ 1 / 2) : IsMotion U (push w e t) := by
  have hd : Differentiable ℝ w := h.smooth.differentiable (by simp)
  have hw : ∀ x, ‖fderiv ℝ w x‖ ≤ 1 := fun x => by
    have := h.small 1 (by norm_num) x
    rwa [norm_iteratedFDeriv_one] at this
  have hlip : ∀ x y, ‖w x - w y‖ ≤ 1 * ‖x - y‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun z _ => hd z)
      (fun z _ => hw z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  have hk : ∀ x y, ‖(t * w x) • e - (t * w y) • e‖ ≤ 1 / 2 * ‖x - y‖ := fun x y => by
    rw [← sub_smul, ← mul_sub, norm_smul, norm_mul, h.unit, mul_one, Real.norm_eq_abs]
    have := hlip x y
    rw [one_mul] at this
    exact mul_le_mul ht this (norm_nonneg _) (by norm_num)
  have hsm : ContDiff ℝ ∞ (push w e t) :=
    contDiff_id.add ((contDiff_const.mul h.smooth).smul contDiff_const)
  have hinj : Function.Injective (push w e t) := fun x y hxy => by
    have h1 : x - y = (t * w y) • e - (t * w x) • e := by
      unfold push at hxy
      rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
    have h2 := hk y x
    rw [← h1, norm_sub_rev y x] at h2
    have h3 : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have hsur : Function.Surjective (push w e t) := fun z => by
    have hc : ContractingWith (1 / 2) fun y => z - (t * w y) • e := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left]
      have h2 := hk y x
      rw [norm_sub_rev y x] at h2
      simpa using h2
    refine ⟨hc.fixedPoint _, ?_⟩
    have h1 : z - (t * w (hc.fixedPoint _)) • e = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    unfold push
    conv_lhs => arg 1; rw [← h1]
    exact sub_add_cancel _ _
  refine ⟨hsm, ⟨hinj, hsur⟩, fun x => ?_, fun x hx => ?_⟩
  · have hD : HasFDerivAt (push w e t)
        (ContinuousLinearMap.id ℝ E3 + (t • fderiv ℝ w x).smulRight e) x :=
      (hasFDerivAt_id x).add (((hd x).hasFDerivAt.const_mul t).smul_const e)
    rw [hD.fderiv]
    have hker : LinearMap.ker
        ((ContinuousLinearMap.id ℝ E3 + (t • fderiv ℝ w x).smulRight e : E3 →L[ℝ] E3)
          : E3 →ₗ[ℝ] E3) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
      have h1 : v + (t * fderiv ℝ w x v) • e = 0 := hv
      have h2 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
        conv_lhs => rw [eq_neg_of_add_eq_zero_left h1]
        rw [norm_neg, norm_smul, norm_mul, h.unit, mul_one, Real.norm_eq_abs]
        have h3 := (fderiv ℝ w x).le_of_opNorm_le (hw x) v
        rw [one_mul] at h3
        exact mul_le_mul ht h3 (norm_nonneg _) (by norm_num)
      exact norm_eq_zero.1 (by linarith [norm_nonneg v])
    exact (((LinearMap.isUnit_iff_ker_eq_bot _).2 hker).map LinearMap.det).ne_zero
  · have h0 : w x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (h.supp hx')
    simp [push, h0]

end Results.Wall.MovedAux
