import D69N.Route.TwoElectron
import Results.Exchange.Imports

/-! A locally Lipschitz function has its classical derivative as weak derivative. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.RealSob

variable {n : ℕ}

/-- Integration by parts against a real test function for a locally Lipschitz function. -/
theorem integral_mul_fderiv_of_locallyLipschitz {S φ : Pos n → ℝ} (hS : LocallyLipschitz S)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Pos n) :
    ∫ x, S x * fderiv ℝ φ x v = -∫ x, fderiv ℝ S x v * φ x := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Pos n)
  obtain ⟨K, hK⟩ := (hS.locallyLipschitzOn (s := Metric.closedBall (0 : Pos n)
    (R + 1))).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨T, hT, hST⟩ := hK.extend_real
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hT hD hc v
  have hin : ∀ x ∈ tsupport φ, x ∈ Metric.ball (0 : Pos n) (R + 1) := fun x hx =>
    Metric.closedBall_subset_ball (lt_add_one R) (hR hx)
  have e1 : ∫ x, lineDeriv ℝ T x v * φ x = ∫ x, fderiv ℝ S x v * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hT.ae_differentiableAt (μ := volume)] with x hx
    by_cases h0 : φ x = 0
    · rw [h0, mul_zero, mul_zero]
    have hb := hin x (subset_tsupport φ h0)
    have he : S =ᶠ[𝓝 x] T := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
      exact hST (Metric.ball_subset_closedBall hy)
    rw [hx.lineDeriv_eq_fderiv, he.fderiv_eq]
  have e2 : ∫ x, lineDeriv ℝ φ x (-v) * T x = -∫ x, S x * fderiv ℝ φ x v := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    have hd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    rw [hd.lineDeriv_eq_fderiv, map_neg, neg_mul, neg_inj, mul_comm]
    by_cases h0 : fderiv ℝ φ x = 0
    · simp [h0]
    have hb := hin x (support_fderiv_subset ℝ h0)
    rw [hST (Metric.ball_subset_closedBall hb)]
  rw [e1, e2] at key
  linarith

/-- The classical derivative of a locally Lipschitz function is its weak derivative. -/
theorem hasWeakPartial_of_locallyLipschitz {S : Pos n → ℝ} (hS : LocallyLipschitz S)
    {j : Fin n} {b : Fin 3}
    (hg : LocallyIntegrable
      (fun x => ((fderiv ℝ S x (Pi.single j (EuclideanSpace.single b 1)) : ℝ) : ℂ)) volume) :
    HasWeakPartial (fun x => (S x : ℂ))
      (fun x => ((fderiv ℝ S x (Pi.single j (EuclideanSpace.single b 1)) : ℝ) : ℂ)) j b := by
  refine HasWeakPartialReal.complex
    (Complex.continuous_ofReal.comp hS.continuous).locallyIntegrable hg fun φ hφ hc => ?_
  simp only [← Complex.ofReal_mul, integral_complex_ofReal]
  rw [integral_mul_fderiv_of_locallyLipschitz hS hφ hc, Complex.ofReal_neg]

end Results.Exchange.RealSob
