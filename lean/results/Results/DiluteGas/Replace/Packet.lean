import Results.DiluteGas.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A packet: a normalised smooth function of one point, concentrated in a small ball. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.DiluteGas.Replace

/-- The fixed bump: one on the ball of radius `1/2`, supported in the unit ball. -/
def theta : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `∫ θ²`. -/
def thetaNorm : ℝ := ∫ z : E3, theta z ^ 2

/-- `∫ |∇θ|²` for the normalised bump. -/
def thetaKin : ℝ :=
  (∑ a : Fin 3, ∫ z : E3, fderiv ℝ (theta : E3 → ℝ) z (EuclideanSpace.single a 1) ^ 2)
    / thetaNorm

/-- `∫ θ² > 0`. -/
theorem thetaNorm_pos : 0 < thetaNorm := by
  have hc : Continuous fun z : E3 => theta z ^ 2 := theta.continuous.pow 2
  have hs : HasCompactSupport fun z : E3 => theta z ^ 2 :=
    theta.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs (fun z => sq_nonneg _)
    (x := 0) ?_
  have h1 : theta (0 : E3) = 1 :=
    theta.one_of_mem_closedBall (Metric.mem_closedBall_self theta.rIn_pos.le)
  simp [h1]

/-- The kinetic constant is nonnegative. -/
theorem thetaKin_nonneg : 0 ≤ thetaKin :=
  div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    thetaNorm_pos.le

/-- Change of variables `z ↦ (z - c) / s` in `ℝ³`. -/
theorem integral_rescale (g : E3 → ℝ) (c : E3) {s : ℝ} (hs : 0 < s) :
    ∫ z, g (s⁻¹ • (z - c)) = s ^ 3 * ∫ z, g z := by
  rw [integral_sub_right_eq_self (fun z => g (s⁻¹ • z)) c,
    Measure.integral_comp_inv_smul_of_nonneg volume g hs.le]
  simp

/-- The packet of radius `s` at `c`. -/
def packet (c : E3) (s : ℝ) (z : E3) : ℂ :=
  (((Real.sqrt (thetaNorm * s ^ 3))⁻¹ * theta (s⁻¹ • (z - c)) : ℝ) : ℂ)

/-- A packet is smooth. -/
theorem contDiff_packet (c : E3) (s : ℝ) : ContDiff ℝ ∞ (packet c s) := by
  refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (theta.contDiff.comp ?_))
  exact (contDiff_id.sub contDiff_const).const_smul s⁻¹

/-- The density of a packet. -/
theorem norm_sq_packet (c : E3) {s : ℝ} (hs : 0 < s) (z : E3) :
    ‖packet c s z‖ ^ 2 = (thetaNorm * s ^ 3)⁻¹ * theta (s⁻¹ • (z - c)) ^ 2 := by
  have h : 0 ≤ thetaNorm * s ^ 3 := mul_nonneg thetaNorm_pos.le (pow_nonneg hs.le _)
  rw [packet, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt h]

/-- A packet vanishes outside its ball. -/
theorem packet_ne_zero {c : E3} {s : ℝ} (hs : 0 < s) {z : E3} (h : packet c s z ≠ 0) :
    z ∈ Metric.closedBall c s := by
  have h1 : theta (s⁻¹ • (z - c)) ≠ 0 := fun h0 => h (by simp [packet, h0])
  have h2 : s⁻¹ • (z - c) ∈ Function.support (theta : E3 → ℝ) := h1
  rw [theta.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le] at h2
  have h3 : s⁻¹ * ‖z - c‖ < 1 := h2
  rw [inv_mul_lt_iff₀ hs, mul_one] at h3
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact h3.le

/-- The support of a packet. -/
theorem tsupport_packet (c : E3) {s : ℝ} (hs : 0 < s) :
    tsupport (packet c s) ⊆ Metric.closedBall c s :=
  closure_minimal (fun _ h => packet_ne_zero hs h) Metric.isClosed_closedBall

/-- A packet has compact support. -/
theorem hasCompactSupport_packet (c : E3) {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (packet c s) :=
  HasCompactSupport.intro (isCompact_closedBall c s) fun _ h =>
    by_contra fun h0 => h (packet_ne_zero hs h0)

/-- A packet is normalised. -/
theorem integral_norm_sq_packet (c : E3) {s : ℝ} (hs : 0 < s) :
    ∫ z, ‖packet c s z‖ ^ 2 = 1 := by
  simp only [norm_sq_packet c hs]
  rw [integral_const_mul, integral_rescale (fun z => theta z ^ 2) c hs, ← thetaNorm]
  have := thetaNorm_pos.ne'
  have := hs.ne'
  field_simp

/-- The density of a packet is at most `C / s³`. -/
theorem norm_sq_packet_le (c : E3) {s : ℝ} (hs : 0 < s) (z : E3) :
    ‖packet c s z‖ ^ 2 ≤ thetaNorm⁻¹ / s ^ 3 := by
  rw [norm_sq_packet c hs, mul_inv, div_eq_mul_inv]
  refine mul_le_of_le_one_right (mul_nonneg (inv_nonneg.2 thetaNorm_pos.le)
    (inv_nonneg.2 (pow_nonneg hs.le _))) ?_
  exact pow_le_one₀ theta.nonneg theta.le_one

/-- The derivative of a packet. -/
theorem fderiv_packet (c : E3) (s : ℝ) (z v : E3) :
    fderiv ℝ (packet c s) z v = (((Real.sqrt (thetaNorm * s ^ 3))⁻¹ *
      (s⁻¹ * fderiv ℝ (theta : E3 → ℝ) (s⁻¹ • (z - c)) v) : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun z : E3 => s⁻¹ • (z - c)) (s⁻¹ • ContinuousLinearMap.id ℝ E3) z :=
    ((hasFDerivAt_id z).sub_const c).const_smul s⁻¹
  have h2 := ((theta.contDiff (n := 1)).differentiable one_ne_zero
    (s⁻¹ • (z - c))).hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (packet c s) _ z := Complex.ofRealCLM.hasFDerivAt.comp z
    (h2.const_mul (Real.sqrt (thetaNorm * s ^ 3))⁻¹)
  rw [h3.fderiv]
  simp

/-- The kinetic energy of a packet is `C / s²`. -/
theorem integral_kin_packet (c : E3) {s : ℝ} (hs : 0 < s) :
    ∑ a : Fin 3, ∫ z, ‖fderiv ℝ (packet c s) z (EuclideanSpace.single a 1)‖ ^ 2
      = thetaKin / s ^ 2 := by
  have h : 0 ≤ thetaNorm * s ^ 3 := mul_nonneg thetaNorm_pos.le (pow_nonneg hs.le _)
  have e : ∀ a : Fin 3, ∫ z, ‖fderiv ℝ (packet c s) z (EuclideanSpace.single a 1)‖ ^ 2
      = (∫ z : E3, fderiv ℝ (theta : E3 → ℝ) z (EuclideanSpace.single a 1) ^ 2)
        / thetaNorm / s ^ 2 := by
    intro a
    simp only [fderiv_packet, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt h]
    rw [integral_const_mul, integral_const_mul, integral_rescale
      (fun z => fderiv ℝ (theta : E3 → ℝ) z (EuclideanSpace.single a 1) ^ 2) c hs]
    have := thetaNorm_pos.ne'
    have := hs.ne'
    field_simp
  simp only [e, thetaKin, Finset.sum_div]

end Results.DiluteGas.Replace
