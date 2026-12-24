/-
The local lower bound, linear in the density.
-/
module

public import Determinant.Lower.AvgPot

/-!
# The local lower bound with an averaged potential

`Kinetic.patch_inequality`, integrated over the patch centre, without any condition on the gradient
of the density `F = ∑ |f_j|²`.

* `local_linear_bound`:
  `∫ (Λ² + Λ a_1 u) F ≤ ∑ kin(f_j) + ∫ χ² ∫ (Λ² + Λ u - |ξ|²)₊ + C (A_χ + A_u)`.
* `local_linear_bound_scaled`: the same at every scale `K`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal
open Kinetic (Pos IsLocalData patchR potB fermiLam fourierMul patchKin patchPot patchCl constC15
  kinForm dilateLp)

namespace Determinant

variable {d : ℕ} {ι : Type*}

/-- `C₁₅ |B₁| (Λ+1)^d`. -/
def constLoc (d : ℕ) : ℝ :=
  constC15 d * (volume.real (Metric.ball (0 : Pos d) 1) * (fermiLam d + 1) ^ d)

/-- The constant is not negative. -/
theorem constLoc_nonneg (d : ℕ) : 0 ≤ constLoc d := by
  have := Kinetic.constC15_nonneg d
  have := Kinetic.fermiLam_pos d
  unfold constLoc
  positivity

/-- `Λ² + Λ t ≥ 0` for `|t| ≤ b`. -/
theorem fermi_add_nonneg {t : ℝ} (ht : |t| ≤ potB d) :
    0 ≤ fermiLam d ^ 2 + fermiLam d * t := by
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 ht).1 (Kinetic.fermiLam_pos d).le
  have h2 := Kinetic.one_le_fermiLam d
  have h3 := Kinetic.potB_le_half d
  nlinarith

/-- **The local lower bound**, linear in the density `F`. -/
theorem local_linear_bound [Countable ι] {χ u F : Pos d → ℝ} {Aχ Au : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f)
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F)
    (hF : ∀ᵐ x, ∑' j, ‖f j x‖ₑ ^ 2 = ENNReal.ofReal (F x)) :
    ∫⁻ x, ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * avgPot 1 u x) * F x) ≤
      ∑' j, kinForm (f j) + (∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
        ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2)) +
          ENNReal.ofReal (constLoc d) * (Aχ + Au) := by
  have hu := h.measurable_pot
  have hub := h.abs_pot_le
  have hΛ := Kinetic.one_le_fermiLam d
  have hΛ0 := Kinetic.fermiLam_pos d
  have hb := Kinetic.potB_pos d
  have ham : Measurable (avgPot 1 u) := measurable_avgPot hu 1
  have hab := abs_avgPot_le hub 1
  have hb0 (x : Pos d) : 0 ≤ potB d - avgPot 1 u x := by linarith [(abs_le.1 (hab x)).2]
  have hK0 : 0 ≤ fermiLam d ^ 2 + fermiLam d * potB d := by positivity
  set e₀ := ENNReal.ofReal (constC15 d) * (Aχ + Au) with he₀
  set cl := ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
    ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) with hcl
  set B := ∫⁻ x, ENNReal.ofReal ((potB d - avgPot 1 u x) * F x) with hB
  -- the left side
  have l1 : ∫⁻ c : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) *
      ∑' j, ‖fourierMul (patchR c) (f j)‖ₑ ^ 2 =
        ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) * ∫⁻ x, ENNReal.ofReal (F x) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun j => (Kinetic.lintegral_center_norm (f j)).1]
    congr 1
    rw [tsum_congr fun j => (Kinetic.lintegral_center_norm (f j)).2,
      ← Kinetic.lintegral_tsum_enorm_sq, lintegral_congr_ae hF]
  -- the four terms on the right
  have l2 : ∫⁻ c : Pos d, (∑' j, (patchKin c (f j) + patchPot u c (f j)) + patchCl χ u c +
      (Metric.closedBall 0 (fermiLam d + 3 / 4)).indicator (fun _ => e₀) c) =
        ∑' j, kinForm (f j) + ENNReal.ofReal (fermiLam d) * B + cl +
              e₀ * volume (Metric.closedBall (0 : Pos d) (fermiLam d + 3 / 4)) := by
    obtain ⟨c1, c2⟩ := Kinetic.lintegral_center_cl h.measurable_chi hu
    have c3 : ∀ j, AEMeasurable (fun c : Pos d => patchKin c (f j) + patchPot u c (f j)) volume :=
      fun j => (Kinetic.lintegral_center_kin (f j)).1.add
        (Kinetic.lintegral_center_pot hu (f j)).1.aemeasurable
    rw [lintegral_add_right _ (measurable_const.indicator measurableSet_closedBall),
      lintegral_add_right _ c1, c2, lintegral_indicator measurableSet_closedBall,
      setLIntegral_const, lintegral_tsum c3, hB, ← lintegral_pot_eq hu hub hFm hF0,
      ← Kinetic.tsum_center_pot hu hF, ← ENNReal.tsum_mul_left,
      ← _root_.tsum_add (f := fun j => kinForm (f j))]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (tsum_congr fun j => ?_) rfl) rfl
    rw [lintegral_add_right _ (Kinetic.lintegral_center_pot hu (f j)).1,
      (Kinetic.lintegral_center_kin (f j)).2, (Kinetic.lintegral_center_pot hu (f j)).2]
  have l3 := lintegral_mono (μ := volume) fun c => Kinetic.patch_inequality h c
  rw [l1, l2] at l3
  -- the volume of the ball
  have l4 : volume (Metric.closedBall (0 : Pos d) (fermiLam d + 3 / 4)) ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : Pos d) 1) * (fermiLam d + 1) ^ d) := by
    rw [Measure.addHaar_closedBall _ _ (by linarith), finrank_euclideanSpace_fin,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    gcongr
    linarith
  -- subtraction of `Λ ∫ (b - a u) F`
  have hBt : ENNReal.ofReal (fermiLam d) * B ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (hFi.const_mul (potB d + potB d)).lintegral_lt_top.ne
        (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hab x)).1]) (hF0 x)
  have l5 : ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) * ∫⁻ x, ENNReal.ofReal (F x) =
      (∫⁻ x, ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * avgPot 1 u x) * F x)) +
        ENNReal.ofReal (fermiLam d) * B := by
    rw [hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul hΛ0.le, ← ENNReal.ofReal_add
      (mul_nonneg (fermi_add_nonneg (hab x)) (hF0 x))
      (mul_nonneg hΛ0.le (mul_nonneg (hb0 x) (hF0 x)))]
    congr 1
    ring
  rw [l5] at l3
  refine (ENNReal.add_le_add_iff_right hBt).1 (l3.trans ?_)
  have l7 : e₀ * volume (Metric.closedBall (0 : Pos d) (fermiLam d + 3 / 4)) ≤
      ENNReal.ofReal (constLoc d) * (Aχ + Au) := by
    rw [he₀, mul_right_comm, constLoc, ENNReal.ofReal_mul (Kinetic.constC15_nonneg d)]
    gcongr
  calc _ ≤ ∑' j, kinForm (f j) + ENNReal.ofReal (fermiLam d) * B + cl +
        ENNReal.ofReal (constLoc d) * (Aχ + Au) := by gcongr
    _ = _ := by ring

/-- `a_1 (u(·/K)) (x) = a_K u (x/K)`. -/
theorem avgPot_dilate (K : ℝ) (u : Pos d → ℝ) (x : Pos d) :
    avgPot 1 (fun y => u (K⁻¹ • y)) x = avgPot K u (K⁻¹ • x) := by
  simp only [avgPot, inv_one, one_smul, smul_add]

/-- **The local lower bound at every scale `K`.** -/
theorem local_linear_bound_scaled [Countable ι] {χ u F : Pos d → ℝ} {Aχ Au : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f)
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F)
    (hF : ∀ᵐ x, ∑' j, ‖f j x‖ₑ ^ 2 = ENNReal.ofReal (F x)) {K : ℝ} (hK : 0 < K) :
    ∫⁻ x, ENNReal.ofReal (K ^ 2 * (fermiLam d ^ 2 + fermiLam d * avgPot K u x) * F x) ≤
      ∑' j, kinForm (f j) + (∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
        ∫⁻ ξ : Pos d, ENNReal.ofReal (K ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) - ‖ξ‖ ^ 2)) +
          ENNReal.ofReal (constLoc d) *
            (ENNReal.ofReal (K ^ d) * Aχ + ENNReal.ofReal (K ^ d) * Au) := by
  have hs : 0 < K⁻¹ := inv_pos.2 hK
  set s := K⁻¹ with hsK
  have hsd : 0 < s ^ d := by positivity
  have hKd : 0 < K ^ d := by positivity
  have hsd' : s ^ d = (K ^ d)⁻¹ := by rw [hsK, inv_pow]
  have h1 := local_linear_bound (h.dilate hK) (F := fun x => s ^ d * F (s • x))
    ((hFm.comp (measurable_const_smul s)).const_mul _) (fun x => mul_nonneg hsd.le (hF0 _))
    ((hFi.comp_smul hs.ne').const_mul _)
    (by
      filter_upwards [Kinetic.tsum_enorm_sq_dilateLp f hs, Kinetic.ae_comp_dilation hF hs]
        with x a1 a2
      rw [a1, a2, ENNReal.ofReal_mul hsd.le])
  simp_rw [avgPot_dilate K u] at h1
  -- the substitution `y = K x`
  have t1 : ∫⁻ x, ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * avgPot K u (s • x)) *
      (s ^ d * F (s • x))) =
        ∫⁻ x, ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * avgPot K u x) * F x) := by
    rw [Kinetic.lintegral_comp_dilation (fun x => ENNReal.ofReal ((fermiLam d ^ 2 +
      fermiLam d * avgPot K u x) * (s ^ d * F x))) hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have t2 : ∫⁻ x, ENNReal.ofReal (χ (s • x) ^ 2) *
      ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u (s • x) - ‖ξ‖ ^ 2) =
        ENNReal.ofReal (K ^ d) * ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
          ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) := by
    rw [Kinetic.lintegral_comp_dilation (fun x => ENNReal.ofReal (χ x ^ 2) *
      ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2)) hs, hsd',
      inv_inv]
  have t3 : ∀ m : ℝ, ∫⁻ ξ : Pos d, ENNReal.ofReal (K ^ 2 * m - ‖ξ‖ ^ 2) =
      ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (K ^ d) *
        ∫⁻ ξ : Pos d, ENNReal.ofReal (m - ‖ξ‖ ^ 2)) := fun m => by
    have a1 := Kinetic.lintegral_comp_dilation
      (fun ξ : Pos d => ENNReal.ofReal (K ^ 2 * m - ‖ξ‖ ^ 2)) hK
    have a2 : ∫⁻ ξ : Pos d, ENNReal.ofReal (K ^ 2 * m - ‖K • ξ‖ ^ 2) =
        ENNReal.ofReal (K ^ 2) * ∫⁻ ξ : Pos d, ENNReal.ofReal (m - ‖ξ‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ξ => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1
      ring
    rw [a2] at a1
    rw [mul_left_comm, a1, ← mul_assoc, ← ENNReal.ofReal_mul hKd.le, mul_inv_cancel₀ hKd.ne',
      ENNReal.ofReal_one, one_mul]
  rw [t1, t2] at h1
  simp_rw [Kinetic.kinForm_dilateLp, ENNReal.tsum_mul_left] at h1
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (K ^ 2))
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  · have r1 : ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (s ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), hsK, inv_pow, mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    have r2 : ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (K ^ d / K ^ 2) = ENNReal.ofReal (K ^ d) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_div_cancel₀ _ (by positivity)]
    have r4 : ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * ∫⁻ ξ : Pos d,
        ENNReal.ofReal (K ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) - ‖ξ‖ ^ 2) =
          ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (K ^ d) * ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
            ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [t3]
      ring
    rw [r4, ← r2, mul_add, mul_add, ← mul_assoc, r1, one_mul]
    ring

end Determinant
