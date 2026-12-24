/-
The field `(cos t W, sin t W)` with a phase that depends on the density.
-/
module

public import Determinant.Slack.Real
public import Determinant.Slack.States

/-!
# A field with a phase

`phaseField t W = (cos t W, sin t W)` for a real function `t` stands for the operator with the
kernel `cos (t x - t y) ⟪W x, W y⟫`.  Its Gram matrix is at most one if that of `W` is
(`gram_phaseField`).  For `t = b log ρ` and `|W| = √ρ` the energy grows by at most `4 b² ∫ |∇√ρ|²`
(`toReal_energy_phaseField_le`), without any condition on `log ρ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n : ℕ}

/-- The field `(cos t W, sin t W)`. -/
def phaseField (t : Rd d → ℝ) (W : Rd d → Vec n) (x : Rd d) : Vec (n + n) :=
  WithLp.toLp 2 (Fin.append (fun i => Real.cos (t x) * W x i) fun i => Real.sin (t x) * W x i)

theorem phaseField_castAdd (t : Rd d → ℝ) (W : Rd d → Vec n) (x : Rd d) (i : Fin n) :
    phaseField t W x (Fin.castAdd n i) = Real.cos (t x) * W x i :=
  Fin.append_left (fun i => Real.cos (t x) * W x i)
    (fun i => Real.sin (t x) * W x i) i

theorem phaseField_natAdd (t : Rd d → ℝ) (W : Rd d → Vec n) (x : Rd d) (i : Fin n) :
    phaseField t W x (Fin.natAdd n i) = Real.sin (t x) * W x i :=
  Fin.append_right (fun i => Real.cos (t x) * W x i)
    (fun i => Real.sin (t x) * W x i) i

theorem inner_eq_sum (u v : Vec n) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

/-- `⟪W_t x, W_t y⟫ = cos (t x - t y) ⟪W x, W y⟫`. -/
theorem inner_phaseField (t : Rd d → ℝ) (W : Rd d → Vec n) (x y : Rd d) :
    ⟪phaseField t W x, phaseField t W y⟫_ℝ = Real.cos (t x - t y) * ⟪W x, W y⟫_ℝ := by
  rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_add, Real.cos_sub, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phaseField_castAdd, phaseField_castAdd, phaseField_natAdd, phaseField_natAdd]
  ring

theorem norm_phaseField (t : Rd d → ℝ) (W : Rd d → Vec n) (x : Rd d) :
    ‖phaseField t W x‖ = ‖W x‖ := by
  have h := inner_phaseField t W x x
  rw [sub_self, Real.cos_zero, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem measurable_phaseField {t : Rd d → ℝ} (ht : Measurable t) {W : Rd d → Vec n}
    (hW : Measurable W) : Measurable (phaseField t W) := by
  have h (i : Fin n) : Measurable fun x => W x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hW
  refine (WithLp.measurable_toLp 2 (Fin (n + n) → ℝ)).comp (Measurable.of_eval fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    exact (Real.measurable_cos.comp ht).mul (h i)
  · simp only [Fin.append_right]
    exact (Real.measurable_sin.comp ht).mul (h i)

/-- The Gram matrix of `(cos t W, sin t W)` is at most one if that of `W` is. -/
theorem gram_phaseField {t : Rd d → ℝ} (ht : Measurable t) {W : Rd d → Vec n} (hWm : Measurable W)
    (hW : MemLp W 2 volume) (hG : ∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) (u : Vec (n + n)) :
    ∫ x, ⟪phaseField t W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  set u₁ : Vec n := WithLp.toLp 2 fun i => u (Fin.castAdd n i) with hu₁
  set u₂ : Vec n := WithLp.toLp 2 fun i => u (Fin.natAdd n i) with hu₂
  have h1 (x : Rd d) : ⟪phaseField t W x, u⟫_ℝ =
      Real.cos (t x) * ⟪W x, u₁⟫_ℝ + Real.sin (t x) * ⟪W x, u₂⟫_ℝ := by
    rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, Fin.sum_univ_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [phaseField_castAdd, mul_assoc]
    · exact Finset.sum_congr rfl fun i _ => by rw [phaseField_natAdd, mul_assoc]
  have h2 : ‖u‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have hP : MemLp (phaseField t W) 2 volume :=
    MemLp.mono hW (measurable_phaseField ht hWm).aestronglyMeasurable
      (.of_forall fun x => (norm_phaseField t W x).le)
  have i1 := (hW.inner_const (𝕜 := ℝ) u₁).integrable_sq
  have i2 := (hW.inner_const (𝕜 := ℝ) u₂).integrable_sq
  calc ∫ x, ⟪phaseField t W x, u⟫_ℝ ^ 2 ≤ ∫ x, (⟪W x, u₁⟫_ℝ ^ 2 + ⟪W x, u₂⟫_ℝ ^ 2) := by
        refine integral_mono (hP.inner_const (𝕜 := ℝ) u).integrable_sq (i1.add i2) fun x => ?_
        simp only
        rw [h1]
        nlinarith [Real.sin_sq_add_cos_sq (t x), sq_nonneg
          (Real.sin (t x) * ⟪W x, u₁⟫_ℝ - Real.cos (t x) * ⟪W x, u₂⟫_ℝ)]
    _ = (∫ x, ⟪W x, u₁⟫_ℝ ^ 2) + ∫ x, ⟪W x, u₂⟫_ℝ ^ 2 := integral_add i1 i2
    _ ≤ ‖u‖ ^ 2 := by rw [h2]; exact add_le_add (hG u₁) (hG u₂)

/-- The differences of the field with the phase `b log ρ`. -/
theorem norm_phaseField_sub_sq_le {ρ : Rd d → ℝ} (h0 : ∀ x, 0 ≤ ρ x) {W : Rd d → Vec n}
    (hW : ∀ x, ‖W x‖ = √(ρ x)) (b : ℝ) (x y : Rd d) :
    ‖phaseField (fun x => b * Real.log (ρ x)) W x -
        phaseField (fun x => b * Real.log (ρ x)) W y‖ ^ 2 ≤
      ‖W x - W y‖ ^ 2 + 4 * b ^ 2 * (√(ρ x) - √(ρ y)) ^ 2 := by
  set t : Rd d → ℝ := fun x => b * Real.log (ρ x) with ht
  have hx := Real.sqrt_nonneg (ρ x)
  have hy := Real.sqrt_nonneg (ρ y)
  have h1 : t x - t y = 2 * b * (Real.log √(ρ x) - Real.log √(ρ y)) := by
    rw [Real.log_sqrt (h0 x), Real.log_sqrt (h0 y), ht]; ring
  have h2 := mul_log_sub_log_sq_le hx hy
  have h3 := Real.one_sub_sq_div_two_le_cos (x := t x - t y)
  have h4 : ⟪W x, W y⟫_ℝ ≤ √(ρ x) * √(ρ y) := by
    rw [← hW x, ← hW y]; exact real_inner_le_norm _ _
  have h5 : 0 ≤ 1 - Real.cos (t x - t y) := sub_nonneg.2 (Real.cos_le_one _)
  have h6 : (1 - Real.cos (t x - t y)) * ⟪W x, W y⟫_ℝ ≤
      (t x - t y) ^ 2 / 2 * (√(ρ x) * √(ρ y)) :=
    (mul_le_mul_of_nonneg_left h4 h5).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h7 : (t x - t y) ^ 2 * (√(ρ x) * √(ρ y)) ≤ 4 * b ^ 2 * (√(ρ x) - √(ρ y)) ^ 2 := by
    rw [h1]
    calc _ = 4 * b ^ 2 * (√(ρ x) * √(ρ y) *
          (Real.log √(ρ x) - Real.log √(ρ y)) ^ 2) := by ring
      _ ≤ _ := by gcongr
  rw [@norm_sub_sq_real _ _ _ (phaseField t W x), @norm_sub_sq_real _ _ _ (W x),
    norm_phaseField, norm_phaseField, inner_phaseField]
  linarith

/-- **The energy of the field with the phase `b log ρ`.** -/
theorem toReal_energy_phaseField_le {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (hρm : Measurable ρ)
    (hρ : Admissible ρ G) {W : Rd d → Vec n} (hWm : Measurable W) (hWL : MemLp W 2 volume)
    (hW : ∀ x, ‖W x‖ = √(ρ x)) (hE : energy W ≠ ⊤) (b : ℝ) :
    energy (phaseField (fun x => b * Real.log (ρ x)) W) ≠ ⊤ ∧
      (energy (phaseField (fun x => b * Real.log (ρ x)) W)).toReal ≤
        (energy W).toReal + 4 * b ^ 2 * ∑ j, ∫ x, G j x ^ 2 := by
  have ht : Measurable fun x => b * Real.log (ρ x) := (Real.measurable_log.comp hρm).const_mul b
  have hP : MemLp (phaseField (fun x => b * Real.log (ρ x)) W) 2 volume :=
    MemLp.mono hWL (measurable_phaseField ht hWm).aestronglyMeasurable
      (.of_forall fun x => (norm_phaseField _ W x).le)
  exact toReal_energy_le_of_sq_le_add hρ hP hWL hE (by positivity)
    (norm_phaseField_sub_sq_le hρ.nonneg hW b)

/-- The slack density of `(cos t W, sin t W)` controls the kernel with the weight
`sin² (t x - t y)`. -/
theorem integral_sin_sq_le_slackDens {t : Rd d → ℝ} (ht : Measurable t) {W : Rd d → Vec n}
    (hW : MemLp W 2 volume) (hG : ∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) (x : Rd d) :
    Integrable (fun y => Real.sin (t x - t y) ^ 2 * ⟪W x, W y⟫_ℝ ^ 2) ∧
      ∫ y, Real.sin (t x - t y) ^ 2 * ⟪W x, W y⟫_ℝ ^ 2 ≤ slackDens (phaseField t W) x := by
  have h1 := integrable_inner_sq hW (W x)
  have hm : Measurable fun y => t x - t y := measurable_const.sub ht
  have hs : Integrable (fun y => Real.sin (t x - t y) ^ 2 * ⟪W x, W y⟫_ℝ ^ 2) := by
    refine h1.mono' (((Real.measurable_sin.comp hm).pow_const 2).aestronglyMeasurable.mul
      h1.aestronglyMeasurable) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.sin_sq_le_one _)
  refine ⟨hs, ?_⟩
  have h2 : ∫ y, ⟪phaseField t W x, phaseField t W y⟫_ℝ ^ 2 =
      (∫ y, ⟪W x, W y⟫_ℝ ^ 2) - ∫ y, Real.sin (t x - t y) ^ 2 * ⟪W x, W y⟫_ℝ ^ 2 := by
    rw [← integral_sub h1 hs]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [inner_phaseField, mul_pow, Real.cos_sq']
    ring
  have h3 := slackDens_nonneg hG x
  rw [slackDens] at h3
  rw [slackDens, norm_phaseField, h2]
  linarith

end Determinant
