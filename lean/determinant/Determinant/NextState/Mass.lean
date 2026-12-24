/-
The new field has many fractional occupation numbers.
-/
module

public import Determinant.NextState.Field

/-!
# The slack mass of the new field

`slackMass (nextF ρ S e k Y) ≥ (15/16) ∫ ρ sin² t ≥ (15/8) N^(1/3)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ} {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ} {Y : Rd d → Vec n}

/-- `ρ` is integrable. -/
theorem IsData.integrable (hD : IsData N ρ G) : Integrable ρ :=
  hD.admissible.sqrt_memLp.integrable_sq.congr
    (.of_forall fun x => Real.sq_sqrt (hD.admissible.nonneg x))

/-- `ρ sin² t` is integrable. -/
theorem IsRound.integrable_mul_sinSq (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    Integrable fun x => ρ x * sinSq N e k x := by
  refine hD.integrable.mono' (hD.measurable.mul h.measurable_sinSq).aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h1 := hD.admissible.nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (sinSq_nonneg N e k x))]
  exact mul_le_of_le_one_right h1 (sinSq_le_one N e k x)

/-- The block of `sin t Y` in the square of the Gram matrix. -/
theorem IsRound.sum_gram_sinF_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) :
    ∑ j, ∑ l, (∫ x, sinF N e k Y x j * nextF ρ S e k Y x l) ^ 2 ≤
      1 / 16 * ∫ x, ρ x * sinSq N e k x := by
  have hW := h.memLp_nextF hD hY
  have hf (l : Fin (N + n)) :
      MemLp (fun x => Real.sin (mixAngle N e k x) * nextF ρ S e k Y x l) 2 volume := by
    refine (memLp_component hW l).mono
      ((Real.measurable_sin.comp h.measurable_mixAngle).aestronglyMeasurable.mul
        (memLp_component hW l).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  rw [Finset.sum_comm]
  calc ∑ l, ∑ j, (∫ x, sinF N e k Y x j * nextF ρ S e k Y x l) ^ 2
      = ∑ l, ∑ j, (∫ x, Real.sin (mixAngle N e k x) * nextF ρ S e k Y x l * Y x j) ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        congr 2
        funext x
        rw [sinF, PiLp.smul_apply, smul_eq_mul]
        ring
    _ ≤ ∑ l, 1 / 16 * ∫ x, (Real.sin (mixAngle N e k x) * nextF ρ S e k Y x l) ^ 2 :=
        Finset.sum_le_sum fun l _ =>
          sum_integral_mul_sq_le (hY.memLp hD) (by norm_num) hY.gram (hf l)
    _ = 1 / 16 * ∫ x, ρ x * sinSq N e k x := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun l _ => (hf l).integrable_sq]
        congr 2
        funext x
        simp only [mul_pow]
        rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, h.norm_nextF_sq hD hY, sinSq]
        ring

/-- The slack mass of the new field is at least `(15/16) ∫ ρ sin² t`. -/
theorem IsRound.le_slackMass (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) :
    15 / 16 * ∫ x, ρ x * sinSq N e k x ≤ slackMass (nextF ρ S e k Y) := by
  have h1 := le_slackMass_joinF (h.memLp_cut hD) (h.memLp_sinF hD hY) (h.gram_nextF_le hD hY)
  have h2 : ∫ x, ‖sinF N e k Y x‖ ^ 2 = ∫ x, ρ x * sinSq N e k x := by
    congr 1
    funext x
    rw [norm_sinF_sq, hY.norm_sq hD, mul_comm]
  rw [h2] at h1
  have h3 := h.sum_gram_sinF_le hD hY
  unfold nextF at h3 ⊢
  linarith

/-- **The new field has at least `N^(1/3)` fractional occupation numbers.** -/
theorem IsRound.rpow_le_slackMass (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (hN1 : 1 ≤ N) (hN : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2) :
    (N : ℝ) ^ ((1 : ℝ) / 3) ≤ slackMass (nextF ρ S e k Y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 : 2 * (N : ℝ) ^ (-(2 : ℝ) / 3) * N ≤ ∫ x, ρ x * sinSq N e k x := by
    rw [← hD.mass, ← integral_const_mul]
    refine integral_mono (hD.integrable.const_mul _) (h.integrable_mul_sinSq hD) fun x => ?_
    simp only [hD.mass]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h.two_mul_le_sinSq hN x) (hD.admissible.nonneg x)
  have h2 : (N : ℝ) ^ (-(2 : ℝ) / 3) * N = (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add_one hN0.ne']
    norm_num
  have h3 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have h4 := h.le_slackMass hD hY
  rw [mul_assoc, h2] at h1
  linarith

end Determinant
