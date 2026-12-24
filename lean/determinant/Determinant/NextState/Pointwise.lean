/-
A pointwise bound of the slack density of the new field.
-/
module

public import Determinant.NextState.Field

/-!
# The slack density of the new field

With `w = weight N e k ≥ 0`, `U = cut ρ S e k` and `v = dir S`, the slack density at `x` is at most
`2 ∫ ρ(y) w(y) ⟪U x, v y⟫² dy + 2 ρ(x) sin² t(x)`.  The first integral is `weightForm (U x)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ}

/-- `∫ ρ w ⟪a, S / |S|⟫²` in `[0, ∞]`, with the weight `w = e + sin² t`. -/
def weightForm (ρ : Rd d → ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ) (a : Vec N) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (ρ y * (weight N e k y * ⟪a, dir S y⟫_ℝ ^ 2))

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for a measurable `f ≥ 0`, integrable or not. -/
theorem ofReal_integral_le_lintegral {f : Rd d → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ} {Y : Rd d → Vec n}

/-- The components of `S / |S|` are measurable. -/
theorem IsRound.measurable_inner_dir (h : IsRound A N ρ G X S e k) (a : Vec N) :
    Measurable fun y => ⟪a, dir S y⟫_ℝ := Measurable.inner measurable_const h.measurable_dir

/-- The slack form at the first part of the new field. -/
theorem IsRound.slackForm_cut (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (a : Vec N) :
    slackForm (nextF ρ S e k Y) (joinV a 0) =
      ∫ y, ρ y * (weight N e k y * ⟪a, dir S y⟫_ℝ ^ 2) := by
  have h1 := h.gram_cut hD a a
  rw [real_inner_self_eq_norm_sq] at h1
  simp only [← sq] at h1
  simp only [slackForm, nextF, norm_joinV_sq, inner_joinV_joinF, inner_zero_left, add_zero,
    norm_zero, zero_pow two_ne_zero]
  rw [h1]
  ring

/-- **Pointwise bound of the slack density.** -/
theorem IsRound.ofReal_slackDens_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (x : Rd d) :
    ENNReal.ofReal (slackDens (nextF ρ S e k Y) x) ≤
      2 * weightForm ρ S e k (cut ρ S e k x) + 2 * ENNReal.ofReal (ρ x * sinSq N e k x) := by
  have h1 := slackDens_joinF_le (h.memLp_cut hD) (h.memLp_sinF hD hY) (h.gram_nextF_le hD hY) x
  have h2 := h.slackForm_cut (Y := Y) hD (cut ρ S e k x)
  have h3 : slackForm (nextF ρ S e k Y) (joinV 0 (sinF N e k Y x)) ≤ ρ x * sinSq N e k x := by
    refine (slackForm_le _ _).trans (le_of_eq ?_)
    rw [norm_joinV_sq, norm_zero, norm_sinF_sq, hY.norm_sq hD]
    ring
  have h4 (y : Rd d) : 0 ≤ ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2) :=
    mul_nonneg (hD.admissible.nonneg y) (mul_nonneg (h.weight_nonneg y) (sq_nonneg _))
  have h5 : Measurable fun y => ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2) :=
    hD.measurable.mul (h.measurable_weight.mul ((h.measurable_inner_dir _).pow_const 2))
  have h6 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have h7 := mul_nonneg (hD.admissible.nonneg x) (sinSq_nonneg N e k x)
  unfold nextF at h2 h3 ⊢
  rw [h2] at h1
  calc _ ≤ ENNReal.ofReal
        (2 * (∫ y, ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2)) +
          2 * (ρ x * sinSq N e k x)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 * ENNReal.ofReal
          (∫ y, ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2)) +
          2 * ENNReal.ofReal (ρ x * sinSq N e k x) := by
        rw [ENNReal.ofReal_add (mul_nonneg two_pos.le (integral_nonneg h4)) (by positivity),
          ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul two_pos.le, ← h6]
    _ ≤ _ := by
        gcongr
        exact ofReal_integral_le_lintegral h5 h4

/-- The form at `cut` is at most `ρ` times the form at the direction. -/
theorem IsRound.weightForm_cut_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (x : Rd d) :
    weightForm ρ S e k (cut ρ S e k x) ≤
      ENNReal.ofReal (ρ x) * weightForm ρ S e k (dir S x) := by
  have h0 := hD.admissible.nonneg x
  rw [weightForm, weightForm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2 ≤ ρ x * ⟪dir S x, dir S y⟫_ℝ ^ 2 := by
    rw [cut, real_inner_smul_left, mul_pow, mul_pow, Real.sq_sqrt h0]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h0 (Real.cos_sq_le_one _))
      (sq_nonneg _)
  have h2 := mul_nonneg (hD.admissible.nonneg y) (h.weight_nonneg y)
  calc ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2)
      = ρ y * weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2 := by ring
    _ ≤ ρ y * weight N e k y * (ρ x * ⟪dir S x, dir S y⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- The relative slack density. -/
theorem IsRound.ofReal_slackDens_div_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (x : Rd d) :
    ENNReal.ofReal (slackDens (nextF ρ S e k Y) x / ρ x) ≤
      2 * weightForm ρ S e k (dir S x) + 2 * ENNReal.ofReal (sinSq N e k x) := by
  rcases (hD.admissible.nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, ENNReal.ofReal_zero]
    exact zero_le
  rw [ENNReal.ofReal_div_of_pos h0]
  refine ENNReal.div_le_of_le_mul ?_
  refine (h.ofReal_slackDens_le hD hY x).trans ?_
  rw [ENNReal.ofReal_mul h0.le]
  calc _ ≤ 2 * (ENNReal.ofReal (ρ x) * weightForm ρ S e k (dir S x)) +
        2 * (ENNReal.ofReal (ρ x) * ENNReal.ofReal (sinSq N e k x)) := by
        gcongr
        exact h.weightForm_cut_le hD x
    _ = _ := by ring

end Determinant
