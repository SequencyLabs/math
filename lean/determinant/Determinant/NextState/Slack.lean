/-
The three slack bounds of the new field as real numbers.
-/
module

public import Determinant.NextState.Exponents
public import Determinant.NextState.Moment

/-!
# The slack of the new field

The bounds of the 12th moment and of the potential energy of the slack density of `nextF` for
large `N`, as real numbers.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ}

/-- From an upper bound in `[0, ∞]` to a bound of the integral. -/
theorem integral_le_of_lintegral_ofReal_le {f : Rd d → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal c) : ∫ x, f x ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc h

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ} {Y : Rd d → Vec n}

/-- The slack density of the new field is not negative. -/
theorem IsRound.slackDens_nextF_nonneg (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (x : Rd d) : 0 ≤ slackDens (nextF ρ S e k Y) x :=
  slackForm_nonneg (h.gram_nextF_le hD hY) _

/-- **The 12th moment of the relative slack density**, for large `N`. -/
theorem IsRound.integral_slackDens_pow_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (hN : IsLarge A N) (hA : 0 ≤ A) (hX0 : 0 ≤ X)
    (hX : X ≤ A * (N : ℝ) ^ (-3 : ℝ)) :
    ∫ x, ρ x * (slackDens (nextF ρ S e k Y) x / ρ x) ^ 12 ≤
      momentConst.toReal * (2 ^ 11 * (A + 1)) * (X + (N : ℝ) ^ (-7 : ℝ)) := by
  have hρ := hD.admissible.nonneg
  have h7 : (0 : ℝ) ≤ (N : ℝ) ^ (-7 : ℝ) := by positivity
  have hAX : A * X ≤ (1 / 2) ^ 12 := (mul_le_mul_of_nonneg_left hX hA).trans hN.moment
  have hM : momentConst ≠ ⊤ := by rw [momentConst]; finiteness
  refine integral_le_of_lintegral_ofReal_le (hD.measurable.mul
    (((measurable_slackDens (h.measurable_nextF hD hY)).div hD.measurable).pow_const 12))
    (fun x => mul_nonneg (hρ x)
      (pow_nonneg (div_nonneg (h.slackDens_nextF_nonneg hD hY x) (hρ x)) 12)) (by positivity) ?_
  refine (h.lintegral_slackDens_pow_le hD hY hAX).trans ?_
  calc momentConst * ∫⁻ y, ENNReal.ofReal (ρ y * rad N e k y ^ 12)
      ≤ ENNReal.ofReal momentConst.toReal *
          ENNReal.ofReal (2 ^ 11 * (A * X + (N : ℝ) ^ (-7 : ℝ))) := by
        rw [ENNReal.ofReal_toReal hM]
        exact mul_le_mul_right (h.radMoment_le hD hN.one_le) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          ENNReal.toReal_nonneg
        nlinarith [mul_nonneg hA h7]

/-- **The potential energy of the slack density**, for large `N`; `f` is the constant in the bound
of the coupling of points with different densities. -/
theorem IsRound.integral_rpow_mul_slackDens_le (hd : 2 ≤ d) (h : IsRound A N ρ G X S e k)
    (hD : IsData N ρ G) (hY : IsAux ρ Y) (hN : IsLarge A N) (hA : 0 ≤ A) (hX0 : 0 ≤ X)
    (hX : X ≤ A * (N : ℝ) ^ (-3 : ℝ)) {f : ℝ} (hf : 0 ≤ f)
    (hF : farInt ρ (nextF ρ S e k Y) ≤
      ENNReal.ofReal (f * ((N : ℝ) ^ ((1 : ℝ) / 3) * errJ N ρ G))) :
    ∫ x, ρ x ^ ((2 : ℝ) / d) * slackDens (nextF ρ S e k Y) x ≤
      potConst d A (A + (tfConst d 1)⁻¹) f * (N : ℝ) ^ ((1 : ℝ) / 6) * errJ N ρ G := by
  have hρ := hD.admissible.nonneg
  have hJ := hD.errJ_nonneg
  have hB : 0 ≤ B 1 ρ := B_nonneg 1 hρ
  have ht : 0 ≤ (tfConst d 1)⁻¹ := inv_nonneg.2 tfConst_nonneg
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN.one_le
  set c : ℝ := A + (tfConst d 1)⁻¹ with hc
  have hc0 : 0 ≤ c := add_nonneg hA ht
  have hp := potConst_nonneg d A hc0 hf
  set b : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 6) with hb
  have hb0 : 0 < b := by positivity
  refine integral_le_of_lintegral_ofReal_le
    (hD.measurable_rpow.mul (measurable_slackDens (h.measurable_nextF hD hY)))
    (fun x => mul_nonneg (Real.rpow_nonneg (hρ x) _) (h.slackDens_nextF_nonneg hD hY x))
    (by positivity) ?_
  refine (h.lintegral_slackDens_le hd hD hY hb0 hN.threshold).trans ?_
  have h1 := h.radPot_le hd hD
  have h2 := h.radMoment_le hD hN.one_le
  have h3 := hD.potMass_eq hd
  have h7 : (0 : ℝ) ≤ (N : ℝ) ^ (-7 : ℝ) := by positivity
  have hAX : 0 ≤ A * X := mul_nonneg hA hX0
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have e34 : (34 : ℝ≥0∞) = ENNReal.ofReal 34 := by simp
  have e32 : (32 : ℝ≥0∞) = ENNReal.ofReal 32 := by simp
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hD.sum_terms_le hN.one_le hA hX hc0 f))
  rw [h3, e2, e34, e32, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 17 / b ^ 11) (by positivity),
    ENNReal.ofReal_mul (p := (tfConst d 1)⁻¹ * B 1 ρ) (by positivity),
    ENNReal.ofReal_mul (p := 34) (by norm_num), ENNReal.ofReal_mul (p := 32) (by norm_num),
    ENNReal.ofReal_mul (p := 68 * b) (by positivity),
    ENNReal.ofReal_mul (p := 68 * b) (by positivity)]
  gcongr

end Determinant
