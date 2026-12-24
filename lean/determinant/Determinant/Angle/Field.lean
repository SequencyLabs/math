/-
The field of a round, cut off with the angle: definitions, length, measurability.
-/
module

public import Determinant.Angle.Point
public import Determinant.Core
public import Determinant.Few.Scale

/-!
# The cut field

* `dir S = S / |S|`, `cut ρ S e k = √ρ cos t S / |S|` with `t = mixAngle N e k`, and the weight
  `weight N e k = e + sin² t`.
* The length of the cut field is `√ρ cos t`; it is at most `|S|`.
* `IsData.integrable_density`, `IsData.integrable_density_mul`,
  `IsRound.integrable_density_mul_e`: integrals against `ρ dx`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N : ℕ}

/-- The direction `S / |S|`, and `0` where `S = 0`. -/
def dir (S : Rd d → Vec N) (x : Rd d) : Vec N := ‖S x‖⁻¹ • S x

/-- The field `√ρ cos t S / |S|`. -/
def cut (ρ : Rd d → ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ) (x : Rd d) : Vec N :=
  (√(ρ x) * Real.cos (mixAngle N e k x)) • dir S x

/-- The weight `e + sin² t`. -/
def weight (N : ℕ) (e k : Rd d → ℝ) (x : Rd d) : ℝ := e x + Real.sin (mixAngle N e k x) ^ 2

section Data

variable {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}

/-- The density of a round is integrable. -/
theorem IsData.integrable_density (hD : IsData N ρ G) : Integrable ρ := by
  have h1 := hD.admissible.sqrt_memLp.integrable_sq
  exact h1.congr (.of_forall fun x => Real.sq_sqrt (hD.admissible.nonneg x))

/-- A bounded measurable function is integrable against `ρ dx`. -/
theorem IsData.integrable_density_mul (hD : IsData N ρ G) {f : Rd d → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ x, |f x| ≤ C) : Integrable fun x => ρ x * f x :=
  hD.integrable_density.mul_bdd (c := C) hf.aestronglyMeasurable (.of_forall h)

/-- The two parts of the error are not negative and at most `errJ`. -/
theorem IsData.errJ_parts (hD : IsData N ρ G) : 0 ≤ ∑ j, ∫ x, G j x ^ 2 ∧
    0 ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ ∧ ∑ j, ∫ x, G j x ^ 2 ≤ errJ N ρ G ∧
      (N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ ≤ errJ N ρ G := by
  have h1 := sum_integral_sq_nonneg G
  have h2 : 0 ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ :=
    mul_nonneg (Real.rpow_nonneg N.cast_nonneg _) (B_nonneg 1 hD.admissible.nonneg)
  exact ⟨h1, h2, le_add_of_nonneg_right h2, le_add_of_nonneg_left h1⟩

/-- The error is not negative. -/
theorem IsData.zero_le_errJ (hD : IsData N ρ G) : 0 ≤ errJ N ρ G :=
  hD.errJ_parts.1.trans hD.errJ_parts.2.2.1

end Data

/-- The length of `S / |S|` is at most one. -/
theorem norm_direction_le (S : Rd d → Vec N) (x : Rd d) : ‖dir S x‖ ≤ 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- `S = |S| (S / |S|)`. -/
theorem norm_smul_direction (S : Rd d → Vec N) (x : Rd d) : ‖S x‖ • dir S x = S x := by
  rcases eq_or_ne (S x) 0 with h | h
  · simp [h]
  · rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- The components of `S / |S|` are bounded. -/
theorem inner_direction_sq_le (S : Rd d → Vec N) (c : Vec N) (x : Rd d) :
    ⟪c, dir S x⟫_ℝ ^ 2 ≤ ‖c‖ ^ 2 := by
  refine sq_le_sq' ?_ ?_
  · have h1 := (abs_le.1 (abs_real_inner_le_norm c (dir S x))).1
    nlinarith [norm_direction_le S x, norm_nonneg c]
  · have h1 := real_inner_le_norm c (dir S x)
    nlinarith [norm_direction_le S x, norm_nonneg c]

/-- The components of `S / |S|` are bounded. -/
theorem abs_inner_direction_le (S : Rd d → Vec N) (c : Vec N) (x : Rd d) :
    |⟪c, dir S x⟫_ℝ| ≤ ‖c‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le S x))

/-- The direction `S / |S|` is measurable. -/
theorem measurable_direction {S : Rd d → Vec N} (hS : Measurable S) : Measurable (dir S) :=
  hS.norm.inv.smul hS

/-- The cut field with one scalar factor. -/
theorem cut_eq_div_smul (ρ : Rd d → ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ) (x : Rd d) :
    cut ρ S e k x = (√(ρ x) * Real.cos (mixAngle N e k x) / ‖S x‖) • S x := by
  rw [cut, dir, smul_smul, div_eq_mul_inv]

section Round

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N} {e k : Rd d → ℝ}

/-- The second argument of the angle is not negative. -/
theorem IsRound.angle_arg_nonneg (h : IsRound A N ρ G X S e k) (x : Rd d) :
    0 ≤ k x + (N : ℝ) ^ (-(2 : ℝ) / 3) :=
  add_nonneg (h.k_nonneg x) (Real.rpow_nonneg N.cast_nonneg _)

/-- `|S|² = (√ρ)² (1 + e)`. -/
theorem IsRound.norm_sq_eq_sqrt (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (x : Rd d) :
    ‖S x‖ ^ 2 = √(ρ x) ^ 2 * (1 + e x) := by
  rw [Real.sq_sqrt (hD.admissible.nonneg x), h.norm_sq]

/-- The angle is measurable. -/
theorem IsRound.measurable_angle (h : IsRound A N ρ G X S e k) :
    Measurable (mixAngle N e k) :=
  measurable_ang h.measurable_e (h.measurable_k.add_const _)

/-- The cut field is measurable. -/
theorem IsRound.measurable_cut (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    Measurable (cut ρ S e k) :=
  (hD.measurable.sqrt.mul h.measurable_angle.cos).smul (measurable_direction h.measurable)

/-- The length of the cut field is `√ρ cos t`. -/
theorem IsRound.norm_cut (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (x : Rd d) :
    ‖cut ρ S e k x‖ = √(ρ x) * Real.cos (mixAngle N e k x) := by
  rw [cut_eq_div_smul]
  exact norm_cutFac_smul (Real.sqrt_nonneg _) (h.angle_arg_nonneg x) (h.norm_sq_eq_sqrt hD x)

/-- The cut field is shorter than `S`. -/
theorem IsRound.norm_cut_le_norm (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (x : Rd d) :
    ‖cut ρ S e k x‖ ≤ ‖S x‖ := by
  rw [h.norm_cut hD]
  exact mul_cos_ang_le_norm (h.angle_arg_nonneg x) (h.norm_sq_eq_sqrt hD x)

/-- The cut field is in `L²`. -/
theorem IsRound.memLp_two_cut (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    MemLp (cut ρ S e k) 2 volume :=
  h.memLp.mono (h.measurable_cut hD).aestronglyMeasurable (.of_forall (h.norm_cut_le_norm hD))

/-- `ρ (1 + e) = |S|²` is integrable. -/
theorem IsRound.integrable_density_mul_one_add (h : IsRound A N ρ G X S e k) :
    Integrable fun x => ρ x * (1 + e x) :=
  (h.memLp.integrable_norm_pow two_ne_zero).congr (.of_forall h.norm_sq)

/-- The error of the density is integrable. -/
theorem IsRound.integrable_density_mul_e (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    Integrable fun x => ρ x * e x :=
  (h.integrable_density_mul_one_add.sub hD.integrable_density).congr (.of_forall fun x => by
    simp only [Pi.sub_apply]; ring)

end Round

end Determinant
