/-
The lower bound for the kinetic energy with an effective potential.
-/
module

public import Determinant.Lower.Field
public import Determinant.Lower.Linear
public import Determinant.Lower.Units

/-!
# A linear lower bound

For a density `ρ` with `√ρ ∈ H¹` there is one potential `M`, comparable with the Fermi energy
`(1 + 2/d) K ρ^(2/d)`, such that every field `W` with Gram matrix at most one and `|W|² ≤ 2ρ`
satisfies `(1+s) ∫ M |W|² ≤ T(W) + (1+s)^(1+d/2) (2/d) K ∫ ρ^(1+2/d) + C ∫ |∇√ρ|²`, for all small
`s` of either sign.  The potential is an average of `ρ^(2/d)` over the scale of the Fermi wave
length, and nothing is assumed on the gradient of `|W|²`.

* `Determinant/Lower/AvgPot.lean`: the average of a potential over the scale of a patch.
* `Determinant/Lower/Local.lean`: the local bound, linear in the density.
* `Determinant/Lower/Layers.lean`: the layers of `ρ`; localisation of the energy.
* `Determinant/Lower/EffPot.lean`: the effective potential, and its cost on the density `ρ`.
* `Determinant/Lower/Linear.lean`: the bound for Bessel families.
* `Determinant/Lower/Field.lean`: a real field as a Bessel family.
* `Determinant/Lower/Units.lean`: the constants.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

/-- **The linear lower bound with an effective potential.** -/
theorem exists_effPot {d : ℕ} (hd : 2 ≤ d) : ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧ s₀ ≤ 1 / 8 ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∃ M : Rd d → ℝ, Measurable M ∧
        (∀ x, (1 + (2 : ℝ) / d) * tfConst d 1 * ρ x ^ ((2 : ℝ) / d) ≤ 3 * M x) ∧
        (∀ x, M x ≤ 3 * ((1 + (2 : ℝ) / d) * tfConst d 1 * ρ x ^ ((2 : ℝ) / d))) ∧
        (1 + (2 : ℝ) / d) * B 1 ρ ≤ (∫ x, M x * ρ x) + C * ∑ j, ∫ x, G j x ^ 2 ∧
        ∀ s : ℝ, |s| ≤ s₀ → ∀ (n : ℕ) (W : Rd d → Vec n), Measurable W →
          (∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) → (∀ x, ‖W x‖ ^ 2 ≤ 2 * ρ x) →
          energy W ≠ ⊤ →
          (1 + s) * (∫ x, M x * ‖W x‖ ^ 2) ≤ (energy W).toReal +
            (1 + s) ^ (1 + (d : ℝ) / 2) * ((2 : ℝ) / d * B 1 ρ) + C * ∑ j, ∫ x, G j x ^ 2 := by
  have hd1 : 1 ≤ d := by lia
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_fermiMu_le hd1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_linear_bound hd1
  have hpi : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  refine ⟨(2 * Real.pi) ^ 2 * C₁ + C₂, sMax d, by positivity, sMax_pos d, sMax_le d,
    fun ρ G hρm hρ => ?_⟩
  set P := ∑ j, ∫ x, G j x ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  set r : Rd d → ℝ := fun x => √(ρ x) with hr
  have hrm : Measurable r := hρm.sqrt
  have hr0 (x : Rd d) : 0 ≤ r x := Real.sqrt_nonneg _
  have hrs (x : Rd d) : r x ^ 2 = ρ x := Real.sq_sqrt (hρ.nonneg x)
  have hD : Kinetic.dirichlet r = ENNReal.ofReal P := dirichlet_sqrt_eq hρ
  have hle (x : Rd d) : effPot r x ≤ 3 * Kinetic.fermiMu d (ρ x) := hrs x ▸ effPot_le hd1 hr0 x
  have hge (x : Rd d) : Kinetic.fermiMu d (ρ x) ≤ 3 * effPot r x := hrs x ▸ le_effPot hd1 hr0 x
  have hem : Measurable (effPot r) := measurable_effPot hd1 hrm hr0
  -- the integrals of the density
  have hpi0 : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  have hp := integrable_density_rpow hd hρ
  have hmi : Integrable fun x => Kinetic.fermiMu d (ρ x) * ρ x := by
    refine (hp.const_mul (((2 * Real.pi) ^ 2)⁻¹ * ((1 + (2 : ℝ) / d) * tfConst d 1))).congr
      (.of_forall fun x => ?_)
    simp only
    rw [mul_assoc, fermiMu_mul_units hd1 (hρ.nonneg x), inv_mul_cancel_left₀ hpi0]
  have hmB : (2 * Real.pi) ^ 2 * ∫ x, Kinetic.fermiMu d (ρ x) * ρ x =
      (1 + (2 : ℝ) / d) * B 1 ρ := by
    rw [B, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => (fermiMu_mul_units hd1 (hρ.nonneg x)).symm)
  have hLi : Integrable fun x => Kinetic.cLag d (Kinetic.fermiMu d (ρ x)) := by
    refine (hp.const_mul (((2 * Real.pi) ^ 2)⁻¹ * ((2 : ℝ) / d * tfConst d 1))).congr
      (.of_forall fun x => ?_)
    simp only
    rw [mul_assoc, cLag_units hd1 (hρ.nonneg x), inv_mul_cancel_left₀ hpi0]
  have hLB : (2 * Real.pi) ^ 2 * ∫ x, Kinetic.cLag d (Kinetic.fermiMu d (ρ x)) =
      (2 : ℝ) / d * B 1 ρ := by
    rw [B, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => (cLag_units hd1 (hρ.nonneg x)).symm)
  have hL0 : 0 ≤ ∫ x, Kinetic.cLag d (Kinetic.fermiMu d (ρ x)) :=
    integral_nonneg fun x => cLag_nonneg (fermiMu_nonneg (hρ.nonneg x))
  -- integrals against the effective potential
  have key {R : Rd d → ℝ} (hRm : Measurable R) (hR : ∀ x, R x ^ 2 ≤ 2 * ρ x) :
      ∫⁻ x, effPotE r x * ENNReal.ofReal (R x ^ 2) =
        ENNReal.ofReal (∫ x, effPot r x * R x ^ 2) := by
    have h0 (x : Rd d) : 0 ≤ effPot r x * R x ^ 2 :=
      mul_nonneg (effPot_nonneg r x) (sq_nonneg _)
    have hi : Integrable fun x => effPot r x * R x ^ 2 :=
      (hmi.const_mul 6).mono' (hem.mul (hRm.pow_const 2)).aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
          have h3 := mul_le_mul (hle x) (hR x) (sq_nonneg _)
            (mul_nonneg (by norm_num) (fermiMu_nonneg (hρ.nonneg x)))
          linarith)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (effPot_nonneg r x), ofReal_effPot hd1 hr0]
  refine ⟨fun x => (2 * Real.pi) ^ 2 * effPot r x, hem.const_mul _, fun x => ?_, fun x => ?_, ?_,
    fun s hs n W hWm hWG hWρ hfin => ?_⟩
  · rw [fermiMu_units hd1 (hρ.nonneg x), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hge x) hpi
  · rw [fermiMu_units hd1 (hρ.nonneg x), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle x) hpi
  · -- the cost of the effective potential on the density itself
    have h3 := h₁ r hrm hr0 hρ.sqrt_memLp
    rw [key hrm fun x => by rw [hrs]; linarith [hρ.nonneg x], hD, ← ENNReal.ofReal_mul hC₁,
      ← ENNReal.ofReal_add (integral_nonneg fun x => mul_nonneg (effPot_nonneg r x) (sq_nonneg _))
        (mul_nonneg hC₁ hP0)] at h3
    simp_rw [hrs] at h3
    rw [← ofReal_integral_eq_lintegral_ofReal hmi (.of_forall fun x =>
      mul_nonneg (fermiMu_nonneg (hρ.nonneg x)) (hρ.nonneg x)), ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (integral_nonneg fun x => mul_nonneg (effPot_nonneg r x) (hρ.nonneg x))
          (mul_nonneg hC₁ hP0))] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hpi
    rw [hmB] at h4
    simp_rw [mul_assoc ((2 * Real.pi) ^ 2) (effPot r _)]
    rw [integral_const_mul]
    nlinarith [mul_nonneg hC₂ hP0]
  · -- the linear bound for the field
    have hs0 : 0 ≤ 1 + s := by linarith [(abs_le.1 (hs.trans (sMax_le d))).1]
    have ha : 0 ≤ (1 + s) ^ (1 + (d : ℝ) / 2) := Real.rpow_nonneg hs0 _
    have hW2 : MemLp W 2 volume := by
      refine (hρ.sqrt_memLp.const_mul √2).mono hWm.aestronglyMeasurable (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.sqrt_mul zero_le_two]
      exact Real.le_sqrt_of_sq_le (hWρ x)
    have h3 := h₂ r hrm hr0 hρ.sqrt_memLp s hs (Fin n) (fieldFam hW2) (fun x => ‖W x‖)
      (isBessel_fieldFam hW2 hWG) hWm.norm (fun x => norm_nonneg _)
      (fun x => by rw [hrs]; exact hWρ x) (tsum_fieldFam hW2)
    have hI0 : 0 ≤ ∫ x, effPot r x * ‖W x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (effPot_nonneg r x) (sq_nonneg _)
    rw [key hWm.norm hWρ, tsum_dirichlet_fieldFam, hD] at h3
    simp_rw [hrs] at h3
    rw [← ofReal_integral_eq_lintegral_ofReal hLi (.of_forall fun x =>
      cLag_nonneg (fermiMu_nonneg (hρ.nonneg x))), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₂,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    simp_rw [mul_assoc ((2 * Real.pi) ^ 2) (effPot r _)]
    rw [integral_const_mul, ← hLB]
    have h5 : 0 ≤ (2 * Real.pi) ^ 2 * C₁ * P := by positivity
    linarith

end Determinant
