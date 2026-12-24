/-
The proof of the second statement of the sharp bound.
-/
module

public import Determinant.Sanity.PC5584
public import Determinant.Sharp

/-!
# The sharp bound, stated a second time

`SharpStatement` in `Determinant/SecondStatement.lean` is the sharp bound, written with Mathlib only.
`sharpStatement_holds` proves it from `Determinant.sharpHeadline`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant.PC5584

open MeasureTheory
open scoped ENNReal NNReal
open Kinetic.Textbook

variable {d q N : ℕ}

/-- From a determinant with the density `max ρ 0` and a bound between real numbers to the bound for
`T_S` in `[0, ∞]`. -/
theorem TS_le_of_isSlater {ρ : Rd d → ℝ} {g : Rd d → Rd d} (h : IsDensity N ρ g) {K C : ℝ}
    (hK : 0 ≤ K) {ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d))}
    (hψ : IsSlater ψ fun x => max (ρ x) 0) (hT : slaterKinetic ψ ≠ ⊤)
    (hle : (slaterKinetic ψ).toReal ≤
      K * B q (fun x => max (ρ x) 0) + C * ∑ j, ∫ x, g x j ^ 2) :
    TS q N ρ ≤ ENNReal.ofReal (K * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d) *
        (∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + (2 : ℝ) / d)) +
      C.toNNReal * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  obtain ⟨h0, -, hg, -, -⟩ := h
  have hmax : (fun x => max (ρ x) 0) =ᵐ[volume] ρ := h0.mono fun x hx => max_eq_left hx
  have hψ' : IsSlater ψ ρ := by
    refine ⟨hψ.orthonormal, ?_⟩
    filter_upwards [hψ.density, hmax] with x h1 h2
    rw [h1, h2]
  rw [sum_integral_sq_eq hg] at hle
  have hP : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  have hc := cTF_nonneg d
  have hK' : 0 ≤ K * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d := by positivity
  have h3 : TS q N ρ ≤ ENNReal.ofReal (K * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d *
      (∫ x, max (ρ x) 0 ^ (1 + (2 : ℝ) / d)) + C.toNNReal * ∫ x, ‖g x‖ ^ 2) := by
    rw [TS_eq]
    calc 1 / 2 * slaterInf q N ρ ≤ 1 / 2 * slaterKinetic ψ := by
          gcongr
          exact iInf₂_le ψ hψ'
      _ = ENNReal.ofReal (1 / 2 * (slaterKinetic ψ).toReal) := by
          rw [ENNReal.ofReal_mul (by norm_num), ← h2, ENNReal.ofReal_toReal hT]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : C * ∫ x, ‖g x‖ ^ 2 ≤ (C.toNNReal : ℝ) * ∫ x, ‖g x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) hP
          have h5 : 0 ≤ (C.toNNReal : ℝ) * ∫ x, ‖g x‖ ^ 2 := by positivity
          rw [B, tfConst_eq_cTF] at hle
          linarith
  refine h3.trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · rw [ENNReal.ofReal_mul hK']
    gcongr
    refine (ofReal_integral_le fun x => by positivity).trans (le_of_eq ?_)
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by positivity), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le]
  · rw [ENNReal.ofReal_mul C.toNNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
    refine (ofReal_integral_le fun x => sq_nonneg _).trans (le_of_eq ?_)
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The second statement of the sharp bound holds**, by `Determinant.sharpHeadline`. -/
theorem sharpStatement_holds : SharpStatement := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨C, hC⟩ := sharpHeadline.1 d hd
    refine ⟨C.toNNReal, fun q hq N hN ρ g h => ?_⟩
    obtain ⟨ψ, hψ, hT, hle⟩ := hC q hq N hN _ _ (admissible_max h.2.1 h.2.2.1 h.2.2.2.1)
      ((integral_congr_ae (h.1.mono fun x hx => max_eq_left hx)).trans h.2.2.2.2)
    refine TS_le_of_isSlater h (by positivity) hψ hT (hle.trans ?_)
    have h1 : 0 ≤ ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q fun x => max (ρ x) 0 := by
      have h2 : 0 ≤ ∫ x, max (ρ x) 0 ^ (1 + (2 : ℝ) / d) := integral_nonneg fun x => by positivity
      have h3 := cTF_nonneg d
      rw [B, tfConst_eq_cTF]
      positivity
    have h2 := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) h1
    linarith
  · obtain ⟨C, hC⟩ := sharpHeadline.2 d hd
    refine ⟨C.toNNReal, fun q hq N hN ρ g h => ?_⟩
    obtain ⟨ψ, hψ, hT, hle⟩ := hC q hq N hN _ _ (admissible_max h.2.1 h.2.2.1 h.2.2.2.1)
      ((integral_congr_ae (h.1.mono fun x hx => max_eq_left hx)).trans h.2.2.2.2)
    simpa only [one_mul] using
      TS_le_of_isSlater h zero_le_one hψ hT (hle.trans_eq (by rw [one_mul]))

end Determinant.PC5584
