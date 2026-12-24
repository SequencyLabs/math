/-
From orthonormal functions with an almost correct density back to a state.
-/
module

public import Determinant.Angle
public import Determinant.NextState.Slack

/-!
# Back to a state

The field `(cos t √ρ S/|S|, sin t Y)` has exactly the density `ρ` and a Gram matrix at most one.
It has at least `N^(1/3)` fractional occupation numbers, and its slack is smaller than before.

* `Determinant/NextState/Field.lean`: the field `nextF` and its Gram form;
* `Determinant/NextState/Mass.lean`: the slack mass;
* `Determinant/NextState/Pointwise.lean`: pointwise bound of the slack density;
* `Determinant/NextState/Moment.lean`: the 12th moment of the relative slack density;
* `Determinant/NextState/Kernel.lean`, `Determinant/NextState/Potential.lean`: the potential energy
  of the slack;
* `Determinant/NextState/Bounds.lean`, `Determinant/NextState/Exponents.lean`,
  `Determinant/NextState/Slack.lean`: powers of `N`;
* this file: rotation to a state.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

/-- **Back to a state.** -/
theorem exists_next_state {d : ℕ} (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (X : ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ), IsRound A N ρ G X S e k → 0 ≤ X →
        X ≤ A * (N : ℝ) ^ (-3 : ℝ) →
        ∃ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam ∧
          energy W ≤ ENNReal.ofReal (B 1 ρ + C * errJ N ρ G) ∧
          (N : ℝ) ^ ((1 : ℝ) / 3) ≤ frac lam ∧
          slackMoment ρ lam W ≤ C * (N : ℝ) ^ (-2 : ℝ) * (X + (N : ℝ) ^ (-7 : ℝ)) ∧
          ∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2 ≤
            C * (N : ℝ) ^ ((1 : ℝ) / 6) * errJ N ρ G := by
  obtain ⟨C₁, hC₁, h1⟩ := energy_cut_le d A hA
  obtain ⟨C₂, N₁, hC₂, h2⟩ := exists_source_cut hd (1 / 16) (by norm_num) (by norm_num) A hA
  obtain ⟨C₃, hC₃, h3⟩ := exists_farInt_le hd
  obtain ⟨N₂, h4⟩ := exists_isLarge A
  have ht : 0 ≤ (tfConst d 1)⁻¹ := inv_nonneg.2 tfConst_nonneg
  set f : ℝ := C₃ * (C₁ + C₂ + 1) with hf
  have hf0 : 0 ≤ f := by positivity
  set M : ℝ := momentConst.toReal * (2 ^ 11 * (A + 1)) with hM
  have hM0 : 0 ≤ M := mul_nonneg ENNReal.toReal_nonneg (by positivity)
  set P : ℝ := potConst d A (A + (tfConst d 1)⁻¹) f with hP
  have hP0 : 0 ≤ P := potConst_nonneg d A (add_nonneg hA ht) hf0
  obtain ⟨C, hC0, hCE, hCM, hCP⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₁ + C₂ ≤ C ∧ M ≤ C ∧ P ≤ C :=
    ⟨C₁ + C₂ + M + P, by positivity, by linarith, by linarith, by linarith⟩
  refine ⟨C, max N₁ N₂, hC0,
    fun N hN hN1 ρ G hD X S e k h hX0 hX => ?_⟩
  have hL := h4 N ((le_max_right _ _).trans hN) hN1
  obtain ⟨n, Y, hYm, hYn, hYG, hYE⟩ := h2 N ((le_max_left _ _).trans hN) hN1 ρ G hD X S e k h
  have hY : IsAux ρ Y := ⟨hYm, hYn, hYG⟩
  have hJ := hD.errJ_nonneg
  have hB : 0 ≤ B 1 ρ := B_nonneg 1 hD.admissible.nonneg
  -- the energy of the new field
  have hE : energy (nextF ρ S e k Y) ≤ ENNReal.ofReal (B 1 ρ + (C₁ + C₂) * errJ N ρ G) := by
    rw [energy_nextF]
    refine (add_le_add (h1 N hN1 ρ G hD X S e k h) hYE).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  -- rotation to a state
  obtain ⟨O, lam, hW, hWE, hWs, hWm, hWi⟩ := exists_rotation_isState (h.measurable_nextF hD hY)
    (h.memLp_nextF hD hY) (h.norm_nextF hD hY) (h.gram_nextF_le hD hY)
  have hfrac : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ frac lam :=
    (h.rpow_le_slackMass hD hY hN1 hL.tau).trans hWm.le
  have hfar : farInt ρ (nextF ρ S e k Y) ≤
      ENNReal.ofReal (f * ((N : ℝ) ^ ((1 : ℝ) / 3) * errJ N ρ G)) := by
    have h5 := h3 N hN1 ρ G hD _ _ lam hW (C₁ + C₂) (by positivity) (hWE.trans_le hE)
    simpa only [farInt, kerFar, hWi] using h5
  refine ⟨N + n, fun x => O (nextF ρ S e k Y x), lam, hW, ?_, hfrac, ?_, ?_⟩
  · refine (hWE.trans_le hE).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h5 : (frac lam)⁻¹ ^ 6 ≤ (N : ℝ) ^ (-2 : ℝ) := by
      have h6 : ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ^ 6 = (N : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_neg hN0.le, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        norm_num
      have h7 : 0 < frac lam := (by positivity : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)).trans_le hfrac
      rw [← h6]
      gcongr
    have h7 : 0 ≤ X + (N : ℝ) ^ (-7 : ℝ) := add_nonneg hX0 (by positivity)
    simp only [slackMoment, ← hWs]
    calc _ ≤ (N : ℝ) ^ (-2 : ℝ) * (M * (X + (N : ℝ) ^ (-7 : ℝ))) :=
          mul_le_mul h5 (h.integral_slackDens_pow_le hD hY hL hA hX0 hX)
            (integral_nonneg fun x => mul_nonneg (hD.admissible.nonneg x)
              (pow_nonneg (div_nonneg (h.slackDens_nextF_nonneg hD hY x)
                (hD.admissible.nonneg x)) 12)) (by positivity)
      _ = M * (N : ℝ) ^ (-2 : ℝ) * (X + (N : ℝ) ^ (-7 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  · simp only [← hWs]
    refine (h.integral_rpow_mul_slackDens_le hd hD hY hL hA hX0 hX hf0 hfar).trans ?_
    gcongr

end Determinant
