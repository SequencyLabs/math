/-
From a state to orthonormal functions: one application of the rounding lemma.
-/
module

public import Determinant.RoundStep.Cost
public import Determinant.RoundStep.Limit

/-!
# One rounding step

An almost optimal state with many fractional occupation numbers and little slack is replaced by
`N` orthonormal functions with almost the same density and energy.

The functions are `S = R lam^(-1/2) W`, where the matrix `R` with `N` orthonormal rows comes from
the rounding lemma.  The parts of the proof:

* `Determinant/RoundStep/Reduce.lean`: components with occupation number zero are dropped.
* `Determinant/RoundStep/Field.lean`: orthonormal components, the energy as a trace.
* `Determinant/RoundStep/Form.lean`: the relative error and the slack as quadratic forms.
* `Determinant/RoundStep/Static.lean`, `Determinant/RoundStep/Diff.lean`: the tests.
* `Determinant/RoundStep/Pot.lean`: the potential energy and a high moment of the error.
* `Determinant/RoundStep/OneT.lean`: the rounding lemma for one translation length.
* `Determinant/RoundStep/Limit.lean`: one matrix for a sequence of translation lengths.
* `Determinant/RoundStep/Cost.lean`: the cost of mixing two fields with the angle `mixAngle`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

/-- **From a state to orthonormal functions.** -/
theorem exists_round {d : ℕ} (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam →
        energy W ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G) → 1 ≤ frac lam →
        (√(frac lam))⁻¹ * ((∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
          (energy (slack lam W)).toReal) ≤ A * errJ N ρ G →
        ∃ (S : Rd d → Vec N) (e k : Rd d → ℝ),
          IsRound C N ρ G (slackMoment ρ lam W) S e k := by
  obtain ⟨K, hK, hstep⟩ := RoundStep.exists_frequently_step hd A hA
  have hb : 0 ≤ (tfConst d 1)⁻¹ := (inv_pos.2 (tfConst_one_pos hd)).le
  set b := (tfConst d 1)⁻¹
  refine ⟨(K + 2 * (A + b)) + 2 ^ 11 * (K + 1) + (32 * K + 256 * (A + 1)), by positivity,
    fun N hN ρ G hD n₀ W₀ lam₀ h₀ hEW₀ hf₀ hS₀ => ?_⟩
  have hρ := hD.admissible
  have hi := admissible_integrable hρ
  have hJ : 0 < errJ N ρ G := RoundStep.errJ_pos hd hN hD
  -- drop the components with occupation number zero
  obtain ⟨n, W, lam, hst, hpos, hfr, hEW, hEs, hsl⟩ :=
    RoundStep.exists_pos_state hD.measurable hρ.sqrt_memLp h₀ hf₀
  have h : RoundStep.PosState ρ W lam := ⟨hD.measurable, hρ.nonneg, hst, hpos, hfr ▸ hf₀⟩
  have hX : slackMoment ρ lam₀ W₀ = slackMoment ρ lam W := by
    rw [slackMoment, slackMoment, hfr]
    congr 1
    exact integral_congr_ae (hsl.mono fun x hx => by simp only [hx])
  have hS : RoundStep.kp lam * ((∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
      (energy (slack lam W)).toReal) ≤ A * errJ N ρ G := by
    rw [RoundStep.kp, hfr, hEs, integral_congr_ae (hsl.mono fun x hx => by
      simp only [hx] : _ =ᵐ[volume] fun x => ρ x ^ ((2 : ℝ) / d) * ‖slack lam₀ W₀ x‖ ^ 2)]
    exact hS₀
  rw [← hEW] at hEW₀
  have hE : energy W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEW₀
  have hWL := h.memLp hρ
  obtain ⟨R, hR, hR1, hR2, hR3, hR4⟩ := hstep N hN ρ G hD n W lam h hEW₀ hS
  have hm := h.measurable_qf (RoundStep.dev R lam)
  have hc := RoundStep.abs_qf_le h (RoundStep.dev R lam)
  have hX0 := RoundStep.slackMoment_pos hi h
  obtain ⟨hmi, hmo⟩ := RoundStep.moment_le hi h hm hc
  have hSs : RoundStep.kp lam * (energy (slack lam W)).toReal ≤ A * errJ N ρ G := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) h.kp_pos.le) hS
    exact integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (h.nonneg x) _) (sq_nonneg _)
  rw [hX]
  set J := errJ N ρ G
  refine ⟨RoundStep.mulF R (RoundStep.unc lam W),
    RoundStep.qf ρ lam W (RoundStep.dev R lam), RoundStep.rk ρ lam W,
    RoundStep.measurable_mulF R (RoundStep.measurable_unc hst.measurable), hm, h.measurable_rk,
    RoundStep.memLp_mulF R (RoundStep.memLp_unc hWL),
    RoundStep.gram_mulF hR (RoundStep.memLp_unc hWL) (RoundStep.gram_unc hst.gram hpos),
    h.rk_nonneg, h.rk_le_one, h.neg_one_le_qf R,
    fun x hx => RoundStep.PosState.qf_eq_zero _ hx, h.norm_mulF_sq R, ?_,
    RoundStep.integrable_pot hd hρ h hm hc, ?_, hmi, ?_, fun m f hf hfρ => ?_⟩
  · refine hR1.trans (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _))
    refine mul_le_mul_of_nonneg_right ?_ hJ.le
    have : 0 ≤ 2 * (A + b) + 2 ^ 11 * (K + 1) + (32 * K + 256 * (A + 1)) := by positivity
    linarith
  · have h1 := RoundStep.integral_pot_le hd hN hρ h hm hc
    have h2 := RoundStep.integral_rph_le hd hD h hS
    refine (h1.trans (add_le_add hR2 (mul_le_mul_of_nonneg_left h2 zero_le_two))).trans ?_
    have h3 : 0 ≤ (2 ^ 11 * (K + 1) + (32 * K + 256 * (A + 1))) * J := by positivity
    linarith
  · refine hmo.trans ?_
    have h3 : 0 ≤ (K + 2 * (A + b) + (32 * K + 256 * (A + 1))) * slackMoment ρ lam W := by
      positivity
    linarith
  · refine (RoundStep.cost_le hd hN hD h hE hK hSs hm hR4 hf hfρ).trans ?_
    refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
    refine mul_le_mul_of_nonneg_right ?_ hJ.le
    have : 0 ≤ K + 2 * (A + b) + 2 ^ 11 * (K + 1) := by positivity
    linarith

end Determinant
