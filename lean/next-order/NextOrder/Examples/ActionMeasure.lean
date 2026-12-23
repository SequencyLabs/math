module

public import NextOrder.Dynamics.Nodes

/-!
# The measure `ν` of Section 9

`Ex.isRajchman_iff` (node X37): the statement file defines `ν` as the image of `(2π)^{-d} ω² 1_𝒵 σ`
under the action, and the Rajchman property contains the finiteness of `ν`.  For admissible
potentials this is the same as `ActRaj`: `∫_𝒵 ω² e^{iξS} dσ → 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Ex

variable {d : ℕ} {g : Geom} {W : Pos d → ℝ}

theorem aemeasurable_actionWeight (hW : IsPotential W) :
    AEMeasurable (fun z => ENNReal.ofReal (cPi d * frequency W z ^ 2))
      ((liouville g W).restrict (closedPts W)) :=
  (((Dyn.aemeasurable_frequency hW).pow_const 2).const_mul _).ennreal_ofReal

/-- `ν` is a finite measure. -/
theorem isFiniteMeasure_actionMeasure (hd : 2 ≤ d) (hW : Adm g W) :
    IsFiniteMeasure (actionMeasure g W) := by
  have h : ∫⁻ z in closedPts W, ENNReal.ofReal (cPi d * frequency W z ^ 2) ∂liouville g W ≠ ⊤ := by
    simp only [ENNReal.ofReal_mul (Dyn.cPi_pos d).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Dyn.setting_of_adm hd hW).fin
  have := isFiniteMeasure_withDensity h
  exact Measure.isFiniteMeasure_map _ _

/-- The Fourier transform of `ν`. -/
theorem integral_actionMeasure (hW : IsPotential W) (ξ : ℝ) :
    ∫ a, cexp (I * ξ * a) ∂actionMeasure g W = (cPi d : ℂ) *
      ∫ z in closedPts W, (frequency W z ^ 2 : ℂ) * cexp (I * ξ * action W z) ∂liouville g W := by
  have hS : AEMeasurable (action W) (((liouville g W).restrict (closedPts W)).withDensity
      fun z => ENNReal.ofReal (cPi d * frequency W z ^ 2)) :=
    (Dyn.aemeasurable_action (g := g) hW).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [actionMeasure, integral_map hS (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_actionWeight hW)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h0 : 0 ≤ cPi d * frequency W z ^ 2 := mul_nonneg (Dyn.cPi_pos d).le (sq_nonneg _)
  simp only [ENNReal.toReal_ofReal h0, Complex.real_smul]
  push_cast; ring

/-- X37.  The normalisation of `ν`. -/
theorem isRajchman_iff (hd : 2 ≤ d) (hW : Adm g W) :
    IsRajchman (actionMeasure g W) ↔ ActRaj g W := by
  have hc : (cPi d : ℂ) ≠ 0 := by exact_mod_cast (Dyn.cPi_pos d).ne'
  rw [IsRajchman, and_iff_right (isFiniteMeasure_actionMeasure hd hW), ActRaj]
  simp only [integral_actionMeasure hW.toIsPotential]
  constructor
  · intro h
    have h1 := h.const_mul (cPi d : ℂ)⁻¹
    simpa only [mul_zero, inv_mul_cancel_left₀ hc] using h1
  · intro h
    have h1 := h.const_mul (cPi d : ℂ)
    simpa only [mul_zero] using h1

end NextOrder.Ex
