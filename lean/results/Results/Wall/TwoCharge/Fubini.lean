import Results.Wall.Defs

/-! Fubini for a nonnegative kernel with known mass, times an integrable function. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoCharge

variable {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]

/-- `(z, x) ↦ f z x * w x` is integrable if `f ≥ 0` has bounded mass `c x` in `z`. -/
theorem integrable_mass_mul (f : E3 → X → ℝ) (hfm : Measurable fun p : E3 × X => f p.1 p.2)
    (hf0 : ∀ z x, 0 ≤ f z x) (hfi : ∀ x, Integrable fun z => f z x) {c : X → ℝ}
    (hc : ∀ x, ∫ z, f z x = c x) (hcm : Measurable c) {C : ℝ} (hC : ∀ x, |c x| ≤ C)
    {w : X → ℂ} (hw : Integrable w) :
    Integrable (fun p : E3 × X => (f p.1 p.2 : ℂ) * w p.2) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : E3 × X => (f p.1 p.2 : ℂ) * w p.2)
      (volume.prod volume) :=
    (Complex.measurable_ofReal.comp hfm).aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
  · have h1 : Integrable (fun z : E3 => (f z x : ℂ)) := (hfi x).ofReal
    dsimp only
    exact h1.mul_const (w x)
  dsimp only
  have e : (fun x => ∫ z, ‖(f z x : ℂ) * w x‖) = fun x => c x * ‖w x‖ := by
    funext x
    have e2 : (fun z => ‖(f z x : ℂ) * w x‖) = fun z => f z x * ‖w x‖ := by
      funext z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 z x)]
    rw [e2, integral_mul_const, hc]
  rw [e]
  refine hw.norm.bdd_mul (c := C) hcm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC x

/-- Integrating `∫ f z x * w x dx` in `z` replaces `f` by its mass. -/
theorem integral_mass_mul (f : E3 → X → ℝ) (hfm : Measurable fun p : E3 × X => f p.1 p.2)
    (hf0 : ∀ z x, 0 ≤ f z x) (hfi : ∀ x, Integrable fun z => f z x) {c : X → ℝ}
    (hc : ∀ x, ∫ z, f z x = c x) (hcm : Measurable c) {C : ℝ} (hC : ∀ x, |c x| ≤ C)
    {w : X → ℂ} (hw : Integrable w) :
    Integrable (fun z => ∫ x, (f z x : ℂ) * w x) ∧
      ∫ z, ∫ x, (f z x : ℂ) * w x = ∫ x, (c x : ℂ) * w x := by
  have h := integrable_mass_mul f hfm hf0 hfi hc hcm hC hw
  refine ⟨h.integral_prod_left, ?_⟩
  rw [integral_integral_swap h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_mul_const, integral_complex_ofReal, hc]

end Results.Wall.TwoCharge
