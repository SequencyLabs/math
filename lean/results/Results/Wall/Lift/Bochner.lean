import Results.Wall.Lift.Curry

/-! Package A38: an integral of `L²(Y)`-valued functions is taken pointwise. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Results.Wall.LiftAux

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

/-- `(∫ θ x • G x) y = ∫ θ x * g (x, y)` for almost every `y`. -/
theorem ae_integral_smul_apply {θ : X → ℂ} (hθ : MemLp θ 2 μ) {G : X → Lp ℂ 2 ν}
    (hG : MemLp G 2 μ) {g : X × Y → ℂ} (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (G x : Y → ℂ) y = g (x, y)) :
    Integrable (fun x => θ x • G x) μ ∧
      ∀ᵐ y ∂ν, ((∫ x, θ x • G x ∂μ : Lp ℂ 2 ν) : Y → ℂ) y = ∫ x, θ x * g (x, y) ∂μ := by
  have hint : Integrable (fun x => θ x • G x) μ := by
    have h1 : MemLp (θ • G) 1 μ := hθ.smul hG
    exact memLp_one_iff_integrable.1 h1
  refine ⟨hint, ?_⟩
  -- `g` is square integrable on the product
  have hg2 : MemLp g 2 (μ.prod ν) := by
    refine (FieldsAux.memLp_two_iff_lintegral hg).2 ?_
    rw [lintegral_prod _ (hg.eNorm.pow_const 2)]
    have e : ∫⁻ x, ∫⁻ y, ‖g (x, y)‖ₑ ^ 2 ∂ν ∂μ = ∫⁻ x, ‖G x‖ₑ ^ 2 ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [h] with x hx
      rw [Lp.eNorm_def, FieldsAux.sq_eLpNorm (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hx] with y hy
      rw [hy]
    rw [e, ← FieldsAux.sq_eLpNorm hG.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hG.eLpNorm_lt_top
  -- integrability on sets of finite measure
  have hprod : ∀ B : Set Y, MeasurableSet B → ν B < ∞ →
      Integrable (fun q : X × Y => θ q.1 * g q) (μ.prod (ν.restrict B)) := by
    intro B _ hB
    have : IsFiniteMeasure (ν.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have h1 : MemLp (fun q : X × Y => θ q.1) 2 (μ.prod (ν.restrict B)) := hθ.comp_fst _
    have h2 : MemLp g 2 (μ.prod (ν.restrict B)) := by
      refine hg2.mono_measure ?_
      have e : μ.prod (ν.restrict B) = (μ.prod ν).restrict (Set.univ ×ˢ B) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [e]
      exact Measure.restrict_le_self
    exact h1.integrable_mul h2
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun B _ hB => ?_) (fun B hBm hB => ?_)
    (fun B hBm hB => ?_)
  · have : IsFiniteMeasure (ν.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp _).restrict B).integrable one_le_two
  · exact (hprod B hBm hB).integral_prod_right
  · have e1 : ∀ f : Lp ℂ 2 ν, ∫ y in B, (f : Y → ℂ) y ∂ν
        = inner ℂ (indicatorConstLp 2 hBm hB.ne (1 : ℂ)) f := fun f =>
      (L2.inner_indicatorConstLp_one hBm hB.ne f).symm
    rw [e1, ← integral_inner hint]
    have e2 : ∫ x, inner ℂ (indicatorConstLp 2 hBm hB.ne (1 : ℂ)) (θ x • G x) ∂μ
        = ∫ x, ∫ y in B, θ x * g (x, y) ∂ν ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      rw [inner_smul_right, ← e1, ← integral_const_mul]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hx] with y hy
      rw [hy]
    rw [e2]
    exact integral_integral_swap (hprod B hBm hB)

end Results.Wall.LiftAux
