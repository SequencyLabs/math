import Results.DiluteGas.Defs
import D69N.Route.Transport

/-! Package C15: a state moved by a rigid motion, and the law of one particle. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.AddBall

variable {q n : ℕ}

/-- The configuration seen from the frame `y ↦ c + O y`. -/
abbrev back (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) (x : Pos n) : Pos n :=
  D69N.pull (fun _ => O) (fun _ => c) 1 x

/-- The formula for `back`. -/
theorem back_apply (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) (x : Pos n) (j : Fin n) :
    back O c x j = O.symm (x j - c) := rfl

/-- `back` inverts the rigid motion. -/
theorem apply_back (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) (x : Pos n) (j : Fin n) :
    c + O (back O c x j) = x j := by
  rw [back_apply, O.apply_symm_apply, add_sub_cancel]

/-- The state moved by the rigid motion `y ↦ c + O y`. -/
def moved (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) (Ψ : (Fin n → Fin q) → Pos n → ℂ) :
    (Fin n → Fin q) → Pos n → ℂ := fun s x => Ψ s (back O c x)

/-- Change of variables for a weighted density of a moved state. -/
theorem integral_moved (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) (Ψ : (Fin n → Fin q) → Pos n → ℂ)
    (s : Fin n → Fin q) (W : Pos n → ℝ) :
    ∫ x, W x * ‖moved O c Ψ s x‖ ^ 2 = ∫ w, W (fun i => c + O (w i)) * ‖Ψ s w‖ ^ 2 := by
  rw [← D69N.integral_comp_pull (fun _ => O) (fun _ => c) 1
    (fun w => W (fun i => c + O (w i)) * ‖Ψ s w‖ ^ 2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h : (fun i => c + O (back O c x i)) = x := funext (apply_back O c x)
  simp only [h, moved]

/-- A moved state is a state. -/
theorem qstate_moved (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) {Ψ : (Fin n → Fin q) → Pos n → ℂ}
    (h : QState Ψ) : QState (moved O c Ψ) where
  smooth s := (h.smooth s).comp_pull _ _ _
  antisymm π s x := h.antisymm π s (back O c x)
  mass := by
    rw [← h.mass]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact D69N.integral_comp_pull (fun _ => O) (fun _ => c) 1 (fun w => ‖Ψ s w‖ ^ 2)

/-- A moved state lives in the moved ball. -/
theorem inSet_moved (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) {r : ℝ} {Ψ : (Fin n → Fin q) → Pos n → ℂ}
    (h : InSet (Metric.closedBall 0 r) Ψ) : InSet (Metric.closedBall c r) (moved O c Ψ) := by
  intro s x hx j
  have h1 := h s _ hx j
  rw [mem_closedBall_zero_iff, back_apply, O.symm.norm_map] at h1
  rwa [mem_closedBall_iff_norm]

/-- The square of a derivative of a test function is integrable. -/
theorem integrable_partialDeriv_sq {φ : Pos n → ℂ} (hφ : IsTestFunction φ) (j : Fin n)
    (a : Fin 3) : Integrable fun x => ‖partialDeriv φ j a x‖ ^ 2 := by
  have hc : Continuous (partialDeriv φ j a) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialDeriv φ j a) := hφ.2.fderiv_apply (𝕜 := ℝ) _
  have h2 : Continuous fun z : ℂ => ‖z‖ ^ 2 := continuous_norm.pow 2
  exact (h2.comp hc).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))

/-- The kinetic energy does not change under a rigid motion. -/
theorem kinS_moved (O : E3 ≃ₗᵢ[ℝ] E3) (c : E3) {φ : Pos n → ℂ} (hφ : IsTestFunction φ)
    (B : Finset (Fin n)) : kinS B (fun x => φ (back O c x)) = kinS B φ := by
  unfold kinS
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : IsTestFunction fun x => φ (back O c x) := hφ.comp_pull _ _ _
  rw [← integral_finsetSum _ fun a _ => integrable_partialDeriv_sq h1 j a,
    ← integral_finsetSum _ fun a _ => integrable_partialDeriv_sq hφ j a,
    ← D69N.integral_comp_pull (fun _ => O) (fun _ => c) 1
      (fun w => ∑ a, ‖partialDeriv φ j a w‖ ^ 2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h2 : ∀ a, partialDeriv (fun x => φ (back O c x)) j a x
      = ∑ b, (D69N.isoMat O a b : ℂ) * partialDeriv φ j b (back O c x) := fun a =>
    D69N.partialDeriv_comp_pull (hφ.1.differentiable (by simp)) (fun _ => O) (fun _ => c) 1 j a x
  simp only [h2]
  exact D69N.sum_norm_isoMat_mul_sq O _

/-! ## The law of one particle -/

/-- The density of particles of the state `Ψ`, as a measure on `ℝ³` of mass `n`. -/
def oneBody (Ψ : (Fin n → Fin q) → Pos n → ℂ) : Measure E3 :=
  ∑ s, ∑ i, (volume.withDensity fun x => ENNReal.ofReal (‖Ψ s x‖ ^ 2)).map (fun x => x i)

/-- The density of a state is integrable. -/
theorem integrable_sq {Ψ : (Fin n → Fin q) → Pos n → ℂ} (h : QState Ψ) (s : Fin n → Fin q) :
    Integrable fun x => ‖Ψ s x‖ ^ 2 := by
  have h2 : Continuous fun z : ℂ => ‖z‖ ^ 2 := continuous_norm.pow 2
  exact (h2.comp (h.smooth s).1.continuous).integrable_of_hasCompactSupport
    ((h.smooth s).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))

/-- A continuous weight times the density of a state is integrable. -/
theorem integrable_weight {Ψ : (Fin n → Fin q) → Pos n → ℂ} (h : QState Ψ) (s : Fin n → Fin q)
    {W : Pos n → ℝ} (hW : Continuous W) : Integrable fun x => W x * ‖Ψ s x‖ ^ 2 := by
  have h2 : Continuous fun z : ℂ => ‖z‖ ^ 2 := continuous_norm.pow 2
  have h3 : HasCompactSupport fun x => ‖Ψ s x‖ ^ 2 :=
    (h.smooth s).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact (hW.mul (h2.comp (h.smooth s).1.continuous)).integrable_of_hasCompactSupport h3.mul_left

/-- The law of one particle is a finite measure. -/
theorem isFiniteMeasure_oneBody {Ψ : (Fin n → Fin q) → Pos n → ℂ} (h : QState Ψ) :
    IsFiniteMeasure (oneBody Ψ) := by
  have h1 : ∀ s, IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (‖Ψ s x‖ ^ 2)) :=
    fun s => isFiniteMeasure_withDensity_ofReal (integrable_sq h s).hasFiniteIntegral
  unfold oneBody
  infer_instance

/-- Integrals against the law of one particle. -/
theorem integral_oneBody {Ψ : (Fin n → Fin q) → Pos n → ℂ} (h : QState Ψ) {g : E3 → ℝ}
    (hg : Continuous g) :
    ∫ y, g y ∂(oneBody Ψ) = ∑ s, ∫ x, (∑ i, g (x i)) * ‖Ψ s x‖ ^ 2 := by
  have hm : ∀ s, Measurable fun x => ENNReal.ofReal (‖Ψ s x‖ ^ 2) := fun s =>
    ((h.smooth s).1.continuous.norm.pow 2).measurable.ennreal_ofReal
  have he : ∀ (s : Fin n → Fin q) (i : Fin n),
      Integrable g ((volume.withDensity fun x => ENNReal.ofReal (‖Ψ s x‖ ^ 2)).map
        (fun x => x i)) := by
    intro s i
    rw [integrable_map_measure hg.aestronglyMeasurable (measurable_pi_apply i).aemeasurable,
      integrable_withDensity_iff (hm s) (.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact integrable_weight h s (hg.comp (continuous_apply i))
  unfold oneBody
  rw [integral_finsetSum_measure fun s _ => integrable_finsetSum_measure.2 fun i _ => he s i]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum_measure fun i _ => he s i]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ =>
    integrable_weight h s (W := fun x => g (x i)) (hg.comp (continuous_apply i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hm s)
      (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

/-- The mass of the law of one particle is the number of particles. -/
theorem measureReal_oneBody {Ψ : (Fin n → Fin q) → Pos n → ℂ} (h : QState Ψ) :
    (oneBody Ψ).real Set.univ = n := by
  have h1 := integral_oneBody h (g := fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, integral_const_mul] at h1
  rw [h1, ← Finset.mul_sum, h.mass, mul_one]

/-- The law of one particle has a density. -/
theorem oneBody_absolutelyContinuous (Ψ : (Fin n → Fin q) → Pos n → ℂ) :
    oneBody Ψ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  unfold oneBody
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.map_apply (measurable_pi_apply i) hA]
  refine withDensity_absolutelyContinuous _ _ ?_
  exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n => (volume : Measure E3))
    i).preimage_null h0

/-- No particle is outside the set that carries the state. -/
theorem ae_mem_oneBody {Ψ : (Fin n → Fin q) → Pos n → ℂ} {T : Set E3} (hT : MeasurableSet T)
    (s₁ : InSet T Ψ) : ∀ᵐ y ∂(oneBody Ψ), y ∈ T := by
  rw [ae_iff]
  change oneBody Ψ Tᶜ = 0
  unfold oneBody
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.map_apply (measurable_pi_apply i) hT.compl,
    withDensity_apply _ (measurable_pi_apply i hT.compl)]
  refine setLIntegral_eq_zero (measurable_pi_apply i hT.compl) fun x hx => ?_
  have : Ψ s x = 0 := by
    by_contra h
    exact hx (s₁ s x h i)
  simp [this]

end Results.DiluteGas.AddBall
