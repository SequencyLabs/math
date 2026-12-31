import Results.Wall.Fields.Bridge

/-! Package A1: a spinor orbital as a function of position and spin. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
open D69N (E3 Pos Spin AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.FieldsAux

/-- Fixing the spin is a measurable embedding. -/
theorem measurableEmbedding_pt (t : Fin 2) : MeasurableEmbedding fun y : E3 => ((y, t) : X1) :=
  MeasurableEmbedding.of_measurable_inverse (g := Prod.fst) (by fun_prop)
    (by
      have e : Set.range (fun y : E3 => ((y, t) : X1)) = Prod.snd ⁻¹' {t} := by
        ext z
        constructor
        · rintro ⟨y, rfl⟩; rfl
        · intro h; exact ⟨z.1, Prod.ext rfl (Eq.symm h)⟩
      rw [e]
      exact measurable_snd (measurableSet_singleton _))
    measurable_fst fun _ => rfl

/-- `mu1` as a sum over the spin. -/
theorem mu1_sum : mu1 = Measure.sum fun t : Fin 2 => Measure.map (fun y : E3 => (y, t)) volume := by
  unfold mu1 Measure.count
  rw [Measure.prod_sum_right]
  simp only [Measure.prod_dirac]

/-- Almost everywhere for `mu1`. -/
theorem ae_mu1_iff {p : X1 → Prop} : (∀ᵐ z ∂mu1, p z) ↔ ∀ t : Fin 2, ∀ᵐ y : E3, p (y, t) := by
  rw [mu1_sum, Measure.ae_sum_iff]
  exact forall_congr' fun t => (measurableEmbedding_pt t).ae_map_iff

/-- Fixing the spin preserves null sets. -/
theorem qmp_pt (t : Fin 2) :
    QuasiMeasurePreserving (fun y : E3 => ((y, t) : X1)) volume mu1 := by
  refine ⟨(measurableEmbedding_pt t).measurable.aemeasurable, ?_⟩
  rw [mu1_sum]
  exact (Measure.le_sum (fun t : Fin 2 => Measure.map (fun y : E3 => ((y, t) : X1)) volume)
    t).absolutelyContinuous

/-- Fixing the spin keeps `L²`. -/
theorem memLp_pt {F : X1 → ℂ} (hF : MemLp F 2 mu1) (t : Fin 2) :
    MemLp (fun y : E3 => F (y, t)) 2 volume := by
  have h : Measure.map (fun y : E3 => ((y, t) : X1)) volume ≤ mu1 := by
    conv_rhs => rw [mu1_sum]
    exact Measure.le_sum (fun t : Fin 2 => Measure.map (fun y : E3 => ((y, t) : X1)) volume) t
  exact (hF.mono_measure h).comp_measurePreserving
    ⟨(measurableEmbedding_pt t).measurable, rfl⟩

/-- The integral over `mu1`. -/
theorem integral_mu1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X1 → E}
    (hF : Integrable F mu1) : ∫ z, F z ∂mu1 = ∑ t : Fin 2, ∫ y, F (y, t) := by
  rw [integral_prod_symm F hF, integral_count]

/-- `(y, t) ↦ f(y)_t`. -/
def orbFun (f : Orbital) (z : X1) : ℂ := (f z.1) z.2

/-- An orbital is square integrable on positions and spins. -/
theorem memLp_orbFun (f : Orbital) : MemLp (orbFun f) 2 mu1 := by
  have hm : StronglyMeasurable (orbFun f) := by
    refine (measurable_from_prod_countable_left fun t => ?_).stronglyMeasurable
    exact ((EuclideanSpace.proj (𝕜 := ℂ) t).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable f)).measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (integrable_prod_iff' (hm.norm.pow 2).aestronglyMeasurable).2 ⟨?_, .of_finite⟩
  exact Eventually.of_forall fun t =>
    (memLp_two_iff_integrable_sq_norm (memLp_component f t).aestronglyMeasurable).1
      (memLp_component f t)

/-- A spinor orbital as a function on `ℝ³ × {±1/2}`. -/
def orb (f : Orbital) : Lp ℂ 2 mu1 := (memLp_orbFun f).toLp _

/-- `orb f` as a function. -/
theorem orb_ae (f : Orbital) : (orb f : X1 → ℂ) =ᵐ[mu1] orbFun f := (memLp_orbFun f).coeFn_toLp

/-- `orb f` at a fixed spin. -/
theorem orb_ae_pt (f : Orbital) (t : Fin 2) :
    ∀ᵐ y : E3, (orb f : X1 → ℂ) (y, t) = (f y) t :=
  ae_mu1_iff.1 (orb_ae f) t

/-- `orb` is linear. -/
theorem orb_add_smul (c : ℂ) (f g : Orbital) : orb (c • f + g) = c • orb f + orb g := by
  refine Lp.ext (ae_mu1_iff.2 fun t => ?_)
  filter_upwards [orb_ae_pt (c • f + g) t, orb_ae_pt f t, orb_ae_pt g t,
    (qmp_pt t).ae (Lp.coeFn_add (c • orb f) (orb g)), (qmp_pt t).ae (Lp.coeFn_smul c (orb f)),
    Lp.coeFn_add (c • f) g, Lp.coeFn_smul c f] with y h1 h2 h3 h4 h5 h6 h7
  rw [h1, h4, h6, Pi.add_apply, Pi.add_apply, h5, h7, Pi.smul_apply, Pi.smul_apply, h2, h3]
  simp

/-- `orb` preserves inner products. -/
theorem inner_orb (f g : Orbital) : (inner ℂ (orb f) (orb g) : ℂ) = inner ℂ f g := by
  rw [← sum_integral_component f g, L2.inner_def,
    integral_mu1 (L2.integrable_inner (𝕜 := ℂ) (orb f) (orb g))]
  refine Finset.sum_congr rfl fun t _ => integral_congr_ae ?_
  filter_upwards [orb_ae_pt f t, orb_ae_pt g t] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- `orb` preserves norms. -/
theorem norm_orb (f : Orbital) : ‖orb f‖ = ‖f‖ := by
  have h := inner_orb f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖orb f‖ ^ 2 = ‖f‖ ^ 2 := by
    have := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- `orb` is surjective. -/
theorem orb_surjective (G : Lp ℂ 2 mu1) : ∃ f : Orbital, orb f = G := by
  have h : MemLp (fun y : E3 => ∑ t : Fin 2,
      (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single t (1 : ℂ))) (G (y, t)))
      2 volume :=
    memLp_finsetSum _ fun t _ =>
      (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single t (1 : ℂ))).comp_memLp'
        (memLp_pt (Lp.memLp G) t)
  refine ⟨h.toLp _, Lp.ext (ae_mu1_iff.2 fun t => ?_)⟩
  filter_upwards [orb_ae_pt (h.toLp _) t, h.coeFn_toLp] with y h1 h2
  rw [h1, h2]
  simp [Fin.sum_univ_two]
  fin_cases t <;> simp

end Results.Wall.FieldsAux
