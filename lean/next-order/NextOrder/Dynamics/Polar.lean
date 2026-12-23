module

public import NextOrder.Defs

/-!
# Polar coordinates in `ℝ^d`

`measurePreserving_polar`: the map `(ζ,r) ↦ r ζ` carries `dζ ⊗ r^{d-1} dr` to Lebesgue measure.  The
integral formulas follow.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ}

theorem sphMeas_univ (d : ℕ) :
    sphMeas d univ = d * volume (Metric.ball (0 : Pos d) 1) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]

/-- The map `(ζ,r) ↦ r ζ` carries `dζ ⊗ r^{d-1} dr` to Lebesgue measure on `ℝ^d`. -/
theorem measurePreserving_polar (hd : 0 < d) :
    MeasurePreserving (fun y : Sph d × Ioi (0 : ℝ) => (y.2 : ℝ) • (y.1 : Pos d))
      ((sphMeas d).prod (Measure.volumeIoiPow (d - 1))) volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Pos d))).symm
    (homeomorphUnitSphereProd (Pos d)).toMeasurableEquiv
  rw [finrank_euclideanSpace_fin] at h1
  have h2 : MeasurePreserving (Subtype.val : ({0}ᶜ : Set (Pos d)) → Pos d)
      (volume.comap Subtype.val) volume := by
    refine ⟨measurable_subtypeVal, ?_⟩
    rw [map_comap_subtypeVal (measurableSet_singleton _).compl]
    exact Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff])
  convert h2.comp h1 using 1
  funext y; rfl

/-- Integration in polar coordinates, with values in `[0,∞]`. -/
theorem lintegral_polar (hd : 0 < d) {f : Pos d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p = ∫⁻ ζ : Sph d, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) * f (r • (ζ : Pos d))) ∂sphMeas d := by
  have hP := measurePreserving_polar hd
  have hc : Measurable fun y : Sph d × Ioi (0 : ℝ) => f ((y.2 : ℝ) • (y.1 : Pos d)) :=
    hf.comp hP.measurable
  rw [← hP.lintegral_comp hf, lintegral_prod _ hc.aemeasurable]
  refine lintegral_congr fun ζ => ?_
  have hm : Measurable fun r : Ioi (0 : ℝ) => f ((r : ℝ) • (ζ : Pos d)) :=
    hf.comp (by fun_prop)
  simp only
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    hm]
  exact lintegral_subtype_comap measurableSet_Ioi fun r : ℝ =>
    ENNReal.ofReal (r ^ (d - 1)) * f (r • (ζ : Pos d))

/-- Integration in polar coordinates for integrable functions. -/
theorem integral_polar (hd : 0 < d) {f : Pos d → ℝ} (hf : Integrable f) :
    ∫ p, f p = ∫ ζ : Sph d, (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f (r • (ζ : Pos d))) ∂sphMeas d := by
  have hP := measurePreserving_polar hd
  have h1 : Integrable (fun y : Sph d × Ioi (0 : ℝ) => f ((y.2 : ℝ) • (y.1 : Pos d)))
      ((sphMeas d).prod (Measure.volumeIoiPow (d - 1))) := hP.integrable_comp_of_integrable hf
  rw [← hP.map_eq, integral_map hP.measurable.aemeasurable (by rw [hP.map_eq]; exact hf.1),
    integral_prod _ h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_subtype_comap measurableSet_Ioi fun r : ℝ => r ^ (d - 1) * f (r • (ζ : Pos d))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _)]

end NextOrder.Dyn
