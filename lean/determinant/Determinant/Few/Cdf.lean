/-
The distribution function of `|g|² dx` in one coordinate.
-/
module

public import Determinant.Statement
public import Kinetic.Core.Difference
public import Mathlib.Probability.CDF

/-!
# The mass of `|g|²` to the left of a hyperplane

For `g ∈ L²(ℝ^d)` with `∫ |g|² = 1` let `law g i` be the law of the coordinate `x_i` under
`|g|² dx` and let `F` be its distribution function, `F(t) = ∫_{x_i ≤ t} |g|²`.

* `map_cdf`: a probability measure on `ℝ` with a continuous distribution function is mapped by it
  to the Lebesgue measure on `[0,1]`.
* `abs_cdf_law_sub_le`: if `a²` is a gradient constant of `g`, then `F` is Lipschitz with
  constant `2a`.
* `integral_comp_cdf`: `∫ |g|² Θ(F(x_i)) dx = ∫_0^1 Θ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kinetic (Pos diffSq IsGradConst)

namespace Determinant

/-- A continuous distribution function maps its measure to the Lebesgue measure on `[0,1]`. -/
theorem map_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (hc : Continuous (cdf ν)) :
    ν.map (cdf ν) = volume.restrict (Icc 0 1) := by
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · have h1 : cdf ν ⁻¹' Iic a = ∅ := by
      ext t
      simpa using ha.trans_le (cdf_nonneg ν t)
    have h2 : Iic a ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h3 h4
      linarith
    rw [h1, h2, measure_empty, measure_empty]
  rcases le_or_gt 1 a with ha1 | ha1
  · have h1 : cdf ν ⁻¹' Iic a = univ := by
      ext t
      simpa using (cdf_le_one ν t).trans ha1
    have h2 : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
      inter_eq_right.2 fun t ht => ht.2.trans ha1
    rw [h1, h2, measure_univ, Real.volume_Icc]
    simp
  have h2 : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h3, h4, -⟩
      exact ⟨h4, h3⟩
    · rintro ⟨h3, h4⟩
      exact ⟨h4, h3, h4.trans ha1.le⟩
  have hr {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : b ∈ range (cdf ν) :=
    mem_range_of_exists_le_of_exists_ge hc
      ((tendsto_cdf_atBot ν).eventually_le_const hb0).exists
      ((tendsto_cdf_atTop ν).eventually_const_le hb1).exists
  rw [h2, Real.volume_Icc, sub_zero]
  refine le_antisymm ?_ ?_
  · have h3 : ν.real (cdf ν ⁻¹' Iic a) ≤ a := by
      refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      rcases le_or_gt 1 b with hb1 | hb1
      · exact measureReal_le_one.trans hb1
      obtain ⟨s, rfl⟩ := hr (ha.trans_lt hb) hb1
      rw [cdf_eq_real]
      refine measureReal_mono fun t ht => ?_
      by_contra hts
      exact absurd (hb.trans_le (monotone_cdf ν (not_le.1 hts).le)) (not_lt.2 ht)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h3
  · rcases ha.eq_or_lt with rfl | ha0
    · simp
    obtain ⟨s, rfl⟩ := hr ha0 ha1
    rw [ofReal_cdf]
    exact measure_mono fun t ht => monotone_cdf ν ht

section Law

variable {d : ℕ} {g : Pos d → ℝ} {i : Fin d}

/-- The law of the coordinate `x_i` under the measure `|g|² dx`. -/
def law (g : Pos d → ℝ) (i : Fin d) : Measure ℝ :=
  (volume.withDensity fun x => ‖g x‖ₑ ^ 2).map fun x => x i

/-- The coordinates are measurable. -/
theorem measurable_coord (i : Fin d) : Measurable fun x : Pos d => x i := by fun_prop

/-- `|g|²` is almost everywhere measurable. -/
theorem aemeasurable_sq (hg : MemLp g 2 volume) :
    AEMeasurable (fun x => ‖g x‖ₑ ^ 2) (volume : Measure (Pos d)) :=
  hg.aestronglyMeasurable.eNorm.pow_const 2

/-- The law of a coordinate is a probability measure if `∫ |g|² = 1`. -/
theorem isProbabilityMeasure_law (h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1) (i : Fin d) :
    IsProbabilityMeasure (law g i) := by
  have : IsProbabilityMeasure ((volume : Measure (Pos d)).withDensity fun x => ‖g x‖ₑ ^ 2) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  exact inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- `law g i (-∞, t] = ‖1_{x_i ≤ t} g‖₂²`. -/
theorem law_Iic (hg : MemLp g 2 volume) (i : Fin d) (t : ℝ) :
    law g i (Iic t) = eLpNorm g 2 (volume.restrict {x | x i ≤ t}) ^ 2 := by
  have hs : MeasurableSet {x : Pos d | x i ≤ t} := measurable_coord i measurableSet_Iic
  rw [law, Measure.map_apply (measurable_coord i) measurableSet_Iic,
    withDensity_apply _ (measurable_coord i measurableSet_Iic),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable.restrict,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp [preimage]

/-- A translation in the direction `e_i` moves the half space. -/
theorem eLpNorm_shift (hg : MemLp g 2 volume) (i : Fin d) (t s : ℝ) :
    eLpNorm (fun x => g (x + s • EuclideanSpace.single i (1 : ℝ))) 2
      (volume.restrict {x | x i ≤ t}) = eLpNorm g 2 (volume.restrict {x | x i ≤ t + s}) := by
  have hs : MeasurableSet {x : Pos d | x i ≤ t + s} := measurable_coord i measurableSet_Iic
  have hp := (measurePreserving_add_right (volume : Measure (Pos d))
    (s • EuclideanSpace.single i (1 : ℝ))).restrict_preimage hs
  have he : (fun x : Pos d => x + s • EuclideanSpace.single i (1 : ℝ)) ⁻¹' {x | x i ≤ t + s} =
      {x | x i ≤ t} := by
    ext x
    simp
  rw [he] at hp
  exact eLpNorm_comp_measurePreserving hg.aestronglyMeasurable.restrict hp

/-- The root of the distribution function is Lipschitz (Minkowski's inequality). -/
theorem eLpNorm_halfspace_le (hg : MemLp g 2 volume) {a : ℝ≥0}
    (ha : IsGradConst g ((a : ℝ≥0∞) ^ 2)) (i : Fin d) (t s : ℝ) :
    eLpNorm g 2 (volume.restrict {x | x i ≤ t + s}) ≤
      eLpNorm g 2 (volume.restrict {x | x i ≤ t}) + ‖s‖ₑ * a := by
  have hz := ha (s • EuclideanSpace.single i (1 : ℝ))
  rw [Kinetic.diffSq_eq_eLpNorm_sq hg.aestronglyMeasurable, ← mul_pow,
    ENNReal.pow_le_pow_left_iff two_ne_zero] at hz
  have hn : ‖s • EuclideanSpace.single i (1 : ℝ)‖ₑ = ‖s‖ₑ := by
    simp [eNorm_smul, ← ofReal_norm (EuclideanSpace.single i (1 : ℝ))]
  rw [hn] at hz
  have hm := (Kinetic.aestronglyMeasurable_shift hg.aestronglyMeasurable
    (s • EuclideanSpace.single i (1 : ℝ))).sub hg.aestronglyMeasurable
  rw [← eLpNorm_shift hg i t s]
  calc _ = eLpNorm (g + fun x => g (x + s • EuclideanSpace.single i (1 : ℝ)) - g x) 2
        (volume.restrict {x | x i ≤ t}) := by
        congr 1
        ext x
        simp
    _ ≤ _ := eLpNorm_add_le one_le_two
    _ ≤ _ := by
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hz

/-- **The distribution function is Lipschitz**: `|F(s) - F(t)| ≤ 2 a |s - t|`. -/
theorem abs_cdf_law_sub_le (hg : MemLp g 2 volume) (h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1) {a : ℝ≥0}
    (ha : IsGradConst g ((a : ℝ≥0∞) ^ 2)) (i : Fin d) (s t : ℝ) :
    |cdf (law g i) s - cdf (law g i) t| ≤ 2 * a * |s - t| := by
  have := isProbabilityMeasure_law h1 i
  set r : ℝ → ℝ := fun t => (eLpNorm g 2 (volume.restrict {x | x i ≤ t})).toReal with hr
  have hfin (t : ℝ) : eLpNorm g 2 (volume.restrict {x | x i ≤ t}) ≠ ⊤ :=
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hg.eLpNorm_lt_top).ne
  have hF (t : ℝ) : cdf (law g i) t = r t ^ 2 := by
    rw [cdf_eq_real, measureReal_def, law_Iic hg, ENNReal.toReal_pow]
  have hr0 (t : ℝ) : 0 ≤ r t := ENNReal.toReal_nonneg
  have hr1 (t : ℝ) : r t ≤ 1 := by
    have h2 := cdf_le_one (law g i) t
    rw [hF] at h2
    exact (sq_le_one_iff₀ (hr0 t)).1 h2
  have hL (t u : ℝ) (hu : 0 ≤ u) : r (t + u) ≤ r t + u * a := by
    have h2 := ENNReal.toReal_mono (by finiteness [hfin t]) (eLpNorm_halfspace_le hg ha i t u)
    rw [ENNReal.toReal_add (hfin t) (by finiteness), ENNReal.toReal_mul, ENNReal.coe_toReal,
      toReal_eNorm, Real.norm_of_nonneg hu] at h2
    exact h2
  have key (t s : ℝ) (hts : t ≤ s) :
      |cdf (law g i) s - cdf (law g i) t| ≤ 2 * a * |s - t| := by
    have h2 := hL t (s - t) (sub_nonneg.2 hts)
    rw [add_sub_cancel] at h2
    rw [abs_of_nonneg (sub_nonneg.2 (monotone_cdf _ hts)), abs_of_nonneg (sub_nonneg.2 hts),
      hF, hF]
    have h3 : r s ^ 2 - r t ^ 2 = (r s + r t) * (r s - r t) := by ring
    have h4 : 0 ≤ (s - t) * a := mul_nonneg (sub_nonneg.2 hts) a.coe_nonneg
    rw [h3]
    calc (r s + r t) * (r s - r t) ≤ (r s + r t) * ((s - t) * a) := by
          have := add_nonneg (hr0 s) (hr0 t)
          gcongr
          linarith
      _ ≤ 2 * ((s - t) * a) := by
          have := hr1 s
          have := hr1 t
          gcongr
          linarith
      _ = _ := by ring
  rcases le_total t s with h | h
  · exact key t s h
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact key s t h

/-- The distribution function is continuous. -/
theorem continuous_cdf_law (hg : MemLp g 2 volume) (h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1) {a : ℝ≥0}
    (ha : IsGradConst g ((a : ℝ≥0∞) ^ 2)) (i : Fin d) : Continuous (cdf (law g i)) :=
  (LipschitzWith.of_dist_le_mul (K := 2 * a) fun s t => by
    simpa [Real.dist_eq] using abs_cdf_law_sub_le hg h1 ha i s t).continuous

/-- **Change of variables**: `∫ |g(x)|² Θ(F(x_i)) dx = ∫_0^1 Θ(s) ds`. -/
theorem integral_comp_cdf (hg : MemLp g 2 volume) (h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1) {a : ℝ≥0}
    (ha : IsGradConst g ((a : ℝ≥0∞) ^ 2)) (i : Fin d) {Θ : ℝ → ℂ} (hΘ : Continuous Θ) :
    ∫ x, ((g x ^ 2 : ℝ) : ℂ) * Θ (cdf (law g i) (x i)) = ∫ s in (0 : ℝ)..1, Θ s := by
  have := isProbabilityMeasure_law h1 i
  have hc := continuous_cdf_law hg h1 ha i
  have h2 (T : ℝ → ℂ) (hT : Continuous T) : ∫ t, T t ∂(law g i) =
      ∫ x, T (x i) ∂(volume.withDensity fun x => ‖g x‖ₑ ^ 2) :=
    integral_map (measurable_coord i).aemeasurable hT.aestronglyMeasurable
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← map_cdf (law g i) hc, integral_map hc.measurable.aemeasurable hΘ.aestronglyMeasurable,
    h2 (fun t => Θ (cdf (law g i) t)) (hΘ.comp hc),
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_sq hg)
      (Eventually.of_forall fun x => by finiteness)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.real_smul]

end Law

end Determinant
