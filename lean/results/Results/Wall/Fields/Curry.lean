import Results.Wall.Defs

/-! Package A1: `L²(X × Y) → L²(X; L²(Y))` is well defined and isometric. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Results.Wall.FieldsAux

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The section `G(x,·)` as an element of `L²(Y)`, and `0` where it is not square integrable. -/
def sect (ν : Measure Y) (G : X × Y → ℂ) (x : X) : Lp ℂ 2 ν :=
  haveI := Classical.dec (MemLp (fun y => G (x, y)) 2 ν)
  if h : MemLp (fun y => G (x, y)) 2 ν then h.toLp _ else 0

/-- The section as a function. -/
theorem coeFn_sect {G : X × Y → ℂ} {x : X} (h : MemLp (fun y => G (x, y)) 2 ν) :
    sect ν G x =ᵐ[ν] fun y => G (x, y) := by
  rw [sect, dite_eq_left h]; exact h.coeFn_toLp

/-- Squaring is strictly monotone on `ℝ≥0∞`. -/
theorem sq_strictMono : StrictMono fun a : ℝ≥0∞ => a ^ 2 := fun a b h => by
  have h1 := (ENNReal.rpow_lt_rpow_iff (z := 2) two_pos).2 h
  simpa using h1

/-- The square of the `L²` seminorm. -/
theorem sq_eLpNorm {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] {κ : Measure Z}
    {f : Z → E} (hf : AEStronglyMeasurable f κ) :
    eLpNorm f 2 κ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂κ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- Square integrability through the lower integral. -/
theorem memLp_two_iff_lintegral {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {κ : Measure Z} {f : Z → E} (hf : AEStronglyMeasurable f κ) :
    MemLp f 2 κ ↔ ∫⁻ z, ‖f z‖ₑ ^ 2 ∂κ < ∞ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hf]
  simp

/-- The norm of a section. -/
theorem lintegral_eNorm_sect {G : X × Y → ℂ} {x : X} (h : MemLp (fun y => G (x, y)) 2 ν) :
    ‖sect ν G x‖ₑ ^ 2 = ∫⁻ y, ‖G (x, y)‖ₑ ^ 2 ∂ν := by
  rw [sect, dite_eq_left h, Lp.eNorm_toLp, sq_eLpNorm h.aestronglyMeasurable]

/-- Tonelli for `|G|²`. -/
theorem lintegral_prod_sq {G : X × Y → ℂ} (hG : MemLp G 2 (μ.prod ν)) :
    ∫⁻ x, ∫⁻ y, ‖G (x, y)‖ₑ ^ 2 ∂ν ∂μ = eLpNorm G 2 (μ.prod ν) ^ 2 := by
  rw [sq_eLpNorm hG.aestronglyMeasurable,
    lintegral_prod _ (hG.aestronglyMeasurable.eNorm.pow_const 2)]

/-- Almost every section is square integrable. -/
theorem ae_memLp_sect {G : X × Y → ℂ} (hG : MemLp G 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => G (x, y)) 2 ν := by
  have h1 : ∀ᵐ x ∂μ, ∫⁻ y, ‖G (x, y)‖ₑ ^ 2 ∂ν < ∞ := by
    refine ae_lt_top' (hG.aestronglyMeasurable.eNorm.pow_const 2).lintegral_prod_right' ?_
    rw [lintegral_prod_sq hG]
    exact ENNReal.pow_ne_top hG.eLpNorm_ne_top
  filter_upwards [h1, hG.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_lintegral hm).2 hx

/-- A map into a separable metric space is measurable if all distances to fixed points are. -/
theorem measurable_of_ball {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : X → E}
    (h : ∀ c r, MeasurableSet (f ⁻¹' Metric.ball c r)) : Measurable f := by
  have hb : TopologicalSpace.IsTopologicalBasis {s : Set E | ∃ c r, s = Metric.ball c r} := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨c, r, rfl⟩; exact Metric.isOpen_ball
    · intro a u ha hu
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hu a ha
      exact ⟨_, ⟨a, r, rfl⟩, Metric.mem_ball_self hr, h⟩
  have e : (inferInstance : MeasurableSpace E) = _ :=
    (BorelSpace.measurable_eq (α := E)).trans hb.borel_eq_generateFrom
  rw [show Measurable f ↔ @Measurable X E _ (MeasurableSpace.generateFrom _) f by rw [← e]]
  refine measurable_generateFrom ?_
  rintro _ ⟨c, r, rfl⟩
  exact h c r

/-- The sections depend measurably on the point. -/
theorem aestronglyMeasurable_sect [IsSeparable ν] {G : X × Y → ℂ} (hG : MemLp G 2 (μ.prod ν)) :
    AEStronglyMeasurable (sect ν G) μ := by
  obtain ⟨G', hm', he⟩ := hG.aestronglyMeasurable
  have hG' : MemLp G' 2 (μ.prod ν) := hG.ae_eq he
  have e1 : sect ν G =ᵐ[μ] sect ν G' := by
    filter_upwards [Measure.ae_ae_of_ae_prod he, ae_memLp_sect hG, ae_memLp_sect hG']
      with x hx h1 h2
    refine Lp.ext ?_
    filter_upwards [coeFn_sect h1, coeFn_sect h2, hx] with y a b c
    rw [a, b, c]
  refine AEStronglyMeasurable.congr ?_ e1.symm
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace (Lp ℂ 2 ν) := borel _
  have : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩
  have hint : ∀ c : Lp ℂ 2 ν, Measurable fun x => ∫⁻ y, ‖G' (x, y) - c y‖ₑ ^ 2 ∂ν := fun c => by
    refine Measurable.lintegral_prod_right' (f := fun p : X × Y => ‖G' p - c p.2‖ₑ ^ 2) ?_
    have hc : StronglyMeasurable (c : Y → ℂ) := Lp.stronglyMeasurable c
    exact ((hm'.sub (hc.comp_measurable measurable_snd)).eNorm).pow_const 2
  set A : Set X := {x | ∫⁻ y, ‖G' (x, y)‖ₑ ^ 2 ∂ν < ∞} with hA
  have hAm : MeasurableSet A := by
    refine measurableSet_lt ?_ measurable_const
    exact (hm'.eNorm.pow_const 2).lintegral_prod_right'
  have hmem : ∀ x, x ∈ A ↔ MemLp (fun y => G' (x, y)) 2 ν := fun x => by
    have hs : AEStronglyMeasurable (fun y => G' (x, y)) ν :=
      (hm'.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    exact (memLp_two_iff_lintegral hs).symm
  refine Measurable.aestronglyMeasurable (measurable_of_ball fun c r => ?_)
  have e2 : sect ν G' ⁻¹' Metric.ball c r =
      (A ∩ {x | ∫⁻ y, ‖G' (x, y) - c y‖ₑ ^ 2 ∂ν < ENNReal.ofReal r ^ 2}) ∪
        (Aᶜ ∩ {_x | (0 : Lp ℂ 2 ν) ∈ Metric.ball c r}) := by
    ext x
    by_cases hx : x ∈ A
    · have hx' := (hmem x).1 hx
      have h1 : ‖sect ν G' x - c‖ₑ ^ 2 = ∫⁻ y, ‖G' (x, y) - c y‖ₑ ^ 2 ∂ν := by
        rw [Lp.eNorm_def, sq_eLpNorm (Lp.aestronglyMeasurable _)]
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (sect ν G' x) c, coeFn_sect hx'] with y a b
        rw [a, Pi.sub_apply, b]
      have h2 : dist (sect ν G' x) c < r ↔ ‖sect ν G' x - c‖ₑ ^ 2 < ENNReal.ofReal r ^ 2 := by
        rw [dist_eq_norm, ← ofReal_norm]
        refine Iff.trans ?_ (sq_strictMono.lt_iff_lt (a := ENNReal.ofReal ‖sect ν G' x - c‖)).symm
        rcases le_or_gt r 0 with hr | hr
        · simp [ENNReal.ofReal_of_nonpos hr, not_lt.2 (hr.trans (norm_nonneg _))]
        · exact (ENNReal.ofReal_lt_ofReal_iff hr).symm
      simp [hx, h1 ▸ h2]
    · have h0 : sect ν G' x = 0 := by
        rw [sect, dite_eq_right ((hmem x).not.1 hx)]
      simp [hx, h0]
  rw [e2]
  refine (hAm.inter (measurableSet_lt (hint c) measurable_const)).union
    (hAm.compl.inter (MeasurableSet.const _))

/-- The curried function is in `L²(X; L²(Y))` with the same norm. -/
theorem memLp_sect [IsSeparable ν] {G : X × Y → ℂ} (hG : MemLp G 2 (μ.prod ν)) :
    MemLp (sect ν G) 2 μ ∧ eLpNorm (sect ν G) 2 μ = eLpNorm G 2 (μ.prod ν) := by
  have hm := aestronglyMeasurable_sect hG
  have e : eLpNorm (sect ν G) 2 μ ^ 2 = eLpNorm G 2 (μ.prod ν) ^ 2 := by
    rw [← lintegral_prod_sq hG, sq_eLpNorm hm]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_memLp_sect hG] with x hx
    exact lintegral_eNorm_sect hx
  refine ⟨(memLp_two_iff_lintegral hm).2 ?_, sq_strictMono.injective e⟩
  rw [← sq_eLpNorm hm, e]
  exact ENNReal.pow_lt_top hG.eLpNorm_lt_top

end Results.Wall.FieldsAux
