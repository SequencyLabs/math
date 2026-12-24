module

public import NextOrder.OneTheorem.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The Riemann–Lebesgue lemma for a non-linear phase

`∫ F e^{irΦ} → 0` for `r → ∞`, if `F` is integrable and the phase `Φ` is `C¹` with a non-zero
derivative at almost every point where `F ≠ 0` (`tendsto_integral_exp_phase`).

1. If `Φ` is `C¹` at `y₀` and `L = Φ'(y₀) ≠ 0`, choose `v` with `L v = 1` and put
   `Ψ(y) = y + (Φ(y) - L y) v`.  Then `Φ = L ∘ Ψ` everywhere and `Ψ'(y₀) = 1`; so the preimage of a
   null set of the line under `Φ` has measure `0` near `y₀` (`C5.exists_nhds_null`).
2. Hence the image of the measure `F dy`, `F ≥ 0`, under `Φ` has no mass on null sets of the line:
   it has a density `g ∈ L¹(ℝ)`, and `∫ F e^{irΦ} = ∫ g(s) e^{irs} ds → 0` by the linear lemma.
3. A complex function is a combination of four functions `F ≥ 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace C5

/-- Near a point where `Φ` is `C¹` with a non-zero derivative, the preimage of a null set of the
line has measure `0`. -/
theorem exists_nhds_null {Φ : Pos d → ℝ} {y₀ : Pos d} (h1 : ContDiffAt ℝ 1 Φ y₀)
    (h2 : fderiv ℝ Φ y₀ ≠ 0) {N : Set ℝ} (hNm : MeasurableSet N) (hN : volume N = 0) :
    ∃ u ∈ 𝓝 y₀, volume (u ∩ Φ ⁻¹' N) = 0 := by
  set L := fderiv ℝ Φ y₀ with hL
  obtain ⟨v, hv⟩ : ∃ v, L v = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
      by_contra! h
      exact h2 (ContinuousLinearMap.ext h)
    exact ⟨(L w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  let Ψ : Pos d → Pos d := fun y => y + (Φ y - L y) • v
  have hLΨ (y : Pos d) : L (Ψ y) = Φ y := by simp [Ψ, hv]
  have hΨ : ContDiffAt ℝ 1 Ψ y₀ :=
    contDiffAt_id.add ((h1.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have hΨ' : HasFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ (Pos d) : Pos d ≃L[ℝ] Pos d) :
      Pos d →L[ℝ] Pos d) y₀ := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) y₀).add
      (((h1.differentiableAt one_ne_zero).hasFDerivAt.sub L.hasFDerivAt).smul_const v)
    refine h.congr_fderiv ?_
    ext w
    simp [← hL]
  let e := hΨ.toOpenPartialHomeomorph Ψ hΨ' one_ne_zero
  have heΨ : (e : Pos d → Pos d) = Ψ := hΨ.toOpenPartialHomeomorph_coe hΨ' one_ne_zero
  have hs : y₀ ∈ e.source := hΨ.mem_toOpenPartialHomeomorph_source hΨ' one_ne_zero
  have hinv : ContDiffAt ℝ 1 e.symm (e y₀) := by
    have := hΨ.to_localInverse hΨ' one_ne_zero
    rw [heΨ]
    exact this
  have hev : ∀ᶠ z in 𝓝 (e y₀), DifferentiableAt ℝ e.symm z :=
    (hinv.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
  have hnull : volume {z : Pos d | L z ∈ N} = 0 := by
    have hsurj : Function.Surjective (L : Pos d →ₗ[ℝ] ℝ) := fun t =>
      ⟨t • v, by simp [hv]⟩
    have := (ae_comp_linearMap_mem_iff (L : Pos d →ₗ[ℝ] ℝ) (volume : Measure (Pos d))
      (volume : Measure ℝ) hsurj hNm.compl).2 (measure_eq_zero_iff_ae_notMem.1 hN)
    exact measure_eq_zero_iff_ae_notMem.2 this
  refine ⟨e.source ∩ e ⁻¹' {z | DifferentiableAt ℝ e.symm z},
    inter_mem (e.open_source.mem_nhds hs) ((e.continuousAt hs).eventually hev), ?_⟩
  refine measure_mono_null (t := e.symm '' ({z | DifferentiableAt ℝ e.symm z} ∩ {z | L z ∈ N})) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz => hz.1.differentiableWithinAt) (measure_mono_null inter_subset_right hnull))
  rintro y ⟨⟨hy, hy'⟩, hyN⟩
  refine ⟨e y, ⟨hy', ?_⟩, e.left_inv hy⟩
  rw [mem_ofPred_eq, heΨ, hLΨ]
  exact hyN

/-- Step 2: the image of `f dy` under `Φ` is absolutely continuous. -/
theorem map_absolutelyContinuous {f : Pos d → ℝ≥0∞} (hf : Measurable f) {Φ : Pos d → ℝ}
    (hΦm : Measurable Φ)
    (hΦ : ∀ᵐ y, f y ≠ 0 → ContDiffAt ℝ 1 Φ y ∧ fderiv ℝ Φ y ≠ 0) :
    (volume.withDensity f).map Φ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hNm hN => ?_
  rw [Measure.map_apply hΦm hNm, withDensity_apply _ (hΦm hNm),
    lintegral_eq_zero_iff hf, EventuallyEq, ae_restrict_iff' (hΦm hNm)]
  have h0 : volume ({y | ContDiffAt ℝ 1 Φ y ∧ fderiv ℝ Φ y ≠ 0} ∩ Φ ⁻¹' N) = 0 := by
    refine measure_null_of_locally_null _ fun y hy => ?_
    obtain ⟨u, hu, hu0⟩ := exists_nhds_null hy.1.1 hy.1.2 hNm hN
    refine ⟨_, inter_mem_nhdsWithin _ hu, measure_mono_null (t := u ∩ Φ ⁻¹' N) ?_ hu0⟩
    exact fun z hz => ⟨hz.2, hz.1.2⟩
  filter_upwards [hΦ, measure_eq_zero_iff_ae_notMem.1 h0] with y hy hy' hyN
  by_contra hne
  exact hy' ⟨hy hne, hyN⟩

/-- The linear lemma for `e^{irs}`. -/
theorem tendsto_line (g : ℝ → ℂ) :
    Tendsto (fun r : ℝ => ∫ s, g s * cexp (I * ((r * s : ℝ) : ℂ))) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => -(r / (2 * Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))).mono_right
      atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp h).congr fun r => ?_
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

/-- The lemma for real `f ≥ 0`. -/
theorem tendsto_of_nonneg {f : Pos d → ℝ} (hf : Integrable f) (hf0 : ∀ y, 0 ≤ f y) {Φ : Pos d → ℝ}
    (hΦm : Measurable Φ)
    (hΦ : ∀ᵐ y, f y ≠ 0 → ContDiffAt ℝ 1 Φ y ∧ fderiv ℝ Φ y ≠ 0) :
    Tendsto (fun r : ℝ => ∫ y, (f y : ℂ) * cexp (I * ((r * Φ y : ℝ) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable.aemeasurable
  let q : Pos d → ℝ≥0 := fun y => (g y).toNNReal
  have hqm : Measurable q := hgm.real_toNNReal
  have hq : ∀ᵐ y, ((q y : ℝ≥0) : ℝ) = f y := by
    filter_upwards [hfg] with y hy
    rw [Real.coe_toNNReal _ (hy ▸ hf0 y), hy]
  set μ : Measure (Pos d) := volume.withDensity fun y => (q y : ℝ≥0∞) with hμ
  have hqi : Integrable fun y => ((q y : ℝ≥0) : ℝ) := hf.congr (hq.mono fun y hy => hy.symm)
  have : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    have := hqi.2
    simpa [HasFiniteIntegral] using this.ne
  have hac : μ.map Φ ≪ volume := by
    refine map_absolutelyContinuous hqm.coe_nnreal_ennreal hΦm ?_
    filter_upwards [hΦ, hq] with y hy hqy h
    refine hy fun h0 => h ?_
    have : q y = 0 := NNReal.coe_eq_zero.1 (hqy.trans h0)
    simp [this]
  have : IsFiniteMeasure (μ.map Φ) := Measure.isFiniteMeasure_map μ Φ
  refine (tendsto_line fun s => ((((μ.map Φ).rnDeriv volume s).toReal : ℝ) : ℂ)).congr fun r => ?_
  have hc : Continuous fun s : ℝ => cexp (I * ((r * s : ℝ) : ℂ)) := by fun_prop
  calc ∫ s, ((((μ.map Φ).rnDeriv volume s).toReal : ℝ) : ℂ) * cexp (I * ((r * s : ℝ) : ℂ))
      = ∫ s, ((μ.map Φ).rnDeriv volume s).toReal • cexp (I * ((r * s : ℝ) : ℂ)) := by
        simp only [Complex.real_smul]
    _ = ∫ s, cexp (I * ((r * s : ℝ) : ℂ)) ∂(μ.map Φ) := integral_rnDeriv_smul hac
    _ = ∫ y, cexp (I * ((r * Φ y : ℝ) : ℂ)) ∂μ :=
        integral_map hΦm.aemeasurable hc.aestronglyMeasurable
    _ = ∫ y, q y • cexp (I * ((r * Φ y : ℝ) : ℂ)) :=
        integral_withDensity_eq_integral_smul hqm _
    _ = ∫ y, (f y : ℂ) * cexp (I * ((r * Φ y : ℝ) : ℂ)) := by
        refine integral_congr_ae (hq.mono fun y hy => ?_)
        dsimp only
        rw [NNReal.smul_def, Complex.real_smul, hy]

/-- A product with a bounded measurable phase factor is integrable. -/
theorem integrable_mul_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) {Φ : α → ℝ} (hΦm : Measurable Φ) (r : ℝ) :
    Integrable (fun y => F y * cexp (I * ((r * Φ y : ℝ) : ℂ))) μ := by
  refine hF.mul_bdd (c := 1) ?_ (Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Measurable fun y => cexp (I * ((r * Φ y : ℝ) : ℂ))).aestronglyMeasurable
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The lemma for real `f`. -/
theorem tendsto_of_real {f : Pos d → ℝ} (hf : Integrable f) {Φ : Pos d → ℝ}
    (hΦm : Measurable Φ)
    (hΦ : ∀ᵐ y, f y ≠ 0 → ContDiffAt ℝ 1 Φ y ∧ fderiv ℝ Φ y ≠ 0) :
    Tendsto (fun r : ℝ => ∫ y, (f y : ℂ) * cexp (I * ((r * Φ y : ℝ) : ℂ))) atTop (𝓝 0) := by
  have h1 := tendsto_of_nonneg hf.pos_part (fun y => le_max_right _ _) hΦm
    (hΦ.mono fun y hy h => hy fun h0 => h (by simp [h0]))
  have h2 := tendsto_of_nonneg hf.neg_part (fun y => le_max_right _ _) hΦm
    (hΦ.mono fun y hy h => hy fun h0 => h (by simp [h0]))
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun r => ?_
  have i1 : Integrable fun y => ((max (f y) 0 : ℝ) : ℂ) := hf.pos_part.ofReal
  have i2 : Integrable fun y => ((max (-f y) 0 : ℝ) : ℂ) := hf.neg_part.ofReal
  rw [← integral_sub (integrable_mul_exp i1 hΦm r) (integrable_mul_exp i2 hΦm r)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]

end C5

/-- **The Riemann–Lebesgue lemma for a non-linear phase**: if `Φ` is `C¹` with a non-zero
derivative at almost every point where `F ≠ 0`, then `∫ F e^{iλΦ} → 0` for `λ → ∞`. -/
theorem tendsto_integral_exp_phase {F : Pos d → ℂ} (hF : Integrable F) {Φ : Pos d → ℝ}
    (hΦm : Measurable Φ)
    (hΦ : ∀ᵐ y, F y ≠ 0 → ContDiffAt ℝ 1 Φ y ∧ fderiv ℝ Φ y ≠ 0) :
    Tendsto (fun r : ℝ => ∫ y, F y * cexp (I * ((r * Φ y : ℝ) : ℂ))) atTop (𝓝 0) := by
  have i1 : Integrable fun y => (F y).re := hF.re
  have i2 : Integrable fun y => (F y).im := hF.im
  have j1 : Integrable fun y => ((F y).re : ℂ) := i1.ofReal
  have j2 : Integrable fun y => ((F y).im : ℂ) := i2.ofReal
  have h1 := C5.tendsto_of_real i1 hΦm
    (hΦ.mono fun y hy h => hy fun h0 => h (by simp [h0]))
  have h2 := (C5.tendsto_of_real i2 hΦm
    (hΦ.mono fun y hy h => hy fun h0 => h (by simp [h0]))).const_mul I
  have h3 := h1.add h2
  rw [mul_zero, add_zero] at h3
  refine h3.congr fun r => ?_
  rw [← integral_const_mul, ← integral_add (C5.integrable_mul_exp j1 hΦm r)
    ((C5.integrable_mul_exp j2 hΦm r).const_mul I)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← mul_assoc, ← add_mul]
  congr 1
  rw [mul_comm I]
  exact Complex.re_add_im (F y)

end NextOrder.OneTheorem.Upper
