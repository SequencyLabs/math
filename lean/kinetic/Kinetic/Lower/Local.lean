/-
Kinetic energy at prescribed density: the local lower bound.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Lower.PatchBound
public import Kinetic.Core.Bessel
public import Kinetic.Sanity.Constants
public import Kinetic.Sanity.Fourier

/-!
# The local lower bound (`notes/proof/LOWER.md`, Theorem 16 and Corollary 17)

* `kinForm f = ∫ |ξ|² |f̂|²`, so that `dirichlet f = (2π)² kinForm f`.
* `cLag d μ = 2/(d+2) |B₁| μ^{1+d/2}`, the value of `∫ (μ - |ξ|²)₊ dξ` for `μ ≥ 0`
  (`lintegral_ofReal_sub_sq`).
* The integrals over the patch centre `c` of the four terms of the patch inequality:
  `lintegral_center_norm`, `lintegral_center_kin`, `lintegral_center_cl`, `lintegral_center_pot`.
* `local_lower_bound` is Theorem 16 and `local_lower_bound_scaled` is Corollary 17, with
  `C₁₆ = constC16 d`.

* `fourier_toLp_ae_eq`: on `L¹ ∩ L²` the transform in `L²` is the integral.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {d : ℕ} {ι : Type*}

/-! ## The kinetic form and the Lagrange function -/

/-- `t[f] = ∫ |ξ|² |f̂(ξ)|² dξ`. -/
def kinForm (f : Lp ℂ 2 (volume : Measure (Pos d))) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖ξ‖ₑ ^ 2 * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2

theorem dirichlet_eq_kinForm (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    dirichlet (f : Pos d → ℂ) = ENNReal.ofReal ((2 * Real.pi) ^ 2) * kinForm f := by
  rw [dirichlet_eq_fourier, kinForm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm_sq, mul_assoc]

/-- `𝓛(μ) = 2/(d+2) |B₁| μ^{1+d/2}`. -/
def cLag (d : ℕ) (μ : ℝ) : ℝ :=
  2 / (d + 2) * volume.real (Metric.ball (0 : Pos d) 1) * μ ^ (1 + d / 2 : ℝ)

/-- `∫ (μ - |ξ|²)₊ dξ = 𝓛(μ)` for `μ ≥ 0`. -/
theorem lintegral_ofReal_sub_sq (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫⁻ ξ : Pos d, ENNReal.ofReal (μ - ‖ξ‖ ^ 2) = ENNReal.ofReal (cLag d μ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 1 + d / 2 := by positivity
  rcases hμ.eq_or_lt with rfl | hμ
  · rw [cLag, Real.zero_rpow h2d.ne', mul_zero, ENNReal.ofReal_zero]
    refine (lintegral_congr fun ξ => ENNReal.ofReal_of_nonpos ?_).trans lintegral_zero
    linarith [sq_nonneg ‖ξ‖]
  set r := √μ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hμ
  have hrμ : r ^ 2 = μ := Real.sq_sqrt hμ.le
  set v := volume.real (Metric.ball (0 : Pos d) 1) with hv
  have hv0 : 0 < v := ball_pos d
  have hball : volume.real (Metric.ball (0 : Pos d) r) = r ^ d * v := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [hv, measureReal_def]
  have i2 : IntegrableOn (fun ξ : Pos d => ‖ξ‖ ^ 2) (Metric.ball 0 r) :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      Metric.ball_subset_closedBall
  have i1 : IntegrableOn (fun _ : Pos d => μ) (Metric.ball (0 : Pos d) r) :=
    integrableOn_const measure_ball_lt_top.ne
  have e1 : ∫⁻ ξ : Pos d, ENNReal.ofReal (μ - ‖ξ‖ ^ 2) =
      ∫⁻ ξ in Metric.ball (0 : Pos d) r, ENNReal.ofReal (μ - ‖ξ‖ ^ 2) := by
    refine (setLIntegral_eq_of_support_subset fun ξ hξ => ?_).symm
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos] at hξ
    rw [mem_ball_zero_iff]
    exact Real.lt_sqrt_of_sq_lt hξ
  have e2 : ∫ ξ in Metric.ball (0 : Pos d) r, ‖ξ‖ ^ 2 = d / (d + 2) * v * (r ^ d * r ^ 2) := by
    have h1 := fermi_ball hd hr0
    simp_rw [mul_pow (2 * Real.pi)] at h1
    rw [integral_const_mul, hball, Real.rpow_add (by positivity), Real.rpow_one,
      Real.mul_rpow (by positivity) hv0.le, tfConst, ← hv, Real.rpow_neg hv0.le,
      ← Real.rpow_natCast r d, ← Real.rpow_mul hr0.le, mul_div_cancel₀ _ hd'.ne'] at h1
    have hpi : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    have hw : (0 : ℝ) < v ^ (2 / d : ℝ) := by positivity
    refine mul_left_cancel₀ hpi.ne' (h1.trans ?_)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    push_cast
    field_simp
  have e3 : ∀ ξ ∈ Metric.ball (0 : Pos d) r, 0 ≤ μ - ‖ξ‖ ^ 2 := fun ξ hξ => by
    have h1 := (mem_ball_zero_iff.1 hξ).le
    rw [sub_nonneg, ← hrμ]
    gcongr
  have i3 : IntegrableOn (fun ξ : Pos d => μ - ‖ξ‖ ^ 2) (Metric.ball (0 : Pos d) r) := i1.sub i2
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal i3
    (ae_restrict_of_forall_mem measurableSet_ball e3), integral_sub i1 i2, e2, setIntegral_const,
    hball, cLag, ← hv]
  congr 1
  have e4 : μ ^ (1 + d / 2 : ℝ) = r ^ 2 * r ^ d := by
    rw [Real.rpow_add hμ, Real.rpow_one, hrμ, ← hrμ, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r d]
    congr 2
    push_cast
    field_simp
  rw [e4, ← hrμ, smul_eq_mul]
  field_simp
  ring

/-! ## Integration over the patch centre -/

theorem measurable_enorm_patchR_sq :
    Measurable fun p : Pos d × Pos d => ‖patchR p.1 p.2‖ₑ ^ 2 := by
  simp_rw [enorm_patchR_sq]
  have h : Continuous (cutR : Pos d → ℝ) := contDiff_cutR.continuous
  exact ((h.comp (continuous_snd.sub continuous_fst)).pow 2).measurable.ennreal_ofReal

theorem aemeasurable_enorm_sq_fourier (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    AEMeasurable (fun ξ => ‖(𝓕 f : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2) volume :=
  (Lp.aestronglyMeasurable _).eNorm.pow_const 2

theorem lintegral_center_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] {k : X → Y → ℝ≥0∞}
    (hk : Measurable fun p : X × Y => k p.1 p.2) (hk1 : ∀ y, ∫⁻ x, k x y ∂μ = 1) {h : Y → ℝ≥0∞}
    (hh : AEMeasurable h ν) : AEMeasurable (fun x => ∫⁻ y, k x y * h y ∂ν) μ ∧
      ∫⁻ x, ∫⁻ y, k x y * h y ∂ν ∂μ = ∫⁻ y, h y ∂ν := by
  have hh2 : AEMeasurable (fun p : X × Y => h p.2) (μ.prod ν) :=
    hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm : AEMeasurable (fun p : X × Y => k p.1 p.2 * h p.2) (μ.prod ν) := hk.aemeasurable.mul hh2
  refine ⟨hm.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr fun y => ?_
  have h1 : Measurable fun x => k x y := hk.comp measurable_prodMk_right
  rw [lintegral_mul_const _ h1, hk1, one_mul]

/-- `∫ ∫ R_c(ξ)² h(ξ) dξ dc = ∫ h`, with measurability in `c`. -/
theorem lintegral_center {h : Pos d → ℝ≥0∞} (hh : AEMeasurable h volume) :
    AEMeasurable (fun c : Pos d => ∫⁻ ξ, ‖patchR c ξ‖ₑ ^ 2 * h ξ) volume ∧
      ∫⁻ c : Pos d, ∫⁻ ξ, ‖patchR c ξ‖ₑ ^ 2 * h ξ = ∫⁻ ξ, h ξ :=
  lintegral_center_aux (k := fun c ξ => ‖patchR c ξ‖ₑ ^ 2) measurable_enorm_patchR_sq
    lintegral_enorm_patchR_center hh

/-- `∫ ‖R_c(p) f‖² dc = ‖f‖²`. -/
theorem lintegral_center_norm (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    AEMeasurable (fun c : Pos d => ‖fourierMul (patchR c) f‖ₑ ^ 2) volume ∧
      ∫⁻ c : Pos d, ‖fourierMul (patchR c) f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  simp_rw [enorm_fourierMul_patchR_sq]
  obtain ⟨h1, h2⟩ := lintegral_center (aemeasurable_enorm_sq_fourier f)
  refine ⟨h1, h2.trans ?_⟩
  rw [← lp_enorm_sq, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm]

/-- `∫ patchKin c f dc = t[f]`. -/
theorem lintegral_center_kin (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    AEMeasurable (fun c : Pos d => patchKin c f) volume ∧
      ∫⁻ c : Pos d, patchKin c f = kinForm f := by
  have h := lintegral_center (h := fun ξ => ‖ξ‖ₑ ^ 2 *
    ‖(𝓕 f : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2)
    ((measurable_eNorm.pow_const 2).aemeasurable.mul (aemeasurable_enorm_sq_fourier f))
  simpa only [patchKin, kinForm, mul_left_comm] using h

/-- `∫ patchCl χ u c dc = ∫ χ² ∫ (Λ² + Λ u - |ξ|²)₊ dξ dx`. -/
theorem lintegral_center_cl {χ u : Pos d → ℝ} (hχ : Measurable χ) (hu : Measurable u) :
    Measurable (patchCl χ u) ∧ ∫⁻ c : Pos d, patchCl χ u c =
      ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
        ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) := by
  have hq : Measurable fun p : Pos d × Pos d =>
      ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u p.1 - ‖p.2‖ ^ 2) := by fun_prop
  have h1 : Measurable fun p : (Pos d × Pos d) × Pos d => ‖patchR p.1.1 p.2‖ₑ ^ 2 *
      ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u p.1.2 - ‖p.2‖ ^ 2) :=
    (measurable_enorm_patchR_sq.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hq.comp (measurable_fst.snd.prodMk measurable_snd))
  have h2 : Measurable fun p : Pos d × Pos d => ENNReal.ofReal (χ p.2 ^ 2) *
      ∫⁻ ξ, ‖patchR p.1 ξ‖ₑ ^ 2 *
        ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u p.2 - ‖ξ‖ ^ 2) :=
    ((hχ.comp measurable_snd).pow_const 2).ennreal_ofReal.mul h1.lintegral_prod_right'
  refine ⟨h2.lintegral_prod_right', ?_⟩
  simp only [patchCl]
  rw [lintegral_lintegral_swap h2.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h3 : Measurable fun ξ : Pos d =>
      ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) := by fun_prop
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (lintegral_center h3.aemeasurable).2]

/-- The matrix element `⟨φ_c^x, f⟩` is jointly measurable in `(c, x)`. -/
theorem stronglyMeasurable_inner_center (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    StronglyMeasurable fun p : Pos d × Pos d => ⟪shift p.2 (checkLp (patchR p.1)), f⟫_ℂ := by
  have h1 : (fun p : Pos d × Pos d => ⟪shift p.2 (checkLp (patchR p.1)), f⟫_ℂ) =
      fun p => ∫ y, (Real.fourierChar (inner ℝ p.1 (p.2 - y)) : ℂ) *
        (𝓕⁻ (patchR (0 : Pos d))) (p.2 - y) * f y := by
    funext p
    rw [inner_shift_checkLp (conj_patchR p.1)]
    simp_rw [fourierInv_patchR p.1]
  rw [h1]
  refine StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Pos d)))
    (f := fun q : (Pos d × Pos d) × Pos d =>
    (Real.fourierChar (inner ℝ q.1.1 (q.1.2 - q.2)) : ℂ) *
      (𝓕⁻ (patchR (0 : Pos d))) (q.1.2 - q.2) * f q.2) ?_
  have h2 : Continuous fun q : (Pos d × Pos d) × Pos d =>
      (Real.fourierChar (inner ℝ q.1.1 (q.1.2 - q.2)) : ℂ) *
        (𝓕⁻ (patchR (0 : Pos d))) (q.1.2 - q.2) :=
    (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))).mul
      ((𝓕⁻ (patchR (0 : Pos d))).continuous.comp (by fun_prop))
  exact h2.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)

/-- On `L¹ ∩ L²` the transform in `L²` is given by the integral. The upper bound has its own copy,
`fourier_toLp_ae` in `Kinetic/Upper/Facts.lean`, so that neither part imports the other. -/
theorem fourier_toLp_ae_eq {f : Pos d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Pos d))) =ᵐ[volume] 𝓕 f := by
  have hL : Continuous fun p : Pos d × Pos d => innerₗ (Pos d) p.1 p.2 := continuous_inner
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgc => ?_
  let G : 𝓢(Pos d, ℂ) := testC g hg hgc
  have hG : ∀ x, G x = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, G x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Pos d))) x =
      ∫ x, 𝓕 G x • f x := by
    have := congrArg (fun T : 𝓢'(Pos d, ℂ) => T G)
      (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have e2 : ∫ x, 𝓕 G x • f x = ∫ x, G x • 𝓕 f x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ (Pos d)) Real.continuous_fourierChar hL (SchwartzMap.integrable G) h1
    rw [flip_innerₗ] at h
    rw [SchwartzMap.fourier_coe]
    exact h
  have e3 := e1.trans e2
  simpa only [hG, Complex.coe_smul] using e3

/-- `∫ |⟨φ_c^x, f⟩|² dc = ∫ |Ř(z)|² |f(x+z)|² dz` for every `x`: Plancherel in `c`. -/
theorem lintegral_center_inner (f : Lp ℂ 2 (volume : Measure (Pos d))) (x : Pos d) :
    ∫⁻ c : Pos d, ‖⟪shift x (checkLp (patchR c)), f⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ‖f (x + z)‖ₑ ^ 2 := by
  set k : 𝓢(Pos d, ℂ) := 𝓕⁻ (patchR (0 : Pos d)) with hk
  have hkn : ∀ z, ‖k (-z)‖ₑ = ‖k z‖ₑ := fun z => by
    rw [hk, fourierInv_neg_eq_conj (conj_patchR 0), ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
  have hf : MemLp (fun z => f (x + z)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_add_left volume x)
  have hk2 : MemLp (fun z => k (-z)) 2 volume :=
    (k.memLp 2 two_ne_zero volume).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hkt : MemLp (fun z => k (-z)) ∞ volume :=
    (memLp_top_schwartz k).comp_measurePreserving (Measure.measurePreserving_neg volume)
  set h : Pos d → ℂ := fun z => k (-z) * f (x + z) with hh
  have h1 : Integrable h := memLp_one_iff_integrable.1 (hk2.mul (p := 2) (q := 2) (r := 1) hf)
  have h2 : MemLp h 2 := hkt.mul (p := ∞) (q := 2) (r := 2) hf
  have e : ∀ c : Pos d, ⟪shift x (checkLp (patchR c)), f⟫_ℂ = 𝓕 h c := fun c => by
    rw [inner_shift_checkLp (conj_patchR c), Real.fourier_eq, ← integral_add_left_eq_self _ x]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hh, sub_add_cancel_left]
    rw [fourierInv_patchR, inner_neg_right, real_inner_comm, Circle.smul_def, smul_eq_mul,
      mul_assoc]
  simp_rw [e]
  have h3 : ∫⁻ c, ‖𝓕 h c‖ₑ ^ 2 = ‖h2.toLp h‖ₑ ^ 2 := by
    have h4 : ‖h2.toLp h‖ₑ = ‖(𝓕 (h2.toLp h) : Lp ℂ 2 (volume : Measure (Pos d)))‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
    rw [h4, lp_enorm_sq]
    exact lintegral_congr_ae ((fourier_toLp_ae_eq h1 h2).mono fun c hc => by simp only [hc])
  rw [h3, lp_enorm_sq]
  refine lintegral_congr_ae (h2.coeFn_toLp.mono fun z hz => ?_)
  simp only
  rw [hz, hh, eNorm_mul, mul_pow, hkn]

/-- `∫ patchPot u c f dc = Λ ∫ (b - u(x)) ∫ |Ř(z)|² |f(x+z)|² dz dx`. -/
theorem lintegral_center_pot {u : Pos d → ℝ} (hu : Measurable u)
    (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    Measurable (fun c : Pos d => patchPot u c f) ∧ ∫⁻ c : Pos d, patchPot u c f =
      ENNReal.ofReal (fermiLam d) * ∫⁻ x, ENNReal.ofReal (potB d - u x) *
        ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ‖f (x + z)‖ₑ ^ 2 := by
  have h1 : ∀ c, patchPot u c f = ENNReal.ofReal (fermiLam d) *
      ∫⁻ x, ENNReal.ofReal (potB d - u x) * ‖⟪shift x (checkLp (patchR c)), f⟫_ℂ‖ₑ ^ 2 :=
    fun c => by
    rw [patchPot]
    congr 1
    exact lintegral_congr_ae ((fourierMul_ae_eq_inner (conj_patchR c) f).mono fun x hx => by
      simp only
      rw [hx])
  have h2 : Measurable fun p : Pos d × Pos d => ENNReal.ofReal (potB d - u p.2) *
      ‖⟪shift p.2 (checkLp (patchR p.1)), f⟫_ℂ‖ₑ ^ 2 :=
    ((hu.comp measurable_snd).const_sub _).ennreal_ofReal.mul
      ((stronglyMeasurable_inner_center f).measurable.eNorm.pow_const 2)
  simp_rw [h1]
  refine ⟨h2.lintegral_prod_right'.const_mul _, ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap h2.aemeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_center_inner]

/-- **The potential term** (Theorem 16, Step 2):
`∫ (b - u(x)) ∫ |Ř(z)|² F(x+z) dz dx ≤ ∫ (b - u) F + ¼ q₁² (A_F + A_u)`. -/
theorem lintegral_pot_le {u F : Pos d → ℝ} {Au AF : ℝ≥0∞} (hu : Measurable u)
    (hub : ∀ x, |u x| ≤ potB d) (hAu : IsGradConst u Au) (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F) (hAF : IsGradConst F AF) :
    ∫⁻ x, ENNReal.ofReal (potB d - u x) *
        ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ENNReal.ofReal (F (x + z)) ≤
      ENNReal.ofReal (∫ x, (potB d - u x) * F x) +
        ENNReal.ofReal (1 / 4 * constQ1 d ^ 2) * (AF + Au) := by
  set k : 𝓢(Pos d, ℂ) := 𝓕⁻ (patchR (0 : Pos d)) with hk
  have hkn : ∀ z, ‖k (-z)‖ = ‖k z‖ := fun z => by
    rw [hk, fourierInv_neg_eq_conj (conj_patchR 0), RCLike.norm_conj]
  have hk0 : Integrable fun z => ‖k z‖ ^ 2 :=
    (k.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have hk1 : ∫ z, ‖k z‖ ^ 2 = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hk0 (.of_forall fun _ => sq_nonneg _)
    simp_rw [ofReal_norm_sq] at h1
    rwa [hk, lintegral_enorm_fourierInv_patchR, ENNReal.ofReal_eq_one] at h1
  have hb0 : ∀ x, 0 ≤ potB d - u x := fun x => by linarith [(abs_le.1 (hub x)).2]
  have hbm : Measurable fun x => potB d - u x := hu.const_sub _
  set Φ : Pos d × Pos d → ℝ := fun p => (potB d - u (p.1 + p.2)) * (F p.1 * ‖k p.2‖ ^ 2) with hΦ
  have hΦi : Integrable Φ (volume.prod volume) :=
    (hFi.mul_prod hk0).bdd_mul (c := potB d + potB d)
      (hbm.comp measurable_add).aestronglyMeasurable (.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]
        linarith [(abs_le.1 (hub (p.1 + p.2))).1])
  -- the flip `(x, z) ↦ (x + z, -z)`
  have e1 : ∫⁻ x, ENNReal.ofReal (potB d - u x) *
      ∫⁻ z, ‖k z‖ₑ ^ 2 * ENNReal.ofReal (F (x + z)) =
        ENNReal.ofReal (∫ p, Φ p ∂(volume.prod volume)) := by
    set G : Pos d × Pos d → ℝ≥0∞ := fun p => ENNReal.ofReal (potB d - u p.1) *
      (‖k p.2‖ₑ ^ 2 * ENNReal.ofReal (F (p.1 + p.2))) with hG
    have hGm : Measurable G := (hbm.comp measurable_fst).ennreal_ofReal.mul
      (((k.continuous.measurable.comp measurable_snd).eNorm.pow_const 2).mul
        (hFm.comp measurable_add).ennreal_ofReal)
    rw [ofReal_integral_eq_lintegral_ofReal hΦi (.of_forall fun p =>
      mul_nonneg (hb0 _) (mul_nonneg (hF0 _) (sq_nonneg _)))]
    have h1 : ∫⁻ x, ENNReal.ofReal (potB d - u x) *
        ∫⁻ z, ‖k z‖ₑ ^ 2 * ENNReal.ofReal (F (x + z)) = ∫⁻ p, G p ∂(volume.prod volume) := by
      rw [lintegral_prod _ hGm.aemeasurable]
      refine lintegral_congr fun x => ?_
      simp only [hG]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [h1, ← measurePreserving_flip.lintegral_comp hGm]
    refine lintegral_congr fun p => ?_
    simp only [hG, hΦ, add_neg_cancel_right]
    rw [ENNReal.ofReal_mul (hb0 _), ENNReal.ofReal_mul (hF0 _), ofReal_norm_sq,
      ← ofReal_norm (k (-p.2)), hkn, ofReal_norm, mul_comm (‖k p.2‖ₑ ^ 2)]
  obtain ⟨s1, s2⟩ := symmetrise_zero hFi hFm hu hub hk0 (fun z => by rw [hkn z]) hAF hAu
  have hBi : Integrable fun x => (potB d - u x) * F x :=
    hFi.bdd_mul (c := potB d + potB d) hbm.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]
      linarith [(abs_le.1 (hub x)).1])
  have e2 : ∫ p, Φ p ∂(volume.prod volume) = (∫ x, (potB d - u x) * F x) -
      ∫ x, F x * ∫ z, ‖k z‖ ^ 2 * (u (x + z) - u x) := by
    have h1 : ∫ p, Φ p ∂(volume.prod volume) = ∫ p : Pos d × Pos d,
        ((potB d - u p.1) * F p.1 * ‖k p.2‖ ^ 2 -
        F p.1 * (‖k p.2‖ ^ 2 * (u (p.1 + p.2) - u p.1))) ∂(volume.prod volume) :=
      integral_congr_ae (.of_forall fun p => by simp only [hΦ]; ring)
    rw [h1, integral_sub (hBi.mul_prod hk0) s1, integral_prod_mul
      (fun x => (potB d - u x) * F x) (fun z => ‖k z‖ ^ 2), hk1, mul_one, integral_prod _ s1]
    simp_rw [integral_const_mul]
  have s3 : ‖∫ x, F x * ∫ z, ‖k z‖ ^ 2 * (u (x + z) - u x)‖ₑ ≤
      ENNReal.ofReal (1 / 4 * constQ1 d ^ 2) * (AF + Au) := by
    have h1 : ∫⁻ z, ‖‖k z‖ ^ 2‖ₑ * ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (constQ1 d ^ 2) := by
      rw [← wNorm_checkLp_patchR 0, ofReal_wNorm_sq (wSq_checkLp_ne_top _)]
      refine le_of_eq_of_le (lintegral_congr_ae ((checkLp_ae (patchR 0)).mono fun z hz => ?_))
        (lintegral_enorm_sq_mul_le_wSq _)
      simp only
      rw [hz, mul_comm, Real.eNorm_eq_ofReal (sq_nonneg _), ofReal_norm_sq]
    have h2 := s2.trans (mul_le_mul_left h1 _)
    rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 _)
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [e1, e2]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le.trans
    (add_le_add le_rfl (le_trans (le_of_eq (ofReal_norm _)) s3)))
  rw [Real.norm_eq_abs, sub_eq_add_neg]
  gcongr
  exact neg_le_abs _

/-! ## Theorem 16 -/

/-- `C₁₆ = C₁₅ |B₁| (Λ+1)^d + ¼ Λ q₁²`. -/
def constC16 (d : ℕ) : ℝ := constC15 d * (volume.real (Metric.ball (0 : Pos d) 1) *
  (fermiLam d + 1) ^ d) + fermiLam d * (1 / 4 * constQ1 d ^ 2)

theorem constC16_nonneg (d : ℕ) : 0 ≤ constC16 d := by
  have := constC15_nonneg d
  have := fermiLam_pos d
  unfold constC16
  positivity

/-- `∑_j` of the potential terms, integrated over the centre. -/
theorem tsum_center_pot [Countable ι] {u F : Pos d → ℝ} (hu : Measurable u)
    {f : ι → Lp ℂ 2 (volume : Measure (Pos d))}
    (hF : ∀ᵐ x, ∑' j, ‖f j x‖ₑ ^ 2 = ENNReal.ofReal (F x)) :
    ∑' j, ∫⁻ x, ENNReal.ofReal (potB d - u x) *
        ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ‖f j (x + z)‖ₑ ^ 2 =
      ∫⁻ x, ENNReal.ofReal (potB d - u x) *
        ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ENNReal.ofReal (F (x + z)) := by
  set k : 𝓢(Pos d, ℂ) := 𝓕⁻ (patchR (0 : Pos d)) with hk
  have hkm : Measurable fun z => ‖k z‖ₑ ^ 2 := k.continuous.measurable.eNorm.pow_const 2
  have hfm : ∀ j, Measurable fun x => ‖f j x‖ₑ ^ 2 := fun j =>
    (Lp.stronglyMeasurable (f j)).measurable.eNorm.pow_const 2
  have h1 : ∀ j, Measurable fun x => ∫⁻ z, ‖k z‖ₑ ^ 2 * ‖f j (x + z)‖ₑ ^ 2 := fun j =>
    Measurable.lintegral_prod_right' (f := fun p : Pos d × Pos d =>
      ‖k p.2‖ₑ ^ 2 * ‖f j (p.1 + p.2)‖ₑ ^ 2)
      ((hkm.comp measurable_snd).mul ((hfm j).comp measurable_add))
  have h2 : ∀ j, Measurable fun x => ENNReal.ofReal (potB d - u x) *
      ∫⁻ z, ‖k z‖ₑ ^ 2 * ‖f j (x + z)‖ₑ ^ 2 := fun j =>
    (hu.const_sub _).ennreal_ofReal.mul (h1 j)
  rw [← lintegral_tsum fun j => (h2 j).aemeasurable]
  refine lintegral_congr fun x => ?_
  have h3 : ∀ j, Measurable fun z => ‖k z‖ₑ ^ 2 * ‖f j (x + z)‖ₑ ^ 2 := fun j =>
    hkm.mul ((hfm j).comp (measurable_const_add x))
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun j => (h3 j).aemeasurable]
  congr 1
  refine lintegral_congr_ae (((measurePreserving_add_left volume x).quasiMeasurePreserving.ae
    hF).mono fun z hz => ?_)
  simp only at hz ⊢
  rw [ENNReal.tsum_mul_left, hz]

/-- **Theorem 16 (local lower bound).** -/
theorem local_lower_bound [Countable ι] {χ u F : Pos d → ℝ} {Aχ Au AF : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f)
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F)
    (hF : ∀ᵐ x, ∑' j, ‖f j x‖ₑ ^ 2 = ENNReal.ofReal (F x)) (hAF : IsGradConst F AF) :
    ∫⁻ x, ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * u x) * F x) ≤
      ∑' j, kinForm (f j) + (∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
        ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2)) +
          ENNReal.ofReal (constC16 d) * (Aχ + Au + AF) := by
  have hu := h.measurable_pot
  have hub := h.abs_pot_le
  have hΛ := one_le_fermiLam d
  have hΛ0 := fermiLam_pos d
  have hb := potB_pos d
  have hb2 := potB_le_half d
  have hb0 : ∀ x, 0 ≤ potB d - u x := fun x => by linarith [(abs_le.1 (hub x)).2]
  have hm0 : ∀ x, 0 ≤ fermiLam d ^ 2 + fermiLam d * u x := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (hub x)).1 hΛ0.le
    nlinarith
  have hK0 : 0 ≤ fermiLam d ^ 2 + fermiLam d * potB d := by positivity
  set e₀ := ENNReal.ofReal (constC15 d) * (Aχ + Au) with he₀
  set cl := ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
    ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) with hcl
  -- the left side
  have l1 : ∫⁻ c : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) *
      ∑' j, ‖fourierMul (patchR c) (f j)‖ₑ ^ 2 =
        ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) * ENNReal.ofReal (∫ x, F x) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun j => (lintegral_center_norm (f j)).1]
    congr 1
    rw [tsum_congr fun j => (lintegral_center_norm (f j)).2, ← lintegral_tsum_enorm_sq,
      lintegral_congr_ae hF, ofReal_integral_eq_lintegral_ofReal hFi (.of_forall hF0)]
  -- the four terms on the right
  have l2 : ∫⁻ c : Pos d, (∑' j, (patchKin c (f j) + patchPot u c (f j)) + patchCl χ u c +
      (Metric.closedBall 0 (fermiLam d + 3 / 4)).indicator (fun _ => e₀) c) =
        ∑' j, kinForm (f j) + ENNReal.ofReal (fermiLam d) *
          (∫⁻ x, ENNReal.ofReal (potB d - u x) *
            ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ENNReal.ofReal (F (x + z))) + cl +
              e₀ * volume (Metric.closedBall (0 : Pos d) (fermiLam d + 3 / 4)) := by
    obtain ⟨c1, c2⟩ := lintegral_center_cl h.measurable_chi hu
    have c3 : ∀ j, AEMeasurable (fun c : Pos d => patchKin c (f j) + patchPot u c (f j)) volume :=
      fun j => (lintegral_center_kin (f j)).1.add (lintegral_center_pot hu (f j)).1.aemeasurable
    rw [lintegral_add_right _ (measurable_const.indicator measurableSet_closedBall),
      lintegral_add_right _ c1, c2, lintegral_indicator measurableSet_closedBall,
      setLIntegral_const, lintegral_tsum c3, ← tsum_center_pot hu hF, ← ENNReal.tsum_mul_left,
      ← _root_.tsum_add (f := fun j => kinForm (f j))]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (tsum_congr fun j => ?_) rfl) rfl
    rw [lintegral_add_right _ (lintegral_center_pot hu (f j)).1, (lintegral_center_kin (f j)).2,
      (lintegral_center_pot hu (f j)).2]
  have l3 := lintegral_mono (μ := volume) fun c => patch_inequality h c
  rw [l1, l2] at l3
  -- the volume of the ball
  have l4 : volume (Metric.closedBall (0 : Pos d) (fermiLam d + 3 / 4)) ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : Pos d) 1) * (fermiLam d + 1) ^ d) := by
    rw [Measure.addHaar_closedBall _ _ (by linarith), finrank_euclideanSpace_fin,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    gcongr
    linarith
  -- subtraction of `Λ ∫ (b - u) F`
  have hBi : Integrable fun x => (potB d - u x) * F x :=
    hFi.bdd_mul (c := potB d + potB d) (hu.const_sub _).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]
        linarith [(abs_le.1 (hub x)).1])
  have hAi : Integrable fun x => (fermiLam d ^ 2 + fermiLam d * u x) * F x := by
    refine ((hFi.const_mul (fermiLam d ^ 2 + fermiLam d * potB d)).sub
      (hBi.const_mul (fermiLam d))).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  set B := ∫ x, (potB d - u x) * F x with hB
  have hB0 : 0 ≤ B := integral_nonneg fun x => mul_nonneg (hb0 x) (hF0 x)
  have l5 : ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) * ENNReal.ofReal (∫ x, F x) =
      ENNReal.ofReal (∫ x, (fermiLam d ^ 2 + fermiLam d * u x) * F x) +
        ENNReal.ofReal (fermiLam d * B) := by
    rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add
      (integral_nonneg fun x => mul_nonneg (hm0 x) (hF0 x)) (by positivity), hB,
      ← integral_const_mul, ← integral_const_mul, ← integral_add hAi (hBi.const_mul _)]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    ring
  rw [l5] at l3
  rw [← ofReal_integral_eq_lintegral_ofReal hAi
    (.of_forall fun x => mul_nonneg (hm0 x) (hF0 x))]
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (fermiLam d * B))
    ENNReal.ofReal_ne_top).1 (l3.trans ?_)
  have l6 := lintegral_pot_le hu hub h.gradConst_pot hFm hF0 hFi hAF
  have hv0 : 0 ≤ volume.real (Metric.ball (0 : Pos d) 1) := measureReal_nonneg
  have l7 : e₀ * volume (Metric.closedBall (0 : Pos d) (fermiLam d + 3 / 4)) +
      ENNReal.ofReal (fermiLam d) * (ENNReal.ofReal (1 / 4 * constQ1 d ^ 2) * (AF + Au)) ≤
        ENNReal.ofReal (constC16 d) * (Aχ + Au + AF) := by
    rw [constC16, ENNReal.ofReal_add (mul_nonneg (constC15_nonneg d) (by positivity))
      (by positivity), add_mul]
    refine add_le_add ?_ ?_
    · rw [he₀, mul_right_comm, ENNReal.ofReal_mul (constC15_nonneg d)]
      exact mul_le_mul' (mul_le_mul' le_rfl l4) le_self_add
    · rw [← mul_assoc, ← ENNReal.ofReal_mul hΛ0.le]
      refine mul_le_mul' le_rfl ?_
      rw [add_comm AF, add_assoc]
      exact le_add_self
  calc _ ≤ ∑' j, kinForm (f j) + ENNReal.ofReal (fermiLam d) *
        (ENNReal.ofReal B + ENNReal.ofReal (1 / 4 * constQ1 d ^ 2) * (AF + Au)) + cl +
          e₀ * volume (Metric.closedBall (0 : Pos d) (fermiLam d + 3 / 4)) := by gcongr
    _ = ∑' j, kinForm (f j) + cl + (e₀ * volume (Metric.closedBall (0 : Pos d)
          (fermiLam d + 3 / 4)) + ENNReal.ofReal (fermiLam d) *
            (ENNReal.ofReal (1 / 4 * constQ1 d ^ 2) * (AF + Au))) +
              ENNReal.ofReal (fermiLam d * B) := by
        rw [ENNReal.ofReal_mul hΛ0.le]
        ring
    _ ≤ _ := by gcongr

/-- `kinForm` of the dilation `s^{d/2} f(s ·)`. -/
theorem kinForm_dilateLp {s : ℝ} (hs : 0 < s) (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    kinForm (dilateLp s hs f) = ENNReal.ofReal (s ^ 2) * kinForm f := by
  have h := dirichlet_dilateLp hs f
  rw [dirichlet_eq_kinForm, dirichlet_eq_kinForm, mul_left_comm] at h
  exact (ENNReal.mul_right_inj (by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := Real.pi_pos
    positivity) ENNReal.ofReal_ne_top).1 h

/-- The local data scaled by `s = K⁻¹`. -/
theorem IsLocalData.dilate {χ u : Pos d → ℝ} {Aχ Au : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f) {K : ℝ}
    (hK : 0 < K) : IsLocalData (fun x => χ (K⁻¹ • x)) (fun x => u (K⁻¹ • x))
      (ENNReal.ofReal (K ^ d / K ^ 2) * Aχ) (ENNReal.ofReal (K ^ d / K ^ 2) * Au)
      (fun j => dilateLp K⁻¹ (inv_pos.2 hK) (g j))
      (fun j => dilateLp K⁻¹ (inv_pos.2 hK) (f j)) where
  measurable_chi := h.measurable_chi.comp (measurable_const_smul _)
  chi_nonneg _ := h.chi_nonneg _
  chi_le_one _ := h.chi_le_one _
  memLp_chi := memLp_comp_dilation h.memLp_chi (inv_pos.2 hK)
  measurable_pot := h.measurable_pot.comp (measurable_const_smul _)
  abs_pot_le _ := h.abs_pot_le _
  gradConst_chi := h.gradConst_chi.comp_dilation_inv hK
  gradConst_pot := h.gradConst_pot.comp_dilation_inv hK
  isBessel := h.isBessel.dilate (inv_pos.2 hK)
  ae_eq j := by
    filter_upwards [coeFn_dilateLp (inv_pos.2 hK) (f j), coeFn_dilateLp (inv_pos.2 hK) (g j),
      ae_comp_dilation (h.ae_eq j) (inv_pos.2 hK)] with x h1 h2 h3
    rw [h1, h2, h3, mul_smul_comm]

/-- **Corollary 17 (every scale `K`).** -/
theorem local_lower_bound_scaled [Countable ι] {χ u F : Pos d → ℝ} {Aχ Au AF : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f)
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F)
    (hF : ∀ᵐ x, ∑' j, ‖f j x‖ₑ ^ 2 = ENNReal.ofReal (F x)) (hAF : IsGradConst F AF)
    {K : ℝ} (hK : 0 < K) :
    ∫⁻ x, ENNReal.ofReal (K ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) * F x) ≤
      ∑' j, kinForm (f j) + (∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
        ∫⁻ ξ : Pos d, ENNReal.ofReal (K ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) - ‖ξ‖ ^ 2)) +
          ENNReal.ofReal (constC16 d) * (ENNReal.ofReal (K ^ d) * Aχ + ENNReal.ofReal (K ^ d) * Au +
            ENNReal.ofReal ((K ^ d)⁻¹) * AF) := by
  have hs : 0 < K⁻¹ := inv_pos.2 hK
  set s := K⁻¹ with hsK
  have hsd : 0 < s ^ d := by positivity
  have hKd : 0 < K ^ d := by positivity
  have hsd' : s ^ d = (K ^ d)⁻¹ := by rw [hsK, inv_pow]
  have h1 := local_lower_bound (h.dilate hK) (F := fun x => s ^ d * F (s • x))
    ((hFm.comp (measurable_const_smul s)).const_mul _) (fun x => mul_nonneg hsd.le (hF0 _))
    ((hFi.comp_smul hs.ne').const_mul _)
    (by
      filter_upwards [tsum_enorm_sq_dilateLp f hs, ae_comp_dilation hF hs] with x a1 a2
      rw [a1, a2, ENNReal.ofReal_mul hsd.le])
    ((hAF.comp_dilation_inv hK).const_mul (s ^ d))
  -- the substitution `y = K x`
  have t1 : ∫⁻ x, ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * u (s • x)) *
      (s ^ d * F (s • x))) =
        ∫⁻ x, ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * u x) * F x) := by
    rw [lintegral_comp_dilation (fun x => ENNReal.ofReal ((fermiLam d ^ 2 + fermiLam d * u x) *
      (s ^ d * F x))) hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have t2 : ∫⁻ x, ENNReal.ofReal (χ (s • x) ^ 2) *
      ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u (s • x) - ‖ξ‖ ^ 2) =
        ENNReal.ofReal (K ^ d) * ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
          ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) := by
    rw [lintegral_comp_dilation (fun x => ENNReal.ofReal (χ x ^ 2) *
      ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2)) hs, hsd', inv_inv]
  have t3 : ∀ m : ℝ, ∫⁻ ξ : Pos d, ENNReal.ofReal (K ^ 2 * m - ‖ξ‖ ^ 2) =
      ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (K ^ d) *
        ∫⁻ ξ : Pos d, ENNReal.ofReal (m - ‖ξ‖ ^ 2)) := fun m => by
    have a1 := lintegral_comp_dilation
      (fun ξ : Pos d => ENNReal.ofReal (K ^ 2 * m - ‖ξ‖ ^ 2)) hK
    have a2 : ∫⁻ ξ : Pos d, ENNReal.ofReal (K ^ 2 * m - ‖K • ξ‖ ^ 2) =
        ENNReal.ofReal (K ^ 2) * ∫⁻ ξ : Pos d, ENNReal.ofReal (m - ‖ξ‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ξ => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1
      ring
    rw [a2] at a1
    rw [mul_left_comm, a1, ← mul_assoc, ← ENNReal.ofReal_mul hKd.le, mul_inv_cancel₀ hKd.ne',
      ENNReal.ofReal_one, one_mul]
  rw [t1, t2] at h1
  simp_rw [kinForm_dilateLp, ENNReal.tsum_mul_left] at h1
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (K ^ 2))
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  · have r1 : ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (s ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), hsK, inv_pow, mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    have r2 : ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (K ^ d / K ^ 2) = ENNReal.ofReal (K ^ d) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_div_cancel₀ _ (by positivity)]
    have r3 : ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal ((s ^ d) ^ 2) *
        ENNReal.ofReal (K ^ d / K ^ 2)) = ENNReal.ofReal ((K ^ d)⁻¹) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), hsd']
      congr 1
      field_simp
    have r4 : ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * ∫⁻ ξ : Pos d,
        ENNReal.ofReal (K ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) - ‖ξ‖ ^ 2) =
          ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (K ^ d) * ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
            ∫⁻ ξ : Pos d, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [t3]
      ring
    rw [r4, ← r3, ← r2, mul_add, mul_add, ← mul_assoc, r1, one_mul]
    ring

end Kinetic
