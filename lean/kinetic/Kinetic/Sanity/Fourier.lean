/-
Kinetic energy at prescribed density: the energy in Fourier variables.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Operators
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The Dirichlet energy in Fourier variables

Mathlib's transform is `f̂(ξ) = ∫ e^{-2πi x·ξ} f(x) dx`, so the momentum is `2πξ`.

1. **`∫ |∇f|² = ∫ (2π|ξ|)² |f̂(ξ)|² dξ`** for every `f` in `L²`, with the value `∞` exactly outside
   `H¹` (`dirichlet_eq_fourier`).  So `IsWeakGradient` and `dirichlet` agree with the definition of
   `H¹` and of `-Δ` by the Fourier transform.
2. The energy is the increasing limit of the bounded forms `‖cutGrad n f‖²`, the energy of the
   momenta `|ξ| ≤ n` (`dirichlet_eq_iSup`).
3. Difference quotients: `‖f(· + h) - f‖ ≤ ‖∂_h f‖`, and conversely a bound `C t` for the
   translations by `t h` gives a weak derivative of norm at most `C`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap LineDeriv

namespace Kinetic

/-! ## Weak derivatives and the Fourier transform -/

section WeakDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Multiplication by an essentially bounded scalar function, as a bounded operator on `L²(X; K)`.
Only the bilinear map is in Mathlib (`ContinuousLinearMap.holderL`, and `•` in
`Mathlib.MeasureTheory.Function.Holder`). -/
def mulOp {X : Type*} [MeasurableSpace X] {μ : Measure X} (g : Lp ℂ ∞ μ) :
    Lp K 2 μ →L[ℂ] Lp K 2 μ :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] K →L[ℂ] K).holderL μ ∞ 2 2 g

omit [CompleteSpace K] in
theorem mulOp_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} (g : Lp ℂ ∞ μ) (f : Lp K 2 μ) :
    mulOp g f =ᵐ[μ] fun x => g x • f x :=
  ContinuousLinearMap.coeFn_holder _ _ _

/-- `g` is the weak derivative of `f` in the direction `v`: real test functions, values in any
real normed space. -/
def HasWeakDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F) (v : E) :
    Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (fderiv ℝ φ x v) • f x = -∫ x, φ x • g x

/-- The complex Schwartz function of a real test function. -/
def testC (φ : E → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : 𝓢(E, ℂ) :=
  (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem testC_apply (φ : E → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x : E) :
    testC φ h hc x = (φ x : ℂ) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lineDeriv_testC (φ : E → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v x : E) :
    (∂_{v} (testC φ h hc)) x = ((fderiv ℝ φ x v : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h1 : HasFDerivAt (fun y => (φ y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ φ x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((h.differentiable (by simp)) x).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℂ => L v) h1.fderiv

/-- Weak derivative against test functions = derivative of tempered distributions. -/
theorem hasWeakDeriv_iff_lineDeriv (f g : Lp K 2 (volume : Measure E)) (v : E) :
    HasWeakDeriv f g v ↔ ∂_{v} (f : 𝓢'(E, K)) = (g : 𝓢'(E, K)) := by
  constructor
  · intro h
    -- both sides are continuous in the Schwartz function, compactly supported ones are dense
    have key : ∀ φ : 𝓢(E, ℂ), (∂_{v} (f : 𝓢'(E, K))) φ = (g : 𝓢'(E, K)) φ := by
      have hcl : IsClosed {φ : 𝓢(E, ℂ) | (∂_{v} (f : 𝓢'(E, K))) φ = (g : 𝓢'(E, K)) φ} :=
        isClosed_eq (∂_{v} (f : 𝓢'(E, K))).continuous (g : 𝓢'(E, K)).continuous
      refine fun φ => (hcl.closure_subset_iff.2 ?_) (SchwartzMap.dense_hasCompactSupport φ)
      intro φ hφ
      have hφc : HasCompactSupport (φ : E → ℂ) := hφ
      have hre : ContDiff ℝ ∞ fun x => (φ x).re := Complex.reCLM.contDiff.comp (φ.smooth ⊤)
      have him : ContDiff ℝ ∞ fun x => (φ x).im := Complex.imCLM.contDiff.comp (φ.smooth ⊤)
      have hrec : HasCompactSupport fun x => (φ x).re := hφc.comp_left (g := Complex.re) rfl
      have himc : HasCompactSupport fun x => (φ x).im := hφc.comp_left (g := Complex.im) rfl
      have hdec : φ = testC _ hre hrec + Complex.I • testC _ him himc := by
        ext x
        simp [testC_apply, mul_comm Complex.I]
      have real_case : ∀ (ψ : E → ℝ) (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ),
          (∂_{v} (f : 𝓢'(E, K))) (testC ψ h1 h2) = (g : 𝓢'(E, K)) (testC ψ h1 h2) := by
        intro ψ h1 h2
        have h3 := h ψ h1 h2
        rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, Lp.toTemperedDistribution_apply,
          Lp.toTemperedDistribution_apply]
        simp only [lineDeriv_testC, testC_apply, Complex.coe_smul]
        rw [h3, neg_neg]
      simp only [Set.mem_ofPred_eq]
      rw [hdec, map_add, map_add, map_smul, map_smul, real_case, real_case]
    ext φ
    exact key φ
  · intro h φ h1 h2
    have h3 := congrArg (fun T : 𝓢'(E, K) => T (testC φ h1 h2)) h
    simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
      Lp.toTemperedDistribution_apply, lineDeriv_testC, testC_apply, Complex.coe_smul] at h3
    rw [← h3, neg_neg]

/-- The Fourier characterization of a weak derivative in `L²`, any dimension, Hilbert values. -/
theorem hasWeakDeriv_iff_fourier (f g : Lp K 2 (volume : Measure E)) (v : E) :
    HasWeakDeriv f g v ↔
      (𝓕 g : Lp K 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ => (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ) : ℂ) • (𝓕 f : Lp K 2 volume) ξ := by
  have htg : (fun ξ : E => (inner ℝ ξ v : ℝ)).HasTemperateGrowth := by fun_prop
  have htg' : (fun ξ : E => ((inner ℝ ξ v : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  -- the pairing of the right side
  have pair : ∀ u : 𝓢(E, ℂ), (𝓕 (∂_{v} (f : 𝓢'(E, K)))) u =
      ∫ ξ, u ξ • ((2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ) : ℂ) • (𝓕 f : Lp K 2 volume) ξ) := by
    intro u
    rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
      smul_apply, TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply htg', smul_smul, smul_eq_mul]
    congr 1
    ring
  rw [hasWeakDeriv_iff_lineDeriv]
  constructor
  · intro h
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) ?_ ?_
    · have h0 : LocallyIntegrable (𝓕 f : Lp K 2 (volume : Measure E)) volume :=
        (Lp.memLp _).locallyIntegrable (by norm_num)
      exact h0.continuous_smul (g := fun ξ : E => (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ) : ℂ))
        (by fun_prop)
    · intro φ h1 h2
      have h3 := pair (testC φ h1 h2)
      rw [h, Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply] at h3
      simpa only [testC_apply, Complex.coe_smul] using h3
  · intro h
    have : 𝓕 (∂_{v} (f : 𝓢'(E, K))) = 𝓕 (g : 𝓢'(E, K)) := by
      ext u
      rw [pair, Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [h] with ξ hξ
      rw [hξ]
    have h2 := congrArg (fun T : 𝓢'(E, K) => 𝓕⁻ T) this
    simpa using h2

/-! ## Translations and difference quotients -/

/-- Translation on `L²`. -/
def translate (h : E) : Lp K 2 (volume : Measure E) →ₗᵢ[ℂ] Lp K 2 (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + h) (measurePreserving_add_right volume h)

omit [CompleteSpace K] in
theorem translate_ae (h : E) (f : Lp K 2 (volume : Measure E)) :
    translate h f =ᵐ[volume] fun x => f (x + h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)

/-- The character `ξ ↦ e(⟨h, ξ⟩)` as an element of `L^∞`. -/
def charLp (h : E) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_of_bound (f := fun ξ : E => (Real.fourierChar (inner ℝ h ξ) : ℂ))
    (by have := Real.continuous_fourierChar; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun ξ => by simp)).toLp _

theorem charLp_ae (h : E) :
    charLp h =ᵐ[volume] fun ξ : E => (Real.fourierChar (inner ℝ h ξ) : ℂ) :=
  MemLp.coeFn_toLp _

/-- Fourier transform of a translate, on `L²`. -/
theorem fourier_translate (h : E) (f : Lp K 2 (volume : Measure E)) :
    (𝓕 (translate h f) : Lp K 2 (volume : Measure E)) = mulOp (charLp h) (𝓕 f) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) K 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine DenseRange.induction_on (p := fun f : Lp K 2 (volume : Measure E) =>
    (𝓕 (translate h f) : Lp K 2 (volume : Measure E)) = mulOp (charLp h) (𝓕 f)) hd f ?_ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ E K).continuous.comp (translate h).continuous)
      ((mulOp (charLp h)).continuous.comp (Lp.fourierTransformₗᵢ E K).continuous)
  · intro φ
    have h1 : translate h (φ.toLp 2) = (φ.compSubConstCLM ℂ (-h)).toLp 2 := by
      refine Lp.ext ?_
      filter_upwards [translate_ae h (φ.toLp 2), (φ.compSubConstCLM ℂ (-h)).coeFn_toLp two_ne_zero,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp two_ne_zero)] with x h1 h2 h3
      rw [h1, h2]
      simpa using h3
    rw [SchwartzMap.toLpCLM_apply, h1, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕 (φ.compSubConstCLM ℂ (-h))).coeFn_toLp two_ne_zero volume,
      mulOp_ae (charLp h) ((𝓕 φ).toLp 2), (𝓕 φ).coeFn_toLp two_ne_zero volume, charLp_ae h]
      with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    have h5 := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ E) (φ : E → K) h) ξ
    have h6 : (φ : E → K) ∘ (fun v => v + h) = (φ.compSubConstCLM ℂ (-h) : 𝓢(E, K)) := by
      ext x; simp
    rw [h6] at h5
    exact h5

theorem norm_fourierChar_sub_one_le (t : ℝ) : ‖(Real.fourierChar t : ℂ) - 1‖ ≤ 2 * Real.pi * |t| := by
  rw [Real.fourierChar_apply]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  rw [mul_comm Complex.I] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- `‖f(· + h) - f‖₂ ≤ ‖∂_h f‖₂` for a weak derivative, sharp constant. -/
theorem norm_translate_sub_le {f g : Lp K 2 (volume : Measure E)} {h : E} (hw : HasWeakDeriv f g h) :
    ‖translate h f - f‖ ≤ ‖g‖ := by
  rw [← Lp.norm_fourier_eq (translate h f - f), ← Lp.norm_fourier_eq g, FourierTransform.fourier_sub,
    fourier_translate]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(hasWeakDeriv_iff_fourier f g h).1 hw, mulOp_ae (charLp h) (𝓕 f), charLp_ae h,
    Lp.coeFn_sub (mulOp (charLp h) (𝓕 f)) (𝓕 f)] with ξ h1 h2 h3 h4
  have h5 : ∀ (c : ℂ) (y : K), c • y - y = (c - 1) • y := fun c y => by rw [sub_smul, one_smul]
  rw [h4, Pi.sub_apply, h2, h3, h1, h5, norm_smul, norm_smul]
  gcongr
  refine (norm_fourierChar_sub_one_le _).trans (le_of_eq ?_)
  simp [real_inner_comm, abs_of_pos Real.pi_pos]

/-- Converse (difference quotients): a Lipschitz bound for translations in `L²` gives a weak
derivative in `L²` with the same constant. -/
theorem exists_hasWeakDeriv_of_translate_le (f : Lp K 2 (volume : Measure E)) (h : E) (C : ℝ)
    (hC : ∀ t : ℝ, 0 < t → ‖translate (t • h) f - f‖ ≤ C * t) :
    ∃ g : Lp K 2 (volume : Measure E), HasWeakDeriv f g h ∧ ‖g‖ ≤ C := by
  set F : Lp K 2 (volume : Measure E) := 𝓕 f with hF
  set m : E → ℂ := fun ξ => (2 * Real.pi * Complex.I * (inner ℝ ξ h : ℝ) : ℂ) with hm
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 one_pos)
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  set q : ℕ → E → K := fun n ξ =>
    (((t n : ℝ) : ℂ)⁻¹ * ((Real.fourierChar (inner ℝ (t n • h) ξ) : ℂ) - 1)) • F ξ with hq
  have hmc : Continuous m := by fun_prop
  have hqm : ∀ n, AEStronglyMeasurable (q n) volume := fun n => by
    refine AEStronglyMeasurable.smul ?_ (Lp.aestronglyMeasurable F)
    have := Real.continuous_fourierChar
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hlim : ∀ᵐ ξ ∂(volume : Measure E),
      Filter.Tendsto (fun n => q n ξ) Filter.atTop (nhds (m ξ • F ξ)) := by
    refine Filter.Eventually.of_forall fun ξ => Filter.Tendsto.smul_const ?_ _
    have hd : HasDerivAt (fun s : ℝ => (Real.fourierChar (s * inner ℝ h ξ) : ℂ)) (m ξ) 0 := by
      have h1 := Real.hasDerivAt_fourierChar (0 * inner ℝ h ξ)
      have h2 := h1.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ h ξ))
      have h3 : m ξ = (1 * inner ℝ h ξ : ℝ) •
          (2 * Real.pi * Complex.I * (Real.fourierChar (0 * inner ℝ h ξ) : ℂ)) := by
        rw [Complex.real_smul]
        simp [hm, real_inner_comm, mul_comm]
      rw [h3]
      exact h2
    have h3 := hd.tendsto_slope_zero_right
    have h4 : Filter.Tendsto t Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall htpos⟩
    refine (h3.comp h4).congr fun n => ?_
    simp [inner_smul_left]
  have hbound : ∀ n, eLpNorm (q n) 2 volume ≤ ENNReal.ofReal C := fun n => by
    have h1 : q n =ᵐ[volume] ((((t n : ℝ) : ℂ)⁻¹ • 𝓕 (translate (t n • h) f - f) :
        Lp K 2 (volume : Measure E)) : E → K) := by
      rw [FourierTransform.fourier_sub, fourier_translate]
      filter_upwards [Lp.coeFn_smul (((t n : ℝ) : ℂ)⁻¹) (mulOp (charLp (t n • h)) (𝓕 f) - 𝓕 f),
        mulOp_ae (charLp (t n • h)) (𝓕 f), charLp_ae (t n • h),
        Lp.coeFn_sub (mulOp (charLp (t n • h)) (𝓕 f)) (𝓕 f)] with ξ h1 h2 h3 h4
      rw [h1, Pi.smul_apply, h4, Pi.sub_apply, h2, h3]
      simp only [hq, hF, mul_smul, sub_smul, one_smul]
    rw [eLpNorm_congr_ae h1, ← Lp.eNorm_def, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_smul, Lp.norm_fourier_eq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (htpos n).le, inv_mul_le_iff₀ (htpos n), mul_comm]
    exact hC _ (htpos n)
  have hlimm : AEStronglyMeasurable (fun ξ => m ξ • F ξ) volume :=
    hmc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  have hfin : eLpNorm (fun ξ => m ξ • F ξ) 2 volume ≤ ENNReal.ofReal C := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hqm _ hlimm hlim).trans ?_
    refine (Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound)).trans ?_
    simp
  have hmem : MemLp (fun ξ => m ξ • F ξ) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hfin.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨𝓕⁻ (hmem.toLp _), ?_, ?_⟩
  · rw [hasWeakDeriv_iff_fourier, fourier_fourierInv_eq]
    exact hmem.coeFn_toLp
  · rw [← Lp.norm_fourier_eq, fourier_fourierInv_eq, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hfin
omit [CompleteSpace K] in
/-- The weak derivative is linear in the direction. -/
theorem HasWeakDeriv.smul_dir {f g : E → K} {h : E} (hw : HasWeakDeriv f g h) (t : ℝ) :
    HasWeakDeriv f (fun x => t • g x) (t • h) := by
  intro φ h1 h2
  have := congrArg (fun y => t • y) (hw φ h1 h2)
  simpa only [map_smul, smul_eq_mul, mul_smul, integral_smul, smul_neg, smul_comm _ t] using this

/-! ## The energy as an integral over momenta -/

omit [CompleteSpace K] in
theorem norm_sq_eq_integral (f : Lp K 2 (volume : Measure E)) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h1 := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∀ x, ⟪f x, f x⟫_ℂ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp_rw [h2] at h1
  rw [integral_complex_ofReal] at h1
  exact Complex.ofReal_injective (by rw [← h1]; push_cast; rfl)

/-- `Σ_j ‖∂_j f‖² = ∫ (2π|ξ|)² |𝓕 f|²`. -/
theorem sum_norm_sq_weakDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : Lp K 2 (volume : Measure E)} {g : ι → Lp K 2 (volume : Measure E)}
    (hw : ∀ i, HasWeakDeriv f (g i) (b i)) :
    Integrable (fun ξ => (2 * Real.pi * ‖ξ‖) ^ 2 * ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2) ∧
    ∑ i, ‖g i‖ ^ 2 =
      ∫ ξ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2 := by
  have h1 : ∀ i, (fun ξ => ‖(𝓕 (g i) : Lp K 2 (volume : Measure E)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => (2 * Real.pi) ^ 2 * (inner ℝ ξ (b i)) ^ 2 *
        ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2 := fun i => by
    filter_upwards [(hasWeakDeriv_iff_fourier f (g i) (b i)).1 (hw i)] with ξ hξ
    rw [hξ, norm_smul, mul_pow]
    congr 1
    simp [mul_pow, abs_of_pos Real.pi_pos]
  have h2 : ∀ i, Integrable (fun ξ => ‖(𝓕 (g i) : Lp K 2 (volume : Measure E)) ξ‖ ^ 2) := fun i =>
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have h3 : ∀ ξ : E, ∑ i, (2 * Real.pi) ^ 2 * (inner ℝ ξ (b i)) ^ 2 *
      ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2 =
      (2 * Real.pi * ‖ξ‖) ^ 2 * ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2 := fun ξ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_pow (2 * Real.pi) ‖ξ‖]
    congr 2
    have := b.sum_sq_norm_inner_left ξ
    simpa using this
  have h4 : ∀ i, Integrable (fun ξ => (2 * Real.pi) ^ 2 * (inner ℝ ξ (b i)) ^ 2 *
        ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2) := fun i => (h2 i).congr (h1 i)
  refine ⟨(integrable_finsetSum Finset.univ fun i _ => h4 i).congr
    (Filter.Eventually.of_forall fun ξ => h3 ξ), ?_⟩
  calc ∑ i, ‖g i‖ ^ 2 = ∑ i, ∫ ξ, (2 * Real.pi) ^ 2 * (inner ℝ ξ (b i)) ^ 2 *
        ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Lp.norm_fourier_eq, norm_sq_eq_integral, integral_congr_ae (h1 i)]
    _ = _ := by
        rw [← integral_finsetSum _ fun i _ => h4 i]
        exact integral_congr_ae (Filter.Eventually.of_forall h3)

end WeakDerivative

section Dirichlet

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- `IsWeakGradient` is the weak derivative in each coordinate direction. -/
theorem isWeakGradient_iff_hasWeakDeriv {f : Lp K 2 (volume : Measure (Pos d))}
    {G : Fin d → Lp K 2 (volume : Measure (Pos d))} :
    IsWeakGradient (f : Pos d → K) (fun j => G j) ↔
      ∀ j, HasWeakDeriv f (G j) (EuclideanSpace.single j 1) :=
  ⟨fun h j φ h1 h2 => h.integral_eq j φ h1 h2,
    fun h => ⟨Lp.memLp f, fun _ => Lp.memLp _, fun j φ h1 h2 => h j φ h1 h2⟩⟩

/-- `∫ |∇f|² = ∫ (2π|ξ|)² |f̂(ξ)|² dξ`, also with the value `∞`. -/
theorem dirichlet_eq_fourier (f : Lp K 2 (volume : Measure (Pos d))) :
    dirichlet (f : Pos d → K) = ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) *
      ‖(𝓕 f : Lp K 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2 := by
  by_cases hf : MemH1 (f : Pos d → K)
  · obtain ⟨G, hG⟩ := hf.exists_grad
    have h1 := sum_norm_sq_weakDeriv (EuclideanSpace.basisFun (Fin d) ℝ) (f := f) (g := G)
      (fun j => by simpa using isWeakGradient_iff_hasWeakDeriv.1 hG j)
    rw [dirichlet_eq hG]
    simp_rw [← enorm_sq_eq_lintegral, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, h1.2,
      ofReal_integral_eq_lintegral_ofReal h1.1 (.of_forall fun ξ => by positivity)]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
  · rw [dirichlet_eq_top hf]
    by_contra hne
    refine hf ?_
    have hfin : ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) *
      ‖(𝓕 f : Lp K 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2 < ⊤ := lt_top_iff_ne_top.2 (Ne.symm hne)
    have hm (j : Fin d) : MemLp (fun ξ : Pos d =>
        (2 * Real.pi * Complex.I * (inner ℝ ξ (EuclideanSpace.single j 1 : Pos d) : ℝ) : ℂ) •
          (𝓕 f : Lp K 2 volume) ξ) 2 volume := by
      have hae : AEStronglyMeasurable (fun ξ : Pos d =>
        (2 * Real.pi * Complex.I * (inner ℝ ξ (EuclideanSpace.single j 1 : Pos d) : ℝ) : ℂ) •
          (𝓕 f : Lp K 2 volume) ξ) volume :=
        (by fun_prop : Continuous fun ξ : Pos d => (2 * Real.pi * Complex.I *
          (inner ℝ ξ (EuclideanSpace.single j 1 : Pos d) : ℝ) : ℂ)).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable _)
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hae]
      refine lt_of_le_of_lt (lintegral_mono fun ξ => ?_) hfin
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
      rw [eNorm_smul, mul_pow]
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := abs_real_inner_le_norm ξ (EuclideanSpace.single j 1 : Pos d)
      have h3 : ‖(2 * Real.pi * Complex.I *
          (inner ℝ ξ (EuclideanSpace.single j 1 : Pos d) : ℝ) : ℂ)‖ =
          2 * Real.pi * |inner ℝ ξ (EuclideanSpace.single j 1 : Pos d)| := by
        simp [abs_of_pos Real.pi_pos]
      rw [h3]
      have h4 : ‖(EuclideanSpace.single j 1 : Pos d)‖ = 1 := by simp
      rw [h4, mul_one] at h2
      gcongr
    refine ⟨fun j => (𝓕⁻ ((hm j).toLp _) : Lp K 2 (volume : Measure (Pos d))),
      isWeakGradient_iff_hasWeakDeriv.2 fun j => ?_⟩
    rw [hasWeakDeriv_iff_fourier, fourier_fourierInv_eq]
    exact (hm j).coeFn_toLp

/-! ## Cutoffs in momentum -/

/-- The bounded function `2π|ξ| 1_{|ξ|≤n}`. -/
noncomputable def cutSymbol (d n : ℕ) : Lp ℂ ∞ (volume : Measure (Pos d)) :=
  (memLp_top_of_bound (f := (Metric.closedBall (0 : Pos d) n).indicator
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ))
    ((by fun_prop : Continuous fun ξ : Pos d =>
      ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ)).aestronglyMeasurable.indicator
        Metric.isClosed_closedBall.measurableSet) (2 * Real.pi * n)
    (.of_forall fun ξ => by
      by_cases h : ξ ∈ Metric.closedBall (0 : Pos d) n
      · rw [Set.indicator_of_mem h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr
        simpa using h
      · rw [Set.indicator_of_notMem h, norm_zero]
        positivity)).toLp _

theorem cutSymbol_ae (d n : ℕ) : cutSymbol d n =ᵐ[volume] (Metric.closedBall (0 : Pos d) n).indicator
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) := MemLp.coeFn_toLp _

/-- The bounded operator `f ↦ 2π|ξ| 1_{|ξ|≤n} f̂` on `L²`. -/
noncomputable def cutGrad (n : ℕ) :
    Lp K 2 (volume : Measure (Pos d)) →L[ℂ] Lp K 2 (volume : Measure (Pos d)) :=
  mulOp (cutSymbol d n) ∘L
    (Lp.fourierTransformₗᵢ (Pos d) K).toContinuousLinearEquiv.toContinuousLinearMap

theorem enorm_cutGrad (n : ℕ) (f : Lp K 2 (volume : Measure (Pos d))) :
    ‖cutGrad n f‖ₑ ^ 2 = ∫⁻ ξ, (Metric.closedBall (0 : Pos d) n).indicator (fun ξ =>
      ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) *
        ‖(𝓕 f : Lp K 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2) ξ := by
  rw [enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  have h1 : cutGrad n f = mulOp (cutSymbol d n) (𝓕 f : Lp K 2 (volume : Measure (Pos d))) := rfl
  rw [h1]
  filter_upwards [mulOp_ae (cutSymbol d n) (𝓕 f : Lp K 2 (volume : Measure (Pos d))),
    cutSymbol_ae d n] with ξ h2 h3
  rw [h2, h3]
  by_cases h : ξ ∈ Metric.closedBall (0 : Pos d) n
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, eNorm_smul, mul_pow, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

theorem cutGrad_mono (f : Lp K 2 (volume : Measure (Pos d))) :
    Monotone fun n : ℕ => ‖cutGrad n f‖ₑ ^ 2 := by
  intro m n hmn
  simp only [enorm_cutGrad]
  refine lintegral_mono fun ξ => ?_
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ => bot_le) ξ
  exact Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)

/-- The energy is the increasing limit of the energies of the momenta `|ξ| ≤ n`. -/
theorem dirichlet_eq_iSup (f : Lp K 2 (volume : Measure (Pos d))) :
    dirichlet (f : Pos d → K) = ⨆ n : ℕ, ‖cutGrad n f‖ₑ ^ 2 := by
  simp_rw [enorm_cutGrad]
  rw [dirichlet_eq_fourier, ← lintegral_iSup']
  · refine lintegral_congr fun ξ => ?_
    refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self' (fun _ _ => bot_le) ξ)
    obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
    refine le_iSup_of_le n (le_of_eq ?_)
    rw [Set.indicator_of_mem (by simpa using hn)]
  · intro n
    refine AEMeasurable.indicator ?_ Metric.isClosed_closedBall.measurableSet
    refine AEMeasurable.mul (f := fun ξ : Pos d => ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2))
      (by fun_prop) ?_
    exact (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  · refine .of_forall fun ξ m n hmn => ?_
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => bot_le) ξ
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)

end Dirichlet

end Kinetic
