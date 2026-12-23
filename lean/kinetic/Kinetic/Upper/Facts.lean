/-
Kinetic energy at prescribed density: facts from analysis for the upper bound.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Bessel
public import Kinetic.Core.Difference
public import Kinetic.Core.Multiplier
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Facts from analysis (`notes/proof/UPPER.md`, Section 4 and (E2) to (E4))

* `L2C d` is `L²(ℝ^d; ℂ)`, the space `H` of `UPPER.md`.
* `symLp m` is the element of `L²` with the transform `m`, for `m ∈ L²` (the class `m̌` of
  `UPPER.md`, Section 1, "Symbols").  `toTest f` is a smooth real function of compact support as a
  Schwartz function; both are `0` by definition if the hypothesis fails.
* G3 `exists_fixedPoint_supBall`, G4 `fourier_product_ae_eq_zero`, G5 `integral_smul_shift`,
  G7 `norm_fourierMul_le_of_bound`, G8 `conj_fourierMul_ae` and `add_conj_fourierMul_ae`,
  G9 `lintegral_diff_le`.
* (E2) is `IsGradConst.dirichlet_le` and `isGradConst_dirichlet` in `Kinetic/Core/Difference.lean`.
  (E3) is `enorm_integral_mul_sq_le_of_gap` and `enorm_sq_le_of_gap`; here `dirichlet f` is
  `4π² t[f]`.  (E4) is `lintegral_young_sq` and `lintegral_young_sq_add`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

/-- `L²(ℝ^d; ℂ)`. -/
abbrev L2C (d : ℕ) := Lp ℂ 2 (volume : Measure (Pos d))

/-! ## Symbols -/

section Symbols

variable {d : ℕ}

open Classical in
/-- The Schwartz function of a smooth real function of compact support; `0` for all other `f`. -/
def toTest (f : Pos d → ℝ) : 𝓢(Pos d, ℂ) :=
  if h : ContDiff ℝ ∞ f ∧ HasCompactSupport f then testC f h.1 h.2 else 0

theorem toTest_apply {f : Pos d → ℝ} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : Pos d) :
    toTest f ξ = (f ξ : ℂ) := by
  rw [toTest, dite_eq_left ⟨h, hc⟩, testC_apply]

theorem conj_toTest (f : Pos d → ℝ) (ξ : Pos d) : conj (toTest f ξ) = toTest f ξ := by
  unfold toTest
  split_ifs with h
  · exact conj_testC _ _ _ ξ
  · simp

open Classical in
/-- The element of `L²` whose Fourier transform is `m`; `0` if `m` is not in `L²`. -/
def symLp (m : Pos d → ℂ) : L2C d :=
  if h : MemLp m 2 (volume : Measure (Pos d)) then
    (Lp.fourierTransformₗᵢ (Pos d) ℂ).symm (h.toLp m) else 0

theorem fourier_symLp_ae {m : Pos d → ℂ} (h : MemLp m 2 (volume : Measure (Pos d))) :
    (𝓕 (symLp m) : L2C d) =ᵐ[volume] m := by
  rw [symLp, dite_eq_left h]
  have h1 : 𝓕 ((Lp.fourierTransformₗᵢ (Pos d) ℂ).symm (h.toLp m)) = h.toLp m :=
    (Lp.fourierTransformₗᵢ (Pos d) ℂ).apply_symm_apply _
  rw [h1]
  exact h.coeFn_toLp

/-- `‖m̌‖² = ∫ |m|²`. -/
theorem norm_symLp_sq {m : Pos d → ℂ} (h : MemLp m 2 (volume : Measure (Pos d))) :
    ‖symLp m‖ ^ 2 = ∫ ξ, ‖m ξ‖ ^ 2 := by
  rw [symLp, dite_eq_left h, LinearIsometryEquiv.norm_map, norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with ξ hξ
  rw [hξ]

/-- Elements of `L²` with the same transform almost everywhere are equal. -/
theorem eq_of_fourier_ae {f g : L2C d}
    (h : (𝓕 f : L2C d) =ᵐ[volume] (𝓕 g : L2C d)) : f = g :=
  fourier_injective (Lp.ext h)

/-- `‖f‖² = ∫ |f̂|²` in `[0,∞]`. -/
theorem lintegral_fourier_enorm_sq (f : L2C d) :
    ∫⁻ ξ, ‖(𝓕 f : L2C d) ξ‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  rw [← lp_enorm_sq, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

end Symbols

/-! ## The transform of an integrable function and of a product -/

section Product

variable {d : ℕ}

/-- On `L¹ ∩ L²` the transform in `L²` is given by the integral. -/
theorem fourier_toLp_ae {f : Pos d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : L2C d) =ᵐ[volume] 𝓕 f := by
  have hL : Continuous fun p : Pos d × Pos d => innerₗ (Pos d) p.1 p.2 := continuous_inner
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgc => ?_
  let G : 𝓢(Pos d, ℂ) := testC g hg hgc
  have hG : ∀ x, G x = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, G x • (𝓕 (h2.toLp f) : L2C d) x = ∫ x, 𝓕 G x • f x := by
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

theorem fourier_fourier_schwartz (φ : 𝓢(Pos d, ℂ)) (x : Pos d) : 𝓕 (𝓕 φ) x = φ (-x) := by
  have h1 : 𝓕⁻ (𝓕 φ) (-x) = φ (-x) := by rw [FourierTransform.fourierInv_fourier_eq]
  rw [← h1, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    neg_neg]

/-- The transform of a product of Schwartz functions. -/
theorem fourier_mul_schwartz (φ ψ : 𝓢(Pos d, ℂ)) (ξ : Pos d) :
    𝓕 (fun x => φ x * ψ x) ξ = ∫ η, 𝓕 φ η * 𝓕 ψ (ξ - η) := by
  set B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ with hB
  set P : 𝓢(Pos d, ℂ) := SchwartzMap.pairing B φ ψ with hP
  have hPx : ∀ x, P x = φ x * ψ x := fun x => rfl
  have e : SchwartzMap.convolution B (𝓕 φ) (𝓕 ψ) = 𝓕 P := by
    apply (FourierTransform.fourierCLE ℂ 𝓢(Pos d, ℂ)).injective
    change 𝓕 (SchwartzMap.convolution B (𝓕 φ) (𝓕 ψ)) = 𝓕 (𝓕 P)
    rw [SchwartzMap.fourier_convolution]
    ext x
    rw [fourier_fourier_schwartz, hPx]
    change 𝓕 (𝓕 φ) x • 𝓕 (𝓕 ψ) x = _
    rw [fourier_fourier_schwartz, fourier_fourier_schwartz, smul_eq_mul]
  have h1 : SchwartzMap.convolution B (𝓕 φ) (𝓕 ψ) ξ = 𝓕 P ξ := by rw [e]
  rw [SchwartzMap.convolution_apply, SchwartzMap.fourier_coe P] at h1
  exact h1.symm

/-- `𝓕(f g) = f̂ ⋆ ĝ` at every point, for `f, g ∈ L²`. -/
theorem fourier_mul_eq_convolution (f g : L2C d) (ξ : Pos d) :
    𝓕 (fun x => f x * g x) ξ = ∫ η, (𝓕 f : L2C d) η * (𝓕 g : L2C d) (ξ - η) := by
  set B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ with hB
  let Q : L2C d →L[ℂ] L2C d →L[ℂ] ℂ := B.lpPairing volume 2 2
  have hQ : ∀ a b, Q a b = ∫ x, a x * b x := fun a b => B.lpPairing_eq_integral a b
  have mp : MeasurePreserving (fun η : Pos d => ξ - η) volume volume :=
    Measure.measurePreserving_sub_left _ ξ
  let R : L2C d →ₗᵢ[ℂ] L2C d := Lp.compMeasurePreservingₗᵢ ℂ (fun η => ξ - η) mp
  have hL : ∀ a b : L2C d, 𝓕 (fun x => a x * b x) ξ = Q (mulOp (charLp (-ξ)) a) b := fun a b => by
    rw [hQ, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_ae (charLp (-ξ)) a, charLp_ae (-ξ)] with x h1 h2
    rw [h1, h2, smul_eq_mul, mul_assoc, inner_neg_left, real_inner_comm]
    rfl
  have hR : ∀ a b : L2C d, ∫ η, a η * b (ξ - η) = Q a (R b) := fun a b => by
    rw [hQ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving b mp] with x h1
    exact congrArg (a x * ·) h1.symm
  have hd1 : DenseRange (SchwartzMap.toLpCLM ℂ (E := Pos d) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  rw [hL, hR]
  refine hd1.induction_on (p := fun f : L2C d =>
    Q (mulOp (charLp (-ξ)) f) g = Q (𝓕 f) (R (𝓕 g))) f ?_ fun φ => ?_
  · exact isClosed_eq
      (((Q.flip g).continuous.comp (mulOp (charLp (-ξ))).continuous))
      ((Q.flip (R (𝓕 g))).continuous.comp (Lp.fourierTransformₗᵢ (Pos d) ℂ).continuous)
  refine hd1.induction_on (p := fun g : L2C d =>
    Q (mulOp (charLp (-ξ)) (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ)) g =
      Q (𝓕 (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ)) (R (𝓕 g))) g ?_ fun ψ => ?_
  · exact isClosed_eq (Q _).continuous
      ((Q _).continuous.comp (R.continuous.comp (Lp.fourierTransformₗᵢ (Pos d) ℂ).continuous))
  rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply, ← hL, ← hR,
    SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  have e1 : 𝓕 (fun x => (φ.toLp 2 : L2C d) x * (ψ.toLp 2 : L2C d) x) ξ =
      𝓕 (fun x => φ x * ψ x) ξ := by
    refine Real.fourier_congr_ae ?_ ξ
    filter_upwards [φ.coeFn_toLp two_ne_zero volume, ψ.coeFn_toLp two_ne_zero volume] with x h1 h2
    rw [h1, h2]
  rw [e1, fourier_mul_schwartz]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 φ).coeFn_toLp two_ne_zero volume,
    mp.quasiMeasurePreserving.ae_eq_comp ((𝓕 ψ).coeFn_toLp two_ne_zero volume)] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2]

/-- **G4, support of a product**: if `f̂` lives on `A`, `ĝ` on `B` and `ξ ∉ A + B`, then
`∫ e(-x·ξ) f(x) g(x) dx = 0`. -/
theorem fourier_mul_eq_zero {f g : L2C d} {A B : Set (Pos d)}
    (hf : ∀ᵐ η, η ∉ A → (𝓕 f : L2C d) η = 0) (hg : ∀ᵐ η, η ∉ B → (𝓕 g : L2C d) η = 0)
    {ξ : Pos d} (hξ : ∀ a ∈ A, ∀ b ∈ B, a + b ≠ ξ) : 𝓕 (fun x => f x * g x) ξ = 0 := by
  rw [fourier_mul_eq_convolution, ← integral_zero (Pos d) ℂ]
  have mp : MeasurePreserving (fun η : Pos d => ξ - η) volume volume :=
    Measure.measurePreserving_sub_left _ ξ
  refine integral_congr_ae ?_
  filter_upwards [hf, mp.quasiMeasurePreserving.ae hg] with η h1 h2
  by_cases hA : η ∈ A
  · have hB : ξ - η ∉ B := fun hB => hξ η hA _ hB (by abel)
    rw [h2 hB, mul_zero]
  · rw [h1 hA, zero_mul]

/-- **G4** for an element `h = f g` of `L²`: its transform vanishes on every set `X` that does not
meet `A + B`. -/
theorem fourier_product_ae_eq_zero {f g h : L2C d} (hh : h =ᵐ[volume] fun x => f x * g x)
    {A B X : Set (Pos d)} (hf : ∀ᵐ η, η ∉ A → (𝓕 f : L2C d) η = 0)
    (hg : ∀ᵐ η, η ∉ B → (𝓕 g : L2C d) η = 0) (hX : ∀ ξ ∈ X, ∀ a ∈ A, ∀ b ∈ B, a + b ≠ ξ) :
    ∀ᵐ ξ, ξ ∈ X → (𝓕 h : L2C d) ξ = 0 := by
  have h1 : Integrable (fun x => f x * g x) := (Lp.memLp f).integrable_mul (Lp.memLp g)
  have h2 : MemLp (fun x => f x * g x) 2 := (memLp_congr_ae hh).1 (Lp.memLp h)
  have h3 : h = h2.toLp _ := Lp.ext (hh.trans h2.coeFn_toLp.symm)
  filter_upwards [fourier_toLp_ae h1 h2] with ξ hξ hX'
  rw [h3, hξ]
  exact fourier_mul_eq_zero hf hg (hX ξ hX')

end Product

/-! ## Averages of translates -/

section Average

variable {d : ℕ}

/-- `x ↦ g(x) φ^x` is integrable with values in `L²`, for `g ∈ L¹`. -/
theorem integrable_smul_shift {g : Pos d → ℂ} (hg : Integrable g) (φ : L2C d) :
    Integrable fun x => g x • shift x φ :=
  Integrable.mono' (hg.norm.mul_const ‖φ‖)
    (hg.aestronglyMeasurable.smul (continuous_shift φ).aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])

/-- **G5, average of translates**: if `φ̂` is bounded, then `∫ g(x) φ^x dx = φ̂(p) g` for
`g ∈ L¹ ∩ L²`. -/
theorem integral_smul_shift {φ : L2C d} (hφ : MemLp (fun ξ => (𝓕 φ : L2C d) ξ) ∞ volume)
    {g : Pos d → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    ∫ x, g x • shift x φ = fourierMul (fun ξ => (𝓕 φ : L2C d) ξ) (h2.toLp g) := by
  refine ext_inner_left ℂ fun h => ?_
  have hi : Integrable fun ξ => ⟪(𝓕 h : L2C d) ξ, (𝓕 φ : L2C d) ξ⟫_ℂ := L2.integrable_inner _ _
  have e1 : ∀ x, ⟪h, g x • shift x φ⟫_ℂ = ∫ ξ, g x *
      ((Real.fourierChar (inner ℝ (0 - x) ξ) : ℂ) *
        ⟪(𝓕 h : L2C d) ξ, (𝓕 φ : L2C d) ξ⟫_ℂ) := fun x => by
    rw [inner_smul_right, integral_const_mul, ← inner_shift_shift_eq_integral, shift_zero]
  have hp : Integrable (fun z : Pos d × Pos d => g z.1 *
      ((Real.fourierChar (inner ℝ (0 - z.1) z.2) : ℂ) *
        ⟪(𝓕 h : L2C d) z.2, (𝓕 φ : L2C d) z.2⟫_ℂ)) (volume.prod volume) := by
    have hc : Continuous fun z : Pos d × Pos d =>
        (Real.fourierChar (inner ℝ (0 - z.1) z.2) : ℂ) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
    refine ((h1.mul_prod hi).bdd_mul (c := 1) hc.aestronglyMeasurable
      (.of_forall fun z => (Circle.norm_coe _).le)).congr (.of_forall fun z => ?_)
    ring
  have e2 := (innerSL ℂ h).integral_comp_comm (integrable_smul_shift h1 φ)
  simp only [innerSL_apply_apply] at e2
  rw [← e2]
  simp only [e1]
  rw [integral_integral_swap hp, inner_fourierMul hφ]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp_ae h1 h2] with ξ hξ
  rw [hξ, Real.fourier_eq]
  simp only [RCLike.inner_apply, zero_sub, inner_neg_left]
  rw [mul_left_comm, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

end Average

/-! ## Multipliers: sup bound and complex conjugation -/

section Mult

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **G7**: `|m(p) w| ≤ ‖m̌‖₁ M` if `|w| ≤ M`, for a Schwartz symbol `m`. -/
theorem norm_fourierMul_le_of_bound (m : 𝓢(E, ℂ)) (w : Lp ℂ 2 (volume : Measure E)) {M : ℝ}
    (hM : ∀ᵐ x, ‖w x‖ ≤ M) : ∀ᵐ x, ‖fourierMul m w x‖ ≤ (∫ t, ‖(𝓕⁻ m) t‖) * M := by
  filter_upwards [fourierMul_ae_eq_convolution m w] with x hx
  rw [hx, ← integral_mul_const]
  have mp : MeasurePreserving (fun t : E => x - t) volume volume :=
    Measure.measurePreserving_sub_left _ x
  refine norm_integral_le_of_norm_le ((𝓕⁻ m).integrable.norm.mul_const _) ?_
  filter_upwards [mp.quasiMeasurePreserving.ae hM] with t ht
  rw [norm_smul]
  gcongr

/-- The kernel of the reflected symbol. -/
theorem fourierInv_comp_neg (m m' : 𝓢(E, ℂ)) (h : ∀ ξ, m' ξ = m (-ξ)) (z : E) :
    (𝓕⁻ m') z = (𝓕⁻ m) (-z) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq', ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp [h]

/-- **G8**.  For real `w` and a real symbol `m` the complex conjugate of `m(p) w` is `m(-p) w`. -/
theorem conj_fourierMul_ae (m m' : 𝓢(E, ℂ)) (hm : ∀ ξ, conj (m ξ) = m ξ)
    (h : ∀ ξ, m' ξ = m (-ξ)) (w : Lp ℂ 2 (volume : Measure E)) (hw : ∀ᵐ x, conj (w x) = w x) :
    (fun x => conj (fourierMul (m : E → ℂ) w x)) =ᵐ[volume] fourierMul (m' : E → ℂ) w := by
  filter_upwards [fourierMul_ae_eq_convolution m w, fourierMul_ae_eq_convolution m' w] with x h1 h2
  rw [h1, h2, ← integral_conj]
  have mp : MeasurePreserving (fun t : E => x - t) volume volume :=
    Measure.measurePreserving_sub_left _ x
  refine integral_congr_ae ?_
  filter_upwards [mp.quasiMeasurePreserving.ae hw] with t ht
  rw [smul_eq_mul, smul_eq_mul, map_mul, ht, fourierInv_comp_neg m m' h, fourierInv_neg_eq_conj hm]

/-- **G8**: `2 Re m(p) w = s(p) w` for real `w` and a real symbol `m` with
`m(ξ) + m(-ξ) = s(ξ)`. -/
theorem add_conj_fourierMul_ae (m m' s : 𝓢(E, ℂ)) (hm : ∀ ξ, conj (m ξ) = m ξ)
    (h : ∀ ξ, m' ξ = m (-ξ)) (hs : ∀ ξ, s ξ = m ξ + m (-ξ)) (w : Lp ℂ 2 (volume : Measure E))
    (hw : ∀ᵐ x, conj (w x) = w x) :
    (fun x => fourierMul (m : E → ℂ) w x + conj (fourierMul (m : E → ℂ) w x)) =ᵐ[volume]
      fourierMul (s : E → ℂ) w := by
  have e : (s : E → ℂ) = fun ξ => m ξ + m' ξ := funext fun ξ => by rw [hs, h]
  rw [e, fourierMul_add (memLp_top_schwartz m) (memLp_top_schwartz m')]
  filter_upwards [conj_fourierMul_ae m m' hm h w hw,
    Lp.coeFn_add (fourierMul (m : E → ℂ) w) (fourierMul (m' : E → ℂ) w)] with x h1 h2
  rw [add_apply, h2, Pi.add_apply, ← h1]

/-- **G9**: `∫ |K(x+z) - K(x)| dx ≤ |z| ∫ ‖DK‖` in `[0,∞]`. -/
theorem lintegral_diff_le {K : E → ℂ} (hK : ContDiff ℝ 1 K) (z : E) :
    ∫⁻ x, ‖K (x + z) - K x‖ₑ ≤ ‖z‖ₑ * ∫⁻ x, ‖fderiv ℝ K x‖ₑ := by
  have hc : Continuous (fderiv ℝ K) := hK.continuous_fderiv one_ne_zero
  have h1 : ∀ x, ‖K (x + z) - K x‖ₑ ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ K (x + t • z)‖ₑ * ‖z‖ₑ := by
    intro x
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => K (x + t • z)) (fderiv ℝ K (x + t • z) z) t := by
      intro t _
      have h2 : HasDerivAt (fun t : ℝ => x + t • z) z t := by
        simpa using ((hasDerivAt_id t).smul_const z).const_add x
      exact ((hK.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h2
    have hcont : Continuous fun t : ℝ => fderiv ℝ K (x + t • z) z :=
      (hc.comp (by fun_prop)).clm_apply continuous_const
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
    simp only [one_smul, zero_smul, add_zero] at h3
    rw [← h3, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
    exact ContinuousLinearMap.le_opENorm _ _
  refine (lintegral_mono h1).trans ?_
  have hm : Measurable (Function.uncurry fun (x : E) (t : ℝ) =>
      ‖fderiv ℝ K (x + t • z)‖ₑ * ‖z‖ₑ) := by
    refine Measurable.mul_const (Continuous.measurable ?_) _
    exact (hc.comp (by fun_prop : Continuous fun p : E × ℝ => p.1 + p.2 • z)).eNorm
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h4 : ∀ t : ℝ, ∫⁻ x, ‖fderiv ℝ K (x + t • z)‖ₑ * ‖z‖ₑ = ‖z‖ₑ * ∫⁻ x, ‖fderiv ℝ K x‖ₑ := by
    intro t
    rw [lintegral_mul_const' _ _ (by simp), mul_comm,
      lintegral_add_right_eq_self (fun x => ‖fderiv ℝ K x‖ₑ)]
  simp [h4]

end Mult

/-! ## The Fourier gap: (E3) -/

section Gap

variable {d : ℕ}

/-- **(E3)**: if `ĝ = 0` on `|ξ| ≤ c`, then `‖g‖² ≤ (2πc)⁻² ∫ |∇g|²`. -/
theorem enorm_sq_le_of_gap {g : L2C d} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᵐ ξ, ‖ξ‖ ≤ c → (𝓕 g : L2C d) ξ = 0) :
    ‖g‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * Real.pi * c)⁻¹ ^ 2) * dirichlet (g : Pos d → ℂ) := by
  rw [← lintegral_fourier_enorm_sq, dirichlet_eq_fourier,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hg] with ξ hξ
  rcases le_or_gt ‖ξ‖ c with h | h
  · simp [hξ h]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine le_mul_of_one_le_left (zero_le) ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_pow₀ ?_)
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    gcongr

/-- **(E3)**: if `ĝ = 0` on `|ξ| ≤ c`, then `|∫ f g|² ≤ (2πc)⁻² ∫ |∇f|² ‖g‖²` for real `f ∈ L²`.
Here `4π² t[f] = dirichlet f`. -/
theorem enorm_integral_mul_sq_le_of_gap {f : Pos d → ℝ} (hf : MemLp f 2) {g : L2C d} {c : ℝ}
    (hc : 0 < c) (hg : ∀ᵐ ξ, ‖ξ‖ ≤ c → (𝓕 g : L2C d) ξ = 0) :
    ‖∫ x, (f x : ℂ) * g x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi * c)⁻¹ ^ 2) * dirichlet f * ‖g‖ₑ ^ 2 := by
  set F : L2C d := hf.ofReal.toLp _ with hF
  have hFf : F =ᵐ[volume] fun x => (f x : ℂ) := hf.ofReal.coeFn_toLp
  have hFd : dirichlet (F : Pos d → ℂ) = dirichlet f := by
    rw [← dirichlet_ofReal, dirichlet_congr hFf]
  -- cut off the low momenta of `F`
  set A : Set (Pos d) := (Metric.closedBall 0 c)ᶜ with hA
  have hAm : MeasurableSet A := Metric.isClosed_closedBall.measurableSet.compl
  set F' : L2C d := fourierMul (A.indicator fun _ => 1) F with hF'
  have hg' : fourierMul (A.indicator fun _ => 1) g = g := by
    rw [fourierMul_indicator_eq_self_iff hAm]
    filter_upwards [hg] with ξ hξ h
    exact hξ (by simpa [hA] using h)
  have hFξ := fourier_fourierMul_ae (memLp_top_indicator hAm) F
  have hgap : ∀ᵐ ξ, ‖ξ‖ ≤ c → (𝓕 F' : L2C d) ξ = 0 := by
    filter_upwards [hFξ] with ξ hξ h
    rw [hξ, Set.indicator_of_notMem (by simpa [hA] using h), zero_smul]
  have h1 : ∫ x, (f x : ℂ) * g x = ⟪F', g⟫_ℂ := by
    rw [hF', inner_fourierMul_left]
    have e : (fun ξ => conj (A.indicator (fun _ => (1 : ℂ)) ξ)) = A.indicator fun _ => 1 := by
      funext ξ
      by_cases h : ξ ∈ A <;> simp [h]
    rw [e, hg', L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFf] with x hx
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have h2 : dirichlet (F' : Pos d → ℂ) ≤ dirichlet (F : Pos d → ℂ) := by
    rw [dirichlet_eq_fourier, dirichlet_eq_fourier]
    refine lintegral_mono_ae ?_
    filter_upwards [hFξ] with ξ hξ
    gcongr
    rw [hξ]
    by_cases h : ξ ∈ A <;> simp [h]
  calc ‖∫ x, (f x : ℂ) * g x‖ₑ ^ 2 ≤ (‖F'‖ₑ * ‖g‖ₑ) ^ 2 := by
        rw [h1]
        gcongr
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ = ‖F'‖ₑ ^ 2 * ‖g‖ₑ ^ 2 := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        refine (enorm_sq_le_of_gap hc hgap).trans ?_
        gcongr
        exact h2.trans hFd.le

end Gap

/-! ## Young's inequality: (E4) -/

section Young

variable {d : ℕ}

/-- **(E4), Young's inequality** `‖k ⋆ f‖₂ ≤ ‖k‖₁ ‖f‖₂` in `[0,∞]`, squared. -/
theorem lintegral_young_sq {k f : Pos d → ℝ≥0∞} (hk : AEMeasurable k) (hf : AEMeasurable f) :
    ∫⁻ x, (∫⁻ y, k y * f (x - y)) ^ 2 ≤ (∫⁻ y, k y) ^ 2 * ∫⁻ x, f x ^ 2 := by
  have hf' : ∀ x, AEMeasurable fun y => f (x - y) := fun x =>
    hf.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left _ x).quasiMeasurePreserving
  have h1 : ∀ x, (∫⁻ y, k y * f (x - y)) ^ 2 ≤ (∫⁻ y, k y) * ∫⁻ y, k y * f (x - y) ^ 2 :=
    fun x => sq_lintegral_mul_le hk (hf' x)
  have hK : AEMeasurable (fun p : Pos d × Pos d => k p.2 * f (p.1 - p.2) ^ 2)
      (volume.prod volume) := by
    refine (hk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (AEMeasurable.pow_const ?_ 2)
    exact hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
  calc _ ≤ ∫⁻ x, (∫⁻ y, k y) * ∫⁻ y, k y * f (x - y) ^ 2 := lintegral_mono h1
    _ = (∫⁻ y, k y) * ∫⁻ y, ∫⁻ x, k y * f (x - y) ^ 2 := by
      rw [lintegral_const_mul'' _ hK.lintegral_prod_right', lintegral_lintegral_swap hK]
    _ = (∫⁻ y, k y) * ∫⁻ y, k y * ∫⁻ x, f x ^ 2 := by
      congr 1
      refine lintegral_congr fun y => ?_
      have h2 : AEMeasurable fun x => f (x - y) ^ 2 := (hf.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume y).quasiMeasurePreserving).pow_const 2
      rw [lintegral_const_mul'' _ h2, lintegral_sub_right_eq_self (fun x => f x ^ 2) y]
    _ = _ := by rw [lintegral_mul_const'' _ hk, sq, mul_assoc]

/-- (E4) with `f(x + y)`, the form of `I_x`. -/
theorem lintegral_young_sq_add {k f : Pos d → ℝ≥0∞} (hk : AEMeasurable k) (hf : AEMeasurable f) :
    ∫⁻ x, (∫⁻ y, k y * f (x + y)) ^ 2 ≤ (∫⁻ y, k y) ^ 2 * ∫⁻ x, f x ^ 2 := by
  have h := lintegral_young_sq (hk.comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving) hf
  simp only [Function.comp_def] at h
  rw [lintegral_neg_eq_self (fun y => k y)] at h
  refine le_of_eq_of_le (lintegral_congr fun x => ?_) h
  rw [← lintegral_neg_eq_self (fun y => k y * f (x + y))]
  simp only [sub_eq_add_neg]

end Young

/-! ## The fixed point: G3 -/

section FixedPoint

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The sup ball `|w| ≤ t` is closed in `L²`. -/
theorem isClosed_supBall (t : ℝ) : IsClosed {w : Lp ℝ 2 μ | ∀ᵐ x ∂μ, |w x| ≤ t} := by
  refine isSeqClosed_iff_isClosed.1 fun w v hw hv => ?_
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have h1 : ∀ᵐ x ∂μ, ∀ n, |w n x| ≤ t := ae_all_iff.2 hw
  change ∀ᵐ x ∂μ, |v x| ≤ t
  filter_upwards [hae, h1] with x h2 h3
  exact le_of_tendsto h2.abs (Filter.Eventually.of_forall fun n => h3 (ns n))

/-- **G3**: a contraction of the sup ball `{|w| ≤ t}` in the norm of `L²` has a fixed point.  Only
the values of `N` on the ball matter. -/
theorem exists_fixedPoint_supBall {t : ℝ} (ht : 0 ≤ t) {N : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hmap : ∀ w : Lp ℝ 2 μ, (∀ᵐ x ∂μ, |w x| ≤ t) → ∀ᵐ x ∂μ, |N w x| ≤ t)
    (hL : ∀ w v : Lp ℝ 2 μ, (∀ᵐ x ∂μ, |w x| ≤ t) → (∀ᵐ x ∂μ, |v x| ≤ t) →
      ‖N w - N v‖ ≤ 1 / 2 * ‖w - v‖) :
    ∃ w : Lp ℝ 2 μ, (∀ᵐ x ∂μ, |w x| ≤ t) ∧ N w = w := by
  set S : Set (Lp ℝ 2 μ) := {w | ∀ᵐ x ∂μ, |w x| ≤ t} with hS
  have hm : Set.MapsTo N S S := fun w hw => hmap w hw
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hm.restrict N S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w v => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using hL w v w.2 v.2
  have h0 : (0 : Lp ℝ 2 μ) ∈ S := by
    change ∀ᵐ x ∂μ, |(0 : Lp ℝ 2 μ) x| ≤ t
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply, abs_zero]
    exact ht
  obtain ⟨w, hw, hfix, _⟩ := ContractingWith.exists_fixedPoint' (isClosed_supBall t).isComplete hm
    hc h0 (edist_ne_top _ _)
  exact ⟨w, hw, hfix⟩

end FixedPoint

end Kinetic
