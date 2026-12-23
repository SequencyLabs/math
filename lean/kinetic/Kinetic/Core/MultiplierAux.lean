/-
Kinetic energy at prescribed density: multiplication operators, Fourier multipliers, translations.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Fourier
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Multiplication operators, Fourier multipliers and translations on `L²(E; K)`

`E` is a finite-dimensional real inner product space, `K` a complex Hilbert space.

* `mulFn a` is the multiplication by the function `a : E → ℂ`, and `fourierMul m` is `m(p)`, the
  operator with `𝓕 (m(p) f) = m · 𝓕 f`.  Both take *functions*, not classes.  The hypothesis
  is `MemLp a ∞ volume` (use `memLp_top_ofReal`, `memLp_top_indicator`); without it both operators
  are `0` by definition.  Therefore adjoints, scalar multiples, norm bounds and the dependence on
  the function almost everywhere hold without any hypothesis; sums and products need it.
* `shift a f = f(· - a)` is unitary.  It is `translate (-a) f`.
* Every rule for `mulFn` has the same name with `fourierMul`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ## Bounded functions -/

/-- A bounded measurable real function, as a complex function in `L^∞`. -/
theorem memLp_top_ofReal {a : E → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ x, |a x| ≤ C) :
    MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp ha).aestronglyMeasurable C
    (.of_forall fun x => by simpa using hC x)

/-- The indicator function of a measurable set is in `L^∞`. -/
theorem memLp_top_indicator {A : Set E} (hA : MeasurableSet A) :
    MemLp (A.indicator fun _ => (1 : ℂ)) ∞ (volume : Measure E) :=
  (memLp_top_const 1).indicator hA.nullMeasurableSet

/-- Sums, differences and products of functions in `L^∞`, in applied form. -/
theorem memLp_top_add {a b : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (hb : MemLp b ∞ (volume : Measure E)) :
    MemLp (fun x => a x + b x) ∞ (volume : Measure E) := ha.add hb

theorem memLp_top_sub {a b : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (hb : MemLp b ∞ (volume : Measure E)) :
    MemLp (fun x => a x - b x) ∞ (volume : Measure E) := ha.sub hb

theorem memLp_top_mul {a b : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (hb : MemLp b ∞ (volume : Measure E)) :
    MemLp (fun x => a x * b x) ∞ (volume : Measure E) := ha.mul hb

/-! ## Multiplication operators -/

section MulFn

open Classical in
/-- Multiplication by the function `a`, as a bounded operator on `L²(E; K)`.  It is `0` by
definition if `a` is not essentially bounded and measurable. -/
def mulFn (a : E → ℂ) : Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E) :=
  if h : MemLp a ∞ (volume : Measure E) then mulOp (h.toLp a) else 0

theorem mulFn_ae {a : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (f : Lp K 2 (volume : Measure E)) : mulFn a f =ᵐ[volume] fun x => a x • f x := by
  rw [mulFn, dite_eq_left ha]
  filter_upwards [mulOp_ae (ha.toLp a) f, ha.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem mulFn_of_not {a : E → ℂ} (ha : ¬ MemLp a ∞ (volume : Measure E)) :
    (mulFn a : Lp K 2 (volume : Measure E) →L[ℂ] _) = 0 := dite_eq_right ha

/-- `mulFn a` depends on `a` only almost everywhere. -/
theorem mulFn_congr {a b : E → ℂ} (h : a =ᵐ[volume] b) :
    (mulFn a : Lp K 2 (volume : Measure E) →L[ℂ] _) = mulFn b := by
  by_cases ha : MemLp a ∞ (volume : Measure E)
  · ext1 f
    refine Lp.ext ?_
    filter_upwards [mulFn_ae ha f, mulFn_ae ((memLp_congr_ae h).1 ha) f, h] with x h1 h2 h3
    rw [h1, h2, h3]
  · rw [mulFn_of_not ha, mulFn_of_not fun hb => ha ((memLp_congr_ae h).2 hb)]

theorem mulFn_zero : (mulFn (fun _ => 0) : Lp K 2 (volume : Measure E) →L[ℂ] _) = 0 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mulFn_ae (memLp_top_const 0) f, Lp.coeFn_zero K 2 (volume : Measure E)]
    with x h1 h2
  rw [h1, zero_smul, zero_apply, h2, Pi.zero_apply]

theorem mulFn_one : (mulFn (fun _ => 1) : Lp K 2 (volume : Measure E) →L[ℂ] _) = 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mulFn_ae (memLp_top_const 1) f] with x h1
  rw [h1, one_smul, one_apply_eq_self]

theorem mulFn_add {a b : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (hb : MemLp b ∞ (volume : Measure E)) :
    (mulFn (fun x => a x + b x) : Lp K 2 (volume : Measure E) →L[ℂ] _) = mulFn a + mulFn b := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mulFn_ae (ha.add hb) f, mulFn_ae ha f, mulFn_ae hb f,
    Lp.coeFn_add (mulFn a f) (mulFn b f)] with x h1 h2 h3 h4
  rw [add_apply, h4, Pi.add_apply, h2, h3, ← add_smul]
  exact h1

theorem mulFn_const_mul (c : ℂ) (a : E → ℂ) :
    (mulFn (fun x => c * a x) : Lp K 2 (volume : Measure E) →L[ℂ] _) = c • mulFn a := by
  by_cases ha : MemLp a ∞ (volume : Measure E)
  · ext1 f
    refine Lp.ext ?_
    filter_upwards [mulFn_ae (ha.const_mul c) f, mulFn_ae ha f,
      Lp.coeFn_smul c (mulFn a f)] with x h1 h2 h3
    rw [smul_apply, h3, Pi.smul_apply, h2, smul_smul]
    exact h1
  · rw [mulFn_of_not ha]
    refine Eq.trans ?_ (smul_zero (A := Lp K 2 (volume : Measure E) →L[ℂ]
      Lp K 2 (volume : Measure E)) c).symm
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_mul]
      exact mulFn_zero
    · refine mulFn_of_not fun h => ha ?_
      have := h.const_mul c⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hc] using this

theorem mulFn_const (c : ℂ) :
    (mulFn (fun _ => c) : Lp K 2 (volume : Measure E) →L[ℂ] _) = c • 1 := by
  rw [← mulFn_one, ← mulFn_const_mul]
  simp_rw [mul_one]

theorem mulFn_neg (a : E → ℂ) :
    (mulFn (fun x => -a x) : Lp K 2 (volume : Measure E) →L[ℂ] _) = -mulFn a := by
  refine Eq.trans (congrArg mulFn (funext fun x => (neg_one_mul (a x)).symm)) ?_
  exact (mulFn_const_mul (-1) a).trans (neg_one_smul ℂ (mulFn a))

theorem mulFn_sub {a b : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (hb : MemLp b ∞ (volume : Measure E)) :
    (mulFn (fun x => a x - b x) : Lp K 2 (volume : Measure E) →L[ℂ] _) = mulFn a - mulFn b := by
  simp_rw [sub_eq_add_neg]
  exact (mulFn_add ha hb.neg).trans (congrArg _ (mulFn_neg b))

/-- Products of functions are products of operators. -/
theorem mulFn_mul {a b : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (hb : MemLp b ∞ (volume : Measure E)) :
    (mulFn (fun x => a x * b x) : Lp K 2 (volume : Measure E) →L[ℂ] _) = mulFn a * mulFn b := by
  have hab := memLp_top_mul ha hb
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mulFn_ae hab f, mulFn_ae hb f, mulFn_ae ha (mulFn b f)] with x h1 h2 h3
  rw [mul_apply_eq_comp, h1, h3, h2, smul_smul]

/-- `‖a‖ ≤ ess sup |a|`. -/
theorem norm_mulFn_le {a : E → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x, ‖a x‖ ≤ C) :
    ‖(mulFn a : Lp K 2 (volume : Measure E) →L[ℂ] _)‖ ≤ C := by
  by_cases ha : MemLp a ∞ (volume : Measure E)
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mulFn_ae ha f, h] with x h1 h2
    rw [h1, norm_smul]
    gcongr
  · rw [mulFn_of_not ha, ContinuousLinearMap.opNorm_zero]
    exact hC

theorem memLp_top_conj_iff {a : E → ℂ} :
    MemLp (fun x => conj (a x)) ∞ (volume : Measure E) ↔ MemLp a ∞ (volume : Measure E) := by
  have h : ∀ {b : E → ℂ}, MemLp b ∞ (volume : Measure E) →
      MemLp (fun x => conj (b x)) ∞ (volume : Measure E) := fun hb =>
    hb.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable)
      (.of_forall fun x => by simp)
  exact ⟨fun ha => by simpa using h ha, h⟩

/-- `⟨f, a g⟩ = ∫ a ⟨f(x), g(x)⟩ dx`; the integrand is integrable (`integrable_mul_inner`). -/
theorem inner_mulFn {a : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (f g : Lp K 2 (volume : Measure E)) : ⟪f, mulFn a g⟫_ℂ = ∫ x, a x * ⟪f x, g x⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulFn_ae ha g] with x h1
  rw [h1, inner_smul_right]

theorem integrable_mul_inner {a : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (f g : Lp K 2 (volume : Measure E)) : Integrable fun x => a x * ⟪f x, g x⟫_ℂ := by
  refine (L2.integrable_inner (𝕜 := ℂ) f (mulFn a g)).congr ?_
  filter_upwards [mulFn_ae ha g] with x h1
  rw [h1, inner_smul_right]

theorem inner_mulFn_left (a : E → ℂ) (f g : Lp K 2 (volume : Measure E)) :
    ⟪mulFn a f, g⟫_ℂ = ⟪f, mulFn (fun x => conj (a x)) g⟫_ℂ := by
  by_cases ha : MemLp a ∞ (volume : Measure E)
  · rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulFn_ae ha f, mulFn_ae (memLp_top_conj_iff.2 ha) g] with x h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right]
  · rw [mulFn_of_not ha, mulFn_of_not (memLp_top_conj_iff.not.2 ha)]
    simp

variable [CompleteSpace K]

theorem adjoint_mulFn (a : E → ℂ) :
    ContinuousLinearMap.adjoint (mulFn a : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      mulFn fun x => conj (a x) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [inner_mulFn_left]
  simp

theorem isSelfAdjoint_mulFn (a : E → ℝ) :
    IsSelfAdjoint (mulFn (fun x => (a x : ℂ)) : Lp K 2 (volume : Measure E) →L[ℂ] _) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_mulFn]
  simp

end MulFn

/-! ## Fourier multipliers -/

section FourierMul

variable [CompleteSpace K]

/-- The Fourier multiplier `m(p) = 𝓕⁻¹ m 𝓕` on `L²(E; K)`, with `p = ξ` the variable of
`f̂(ξ) = ∫ e^{-2πi x·ξ} f(x) dx`.  It is `0` by definition if `m` is not in `L^∞`. -/
def fourierMul (m : E → ℂ) : Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E K).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    mulFn m ∘L (Lp.fourierTransformₗᵢ E K).toContinuousLinearEquiv.toContinuousLinearMap

theorem fourierMul_apply (m : E → ℂ) (f : Lp K 2 (volume : Measure E)) :
    fourierMul m f = 𝓕⁻ (mulFn m (𝓕 f)) := rfl

/-- `𝓕 (m(p) f) = m · 𝓕 f`. -/
theorem fourier_fourierMul (m : E → ℂ) (f : Lp K 2 (volume : Measure E)) :
    𝓕 (fourierMul m f) = mulFn m (𝓕 f) := by
  rw [fourierMul_apply, fourier_fourierInv_eq]

theorem fourier_fourierMul_ae {m : E → ℂ} (hm : MemLp m ∞ (volume : Measure E))
    (f : Lp K 2 (volume : Measure E)) :
    (𝓕 (fourierMul m f) : Lp K 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ => m ξ • (𝓕 f : Lp K 2 (volume : Measure E)) ξ := by
  rw [fourier_fourierMul]
  exact mulFn_ae hm _

/-- Two elements of `L²` with the same Fourier transform are equal. -/
theorem fourier_injective {f g : Lp K 2 (volume : Measure E)} (h : 𝓕 f = 𝓕 g) : f = g :=
  (Lp.fourierTransformₗᵢ E K).injective h

theorem fourierMul_of_not {m : E → ℂ} (hm : ¬ MemLp m ∞ (volume : Measure E)) :
    (fourierMul m : Lp K 2 (volume : Measure E) →L[ℂ] _) = 0 := by
  ext1 f
  refine fourier_injective ?_
  rw [fourier_fourierMul, mulFn_of_not hm, zero_apply, zero_apply, FourierTransform.fourier_zero]

theorem fourierMul_congr {m m' : E → ℂ} (h : m =ᵐ[volume] m') :
    (fourierMul m : Lp K 2 (volume : Measure E) →L[ℂ] _) = fourierMul m' := by
  rw [fourierMul, fourierMul, mulFn_congr h]

theorem fourierMul_zero : (fourierMul (fun _ => 0) : Lp K 2 (volume : Measure E) →L[ℂ] _) = 0 := by
  ext1 f
  refine fourier_injective ?_
  rw [fourier_fourierMul, mulFn_zero, zero_apply, zero_apply, FourierTransform.fourier_zero]

theorem fourierMul_one : (fourierMul (fun _ => 1) : Lp K 2 (volume : Measure E) →L[ℂ] _) = 1 := by
  ext1 f
  refine fourier_injective ?_
  rw [fourier_fourierMul, mulFn_one, one_apply_eq_self, one_apply_eq_self]

theorem fourierMul_add {m m' : E → ℂ} (hm : MemLp m ∞ (volume : Measure E))
    (hm' : MemLp m' ∞ (volume : Measure E)) :
    (fourierMul (fun ξ => m ξ + m' ξ) : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul m + fourierMul m' := by
  ext1 f
  refine fourier_injective ?_
  rw [add_apply, FourierTransform.fourier_add, fourier_fourierMul, fourier_fourierMul,
    fourier_fourierMul, mulFn_add hm hm', add_apply]

theorem fourierMul_const_mul (c : ℂ) (m : E → ℂ) :
    (fourierMul (fun ξ => c * m ξ) : Lp K 2 (volume : Measure E) →L[ℂ] _) = c • fourierMul m := by
  ext1 f
  refine fourier_injective ?_
  rw [smul_apply, FourierTransform.fourier_smul, fourier_fourierMul, fourier_fourierMul,
    mulFn_const_mul, smul_apply]

theorem fourierMul_const (c : ℂ) :
    (fourierMul (fun _ => c) : Lp K 2 (volume : Measure E) →L[ℂ] _) = c • 1 := by
  rw [← fourierMul_one, ← fourierMul_const_mul]
  simp_rw [mul_one]

theorem fourierMul_neg (m : E → ℂ) :
    (fourierMul (fun ξ => -m ξ) : Lp K 2 (volume : Measure E) →L[ℂ] _) = -fourierMul m := by
  refine Eq.trans (congrArg fourierMul (funext fun ξ => (neg_one_mul (m ξ)).symm)) ?_
  exact (fourierMul_const_mul (-1) m).trans (neg_one_smul ℂ (fourierMul m))

theorem fourierMul_sub {m m' : E → ℂ} (hm : MemLp m ∞ (volume : Measure E))
    (hm' : MemLp m' ∞ (volume : Measure E)) :
    (fourierMul (fun ξ => m ξ - m' ξ) : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul m - fourierMul m' := by
  simp_rw [sub_eq_add_neg]
  exact (fourierMul_add hm hm'.neg).trans (congrArg _ (fourierMul_neg m'))

theorem fourierMul_mul {m m' : E → ℂ} (hm : MemLp m ∞ (volume : Measure E))
    (hm' : MemLp m' ∞ (volume : Measure E)) :
    (fourierMul (fun ξ => m ξ * m' ξ) : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul m * fourierMul m' := by
  ext1 f
  refine fourier_injective ?_
  rw [mul_apply_eq_comp, fourier_fourierMul, fourier_fourierMul,
    fourier_fourierMul, mulFn_mul hm hm', mul_apply_eq_comp]

/-- Fourier multipliers commute. -/
theorem fourierMul_commute (m m' : E → ℂ) :
    Commute (fourierMul m : Lp K 2 (volume : Measure E) →L[ℂ] _) (fourierMul m') := by
  by_cases hm : MemLp m ∞ (volume : Measure E)
  · by_cases hm' : MemLp m' ∞ (volume : Measure E)
    · rw [Commute, SemiconjBy, ← fourierMul_mul hm hm', ← fourierMul_mul hm' hm]
      simp_rw [mul_comm]
    · rw [fourierMul_of_not hm']
      exact Commute.zero_right _
  · rw [fourierMul_of_not hm]
    exact Commute.zero_left _

/-- `‖m(p)‖ ≤ ess sup |m|`. -/
theorem norm_fourierMul_le {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ ξ, ‖m ξ‖ ≤ C) :
    ‖(fourierMul m : Lp K 2 (volume : Measure E) →L[ℂ] _)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  rw [← Lp.norm_fourier_eq, fourier_fourierMul, ← Lp.norm_fourier_eq f]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_mulFn_le hC h) _

theorem inner_fourierMul_left (m : E → ℂ) (f g : Lp K 2 (volume : Measure E)) :
    ⟪fourierMul m f, g⟫_ℂ = ⟪f, fourierMul (fun ξ => conj (m ξ)) g⟫_ℂ := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq f, fourier_fourierMul, fourier_fourierMul,
    inner_mulFn_left]

theorem adjoint_fourierMul (m : E → ℂ) :
    ContinuousLinearMap.adjoint (fourierMul m : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul fun ξ => conj (m ξ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [inner_fourierMul_left]
  simp

theorem isSelfAdjoint_fourierMul (m : E → ℝ) :
    IsSelfAdjoint (fourierMul (fun ξ => (m ξ : ℂ)) : Lp K 2 (volume : Measure E) →L[ℂ] _) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_fourierMul]
  simp

/-- `S(p) a S(p)` is self-adjoint for real `S` and `a`. -/
theorem isSelfAdjoint_sandwich (S a : E → ℝ) :
    IsSelfAdjoint (fourierMul (fun ξ => (S ξ : ℂ)) * mulFn (fun x => (a x : ℂ)) *
      fourierMul (fun ξ => (S ξ : ℂ)) : Lp K 2 (volume : Measure E) →L[ℂ] _) := by
  have h := (isSelfAdjoint_mulFn (K := K) a).conjugate (fourierMul fun ξ => (S ξ : ℂ))
  rwa [(isSelfAdjoint_fourierMul (K := K) S).star_eq] at h

/-! ### Quadratic forms -/

/-- `⟨f, m(p) g⟩ = ∫ m ⟨f̂(ξ), ĝ(ξ)⟩ dξ`. -/
theorem inner_fourierMul {m : E → ℂ} (hm : MemLp m ∞ (volume : Measure E))
    (f g : Lp K 2 (volume : Measure E)) : ⟪f, fourierMul m g⟫_ℂ =
      ∫ ξ, m ξ * ⟪(𝓕 f : Lp K 2 (volume : Measure E)) ξ,
        (𝓕 g : Lp K 2 (volume : Measure E)) ξ⟫_ℂ := by
  rw [← Lp.inner_fourier_eq, fourier_fourierMul, inner_mulFn hm]

omit [CompleteSpace K] in
/-- `⟨f, a f⟩ = ∫ a |f|²` for real bounded `a`, with integrability. -/
theorem inner_mulFn_self {a : E → ℝ} (ha : MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure E))
    (f : Lp K 2 (volume : Measure E)) : Integrable (fun x => a x * ‖f x‖ ^ 2) ∧
      ⟪f, mulFn (fun x => (a x : ℂ)) f⟫_ℂ = ((∫ x, a x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ x, (a x : ℂ) * ⟪f x, f x⟫_ℂ = ((a x * ‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h1 := integrable_mul_inner ha f f
  rw [inner_mulFn ha]
  simp_rw [h] at h1 ⊢
  exact ⟨Integrable.iff_ofReal.2 h1, integral_complex_ofReal⟩

/-- `⟨f, m(p) f⟩ = ∫ m |f̂|²` for real bounded `m`, with integrability. -/
theorem inner_fourierMul_self {m : E → ℝ}
    (hm : MemLp (fun ξ => (m ξ : ℂ)) ∞ (volume : Measure E)) (f : Lp K 2 (volume : Measure E)) :
    Integrable (fun ξ => m ξ * ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2) ∧
      ⟪f, fourierMul (fun ξ => (m ξ : ℂ)) f⟫_ℂ =
        ((∫ ξ, m ξ * ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Lp.inner_fourier_eq, fourier_fourierMul]
  exact inner_mulFn_self hm _

/-! ### Functions with restricted Fourier support -/

/-- If `f̂ = 0` almost everywhere outside `A` and `m = m'` on `A`, then `m(p) f = m'(p) f`. -/
theorem fourierMul_eq_of_eqOn {A : Set E} {f : Lp K 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ A → (𝓕 f : Lp K 2 (volume : Measure E)) ξ = 0) {m m' : E → ℂ}
    (hm : MemLp m ∞ (volume : Measure E)) (hm' : MemLp m' ∞ (volume : Measure E))
    (h : ∀ ξ ∈ A, m ξ = m' ξ) : fourierMul m f = fourierMul m' f := by
  refine fourier_injective (Lp.ext ?_)
  filter_upwards [fourier_fourierMul_ae hm f, fourier_fourierMul_ae hm' f, hf] with ξ h1 h2 h3
  rw [h1, h2]
  by_cases hA : ξ ∈ A
  · rw [h ξ hA]
  · rw [h3 hA, smul_zero, smul_zero]

/-- If `f̂ = 0` almost everywhere outside `A` and `m = 1` on `A`, then `m(p) f = f`. -/
theorem fourierMul_eq_self {A : Set E} {f : Lp K 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ A → (𝓕 f : Lp K 2 (volume : Measure E)) ξ = 0) {m : E → ℂ}
    (hm : MemLp m ∞ (volume : Measure E)) (h : ∀ ξ ∈ A, m ξ = 1) : fourierMul m f = f := by
  rw [fourierMul_eq_of_eqOn hf hm (memLp_top_const 1) h, fourierMul_one, one_apply_eq_self]

/-- If `m = 0` outside `A`, then the Fourier transform of `m(p) f` vanishes outside `A`. -/
theorem fourier_fourierMul_eq_zero {A : Set E} {m : E → ℂ} (h : ∀ ξ, ξ ∉ A → m ξ = 0)
    (f : Lp K 2 (volume : Measure E)) :
    ∀ᵐ ξ, ξ ∉ A → (𝓕 (fourierMul m f) : Lp K 2 (volume : Measure E)) ξ = 0 := by
  by_cases hm : MemLp m ∞ (volume : Measure E)
  · filter_upwards [fourier_fourierMul_ae hm f] with ξ h1 hA
    rw [h1, h ξ hA, zero_smul]
  · rw [fourierMul_of_not hm, zero_apply, FourierTransform.fourier_zero]
    filter_upwards [Lp.coeFn_zero K 2 (volume : Measure E)] with ξ h1 _
    rw [h1, Pi.zero_apply]

/-- The range of the projection `1_A(p)`: these are the `f` with `f̂ = 0` outside `A`. -/
theorem fourierMul_indicator_eq_self_iff {A : Set E} (hA : MeasurableSet A)
    {f : Lp K 2 (volume : Measure E)} : fourierMul (A.indicator fun _ => 1) f = f ↔
      ∀ᵐ ξ, ξ ∉ A → (𝓕 f : Lp K 2 (volume : Measure E)) ξ = 0 := by
  constructor
  · intro h
    have h1 := fourier_fourierMul_eq_zero (A := A) (m := A.indicator fun _ => 1)
      (fun ξ hξ => Set.indicator_of_notMem hξ _) f
    rwa [h] at h1
  · exact fun h => fourierMul_eq_self h (memLp_top_indicator hA)
      fun ξ hξ => Set.indicator_of_mem hξ _

/-! ### Exponentials -/

/-- `m(p)^k` is the multiplier with symbol `m^k`. -/
theorem fourierMul_pow {m : E → ℂ} (hm : MemLp m ∞ (volume : Measure E)) (k : ℕ) :
    MemLp (fun ξ => m ξ ^ k) ∞ (volume : Measure E) ∧
      (fourierMul (fun ξ => m ξ ^ k) : Lp K 2 (volume : Measure E) →L[ℂ] _) =
        fourierMul m ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact ⟨memLp_top_const 1, fourierMul_one⟩
  | succ k ih =>
    simp only [pow_succ]
    exact ⟨ih.1.mul hm, by rw [fourierMul_mul ih.1 hm, ih.2]⟩

/-- A function in `L^∞` is bounded almost everywhere. -/
theorem exists_bound_of_memLp_top {m : E → ℂ} (hm : MemLp m ∞ (volume : Measure E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ξ, ‖m ξ‖ ≤ C := by
  refine ⟨(eLpNormEssSup m volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h1 : eLpNormEssSup m volume ≠ ⊤ :=
    (eLpNormEssSup_le_eLpNorm_top.trans_lt hm.eLpNorm_lt_top).ne
  filter_upwards [ae_le_eLpNormEssSup (f := m)] with ξ h
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h1 h

/-- `exp (m(p))` is the multiplier with symbol `exp m`. -/
theorem exp_fourierMul {m : E → ℂ} (hm : MemLp m ∞ (volume : Measure E)) :
    NormedSpace.exp (fourierMul m : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul fun ξ => Complex.exp (m ξ) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_memLp_top hm
  let T : Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E) := fourierMul m
  -- the partial sums are multipliers
  have hP : ∀ n : ℕ, MemLp (fun ξ => ∑ k ∈ Finset.range n, m ξ ^ k / (k.factorial : ℂ)) ∞
      (volume : Measure E) ∧ (fourierMul (fun ξ => ∑ k ∈ Finset.range n,
        m ξ ^ k / (k.factorial : ℂ)) : Lp K 2 (volume : Measure E) →L[ℂ] _) =
          ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹) • T ^ k := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨memLp_top_const 0, fourierMul_zero⟩
    | succ n ih =>
      have h1 := (fourierMul_pow (K := K) hm n).1.const_mul ((n.factorial : ℂ)⁻¹)
      simp only [Finset.sum_range_succ, div_eq_inv_mul] at ih ⊢
      refine ⟨ih.1.add h1, ?_⟩
      rw [fourierMul_add ih.1 h1, ih.2, fourierMul_const_mul, (fourierMul_pow hm n).2]
  have hE : MemLp (fun ξ => Complex.exp (m ξ)) ∞ (volume : Measure E) :=
    memLp_top_of_bound (Complex.continuous_exp.comp_aestronglyMeasurable hm.aestronglyMeasurable)
      (Real.exp C) (hC.mono fun ξ h => (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.2 h))
  have hsum : ∀ r : ℝ, HasSum (fun k : ℕ => r ^ k / (k.factorial : ℝ)) (Real.exp r) := fun r => by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have hbd : ∀ (n : ℕ) (x : ℂ), ‖x‖ ≤ C →
      ‖Complex.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℂ)‖ ≤
        Real.exp C - ∑ k ∈ Finset.range n, C ^ k / (k.factorial : ℝ) := fun n x hx => by
    refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum x n).trans ?_
    have h1 := sum_le_hasSum (Finset.range n) (fun k _ => ?_) ((hsum C).sub (hsum ‖x‖))
    · rw [Finset.sum_sub_distrib] at h1
      linarith
    · rw [sub_nonneg]
      gcongr
  have h1 : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹) • T ^ k)
      Filter.atTop (nhds (NormedSpace.exp T)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).tendsto_sum_nat
  refine tendsto_nhds_unique h1 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using (hsum C).tendsto_sum_nat.const_sub (Real.exp C))
  rw [← (hP n).2, norm_sub_rev, ← fourierMul_sub hE (hP n).1]
  have h2 := hC.mono fun ξ => hbd n (m ξ)
  refine norm_fourierMul_le ?_ h2
  obtain ⟨ξ, h3⟩ := h2.exists
  exact (norm_nonneg _).trans h3

/-- `exp (c m(p))` is the multiplier with symbol `exp (c m)`; for example `c = -2πit`. -/
theorem exp_smul_fourierMul {m : E → ℂ} (hm : MemLp m ∞ (volume : Measure E)) (c : ℂ) :
    NormedSpace.exp (c • fourierMul m : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul fun ξ => Complex.exp (c * m ξ) := by
  rw [← fourierMul_const_mul, exp_fourierMul (hm.const_mul c)]

end FourierMul

/-! ## Translations -/

section Shift

/-- The translation `(shift a f)(x) = f(x - a)`, as a unitary operator on `L²(E; K)`. -/
def shift (a : E) : Lp K 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure E) where
  toFun := translate (-a)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := translate a
  left_inv f := by
    refine Lp.ext ?_
    filter_upwards [translate_ae a (translate (-a) f),
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
        (translate_ae (-a) f)] with x h1 h2
    simpa using h1.trans h2
  right_inv f := by
    refine Lp.ext ?_
    filter_upwards [translate_ae (-a) (translate a f),
      (measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae_eq_comp
        (translate_ae a f)] with x h1 h2
    simpa using h1.trans h2
  norm_map' := (translate (-a)).norm_map

theorem shift_eq_translate (a : E) (f : Lp K 2 (volume : Measure E)) :
    shift a f = translate (-a) f := rfl

theorem shift_ae (a : E) (f : Lp K 2 (volume : Measure E)) :
    shift a f =ᵐ[volume] fun x => f (x - a) := by
  rw [shift_eq_translate]
  simpa only [sub_eq_add_neg] using translate_ae (-a) f

/-- A translate of the class of a function is the class of its translate. -/
theorem shift_toLp_ae (a : E) {f : E → K} (hf : MemLp f 2 (volume : Measure E)) :
    shift a (hf.toLp f) =ᵐ[volume] fun x => f (x - a) := by
  filter_upwards [shift_ae a (hf.toLp f),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp]
    with x h1 h2
  exact h1.trans h2

theorem shift_zero (f : Lp K 2 (volume : Measure E)) : shift 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [shift_ae 0 f] with x h1
  rw [h1, sub_zero]

theorem shift_shift (a b : E) (f : Lp K 2 (volume : Measure E)) :
    shift a (shift b f) = shift (a + b) f := by
  refine Lp.ext ?_
  filter_upwards [shift_ae a (shift b f), shift_ae (a + b) f,
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp (shift_ae b f)]
    with x h1 h2 h3
  rw [h1, h2, ← sub_sub]
  exact h3

theorem shift_symm (a : E) : (shift a).symm =
    (shift (-a) : Lp K 2 (volume : Measure E) ≃ₗᵢ[ℂ] _) := by
  ext1 f
  rw [LinearIsometryEquiv.symm_apply_eq, shift_shift, add_neg_cancel, shift_zero]

theorem inner_shift_left (a : E) (f g : Lp K 2 (volume : Measure E)) :
    ⟪shift a f, g⟫_ℂ = ⟪f, shift (-a) g⟫_ℂ := by
  rw [← shift_symm, ← (shift a).inner_map_map f, LinearIsometryEquiv.apply_symm_apply]

/-- `a ↦ f(· - a)` is continuous into `L²`. -/
theorem continuous_shift (f : Lp K 2 (volume : Measure E)) : Continuous fun a : E => shift a f := by
  let g : E → C(E, E) := fun y => ⟨fun x => x + -y, by fun_prop⟩
  have hg : Continuous g :=
    (ContinuousMap.curry ⟨fun p : E × E => p.2 + -p.1, by fun_prop⟩).continuous
  exact continuous_const.compMeasurePreservingLp hg
    (fun y => measurePreserving_add_right volume (-y)) (by norm_num)

/-- `a(x)` conjugated by a translation. -/
theorem shift_mulFn {b : E → ℂ} (hb : MemLp b ∞ (volume : Measure E)) (a : E)
    (f : Lp K 2 (volume : Measure E)) :
    shift a (mulFn b f) = mulFn (fun x => b (x - a)) (shift a f) := by
  have hq := measurePreserving_sub_right (volume : Measure E) a
  have hb' : MemLp (fun x => b (x - a)) ∞ (volume : Measure E) := hb.comp_measurePreserving hq
  refine Lp.ext ?_
  filter_upwards [shift_ae a (mulFn b f), mulFn_ae hb' (shift a f), shift_ae a f,
    hq.quasiMeasurePreserving.ae_eq_comp (mulFn_ae hb f)] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  exact h4

variable [CompleteSpace K]

theorem memLp_top_char (a : E) :
    MemLp (fun ξ : E => (Real.fourierChar (-inner ℝ a ξ) : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound (by
    have := Real.continuous_fourierChar
    exact (by fun_prop : Continuous _).aestronglyMeasurable) 1
    (.of_forall fun ξ => by simp)

/-- The Fourier transform of `f(· - a)` is `e^{-2πi a·ξ} f̂(ξ)`. -/
theorem fourier_shift (a : E) (f : Lp K 2 (volume : Measure E)) :
    𝓕 (shift a f) = mulFn (fun ξ => (Real.fourierChar (-inner ℝ a ξ) : ℂ)) (𝓕 f) := by
  rw [shift_eq_translate, fourier_translate]
  refine Lp.ext ?_
  filter_upwards [mulOp_ae (charLp (-a)) (𝓕 f), charLp_ae (-a),
    mulFn_ae (memLp_top_char a) (𝓕 f : Lp K 2 (volume : Measure E))] with ξ h1 h2 h3
  rw [h1, h2, h3, inner_neg_left]

theorem fourier_shift_ae (a : E) (f : Lp K 2 (volume : Measure E)) :
    (𝓕 (shift a f) : Lp K 2 (volume : Measure E)) =ᵐ[volume] fun ξ =>
      (Real.fourierChar (-inner ℝ a ξ) : ℂ) • (𝓕 f : Lp K 2 (volume : Measure E)) ξ := by
  rw [fourier_shift]
  exact mulFn_ae (memLp_top_char a) _

/-- The multiplier `e(-a·p)`, `e(t) = e^{2πit}`, is the translation by `a`. -/
theorem fourierMul_char (a : E) (f : Lp K 2 (volume : Measure E)) :
    fourierMul (fun ξ => (Real.fourierChar (-inner ℝ a ξ) : ℂ)) f = shift a f :=
  fourier_injective (by rw [fourier_fourierMul, fourier_shift])

/-- The multiplier `e^{-2πi a·p}` is the translation by `a`. -/
theorem fourierMul_exp (a : E) (f : Lp K 2 (volume : Measure E)) :
    fourierMul (fun ξ => Complex.exp (-(2 * Real.pi * Complex.I) * (inner ℝ a ξ : ℝ))) f =
      shift a f := by
  rw [← fourierMul_char]
  congr 2
  ext ξ
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- `m(p)` commutes with translations. -/
theorem shift_fourierMul (m : E → ℂ) (a : E) (f : Lp K 2 (volume : Measure E)) :
    shift a (fourierMul m f) = fourierMul m (shift a f) := by
  rw [← fourierMul_char, ← fourierMul_char]
  exact congrArg (fun T => T f) (fourierMul_commute _ m).eq

/-- Translations do not enlarge the Fourier support. -/
theorem fourier_shift_eq_zero {A : Set E} {f : Lp K 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ A → (𝓕 f : Lp K 2 (volume : Measure E)) ξ = 0) (a : E) :
    ∀ᵐ ξ, ξ ∉ A → (𝓕 (shift a f) : Lp K 2 (volume : Measure E)) ξ = 0 := by
  filter_upwards [fourier_shift_ae a f, hf] with ξ h1 h2 hA
  rw [h1, h2 hA, smul_zero]

/-- Matrix elements between translates, in Fourier variables. -/
theorem inner_shift_shift_eq_integral (x z : E) (f g : Lp K 2 (volume : Measure E)) :
    ⟪shift z f, shift x g⟫_ℂ = ∫ ξ, (Real.fourierChar (inner ℝ (z - x) ξ) : ℂ) *
      ⟪(𝓕 f : Lp K 2 (volume : Measure E)) ξ, (𝓕 g : Lp K 2 (volume : Measure E)) ξ⟫_ℂ := by
  rw [inner_shift_left, shift_shift, ← fourierMul_char, inner_fourierMul (memLp_top_char _)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have h : -inner ℝ (-z + x) ξ = (inner ℝ (z - x) ξ : ℝ) := by
    rw [← inner_neg_left, neg_add, neg_neg, sub_eq_add_neg]
  exact congrArg (fun t : ℝ => (Real.fourierChar t : ℂ) * _) h

end Shift

end Kinetic
