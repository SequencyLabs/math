/-
Kinetic energy at prescribed density: the patch operator and its first properties.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Bessel
public import Kinetic.Core.Evolution
public import Kinetic.Core.Multiplier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The patch operator

This file follows `notes/proof/LOWER.md`, Definition 2 and Lemma 3.  `E` is a finite-dimensional
real inner product space (`ℝ^d`), `Λ ≥ 1` the radius of the Fermi ball, `n` a unit vector and
`ζ = ξ - Λ n`.  All operators act on `L²(E; ℂ)`.

* `cutS` is the cutoff `S`, fixed once and for all: smooth, `0 ≤ S ≤ 1`, `S = 1` on `|ζ| ≤ 1`,
  `S = 0` on `|ζ| ≥ 2`.
* `patchS Λ n ξ = S(ζ)`, and `patchSC Λ n` is the same as a Schwartz function.
  `patchSigma Λ n` is its kernel `σ_n` as an element of `L²`.  `patchQC Λ n ξ = |ζ|² S(ζ)`.
* `patchTheta Λ n ξ = 1_{|ζ| ≤ 2} (2 n·ζ + |ζ|² S(ζ)/Λ)`.
* `patchProj Λ n = 1_{|ζ| ≤ 2}(p)` is the projection `E_n`.  That `f` is in its range is written
  `patchProj Λ n f = f` (`patchProj_eq_self_iff`).
* `patchD Λ n u = θ_n(p) - S_n(p) u S_n(p)` is the patch operator `D_u`, and `evol (patchD Λ n u) t`
  is `U_u(t) = exp (-2πi t D_u)`.
* `IsPatchSymbol Λ n φ`: the Schwartz function `φ` is real and vanishes on `|ζ| ≥ 1`.  Then
  `shift x (checkLp φ)` is the function `φ^x` of `LOWER.md`.
* `patchMom Λ n = P_n` and `patchV Λ n u = V` are the parts of `D_u = 2 P_n - 2Λ E_n - V`
  (`patchD_eq`), and `P_n` generates the translations along `n` (`shift_eq_evol_patchMom`).
  `patchKer Λ n u x y` is the integral kernel of `V`.
* `freeWave Λ n φ t z` is `α_t(z)` of Lemma 8 (a).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## Links between the group `evol`, multipliers and translations -/

section Links

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `e^{-2πi t x} = e(-t x)`: the two ways to write the phase. -/
theorem exp_eq_fourierChar (t x : ℝ) :
    Complex.exp (-(2 * Real.pi * t * Complex.I) * x) = (Real.fourierChar (-(t * x)) : ℂ) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

theorem memLp_top_fourierChar {m : E → ℝ} (hm : Measurable m) :
    MemLp (fun ξ => (Real.fourierChar (m ξ) : ℂ)) ∞ (volume : Measure E) := by
  have hc : Continuous fun t : ℝ => (Real.fourierChar t : ℂ) := by
    have := Real.continuous_fourierChar
    fun_prop
  exact memLp_top_of_bound (hc.measurable.comp hm).aestronglyMeasurable 1
    (.of_forall fun ξ => by simp)

/-- `exp (-2πi t m(p))` is the multiplier `e(-t m)`, for bounded real `m`. -/
theorem evol_fourierMul {m : E → ℝ} (hm : MemLp (fun ξ => (m ξ : ℂ)) ∞ (volume : Measure E))
    (t : ℝ) : evol (fourierMul (fun ξ => (m ξ : ℂ)) : Lp K 2 (volume : Measure E) →L[ℂ] _) t =
      fourierMul fun ξ => (Real.fourierChar (-(t * m ξ)) : ℂ) := by
  rw [evol, exp_smul_fourierMul hm]
  simp_rw [exp_eq_fourierChar]

/-- If `T_x A = B T_x` for the translation `T_x`, then `T_x U_A(t) = U_B(t) T_x`. -/
theorem shift_evol {A B : Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E)} {x : E}
    (h : ∀ f, shift x (A f) = B (shift x f)) (t : ℝ) (f : Lp K 2 (volume : Measure E)) :
    shift x (evol A t f) = evol B t (shift x f) := by
  rw [← evol_conj_unitary (shift x) (A := B) (B := A) (fun g => ?_) t f,
    LinearIsometryEquiv.apply_symm_apply]
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

/-- If `X A = A` and `A X = A`, then the range of `X` is invariant under `U_A(t)`. -/
theorem apply_evol_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X A : H →L[ℂ] H} (h1 : X * A = A) (h2 : A * X = A) (t : ℝ) {f : H} (hf : X f = f) :
    X (evol A t f) = evol A t f := by
  have h := congrArg (fun T : H →L[ℂ] H => T f)
    (commute_evol_right (show Commute X A from h1.trans h2.symm) t).eq
  simp only [mul_apply_eq_comp] at h
  rw [h, hf]

/-- The adjoint of `m(p)`, for a real Schwartz symbol `m`, as a family of matrix elements.  This is
the hypothesis `hP` of `IsBessel.tsum_form_convolution_le`. -/
theorem adjoint_fourierMul_ae_eq_inner {m : 𝓢(E, ℂ)} (hm : ∀ ξ, conj (m ξ) = m ξ)
    (k : Lp ℂ 2 (volume : Measure E)) :
    ContinuousLinearMap.adjoint (fourierMul m : Lp ℂ 2 (volume : Measure E) →L[ℂ] _) k
      =ᵐ[volume] fun x => ⟪shift x (checkLp m), k⟫_ℂ := by
  rw [adjoint_fourierMul]
  simp_rw [hm]
  exact fourierMul_ae_eq_inner hm k

/-- **Bessel on a patch** (`LOWER.md`, Lemma 14).  For a Bessel family `g`, a bounded measurable
real `χ`, `f_j = χ g_j`, a real Schwartz symbol `φ` and a bounded operator `N ≥ 0`:
`∑_j ⟨φ(p) f_j, N φ(p) f_j⟩ ≤ ∫ χ(x)² ⟨φ^x, N φ^x⟩ dx` in `[0,∞]`. -/
theorem IsBessel.tsum_form_fourierMul_le {ι : Type*} {g : ι → Lp ℂ 2 (volume : Measure E)}
    (hg : IsBessel g) {φ : 𝓢(E, ℂ)} (hφ : ∀ ξ, conj (φ ξ) = φ ξ) {χ : E → ℝ} (hχ : Measurable χ)
    {C : ℝ} (hC : ∀ x, |χ x| ≤ C) {f : ι → Lp ℂ 2 (volume : Measure E)}
    (hf : ∀ j, f j =ᵐ[volume] fun x => (χ x : ℂ) * g j x)
    {N : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)} (hN : 0 ≤ N) :
    ∑' j, ENNReal.ofReal (⟪fourierMul φ (f j), N (fourierMul φ (f j))⟫_ℂ).re ≤
      ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
        ENNReal.ofReal (⟪shift x (checkLp φ), N (shift x (checkLp φ))⟫_ℂ).re := by
  refine (hg.tsum_form_convolution_le (adjoint_fourierMul_ae_eq_inner hφ)
    (Complex.measurable_ofReal.comp hχ).aestronglyMeasurable (C := C) (by simpa using hC) hf
      hN).trans_eq (lintegral_congr fun x => ?_)
  rw [Function.comp_apply, ← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Links

/-! ## The cutoff -/

section Cutoff

omit [MeasurableSpace E] [BorelSpace E]

/-- The cutoff `S`: smooth, `0 ≤ S ≤ 1`, `S = 1` on `|ζ| ≤ 1`, `S = 0` on `|ζ| ≥ 2`. -/
def cutS : E → ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E))

theorem contDiff_cutS : ContDiff ℝ ∞ (cutS : E → ℝ) := ContDiffBump.contDiff _

theorem cutS_nonneg (ζ : E) : 0 ≤ cutS ζ := ContDiffBump.nonneg' _ ζ

theorem cutS_le_one (ζ : E) : cutS ζ ≤ 1 := ContDiffBump.le_one _

theorem cutS_eq_one {ζ : E} (h : ‖ζ‖ ≤ 1) : cutS ζ = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by simpa using h)

theorem cutS_eq_zero {ζ : E} (h : 2 ≤ ‖ζ‖) : cutS ζ = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa using h)

theorem hasCompactSupport_cutS : HasCompactSupport (cutS : E → ℝ) :=
  ContDiffBump.hasCompactSupport _

/-- `S_n(ξ) = S(ξ - Λ n)`. -/
def patchS (Λ : ℝ) (n ξ : E) : ℝ := cutS (ξ - Λ • n)

variable (Λ : ℝ) (n : E)

theorem contDiff_patchS : ContDiff ℝ ∞ (patchS Λ n) :=
  contDiff_cutS.comp (contDiff_id.sub contDiff_const)

theorem hasCompactSupport_patchS : HasCompactSupport (patchS Λ n) := by
  have h := (hasCompactSupport_cutS (E := E)).comp_homeomorph (Homeomorph.subRight (Λ • n))
  exact h

theorem abs_patchS_le (ξ : E) : |patchS Λ n ξ| ≤ 1 := by
  rw [patchS, abs_of_nonneg (cutS_nonneg _)]
  exact cutS_le_one _

/-- `S_n` as a Schwartz function. -/
def patchSC : 𝓢(E, ℂ) := testC (patchS Λ n) (contDiff_patchS Λ n) (hasCompactSupport_patchS Λ n)

@[simp] theorem patchSC_apply (ξ : E) : patchSC Λ n ξ = (patchS Λ n ξ : ℂ) := rfl

theorem conj_patchSC (ξ : E) : conj (patchSC Λ n ξ) = patchSC Λ n ξ := conj_testC _ _ _ ξ

/-- `|ζ|² S(ζ)` with `ζ = ξ - Λ n`, as a Schwartz function. -/
def patchQC : 𝓢(E, ℂ) := testC (fun ξ => ‖ξ - Λ • n‖ ^ 2 * patchS Λ n ξ)
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).mul (contDiff_patchS Λ n))
  (hasCompactSupport_patchS Λ n).mul_left

theorem patchQC_apply (ξ : E) :
    patchQC Λ n ξ = ((‖ξ - Λ • n‖ ^ 2 * patchS Λ n ξ : ℝ) : ℂ) := rfl

theorem conj_patchQC (ξ : E) : conj (patchQC Λ n ξ) = patchQC Λ n ξ := conj_testC _ _ _ ξ

/-- The ball `|ξ - Λ n| ≤ 2`, which contains the support of `S_n`. -/
def patchBall : Set E := Metric.closedBall (Λ • n) 2

variable {Λ n}

omit [FiniteDimensional ℝ E] in
theorem mem_patchBall {ξ : E} : ξ ∈ patchBall Λ n ↔ ‖ξ - Λ • n‖ ≤ 2 := mem_closedBall_iff_norm

theorem patchS_eq_one {ξ : E} (h : ‖ξ - Λ • n‖ ≤ 1) : patchS Λ n ξ = 1 := cutS_eq_one h

theorem patchS_eq_zero {ξ : E} (h : ξ ∉ patchBall Λ n) : patchS Λ n ξ = 0 :=
  cutS_eq_zero (not_le.1 fun h' => h (mem_patchBall.2 h')).le

variable (Λ n)

/-- `θ_n(ξ) = 1_{|ζ| ≤ 2} (2 n·ζ + |ζ|² S(ζ) / Λ)` with `ζ = ξ - Λ n`. -/
def patchTheta : E → ℝ := (patchBall Λ n).indicator fun ξ =>
  2 * inner ℝ n (ξ - Λ • n) + Λ⁻¹ * ‖ξ - Λ • n‖ ^ 2 * patchS Λ n ξ

variable {Λ n}

theorem patchTheta_eq_zero {ξ : E} (h : ξ ∉ patchBall Λ n) : patchTheta Λ n ξ = 0 :=
  Set.indicator_of_notMem h _

/-- `|θ_n| ≤ 8`. -/
theorem abs_patchTheta_le (hΛ : 1 ≤ Λ) (hn : ‖n‖ = 1) (ξ : E) : |patchTheta Λ n ξ| ≤ 8 := by
  by_cases h : ξ ∈ patchBall Λ n
  · rw [patchTheta, Set.indicator_of_mem h]
    have h1 := mem_patchBall.1 h
    have h2 : |inner ℝ n (ξ - Λ • n)| ≤ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rwa [hn, one_mul]
    have h3 : ‖ξ - Λ • n‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ξ - Λ • n)]
    have h4 : |Λ⁻¹ * ‖ξ - Λ • n‖ ^ 2 * patchS Λ n ξ| ≤ 1 * 4 * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans hΛ)),
        abs_of_nonneg (sq_nonneg ‖ξ - Λ • n‖)]
      gcongr
      exacts [inv_le_one_of_one_le₀ hΛ, abs_patchS_le Λ n ξ]
    calc _ ≤ |2 * inner ℝ n (ξ - Λ • n)| + _ := abs_add_le _ _
      _ ≤ 2 * 2 + 1 * 4 * 1 := by
        gcongr
        rw [abs_mul, abs_two]
        gcongr
      _ = 8 := by norm_num
  · rw [patchTheta_eq_zero h]
    norm_num

/-- On `|ζ| ≤ 1`: `Λ θ_n(ξ) = |ξ|² - Λ²`. -/
theorem mul_patchTheta (hΛ : Λ ≠ 0) (hn : ‖n‖ = 1) {ξ : E} (h : ‖ξ - Λ • n‖ ≤ 1) :
    Λ * patchTheta Λ n ξ = ‖ξ‖ ^ 2 - Λ ^ 2 := by
  rw [patchTheta, Set.indicator_of_mem (mem_patchBall.2 (h.trans one_le_two)), patchS_eq_one h]
  have h1 : ‖ξ‖ ^ 2 = ‖Λ • n + (ξ - Λ • n)‖ ^ 2 := by rw [add_sub_cancel]
  rw [h1, norm_add_sq_real, norm_smul, hn, mul_one, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_left]
  simp only [conj_trivial]
  field_simp
  ring

end Cutoff

/-! ## Measurability -/

section Measurability

theorem measurable_patchS (Λ : ℝ) (n : E) : Measurable (patchS Λ n) :=
  (contDiff_patchS Λ n).continuous.measurable

omit [FiniteDimensional ℝ E] in
theorem measurableSet_patchBall (Λ : ℝ) (n : E) : MeasurableSet (patchBall Λ n) :=
  Metric.isClosed_closedBall.measurableSet

theorem measurable_patchTheta (Λ : ℝ) (n : E) : Measurable (patchTheta Λ n) := by
  have h := (contDiff_patchS Λ n).continuous
  refine Measurable.indicator ?_ (measurableSet_patchBall Λ n)
  exact (by fun_prop : Continuous _).measurable

theorem memLp_patchS (Λ : ℝ) (n : E) :
    MemLp (fun ξ => (patchS Λ n ξ : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_ofReal (measurable_patchS Λ n) (abs_patchS_le Λ n)

/-- `θ_n` is bounded for every `Λ` and `n`. -/
theorem memLp_patchTheta (Λ : ℝ) (n : E) :
    MemLp (fun ξ => (patchTheta Λ n ξ : ℂ)) ∞ (volume : Measure E) := by
  have h := (contDiff_patchS Λ n).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (Λ • n) 2).exists_bound_of_continuousOn
    (f := fun ξ => 2 * inner ℝ n (ξ - Λ • n) + Λ⁻¹ * ‖ξ - Λ • n‖ ^ 2 * patchS Λ n ξ)
    (by fun_prop : Continuous _).continuousOn
  refine memLp_top_ofReal (measurable_patchTheta Λ n) (C := max C 0) fun ξ => ?_
  by_cases hξ : ξ ∈ patchBall Λ n
  · rw [patchTheta, Set.indicator_of_mem hξ]
    exact (hC ξ hξ).trans (le_max_left _ _)
  · rw [patchTheta_eq_zero hξ, abs_zero]
    exact le_max_right _ _

/-! ### The kernels for different `n` differ by a phase -/

/-- `σ_n(z) = e(Λ n·z) Š(z)`; here `patchSC 0 0` is the symbol `S` itself. -/
theorem fourierInv_patchSC (Λ : ℝ) (n z : E) : (𝓕⁻ (patchSC Λ n)) z =
    (Real.fourierChar (inner ℝ (Λ • n) z) : ℂ) * (𝓕⁻ (patchSC (0 : ℝ) (0 : E))) z :=
  fourierInv_of_translate (fun ξ => by simp [patchS]) z

/-- The kernel of `(|ζ|² S_n)(p)` is `e(Λ n·z) (|ζ|² S)ˇ(z)`. -/
theorem fourierInv_patchQC (Λ : ℝ) (n z : E) : (𝓕⁻ (patchQC Λ n)) z =
    (Real.fourierChar (inner ℝ (Λ • n) z) : ℂ) * (𝓕⁻ (patchQC (0 : ℝ) (0 : E))) z :=
  fourierInv_of_translate (fun ξ => by simp [patchQC_apply, patchS]) z

/-- `|σ_n| = |Š|` does not depend on `n`. -/
theorem norm_fourierInv_patchSC (Λ : ℝ) (n z : E) :
    ‖(𝓕⁻ (patchSC Λ n)) z‖ = ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) z‖ := by
  rw [fourierInv_patchSC, norm_mul, Circle.norm_coe, one_mul]

theorem norm_fourierInv_patchQC (Λ : ℝ) (n z : E) :
    ‖(𝓕⁻ (patchQC Λ n)) z‖ = ‖(𝓕⁻ (patchQC (0 : ℝ) (0 : E))) z‖ := by
  rw [fourierInv_patchQC, norm_mul, Circle.norm_coe, one_mul]

end Measurability

/-! ## The operators -/

section Operators

/-- The projection `E_n = 1_{|ξ - Λ n| ≤ 2}(p)`. -/
def patchProj (Λ : ℝ) (n : E) : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  fourierMul ((patchBall Λ n).indicator fun _ => 1)

/-- The patch operator `D_u = θ_n(p) - S_n(p) u S_n(p)`. -/
def patchD (Λ : ℝ) (n : E) (u : E → ℝ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  patchOp (patchTheta Λ n) (patchS Λ n) u

/-- The kernel `σ_n` of `S_n(p)`, as an element of `L²`. -/
def patchSigma (Λ : ℝ) (n : E) : Lp ℂ 2 (volume : Measure E) := checkLp (patchSC Λ n)

/-- `φ` is real and vanishes on `|ξ - Λ n| ≥ 1`.  The inverse transforms of these functions form the
class `𝒫_n` of `LOWER.md`. -/
structure IsPatchSymbol (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) : Prop where
  /-- `φ` is real. -/
  conj_eq : ∀ ξ, conj (φ ξ) = φ ξ
  /-- `φ` vanishes outside the open unit ball around `Λ n`. -/
  eq_zero : ∀ ξ, 1 ≤ ‖ξ - Λ • n‖ → φ ξ = 0

variable {Λ : ℝ} {n : E} {u : E → ℝ} {b : ℝ}

/-- The range of `E_n` consists of the `f` whose transform vanishes on `|ζ| > 2`. -/
theorem patchProj_eq_self_iff {f : Lp ℂ 2 (volume : Measure E)} : patchProj Λ n f = f ↔
    ∀ᵐ ξ, ξ ∉ patchBall Λ n → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0 :=
  fourierMul_indicator_eq_self_iff (measurableSet_patchBall Λ n)

/-! ### Lemma 3 (a) -/

theorem isSelfAdjoint_patchD (Λ : ℝ) (n : E) (u : E → ℝ) : IsSelfAdjoint (patchD Λ n u) :=
  isSelfAdjoint_patchOp _ _ _

/-- `‖D_u‖ ≤ 9` for `|u| ≤ b ≤ 1`. -/
theorem norm_patchD_le (hΛ : 1 ≤ Λ) (hn : ‖n‖ = 1) (hub : ∀ x, |u x| ≤ b) (hb : b ≤ 1) :
    ‖patchD Λ n u‖ ≤ 9 := by
  have h := norm_patchOp_le (K := ℂ) (by norm_num) zero_le_one (abs_patchTheta_le hΛ hn)
    (abs_patchS_le Λ n) fun x => (hub x).trans hb
  exact h.trans_eq (by norm_num)

/-- `E_n D_u = D_u` and `D_u E_n = D_u`. -/
theorem patchProj_mul_patchD (Λ : ℝ) (n : E) (u : E → ℝ) :
    patchProj Λ n * patchD Λ n u = patchD Λ n u ∧ patchD Λ n u * patchProj Λ n = patchD Λ n u := by
  refine fourierMul_mul_patchOp u (memLp_top_indicator (measurableSet_patchBall Λ n))
    (memLp_patchTheta Λ n) (memLp_patchS Λ n) (fun ξ => ?_) fun ξ => ?_
  · by_cases h : ξ ∈ patchBall Λ n
    · rw [Set.indicator_of_mem h, one_mul]
    · rw [patchTheta_eq_zero h, Complex.ofReal_zero, mul_zero]
  · by_cases h : ξ ∈ patchBall Λ n
    · rw [Set.indicator_of_mem h, one_mul]
    · rw [patchS_eq_zero h, Complex.ofReal_zero, mul_zero]

/-- `U_u(t)` maps the range of `E_n` into itself. -/
theorem patchProj_evol {f : Lp ℂ 2 (volume : Measure E)} (hf : patchProj Λ n f = f) (u : E → ℝ)
    (t : ℝ) : patchProj Λ n (evol (patchD Λ n u) t f) = evol (patchD Λ n u) t f :=
  apply_evol_eq_self (patchProj_mul_patchD Λ n u).1 (patchProj_mul_patchD Λ n u).2 t hf

/-! ### Lemma 3 (b) -/

/-- The range of `E_n` is invariant under translations. -/
theorem patchProj_shift {f : Lp ℂ 2 (volume : Measure E)} (hf : patchProj Λ n f = f) (x : E) :
    patchProj Λ n (shift x f) = shift x f := by
  have h := shift_fourierMul ((patchBall Λ n).indicator fun _ => (1 : ℂ)) x f
  exact h.symm.trans (congrArg _ hf)

/-- The translates of `σ_n` are in the range of `E_n`. -/
theorem patchProj_shift_patchSigma (Λ : ℝ) (n x : E) :
    patchProj Λ n (shift x (patchSigma Λ n)) = shift x (patchSigma Λ n) :=
  patchProj_eq_self_iff.2 (fourier_shift_checkLp_eq_zero (fun ξ h => by
    rw [patchSC_apply, patchS_eq_zero h, Complex.ofReal_zero]) x)

namespace IsPatchSymbol

variable {φ : 𝓢(E, ℂ)}

/-- The transform of `φ^x` vanishes outside `|ζ| ≤ 1`. -/
theorem fourier_shift_eq_zero (hφ : IsPatchSymbol Λ n φ) (x : E) :
    ∀ᵐ ξ, ξ ∉ Metric.closedBall (Λ • n) 1 →
      (𝓕 (shift x (checkLp φ)) : Lp ℂ 2 (volume : Measure E)) ξ = 0 :=
  fourier_shift_checkLp_eq_zero (fun ξ h => hφ.eq_zero ξ (by
    rw [mem_closedBall_iff_norm] at h
    exact (not_le.1 h).le)) x

/-- The functions `φ^x` are in the range of `E_n`. -/
theorem patchProj_shift (hφ : IsPatchSymbol Λ n φ) (x : E) :
    patchProj Λ n (shift x (checkLp φ)) = shift x (checkLp φ) :=
  patchProj_eq_self_iff.2 ((hφ.fourier_shift_eq_zero x).mono fun _ h h' => h fun h1 =>
    h' (Metric.closedBall_subset_closedBall one_le_two h1))

end IsPatchSymbol

/-! ### Lemma 3 (c) -/

/-- `S_n(p) f = f` if the transform of `f` vanishes on `|ζ| > 1`. -/
theorem fourierMul_patchS_eq_self {f : Lp ℂ 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ Metric.closedBall (Λ • n) 1 → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0) :
    fourierMul (fun ξ => (patchS Λ n ξ : ℂ)) f = f :=
  fourierMul_eq_self hf (memLp_patchS Λ n) fun ξ h => by
    rw [patchS_eq_one (mem_closedBall_iff_norm.1 h), Complex.ofReal_one]

/-- **The patch operator is `Λ⁻¹ (-Δ - Λ²) - u` on the patch**: if the transform of `f` vanishes on
`|ζ| > 1`, then `Λ ⟨f, D_u f⟩ = ∫ (|ξ|² - Λ²) |f̂|² dξ - Λ ∫ u |f|² dx`.  Both integrals converge
absolutely. -/
theorem mul_inner_patchD_self (hΛ : Λ ≠ 0) (hn : ‖n‖ = 1) (hu : Measurable u)
    (hub : ∀ x, |u x| ≤ b) {f : Lp ℂ 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ Metric.closedBall (Λ • n) 1 → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0) :
    Integrable (fun ξ => (‖ξ‖ ^ 2 - Λ ^ 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) ∧
      Integrable (fun x => u x * ‖f x‖ ^ 2) ∧
        Λ * ⟪f, patchD Λ n u f⟫_ℂ =
          (((∫ ξ, (‖ξ‖ ^ 2 - Λ ^ 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) -
            Λ * ∫ x, u x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have hum := memLp_top_ofReal hu hub
  have h1 : (fun ξ => Λ * (patchTheta Λ n ξ * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2))
      =ᵐ[volume] fun ξ => (‖ξ‖ ^ 2 - Λ ^ 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    filter_upwards [hf] with ξ h
    by_cases hξ : ξ ∈ Metric.closedBall (Λ • n) 1
    · rw [← mul_assoc, mul_patchTheta hΛ hn (mem_closedBall_iff_norm.1 hξ)]
    · simp [h hξ]
  refine ⟨((inner_fourierMul_self (memLp_patchTheta Λ n) f).1.const_mul Λ).congr h1,
    (inner_mulFn_self hum f).1, ?_⟩
  rw [patchD, inner_patchOp_self hf (memLp_patchTheta Λ n) (memLp_patchS Λ n) hum
    fun ξ h => patchS_eq_one (mem_closedBall_iff_norm.1 h), ← integral_congr_ae h1,
    integral_const_mul]
  push_cast
  ring

/-- For a constant potential `s`: `U_s(t)` is the multiplier `e(-t (θ_n - s S_n²))`. -/
theorem evol_patchD_const (Λ : ℝ) (n : E) (s t : ℝ) : evol (patchD Λ n fun _ => s) t =
    fourierMul fun ξ => (Real.fourierChar (-(t * (patchTheta Λ n ξ - s * patchS Λ n ξ ^ 2))) :
      ℂ) := by
  have h : MemLp (fun ξ => ((patchTheta Λ n ξ - s * patchS Λ n ξ ^ 2 : ℝ) : ℂ)) ∞
      (volume : Measure E) := by
    have h1 := memLp_top_sub (memLp_patchTheta Λ n)
      ((memLp_top_mul (memLp_patchS Λ n) (memLp_patchS Λ n)).const_mul (s : ℂ))
    refine h1.congr_norm (Complex.measurable_ofReal.comp ((measurable_patchTheta Λ n).sub
      (((measurable_patchS Λ n).pow_const 2).const_mul s))).aestronglyMeasurable
      (.of_forall fun ξ => ?_)
    push_cast
    rw [sq]
  rw [patchD, patchOp_const (memLp_patchTheta Λ n) (memLp_patchS Λ n), evol_fourierMul h]

/-- If the transform of `f` vanishes on `|ζ| > 1`, then `U_s(t) f` has the transform
`e(-t (θ_n - s)) f̂`. -/
theorem evol_patchD_const_apply {f : Lp ℂ 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ Metric.closedBall (Λ • n) 1 → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0)
    (s t : ℝ) : evol (patchD Λ n fun _ => s) t f =
      fourierMul (fun ξ => (Real.fourierChar (-(t * (patchTheta Λ n ξ - s))) : ℂ)) f := by
  have h1 := measurable_patchTheta Λ n
  have h2 := measurable_patchS Λ n
  rw [evol_patchD_const]
  refine fourierMul_eq_of_eqOn hf (memLp_top_fourierChar (by fun_prop))
    (memLp_top_fourierChar (by fun_prop)) fun ξ h => ?_
  rw [patchS_eq_one (mem_closedBall_iff_norm.1 h), one_pow, mul_one]

/-- **The phase of a constant potential**: `U_s(t) f = e(ts) U_0(t) f` if the transform of `f`
vanishes on `|ζ| > 1`. -/
theorem evol_patchD_const_eq_smul {f : Lp ℂ 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ Metric.closedBall (Λ • n) 1 → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0)
    (s t : ℝ) : evol (patchD Λ n fun _ => s) t f =
      (Real.fourierChar (t * s) : ℂ) • evol (patchD Λ n fun _ => 0) t f := by
  rw [evol_patchD_const_apply hf, evol_patchD_const_apply hf, ← smul_apply, ← fourierMul_const_mul]
  congr 2
  ext ξ
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-! ### Lemma 3 (d) -/

/-- **Sandwich formula**: `⟨f, S_n(p) a S_n(p) h⟩ = ∫ a(z) conj ⟨σ_n^z, f⟩ ⟨σ_n^z, h⟩ dz` for
bounded measurable real `a`, with an integrable integrand.  The factors are continuous in `z`
(`continuous_inner_shift`). -/
theorem inner_patchS_sandwich (Λ : ℝ) (n : E) {a : E → ℝ} (ha : Measurable a) {C : ℝ}
    (hC : ∀ x, |a x| ≤ C) (f h : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun z => (a z : ℂ) * conj ⟪shift z (patchSigma Λ n), f⟫_ℂ *
        ⟪shift z (patchSigma Λ n), h⟫_ℂ) ∧
      ⟪f, (fourierMul (fun ξ => (patchS Λ n ξ : ℂ)) * mulFn (fun x => (a x : ℂ)) *
        fourierMul (fun ξ => (patchS Λ n ξ : ℂ)) :
          Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) h⟫_ℂ =
        ∫ z, (a z : ℂ) * conj ⟪shift z (patchSigma Λ n), f⟫_ℂ *
          ⟪shift z (patchSigma Λ n), h⟫_ℂ :=
  inner_sandwich_real (contDiff_patchS Λ n) (hasCompactSupport_patchS Λ n) ha hC f h

/-- `D_{u'} - D_u = S_n(p) (u - u') S_n(p)` in matrix elements:
`⟨f, (D_{u'} - D_u) h⟩ = ∫ (u - u')(z) ⟨f, σ_n^z⟩ ⟨σ_n^z, h⟩ dz`. -/
theorem inner_patchD_sub_patchD (Λ : ℝ) (n : E) {u u' : E → ℝ} (hu : Measurable u)
    (hu' : Measurable u') (hub : ∀ x, |u x| ≤ b) (hub' : ∀ x, |u' x| ≤ b)
    (f h : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun z => ((u z - u' z : ℝ) : ℂ) * ⟪f, shift z (patchSigma Λ n)⟫_ℂ *
        ⟪shift z (patchSigma Λ n), h⟫_ℂ) ∧
      ⟪f, (patchD Λ n u' - patchD Λ n u) h⟫_ℂ =
        ∫ z, ((u z - u' z : ℝ) : ℂ) * ⟪f, shift z (patchSigma Λ n)⟫_ℂ *
          ⟪shift z (patchSigma Λ n), h⟫_ℂ := by
  have h1 := inner_patchOp_sub_patchOp (patchTheta Λ n) (contDiff_patchS Λ n)
    (hasCompactSupport_patchS Λ n) (memLp_top_ofReal hu' hub') (memLp_top_ofReal hu hub) f h
  simp_rw [inner_conj_symm] at h1
  exact h1

/-! ### Translations -/

/-- `T_x D_u = D_{u(· - x)} T_x`. -/
theorem shift_patchD (Λ : ℝ) (n : E) (hu : Measurable u) (hub : ∀ x, |u x| ≤ b) (x : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    shift x (patchD Λ n u f) = patchD Λ n (fun y => u (y - x)) (shift x f) :=
  shift_patchOp _ _ (memLp_top_ofReal hu hub) x f

/-- **Covariance**: `T_x U_u(t) = U_{u(· - x)}(t) T_x`. -/
theorem shift_evol_patchD (Λ : ℝ) (n : E) (hu : Measurable u) (hub : ∀ x, |u x| ≤ b) (x : E)
    (t : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    shift x (evol (patchD Λ n u) t f) = evol (patchD Λ n fun y => u (y - x)) t (shift x f) :=
  shift_evol (shift_patchD Λ n hu hub x) t f

/-! ### The generator of translations inside `D_u` (`LOWER.md`, Lemma 5, Steps 2 and 3) -/

/-- The bounded momentum `P_n = (n·ξ 1_{|ζ| ≤ 2})(p)`. -/
def patchMom (Λ : ℝ) (n : E) : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  fourierMul fun ξ => (((patchBall Λ n).indicator (fun ξ => inner ℝ n ξ) ξ : ℝ) : ℂ)

/-- The small part `V = S_n(p) u S_n(p) - Λ⁻¹ (|ζ|² S_n)(p)` of the patch operator. -/
def patchV (Λ : ℝ) (n : E) (u : E → ℝ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  fourierMul (fun ξ => (patchS Λ n ξ : ℂ)) * mulFn (fun x => (u x : ℂ)) *
    fourierMul (fun ξ => (patchS Λ n ξ : ℂ)) - ((Λ⁻¹ : ℝ) : ℂ) • fourierMul (patchQC Λ n)

theorem isSelfAdjoint_patchMom (Λ : ℝ) (n : E) : IsSelfAdjoint (patchMom Λ n) :=
  isSelfAdjoint_fourierMul _

theorem memLp_patchMom (Λ : ℝ) (n : E) :
    MemLp (fun ξ => (((patchBall Λ n).indicator (fun ξ => inner ℝ n ξ) ξ : ℝ) : ℂ)) ∞
      (volume : Measure E) := by
  have hc : Continuous fun ξ : E => (inner ℝ n ξ : ℝ) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (Λ • n) 2).exists_bound_of_continuousOn hc.continuousOn
  refine memLp_top_ofReal (hc.measurable.indicator (measurableSet_patchBall Λ n)) (C := max C 0)
    fun ξ => ?_
  by_cases hξ : ξ ∈ patchBall Λ n
  · rw [Set.indicator_of_mem hξ]
    exact (hC ξ hξ).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hξ, abs_zero]
    exact le_max_right _ _

/-- `D_u = 2 P_n - 2Λ E_n - V`. -/
theorem patchD_eq (hn : ‖n‖ = 1) (u : E → ℝ) :
    patchD Λ n u = (2 : ℂ) • patchMom Λ n - (2 * Λ : ℂ) • patchProj Λ n - patchV Λ n u := by
  have h1 := (memLp_patchMom Λ n).const_mul (2 : ℂ)
  have h2 := (memLp_top_indicator (measurableSet_patchBall Λ n)).const_mul (2 * Λ : ℂ)
  have h3 := (memLp_top_schwartz (patchQC Λ n)).const_mul ((Λ⁻¹ : ℝ) : ℂ)
  have h : (fun ξ => (patchTheta Λ n ξ : ℂ)) = fun ξ =>
      (2 * (((patchBall Λ n).indicator (fun ξ => inner ℝ n ξ) ξ : ℝ) : ℂ) -
        2 * Λ * (patchBall Λ n).indicator (fun _ => (1 : ℂ)) ξ) +
          ((Λ⁻¹ : ℝ) : ℂ) * patchQC Λ n ξ := by
    ext ξ
    by_cases hξ : ξ ∈ patchBall Λ n
    · rw [patchTheta, Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Set.indicator_of_mem hξ,
        patchQC_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      push_cast
      ring
    · rw [patchTheta_eq_zero hξ, Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ,
        patchQC_apply, patchS_eq_zero hξ]
      simp
  rw [patchD, patchOp, h, fourierMul_add (memLp_top_sub h1 h2) h3, fourierMul_sub h1 h2,
    fourierMul_const_mul, fourierMul_const_mul, fourierMul_const_mul, patchV, patchMom, patchProj]
  abel

/-- **Translations are generated by `P_n`** on the range of `E_n`: `g(· - h n) = e^{-2πi h P_n} g`.
With `hasDerivAt_evol_apply` this gives the derivative in `h`. -/
theorem shift_eq_evol_patchMom {g : Lp ℂ 2 (volume : Measure E)} (hg : patchProj Λ n g = g)
    (h : ℝ) : shift (h • n) g = evol (patchMom Λ n) h g := by
  have hc : Measurable fun ξ : E => (inner ℝ n ξ : ℝ) := by fun_prop
  have hm := hc.indicator (measurableSet_patchBall Λ n)
  rw [patchMom, evol_fourierMul (memLp_patchMom Λ n), ← fourierMul_char]
  refine fourierMul_eq_of_eqOn (patchProj_eq_self_iff.1 hg) (memLp_top_char _)
    (memLp_top_fourierChar (by fun_prop)) fun ξ hξ => ?_
  rw [Set.indicator_of_mem hξ, real_inner_smul_left]

/-- The derivative of `h ↦ g(· - h n)` in `L²` is `-2πi P_n g(· - h n)`, for `g` in the range of
`E_n`. -/
theorem hasDerivAt_shift_smul {g : Lp ℂ 2 (volume : Measure E)} (hg : patchProj Λ n g = g)
    (h : ℝ) : HasDerivAt (fun h : ℝ => shift (h • n) g)
      ((-(2 * Real.pi * Complex.I) : ℂ) • patchMom Λ n (shift (h • n) g)) h := by
  simp_rw [shift_eq_evol_patchMom hg]
  exact hasDerivAt_evol_apply _ _ _

/-! ### Free waves (`LOWER.md`, Lemma 8 (a)) -/

/-- The free wave `α_t(z) = ∫ e(z·ξ - t θ_n(ξ)) φ(ξ) dξ`. -/
def freeWave (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (t : ℝ) (z : E) : ℂ :=
  ∫ ξ, (Real.fourierChar (inner ℝ z ξ - t * patchTheta Λ n ξ) : ℂ) * φ ξ

theorem integrable_freeWave (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (t : ℝ) (z : E) :
    Integrable fun ξ => (Real.fourierChar (inner ℝ z ξ - t * patchTheta Λ n ξ) : ℂ) * φ ξ := by
  have h1 := measurable_patchTheta Λ n
  have h2 : Measurable fun ξ : E => (inner ℝ z ξ : ℝ) := by fun_prop
  exact φ.integrable.bdd_mul (c := 1)
    (memLp_top_fourierChar (h2.sub (h1.const_mul t))).aestronglyMeasurable
    (.of_forall fun ξ => by simp)

theorem norm_freeWave_le (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (t : ℝ) (z : E) :
    ‖freeWave Λ n φ t z‖ ≤ ∫ ξ, ‖φ ξ‖ :=
  (norm_integral_le_integral_norm _).trans_eq (by simp)

/-- `(t, z) ↦ α_t(z)` is continuous. -/
theorem continuous_freeWave (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) :
    Continuous fun p : ℝ × E => freeWave Λ n φ p.1 p.2 := by
  have hc := Real.continuous_fourierChar
  refine continuous_of_dominated (bound := fun ξ => ‖φ ξ‖)
    (fun p => (integrable_freeWave Λ n φ p.1 p.2).aestronglyMeasurable)
    (fun p => .of_forall fun ξ => by simp) φ.integrable.norm (.of_forall fun ξ => ?_)
  fun_prop

/-- `⟨σ_n^z, U_s(t) φ^x⟩ = e(ts) α_t(z - x)` for a constant potential `s`. -/
theorem inner_patchSigma_evol_const {φ : 𝓢(E, ℂ)} (hφ : IsPatchSymbol Λ n φ) (s t : ℝ) (x z : E) :
    ⟪shift z (patchSigma Λ n), evol (patchD Λ n fun _ => s) t (shift x (checkLp φ))⟫_ℂ =
      (Real.fourierChar (t * s) : ℂ) * freeWave Λ n φ t (z - x) := by
  have h1 := measurable_patchTheta Λ n
  have h2 := measurable_patchS Λ n
  rw [evol_patchD_const, patchSigma, inner_shift_checkLp_fourierMul _ _
    (memLp_top_fourierChar (by fun_prop)), freeWave, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [patchSC_apply]
  by_cases hξ : ‖ξ - Λ • n‖ ≤ 1
  · rw [patchS_eq_one hξ, Complex.ofReal_one, map_one, one_mul, ← mul_assoc, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 3
    ring
  · rw [hφ.eq_zero ξ (not_le.1 hξ).le]
    simp

/-- `⟨φ^x, U_s(t) σ_n^z⟩ = e(ts) α_t(x - z)` for a constant potential `s`. -/
theorem inner_evol_const_patchSigma {φ : 𝓢(E, ℂ)} (hφ : IsPatchSymbol Λ n φ) (s t : ℝ) (x z : E) :
    ⟪shift x (checkLp φ), evol (patchD Λ n fun _ => s) t (shift z (patchSigma Λ n))⟫_ℂ =
      (Real.fourierChar (t * s) : ℂ) * freeWave Λ n φ t (x - z) := by
  have h1 := measurable_patchTheta Λ n
  have h2 := measurable_patchS Λ n
  rw [evol_patchD_const, patchSigma, inner_shift_checkLp_fourierMul _ _
    (memLp_top_fourierChar (by fun_prop)), freeWave, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [hφ.conj_eq, patchSC_apply]
  by_cases hξ : ‖ξ - Λ • n‖ ≤ 1
  · rw [patchS_eq_one hξ, Complex.ofReal_one, mul_one, mul_comm (φ ξ), ← mul_assoc, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 3
    ring
  · rw [hφ.eq_zero ξ (not_le.1 hξ).le]
    simp

/-- **The first order of the expansion around a constant potential** (`LOWER.md`, Theorem 9,
Step 2), for one time `r`: with `U_s` the group of the constant potential `s`
`⟨φ^x, U_s(t-r) (D_{u'} - D_u) U_s(r) φ^x⟩ = e(ts) ∫ (u - u')(z) α_{t-r}(x-z) α_r(z-x) dz`. -/
theorem inner_evol_const_patchD_sub {φ : 𝓢(E, ℂ)} (hφ : IsPatchSymbol Λ n φ) {u u' : E → ℝ}
    (hu : Measurable u) (hu' : Measurable u') (hub : ∀ x, |u x| ≤ b) (hub' : ∀ x, |u' x| ≤ b)
    (s t r : ℝ) (x : E) :
    ⟪shift x (checkLp φ), evol (patchD Λ n fun _ => s) (t - r)
      ((patchD Λ n u' - patchD Λ n u) (evol (patchD Λ n fun _ => s) r (shift x (checkLp φ))))⟫_ℂ =
    (Real.fourierChar (t * s) : ℂ) * ∫ z, ((u z - u' z : ℝ) : ℂ) *
      (freeWave Λ n φ (t - r) (x - z) * freeWave Λ n φ r (z - x)) := by
  rw [inner_evol_right (isSelfAdjoint_patchD Λ n _),
    (inner_patchD_sub_patchD Λ n hu hu' hub hub' _ _).2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [← inner_evol_right (isSelfAdjoint_patchD Λ n _), inner_evol_const_patchSigma hφ,
    inner_patchSigma_evol_const hφ]
  have h : (Real.fourierChar (t * s) : ℂ) =
      Real.fourierChar ((t - r) * s) * Real.fourierChar (r * s) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [h]
  ring

/-! ### The kernel of the small part `V` (`LOWER.md`, Lemma 5, Step 4) -/

/-- The kernel `K(x,y) = ∫ σ_n(x-z) u(z) σ_n(z-y) dz - Λ⁻¹ (|ζ|² S_n)ˇ(x-y)` of `V`. -/
def patchKer (Λ : ℝ) (n : E) (u : E → ℝ) (x y : E) : ℂ :=
  (∫ z, (𝓕⁻ (patchSC Λ n)) (x - z) * (u z : ℂ) * (𝓕⁻ (patchSC Λ n)) (z - y)) -
    ((Λ⁻¹ : ℝ) : ℂ) * (𝓕⁻ (patchQC Λ n)) (x - y)

/-- `(x,y) ↦ K(x,y)` is measurable. -/
theorem measurable_patchKer (Λ : ℝ) (n : E) (hu : Measurable u) :
    Measurable fun p : E × E => patchKer Λ n u p.1 p.2 := by
  have h1 := (𝓕⁻ (patchSC Λ n)).continuous.measurable
  have h2 := (𝓕⁻ (patchQC Λ n)).continuous.measurable
  have h3 : Measurable fun q : (E × E) × E => (𝓕⁻ (patchSC Λ n)) (q.1.1 - q.2) *
      (u q.2 : ℂ) * (𝓕⁻ (patchSC Λ n)) (q.2 - q.1.2) := by fun_prop
  have h4 := h3.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))
  exact h4.measurable.sub (by fun_prop)

/-- `(V f)(x) = ∫ K(x,y) f(y) dy` for almost every `x`. -/
theorem patchV_ae_eq_integral (Λ : ℝ) (n : E) (hu : Measurable u) (hub : ∀ x, |u x| ≤ b)
    (f : Lp ℂ 2 (volume : Measure E)) :
    patchV Λ n u f =ᵐ[volume] fun x => ∫ y, patchKer Λ n u x y * f y := by
  have hum := memLp_top_ofReal hu hub
  have h1 := sandwich_ae_eq_integral (patchSC Λ n) (patchSC Λ n) hum f
  have h2 := fourierMul_ae_eq_integral (patchQC Λ n) f
  rw [patchV, sub_apply, smul_apply]
  filter_upwards [h1, h2, Lp.coeFn_sub ((fourierMul (fun ξ => (patchS Λ n ξ : ℂ)) *
    mulFn (fun x => (u x : ℂ)) * fourierMul (fun ξ => (patchS Λ n ξ : ℂ)) :
      Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) f)
    (((Λ⁻¹ : ℝ) : ℂ) • fourierMul (patchQC Λ n) f),
    Lp.coeFn_smul ((Λ⁻¹ : ℝ) : ℂ) (fourierMul (patchQC Λ n) f)] with x e1 e2 e3 e4
  have hA : Integrable fun z => (𝓕⁻ (patchSC Λ n)) (x - z) * (u z : ℂ) :=
    ((𝓕⁻ (patchSC Λ n)).integrable.comp_sub_left x).mul_bdd (c := b) hum.aestronglyMeasurable
      (.of_forall fun z => by simpa using hub z)
  have i1 : Integrable fun y => (∫ z, (𝓕⁻ (patchSC Λ n)) (x - z) * (u z : ℂ) *
      (𝓕⁻ (patchSC Λ n)) (z - y)) * f y := by
    simpa only [integral_mul_const] using
      (integrable_mul_kernel_mul hA (patchSC Λ n) f).integral_prod_right
  have i2 := (integrable_kernel_mul (patchQC Λ n) f x).const_mul ((Λ⁻¹ : ℝ) : ℂ)
  rw [e3, Pi.sub_apply, e4, Pi.smul_apply, e2, smul_eq_mul]
  refine (congrArg (· - _) e1).trans ?_
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub i1 i2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [patchKer]
  ring

/-- `K(y,x)` is the conjugate of `K(x,y)`. -/
theorem patchKer_conj (Λ : ℝ) (n : E) (u : E → ℝ) (x y : E) :
    patchKer Λ n u y x = conj (patchKer Λ n u x y) := by
  have h1 (z w : E) : (𝓕⁻ (patchSC Λ n)) (z - w) = conj ((𝓕⁻ (patchSC Λ n)) (w - z)) := by
    rw [← fourierInv_neg_eq_conj (conj_patchSC Λ n), neg_sub]
  have h2 : (𝓕⁻ (patchQC Λ n)) (y - x) = conj ((𝓕⁻ (patchQC Λ n)) (x - y)) := by
    rw [← fourierInv_neg_eq_conj (conj_patchQC Λ n), neg_sub]
  rw [patchKer, patchKer, map_sub (starRingEnd ℂ), map_mul, Complex.conj_ofReal, ← h2,
    ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  rw [← h1, ← h1]
  ring

/-- `|K(x,y)| ≤ b ∫ |Š(x-z)| |Š(z-y)| dz + Λ⁻¹ |(|ζ|² S)ˇ(x-y)|`, a function of `x - y` that does
not depend on `n` or `u`; `patchSC 0 0` and `patchQC 0 0` are the symbols `S` and `|ζ|² S`. -/
theorem norm_patchKer_le (hΛ : 0 ≤ Λ) (n : E) (hub : ∀ x, |u x| ≤ b) (x y : E) :
    ‖patchKer Λ n u x y‖ ≤ b * (∫ z, ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) (x - y - z)‖ *
      ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) z‖) +
        Λ⁻¹ * ‖(𝓕⁻ (patchQC (0 : ℝ) (0 : E))) (x - y)‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have e : ∫ z, ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) (x - y - z)‖ *
        ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) z‖ = ∫ z, ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) (x - z)‖ *
          ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) (z - y)‖ := by
      rw [← integral_sub_right_eq_self _ y]
      simp only [sub_sub_sub_cancel_right]
    rw [e, ← integral_const_mul]
    have hs := ((𝓕⁻ (patchSC (0 : ℝ) (0 : E))).memLp 2 two_ne_zero volume).norm
    refine norm_integral_le_of_norm_le (((hs.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)).integrable_mul (hs.comp_measurePreserving
        (measurePreserving_sub_right volume y))).const_mul b) (.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, norm_fourierInv_patchSC Λ, norm_fourierInv_patchSC Λ,
      Complex.norm_real]
    calc _ = |u z| * (‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) (x - z)‖ *
          ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : E))) (z - y)‖) := by rw [Real.norm_eq_abs]; ring
      _ ≤ _ := by gcongr; exact hub z
  · rw [norm_mul, norm_fourierInv_patchQC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hΛ)]

end Operators

end Kinetic
