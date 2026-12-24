/-
Square-integrable scalar functions with an explicit bound on the `L²` norm.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# `SqBound μ f M`: the `L²` norm of `f` is at most `M`

A small calculus of `L²` bounds: sums, bounded factors, domination and Cauchy-Schwarz.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory

namespace Determinant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g c : Ω → ℝ} {M K C : ℝ}

/-- `f` is square integrable and its `L²` norm is at most `M`. -/
structure SqBound (μ : Measure Ω) (f : Ω → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  memLp : MemLp f 2 μ
  sq_le : ∫ x, f x ^ 2 ∂μ ≤ M ^ 2

namespace SqBound

/-- The product of two functions with `L²` bounds is integrable. -/
theorem integrable_mul (hf : SqBound μ f M) (hg : SqBound μ g K) :
    Integrable (fun x => f x * g x) μ := hf.memLp.integrable_mul hg.memLp

/-- Cauchy-Schwarz with absolute values inside the integral. -/
theorem integral_abs_mul_le (hf : SqBound μ f M) (hg : SqBound μ g K) :
    ∫ x, |f x * g x| ∂μ ≤ M * K := by
  have h2 : (ENNReal.ofReal 2) = 2 := by simp
  have key := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (by rw [h2]; exact hf.memLp) (by rw [h2]; exact hg.memLp)
  have e : ∀ h : Ω → ℝ, ∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ = ∫ x, h x ^ 2 ∂μ := fun h => by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e f, e g, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at key
  have h1 : √(∫ x, f x ^ 2 ∂μ) ≤ M := Real.sqrt_le_iff.2 ⟨hf.nonneg, hf.sq_le⟩
  have h3 : √(∫ x, g x ^ 2 ∂μ) ≤ K := Real.sqrt_le_iff.2 ⟨hg.nonneg, hg.sq_le⟩
  calc ∫ x, |f x * g x| ∂μ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp only [abs_mul, Real.norm_eq_abs]
    _ ≤ _ := key
    _ ≤ M * K := mul_le_mul h1 h3 (Real.sqrt_nonneg _) hf.nonneg

/-- Cauchy-Schwarz. -/
theorem abs_integral_mul_le (hf : SqBound μ f M) (hg : SqBound μ g K) :
    |∫ x, f x * g x ∂μ| ≤ M * K :=
  (MeasureTheory.abs_integral_le_integral_abs).trans (hf.integral_abs_mul_le hg)

/-- The triangle inequality. -/
theorem add (hf : SqBound μ f M) (hg : SqBound μ g K) :
    SqBound μ (fun x => f x + g x) (M + K) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, hf.memLp.add hg.memLp, ?_⟩
  have h1 := hf.memLp.integrable_sq
  have h2 := hg.memLp.integrable_sq
  have h3 := hf.integrable_mul hg
  have h4 := (abs_le.1 (hf.abs_integral_mul_le hg)).2
  calc ∫ x, (f x + g x) ^ 2 ∂μ = ∫ x, (f x ^ 2 + 2 * (f x * g x) + g x ^ 2) ∂μ := by
        congr 1; ext x; ring
    _ = ∫ x, f x ^ 2 ∂μ + 2 * ∫ x, f x * g x ∂μ + ∫ x, g x ^ 2 ∂μ := by
        have h12 : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := h1.add (h3.const_mul 2)
        rw [integral_add h12 h2, integral_add h1 (h3.const_mul 2), integral_const_mul]
    _ ≤ (M + K) ^ 2 := by nlinarith [hf.sq_le, hg.sq_le]

/-- Domination: if `|g| ≤ C |f|` almost everywhere, then `g` has the bound `C M`. -/
theorem of_le (hf : SqBound μ f M) (hC : 0 ≤ C) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, |g x| ≤ C * |f x|) : SqBound μ g (C * M) := by
  have hm : MemLp g 2 μ := by
    refine hf.memLp.of_le_mul (c := C) hg ?_
    simpa only [Real.norm_eq_abs] using h
  refine ⟨mul_nonneg hC hf.nonneg, hm, ?_⟩
  calc ∫ x, g x ^ 2 ∂μ ≤ ∫ x, C ^ 2 * f x ^ 2 ∂μ := by
        refine integral_mono_ae hm.integrable_sq (hf.memLp.integrable_sq.const_mul _) ?_
        filter_upwards [h] with x hx
        have := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rwa [mul_pow, sq_abs, sq_abs] at this
    _ = C ^ 2 * ∫ x, f x ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ (C * M) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hf.sq_le (sq_nonneg _)

/-- A factor that is bounded by `C` almost everywhere. -/
theorem bdd_mul (hf : SqBound μ f M) (hC : 0 ≤ C) (hc : AEStronglyMeasurable c μ)
    (h : ∀ᵐ x ∂μ, |c x| ≤ C) : SqBound μ (fun x => c x * f x) (C * M) := by
  refine hf.of_le hC (hc.mul hf.memLp.aestronglyMeasurable) ?_
  filter_upwards [h] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The bound may be increased. -/
theorem mono (hf : SqBound μ f M) (h : M ≤ K) : SqBound μ f K :=
  ⟨hf.nonneg.trans h, hf.memLp, hf.sq_le.trans (pow_le_pow_left₀ hf.nonneg h 2)⟩

/-- `SqBound` depends only on the almost everywhere class. -/
theorem congr (hf : SqBound μ f M) (h : f =ᵐ[μ] g) : SqBound μ g M := by
  refine ⟨hf.nonneg, (memLp_congr_ae h).1 hf.memLp, ?_⟩
  rw [← integral_congr_ae (h.mono fun x hx => show f x ^ 2 = g x ^ 2 by rw [hx])]
  exact hf.sq_le

/-- The sign does not matter. -/
theorem neg (hf : SqBound μ f M) : SqBound μ (fun x => -f x) M :=
  ⟨hf.nonneg, hf.memLp.neg, by simpa only [neg_sq] using hf.sq_le⟩

end SqBound

end Determinant
