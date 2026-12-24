/-
The `L²` norm of a real function on a measure space, as a real number.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory

namespace Determinant.Second

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

/-- `(∫ f²)^(1/2)`. -/
def l2 (μ : Measure Ω) (f : Ω → ℝ) : ℝ := √(∫ x, f x ^ 2 ∂μ)

/-- The norm is not negative. -/
theorem l2_nonneg : 0 ≤ l2 μ f := Real.sqrt_nonneg _

/-- The square of the norm. -/
theorem sq_l2 (μ : Measure Ω) (f : Ω → ℝ) : l2 μ f ^ 2 = ∫ x, f x ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- Comparison with the norm of Mathlib. -/
theorem l2_eq_lpNorm (hf : AEStronglyMeasurable f μ) : l2 μ f = lpNorm f 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf, l2, Real.sqrt_eq_rpow]
  simp

/-- The triangle inequality. -/
theorem l2_add_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2 μ (fun x => f x + g x) ≤ l2 μ f + l2 μ g := by
  change l2 μ (f + g) ≤ _
  rw [l2_eq_lpNorm hf.aestronglyMeasurable, l2_eq_lpNorm hg.aestronglyMeasurable,
    l2_eq_lpNorm (hf.aestronglyMeasurable.add hg.aestronglyMeasurable)]
  exact lpNorm_add_le hf (by norm_num)

/-- The norm of a difference is symmetric. -/
theorem l2_sub_comm : l2 μ (fun x => f x - g x) = l2 μ (fun x => g x - f x) := by
  simp only [l2]
  congr 2; ext x; ring

/-- The triangle inequality for a difference. -/
theorem l2_le_add_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2 μ f ≤ l2 μ g + l2 μ (fun x => f x - g x) := by
  have h := l2_add_le hg (g := fun x => f x - g x) (hf.sub hg)
  simp only [add_sub_cancel] at h
  exact h

/-- The reverse triangle inequality. -/
theorem abs_l2_sub_l2_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |l2 μ f - l2 μ g| ≤ l2 μ (fun x => f x - g x) := by
  have h1 := l2_le_add_sub hf hg
  have h2 := l2_le_add_sub hg hf
  rw [l2_sub_comm] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The norm is monotone. -/
theorem l2_mono (hg : MemLp g 2 μ) (h : ∀ x, |f x| ≤ |g x|) : l2 μ f ≤ l2 μ g := by
  refine Real.sqrt_le_sqrt ?_
  refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) hg.integrable_sq
    (.of_forall fun x => sq_le_sq.2 (h x))

/-- The norm is homogeneous. -/
theorem l2_const_mul (c : ℝ) : l2 μ (fun x => c * f x) = |c| * l2 μ f := by
  simp only [l2, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- A bound of the norm from a bound of the integral. -/
theorem l2_le {c : ℝ} (hc : 0 ≤ c) (h : ∫ x, f x ^ 2 ∂μ ≤ c ^ 2) : l2 μ f ≤ c :=
  Real.sqrt_le_iff.2 ⟨hc, h⟩

/-- Cauchy-Schwarz. -/
theorem integral_abs_mul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x * g x| ∂μ ≤ l2 μ f * l2 μ g := by
  have h2 : (ENNReal.ofReal 2) = 2 := by simp
  have key := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (by rw [h2]; exact hf) (by rw [h2]; exact hg)
  have e : ∀ h : Ω → ℝ, ∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ = ∫ x, h x ^ 2 ∂μ := fun h => by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e f, e g, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at key
  calc ∫ x, |f x * g x| ∂μ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp only [abs_mul, Real.norm_eq_abs]
    _ ≤ _ := key

/-- Cauchy-Schwarz. -/
theorem abs_integral_mul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ l2 μ f * l2 μ g :=
  (abs_integral_le_integral_abs).trans (integral_abs_mul_le hf hg)

/-- The `L¹` norm is at most the `L²` norm times the square root of the mass. -/
theorem integral_abs_le [IsFiniteMeasure μ] (hf : MemLp f 2 μ) :
    ∫ x, |f x| ∂μ ≤ √(μ.real Set.univ) * l2 μ f := by
  have := integral_abs_mul_le (memLp_const (1 : ℝ)) hf
  simpa [l2] using this

end Determinant.Second
