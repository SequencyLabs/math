/-
Bounds, measurability and integrability for the test functionals.
-/
module

public import Determinant.Rounding.Test
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Test functionals: integrability

The moment condition in `Test.Adm` makes all integrands of the rounding integrable.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Determinant.Rounding.Signs

variable {Ω : Type} {n : ℕ}

/-- The Cauchy-Schwarz inequality for a matrix element, with the sum of the squares of the
entries. -/
theorem form_sq_le (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (u ⬝ᵥ A *ᵥ v) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
  have hself : ∀ w : Fin n → ℝ, w ⬝ᵥ w = ∑ i, w i ^ 2 := fun w =>
    Finset.sum_congr rfl fun i _ => (pow_two _).symm
  have h1 : (u ⬝ᵥ A *ᵥ v) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, (A *ᵥ v) i ^ 2 := by
    rw [dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ i, (A *ᵥ v) i ^ 2 ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, v j ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← Finset.sum_mul] at h2
  rw [hself, hself]
  refine (h1.trans (mul_le_mul_of_nonneg_left h2
    (Finset.sum_nonneg fun i _ => sq_nonneg _))).trans (le_of_eq ?_)
  ring

/-- The square of the norm is not negative. -/
theorem dot_self_nonneg (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- `val` is additive in the matrix. -/
theorem val_add (T : Test Ω n) (A B : Matrix (Fin n) (Fin n) ℝ) (x : Ω) :
    T.val (A + B) x = T.val A x + T.val B x := by
  rw [Test.val, Test.val, Test.val, Matrix.add_mulVec, dotProduct_add]

/-- The square of `val` is bounded by the moment function. -/
theorem exists_val_sq_le (T : Test Ω n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, T.val A x ^ 2 ≤ C * ((T.y x ⬝ᵥ T.y x) * (T.y' x ⬝ᵥ T.y' x)) :=
  ⟨_, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
    fun _ => form_sq_le A _ _⟩

/-- `slackVal` is bounded by the moment function. -/
theorem exists_slackVal_le (T : Test Ω n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, |T.slackVal M x| ≤ C * ((T.y x ⬝ᵥ T.y x) * (T.y' x ⬝ᵥ T.y' x)) := by
  set F := ∑ i, ∑ j, (M - M * M) i j ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ u : Fin n → ℝ, |u ⬝ᵥ (M - M * M) *ᵥ u| ≤ (1 + F) * (u ⬝ᵥ u) := by
    intro u
    have h2 := form_sq_le (M - M * M) u u
    have h3 := dot_self_nonneg u
    refine abs_le_of_sq_le_sq (h2.trans ?_) (by positivity)
    rw [← hF, mul_pow, pow_two (u ⬝ᵥ u)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  refine ⟨(1 + F) * (1 + F), by positivity, fun x => ?_⟩
  rw [Test.slackVal, abs_mul]
  refine (mul_le_mul (h1 _) (h1 _) (abs_nonneg _)
    (mul_nonneg (by positivity) (dot_self_nonneg _))).trans (le_of_eq ?_)
  ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- A bilinear form of measurable vector functions is measurable. -/
theorem measurable_form {u v : Ω → Fin n → ℝ} (hu : Measurable u) (hv : Measurable v)
    (A : Matrix (Fin n) (Fin n) ℝ) : Measurable fun x => u x ⬝ᵥ A *ᵥ v x := by
  simp only [dotProduct, Matrix.mulVec]
  have hu' := fun i => measurable_pi_iff.1 hu i
  have hv' := fun i => measurable_pi_iff.1 hv i
  fun_prop

/-- The value of a test is a measurable function. -/
theorem measurable_val {T : Test Ω n} (h : T.Adm μ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (T.val A) :=
  measurable_form h.y_meas h.y'_meas A

/-- The slack of a test is a measurable function. -/
theorem measurable_slackVal {T : Test Ω n} (h : T.Adm μ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Measurable (T.slackVal M) :=
  (measurable_form h.y_meas h.y_meas _).mul (measurable_form h.y'_meas h.y'_meas _)

/-- **Integrability** of a power of a function that is bounded by the moment function. -/
theorem integrable_mul_pow {T : Test Ω n} (h : T.Adm μ) {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C * ((T.y x ⬝ᵥ T.y x) * (T.y' x ⬝ᵥ T.y' x))) :
    Integrable (fun x => T.c x * f x ^ T.r) μ := by
  refine (h.moment.const_mul (C ^ T.r)).mono' (h.c_meas.mul (hf.pow_const _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (h.c_nonneg x)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hC x) T.r)
    (h.c_nonneg x)).trans (le_of_eq ?_)
  rw [mul_pow]
  ring

/-- The integrand of a test is integrable. -/
theorem integrable_val {T : Test Ω n} (h : T.Adm μ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x => T.c x * (T.val A x ^ 2) ^ T.r) μ := by
  obtain ⟨C, -, hC⟩ := exists_val_sq_le T A
  exact integrable_mul_pow h ((measurable_val h A).pow_const 2) (C := C)
    fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact hC x

/-- The integrand of a test together with the slack is integrable. -/
theorem integrable_val_add {T : Test Ω n} (h : T.Adm μ)
    (A M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x => T.c x * (T.val A x ^ 2 + T.slackVal M x) ^ T.r) μ := by
  obtain ⟨C, -, hC⟩ := exists_val_sq_le T A
  obtain ⟨C', -, hC'⟩ := exists_slackVal_le T M
  refine integrable_mul_pow h (((measurable_val h A).pow_const 2).add (measurable_slackVal h M))
    (C := C + C') fun x => ?_
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), add_mul]
  exact add_le_add (hC x) (hC' x)

end Determinant.Rounding.Signs
