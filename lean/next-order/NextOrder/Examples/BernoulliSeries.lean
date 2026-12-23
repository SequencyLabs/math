module

public import NextOrder.Dynamics.Bernoulli

/-!
# The Fourier series of the periodic Bernoulli function `bern2`

`bern2 x = {x}² - {x} + 1/6`.  This file has

* the values and the period: `bern2_zero`, `bern2_add_int`, `bern2_le`, `neg_le_bern2`;
* the comparison with parabolas: `bern2 x ≤ (x - n - 1/2)² - 1/12` for all integers `n`
  (`bern2_le_sq`), and `bern2 (1/2 - y) ≤ y² - 1/12` (`bern2_half_sub_le`);
* the Fourier series `bern2 x = ∑_{k ≠ 0} e^{2πikx} / (2π²k²)` (`hasSum_bern2`).

Measurability, `|bern2| ≤ 1/6` and the Lipschitz bound are in `NextOrder.Dynamics.Bernoulli`
(`Dyn.measurable_bern2`, `Dyn.abs_bern2_le`, `Dyn.abs_bern2_sub_le`).
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology Complex
open scoped Real

namespace NextOrder.Ex

export NextOrder.Dyn (bern2_le)

theorem neg_le_bern2 (x : ℝ) : -(1 / 12) ≤ bern2 x := Dyn.le_bern2 x

theorem bern2_zero : bern2 0 = 1 / 6 := by simp [bern2]

theorem bern2_add_int (x : ℝ) (n : ℤ) : bern2 (x + n) = bern2 x := by simp [bern2]

theorem bern2_add_one (x : ℝ) : bern2 (x + 1) = bern2 x := by simp [bern2]

/-- `bern2 x ≤ (x - n - 1/2)² - 1/12` for every integer `n`; there is equality for `n = ⌊x⌋`. -/
theorem bern2_le_sq (x : ℝ) (n : ℤ) : bern2 x ≤ (x - n - 1 / 2) ^ 2 - 1 / 12 := by
  have := Dyn.bern2_sub_sq_eq_min x n
  linear_combination this

/-- `bern2 (1/2 - y) ≤ y² - 1/12`.  In the proof of Corollary 8.3 this inequality replaces the
concavity and the derivative at `0`. -/
theorem bern2_half_sub_le (y : ℝ) : bern2 (1 / 2 - y) ≤ y ^ 2 - 1 / 12 := by
  simpa using bern2_le_sq (1 / 2 - y) 0

/-- **The Fourier series of `bern2`**: `bern2 x = ∑_{k ≠ 0} e^{2πikx} / (2π²k²)`.  The sum is over
all integers; the term `k = 0` is `0`, because `1 / 0 = 0`. -/
theorem hasSum_bern2 (x : ℝ) :
    HasSum (fun k : ℤ => (1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℂ) * cexp (2 * π * I * k * x))
      (bern2 x) := by
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl
    (x := Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rw [bernoulliFun_two] at h
  have h2 := h.mul_left (1 / (2 * π ^ 2) : ℂ)
  convert h2 using 1
  · funext k
    rw [AddCircle.fourier_coe_apply]
    have : cexp (2 * π * I * k * x) =
        cexp (2 * π * I * k * (Int.fract x : ℝ) / (1 : ℝ)) := by
      have hx : (x : ℂ) = (Int.fract x : ℝ) + (⌊x⌋ : ℤ) := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
      rw [hx, show (2 * π * I * k * ((Int.fract x : ℝ) + (⌊x⌋ : ℤ)) : ℂ)
        = 2 * π * I * k * (Int.fract x : ℝ) / (1 : ℝ) + ((k * ⌊x⌋ : ℤ) : ℂ) * (2 * π * I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this]
    push_cast
    by_cases hk : (k : ℂ) = 0
    · simp [hk]
    · field_simp
  · have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [bern2]
    push_cast
    field_simp
    ring_nf
    simp
    ring

/-- The coefficients of the Fourier series of `bern2` are summable. -/
theorem summable_bern2_coeff : Summable fun k : ℤ => 1 / (2 * π ^ 2 * (k : ℝ) ^ 2) := by
  have h : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.2 one_lt_two
  refine (h.mul_left (1 / (2 * π ^ 2))).congr fun k => ?_
  rw [div_mul_div_comm, one_mul]

/-- The absolute value of a term of the Fourier series of `bern2`. -/
theorem norm_bern2_term (k : ℤ) (x : ℝ) :
    ‖(1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℂ) * cexp (2 * π * I * k * x)‖ =
      1 / (2 * π ^ 2 * (k : ℝ) ^ 2) := by
  have h1 : (1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℂ) = ((1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast; rfl
  have h2 : (2 * π * I * k * x : ℂ) = ((2 * π * k * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, h2, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

end NextOrder.Ex
