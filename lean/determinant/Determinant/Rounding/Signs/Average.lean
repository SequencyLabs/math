/-
Sums over all choices of signs: orthogonality and the moment bound of Khintchine.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

/-!
# Averages over signs

A choice of signs is a function `e : Fin n → Bool`, and there are `2 ^ n` of them.  All bounds are
written for the sum over `e`, so that no probability measure is needed.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Nat

namespace Determinant.Rounding.Signs

/-- The sign `±1` that belongs to a truth value. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The square of a sign is one. -/
theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

/-- The opposite sign. -/
theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

variable {n : ℕ}

/-- The number of choices of signs. -/
theorem sum_signs_const (c : ℝ) : ∑ _e : Fin n → Bool, c = 2 ^ n * c := by
  simp [Finset.sum_const, Finset.card_univ]

/-- Different signs are orthogonal. -/
theorem sum_sg_mul_sg {i j : Fin n} (h : i ≠ j) :
    ∑ e : Fin n → Bool, sg (e i) * sg (e j) = 0 := by
  have hinv : Function.Involutive
      (fun e : Fin n → Bool => Function.update e i (!e i)) := by
    intro e
    simp
  have h1 := Equiv.sum_comp (hinv.toPerm _) (fun e : Fin n → Bool => sg (e i) * sg (e j))
  have h2 : ∀ e : Fin n → Bool, sg (hinv.toPerm _ e i) * sg (hinv.toPerm _ e j) =
      -(sg (e i) * sg (e j)) := by
    intro e
    simp only [Function.Involutive.coe_toPerm, Function.update_self,
      Function.update_of_ne h.symm, sg_not, neg_mul]
  simp only [h2, Finset.sum_neg_distrib] at h1
  linarith

/-- The exponential moment of a sum with random signs. -/
theorem sum_exp_signs (c : Fin n → ℝ) :
    ∑ e : Fin n → Bool, Real.exp (∑ j, sg (e j) * c j) = ∏ j, (2 * Real.cosh (c j)) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => Finset.univ) (fun j b => Real.exp (sg b * c j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [sg, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul]
  ring

/-- The exponential moment for a unit vector of coefficients. -/
theorem sum_exp_signs_le (c : Fin n → ℝ) (hc : ∑ j, c j ^ 2 = 1) :
    ∑ e : Fin n → Bool, Real.exp (∑ j, sg (e j) * c j) ≤ 2 ^ n * 2 := by
  rw [sum_exp_signs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∏ j, Real.cosh (c j) ≤ ∏ j, Real.exp (c j ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le)
          fun j _ => Real.cosh_le_exp_half_sq _
    _ = Real.exp (1 / 2) := by rw [← Real.exp_sum, ← Finset.sum_div, hc]
    _ ≤ 2 := by
        have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have h2 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 2)]

/-- An even power is bounded by exponentials. -/
theorem pow_even_le_exp (t : ℝ) (m : ℕ) :
    t ^ (2 * m) ≤ (2 * m)! * (Real.exp t + Real.exp (-t)) := by
  have h0 : (0 : ℝ) < (2 * m)! := by exact_mod_cast Nat.factorial_pos _
  have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg t) (2 * m)
  rw [div_le_iff₀ h0, (even_two_mul m).pow_abs] at h1
  have h2 : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      linarith [Real.exp_pos t, Real.exp_pos (-t)]
  calc t ^ (2 * m) ≤ Real.exp |t| * (2 * m)! := h1
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 h0.le

/-- **Khintchine's inequality** for even moments, with a constant that is far from optimal. -/
theorem sum_signs_pow_le (c : Fin n → ℝ) (m : ℕ) :
    ∑ e : Fin n → Bool, (∑ j, sg (e j) * c j) ^ (2 * m) ≤
      2 ^ n * (4 * (2 * m)! * (∑ j, c j ^ 2) ^ m) := by
  have hf : (1 : ℝ) ≤ (2 * m)! := by exact_mod_cast Nat.factorial_pos _
  have h0 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases h0.eq_or_lt with h | h
  · have hc : ∀ j, c j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).1 h.symm j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp only [hc, mul_zero, Finset.sum_const_zero, sum_signs_const]
    rw [pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [zero_pow two_ne_zero, Finset.sum_const_zero]
    have h1 : (0 : ℝ) ≤ 0 ^ m := by positivity
    nlinarith
  · set s := √(∑ j, c j ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 h
    have hs2 : s ^ 2 = ∑ j, c j ^ 2 := Real.sq_sqrt h0
    set b : Fin n → ℝ := fun j => c j / s with hb
    have hb1 : ∑ j, b j ^ 2 = 1 := by
      simp only [hb, div_pow, ← Finset.sum_div]
      rw [← hs2]
      exact div_self (pow_pos hs0 2).ne'
    have hb2 : ∑ j, (-b j) ^ 2 = 1 := by simpa using hb1
    have hsum : ∀ e : Fin n → Bool, ∑ j, sg (e j) * c j = s * ∑ j, sg (e j) * b j := by
      intro e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb]
      field_simp
    have h1 : ∑ e : Fin n → Bool, (∑ j, sg (e j) * b j) ^ (2 * m) ≤
        (2 * m)! * (2 ^ n * 2 + 2 ^ n * 2) := by
      calc ∑ e : Fin n → Bool, (∑ j, sg (e j) * b j) ^ (2 * m)
          ≤ ∑ e : Fin n → Bool, (2 * m)! * (Real.exp (∑ j, sg (e j) * b j) +
              Real.exp (∑ j, sg (e j) * -b j)) := by
            refine Finset.sum_le_sum fun e _ => ?_
            have := pow_even_le_exp (∑ j, sg (e j) * b j) m
            simpa only [mul_neg, Finset.sum_neg_distrib] using this
        _ = (2 * m)! * (∑ e : Fin n → Bool, Real.exp (∑ j, sg (e j) * b j) +
              ∑ e : Fin n → Bool, Real.exp (∑ j, sg (e j) * -b j)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact add_le_add (sum_exp_signs_le b hb1) (sum_exp_signs_le (fun j => -b j) hb2)
    simp only [hsum, mul_pow, ← Finset.mul_sum]
    rw [pow_mul s, hs2]
    calc (∑ j, c j ^ 2) ^ m * ∑ e : Fin n → Bool, (∑ j, sg (e j) * b j) ^ (2 * m)
        ≤ (∑ j, c j ^ 2) ^ m * ((2 * m)! * (2 ^ n * 2 + 2 ^ n * 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

/-- The mixed moment of two sums with the same signs. -/
theorem sum_signs_mul_pow_le (b c : Fin n → ℝ) (r : ℕ) :
    ∑ e : Fin n → Bool, (((∑ j, sg (e j) * b j) * ∑ j, sg (e j) * c j) ^ 2) ^ r ≤
      2 ^ n * (4 * (2 * (2 * r))! * ((∑ j, b j ^ 2) * ∑ j, c j ^ 2) ^ r) := by
  have hb0 : 0 ≤ ∑ j, b j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc0 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun e : Fin n → Bool => (∑ j, sg (e j) * b j) ^ (2 * r))
    (fun e : Fin n → Bool => (∑ j, sg (e j) * c j) ^ (2 * r))
  have h2 : ∀ d : Fin n → ℝ, ∑ e : Fin n → Bool, ((∑ j, sg (e j) * d j) ^ (2 * r)) ^ 2 ≤
      2 ^ n * (4 * (2 * (2 * r))! * (∑ j, d j ^ 2) ^ (2 * r)) := by
    intro d
    have := sum_signs_pow_le d (2 * r)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ => ?_) this
    rw [← pow_mul]; congr 1; ring
  have h3 : ∀ e : Fin n → Bool,
      (((∑ j, sg (e j) * b j) * ∑ j, sg (e j) * c j) ^ 2) ^ r =
      (∑ j, sg (e j) * b j) ^ (2 * r) * (∑ j, sg (e j) * c j) ^ (2 * r) := by
    intro e
    rw [← pow_mul, mul_pow]
  simp only [h3]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h1.trans ((mul_le_mul (h2 b) (h2 c) (Finset.sum_nonneg fun e _ => sq_nonneg _)
    (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow (∑ j, b j ^ 2)]
  ring

end Determinant.Rounding.Signs
