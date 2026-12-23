module

public import NextOrder.Statement

/-!
# A generic linear combination avoids the rational numbers

Section 10 of the paper needs a function `E = f + c₁ B' + c₂ (L B)'` whose values are irrational
almost everywhere on the set `{B ≠ 0}`.  Almost every pair `(c₁, c₂) = (t, t²)` does it: for fixed
`L` with `B L ≠ 0` the vector `(B'(L), (L B)'(L))` is not zero, so that each rational value is
taken for at most two values of `t`; then Fubini.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace NextOrder.Ex

/-- For `(a, b) ≠ 0` the numbers `t` for which `y + t a + t² b` is rational are countable. -/
theorem countable_quadratic_rat (y : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {t : ℝ | ∃ q : ℚ, y + t * a + t ^ 2 * b = q}.Countable := by
  rw [ofPred_exists]
  refine countable_iUnion fun q => Set.Finite.countable ?_
  let p : Polynomial ℝ := .C b * .X ^ 2 + .C a * .X + .C (y - q)
  have hp : p ≠ 0 := by
    intro h
    have h1 : p.coeff 1 = a := by simp [p, Polynomial.coeff_C]
    have h2 : p.coeff 2 = b := by simp [p]
    rw [h, Polynomial.coeff_zero] at h1 h2
    exact hab.elim (fun ha => ha h1.symm) fun hb => hb h2.symm
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun t ht => ?_
  simp only [mem_ofPred_eq] at ht
  simp only [mem_ofPred_eq, Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  linarith

/-- X10.  There are `c₁, c₂` such that `f + c₁ B' + c₂ (L B)'` is irrational at almost every `L` with
`B L ≠ 0`. -/
theorem exists_generic (f B : ℝ → ℝ) (hf : Continuous f) (hB : ContDiff ℝ ∞ B) :
    ∃ c₁ c₂ : ℝ, ∀ᵐ L : ℝ, B L ≠ 0 →
      ∀ q : ℚ, f L + c₁ * deriv B L + c₂ * (B L + L * deriv B L) ≠ q := by
  have hB' : Continuous (deriv B) := hB.continuous_deriv (by simp)
  have hm : MeasurableSet {x : ℝ × ℝ | B x.2 ≠ 0 →
      ∀ q : ℚ, f x.2 + x.1 * deriv B x.2 + x.1 ^ 2 * (B x.2 + x.2 * deriv B x.2) ≠ q} := by
    have h0 : MeasurableSet {x : ℝ × ℝ | B x.2 ≠ 0} :=
      (isOpen_ne_fun (hB.continuous.comp continuous_snd) continuous_const).measurableSet
    have h1 (q : ℚ) : MeasurableSet {x : ℝ × ℝ |
        f x.2 + x.1 * deriv B x.2 + x.1 ^ 2 * (B x.2 + x.2 * deriv B x.2) ≠ q} :=
      (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
    have h2 := MeasurableSet.iInter h1
    rw [← ofPred_forall] at h2
    exact h0.himp h2
  have key : ∀ᵐ L : ℝ, ∀ᵐ t : ℝ, B L ≠ 0 →
      ∀ q : ℚ, f L + t * deriv B L + t ^ 2 * (B L + L * deriv B L) ≠ q := by
    refine .of_forall fun L => ?_
    by_cases hL : B L = 0
    · exact .of_forall fun t h => absurd hL h
    · have hab : deriv B L ≠ 0 ∨ B L + L * deriv B L ≠ 0 := by
        by_cases h : deriv B L = 0
        · right; rwa [h, mul_zero, add_zero]
        · exact .inl h
      filter_upwards [(countable_quadratic_rat (f L) hab).ae_notMem volume] with t ht _ q hq
      exact ht ⟨q, hq⟩
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (μ := volume) (ν := volume) hm).2 key).exists
  exact ⟨t, t ^ 2, ht⟩

end NextOrder.Ex
