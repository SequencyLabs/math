/-
Sums over pairs of eigenvalues and the sign of the second variation.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Scalar part of the second variation

For numbers `x k ∈ [0, 1/4]` with sum `V ≥ 48` and coordinates `a k`, `a' k` the second order
coefficients along the directions `√(x k x l) (e_k e_lᵀ + e_l e_kᵀ)` are summed over all ordered
pairs `k ≠ l`.  The result is `≤ 0` (`sum_second_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant.Rounding

variable {n : ℕ}

/-- The ordered pairs of different indices. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.offDiag

/-- Membership in `pairs`. -/
theorem mem_pairs {z : Fin n × Fin n} : z ∈ pairs n ↔ z.1 ≠ z.2 := by
  simp [pairs]

/-- A sum over the ordered pairs is the double sum without the diagonal. -/
theorem sum_pairs (f : Fin n → Fin n → ℝ) :
    ∑ z ∈ pairs n, f z.1 z.2 = ∑ k, ∑ l, f k l - ∑ k, f k k := by
  have h : ∑ z ∈ (Finset.univ : Finset (Fin n)).diag ∪ Finset.univ.offDiag, f z.1 z.2 =
      ∑ k, ∑ l, f k l := by
    rw [Finset.diag_union_offDiag, Finset.sum_product]
  rw [Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag] at h
  unfold pairs
  linarith

/-- A sum of nonnegative terms over the ordered pairs is at most the double sum. -/
theorem sum_pairs_le (f : Fin n → Fin n → ℝ) (hf : ∀ k, 0 ≤ f k k) :
    ∑ z ∈ pairs n, f z.1 z.2 ≤ ∑ k, ∑ l, f k l := by
  rw [sum_pairs]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hf k]

/-- The first order change of `y · (M - C₀) y'`. -/
def cMu (x a a' : Fin n → ℝ) (k l : Fin n) : ℝ :=
  √(x k) * √(x l) * (a k * a' l + a l * a' k)

/-- The first order change of `y · (M - M²) y`. -/
def cAl (x : Fin n → ℝ) (th : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (k l : Fin n) : ℝ :=
  th k l * (√(x k) * √(x l) * (a k * a l + a l * a k))

/-- The second order change of a form with diagonal `w`, up to the sign. -/
def cBe (x w : Fin n → ℝ) (k l : Fin n) : ℝ := x k * x l * (w k + w l)

/-- The second order change of `Tr (M - M²)`, up to the sign. -/
def cTau (x : Fin n → ℝ) (k l : Fin n) : ℝ := x k * x l * 2

/-- The form with diagonal entries `x k * w k`. -/
def cP (x w : Fin n → ℝ) : ℝ := ∑ k, x k * w k

/-- Sum of the squares of the first order changes `cMu`. -/
theorem sum_mu_sq_le {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (a a' : Fin n → ℝ) :
    ∑ z ∈ pairs n, cMu x a a' z.1 z.2 ^ 2 ≤
      4 * (cP x (fun k => a k ^ 2) * cP x (fun k => a' k ^ 2)) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin n → ℝ, F = fun k l =>
    2 * ((x k * a k ^ 2) * (x l * a' l ^ 2)) + 2 * ((x k * a' k ^ 2) * (x l * a l ^ 2)) := ⟨_, rfl⟩
  have h1 : ∑ z ∈ pairs n, cMu x a a' z.1 z.2 ^ 2 ≤ ∑ z ∈ pairs n, F z.1 z.2 := by
    refine Finset.sum_le_sum fun z _ => ?_
    have e : cMu x a a' z.1 z.2 ^ 2 = x z.1 * x z.2 * (a z.1 * a' z.2 + a z.2 * a' z.1) ^ 2 := by
      rw [cMu, mul_pow, mul_pow, Real.sq_sqrt (hx _), Real.sq_sqrt (hx _)]
    rw [e]
    have := mul_nonneg (mul_nonneg (hx z.1) (hx z.2)) (sq_nonneg (a z.1 * a' z.2 - a z.2 * a' z.1))
    rw [hF]
    nlinarith
  refine h1.trans ((sum_pairs_le _ fun k => ?_).trans (le_of_eq ?_))
  · have := hx k
    rw [hF]
    positivity
  · simp only [hF, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, cP]
    ring

/-- Products of two first order changes `cAl`. -/
theorem sum_al_mul_le {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) {th : Fin n → Fin n → ℝ}
    (hth : ∀ k l, |th k l| ≤ 1) (a a' : Fin n → ℝ) :
    ∑ z ∈ pairs n, cAl x th a z.1 z.2 * cAl x th a' z.1 z.2 ≤
      4 * (cP x (fun k => a k ^ 2) * cP x (fun k => a' k ^ 2)) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin n → ℝ, F = fun k l =>
    2 * ((x k * a k ^ 2) * (x l * a' l ^ 2)) + 2 * ((x k * a' k ^ 2) * (x l * a l ^ 2)) := ⟨_, rfl⟩
  have h1 : ∑ z ∈ pairs n, cAl x th a z.1 z.2 * cAl x th a' z.1 z.2 ≤ ∑ z ∈ pairs n, F z.1 z.2 := by
    refine Finset.sum_le_sum fun z _ => ?_
    have e : cAl x th a z.1 z.2 * cAl x th a' z.1 z.2 =
        x z.1 * x z.2 * (th z.1 z.2 ^ 2 * (4 * ((a z.1 * a' z.2) * (a z.2 * a' z.1)))) := by
      have h : cAl x th a z.1 z.2 * cAl x th a' z.1 z.2 = √(x z.1) ^ 2 * √(x z.2) ^ 2 *
          (th z.1 z.2 ^ 2 * (4 * ((a z.1 * a' z.2) * (a z.2 * a' z.1)))) := by
        rw [cAl, cAl]; ring
      rw [h, Real.sq_sqrt (hx _), Real.sq_sqrt (hx _)]
    rw [e]
    have hth2 : th z.1 z.2 ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hth _ _)
    have h3 : th z.1 z.2 ^ 2 * (4 * ((a z.1 * a' z.2) * (a z.2 * a' z.1))) ≤
        2 * ((a z.1 * a' z.2) ^ 2 + (a z.2 * a' z.1) ^ 2) := by
      have h4 : 4 * ((a z.1 * a' z.2) * (a z.2 * a' z.1)) ≤
          2 * ((a z.1 * a' z.2) ^ 2 + (a z.2 * a' z.1) ^ 2) := by
        nlinarith [sq_nonneg (a z.1 * a' z.2 - a z.2 * a' z.1)]
      have h5 : 0 ≤ 2 * ((a z.1 * a' z.2) ^ 2 + (a z.2 * a' z.1) ^ 2) := by positivity
      calc _ ≤ th z.1 z.2 ^ 2 * (2 * ((a z.1 * a' z.2) ^ 2 + (a z.2 * a' z.1) ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ ≤ 1 * (2 * ((a z.1 * a' z.2) ^ 2 + (a z.2 * a' z.1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hth2 h5
        _ = _ := one_mul _
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (hx _) (hx _))).trans (le_of_eq ?_)
    rw [hF]
    ring
  refine h1.trans ((sum_pairs_le _ fun k => ?_).trans (le_of_eq ?_))
  · have := hx k
    rw [hF]
    positivity
  · simp only [hF, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, cP]
    ring

/-- Lower bound for the sum of the second order changes `cBe`. -/
theorem le_sum_be {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4)
    {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) :
    2 * ((∑ k, x k - 1 / 4) * cP x w) ≤ ∑ z ∈ pairs n, cBe x w z.1 z.2 := by
  have h1 : ∑ k, ∑ l, cBe x w k l = 2 * ((∑ k, x k) * cP x w) := by
    have e : ∀ k l, cBe x w k l = (x k * w k) * x l + x k * (x l * w l) := by
      intro k l; rw [cBe]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, cP]
    ring
  have h2 : ∑ k, cBe x w k k ≤ 2 * (1 / 4 * cP x w) := by
    rw [cP, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (hx4 k) (mul_nonneg (hx k) (hw k))
    rw [cBe]
    linarith
  rw [sum_pairs, h1]
  linarith

/-- Bounds for the sum of the second order changes of the trace. -/
theorem sum_tau_bounds {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4) :
    2 * ((∑ k, x k) ^ 2 - (∑ k, x k) / 4) ≤ ∑ z ∈ pairs n, cTau x z.1 z.2 ∧
      ∑ z ∈ pairs n, cTau x z.1 z.2 ≤ 2 * (∑ k, x k) ^ 2 := by
  have h1 : ∑ k, ∑ l, cTau x k l = 2 * (∑ k, x k) ^ 2 := by
    simp only [cTau, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h2 : ∑ k, cTau x k k ≤ 2 * ((∑ k, x k) / 4) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (hx4 k) (hx k)
    rw [cTau]
    linarith
  constructor
  · rw [sum_pairs, h1]
    linarith
  · rw [← h1]
    exact sum_pairs_le _ fun k => by have := hx k; rw [cTau]; positivity

/-- The first order coefficient of `(m + s μ)² + 48 p(s) p'(s) / V(s)`. -/
def dOne (V m p p' mu al al' : ℝ) : ℝ := 2 * m * mu + 48 / V * (p * al' + al * p')

/-- The second order coefficient of `(m + s μ)² + 48 p(s) p'(s) / V(s)`. -/
def dTwo (V p p' mu al al' be be' tau : ℝ) : ℝ :=
  mu ^ 2 + 48 / V * (al * al' - p * be' - be * p') + 48 / V * (p * p') * tau / V

section Sums

variable {x : Fin n → ℝ} {th : Fin n → Fin n → ℝ} {a a' : Fin n → ℝ} {V m p p' : ℝ}

/-- Sum of the second order coefficients. -/
theorem sum_dTwo_le (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4) (hth : ∀ k l, |th k l| ≤ 1)
    (hV : ∑ k, x k = V) (hV48 : 48 ≤ V) (hp : cP x (fun k => a k ^ 2) = p)
    (hp' : cP x (fun k => a' k ^ 2) = p') :
    ∑ z ∈ pairs n, dTwo V p p' (cMu x a a' z.1 z.2) (cAl x th a z.1 z.2) (cAl x th a' z.1 z.2)
      (cBe x (fun k => a k ^ 2) z.1 z.2) (cBe x (fun k => a' k ^ 2) z.1 z.2) (cTau x z.1 z.2) ≤
      -87 * (p * p') := by
  have h1 := sum_mu_sq_le hx a a'
  have h2 := sum_al_mul_le hx hth a a'
  have h3 := le_sum_be hx hx4 (w := fun k => a k ^ 2) fun k => sq_nonneg _
  have h4 := le_sum_be hx hx4 (w := fun k => a' k ^ 2) fun k => sq_nonneg _
  have h5 := (sum_tau_bounds hx hx4).2
  have p0 : 0 ≤ p := hp ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have p0' : 0 ≤ p' := hp' ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  rw [hp, hp'] at h1 h2
  rw [hp, hV] at h3
  rw [hp', hV] at h4
  rw [hV] at h5
  have hV0 : 0 < V := by linarith
  have hA : 0 ≤ 48 / V := by positivity
  have hAV : 48 / V * V = 48 := by field_simp
  have hA1 : 48 / V ≤ 1 := by rw [div_le_one hV0]; exact hV48
  have hg : 0 ≤ p * p' := mul_nonneg p0 p0'
  simp only [dTwo, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.sum_div]
  set S1 := ∑ z ∈ pairs n, cMu x a a' z.1 z.2 ^ 2
  set S2 := ∑ z ∈ pairs n, cAl x th a z.1 z.2 * cAl x th a' z.1 z.2
  set S3 := ∑ z ∈ pairs n, cBe x (fun k => a k ^ 2) z.1 z.2
  set S4 := ∑ z ∈ pairs n, cBe x (fun k => a' k ^ 2) z.1 z.2
  set S5 := ∑ z ∈ pairs n, cTau x z.1 z.2
  have e1 : S2 - p * S4 - S3 * p' ≤ (5 - 4 * V) * (p * p') := by
    have := mul_le_mul_of_nonneg_left h4 p0
    have := mul_le_mul_of_nonneg_right h3 p0'
    nlinarith
  have e2 : 48 / V * (S2 - p * S4 - S3 * p') ≤ 5 * (p * p') - 192 * (p * p') := by
    have h6 := mul_le_mul_of_nonneg_left e1 hA
    have h7 : 48 / V * ((5 - 4 * V) * (p * p')) =
        5 * (48 / V * (p * p')) - 4 * (48 / V * V) * (p * p') := by ring
    rw [h7, hAV] at h6
    have := mul_le_mul_of_nonneg_right hA1 hg
    linarith
  have e3 : 48 / V * (p * p') * S5 / V ≤ 96 * (p * p') := by
    rw [div_le_iff₀ hV0]
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hA hg)
    have h7 : 48 / V * (p * p') * (2 * V ^ 2) = 48 / V * V * (2 * (p * p') * V) := by ring
    rw [h7, hAV] at h6
    linarith
  linarith

/-- Sum of the squares of the first order coefficients. -/
theorem sum_dOne_sq_le (hx : ∀ k, 0 ≤ x k) (hth : ∀ k l, |th k l| ≤ 1) (hV48 : 48 ≤ V)
    (hp : cP x (fun k => a k ^ 2) = p) (hp' : cP x (fun k => a' k ^ 2) = p') :
    ∑ z ∈ pairs n, dOne V m p p' (cMu x a a' z.1 z.2) (cAl x th a z.1 z.2)
      (cAl x th a' z.1 z.2) ^ 2 ≤ 32 * (p * p') * (m ^ 2 + 48 * (p * p') / V) := by
  have h1 := sum_mu_sq_le hx a a'
  have h2 := sum_al_mul_le hx hth a a
  have h2' := sum_al_mul_le hx hth a' a'
  have p0 : 0 ≤ p := hp ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have p0' : 0 ≤ p' := hp' ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  rw [hp, hp'] at h1
  rw [hp] at h2
  rw [hp'] at h2'
  have hV0 : 0 < V := by linarith
  have hA : 0 ≤ 48 / V := by positivity
  have hA1 : 48 / V ≤ 1 := by rw [div_le_one hV0]; exact hV48
  have hg : 0 ≤ p * p' := mul_nonneg p0 p0'
  have h3 : ∑ z ∈ pairs n, dOne V m p p' (cMu x a a' z.1 z.2) (cAl x th a z.1 z.2)
      (cAl x th a' z.1 z.2) ^ 2 ≤ 8 * m ^ 2 * ∑ z ∈ pairs n, cMu x a a' z.1 z.2 ^ 2 +
      4 * (48 / V) ^ 2 * (p ^ 2 * ∑ z ∈ pairs n, cAl x th a' z.1 z.2 * cAl x th a' z.1 z.2 +
        p' ^ 2 * ∑ z ∈ pairs n, cAl x th a z.1 z.2 * cAl x th a z.1 z.2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [dOne]
    generalize cMu x a a' z.1 z.2 = u
    generalize cAl x th a z.1 z.2 = b
    generalize cAl x th a' z.1 z.2 = c
    generalize 48 / V = A
    nlinarith [sq_nonneg (2 * m * u - A * (p * c + b * p')), sq_nonneg (A * (p * c - b * p'))]
  refine h3.trans ?_
  have e1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * m ^ 2 by positivity)
  have e2 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h2' (sq_nonneg p)) (mul_le_mul_of_nonneg_left h2 (sq_nonneg p')))
    (show 0 ≤ 4 * (48 / V) ^ 2 by positivity)
  have e3 : (48 / V) ^ 2 * (p * p') ^ 2 ≤ 48 / V * (p * p') ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  have e4 : 48 * (p * p') / V = 48 / V * (p * p') := by ring
  rw [e4]
  nlinarith

/-- **Sign of the second variation.**  This is where `48 = 8 · 6` enters. -/
theorem sum_second_le (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4) (hth : ∀ k l, |th k l| ≤ 1)
    (hV : ∑ k, x k = V) (hV48 : 48 ≤ V) (hp : cP x (fun k => a k ^ 2) = p)
    (hp' : cP x (fun k => a' k ^ 2) = p') {r : ℕ} (hr : r ≤ 6) {q : ℝ}
    (hq : q = m ^ 2 + 48 * (p * p') / V) :
    ∑ z ∈ pairs n, (r * q ^ (r - 1) * dTwo V p p' (cMu x a a' z.1 z.2) (cAl x th a z.1 z.2)
        (cAl x th a' z.1 z.2) (cBe x (fun k => a k ^ 2) z.1 z.2)
        (cBe x (fun k => a' k ^ 2) z.1 z.2) (cTau x z.1 z.2) +
      r.choose 2 * q ^ (r - 2) * dOne V m p p' (cMu x a a' z.1 z.2) (cAl x th a z.1 z.2)
        (cAl x th a' z.1 z.2) ^ 2) ≤ 0 := by
  have h1 := sum_dTwo_le hx hx4 hth hV hV48 hp hp'
  have h2 := sum_dOne_sq_le (m := m) hx hth hV48 hp hp'
  have p0 : 0 ≤ p := hp ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have p0' : 0 ≤ p' := hp' ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have hg : 0 ≤ p * p' := mul_nonneg p0 p0'
  have hV0 : 0 < V := by linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hq] at h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have e1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (r : ℝ) * q ^ (r - 1) by positivity)
  have e2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r.choose 2 : ℝ) * q ^ (r - 2) by positivity)
  refine (add_le_add e1 e2).trans ?_
  have hr' : (r : ℝ) ≤ 6 := by exact_mod_cast hr
  rcases Nat.lt_or_ge r 2 with h | h
  · have h0 : r.choose 2 = 0 := Nat.choose_eq_zero_of_lt h
    rw [h0]
    have : 0 ≤ (r : ℝ) * q ^ (r - 1) * (p * p') := by positivity
    push_cast
    nlinarith
  · have h3 : q ^ (r - 1) = q ^ (r - 2) * q := by
      rw [← pow_succ]; congr 1; omega
    rw [Nat.cast_choose_two, h3]
    have h4 : 0 ≤ (r : ℝ) * (q ^ (r - 2) * q) * (p * p') := by positivity
    have h5 : (r : ℝ) * (q ^ (r - 2) * q) * (-87 * (p * p')) +
        r * (r - 1) / 2 * q ^ (r - 2) * (32 * (p * p') * q) =
        (r * (q ^ (r - 2) * q) * (p * p')) * (16 * r - 103) := by ring
    rw [h5]
    exact mul_nonpos_of_nonneg_of_nonpos h4 (by linarith)

end Sums

end Determinant.Rounding
