/-
Sum of the powers of a test along all directions.
-/
module

public import Determinant.Rounding.Reduce.Remainder

/-!
# The pointwise inequality

The values of a test functional at the points `M ± s Z`, `Z` one of the directions, have a sum which
exceeds the value at `M` times the number of directions by at most `c s³` (`sum_curve_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant.Rounding

variable {n : ℕ}

/-- A square of one coordinate is at most the sum of the squares. -/
theorem sq_le_sum_sq (a : Fin n → ℝ) (k : Fin n) : a k ^ 2 ≤ ∑ j, a j ^ 2 :=
  Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg (a j)) (Finset.mem_univ k)

/-- Reversal of the direction. -/
theorem curve_neg (V m p p' mu al al' be be' tau s : ℝ) :
    curve V m p p' mu al al' be be' tau (-s) =
      curve V m p p' (-mu) (-al) (-al') be be' tau s := by
  simp only [curve, neg_mul, mul_neg, neg_sq]

/-- The first order coefficient changes its sign with the direction. -/
theorem dOne_neg (V m p p' mu al al' : ℝ) :
    dOne V m p p' (-mu) (-al) (-al') = -dOne V m p p' mu al al' := by
  simp only [dOne]; ring

/-- The second order coefficient does not depend on the sign of the direction. -/
theorem dTwo_neg (V p p' mu al al' be be' tau : ℝ) :
    dTwo V p p' (-mu) (-al) (-al') be be' tau = dTwo V p p' mu al al' be be' tau := by
  simp only [dTwo]; ring

section Bounds

variable {x : Fin n → ℝ} {th : Fin n → Fin n → ℝ}

/-- The product of two square roots is small. -/
theorem sqrt_mul_sqrt_bounds (hx4 : ∀ k, x k ≤ 1 / 4) (k l : Fin n) :
    0 ≤ √(x k) * √(x l) ∧ √(x k) * √(x l) ≤ 1 / 4 := by
  have h : ∀ j, √(x j) ≤ 1 / 2 := fun j => by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [hx4 j]
  refine ⟨by positivity, ?_⟩
  calc √(x k) * √(x l) ≤ 1 / 2 * (1 / 2) :=
        mul_le_mul (h k) (h l) (Real.sqrt_nonneg _) (by norm_num)
    _ = 1 / 4 := by norm_num

/-- Size of the form. -/
theorem abs_cP_le (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4) (a : Fin n → ℝ) :
    |cP x (fun k => a k ^ 2)| ≤ ∑ j, a j ^ 2 := by
  have h0 : 0 ≤ cP x fun k => a k ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  rw [abs_of_nonneg h0]
  refine Finset.sum_le_sum fun k _ => ?_
  nlinarith [hx4 k, sq_nonneg (a k)]

/-- Size of the first order change of a matrix element. -/
theorem cMu_sq_le (hx4 : ∀ k, x k ≤ 1 / 4) (a a' : Fin n → ℝ) (k l : Fin n) :
    cMu x a a' k l ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, a' j ^ 2 := by
  obtain ⟨h0, h1⟩ := sqrt_mul_sqrt_bounds hx4 k l
  have hb : (√(x k) * √(x l)) ^ 2 ≤ 1 / 16 := by nlinarith
  have e : ∀ i j, (a i * a' j) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, a' j ^ 2 := fun i j => by
    rw [mul_pow]
    exact mul_le_mul (sq_le_sum_sq a i) (sq_le_sum_sq a' j) (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : (a k * a' l + a l * a' k) ^ 2 ≤ 4 * ((∑ j, a j ^ 2) * ∑ j, a' j ^ 2) := by
    nlinarith [e k l, e l k, sq_nonneg (a k * a' l - a l * a' k)]
  rw [cMu, mul_pow]
  calc _ ≤ 1 / 16 * (4 * ((∑ j, a j ^ 2) * ∑ j, a' j ^ 2)) :=
        mul_le_mul hb h2 (sq_nonneg _) (by norm_num)
    _ ≤ _ := by linarith [(sq_nonneg _).trans (e k l)]

/-- Size of the first order change of a form. -/
theorem abs_cAl_le (hx4 : ∀ k, x k ≤ 1 / 4) (hth : ∀ k l, |th k l| ≤ 1) (a : Fin n → ℝ)
    (k l : Fin n) : |cAl x th a k l| ≤ ∑ j, a j ^ 2 := by
  obtain ⟨h0, h1⟩ := sqrt_mul_sqrt_bounds hx4 k l
  have hk := sq_le_sum_sq a k
  have hl := sq_le_sum_sq a l
  have h2 : |a k * a l + a l * a k| ≤ 2 * ∑ j, a j ^ 2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (a k + a l)]
    · nlinarith [sq_nonneg (a k - a l)]
  have hS : 0 ≤ ∑ j, a j ^ 2 := (sq_nonneg _).trans hk
  rw [cAl, abs_mul, abs_mul, abs_of_nonneg h0]
  calc _ ≤ 1 * (1 / 4 * (2 * ∑ j, a j ^ 2)) :=
        mul_le_mul (hth k l) (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (by positivity)
          zero_le_one
    _ ≤ _ := by linarith

/-- Size of the second order change of a form. -/
theorem abs_cBe_le (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4) (a : Fin n → ℝ)
    (k l : Fin n) : |cBe x (fun k => a k ^ 2) k l| ≤ ∑ j, a j ^ 2 := by
  have hk := sq_le_sum_sq a k
  have hl := sq_le_sum_sq a l
  have h0 := mul_nonneg (hx k) (hx l)
  have h1 : x k * x l ≤ 1 / 4 * (1 / 4) := mul_le_mul (hx4 k) (hx4 l) (hx l) (by norm_num)
  have hS : 0 ≤ ∑ j, a j ^ 2 := (sq_nonneg _).trans hk
  rw [cBe, abs_of_nonneg (by positivity)]
  calc _ ≤ 1 / 4 * (1 / 4) * (2 * ∑ j, a j ^ 2) :=
        mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
    _ ≤ _ := by linarith

/-- Size of the second order change of the trace. -/
theorem cTau_bounds (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4) (k l : Fin n) :
    0 ≤ cTau x k l ∧ cTau x k l ≤ 1 / 8 := by
  have h0 := mul_nonneg (hx k) (hx l)
  have h1 : x k * x l ≤ 1 / 4 * (1 / 4) := mul_le_mul (hx4 k) (hx4 l) (hx l) (by norm_num)
  rw [cTau]
  constructor <;> linarith

end Bounds

/-- The value of a test at `M + s Z`, where `Z` is the direction of the pair `(k, l)`, expressed by
the coordinates `a`, `a'` in the eigenbasis of `M`. -/
def dirVal (x : Fin n → ℝ) (th : Fin n → Fin n → ℝ) (V m : ℝ) (a a' : Fin n → ℝ) (s : ℝ)
    (k l : Fin n) : ℝ :=
  curve V m (cP x fun k => a k ^ 2) (cP x fun k => a' k ^ 2) (cMu x a a' k l) (cAl x th a k l)
    (cAl x th a' k l) (cBe x (fun k => a k ^ 2) k l) (cBe x (fun k => a' k ^ 2) k l) (cTau x k l) s

/-- **Pointwise second variation.**  The constant `c` depends only on the exponent. -/
theorem sum_curve_le {r : ℕ} (hr : r ≤ 6) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (n : ℕ) (x : Fin n → ℝ) (th : Fin n → Fin n → ℝ) (V m s : ℝ) (a a' : Fin n → ℝ),
      (∀ k, 0 ≤ x k) → (∀ k, x k ≤ 1 / 4) → (∀ k l, |th k l| ≤ 1) → ∑ k, x k = V → 48 ≤ V →
      m ^ 2 ≤ 4 * ((∑ j, a j ^ 2) * ∑ j, a' j ^ 2) → 0 ≤ s → s ≤ 1 →
      (∀ z ∈ pairs n, 0 ≤ dirVal x th V m a a' s z.1 z.2) →
      (∀ z ∈ pairs n, 0 ≤ dirVal x th V m a a' (-s) z.1 z.2) →
      ∑ z ∈ pairs n, (dirVal x th V m a a' s z.1 z.2 ^ r + dirVal x th V m a a' (-s) z.1 z.2 ^ r) ≤
        (pairs n).card * (2 * (m ^ 2 + 48 * ((cP x fun k => a k ^ 2) * cP x fun k => a' k ^ 2) /
          V) ^ r) +
        s ^ 3 * ((pairs n).card * (c * ((∑ j, a j ^ 2) * ∑ j, a' j ^ 2) ^ r)) := by
  obtain ⟨c, hc, h⟩ := pow_curve_le r
  refine ⟨2 * c, by positivity, ?_⟩
  intro n x th V m s a a' hx hx4 hth hV hV48 hm hs hs1 h1 h2
  have he : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he' : 0 ≤ ∑ j, a' j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key := sum_second_le (m := m) hx hx4 hth hV hV48 rfl rfl hr (a := a) (a' := a') rfl
  set p := cP x fun k => a k ^ 2 with hp
  set p' := cP x fun k => a' k ^ 2 with hp'
  set q := m ^ 2 + 48 * (p * p') / V with hq
  set e := ∑ j, a j ^ 2 with hee
  set e' := ∑ j, a' j ^ 2 with hee'
  have h3 : ∀ z ∈ pairs n,
      dirVal x th V m a a' s z.1 z.2 ^ r + dirVal x th V m a a' (-s) z.1 z.2 ^ r ≤
      (2 * q ^ r + s ^ 3 * (2 * c * (e * e') ^ r)) + 2 * s ^ 2 *
        (r * q ^ (r - 1) * dTwo V p p' (cMu x a a' z.1 z.2) (cAl x th a z.1 z.2)
        (cAl x th a' z.1 z.2) (cBe x (fun k => a k ^ 2) z.1 z.2)
        (cBe x (fun k => a' k ^ 2) z.1 z.2) (cTau x z.1 z.2) +
      r.choose 2 * q ^ (r - 2) * dOne V m p p' (cMu x a a' z.1 z.2) (cAl x th a z.1 z.2)
        (cAl x th a' z.1 z.2) ^ 2) := by
    intro z hz
    have ht := cTau_bounds hx hx4 z.1 z.2
    have hmu := cMu_sq_le hx4 a a' z.1 z.2
    have g1 := h V m p p' _ _ _ _ _ _ s e e' hV48 he he' hm hmu (abs_cP_le hx hx4 a)
      (abs_cAl_le hx4 hth a z.1 z.2) (abs_cBe_le hx hx4 a z.1 z.2) (abs_cP_le hx hx4 a')
      (abs_cAl_le hx4 hth a' z.1 z.2) (abs_cBe_le hx hx4 a' z.1 z.2) ht.1 (by linarith) hs hs1
      (h1 z hz)
    have h0 := h2 z hz
    rw [dirVal, curve_neg] at h0
    have g2 := h V m p p' _ _ _ _ _ _ s e e' hV48 he he' hm (by rw [neg_sq]; exact hmu)
      (abs_cP_le hx hx4 a) (by rw [abs_neg]; exact abs_cAl_le hx4 hth a z.1 z.2)
      (abs_cBe_le hx hx4 a z.1 z.2) (abs_cP_le hx hx4 a')
      (by rw [abs_neg]; exact abs_cAl_le hx4 hth a' z.1 z.2) (abs_cBe_le hx hx4 a' z.1 z.2)
      ht.1 (by linarith) hs hs1 h0
    rw [dOne_neg, dTwo_neg] at g2
    rw [dirVal, dirVal, curve_neg]
    refine (add_le_add g1 g2).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h4 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * s ^ 2 by positivity) key
  refine (add_le_add_right h4 _).trans (le_of_eq ?_)
  ring

end Determinant.Rounding
