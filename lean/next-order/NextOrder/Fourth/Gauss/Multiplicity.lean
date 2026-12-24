module

public import NextOrder.Fourth.DefsGauss

/-!
# The multiplicities (S3)

`m_l = 2/(d-2)! · Q_{d-2}(ν_l)` with the polynomials `Q_0 = 1`, `Q_1 = x`,
`Q_{m+2} = (x² - m²/4) Q_m`, and `Q_m = x^m - m(m-1)(m-2)/24 · x^{m-2} + O((1+x)^{m-4})`.
-/

set_option autoImplicit false

@[expose] public section

namespace NextOrder.Fourth.Gauss

/-- The polynomial `Q_m` with `mult (m+2) l = 2/m! · Q_m(ν_l)`. -/
noncomputable def G6.qq (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | m + 2 => (x ^ 2 - (m : ℝ) ^ 2 / 4) * G6.qq x m

/-- The multiplicity as a quotient of factorials. -/
theorem G6.mult_mul_factorial (m l : ℕ) (h : 1 ≤ l + m) :
    mult (m + 2) l * (m.factorial * l.factorial) =
      (2 * l + m) * ((l + m - 1).factorial : ℝ) := by
  have key : ∀ i j : ℕ, ((i + j).choose j : ℝ) * i.factorial * j.factorial =
      (i + j).factorial := fun i j => by
    have := Nat.add_choose_mul_factorial_mul_factorial i j
    exact_mod_cast this
  have h1 := key l (m + 1)
  have e1 : l + (m + 2) - 1 = l + (m + 1) := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  rw [mult, e1, e2]
  match l, h with
  | 0, h =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp [Nat.factorial_succ]
  | 1, h =>
    have e3 : 1 + (m + 1) = m + 1 + 1 := by omega
    rw [e3] at h1 ⊢
    have e4 : 1 + m - 1 = m := by omega
    rw [e4]
    simp [Nat.choose_succ_self_right]
    left
    ring
  | k + 2, h =>
    have h2 := key k (m + 1)
    have e3 : k + 2 + (m + 2) - 3 = k + (m + 1) := by omega
    have e4 : k + 2 + m - 1 = k + (m + 1) := by omega
    have e5 : k + 2 + (m + 1) = k + (m + 1) + 2 := by omega
    rw [e3, e4, ite_eq_left (by omega)]
    rw [e5] at h1 ⊢
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at h1 h2 ⊢
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    refine mul_left_cancel₀ hm ?_
    linear_combination h1 - ((k : ℝ) + 2) * (k + 1) * h2

theorem G6.mult_eq (m : ℕ) : ∀ l : ℕ, (m = 0 → 1 ≤ l) →
    mult (m + 2) l = 2 / m.factorial * G6.qq (l + (m : ℝ) / 2) m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro l hl
    have h := G6.mult_mul_factorial 0 l (by simpa using hl rfl)
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by have := hl rfl; omega⟩
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, zero_add,
      Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, G6.qq, div_one, mul_one] at h ⊢
    have h0 : (((k + 1 : ℕ) : ℝ) * k.factorial) ≠ 0 := by positivity
    exact mul_right_cancel₀ h0 (by linarith)
  | one =>
    intro l _
    have h := G6.mult_mul_factorial 1 l (by omega)
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, Nat.add_sub_cancel, G6.qq,
      div_one] at h ⊢
    have h0 : (l.factorial : ℝ) ≠ 0 := by positivity
    exact mul_right_cancel₀ h0 (by linarith)
  | more m ih _ =>
    intro l _
    have h1 := ih (l + 1) (by omega)
    have h2 := G6.mult_mul_factorial (m + 2) l (by omega)
    have h3 := G6.mult_mul_factorial m (l + 1) (by omega)
    have e1 : l + (m + 2) - 1 = l + m + 1 := by omega
    have e2 : l + 1 + m - 1 = l + m := by omega
    rw [e1] at h2
    rw [e2] at h3
    have hx : (l : ℝ) + ((m + 2 : ℕ) : ℝ) / 2 = ((l + 1 : ℕ) : ℝ) + (m : ℝ) / 2 := by
      push_cast; ring
    rw [hx, G6.qq]
    have hq : G6.qq (((l + 1 : ℕ) : ℝ) + (m : ℝ) / 2) m =
        mult (m + 2) (l + 1) * m.factorial / 2 := by
      rw [h1]; field_simp
    rw [hq]
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hl : (l.factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at h2 h3 ⊢
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have h2' : mult (m + 2 + 2) l = (2 * l + (m + 2)) * ((l + m + 1) * (l + m).factorial) /
        ((m + 1 + 1) * ((m + 1) * m.factorial) * l.factorial) := by
      rw [eq_div_iff (by positivity)]; exact h2
    have h3' : mult (m + 2) (l + 1) = (2 * (l + 1) + m) * (l + m).factorial /
        (m.factorial * ((l + 1) * l.factorial)) := by
      rw [eq_div_iff (by positivity)]; exact h3
    rw [h2', h3']
    field_simp
    ring

/-- `Q_m = x^m - m(m-1)(m-2)/24 · x^{m-2} + O((1+x)^{m-4})`. -/
theorem G6.qq_expand (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
    |G6.qq x m - (x ^ m - (m : ℝ) * (m - 1) * (m - 2) / 24 * x ^ ((m : ℤ) - 2))| ≤
      C * (1 + x) ^ ((m : ℤ) - 4) := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, fun x _ => by simp [G6.qq]⟩
  | one => exact ⟨0, le_rfl, fun x _ => by simp [G6.qq]⟩
  | more m ih _ =>
    obtain ⟨C, hC, h⟩ := ih
    set c : ℝ := (m : ℝ) * (m - 1) * (m - 2) / 24 with hc
    refine ⟨(1 + (m : ℝ) ^ 2) * C + (m : ℝ) ^ 2 / 4 * |c|, by positivity, fun x hx => ?_⟩
    have h1 := h x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hx1 : 1 + x ≠ 0 := by positivity
    have e1 : x ^ (((m + 2 : ℕ) : ℤ) - 2) = x ^ ((m : ℤ) - 2) * x ^ 2 := by
      rw [← zpow_natCast x 2, ← zpow_add₀ hx0]; congr 1; push_cast; ring
    have e2 : (1 + x) ^ (((m + 2 : ℕ) : ℤ) - 4) = (1 + x) ^ ((m : ℤ) - 4) * (1 + x) ^ 2 := by
      rw [← zpow_natCast (1 + x) 2, ← zpow_add₀ hx1]; congr 1; push_cast; ring
    have e3 : (1 + x) ^ ((m : ℤ) - 2) = (1 + x) ^ ((m : ℤ) - 4) * (1 + x) ^ 2 := by
      rw [← zpow_natCast (1 + x) 2, ← zpow_add₀ hx1]; congr 1; push_cast; ring
    have e4 : x ^ m = x ^ ((m : ℤ) - 2) * x ^ 2 := by
      rw [← zpow_natCast x 2, ← zpow_add₀ hx0, ← zpow_natCast x m]; congr 1; push_cast; ring
    set R := G6.qq x m - (x ^ m - c * x ^ ((m : ℤ) - 2)) with hR
    have hq : G6.qq x m = R + (x ^ m - c * x ^ ((m : ℤ) - 2)) := by rw [hR]; ring
    have h5 : |c * x ^ ((m : ℤ) - 2)| ≤ |c| * ((1 + x) ^ ((m : ℤ) - 4) * (1 + x) ^ 2) := by
      rw [abs_mul, ← e3, abs_of_pos (zpow_pos hx _)]
      by_cases h2 : 2 ≤ m
      · exact mul_le_mul_of_nonneg_left
          (zpow_le_zpow_left₀ (by omega) hx.le (by linarith)) (abs_nonneg _)
      · have : c = 0 := by
          interval_cases m <;> simp [hc]
        simp [this]
    have h6 : |x ^ 2 - (m : ℝ) ^ 2 / 4| ≤ (1 + (m : ℝ) ^ 2) * (1 + x) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (m : ℝ), sq_nonneg x, mul_nonneg (sq_nonneg (m : ℝ))
        (by positivity : 0 ≤ 2 * x + x ^ 2)]
    have e5 : G6.qq x (m + 2) - (x ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
        (((m + 2 : ℕ) : ℝ) - 2) / 24 * x ^ (((m + 2 : ℕ) : ℤ) - 2)) =
        (x ^ 2 - (m : ℝ) ^ 2 / 4) * R + (m : ℝ) ^ 2 / 4 * (c * x ^ ((m : ℤ) - 2)) := by
      rw [e1, G6.qq, hq, pow_add, e4, hc]
      push_cast
      ring
    rw [e5, e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 / 4)]
    have h7 := mul_le_mul h6 h1 (abs_nonneg _) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (m : ℝ) ^ 2 / 4)
    linarith

theorem G6.qq_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |G6.qq x m| ≤ C * (1 + x) ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨1, zero_le_one, fun x _ => by simp [G6.qq]⟩
  | one => exact ⟨1, zero_le_one, fun x hx => by simp [G6.qq, abs_of_nonneg hx]⟩
  | more m ih _ =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨(1 + (m : ℝ) ^ 2) * C, by positivity, fun x hx => ?_⟩
    have h6 : |x ^ 2 - (m : ℝ) ^ 2 / 4| ≤ (1 + (m : ℝ) ^ 2) * (1 + x) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (m : ℝ), sq_nonneg x, mul_nonneg (sq_nonneg (m : ℝ))
        (by positivity : 0 ≤ 2 * x + x ^ 2)]
    rw [G6.qq, abs_mul, pow_add]
    have := mul_le_mul h6 (h x hx) (abs_nonneg _) (by positivity)
    linarith

/-! ### The statements -/

/-- S3.  The multiplicities. -/
theorem mult_expand (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, ∀ l : ℕ, (d = 2 → 1 ≤ l) →
    |mult d l - 2 / (d - 2).factorial * (nuu d l ^ (d - 2) -
      mc d * nuu d l ^ ((d : ℤ) - 4))| ≤ C * (1 + nuu d l) ^ ((d : ℤ) - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨C, _, h⟩ := G6.qq_expand m
  refine ⟨2 / m.factorial * C, fun l hl => ?_⟩
  have e0 : nuu (m + 2) l = l + (m : ℝ) / 2 := by rw [nuu]; push_cast; ring
  have hpos : 0 < (l : ℝ) + (m : ℝ) / 2 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have : 1 ≤ l := hl (by omega)
      positivity
    · positivity
  have e1 : ((m + 2 : ℕ) : ℤ) - 4 = (m : ℤ) - 2 := by push_cast; ring
  have e2 : ((m + 2 : ℕ) : ℤ) - 6 = (m : ℤ) - 4 := by push_cast; ring
  have e3 : mc (m + 2) = (m : ℝ) * (m - 1) * (m - 2) / 24 := by rw [mc]; push_cast; ring
  rw [G6.mult_eq m l (fun h0 => hl (by omega)), e0, e1, e2, e3, Nat.add_sub_cancel, ← mul_sub,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / m.factorial),
    mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left (h _ hpos) (by positivity)

theorem mult_two (l : ℕ) (hl : 1 ≤ l) : mult 2 l = 2 := by
  have h := G6.mult_eq 0 l fun _ => hl
  simpa [G6.qq] using h

theorem mult_three (l : ℕ) : mult 3 l = 2 * nuu 3 l := by
  have h := G6.mult_eq 1 l (by omega)
  simp only [G6.qq, Nat.factorial_one, Nat.cast_one, div_one] at h
  rw [nuu, show (3 : ℕ) = 1 + 2 from rfl, h]
  norm_num

theorem mult_le (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, ∀ l : ℕ,
    0 ≤ mult d l ∧ mult d l ≤ C * (1 + (l : ℝ)) ^ (d - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨C, hC, h⟩ := G6.qq_le m
  refine ⟨2 / m.factorial * (C * (1 + (m : ℝ) / 2) ^ m) + 1, fun l => ?_⟩
  rw [Nat.add_sub_cancel]
  by_cases h0 : m = 0 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have : mult (0 + 2) 0 = 1 := by norm_num [mult]
    rw [this]
    refine ⟨zero_le_one, ?_⟩
    simp only [pow_zero, mul_one]
    have : 0 ≤ 2 / ((Nat.factorial 0 : ℕ) : ℝ) * C := by positivity
    linarith
  · have h1 := G6.mult_mul_factorial m l (by omega)
    constructor
    · have h2 : 0 ≤ mult (m + 2) l * (m.factorial * l.factorial) := by rw [h1]; positivity
      exact nonneg_of_mul_nonneg_left h2 (by positivity)
    · rw [G6.mult_eq m l (by omega)]
      have hx : 0 ≤ (l : ℝ) + (m : ℝ) / 2 := by positivity
      have h3 := (le_abs_self _).trans (h _ hx)
      have h4 : (1 + ((l : ℝ) + (m : ℝ) / 2)) ^ m ≤ ((1 + (m : ℝ) / 2) * (1 + (l : ℝ))) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) l)]
      rw [mul_pow] at h4
      have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hC))
        (by positivity : (0 : ℝ) ≤ 2 / m.factorial)
      have h6 : (0 : ℝ) ≤ (1 + (l : ℝ)) ^ m := by positivity
      linarith

end NextOrder.Fourth.Gauss
