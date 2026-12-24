/-
Second order expansion of a power with a cubic remainder.
-/
module

public import Determinant.Rounding.Reduce.Scalar

/-!
# The cubic remainder

The quantity `((m + s μ)² + 48 p(s) p'(s) / V(s)) ^ r` is bounded by its second order Taylor
polynomial in `s` plus `c s³ w ^ r`, where `c` depends on `r` only and `w` is the scale of the data
(`pow_curve_le`).  Summation over the pairs and both signs of `s` gives `sum_curve_le`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant.Rounding

/-- Multiplication of a quantity of size `w ^ r` by one of size `w`. -/
theorem abs_mul_scale {w x y b c : ℝ} {r : ℕ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hx : |x| ≤ b * w ^ r)
    (hy : |y| ≤ c * w) : |x * y| ≤ b * c * w ^ (r + 1) := by
  rw [abs_mul]
  calc |x| * |y| ≤ (b * w ^ r) * (c * w) :=
        mul_le_mul hx hy (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Coefficients of the second order expansion of a power have the size `w ^ r`. -/
theorem abs_coeff_le {B w a d e : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) (ha : |a| ≤ B * w)
    (hd : |d| ≤ B * w) (he : |e| ≤ B * w) (r : ℕ) :
    |a ^ r| ≤ B ^ r * w ^ r ∧ |r * a ^ (r - 1) * d| ≤ r * B ^ r * w ^ r ∧
      |r * a ^ (r - 1) * e + r.choose 2 * a ^ (r - 2) * d ^ 2| ≤
        (r * B ^ r + r.choose 2 * B ^ r) * w ^ r := by
  have hp : ∀ j : ℕ, |a| ^ j ≤ (B * w) ^ j := fun j => pow_le_pow_left₀ (abs_nonneg _) ha j
  have h1 : ∀ z : ℝ, |z| ≤ B * w → |r * a ^ (r - 1) * z| ≤ r * B ^ r * w ^ r := by
    intro z hz
    rcases r with _ | r
    · simp
    · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.add_sub_cancel]
      calc ((r + 1 : ℕ) : ℝ) * |a| ^ r * |z| ≤ ((r + 1 : ℕ) : ℝ) * (B * w) ^ r * (B * w) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hp r) (Nat.cast_nonneg _)) hz (abs_nonneg _)
              (by positivity)
        _ = _ := by rw [mul_pow]; ring
  have h2 : |r.choose 2 * a ^ (r - 2) * d ^ 2| ≤ r.choose 2 * B ^ r * w ^ r := by
    rcases r with _ | _ | r
    · simp
    · simp
    · rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, show r + 1 + 1 - 2 = r from rfl]
      calc ((r + 2).choose 2 : ℝ) * |a| ^ r * |d| ^ 2 ≤
          ((r + 2).choose 2 : ℝ) * (B * w) ^ r * (B * w) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hp r) (Nat.cast_nonneg _))
              (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow, mul_pow]; ring
  refine ⟨?_, h1 d hd, ?_⟩
  · rw [abs_pow, ← mul_pow]; exact hp r
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h1 e he) h2)

/-- **Expansion of a power to second order**, with a cubic remainder. -/
theorem pow_remainder {B : ℝ} (hB : 0 ≤ B) (r : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ w a d e f s : ℝ, 0 ≤ w → |a| ≤ B * w → |d| ≤ B * w → |e| ≤ B * w → |f| ≤ B * w →
      0 ≤ s → s ≤ 1 →
      ∃ ρ : ℝ, |ρ| ≤ c * w ^ r ∧ (a + s * d + s ^ 2 * e + s ^ 3 * f) ^ r =
        a ^ r + s * (r * a ^ (r - 1) * d) +
          s ^ 2 * (r * a ^ (r - 1) * e + r.choose 2 * a ^ (r - 2) * d ^ 2) + s ^ 3 * ρ := by
  induction r with
  | zero => exact ⟨0, le_rfl, fun w a d e f s _ _ _ _ _ _ _ => ⟨0, by simp, by simp⟩⟩
  | succ r ih =>
    obtain ⟨c, hc, ih⟩ := ih
    set b0 := B ^ r
    set b1 := (r : ℝ) * B ^ r
    set b2 := (r : ℝ) * B ^ r + (r.choose 2 : ℝ) * B ^ r
    have hb0 : 0 ≤ b0 := by positivity
    have hb1 : 0 ≤ b1 := by positivity
    have hb2 : 0 ≤ b2 := by positivity
    refine ⟨c * (4 * B) + (b0 * B + b1 * B + b2 * B) + (b1 * B + b2 * B) + b2 * B,
      by positivity, ?_⟩
    intro w a d e f s hw ha hd he hf hs hs1
    obtain ⟨ρ, hρ, hE⟩ := ih w a d e f s hw ha hd he hf hs hs1
    obtain ⟨h0, h1, h2⟩ := abs_coeff_le hB hw ha hd he r
    have ident : (a + s * d + s ^ 2 * e + s ^ 3 * f) ^ (r + 1) =
        a ^ (r + 1) + s * ((r + 1 : ℕ) * a ^ r * d) +
          s ^ 2 * ((r + 1 : ℕ) * a ^ r * e + (r + 1).choose 2 * a ^ (r - 1) * d ^ 2) + s ^ 3 *
          (ρ * (a + s * d + s ^ 2 * e + s ^ 3 * f) +
            (a ^ r * f + (r * a ^ (r - 1) * d) * e +
              (r * a ^ (r - 1) * e + r.choose 2 * a ^ (r - 2) * d ^ 2) * d) +
            s * ((r * a ^ (r - 1) * d) * f +
              (r * a ^ (r - 1) * e + r.choose 2 * a ^ (r - 2) * d ^ 2) * e) +
            s ^ 2 * ((r * a ^ (r - 1) * e + r.choose 2 * a ^ (r - 2) * d ^ 2) * f)) := by
      have k1 : (r : ℝ) * a ^ (r - 1) * a = r * a ^ r := by
        rcases r with _ | r
        · simp
        · rw [Nat.add_sub_cancel]; ring
      have k2 : (r.choose 2 : ℝ) * a ^ (r - 2) * a = r.choose 2 * a ^ (r - 1) := by
        rcases r with _ | _ | r
        · simp
        · simp
        · rw [show r + 1 + 1 - 2 = r from rfl, show r + 1 + 1 - 1 = r + 1 from rfl]; ring
      have k3 : ((r + 1).choose 2 : ℝ) = r + r.choose 2 := by
        rw [Nat.choose_succ_succ' r 1, Nat.choose_one_right]; push_cast; ring
      rw [pow_succ, hE, k3]
      push_cast
      linear_combination (s * d + s ^ 2 * e) * k1 + s ^ 2 * d ^ 2 * k2
    refine ⟨_, ?_, by rw [Nat.add_sub_cancel, show r + 1 - 2 = r - 1 by omega]; exact ident⟩
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs1
    have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs hs1
    have small : ∀ t z b : ℝ, 0 ≤ t → t ≤ 1 → |z| ≤ b → |t * z| ≤ b := by
      intro t z b ht ht1 hz
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans hz
    have hsum : |a + s * d + s ^ 2 * e + s ^ 3 * f| ≤ 4 * B * w := by
      have g1 := small s d _ hs hs1 hd
      have g2 := small (s ^ 2) e _ (by positivity) hs2 he
      have g3 := small (s ^ 3) f _ (by positivity) hs3 hf
      have := abs_add_le (a + s * d + s ^ 2 * e) (s ^ 3 * f)
      have := abs_add_le (a + s * d) (s ^ 2 * e)
      have := abs_add_le a (s * d)
      linarith
    have t1 := abs_mul_scale hw hc hρ hsum
    have t2 := abs_mul_scale hw hb0 h0 hf
    have t3 := abs_mul_scale hw hb1 h1 he
    have t4 := abs_mul_scale hw hb2 h2 hd
    have t5 := abs_mul_scale hw hb1 h1 hf
    have t6 := abs_mul_scale hw hb2 h2 he
    have t7 := abs_mul_scale hw hb2 h2 hf
    have t56 := small s _ _ hs hs1 ((abs_add_le _ _).trans (add_le_add t5 t6))
    have t77 := small (s ^ 2) _ _ (by positivity) hs2 t7
    have t24 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t2 t3)) t4)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add t1 t24)) t56)) t77).trans (le_of_eq ?_))
    ring

/-- The value of the test along a direction. -/
def curve (V m p p' mu al al' be be' tau s : ℝ) : ℝ :=
  (m + s * mu) ^ 2 + 48 * ((p + s * al - s ^ 2 * be) * (p' + s * al' - s ^ 2 * be')) /
    (V - s ^ 2 * tau)

/-- The value of the test along a direction is at most a cubic polynomial. -/
theorem curve_le {V m p p' mu al al' be be' tau s e e' : ℝ} (hV : 48 ≤ V) (he : 0 ≤ e)
    (he' : 0 ≤ e') (hp : |p| ≤ e) (hal : |al| ≤ e) (hbe : |be| ≤ e) (hp' : |p'| ≤ e')
    (hal' : |al'| ≤ e') (hbe' : |be'| ≤ e') (ht : 0 ≤ tau) (ht1 : tau ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    curve V m p p' mu al al' be be' tau s ≤ (m ^ 2 + 48 * (p * p') / V) +
      s * dOne V m p p' mu al al' + s ^ 2 * dTwo V p p' mu al al' be be' tau +
      s ^ 3 * (480 * (e * e')) := by
  have hV0 : 0 < V := by linarith
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs1
  have hst : s ^ 2 * tau ≤ 1 := by
    calc s ^ 2 * tau ≤ 1 * 1 := mul_le_mul hs2 ht1 ht zero_le_one
      _ = 1 := one_mul 1
  have hW : 47 ≤ V - s ^ 2 * tau := by linarith
  have hW0 : 0 < V - s ^ 2 * tau := by linarith
  have hw : 0 ≤ e * e' := mul_nonneg he he'
  have bd : ∀ x y : ℝ, |x| ≤ e → |y| ≤ e' → |x * y| ≤ e * e' := by
    intro x y hx hy
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) he
  have b1 := abs_le.mp (bd p p' hp hp')
  have b2 := abs_le.mp (bd p al' hp hal')
  have b3 := abs_le.mp (bd al p' hal hp')
  have b4 := abs_le.mp (bd al al' hal hal')
  have b5 := abs_le.mp (bd p be' hp hbe')
  have b6 := abs_le.mp (bd be p' hbe hp')
  have b7 := abs_le.mp (bd al be' hal hbe')
  have b8 := abs_le.mp (bd be al' hbe hal')
  have b9 := abs_le.mp (bd be be' hbe hbe')
  -- the quotient is bounded by a polynomial
  have key : (p + s * al - s ^ 2 * be) * (p' + s * al' - s ^ 2 * be') / (V - s ^ 2 * tau) ≤
      p * p' / V + s * ((p * al' + al * p') / V) +
        s ^ 2 * ((al * al' - p * be' - be * p') / V + p * p' * tau / V / V) +
        s ^ 3 * (10 * (e * e')) := by
    rw [div_le_iff₀ hW0]
    obtain ⟨i, hi⟩ : ∃ i : ℝ, i = V⁻¹ := ⟨_, rfl⟩
    have hVi : V * i = 1 := by rw [hi]; exact mul_inv_cancel₀ hV0.ne'
    have hi0 : 0 ≤ i := by rw [hi]; positivity
    have hi1 : i ≤ 1 := by rw [hi]; exact inv_le_one_of_one_le₀ (by linarith)
    simp only [div_eq_mul_inv, ← hi]
    set n1 := p * al' + al * p' with hn1
    set n2 := al * al' - p * be' - be * p' with hn2
    set g := p * p' with hg
    set w := e * e'
    have hN : (p + s * al - s ^ 2 * be) * (p' + s * al' - s ^ 2 * be') =
        g + s * n1 + s ^ 2 * n2 + s ^ 3 * (-(al * be' + be * al') + s * (be * be')) := by
      rw [hn1, hn2, hg]; ring
    have hR : (g * i + s * (n1 * i) + s ^ 2 * (n2 * i + g * tau * i * i) + s ^ 3 * (10 * w)) *
        (V - s ^ 2 * tau) = g + s * n1 + s ^ 2 * n2 + s ^ 3 * (10 * w * (V - s ^ 2 * tau) -
          tau * i * (n1 + s * n2 + s * (g * tau * i))) := by
      linear_combination (g + s * n1 + s ^ 2 * n2 + s ^ 2 * (g * tau * i)) * hVi
    rw [hN, hR]
    have hti0 : 0 ≤ tau * i := mul_nonneg ht hi0
    have hti1 : tau * i ≤ 1 := by
      calc tau * i ≤ 1 * 1 := mul_le_mul ht1 hi1 hi0 zero_le_one
        _ = 1 := one_mul 1
    have shr : ∀ t z b : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ b → z ≤ b → t * z ≤ b := by
      intro t z b h0 h1 hb hz
      calc t * z ≤ t * b := mul_le_mul_of_nonneg_left hz h0
        _ ≤ 1 * b := mul_le_mul_of_nonneg_right h1 hb
        _ = b := one_mul b
    have c1 : s * (be * be') ≤ w := shr _ _ _ hs hs1 hw b9.2
    have c2 : s * n2 ≤ 3 * w := shr _ _ _ hs hs1 (by positivity) (by linarith)
    have c3 : g * tau * i ≤ w := by
      have := shr (tau * i) g w hti0 hti1 hw b1.2
      linarith
    have c4 : s * (g * tau * i) ≤ w := shr _ _ _ hs hs1 hw c3
    have c5 : tau * i * (n1 + s * n2 + s * (g * tau * i)) ≤ 6 * w :=
      shr _ _ _ hti0 hti1 (by positivity) (by linarith)
    have c6 : 47 * (10 * w) ≤ 10 * w * (V - s ^ 2 * tau) := by
      have := mul_le_mul_of_nonneg_left hW (show 0 ≤ 10 * w by positivity)
      linarith
    have c7 : -(al * be' + be * al') + s * (be * be') ≤ 10 * w * (V - s ^ 2 * tau) -
        tau * i * (n1 + s * n2 + s * (g * tau * i)) := by linarith
    have := mul_le_mul_of_nonneg_left c7 (pow_nonneg hs 3)
    linarith
  have h48 := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 48 by norm_num)
  have e1 : curve V m p p' mu al al' be be' tau s = (m + s * mu) ^ 2 + 48 *
      ((p + s * al - s ^ 2 * be) * (p' + s * al' - s ^ 2 * be') / (V - s ^ 2 * tau)) := by
    rw [curve]; ring
  rw [e1, dOne, dTwo]
  refine (add_le_add_right h48 _).trans (le_of_eq ?_)
  ring

/-- **Second order upper bound for the power of the test along a direction.** -/
theorem pow_curve_le (r : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ V m p p' mu al al' be be' tau s e e' : ℝ, 48 ≤ V → 0 ≤ e → 0 ≤ e' →
      m ^ 2 ≤ 4 * (e * e') → mu ^ 2 ≤ e * e' →
      |p| ≤ e → |al| ≤ e → |be| ≤ e → |p'| ≤ e' → |al'| ≤ e' → |be'| ≤ e' →
      0 ≤ tau → tau ≤ 1 → 0 ≤ s → s ≤ 1 →
      0 ≤ curve V m p p' mu al al' be be' tau s →
      curve V m p p' mu al al' be be' tau s ^ r ≤
        (m ^ 2 + 48 * (p * p') / V) ^ r +
        s * (r * (m ^ 2 + 48 * (p * p') / V) ^ (r - 1) * dOne V m p p' mu al al') +
        s ^ 2 * (r * (m ^ 2 + 48 * (p * p') / V) ^ (r - 1) * dTwo V p p' mu al al' be be' tau +
          r.choose 2 * (m ^ 2 + 48 * (p * p') / V) ^ (r - 2) * dOne V m p p' mu al al' ^ 2) +
        s ^ 3 * (c * (e * e') ^ r) := by
  obtain ⟨c, hc, h⟩ := pow_remainder (show (0 : ℝ) ≤ 480 by norm_num) r
  refine ⟨c, hc, ?_⟩
  intro V m p p' mu al al' be be' tau s e e' hV he he' hm hmu hp hal hbe hp' hal' hbe' ht ht1
    hs hs1 h0
  have hw : 0 ≤ e * e' := mul_nonneg he he'
  have hV0 : 0 < V := by linarith
  have hA : 0 ≤ 48 / V := by positivity
  have hA1 : 48 / V ≤ 1 := by rw [div_le_one hV0]; exact hV
  have bd : ∀ x y : ℝ, |x| ≤ e → |y| ≤ e' → |x * y| ≤ e * e' := by
    intro x y hx hy
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) he
  have small : ∀ t z b : ℝ, 0 ≤ t → t ≤ 1 → |z| ≤ b → |t * z| ≤ b := by
    intro t z b ht ht1 hz
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans hz
  have b1 := bd p p' hp hp'
  have hq : |m ^ 2 + 48 * (p * p') / V| ≤ 480 * (e * e') := by
    have h1 := small (48 / V) (p * p') _ hA hA1 b1
    have h2 : 48 * (p * p') / V = 48 / V * (p * p') := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg m)]
    linarith
  have hd1 : |dOne V m p p' mu al al'| ≤ 480 * (e * e') := by
    have h1 : |p * al' + al * p'| ≤ 2 * (e * e') :=
      (abs_add_le _ _).trans (by linarith [bd p al' hp hal', bd al p' hal hp'])
    have h2 := small (48 / V) _ _ hA hA1 h1
    have h3 : |2 * m * mu| ≤ 5 * (e * e') := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (m + mu)]
      · nlinarith [sq_nonneg (m - mu)]
    rw [dOne]
    exact (abs_add_le _ _).trans (by linarith)
  have hd2 : |dTwo V p p' mu al al' be be' tau| ≤ 480 * (e * e') := by
    have h1 : |al * al' - p * be' - be * p'| ≤ 3 * (e * e') := by
      have g1 := abs_sub (al * al' - p * be') (be * p')
      have g2 := abs_sub (al * al') (p * be')
      linarith [bd al al' hal hal', bd p be' hp hbe', bd be p' hbe hp']
    have h2 := small (48 / V) _ _ hA hA1 h1
    have h3 : |48 / V * (p * p') * tau / V| ≤ e * e' := by
      have g1 := small (48 / V) _ _ hA hA1 b1
      have g2 := small tau _ _ ht ht1 g1
      have g3 := small V⁻¹ _ _ (by positivity) (inv_le_one_of_one_le₀ (by linarith)) g2
      have g4 : 48 / V * (p * p') * tau / V = V⁻¹ * (tau * (48 / V * (p * p'))) := by ring
      rw [g4]; exact g3
    have h4 : |mu ^ 2| ≤ e * e' := by rw [abs_of_nonneg (sq_nonneg _)]; exact hmu
    rw [dTwo]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (mu ^ 2) (48 / V * (al * al' - p * be' - be * p'))
    linarith
  have hf : |480 * (e * e')| ≤ 480 * (e * e') := by rw [abs_of_nonneg (by positivity)]
  obtain ⟨ρ, hρ, hE⟩ := h (e * e') _ _ _ _ s hw hq hd1 hd2 hf hs hs1
  have h1 := pow_le_pow_left₀ h0 (curve_le (m := m) (mu := mu) hV he he' hp hal hbe hp' hal' hbe'
    ht ht1 hs hs1) r
  refine h1.trans (hE.le.trans ?_)
  have := mul_le_mul_of_nonneg_left ((le_abs_self ρ).trans hρ) (pow_nonneg hs 3)
  linarith

end Determinant.Rounding
