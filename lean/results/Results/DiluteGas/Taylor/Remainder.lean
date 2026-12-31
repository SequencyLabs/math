import Results.DiluteGas.Defs

/-! Bounds for the Taylor remainder `pairRem` of `1/|v+z|` (package C8). -/

set_option autoImplicit false

open D69N (E3)

noncomputable section

namespace Results.DiluteGas

/-- The remainder in one variable `r = |v+z|/|v|`. -/
theorem inv_sub_quadratic_eq {r : ℝ} (hr : r ≠ 0) :
    1 / r - (1 - (r ^ 2 - 1) / 2 + 3 * (r ^ 2 - 1) ^ 2 / 8)
      = -((r - 1) ^ 3 * ((3 * r ^ 2 + 9 * r + 8) / (8 * r))) := by
  field_simp
  ring

/-- Bound for the one-variable remainder on `[1/2, 3/2]`. -/
theorem abs_inv_sub_quadratic_le {r s : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 3 / 2) (h : |r - 1| ≤ s) :
    |1 / r - (1 - (r ^ 2 - 1) / 2 + 3 * (r ^ 2 - 1) ^ 2 / 8)| ≤ 4 * s ^ 3 := by
  have hr : 0 < r := by linarith
  have hq0 : 0 ≤ (3 * r ^ 2 + 9 * r + 8) / (8 * r) := by positivity
  have hq : (3 * r ^ 2 + 9 * r + 8) / (8 * r) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  rw [inv_sub_quadratic_eq hr.ne', abs_neg, abs_mul, abs_pow, abs_of_nonneg hq0, mul_comm]
  exact mul_le_mul hq (pow_le_pow_left₀ (abs_nonneg _) h 3) (by positivity) (by norm_num)

/-- The quadratic Taylor polynomial of `1/|v+z|` with `a = |v|`, `b = |z|`, `c = v·z`. -/
theorem taylorPoly_eq {a b c : ℝ} (ha : a ≠ 0) :
    1 / a - c / a ^ 3 + (3 * c ^ 2 / a ^ 5 - b ^ 2 / a ^ 3) / 2
      = (1 / a) * (1 - c / a ^ 2 + (3 * (c / a ^ 2) ^ 2 - (b / a) ^ 2) / 2) := by
  field_simp

/-- The remainder is at most `6 |z|³ / |v|⁴` if `|z| ≤ |v|/2`, in scalar form. -/
theorem abs_scalarRem_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : |c| ≤ a * b)
    (hd : d ^ 2 = a ^ 2 + 2 * c + b ^ 2) (hda : |d - a| ≤ b) (hba : b ≤ a / 2) :
    |1 / d - (1 / a - c / a ^ 3 + (3 * c ^ 2 / a ^ 5 - b ^ 2 / a ^ 3) / 2)|
      ≤ 6 * b ^ 3 / a ^ 4 := by
  obtain ⟨hda1, hda2⟩ := abs_le.1 hda
  set s := b / a with hs
  set r := d / a with hr
  set w := c / a ^ 2 with hw
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ≤ 1 / 2 := by rw [hs, div_le_iff₀ ha]; linarith
  have hr1 : 1 / 2 ≤ r := by rw [hr, le_div_iff₀ ha]; linarith
  have hr2 : r ≤ 3 / 2 := by rw [hr, div_le_iff₀ ha]; linarith
  have hrs : |r - 1| ≤ s := by
    have e : r - 1 = (d - a) / a := by rw [hr]; field_simp
    rw [e, abs_div, abs_of_pos ha, hs]
    exact div_le_div_of_nonneg_right hda ha.le
  have hws : |w| ≤ s := by
    rw [hw, abs_div, abs_of_pos (pow_pos ha 2), hs, div_le_div_iff₀ (pow_pos ha 2) ha]
    nlinarith [mul_le_mul_of_nonneg_right hc ha.le]
  have ht : r ^ 2 - 1 = 2 * w + s ^ 2 := by
    rw [hr, hw, hs, div_pow, hd]; field_simp; ring
  have h1d : 1 / d = (1 / a) * (1 / r) := by
    rw [hr]; field_simp
  have key : 1 / r - (1 - w + (3 * w ^ 2 - s ^ 2) / 2)
      = (1 / r - (1 - (r ^ 2 - 1) / 2 + 3 * (r ^ 2 - 1) ^ 2 / 8))
        + (3 / 2 * w * s ^ 2 + 3 / 8 * s ^ 4) := by
    rw [ht]; ring
  have hx : |3 / 2 * w * s ^ 2 + 3 / 8 * s ^ 4| ≤ 2 * s ^ 3 := by
    have h1 : |w * s ^ 2| ≤ s ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s), pow_succ' s 2]
      exact mul_le_mul_of_nonneg_right hws (sq_nonneg s)
    have h2 : s ^ 4 ≤ s ^ 3 * (1 / 2) := by
      rw [pow_succ s 3]
      exact mul_le_mul_of_nonneg_left hs2 (pow_nonneg hs0 3)
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    have h5 := pow_nonneg hs0 4
    have h6 := pow_nonneg hs0 3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : |1 / r - (1 - w + (3 * w ^ 2 - s ^ 2) / 2)| ≤ 6 * s ^ 3 := by
    rw [key]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_inv_sub_quadratic_le hr1 hr2 hrs]
  rw [taylorPoly_eq ha.ne', h1d, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.2 ha)]
  refine (mul_le_mul_of_nonneg_left h6 (one_div_pos.2 ha).le).trans_eq ?_
  rw [hs]; field_simp

/-- The quadratic Taylor polynomial is at most `14 |z|³ / |v|⁴` if `|z| > |v|/2`, scalar form. -/
theorem abs_taylorPoly_le {a b c : ℝ} (ha : 0 < a) (hc : |c| ≤ a * b)
    (hba : a / 2 < b) :
    |1 / a - c / a ^ 3 + (3 * c ^ 2 / a ^ 5 - b ^ 2 / a ^ 3) / 2| ≤ 14 * b ^ 3 / a ^ 4 := by
  rw [taylorPoly_eq ha.ne', abs_mul, abs_of_pos (one_div_pos.2 ha)]
  set s := b / a with hs
  set w := c / a ^ 2 with hw
  have hs2 : 1 / 2 ≤ s := by rw [hs, le_div_iff₀ ha]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hws : |w| ≤ s := by
    rw [hw, abs_div, abs_of_pos (pow_pos ha 2), hs, div_le_div_iff₀ (pow_pos ha 2) ha]
    nlinarith [mul_le_mul_of_nonneg_right hc ha.le]
  have h : |1 - w + (3 * w ^ 2 - s ^ 2) / 2| ≤ 14 * s ^ 3 := by
    have h1 : 1 ≤ 8 * s ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hs2 3
      linarith
    have h2 : s ≤ 4 * s ^ 3 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hs2 2) hs0
      rw [← pow_succ'] at this
      linarith
    have h3 : s ^ 2 ≤ 2 * s ^ 3 := by
      have := mul_le_mul_of_nonneg_left hs2 (sq_nonneg s)
      rw [← pow_succ] at this
      linarith
    have h4 : w ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hws 2
    obtain ⟨h5, h6⟩ := abs_le.1 hws
    exact abs_le.2 ⟨by nlinarith [sq_nonneg w], by linarith⟩
  refine (mul_le_mul_of_nonneg_left h (one_div_pos.2 ha).le).trans_eq ?_
  rw [hs]; field_simp

/-- Near part of the pair remainder, with the better constant `6`. -/
theorem abs_pairRem_le_six {v z : E3} (hv : v ≠ 0) (h : ‖z‖ ≤ ‖v‖ / 2) :
    |pairRem v z| ≤ 6 * ‖z‖ ^ 3 / ‖v‖ ^ 4 := by
  have hda : |‖v + z‖ - ‖v‖| ≤ ‖z‖ := by
    have := abs_norm_sub_norm_le (v + z) v
    rwa [add_sub_cancel_left] at this
  exact abs_scalarRem_le (norm_pos_iff.2 hv) (norm_nonneg z) (abs_real_inner_le_norm v z)
    (norm_add_sq_real v z) hda h

/-- Far part of the pair remainder. -/
theorem abs_pairRem_le_far {v z : E3} (hv : v ≠ 0) (h : ‖v‖ / 2 < ‖z‖) :
    |pairRem v z| ≤ 1 / ‖v + z‖ + 14 * ‖z‖ ^ 3 / ‖v‖ ^ 4 := by
  unfold pairRem
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_of_nonneg (by positivity)).le
  · exact abs_taylorPoly_le (norm_pos_iff.2 hv) (abs_real_inner_le_norm v z) h

end Results.DiluteGas
