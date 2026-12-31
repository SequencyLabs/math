import Results.Exchange.Defs

/-! Elementary facts on the functions of the channels (part of package B14). -/

set_option autoImplicit false

noncomputable section

open D69N

namespace Results.Exchange
namespace Chan

/-- The step `σ` is between `0` and `1`. -/
theorem sig_mem (t : ℝ) : 0 ≤ sig t ∧ sig t ≤ 1 := by
  unfold sig
  split_ifs with h0 h1
  · exact ⟨le_refl _, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl _⟩
  · push Not at h0 h1
    refine ⟨mul_nonneg (by positivity) (by nlinarith [sq_nonneg (t - 5 / 4)]), ?_⟩
    have h : 1 - t ^ 3 * (10 - 15 * t + 6 * t ^ 2) = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by
      ring
    have : 0 ≤ (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) :=
      mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
    linarith

/-- The step `σ` vanishes for `t ≤ 0`. -/
theorem sig_of_nonpos {t : ℝ} (h : t ≤ 0) : sig t = 0 := by unfold sig; rw [ite_eq_left h]

/-- The cusp function is between `0` and `1/2`. -/
theorem cusp_mem {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cusp t ∧ cusp t ≤ 1 / 2 := by
  unfold cusp
  split_ifs with h
  · constructor
    · have h1 : 0 ≤ t * (1 - t ^ 2) := mul_nonneg ht (by nlinarith)
      nlinarith [pow_nonneg ht 4]
    · have : 0 ≤ (1 - t) ^ 3 * (1 + t) := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
      nlinarith
  · exact ⟨by norm_num, le_refl _⟩

/-- `0 ≤ ξ` when the nuclei are at distance `a`. -/
theorem xij_nonneg {ci cj y : E3} {a : ℝ} (h : ‖ci - cj‖ = a) : 0 ≤ xij ci cj a y := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub y cj ci
  rw [norm_sub_rev cj ci] at h1
  unfold xij; linarith

/-- The excess is not negative. -/
theorem exc_nonneg {ci cj y : E3} {a : ℝ} (h : ‖ci - cj‖ = a) : 0 ≤ exc ci cj a y := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub ci y cj
  rw [norm_sub_rev ci y] at h1
  unfold exc; linarith

/-- Smoothing the position does not decrease `ξ`. -/
theorem xij_le_star (ci cj y : E3) (a : ℝ) : xij ci cj a y ≤ xij ci cj a (star a ci y) := by
  set s := sig (‖y - ci‖ / R0 a - 1) with hs
  obtain ⟨s0, s1⟩ := sig_mem (‖y - ci‖ / R0 a - 1)
  rw [← hs] at s0 s1
  have hz : star a ci y = ci + s • (y - ci) := rfl
  have h1 : ‖star a ci y - ci‖ = s * ‖y - ci‖ := by
    rw [hz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s0]
  have h2 : ‖y - star a ci y‖ = (1 - s) * ‖y - ci‖ := by
    have : y - star a ci y = (1 - s) • (y - ci) := by rw [hz]; module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
  have h3 := norm_sub_le_norm_sub_add_norm_sub y (star a ci y) cj
  unfold xij
  rw [h1]
  linarith

/-- `1 ≤ P(t)` for `t ≥ 0`. -/
theorem one_le_Pch {n : ℕ} {a t : ℝ} (ht : 0 ≤ t) : 1 ≤ Pch n a t := by
  have : 0 ≤ t / (1 + t / a ^ 2) / (20000 * n) := by positivity
  unfold Pch; linarith

/-- `0 ≤ log P(t)` for `t ≥ 0`. -/
theorem logP_nonneg {n : ℕ} {a t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.log (Pch n a t) :=
  Real.log_nonneg (one_le_Pch ht)

/-- `P ≤ a²` uniformly in `t`. -/
theorem logP_le_two {n : ℕ} {a t : ℝ} (hn : 1 ≤ n) (ha : 2 ≤ a) (ht : 0 ≤ t) :
    Real.log (Pch n a t) ≤ 2 * Real.log a := by
  have ha0 : 0 < a := by linarith
  have h1 : t / (1 + t / a ^ 2) ≤ a ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : a ^ 2 * (1 + t / a ^ 2) = a ^ 2 + t := by field_simp
    rw [this]; nlinarith
  have h2 : t / (1 + t / a ^ 2) / (20000 * n) ≤ a ^ 2 / 2 := by
    apply div_le_div₀ (sq_nonneg _) h1 two_pos
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : Pch n a t ≤ a ^ 2 := by unfold Pch; nlinarith
  have h4 := Real.log_le_log (lt_of_lt_of_le one_pos (one_le_Pch ht)) h3
  rw [Real.log_pow] at h4
  exact_mod_cast h4

/-- `P ≤ a` for `t ≤ 4a`. -/
theorem logP_le_one {n : ℕ} {a t : ℝ} (hn : 1 ≤ n) (ha : 2 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 4 * a) :
    Real.log (Pch n a t) ≤ Real.log a := by
  have h1 : t / (1 + t / a ^ 2) ≤ t := div_le_self ht (le_add_of_nonneg_right (by positivity))
  have h2 : t / (1 + t / a ^ 2) / (20000 * n) ≤ a / 2 := by
    have h4 : (2 : ℝ) * 4 ≤ 20000 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h5 : t / (1 + t / a ^ 2) / (20000 * n) ≤ 4 * a / (2 * 4) :=
      div_le_div₀ (by linarith) (h1.trans ht') (by norm_num) h4
    linarith
  have h3 : Pch n a t ≤ a := by unfold Pch; linarith
  exact Real.log_le_log (lt_of_lt_of_le one_pos (one_le_Pch ht)) h3

/-- `ℓ ≥ 0`. -/
theorem ell_nonneg {a ξ : ℝ} (hm : 0 ≤ mm a) (hξ : 0 ≤ ξ) : 0 ≤ ell a ξ := by
  unfold ell
  have : 0 ≤ 8 * mm a / (1 + ξ) := by positivity
  exact Real.log_nonneg (by linarith)

/-- `ℓ ≤ log (1 + 8m)`. -/
theorem ell_le {a ξ : ℝ} (hm : 0 ≤ mm a) (hξ : 0 ≤ ξ) : ell a ξ ≤ Real.log (1 + 8 * mm a) := by
  unfold ell
  have h1 : 8 * mm a / (1 + ξ) ≤ 8 * mm a := div_le_self (by positivity) (by linarith)
  have h0 : 0 ≤ 8 * mm a / (1 + ξ) := by positivity
  exact Real.log_le_log (by linarith) (by linarith)

/-- The exponent `m = a^(1/25)` is not negative. -/
theorem mm_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ mm a := Real.rpow_nonneg ha _

end Chan
end Results.Exchange
