import Results.DiluteGas.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Sums of inverse powers over separated points, with a crude constant.  Own copy of the part of
package C9 that the Gaussian states need, so that they have no open input. -/

set_option autoImplicit false

open MeasureTheory
open D69N (E3 Pos)

noncomputable section

namespace Results.DiluteGas.Gauss

variable {N : ℕ} {a : ℝ} {x : Pos N}

/-- Number of separated points within distance `R` of a point, by comparison of volumes. -/
theorem card_le_of_separated (ha : 0 < a) (hx : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖)
    (s : Finset (Fin N)) (c : E3) {R : ℝ} (hR : 0 ≤ R) (hs : ∀ j ∈ s, ‖x j - c‖ ≤ R) :
    (s.card : ℝ) * (a / 2) ^ 3 ≤ (R + a / 2) ^ 3 := by
  have hr : 0 < a / 2 := by positivity
  have hdisj : (s : Set (Fin N)).PairwiseDisjoint fun j => Metric.ball (x j) (a / 2) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, add_halves]
    exact hx i j hij
  have hsub : (⋃ j ∈ s, Metric.ball (x j) (a / 2)) ⊆ Metric.ball c (R + a / 2) := by
    refine Set.iUnion₂_subset fun j hj => Metric.ball_subset_ball' ?_
    rw [dist_eq_norm]
    linarith [hs j hj]
  have h := measure_mono (μ := volume) hsub
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  rw [measure_biUnion_finset hdisj fun _ _ => Metric.isOpen_ball.measurableSet] at h
  simp only [Measure.addHaar_ball_of_pos volume _ hr] at h
  rw [Measure.addHaar_ball_of_pos volume c (by positivity : 0 < R + a / 2), Finset.sum_const,
    nsmul_eq_mul, hfin, ← mul_assoc] at h
  have h' := (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos volume (0 : E3) one_pos).ne'
    measure_ball_lt_top.ne).1 h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'

/-- Fourth inverse powers, by dyadic shells. -/
theorem sum_inv_four_le (ha : 0 < a) (hx : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖) (i : Fin N) :
    ∑ j with j ≠ i, (‖x i - x j‖ ^ 4)⁻¹ ≤ 250 * (a ^ 4)⁻¹ := by
  set s : Finset (Fin N) := {j | j ≠ i} with hs
  set n : Fin N → ℕ := fun j => Nat.log 2 ⌊‖x i - x j‖ / a⌋₊ with hn
  have hbounds : ∀ j ∈ s, (2 : ℝ) ^ n j * a ≤ ‖x i - x j‖ ∧
      ‖x i - x j‖ ≤ 2 ^ (n j + 1) * a := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_filter.1 hj).2.symm
    have h1 : 1 ≤ ‖x i - x j‖ / a := (one_le_div ha).2 (hx i j hij)
    have h0 : ⌊‖x i - x j‖ / a⌋₊ ≠ 0 := (Nat.floor_pos.2 h1).ne'
    have hlo := Nat.pow_log_le_self 2 h0
    have hhi := Nat.lt_pow_succ_log_self one_lt_two ⌊‖x i - x j‖ / a⌋₊
    constructor
    · rw [← le_div_iff₀ ha]
      refine le_trans ?_ (Nat.floor_le (zero_le_one.trans h1))
      exact_mod_cast hlo
    · rw [← div_le_iff₀ ha]
      refine (Nat.lt_floor_add_one _).le.trans ?_
      exact_mod_cast Nat.succ_le_of_lt hhi
  have hshell : ∀ m ∈ s.image n, ∑ j ∈ s with n j = m, (‖x i - x j‖ ^ 4)⁻¹
      ≤ 125 * (a ^ 4)⁻¹ * (1 / 2) ^ m := by
    intro m _
    set t : Finset (Fin N) := {j ∈ s | n j = m} with ht
    have hcard : (t.card : ℝ) ≤ 125 * 8 ^ m := by
      have h := card_le_of_separated ha hx t (x i) (R := 2 ^ (m + 1) * a) (by positivity)
        fun j hj => by
          obtain ⟨hjs, hjm⟩ := Finset.mem_filter.1 hj
          rw [norm_sub_rev, ← hjm]
          exact (hbounds j hjs).2
      have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      have h3 : (2 : ℝ) ^ (m + 1) * a + a / 2 ≤ 5 * 2 ^ m * (a / 2) := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right h2 ha.le]
      have h4 := h.trans (pow_le_pow_left₀ (by positivity) h3 3)
      rw [mul_pow (5 * 2 ^ m : ℝ)] at h4
      have h5 := le_of_mul_le_mul_right h4 (by positivity)
      refine h5.trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm m, pow_mul]
      norm_num
    have hterm : ∀ j ∈ t, (‖x i - x j‖ ^ 4)⁻¹ ≤ (a ^ 4)⁻¹ * (1 / 16) ^ m := by
      intro j hj
      obtain ⟨hjs, hjm⟩ := Finset.mem_filter.1 hj
      have h := (hbounds j hjs).1
      rw [hjm] at h
      have e : (a ^ 4)⁻¹ * (1 / 16) ^ m = (((2 : ℝ) ^ m * a) ^ 4)⁻¹ := by
        rw [mul_pow, ← pow_mul, mul_comm m 4, pow_mul, mul_inv, one_div, inv_pow, mul_comm]
        norm_num
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 4)
    refine (Finset.sum_le_card_nsmul t _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    have e : (8 : ℝ) ^ m * (1 / 16) ^ m = (1 / 2) ^ m := by
      rw [← mul_pow]; norm_num
    rw [← e]
    ring
  rw [← Finset.sum_fiberwise_of_maps_to (g := n) (t := s.image n)
    fun j hj => Finset.mem_image_of_mem n hj]
  refine (Finset.sum_le_sum hshell).trans ?_
  rw [← Finset.mul_sum]
  have h : ∑ m ∈ s.image n, (1 / 2 : ℝ) ^ m ≤ 2 :=
    (summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity).trans_eq tsum_geometric_two
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  ring

/-- Sixth inverse powers. -/
theorem sum_inv_six_le (ha : 0 < a) (hx : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖) (i : Fin N) :
    ∑ j with j ≠ i, (‖x i - x j‖ ^ 6)⁻¹ ≤ 250 * (a ^ 6)⁻¹ := by
  have h : ∀ j ∈ ({j | j ≠ i} : Finset (Fin N)),
      (‖x i - x j‖ ^ 6)⁻¹ ≤ (a ^ 2)⁻¹ * (‖x i - x j‖ ^ 4)⁻¹ := by
    intro j hj
    have hd := hx i j (Finset.mem_filter.1 hj).2.symm
    have hd0 : 0 < ‖x i - x j‖ := ha.trans_le hd
    rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, mul_inv]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hd 2)) (by positivity)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_four_le ha hx i) (by positivity)).trans_eq ?_
  rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, mul_inv]
  ring

end Results.DiluteGas.Gauss
