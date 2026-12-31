import Results.Exchange.SlabSize.Kernel
import Results.Exchange.Corrector

/-! The pointwise bound for the main term on the slab, section 9.2, item 1 (part of
package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- `c log a ≤ a^s` for large `a`. -/
theorem ev_log (c : ℝ) {s : ℝ} (hs : 0 < s) : ∀ᶠ a : ℝ in atTop, c * Real.log a ≤ a ^ s := by
  have h := (isLittleO_log_rpow_atTop hs).def (show (0 : ℝ) < (|c| + 1)⁻¹ by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with a ha h1
  have l0 := Real.log_nonneg h1
  have p0 := Real.rpow_nonneg (zero_le_one.trans h1) s
  rw [Real.norm_of_nonneg l0, Real.norm_of_nonneg p0, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at ha
  nlinarith [le_abs_self c]

/-- The large-`a` facts used for the main term. -/
structure BigM (A K a : ℝ) : Prop where
  a8 : 8 ≤ a
  log : A + 2 ≤ Real.log a
  Lam2 : 2 ≤ Lam a
  Lamm : 16 * Lam a + 8 * A + 24 ≤ mm a
  logm : 48 * Real.log a ≤ mm a
  loga : (20 * K + 8) * Real.log a ≤ a
  ma : mm a ≤ a

/-- The large-`a` facts of the main term hold eventually. -/
theorem eventually_bigM (A K : ℝ) : ∀ᶠ a in atTop, BigM A K a := by
  have hL : Tendsto Lam atTop atTop := tendsto_rpow_atTop (by norm_num)
  have l1 := ev_log (20 * K + 8) one_pos
  have l2 := ev_log 48 (show (0 : ℝ) < 1 / 25 by norm_num)
  filter_upwards [eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_ge_atTop (A + 2),
    hL.eventually_ge_atTop (max 4 (8 * A + 24)), l1, l2] with a h1 h2 h3 h4 h5
  have a0 : 0 ≤ a := by linarith
  have L4 : 4 ≤ Lam a := le_trans (le_max_left _ _) h3
  have LA : 8 * A + 24 ≤ Lam a := le_trans (le_max_right _ _) h3
  have m4 : mm a = Lam a ^ 4 := by
    unfold mm Lam
    rw [← Real.rpow_natCast, ← Real.rpow_mul a0]
    norm_num
  refine ⟨h1, h2, by linarith, ?_, h5, by simpa using h4, ?_⟩
  · have e1 : 4 * 4 * 4 ≤ Lam a * Lam a * Lam a :=
      mul_le_mul (mul_le_mul L4 L4 (by norm_num) (by linarith)) L4 (by norm_num)
        (by positivity)
    have e2 : 64 * Lam a ≤ Lam a ^ 4 := by
      have := mul_le_mul_of_nonneg_right e1 (show 0 ≤ Lam a by linarith)
      nlinarith
    rw [m4]; linarith
  · unfold mm
    conv_rhs => rw [← Real.rpow_one a]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- The step `σ` is positive only for positive arguments. -/
theorem pos_of_sig {t : ℝ} (h : sig t ≠ 0) : 0 < t :=
  lt_of_not_ge fun hc => h (Chan.sig_of_nonpos hc)

/-- What `η ≠ 0` says. -/
theorem eta_support {C : Fin n → E3} {a K : ℝ} {p q : Fin n} {x : Pos n} (hm : 0 < mm a)
    (hL : 0 < Lam a) (hK : 0 < 4 * K * Real.log a) (h : eta C a K p q x ≠ 0) :
    mm a / 2 ≤ ‖x p - C q‖ ∧ mm a / 2 ≤ ‖x q - C p‖ ∧
      exc (C p) (C q) a (x p) ≤ Lam a ∧ exc (C q) (C p) a (x q) ≤ Lam a ∧
      ti C a p x + ti C a q x ≤ a + 8 * K * Real.log a ∧
      ∀ i ∈ others p q, ti C a i x ≤ 8 * K * Real.log a := by
  unfold eta at h
  obtain ⟨h, h6⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h, h5⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h, h4⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have e1 := (div_pos_iff_of_pos_right (by linarith : 0 < mm a / 2)).1 (pos_of_sig h1)
  have e2 := (div_pos_iff_of_pos_right (by linarith : 0 < mm a / 2)).1 (pos_of_sig h2)
  have e3 := (div_pos_iff_of_pos_right (by linarith : 0 < Lam a / 2)).1 (pos_of_sig h3)
  have e4 := (div_pos_iff_of_pos_right (by linarith : 0 < Lam a / 2)).1 (pos_of_sig h4)
  have e5 := (div_pos_iff_of_pos_right hK).1 (pos_of_sig h5)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, fun i hi => ?_⟩
  have e6 := (div_pos_iff_of_pos_right hK).1
    (pos_of_sig (Finset.prod_ne_zero_iff.1 h6 i hi))
  linarith

/-- `0 ≤ η ≤ 1`. -/
theorem eta_mem (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) :
    0 ≤ eta C a K p q x ∧ eta C a K p q x ≤ 1 := by
  unfold eta
  have key : ∀ u v : ℝ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → 0 ≤ u * v ∧ u * v ≤ 1 :=
    fun u v hu hv => ⟨mul_nonneg hu.1 hv.1,
      (mul_le_mul hu.2 hv.2 hv.1 zero_le_one).trans_eq (one_mul 1)⟩
  refine key _ _ (key _ _ (key _ _ (key _ _ (key _ _ ?_ ?_) ?_) ?_) ?_) ?_
  any_goals exact Chan.sig_mem _
  exact ⟨Finset.prod_nonneg fun i _ => (Chan.sig_mem _).1,
    Finset.prod_le_one₀ (fun i _ => (Chan.sig_mem _).1) fun i _ => (Chan.sig_mem _).2⟩

/-- The product of the hydrogen functions, squared, times `ω`. -/
theorem U_omg {C : Fin n → E3} {a : ℝ} {p q : Fin n} (hpq : p ≠ q) (x : Pos n) :
    Uprod C x ^ 2 * omg C p q x ≤ Real.exp (-2 * a)
      * Real.exp (-(‖x p - C p‖ + ‖x p - C q‖ - a))
      * Real.exp (-(‖x q - C p‖ + ‖x q - C q‖ - a))
      * ∏ i ∈ others p q, Real.exp (-(2 * ‖x i - C i‖)) := by
  have h1 : Uprod C x ≤ Real.exp (-∑ i, ‖x i - C i‖) := by
    unfold Uprod
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · unfold hyd; positivity
    · unfold hyd
      refine div_le_self (Real.exp_pos _).le (Real.le_sqrt_of_sq_le ?_)
      nlinarith [Real.two_le_pi]
  have h0 : 0 ≤ Uprod C x := by
    unfold Uprod hyd
    exact Finset.prod_nonneg fun i _ => by positivity
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩
  have hs : ∑ i, ‖x i - C i‖
      = ‖x p - C p‖ + ‖x q - C q‖ + ∑ i ∈ others p q, ‖x i - C i‖ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hq, others]
    ring
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2)
    (show 0 ≤ omg C p q x from (Real.exp_pos _).le)).trans (le_of_eq ?_)
  unfold omg
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sum,
    ← Real.exp_add, hs, Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 1
  push_cast
  ring

/-- `|x_q - x_p| ≤ |s| + |ρ_p| + |ρ_q|`. -/
theorem dist_le {C : Fin n → E3} {a : ℝ} {p q : Fin n} (ha : 0 < a) (hC : Equi a C)
    (hpq : p ≠ q) (x : Pos n) :
    ‖x q - x p‖ ≤ |slab C a p q x| + rad C a p q (x p) + rad C a p q (x q) := by
  have key : ∀ (e c y z : E3), ‖e‖ = 1 →
      ‖z - y‖ ≤ |inner ℝ (z - y) e| + ‖perp c e y‖ + ‖perp c e z‖ := by
    intro e c y z he
    have h : z - y = (inner ℝ (z - y) e) • e + perp c e z - perp c e y := by
      have : inner ℝ (z - y) e = inner ℝ (z - c) e - inner ℝ (y - c) e := by
        rw [← inner_sub_left, sub_sub_sub_cancel_right]
      rw [this]
      unfold perp
      module
    conv_lhs => rw [h]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le ((inner ℝ (z - y) e) • e) (perp c e z)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs] at this
    linarith
  exact key (ax C a p q) (C p) (x p) (x q) (norm_ax ha hC hpq)

/-- Stars do nothing far from the nucleus. -/
theorem star_far {a : ℝ} {c y : E3} (hR : 0 < R0 a) (h : 2 * R0 a ≤ ‖y - c‖) :
    star a c y = y := by
  have h1 : 1 ≤ ‖y - c‖ / R0 a - 1 := by
    have : 2 ≤ ‖y - c‖ / R0 a := (le_div_iff₀ hR).2 h
    linarith
  have h2 : sig (‖y - c‖ / R0 a - 1) = 1 := by
    unfold sig
    rw [ite_eq_right (by linarith : ¬ ‖y - c‖ / R0 a - 1 ≤ 0), ite_eq_left h1]
  unfold star
  rw [h2, one_smul, add_sub_cancel]

end Slab
end Results.Exchange
