import Results.Exchange.SlabSize.Classify
import Results.Exchange.Imports

/-! The plain channels near the two dominant classes: pointwise bounds (part of
package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The bound of one factor `j` in the own factor of electron `i`. -/
def Tj (C : Fin n → E3) (a : ℝ) (i j : Fin n) (y : E3) : ℝ :=
  -Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
    + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y)

/-- The sharp bound of an own factor, with its constant. -/
def SharpOK (n : ℕ) (c : Ch) (A : ℝ) : Prop := 0 ≤ A ∧ ∀ᶠ a in atTop, ∀ C : Fin n → E3,
  Equi a C → ∀ (k : ℕ) (i : Fin n) (y : E3),
    logO c C a k i .plain y ≤ -‖y - C i‖ + (∑ j ∈ Finset.univ.erase i, Tj C a i j y)
      + A + A * ‖y - C i‖ / a + A * Real.log (1 + max (‖y - C i‖ - a) 0 / mm a)
      + k * Real.log (Pch n a (tau (R0 a) ‖y - C i‖))

/-- The sharp bound of an own factor has a constant. -/
theorem exists_SharpOK (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∃ A, SharpOK n c A := by
  obtain ⟨A, h⟩ := factor_le_sharp hn c h1 h3
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with a ha a1 C hC k i y
  have a0 : 0 < a := by linarith
  have m0 : 0 < mm a := Real.rpow_pos_of_pos a0 _
  have l0 : 0 ≤ Real.log (1 + max (‖y - C i‖ - a) 0 / mm a) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (le_max_right _ _) m0.le))
  have m1 := mul_le_mul_of_nonneg_right (le_max_left A 0) l0
  have m2 : A * ‖y - C i‖ / a ≤ max A 0 * ‖y - C i‖ / a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A 0) (norm_nonneg _))
      a0.le
  have m3 := le_max_left A 0
  have := ha C hC k i y
  change logO c C a k i .plain y ≤ -‖y - C i‖ + (∑ j ∈ Finset.univ.erase i, Tj C a i j y)
    + A + A * ‖y - C i‖ / a + A * Real.log (1 + max (‖y - C i‖ - a) 0 / mm a)
    + k * Real.log (Pch n a (tau (R0 a) ‖y - C i‖)) at this
  linarith

variable {A a : ℝ} {C : Fin n → E3} {i j : Fin n} {y : E3}

/-- `-log` of the ratio, bounded through the unsmoothed `ξ`. -/
theorem neg_log_le (ha : 0 < a) (hC : Equi a C) (hij : i ≠ j) {t : ℝ}
    (ht : (1 + 2 * a) ≤ t * (1 + xij (C i) (C j) a y)) (ht0 : 0 < t) :
    -Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a)) ≤ Real.log t := by
  have x0 := Chan.xij_nonneg (y := y) (hC i j hij)
  have x1 := Chan.xij_le_star (C i) (C j) y a
  set u := xij (C i) (C j) a y
  set v := xij (C i) (C j) a (star a (C i) y)
  have h2a : 0 < 1 + 2 * a := by linarith
  have v1 : 0 < 1 + v := by linarith
  rw [← Real.log_inv, inv_div]
  refine Real.log_le_log (div_pos h2a v1) ?_
  rw [div_le_iff₀ v1]
  exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) ht0.le)

/-- A factor for an electron near its own nucleus. -/
theorem Tj_near (B : BigY A a) (hC : Equi a C) (hij : i ≠ j) (h : ‖y - C i‖ ≤ a / 2) :
    Tj C a i j y ≤ 1 := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have m4 := B.m4
  have m0 : 0 < mm a := by linarith [B.m8]
  have t := norm_sub_le_norm_sub_add_norm_sub (C j) y (C i)
  rw [hC j i hij.symm, norm_sub_rev (C j) y] at t
  have x : a ≤ xij (C i) (C j) a y := by unfold xij; linarith
  have h1 := neg_log_le (y := y) a0 hC hij (t := 2) (by linarith) two_pos
  have b : be a ‖y - C i‖ = 0 := by
    unfold be
    refine Chan.sig_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ m0.le)
    linarith
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    linarith
  unfold Tj
  rw [b, zero_mul, add_zero]
  linarith

/-- The factor of the third nucleus, on the slab. -/
theorem Tj_third (B : BigY A a) (hC : Equi a C) (hij : i ≠ j)
    (h : a / 2 ≤ xij (C i) (C j) a y) : Tj C a i j y ≤ 6 := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have m4 := B.m4
  have m0 : 0 < mm a := by linarith [B.m8]
  have h1 := neg_log_le (y := y) a0 hC hij (t := 6) (by linarith) (by norm_num)
  have l6 : Real.log 6 ≤ 2 := by
    have e : (6 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_le_log (by norm_num) e
    rwa [Real.log_exp] at this
  set x := xij (C i) (C j) a y with hx
  have x0 : 0 ≤ x := by linarith
  have l : ell a x ≤ 4 := by
    unfold ell
    have h2 : 8 * mm a / (1 + x) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ 8 * mm a / (1 + x) := div_nonneg (by linarith) (by linarith)
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 8 * mm a / (1 + x) by linarith)
    linarith
  have b := Chan.sig_mem ((‖y - C i‖ - a + 2 * mm a) / mm a)
  have l0 := Chan.ell_nonneg m0.le x0
  have : be a ‖y - C i‖ * ell a x ≤ 4 := (mul_le_of_le_one_left l0 b.2).trans l
  unfold Tj
  rw [← hx]
  linarith

/-- The factor of the partner nucleus. -/
theorem Tj_partner (B : BigY A a) (hC : Equi a C) (hij : i ≠ j) :
    Real.exp (Tj C a i j y)
      ≤ (1 + 2 * a) / (1 + xij (C i) (C j) a y) * (9 * mm a) := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have m8 := B.m8
  have m0 : 0 < mm a := by linarith
  have x0 := Chan.xij_nonneg (y := y) (hC i j hij)
  set x := xij (C i) (C j) a y with hx
  have r0 : 0 < (1 + 2 * a) / (1 + x) := div_pos (by linarith) (by linarith)
  have h1 := neg_log_le (y := y) a0 hC hij (t := (1 + 2 * a) / (1 + x))
    (by rw [← hx, div_mul_cancel₀ _ (by linarith : (1 + x) ≠ 0)]) r0
  have b := Chan.sig_mem ((‖y - C i‖ - a + 2 * mm a) / mm a)
  have l0 := Chan.ell_nonneg m0.le x0
  have l := Chan.ell_le m0.le x0
  have : be a ‖y - C i‖ * ell a x ≤ Real.log (9 * mm a) :=
    ((mul_le_of_le_one_left l0 b.2).trans l).trans
      (Real.log_le_log (by linarith) (by linarith))
  unfold Tj
  rw [← hx]
  refine (Real.exp_le_exp.2 (show _ ≤ Real.log ((1 + 2 * a) / (1 + x)) + Real.log (9 * mm a)
    by linarith)).trans_eq ?_
  rw [Real.exp_add, Real.exp_log r0, Real.exp_log (show 0 < 9 * mm a by linarith)]

/-- `2A log(1 + max(r - a, 0)/m)` is paid by an eighth of the excess. -/
theorem log_excess {A m r a E : ℝ} (hA : 0 ≤ A) (hm : 1 ≤ m) (hE : 2 * (r - a) ≤ E)
    (hE0 : 0 ≤ E) : 2 * (A * Real.log (1 + max (r - a) 0 / m))
      ≤ E / 8 + 2 * A * Real.log (8 * A + 8) := by
  set x := max (r - a) 0 / m with hx
  have x0 : 0 ≤ x := div_nonneg (le_max_right _ _) (by linarith)
  have xE : x ≤ E / 2 := by
    refine (div_le_self (le_max_right _ _) hm).trans (max_le (by linarith) (by linarith))
  set k := 8 * A + 8 with hk
  have k0 : 0 < k := by linarith
  have h1 : Real.log (1 + x) ≤ Real.log k + x / k := by
    have e : Real.log (1 + x) = Real.log k + Real.log ((1 + x) / k) := by
      rw [Real.log_div (by linarith) k0.ne']; ring
    have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + x) k0)
    have h3 : (1 + x) / k = 1 / k + x / k := by ring
    have h4 : 1 / k ≤ 1 := (div_le_one k0).2 (by linarith)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * A by linarith)
  have h6 : 2 * A * (x / k) ≤ E / 8 := by
    rw [← mul_div_assoc, div_le_iff₀ k0]
    have := mul_le_mul_of_nonneg_left xE (show 0 ≤ 2 * A by linarith)
    rw [hk]
    nlinarith
  nlinarith

/-- The two partner ratios together. -/
theorem ratio_le {a l l' Ep Eq' x x' : ℝ} (ha : 8 ≤ a) (hw : |l' - l| ≤ 2)
    (hEp : 0 ≤ Ep) (hEq : 0 ≤ Eq') (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (h1 : 2 * (a - l) - Ep ≤ x) (h2 : 2 * l' - Eq' ≤ x') :
    (1 + 2 * a) / (1 + x) * ((1 + 2 * a) / (1 + x'))
      ≤ 54 * a * (1 + Ep) * (1 + Eq') / (1 + Hl a l) := by
  have H0 := Hl_nonneg a l
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  set u := max (a - l) 0 with hu
  set v := max l 0 with hv
  have u0 : 0 ≤ u := le_max_right _ _
  have v0 : 0 ≤ v := le_max_right _ _
  have b1 : 1 + u ≤ (1 + x) * (1 + Ep) := by
    have : u ≤ x + Ep + x * Ep :=
      max_le (by nlinarith [mul_nonneg hx hEp])
        (add_nonneg (add_nonneg hx hEp) (mul_nonneg hx hEp))
    linarith
  have b2 : 1 + max l' 0 ≤ (1 + x') * (1 + Eq') := by
    have : max l' 0 ≤ x' + Eq' + x' * Eq' :=
      max_le (by nlinarith [mul_nonneg hx' hEq])
        (add_nonneg (add_nonneg hx' hEq) (mul_nonneg hx' hEq))
    linarith
  have b3 : 1 + v ≤ 3 * (1 + max l' 0) := by
    have m1 := le_max_left l' 0
    have m2 := le_max_right l' 0
    have : v ≤ max l' 0 + 2 := max_le (by linarith) (by linarith)
    linarith
  have b4 : a / 2 * (1 + Hl a l) ≤ (1 + u) * (1 + v) := by
    have s : a ≤ u + v := by
      have := le_max_left (a - l) 0
      have := le_max_left l 0
      linarith
    have h1 : Hl a l ≤ u :=
      max_le u0 ((min_le_right _ _).trans (le_max_left _ _))
    have h2 : Hl a l ≤ v :=
      max_le v0 ((min_le_left _ _).trans (le_max_left _ _))
    rcases le_total (a / 2) u with h | h
    · have := mul_le_mul (show a / 2 ≤ 1 + u by linarith) (show 1 + Hl a l ≤ 1 + v by linarith)
        (by linarith) (by linarith)
      linarith
    · have := mul_le_mul (show a / 2 ≤ 1 + v by linarith) (show 1 + Hl a l ≤ 1 + u by linarith)
        (by linarith) (by linarith)
      linarith
  have key : a / 2 * (1 + Hl a l) ≤ 3 * ((1 + x) * (1 + Ep)) * ((1 + x') * (1 + Eq')) := by
    have h3 : 1 + v ≤ 3 * ((1 + x') * (1 + Eq')) := b3.trans (by linarith)
    have := mul_le_mul b1 h3 (by linarith)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) (by linarith : (0 : ℝ) ≤ 1 + Ep))
    exact b4.trans (this.trans_eq (by ring))
  have x1 : (0 : ℝ) < 1 + x := by linarith
  have x2 : (0 : ℝ) < 1 + x' := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos x1 x2) (by linarith)]
  have s1 : (1 + 2 * a) * (1 + 2 * a) ≤ 9 * a ^ 2 := by
    have := mul_le_mul (show 1 + 2 * a ≤ 3 * a by linarith) (show 1 + 2 * a ≤ 3 * a by linarith)
      (by linarith) (by linarith)
    exact this.trans_eq (by ring)
  have s2 := mul_le_mul_of_nonneg_right s1 (show (0 : ℝ) ≤ 1 + Hl a l by linarith)
  have s3 := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 18 * a by linarith)
  nlinarith

/-- `(1 + E)² ≤ e^(E/4 + 6)`. -/
theorem sq_le_exp {E : ℝ} (hE : 0 ≤ E) : (1 + E) ^ 2 ≤ Real.exp (E / 4 + 6) := by
  have h1 : 1 + E ≤ Real.exp (E / 8 + 3) := by
    have h2 := Real.add_one_le_exp (E / 8)
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h4 := Real.exp_one_gt_d9
      have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h5 : 2 * 2 * 2 ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos _).le)
          (by linarith) (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      linarith
    rw [Real.exp_add]
    have := mul_le_mul h2 h3 (by norm_num) (Real.exp_pos _).le
    linarith
  refine (pow_le_pow_left₀ (by linarith) h1 2).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

end Slab
end Results.Exchange
