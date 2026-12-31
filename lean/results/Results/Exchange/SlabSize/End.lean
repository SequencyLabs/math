import Results.Exchange.SlabSize.EndTwo
import Results.Exchange.Channels

/-! Section 9.2, items 2 and 3: the barrier `S_end` (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- `e^(-2a-9 log a) a^9 = e^(-2a)`. -/
theorem neg_weight {a : ℝ} (ha : 0 < a) :
    Real.exp (-2 * a - 9 * Real.log a) * a ^ 9 = Real.exp (-2 * a) := by
  have e : a ^ 9 = Real.exp (9 * Real.log a) := by
    rw [show (9 : ℝ) * Real.log a = ((9 : ℕ) : ℝ) * Real.log a by norm_num,
      Real.exp_natCast_mul, Real.exp_log ha]
  rw [e, ← Real.exp_add]
  congr 1
  ring

/-- A negligible channel. -/
theorem maj_neg (hn : n = 2 ∨ n = 3) {a : ℝ} (ha : 1 ≤ a) {c : Ch} {C : Fin n → E3}
    {p q : Fin n} {v : Fin n → Ver n} {α : Fin n → Fin n}
    (h : ∀ x, |slab C a p q x| ≤ 2 → Ychan c C a v α x ^ 2 * omg C p q x
      ≤ Real.exp (-2 * a - 9 * Real.log a) * dec C a α x) :
    Maj C a p q (Ychan c C a v α) (ENNReal.ofReal (Real.exp (-2 * a)) * Wb) := by
  have := maj_dec hn ha (Real.exp_pos _).le h
  rwa [neg_weight (by linarith)] at this

/-- A channel bounded by a kernel times the weights of the other electrons, plus a
negligible term. -/
theorem maj_ker (hn : n = 2 ∨ n = 3) {a : ℝ} (ha : 1 ≤ a) {c : Ch} {C : Fin n → E3}
    {p q : Fin n} {v : Fin n → Ver n} {α : Fin n → Fin n} {G : E3 → E3 → ℝ≥0∞}
    (Gm : Measurable (Function.uncurry G)) {K : ℝ≥0∞} {I : ℝ≥0∞}
    (hI : ∫⁻ x : Pos n, G (x p) (x q) * ∏ i ∈ others p q, gw C i (x i)
      ≤ I * ∏ i ∈ others p q, ∫⁻ y, gw C i y)
    (h : ∀ x, |slab C a p q x| ≤ 2 → ENNReal.ofReal (Ychan c C a v α x ^ 2 * omg C p q x)
      ≤ K * (G (x p) (x q) * ∏ i ∈ others p q, gw C i (x i))
        + ENNReal.ofReal (Real.exp (-2 * a - 9 * Real.log a) * dec C a α x)) :
    Maj C a p q (Ychan c C a v α) (K * (I * Wb) + ENNReal.ofReal (Real.exp (-2 * a)) * Wb) := by
  have mG := measurable_kg Gm C p q
  refine ⟨fun x => K * (G (x p) (x q) * ∏ i ∈ others p q, gw C i (x i))
    + ENNReal.ofReal (Real.exp (-2 * a - 9 * Real.log a)) * ENNReal.ofReal (dec C a α x),
    (mG.const_mul _).add ((measurable_dec C a α).const_mul _), fun x hs => ?_, ?_⟩
  · exact (h x hs).trans_eq (by rw [ENNReal.ofReal_mul (Real.exp_pos _).le])
  · rw [lintegral_add_left (mG.const_mul _), lintegral_const_mul _ mG,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (mul_le_mul_right (hI.trans (mul_le_mul_right (others_le hn C p q) _)) _) ?_
    refine (mul_le_mul_right (lintegral_dec hn ha C α) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, neg_weight (by linarith)]

/-- All channels of the plain versions, with one bound. -/
theorem end_chan (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) :
    ∃ Z : ℝ≥0∞, Z ≠ ⊤ ∧ ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q : Fin n, p ≠ q →
      ∀ α : Fin n → Fin n, Maj C a p q (Ychan c C a (fun _ => .plain) α)
        (ENNReal.ofReal (a ^ (33 / 10 : ℝ) * Real.exp (-2 * a)) * Z) := by
  obtain ⟨h1, h3, h8, -⟩ := hc
  obtain ⟨A, hT⟩ := exists_TauOK
  obtain ⟨A', hF⟩ := exists_FacOK hn c h1 h3
  obtain ⟨As, hS⟩ := exists_SharpOK hn c h1 h3
  obtain ⟨At, hAt⟩ := exists_TrOK (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨K1, K10, hid⟩ := id_point hn h8 hT hF hS
  obtain ⟨K2, K20, htwo⟩ := two_point hn h1 h8 hT hF hS
  have At0 := hAt.1
  set Z1 : ℝ≥0∞ := ENNReal.ofReal (K1 * (24 * At ^ 2)) * Wb + Wb with hZ1
  set Z2 : ℝ≥0∞ := ENNReal.ofReal (K2 * (8 * At)) * (Wint (1 / 2) * Wb) + Wb with hZ2
  refine ⟨Z1 + Z2, ?_, ?_⟩
  · have w := Wb_ne_top
    have w2 : Wint (1 / 2) ≠ ⊤ := Wint_ne_top (by norm_num)
    rw [hZ1, hZ2]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top w, w⟩,
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top w2 w), w⟩⟩
  filter_upwards [hid, htwo, neg_point hn h8 hT hF, eventually_ge_atTop (100 : ℝ),
    ev_log 1 (show (0 : ℝ) < 1 / 10 by norm_num)] with a ha1 ha2 hng a100 la
  intro C hC p q hpq α
  rw [one_mul] at la
  have a0 : 0 < a := by linarith
  have a1 : 1 ≤ a := by linarith
  have l0 : 0 ≤ Real.log a := Real.log_nonneg a1
  have e0 : 0 < Real.exp (-2 * a) := Real.exp_pos _
  set T := ENNReal.ofReal (a ^ (33 / 10 : ℝ) * Real.exp (-2 * a)) with hTdef
  have one33 : (1 : ℝ) ≤ a ^ (33 / 10 : ℝ) := Real.one_le_rpow a1 (by norm_num)
  have eT : ENNReal.ofReal (Real.exp (-2 * a)) ≤ T :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left e0.le one33)
  have pw : ∀ k : ℕ, a ^ k = a ^ (k : ℝ) := fun k => (Real.rpow_natCast a k).symm
  have m0 : 0 < mm a := Real.rpow_pos_of_pos a0 _
  have mk : ∀ k : ℕ, mm a ^ k = a ^ ((1 / 25 : ℝ) * k) := fun k => by
    unfold mm
    rw [← Real.rpow_natCast, ← Real.rpow_mul a0.le]
  have size1 : a ^ 2 * mm a ^ 4 * a ≤ a ^ (33 / 10 : ℝ) := by
    rw [mk, pw 2, ← Real.rpow_add a0]
    rw [← Real.rpow_add_one a0.ne']
    exact Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
  have size2 : a ^ 2 * mm a ^ 2 * Real.log a ^ 2 * a ≤ a ^ (33 / 10 : ℝ) := by
    have l2 := pow_le_pow_left₀ l0 la 2
    have e : (a ^ (1 / 10 : ℝ)) ^ 2 = a ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul a0.le]; norm_num
    rw [e] at l2
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l2
      (mul_nonneg (pow_nonneg a0.le 2) (pow_nonneg m0.le 2))) a0.le
    refine this.trans ?_
    rw [mk, pw 2, ← Real.rpow_add a0, ← Real.rpow_add a0]
    rw [← Real.rpow_add_one a0.ne']
    exact Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
  have conv : ∀ (X Y L : ℝ) (W : ℝ≥0∞), 0 ≤ X →
      X * Y ≤ a ^ (33 / 10 : ℝ) * Real.exp (-2 * a) * L →
      ENNReal.ofReal X * (ENNReal.ofReal Y * W) ≤ T * (ENNReal.ofReal L * W) := by
    intro X Y L W hX h
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hX, hTdef,
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith) e0.le)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) W
  have small : ENNReal.ofReal (Real.exp (-2 * a)) * Wb ≤ T * Wb := mul_le_mul_left eT _
  -- the channel with one wrong electron, in either order
  have two : ∀ p q : Fin n, p ≠ q →
      Maj C a p q (Ychan c C a (fun _ => .plain) (al p q)) (T * Z2) := by
    intro p q hpq
    obtain ⟨F⟩ := exists_Frame a0 hC hpq
    refine (maj_ker hn a1 (measurable_GII C a p q)
      (two_int hAt a1 F hpq (gw C) (measurable_gw C)) (ha2 C hC p q hpq)).mono ?_
    rw [hZ2, mul_add, mul_assoc (ENNReal.ofReal (8 * At * a))]
    refine add_le_add (conv _ _ _ _ (by positivity) ?_) small
    have := mul_le_mul_of_nonneg_right size2
      (mul_nonneg e0.le (mul_nonneg K20 (show 0 ≤ 8 * At by linarith)))
    exact le_of_eq_of_le (by ring) (this.trans_eq (by ring))
  have wide : T * Z2 ≤ T * (Z1 + Z2) := mul_le_mul_right le_add_self _
  by_cases i1 : α = id
  · subst i1
    obtain ⟨F⟩ := exists_Frame a0 hC hpq
    refine (maj_ker hn a1 (measurable_GI C a p q)
      (id_int hAt (by linarith) F hpq (gw C) (measurable_gw C)) (ha1 C hC p q hpq)).mono ?_
    refine le_trans ?_ (mul_le_mul_right (le_self_add : Z1 ≤ Z1 + Z2) T)
    rw [hZ1, mul_add]
    refine add_le_add (conv _ _ _ _ (by positivity) ?_) small
    have := mul_le_mul_of_nonneg_right size1
      (mul_nonneg e0.le (mul_nonneg K10 (show 0 ≤ 24 * At ^ 2 by positivity)))
    exact le_of_eq_of_le (by ring) (this.trans_eq (by ring))
  by_cases i2 : α = al p q
  · subst i2
    exact (two p q hpq).mono wide
  by_cases i3 : α = al q p
  · subst i3
    exact ((two q p hpq.symm).swap).mono wide
  refine (maj_neg hn a1 fun x hs => ?_).mono ?_
  · rcases classify a100 hC hpq α x hs with h | h | h | h
    · exact absurd h i1
    · exact absurd h i2
    · exact absurd h i3
    · exact hng C hC p q hpq _ α x h
  · refine small.trans (mul_le_mul_right ?_ T)
    exact (le_add_self : Wb ≤ Z1).trans le_self_add

end Slab

open Slab

variable {n : ℕ}

/-- Section 9.2, items 2 and 3: the barrier `S_end`. -/
theorem slab_end (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) (C4 ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q →
      Nsl C a p q (fun x => C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x) Set.univ
        ≤ ENNReal.ofReal (ε * exchangeScale a) := by
  obtain ⟨Z, hZ, h⟩ := end_chan hn hc
  set Zr := Z.toReal with hZr
  have Zr0 : 0 ≤ Zr := ENNReal.toReal_nonneg
  have big : Tendsto (fun a : ℝ => a ^ (4 / 25 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ),
    big.eventually_ge_atTop (C4 ^ 2 * 729 * Zr / ε)] with a ha a1 hb C hC p q hpq
  have a0 : 0 < a := by linarith
  set c' := C4 * √(mm a / a) with hc'
  set T := a ^ (33 / 10 : ℝ) * Real.exp (-2 * a) with hT
  have T0 : 0 ≤ T := mul_nonneg (Real.rpow_nonneg a0.le _) (Real.exp_pos _).le
  have M := (Maj.sum Finset.univ fun α _ => ha C hC p q hpq α).const_mul c'
  refine (M.Nsl_le Set.univ).trans ?_
  have card : (Finset.univ : Finset (Fin n → Fin n)).card ≤ 27 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rcases hn with rfl | rfl <;> norm_num
  have cardE : ((Finset.univ : Finset (Fin n → Fin n)).card : ℝ≥0∞) ≤ ENNReal.ofReal 27 := by
    rw [show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    exact_mod_cast card
  have eZ : Z = ENNReal.ofReal Zr := (ENNReal.ofReal_toReal hZ).symm
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_right (mul_le_mul' cardE (mul_le_mul_left cardE _)) _).trans ?_
  rw [eZ, ← ENNReal.ofReal_mul T0, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27), ← ENNReal.ofReal_mul (sq_nonneg c')]
  refine ENNReal.ofReal_le_ofReal ?_
  have m0 : 0 < mm a := Real.rpow_pos_of_pos a0 _
  have c2 : c' ^ 2 = C4 ^ 2 * (mm a / a) := by
    rw [hc', mul_pow, Real.sq_sqrt (div_nonneg m0.le a0.le)]
  have pw : mm a / a * a ^ (33 / 10 : ℝ) * a ^ (4 / 25 : ℝ) = a ^ (5 / 2 : ℝ) := by
    have e1 : mm a / a = a ^ ((1 / 25 : ℝ) - 1) := by
      unfold mm
      rw [Real.rpow_sub a0, Real.rpow_one]
    rw [e1, ← Real.rpow_add a0, ← Real.rpow_add a0]
    norm_num
  rw [div_le_iff₀ hε] at hb
  have P0 : 0 ≤ mm a / a * a ^ (33 / 10 : ℝ) * Real.exp (-2 * a) :=
    mul_nonneg (mul_nonneg (div_nonneg m0.le a0.le) (Real.rpow_nonneg a0.le _))
      (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left hb P0
  unfold exchangeScale
  rw [← pw, c2, hT]
  exact le_of_eq_of_le (by ring) (this.trans_eq (by ring))

end Results.Exchange
