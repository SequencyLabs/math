import Results.Exchange.SlabSize.Main
import Results.Exchange.SlabSize.Maj
import Results.Exchange.Channels.Integrals
import Results.Exchange.ChannelSize

/-! The channels on the slab: exponents electron by electron, sizes of the extra exponents
`β`, and the negligible classes (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-! ### The exponents -/

/-- The logarithm of the factor of electron `i` in the channel `α`. -/
def Fx (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n)
    (y : E3) : ℝ :=
  if α i = i then logO c C a (nw α) i (v i) y else logQ c C a (nw α) (α i) (v i) y

/-- The part of `log ω` belonging to electron `i`. -/
def om (C : Fin n → E3) (p q i : Fin n) (y : E3) : ℝ :=
  if i = p then ‖y - C p‖ - ‖y - C q‖ else if i = q then ‖y - C q‖ - ‖y - C p‖ else 0

/-- The exponent of electron `i` in `Y_α² ω`. -/
def ev (c : Ch) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (v : Fin n → Ver n) (α : Fin n → Fin n)
    (i : Fin n) (y : E3) : ℝ := 2 * Fx c C a v α i y + om C p q i y

/-- The prefactor of the channel `α`. -/
def pref (c : Ch) (a : ℝ) (α : Fin n → Fin n) : ℝ :=
  (c.C8 * a * mm a * Real.log a) ^ nw α * a ^ (nw α * (nw α - 1) / 2)

/-- Membership in the set of the other electrons. -/
theorem mem_others {p q i : Fin n} : i ∈ others p q ↔ i ≠ p ∧ i ≠ q := by
  simp [others, and_comm]

/-- A sum over the electrons, the moving ones first. -/
theorem sum_pq {p q : Fin n} (hpq : p ≠ q) (f : Fin n → ℝ) :
    ∑ i, f i = f p + f q + ∑ i ∈ others p q, f i := by
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hq, others]
  ring

/-- The part of `log ω` of the electron `p`. -/
theorem om_p (C : Fin n → E3) (p q : Fin n) (y : E3) :
    om C p q p y = ‖y - C p‖ - ‖y - C q‖ := ite_eq_left rfl

/-- The part of `log ω` of the electron `q`. -/
theorem om_q (C : Fin n → E3) {p q : Fin n} (hpq : p ≠ q) (y : E3) :
    om C p q q y = ‖y - C q‖ - ‖y - C p‖ := by
  rw [om, ite_eq_right hpq.symm, ite_eq_left rfl]

/-- The other electrons do not enter `log ω`. -/
theorem om_o (C : Fin n → E3) {p q i : Fin n} (h : i ∈ others p q) (y : E3) :
    om C p q i y = 0 := by
  obtain ⟨h1, h2⟩ := mem_others.1 h
  rw [om, ite_eq_right h1, ite_eq_right h2]

/-- `Y_α² ω` factorises. -/
theorem sq_eq (c : Ch) (C : Fin n → E3) (a : ℝ) {p q : Fin n} (hpq : p ≠ q)
    (v : Fin n → Ver n) (α : Fin n → Fin n) (x : Pos n) :
    Ychan c C a v α x ^ 2 * omg C p q x
      = pref c a α ^ 2 * Real.exp (∑ i, ev c C a p q v α i (x i)) := by
  have hY : Ychan c C a v α x = pref c a α * Real.exp (∑ i, Fx c C a v α i (x i)) := by
    rw [Real.exp_sum]
    unfold Ychan pref Fx
    congr 1
  have hom : ∑ i, om C p q i (x i)
      = ‖x p - C p‖ + ‖x q - C q‖ - ‖x p - C q‖ - ‖x q - C p‖ := by
    rw [sum_pq hpq, om_p, om_q C hpq, Finset.sum_eq_zero fun i hi => om_o C hi _]
    ring
  have hs : ∑ i, ev c C a p q v α i (x i)
      = (2 : ℕ) * ∑ i, Fx c C a v α i (x i) + ∑ i, om C p q i (x i) := by
    unfold ev
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    norm_num
  rw [hY, mul_pow, mul_assoc, hs, Real.exp_add, Real.exp_natCast_mul, hom]
  rfl

/-! ### Large `a` -/

/-- The large-`a` facts used for the channels; `A` bounds the constants of other packages. -/
structure BigY (A a : ℝ) : Prop where
  a100 : 100 ≤ a
  log : A + 2 ≤ Real.log a
  m8 : 8 ≤ mm a
  m4 : 4 * mm a ≤ a
  loga : 40 * Real.log a ≤ a

/-- The large-`a` facts hold eventually. -/
theorem eventually_bigY (A : ℝ) : ∀ᶠ a in atTop, BigY A a := by
  have h1 : Tendsto mm atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h2 : Tendsto (fun a : ℝ => a ^ (24 / 25 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 100, Real.tendsto_log_atTop.eventually_ge_atTop (A + 2),
    h1.eventually_ge_atTop 8, h2.eventually_ge_atTop 4, ev_log 40 one_pos] with a b1 b2 b3 b4 b5
  have a0 : 0 < a := by linarith
  refine ⟨b1, b2, b3, ?_, by simpa using b5⟩
  have e : mm a * a ^ (24 / 25 : ℝ) = a := by
    unfold mm
    rw [← Real.rpow_add a0]
    norm_num
  have := mul_le_mul_of_nonneg_left b4 (show 0 ≤ mm a by linarith)
  linarith

/-! ### The residence time and `log P` -/

/-- The bound of the residence function used here, with its constant. -/
def TauOK (A : ℝ) : Prop := 0 ≤ A ∧ ∀ R r : ℝ, 5 ≤ R → 0 ≤ r →
  0 ≤ tau R r ∧ tau R r ≤ max (r - R) 0 + A + Real.log (max 1 (r / R))

/-- The bound of the residence function has a constant. -/
theorem exists_TauOK : ∃ A, TauOK A := by
  obtain ⟨A, h⟩ := tau_size
  refine ⟨max A 0, le_max_right _ _, fun R r hR hr => ?_⟩
  obtain ⟨h1, _, h3, _⟩ := h R r hR hr
  have := le_max_left A 0
  exact ⟨h1, by linarith⟩

/-- Upper bounds of the residence function. -/
theorem tau_up {A a r : ℝ} (hT : TauOK A) (B : BigY A a) (hr : 0 ≤ r) :
    0 ≤ tau (R0 a) r ∧ tau (R0 a) r ≤ r + A + Real.log a + r / a ∧
      tau (R0 a) r ≤ 2 * r + A := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have A0' := hT.1
  have R5 : 5 ≤ R0 a := by unfold R0; linarith
  obtain ⟨h1, h2⟩ := hT.2 (R0 a) r R5 hr
  have m1 : max (r - R0 a) 0 ≤ r := max_le (by linarith) hr
  have m2 : max 1 (r / R0 a) ≤ max 1 r :=
    max_le_max le_rfl (div_le_self hr (by linarith))
  have m0 : 0 < max 1 (r / R0 a) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have m3 := Real.log_le_log m0 m2
  have m4 : Real.log (max 1 r) ≤ Real.log a + r / a := by
    have ra : 0 ≤ r / a := div_nonneg hr a0.le
    have l0 : 0 ≤ Real.log a := by linarith
    rcases le_total r a with h | h
    · have := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 r))
        (max_le (by linarith : (1 : ℝ) ≤ a) h)
      linarith
    · have r1 : 1 ≤ r := by linarith
      rw [max_eq_right r1]
      have e : Real.log r = Real.log a + Real.log (r / a) := by
        rw [Real.log_div (by linarith) a0.ne']; ring
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < r) a0)
      linarith
  have m5 : Real.log (max 1 (r / R0 a)) ≤ r := by
    have h3 : max 1 (r / R0 a) ≤ r + 1 :=
      max_le (by linarith) ((div_le_self hr (by linarith)).trans (by linarith))
    have := Real.log_le_sub_one_of_pos m0
    linarith
  exact ⟨h1, by linarith, by linarith⟩

/-- A linear bound of `log P`. -/
theorem logP_lin {n : ℕ} (hn : 1 ≤ n) {a t : ℝ} (ht : 0 ≤ t) :
    Real.log (Pch n a t) ≤ t / 8 + 3 := by
  have h1 : t / (1 + t / a ^ 2) / (20000 * n) ≤ t := by
    refine (div_le_self (div_nonneg ht (add_nonneg zero_le_one
      (div_nonneg ht (sq_nonneg _)))) ?_).trans
      (div_le_self ht (le_add_of_nonneg_right (div_nonneg ht (sq_nonneg _))))
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : Pch n a t ≤ 1 + t := by unfold Pch; linarith
  have h3 : 0 < Pch n a t := lt_of_lt_of_le one_pos (Chan.one_le_Pch ht)
  have h4 : Real.log (1 + t) ≤ t / 8 + 3 := by
    have e : Real.log (1 + t) = Real.log 8 + Real.log ((1 + t) / 8) := by
      rw [Real.log_div (by linarith) (by norm_num)]; ring
    have l8 : Real.log 8 ≤ 3 * 1 := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + t) (by norm_num : (0:ℝ) < 8))
    linarith
  exact (Real.log_le_log h3 h2).trans h4

/-! ### The extra exponents `β` -/

/-- `κ_l` integrated up to any time. -/
theorem kl_le {a T : ℝ} (ha : 100 ≤ a) (hm : 8 ≤ mm a) (hR : 3 ≤ R0 a) (hRa : R0 a ≤ a)
    (hT : 0 ≤ T) : (∫ t in (0 : ℝ)..T, kl1 a t) ≤ 1500 * c0 * Real.log a + 1000 * c0 * T / a := by
  have a0 : 0 < a := by linarith
  have c00 : 0 ≤ c0 := by unfold c0; norm_num
  rcases le_total T (2 * a) with h | h
  · have := (Chan.kl_bounds (by linarith) hm hR hRa hT h).2
    have : 0 ≤ 1000 * c0 * T / a := by positivity
    linarith
  have cont : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → IntervalIntegrable (kl1 a) volume u v := by
    intro u v hu hv
    obtain ⟨R, hRR⟩ : ∃ R, R = R0 a := ⟨_, rfl⟩
    obtain ⟨m, hmm⟩ : ∃ m, m = mm a := ⟨_, rfl⟩
    have R30 : 3 ≤ R := hRR ▸ hR
    have m0 : 0 < m := by rw [hmm]; linarith
    have e : kl1 a = fun t => 500 * c0 * (1 / (t + R) + 1 / √(m ^ 2 + (t + R - a) ^ 2)) := by
      rw [hRR, hmm]; rfl
    rw [e]
    refine ContinuousOn.intervalIntegrable ?_
    have sub : uIcc u v ⊆ Ici 0 := fun t ht => le_trans (le_min hu hv) ht.1
    refine ContinuousOn.mono ?_ sub
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · refine continuousOn_const.div (continuous_id.add continuous_const).continuousOn
        fun t ht => ?_
      have t0 : (0 : ℝ) ≤ t := ht
      exact ne_of_gt (show 0 < t + R by linarith)
    · have c : Continuous fun t : ℝ => √(m ^ 2 + (t + R - a) ^ 2) := by fun_prop
      refine continuousOn_const.div c.continuousOn fun t _ => ?_
      exact ne_of_gt (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos m0 2) (sq_nonneg _)))
  have i1 := cont 0 (2 * a) le_rfl (by linarith)
  have i2 := cont (2 * a) T (by linarith) hT
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have b1 := (Chan.kl_bounds (by linarith : 16 ≤ a) hm hR hRa (by linarith : 0 ≤ 2 * a) le_rfl).2
  have b2 : (∫ t in (2 * a)..T, kl1 a t) ≤ ∫ _ in (2 * a)..T, 1000 * c0 / a := by
    refine intervalIntegral.integral_mono_on h i2 intervalIntegrable_const fun t ht => ?_
    have t2 : 2 * a ≤ t := ht.1
    have d1 : 1 / (t + R0 a) ≤ 1 / a := one_div_le_one_div_of_le a0 (by linarith)
    have d2 : 1 / √(mm a ^ 2 + (t + R0 a - a) ^ 2) ≤ 1 / a := by
      refine one_div_le_one_div_of_le a0 (Real.le_sqrt_of_sq_le ?_)
      have := pow_le_pow_left₀ a0.le (show a ≤ t + R0 a - a by linarith) 2
      nlinarith [sq_nonneg (mm a)]
    unfold kl1
    have := mul_le_mul_of_nonneg_left (add_le_add d1 d2) (show 0 ≤ 500 * c0 by positivity)
    exact this.trans_eq (by ring)
  rw [intervalIntegral.integral_const, smul_eq_mul] at b2
  have b3 : (T - 2 * a) * (1000 * c0 / a) ≤ 1000 * c0 * T / a := by
    have := mul_le_mul_of_nonneg_right (show T - 2 * a ≤ T by linarith)
      (show 0 ≤ 1000 * c0 / a by positivity)
    exact this.trans_eq (by ring)
  linarith

/-- The radius facts which follow from `BigY`. -/
theorem big_R {A a : ℝ} (hA : 0 ≤ A) (B : BigY A a) : 3 ≤ R0 a ∧ R0 a ≤ a := by
  have := B.log
  have := B.loga
  unfold R0
  exact ⟨by linarith, by linarith⟩

/-- The extra exponent of an own front factor. -/
theorem betaO_front {A a : ℝ} (hT : TauOK A) (B : BigY A a) (C : Fin n → E3) (i : Fin n)
    (y : E3) : betaO C a i .front y
      ≤ c0 * ‖y - C i‖ + (A + 1) * Real.log a + (A + 1) * ‖y - C i‖ / a := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have A0' := hT.1
  have h := (tau_up hT B (norm_nonneg (y - C i))).2.1
  change c0 * tau (R0 a) ‖y - C i‖ ≤ _
  set r := ‖y - C i‖
  have r0 : 0 ≤ r := norm_nonneg _
  have ra : 0 ≤ r / a := div_nonneg r0 a0.le
  have e : (A + 1) * r / a = A * (r / a) + r / a := by ring
  have c00 : 0 ≤ c0 := by unfold c0; norm_num
  have c01 : c0 ≤ 1 := by unfold c0; norm_num
  have l0 : 1 ≤ Real.log a := by linarith
  have h1 := mul_le_mul_of_nonneg_left h c00
  have h2 : c0 * (A + Real.log a + r / a) ≤ A + Real.log a + r / a :=
    mul_le_of_le_one_left (by linarith) c01
  have h3 := mul_le_mul_of_nonneg_left l0 A0'
  have h4 := mul_nonneg A0' ra
  linarith

/-- The extra exponent of an own lateral factor. -/
theorem betaO_lat {A a : ℝ} (hT : TauOK A) (B : BigY A a) (C : Fin n → E3) (i j : Fin n)
    (y : E3) : betaO C a i (.lat j) y
      ≤ c0 * max (exc (C i) (C j) a y) 0 + (A + 1) * Real.log a + (A + 1) * ‖y - C i‖ / a := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have la := B.loga
  have A0' := hT.1
  obtain ⟨R3, Ra⟩ := big_R A0' B
  obtain ⟨t0, h, _⟩ := tau_up hT B (norm_nonneg (y - C i))
  change c0 * exc (C i) (C j) a y * sig (‖y - C i‖ / R0 a - 1)
      + (∫ t in (0 : ℝ)..tau (R0 a) ‖y - C i‖, kl1 a t) ≤ _
  set r := ‖y - C i‖
  set τ := tau (R0 a) r
  have r0 : 0 ≤ r := norm_nonneg _
  have ra : 0 ≤ r / a := div_nonneg r0 a0.le
  have c00 : 0 ≤ c0 := by unfold c0; norm_num
  have s := Chan.sig_mem (r / R0 a - 1)
  have h1 : c0 * exc (C i) (C j) a y * sig (r / R0 a - 1)
      ≤ c0 * max (exc (C i) (C j) a y) 0 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c00
    exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) s.1).trans
      (mul_le_of_le_one_right (le_max_right _ _) s.2)
  have h2 := kl_le a100 B.m8 R3 Ra t0
  have h3 : τ / a ≤ 2 * (r / a) + 1 := by
    rw [div_le_iff₀ a0]
    have e : (2 * (r / a) + 1) * a = 2 * r + a := by field_simp
    have : r / a ≤ r := div_le_self r0 (by linarith)
    rw [e]; linarith
  have h4 : 1000 * c0 * τ / a = (τ / a) / 40 := by unfold c0; ring
  have h5 : 1500 * c0 * Real.log a = 3 / 80 * Real.log a := by unfold c0; ring
  have e : (A + 1) * r / a = A * (r / a) + r / a := by ring
  have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log a by linarith) A0'
  have h7 := mul_nonneg A0' ra
  linarith

/-- The extra exponent of a wrong front factor. -/
theorem betaW_front {A a : ℝ} (hT : TauOK A) (B : BigY A a) (C : Fin n → E3) (j : Fin n)
    (y : E3) : betaW C a j .front y
      ≤ c0 * a + c0 * ‖y - C j‖ + (A + 1) * Real.log a + (A + 1) * ‖y - C j‖ / a := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have A0' := hT.1
  have h := (tau_up hT B (norm_nonneg (y - C j))).2.1
  change c0 * (tau (R0 a) ‖y - C j‖ + a + R0 a + 2 * Real.log a) ≤ _
  set r := ‖y - C j‖
  have r0 : 0 ≤ r := norm_nonneg _
  have ra : 0 ≤ r / a := div_nonneg r0 a0.le
  have e : (A + 1) * r / a = A * (r / a) + r / a := by ring
  have c00 : 0 ≤ c0 := by unfold c0; norm_num
  have R : c0 * R0 a = c0 * (3 * Real.log a) := rfl
  have h1 := mul_le_mul_of_nonneg_left h c00
  have c6 : c0 * (A + 6 * Real.log a + r / a) ≤ (A + Real.log a + r / a) := by
    unfold c0; linarith
  have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log a by linarith) A0'
  have h4 := mul_nonneg A0' ra
  linarith

/-- The extra exponent of a wrong lateral factor. -/
theorem betaW_lat {A a : ℝ} (hT : TauOK A) (B : BigY A a) (C : Fin n → E3) (j l : Fin n)
    (y : E3) : betaW C a j (.lat l) y
      ≤ c0 * (if j = l then 0 else a) + 2 * c0 * ‖y - C j‖ + (A + 1) * Real.log a
        + (A + 1) * ‖y - C j‖ / a := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have A0' := hT.1
  have h := (tau_up hT B (norm_nonneg (y - C j))).2.1
  change c0 * ((if j = l then 0 else a) + 2 * tau (R0 a) ‖y - C j‖ + 2 * R0 a)
    + 2000 * c0 * Real.log a ≤ _
  set r := ‖y - C j‖
  have r0 : 0 ≤ r := norm_nonneg _
  have ra : 0 ≤ r / a := div_nonneg r0 a0.le
  have e : (A + 1) * r / a = A * (r / a) + r / a := by ring
  have c00 : 0 ≤ c0 := by unfold c0; norm_num
  have R : c0 * R0 a = c0 * (3 * Real.log a) := rfl
  have h1 := mul_le_mul_of_nonneg_left h c00
  have c6 : c0 * (2 * A + 8 * Real.log a + 2 * (r / a)) + 2000 * c0 * Real.log a
      ≤ (A + Real.log a + r / a) := by
    unfold c0; linarith
  have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log a by linarith) A0'
  have h4 := mul_nonneg A0' ra
  linarith

/-- The extra exponent of electron `i` in the channel `α`. -/
def bet (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n)
    (y : E3) : ℝ := if α i = i then betaO C a i (v i) y else betaW C a (α i) (v i) y

/-- A bound of `β` valid for all versions and both roles. -/
theorem bet_le {A a : ℝ} (hT : TauOK A) (B : BigY A a) {C : Fin n → E3} (hC : Equi a C)
    (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n) (y : E3) :
    bet C a v α i y ≤ c0 * a + 4 * c0 * ‖y - C (α i)‖ + (A + 1) * Real.log a
      + (A + 1) * ‖y - C (α i)‖ / a := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have A0' := hT.1
  have c00 : 0 ≤ c0 := by unfold c0; norm_num
  set D := ‖y - C (α i)‖ with hD
  have D0 : 0 ≤ D := norm_nonneg _
  have x1 : 0 ≤ (A + 1) * Real.log a := mul_nonneg (by linarith) (by linarith)
  have x2 : 0 ≤ (A + 1) * D / a := div_nonneg (mul_nonneg (by linarith) D0) a0.le
  have x3 : 0 ≤ c0 * a := mul_nonneg c00 a0.le
  have x4 : 0 ≤ c0 * D := mul_nonneg c00 D0
  unfold bet
  split_ifs with h
  · have hDi : ‖y - C i‖ = D := by rw [hD, h]
    cases hv : v i with
    | plain => change (0 : ℝ) ≤ _; linarith
    | front =>
      have := betaO_front hT B C i y
      rw [hDi] at this
      linarith
    | lat j =>
      have := betaO_lat hT B C i j y
      rw [hDi] at this
      have E : max (exc (C i) (C j) a y) 0 ≤ 2 * D := by
        refine max_le ?_ (by linarith)
        have h1 := norm_sub_le_norm_sub_add_norm_sub y (C i) (C j)
        have h2 : ‖C i - C j‖ ≤ a := by
          by_cases hij : i = j
          · rw [hij, sub_self, norm_zero]; exact a0.le
          · exact (hC i j hij).le
        unfold exc
        rw [hDi] at h1 ⊢
        linarith
      have := mul_le_mul_of_nonneg_left E c00
      linarith
  · cases hv : v i with
    | plain => change (0 : ℝ) ≤ _; linarith
    | front =>
      have := betaW_front hT B C (α i) y
      rw [← hD] at this
      linarith
    | lat l =>
      have := betaW_lat hT B C (α i) l y
      rw [← hD] at this
      have : c0 * (if α i = l then 0 else a) ≤ c0 * a := by
        refine mul_le_mul_of_nonneg_left ?_ c00
        split_ifs
        · exact a0.le
        · exact le_rfl
      linarith

/-! ### The factors of the channels -/

/-- The loss of the factors, (6.11). -/
def FacOK (n : ℕ) (c : Ch) (A : ℝ) : Prop := 0 ≤ A ∧ ∀ᶠ a in atTop, ∀ C : Fin n → E3,
  Equi a C → ∀ k ≤ n, ∀ (i : Fin n) (v : Ver n) (y : E3),
    logO c C a k i v y ≤ -‖y - C i‖ + betaO C a i v y + A * Real.log a + A * ‖y - C i‖ / a ∧
    logQ c C a k i v y ≤ -a - ‖y - C i‖ + betaW C a i v y + A * Real.log a + A * ‖y - C i‖ / a

/-- The loss of the factors has a constant. -/
theorem exists_FacOK (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∃ A, FacOK n c A := by
  obtain ⟨A, h⟩ := factor_le hn c h1 h3
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with a ha a1 C hC k hk i v y
  have l0 := Real.log_nonneg a1
  have m1 := mul_le_mul_of_nonneg_right (le_max_left A 0) l0
  have m2 : A * ‖y - C i‖ / a ≤ max A 0 * ‖y - C i‖ / a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A 0) (norm_nonneg _))
      (by linarith)
  obtain ⟨o, w⟩ := ha C hC k hk i v y
  exact ⟨by linarith, by linarith⟩

/-- There are at most `n` wrong electrons. -/
theorem nw_le (α : Fin n → Fin n) : nw α ≤ n := by
  unfold nw
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])

/-- The exponent without `β` and losses. -/
def tb (C : Fin n → E3) (a : ℝ) (p q : Fin n) (α : Fin n → Fin n) (i : Fin n) (y : E3) : ℝ :=
  (if α i = i then -2 * ‖y - C i‖ else -2 * (a + ‖y - C (α i)‖)) + om C p q i y

/-- The exponent of one electron, with the losses of (6.11). -/
theorem ev_le {c : Ch} {A a : ℝ} {C : Fin n → E3} {p q : Fin n}
    (h : ∀ k ≤ n, ∀ (i : Fin n) (v : Ver n) (y : E3),
      logO c C a k i v y ≤ -‖y - C i‖ + betaO C a i v y + A * Real.log a + A * ‖y - C i‖ / a ∧
      logQ c C a k i v y
        ≤ -a - ‖y - C i‖ + betaW C a i v y + A * Real.log a + A * ‖y - C i‖ / a)
    (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n) (y : E3) :
    ev c C a p q v α i y ≤ tb C a p q α i y + 2 * bet C a v α i y + 2 * (A * Real.log a)
      + 2 * (A * ‖y - C (α i)‖ / a) := by
  unfold ev Fx tb bet
  split_ifs with hi
  · have := (h (nw α) (nw_le α) i (v i) y).1
    rw [hi]
    linarith
  · have := (h (nw α) (nw_le α) (α i) (v i) y).2
    linarith

/-! ### The table of section 9.1 -/

section table

variable {C : Fin n → E3} {a : ℝ} {p q s i : Fin n} {α : Fin n → Fin n}

/-- `(i, s)` is one of `(p, q)`, `(q, p)`. -/
def Pair (p q i s : Fin n) : Prop := i = p ∧ s = q ∨ i = q ∧ s = p

/-- The part of `log ω` of a moving electron. -/
theorem om_pair (hpq : p ≠ q) (h : Pair p q i s) (y : E3) :
    om C p q i y = ‖y - C i‖ - ‖y - C s‖ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact om_p _ _ _ _
  · exact om_q _ hpq _

/-- The two moving electrons differ. -/
theorem Pair.ne (hpq : p ≠ q) (h : Pair p q i s) : i ≠ s := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hpq
  · exact hpq.symm

/-- A moving electron at its own nucleus. -/
theorem tb_own (hpq : p ≠ q) (h : Pair p q i s) (hi : α i = i) (y : E3) :
    tb C a p q α i y = -a - (‖y - C i‖ + ‖y - C s‖ - a) := by
  unfold tb
  rw [ite_eq_left hi, om_pair hpq h]; ring

/-- A moving electron at the nucleus of its partner. -/
theorem tb_partner (ha : 0 ≤ a) (hC : Equi a C) (hpq : p ≠ q) (h : Pair p q i s) (hi : α i = s)
    (y : E3) : tb C a p q α i y ≤ -a - 2 * ‖y - C s‖ := by
  have ne := h.ne hpq
  unfold tb
  rw [ite_eq_right (hi ▸ ne.symm), om_pair hpq h, hi]
  have h1 := norm_sub_le_norm_sub_add_norm_sub y (C s) (C i)
  rw [hC s i ne.symm] at h1
  linarith

/-- A moving electron at a third nucleus. -/
theorem tb_third (ha : 0 ≤ a) (hC : Equi a C) (hpq : p ≠ q) (h : Pair p q i s) (h1 : α i ≠ i)
    (h2 : α i ≠ s) (y : E3) : tb C a p q α i y ≤ -(3 / 2) * a - ‖y - C (α i)‖ := by
  have ne := h.ne hpq
  unfold tb
  rw [ite_eq_right h1, om_pair hpq h]
  set k := α i
  have t1 := norm_sub_le_norm_sub_add_norm_sub y (C k) (C i)
  rw [hC k i h1] at t1
  have t2 := norm_sub_le_norm_sub_add_norm_sub (C s) y (C k)
  rw [norm_sub_rev (C s) y, hC s k (Ne.symm h2)] at t2
  have t3 := norm_sub_le_norm_sub_add_norm_sub y (C s) (C i)
  rw [hC s i ne.symm] at t3
  linarith

/-- Another electron at its own nucleus. -/
theorem tb_other (h : i ∈ others p q) (y : E3) (hi : α i = i) :
    tb C a p q α i y = -2 * ‖y - C i‖ := by
  unfold tb
  rw [ite_eq_left hi, om_o C h, add_zero]

/-- Another electron at a wrong nucleus. -/
theorem tb_other' (h : i ∈ others p q) (y : E3) (hi : α i ≠ i) :
    tb C a p q α i y = -2 * a - 2 * ‖y - C (α i)‖ := by
  unfold tb
  rw [ite_eq_right hi, om_o C h]; ring

/-- A moving electron, roughly: at most `-(9/10) a` and some decay. -/
theorem tb_moving (ha : 0 ≤ a) (hC : Equi a C) (hpq : p ≠ q) (h : Pair p q i s) (y : E3) :
    tb C a p q α i y ≤ -(9 / 10) * a - ‖y - C (α i)‖ / 10 := by
  have ne := h.ne hpq
  have n0 : 0 ≤ ‖y - C (α i)‖ := norm_nonneg _
  by_cases h1 : α i = i
  · rw [tb_own hpq h h1, h1]
    have t := norm_sub_le_norm_sub_add_norm_sub y (C s) (C i)
    rw [hC s i ne.symm] at t
    have u := norm_sub_le_norm_sub_add_norm_sub (C i) y (C s)
    rw [norm_sub_rev (C i) y, hC i s ne] at u
    linarith
  by_cases h2 : α i = s
  · have := tb_partner ha hC hpq h h2 y
    rw [h2] at n0 ⊢
    linarith
  · have := tb_third ha hC hpq h h1 h2 y
    linarith

/-- Another electron: some decay. -/
theorem tb_rest (ha : 0 ≤ a) (h : i ∈ others p q) (y : E3) :
    tb C a p q α i y ≤ -‖y - C (α i)‖ / 10 := by
  have n0 : 0 ≤ ‖y - C (α i)‖ := norm_nonneg _
  by_cases h1 : α i = i
  · rw [tb_other h y h1, h1]
    rw [h1] at n0
    linarith
  · rw [tb_other' h y h1]
    linarith

end table

/-! ### The integral of an exponential majorant -/

/-- The integral of a slowly decaying exponential. -/
theorem Wint_scale {a : ℝ} (ha : 0 < a) : Wint (1 / a) = ENNReal.ofReal (a ^ 3) * Wint 1 := by
  set f : E3 → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(1 * ‖y‖))) with hf
  have fm : Measurable f :=
    (by fun_prop : Continuous fun y : E3 => Real.exp (-(1 * ‖y‖))).measurable.ennreal_ofReal
  have e : ∀ y : E3, ENNReal.ofReal (Real.exp (-(1 / a * ‖y‖))) = f (a⁻¹ • y) := by
    intro y
    simp only [hf, one_mul, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, one_div]
  unfold Wint
  rw [lintegral_congr e, ← lintegral_map fm (measurable_const_smul a⁻¹),
    Measure.map_addHaar_smul volume (inv_ne_zero ha.ne'), lintegral_smul_measure, smul_eq_mul]
  congr 2
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ha 3)]

/-- The decaying weight. -/
def dec (C : Fin n → E3) (a : ℝ) (α : Fin n → Fin n) (x : Pos n) : ℝ :=
  ∏ i, Real.exp (-‖x i - C (α i)‖ / a)

/-- The decaying weight is positive. -/
theorem dec_pos (C : Fin n → E3) (a : ℝ) (α : Fin n → Fin n) (x : Pos n) : 0 < dec C a α x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

/-- The decaying weight is measurable. -/
theorem measurable_dec (C : Fin n → E3) (a : ℝ) (α : Fin n → Fin n) :
    Measurable (fun x : Pos n => ENNReal.ofReal (dec C a α x)) := by
  refine Continuous.measurable ?_ |>.ennreal_ofReal
  unfold dec
  exact continuous_finsetProd _ fun i _ => by fun_prop

/-- The integral of the decaying weight. -/
theorem lintegral_dec (hn : n = 2 ∨ n = 3) {a : ℝ} (ha : 1 ≤ a) (C : Fin n → E3)
    (α : Fin n → Fin n) :
    ∫⁻ x : Pos n, ENNReal.ofReal (dec C a α x) ≤ ENNReal.ofReal (a ^ 9) * Wb := by
  have a0 : 0 < a := by linarith
  have e : ∀ x : Pos n, ENNReal.ofReal (dec C a α x)
      = ∏ i, ENNReal.ofReal (Real.exp (-(1 / a * ‖x i - C (α i)‖))) := by
    intro x
    unfold dec
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    ring
  rw [lintegral_congr e, lintegral_pi_prod n
    (fun i y => ENNReal.ofReal (Real.exp (-(1 / a * ‖y - C (α i)‖))))
    fun i => (by fun_prop : Continuous fun y : E3 =>
      Real.exp (-(1 / a * ‖y - C (α i)‖))).measurable.ennreal_ofReal]
  simp only [lintegral_expc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Wint_scale a0]
  have n3 : n ≤ 3 := by omega
  rw [mul_pow]
  refine mul_le_mul' ?_ ?_
  · rw [← ENNReal.ofReal_pow (pow_nonneg a0.le 3), ← pow_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ ha (by omega))
  · exact (pow_le_pow_left₀ zero_le le_add_self _).trans (pow_le_pow_right₀ le_self_add n3)

/-- A channel with an exponential majorant. -/
theorem maj_dec (hn : n = 2 ∨ n = 3) {a : ℝ} (ha : 1 ≤ a) {c : Ch} {C : Fin n → E3}
    {p q : Fin n} {v : Fin n → Ver n} {α : Fin n → Fin n} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, |slab C a p q x| ≤ 2 → Ychan c C a v α x ^ 2 * omg C p q x ≤ K * dec C a α x) :
    Maj C a p q (Ychan c C a v α) (ENNReal.ofReal (K * a ^ 9) * Wb) := by
  refine ⟨fun x => ENNReal.ofReal K * ENNReal.ofReal (dec C a α x),
    (measurable_dec C a α).const_mul _, fun x hs => ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (h x hs)).trans_eq (ENNReal.ofReal_mul hK)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK, mul_assoc]
    exact mul_le_mul_right (lintegral_dec hn ha C α) _

/-! ### The negligible classes -/

/-- `pref ≤ C₈³ a¹²`. -/
theorem pref_le {A a : ℝ} (hA : 0 ≤ A) (B : BigY A a) {c : Ch} (h8 : 1 ≤ c.C8)
    (hn : n = 2 ∨ n = 3) (α : Fin n → Fin n) : 0 ≤ pref c a α ∧ pref c a α ≤ c.C8 ^ 3 * a ^ 12 := by
  have a100 := B.a100
  have a1 : 1 ≤ a := by linarith
  have a0 : 0 ≤ a := by linarith
  have m8 := B.m8
  have m4 := B.m4
  have lA := B.log
  have la := B.loga
  have l1 : 1 ≤ Real.log a := by linarith
  have k3 : nw α ≤ 3 := (nw_le α).trans (by omega)
  have b1 : 1 ≤ c.C8 * a * mm a * Real.log a :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h8 a1) (by linarith)) l1
  have b2 : c.C8 * a * mm a * Real.log a ≤ c.C8 * a ^ 3 := by
    have : mm a * Real.log a ≤ a * a := mul_le_mul (by linarith) (by linarith)
      (by linarith) a0
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ c.C8 * a from mul_nonneg (by linarith) a0)
    nlinarith
  have e3 : nw α * (nw α - 1) / 2 ≤ 3 := by
    refine Nat.div_le_of_le_mul ?_
    have k2 : nw α - 1 ≤ 2 := by omega
    exact (mul_le_mul' k3 k2).trans (by norm_num)
  unfold pref
  refine ⟨mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg a0 _), ?_⟩
  have p1 : (c.C8 * a * mm a * Real.log a) ^ nw α ≤ (c.C8 * a ^ 3) ^ 3 :=
    (pow_le_pow_right₀ b1 k3).trans (pow_le_pow_left₀ (by linarith) b2 3)
  have p2 := pow_le_pow_right₀ a1 e3
  have := mul_le_mul p1 p2 (pow_nonneg a0 _)
    (pow_nonneg (mul_nonneg (by linarith) (pow_nonneg a0 3)) 3)
  exact this.trans_eq (by ring)

/-- The negligible classes and regions: the exponent beats `e^(-2a)`. -/
theorem neg_point (hn : n = 2 ∨ n = 3) {c : Ch} (h8 : 1 ≤ c.C8) {A A' : ℝ} (hT : TauOK A)
    (hF : FacOK n c A') : ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ (p q : Fin n),
    p ≠ q → ∀ (v : Fin n → Ver n) (α : Fin n → Fin n) (x : Pos n),
    ∑ i, tb C a p q α i (x i) ≤ -(51 / 25) * a - ∑ i, ‖x i - C (α i)‖ / 20 + 2 →
      Ychan c C a v α x ^ 2 * omg C p q x
        ≤ Real.exp (-2 * a - 9 * Real.log a) * dec C a α x := by
  have A0' := hT.1
  have A'0 := hF.1
  set E := A' + (A + 1) with hE
  have E0 : 0 ≤ E := by linarith
  have l8 : 0 ≤ Real.log c.C8 := Real.log_nonneg h8
  filter_upwards [hF.2, eventually_bigY A,
    Real.tendsto_log_atTop.eventually_ge_atTop (6 * Real.log c.C8 + 2),
    ev_log (50 * (34 + 6 * E)) one_pos,
    eventually_ge_atTop (40 * (2 * E + 1))] with a hf B lc la aE C hC p q hpq v α x htb
  rw [Real.rpow_one] at la
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have l0 : 0 ≤ Real.log a := by linarith
  have c00 : 0 ≤ c0 := by unfold c0; norm_num
  have one : ∀ i : Fin n, ev c C a p q v α i (x i)
      ≤ tb C a p q α i (x i) + (2 * c0 * a + 2 * (E * Real.log a))
        + (8 * c0 + 2 * E / a) * ‖x i - C (α i)‖ := by
    intro i
    have h1 := ev_le (p := p) (q := q) (hf C hC) v α i (x i)
    have h2 := bet_le hT B hC v α i (x i)
    have e : (8 * c0 + 2 * E / a) * ‖x i - C (α i)‖ = 8 * c0 * ‖x i - C (α i)‖
        + 2 * (A' * ‖x i - C (α i)‖ / a) + 2 * ((A + 1) * ‖x i - C (α i)‖ / a) := by
      rw [hE]; ring
    have e2 : E * Real.log a = A' * Real.log a + (A + 1) * Real.log a := by rw [hE]; ring
    linarith
  have sumle := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at sumle
  rw [← Finset.sum_div] at htb
  set S := ∑ i, ‖x i - C (α i)‖ with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have n3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
  have k0 : 0 ≤ 2 * c0 * a + 2 * (E * Real.log a) :=
    add_nonneg (mul_nonneg (by linarith) a0.le) (mul_nonneg zero_le_two (mul_nonneg E0 l0))
  have s3 := mul_le_mul_of_nonneg_right n3 k0
  have coef : 8 * c0 + 2 * E / a ≤ 1 / 20 - 1 / a := by
    have h1 : (2 * E + 1) / a ≤ 1 / 40 := by
      rw [div_le_iff₀ a0]; linarith
    have e : (2 * E + 1) / a = 2 * E / a + 1 / a := by ring
    have : 8 * c0 ≤ 1 / 40 := by unfold c0; norm_num
    linarith
  have s4 := mul_le_mul_of_nonneg_right coef S0
  have pl := pref_le (n := n) A0' B h8 hn α
  have pl2 : pref c a α ^ 2 ≤ Real.exp (6 * Real.log c.C8 + 24 * Real.log a) := by
    refine (pow_le_pow_left₀ pl.1 pl.2 2).trans_eq ?_
    have C80 : 0 < c.C8 := by linarith
    rw [Real.exp_add, show (6 : ℝ) * Real.log c.C8 = ((6 : ℕ) : ℝ) * Real.log c.C8 by norm_num,
      show (24 : ℝ) * Real.log a = ((24 : ℕ) : ℝ) * Real.log a by norm_num,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log C80, Real.exp_log a0]
    ring
  have dd : dec C a α x = Real.exp (-S / a) := by
    unfold dec
    rw [← Real.exp_sum, hS, ← Finset.sum_neg_distrib, Finset.sum_div]
  rw [sq_eq c C a hpq, dd, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right pl2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have c6 : 6 * c0 ≤ 1 / 100 := by unfold c0; norm_num
  have c6a := mul_le_mul_of_nonneg_right c6 a0.le
  have e1 : -S / a = -(1 / a * S) := by ring
  have e2 : (1 / 20 - 1 / a) * S = S / 20 - 1 / a * S := by ring
  rw [e1]
  linarith

end Slab
end Results.Exchange
