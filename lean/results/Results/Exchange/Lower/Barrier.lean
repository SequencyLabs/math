import Results.Exchange.Lower.Region
import Results.Exchange.Lower.Pieces

/-! Package B17, "Lower": the barriers beat the main term near the boundary of `Ω`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N

namespace Results.Exchange.Low

variable {n : ℕ}

/-- The barrier `S_p` of the electron `p`, with partner nucleus `q`. -/
def Sb (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (Gb (C q) a p x)

/-- The main term. -/
def Mt (C5 : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (hfun C a p q x - Kcor C5 C a p q x)

/-- `z` as main term minus barriers. -/
theorem lowF_eq (c : Ch) (C5 K : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    lowF c C5 K C a p q x
      = Mt C5 C a p q x - barr c K C a p q x - (Sb C a p q x + Sb C a q p x) := by
  unfold lowF Mt Sb Gb
  ring

/-- `U > 0`. -/
theorem Uprod_pos (C : Fin n → E3) (x : Pos n) : 0 < Uprod C x := by
  unfold Uprod hyd
  exact Finset.prod_pos fun i _ => div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos)

/-- `σ ≥ 0`. -/
theorem sig_nonneg (t : ℝ) : 0 ≤ sig t := by
  unfold sig
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · push Not at h0 h1
    refine mul_nonneg (pow_nonneg h0.le 3) ?_
    nlinarith [sq_nonneg (t - 5 / 4)]

/-- The exponents of own electrons are not negative. -/
theorem betaO_nonneg {a A K : ℝ} (L : Lg a A K) {C : Fin n → E3} (hC : Equi a C) (i : Fin n)
    {v : Ver n} (hv : v ≠ .lat i) (y : E3) : 0 ≤ betaO C a i v y := by
  have hc0 : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
  have hR := L.R0_ge
  have htau : 0 ≤ tau (R0 a) ‖y - C i‖ := tau_nonneg' L.R0_ge (norm_nonneg _)
  cases v with
  | plain => exact le_rfl
  | front => exact mul_nonneg hc0 htau
  | lat j =>
    have hij : i ≠ j := fun h => hv (by rw [h])
    have hexc : 0 ≤ exc (C i) (C j) a y := by
      have h := norm_sub_le_norm_sub_add_norm_sub (C i) y (C j)
      rw [hC i j hij, norm_sub_rev (C i) y] at h
      unfold exc
      linarith
    refine add_nonneg (mul_nonneg (mul_nonneg hc0 hexc) (sig_nonneg _))
      (intervalIntegral.integral_nonneg htau fun t ht => ?_)
    unfold kl1
    have : 0 ≤ t + R0 a := by linarith [ht.1]
    exact mul_nonneg (mul_nonneg (by norm_num) hc0)
      (add_nonneg (div_nonneg zero_le_one this) (div_nonneg zero_le_one (Real.sqrt_nonneg _)))

/-- The bound of `chan_id_ge`. -/
def IdGe (c : Ch) (C : Fin n → E3) (a b : ℝ) : Prop :=
  ∀ (v : Fin n → Ver n) (p q : Fin n), p ≠ q → ∀ x,
    b * Uprod C x * Real.exp (∑ i, betaO C a i (v i) (x i)
        - Real.log ((1 + xij (C p) (C q) a (stars C a x p)) / (1 + 2 * a))
        - Real.log ((1 + xij (C q) (C p) a (stars C a x q)) / (1 + 2 * a)))
      ≤ Ychan c C a v id x ∧ Ychan c C a v id x ≤ Yfun c C a v x

section
variable {a A K b : ℝ} {c : Ch} {C : Fin n → E3} {p q : Fin n}

/-- `Y` is at least `b U e^t`. -/
theorem Y_ge (L : Lg a A K) (hC : Equi a C) (hpq : p ≠ q) (hb : 0 < b) (hY : IdGe c C a b)
    (v : Fin n → Ver n) (x : Pos n) {t : ℝ} (ht : t ≤ ∑ i, betaO C a i (v i) (x i)) :
    b * Uprod C x * Real.exp t ≤ Yfun c C a v x := by
  obtain ⟨h1, h2⟩ := hY v p q hpq x
  refine le_trans ?_ (h1.trans h2)
  have ha := L.a0
  have hlog : ∀ u w : Fin n, u ≠ w →
      Real.log ((1 + xij (C u) (C w) a (stars C a x u)) / (1 + 2 * a)) ≤ 0 := fun u w huw => by
    obtain ⟨g0, g1⟩ := xij_mem (hC u w huw) (stars C a x u)
    exact Real.log_nonpos (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith))
  have l1 := hlog p q hpq
  have l2 := hlog q p hpq.symm
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ?_
  exact mul_nonneg hb.le (Uprod_pos C x).le

/-- `Y ≥ 0`. -/
theorem Y_nonneg (L : Lg a A K) (hC : Equi a C) (hpq : p ≠ q) (hb : 0 < b) (hY : IdGe c C a b)
    (v : Fin n → Ver n) (x : Pos n) : 0 ≤ Yfun c C a v x := by
  refine le_trans ?_ (Y_ge L hC hpq hb hY v x le_rfl)
  exact mul_nonneg (mul_nonneg hb.le (Uprod_pos C x).le) (Real.exp_pos _).le

/-- The front version fits. -/
theorem vfr_ok (i : Fin n) : vfr p q i ≠ .lat i := by unfold vfr; split <;> simp
/-- The front version for one electron fits. -/
theorem vone_ok (j i : Fin n) : vone j i ≠ .lat i := by unfold vone; split <;> simp
/-- The lateral version fits. -/
theorem vlat_ok (hpq : p ≠ q) (i : Fin n) : vlat p q i ≠ .lat i := by
  unfold vlat
  split
  next h => subst h; intro hc; exact hpq (Ver.lat.inj hc).symm
  next h => simp

/-- A piece `w·Y` that is large. -/
theorem piece_gt (L : Lg a A K) (hC : Equi a C) (hpq : p ≠ q) (hb : 0 < b)
    (hbA : -Real.log b ≤ A) (hY : IdGe c C a b) (v : Fin n → Ver n) (x : Pos n) {s t : ℝ}
    (ht : t ≤ ∑ i, betaO C a i (v i) (x i)) (hst : 2 * Real.log a + 2 * A + 1 < s + t) :
    Uprod C x * Real.exp (2 * Real.log a + A + 1) < Real.exp s * Yfun c C a v x := by
  have h := mul_le_mul_of_nonneg_left (Y_ge L hC hpq hb hY v x ht) (Real.exp_pos s).le
  refine lt_of_lt_of_le ?_ h
  have e : Real.exp s * (b * Uprod C x * Real.exp t)
      = Uprod C x * Real.exp (s + t + Real.log b) := by
    rw [Real.exp_add (s + t), Real.exp_log hb, Real.exp_add]; ring
  rw [e]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (Uprod_pos C x)

/-- The part of `Ω` where `z` can be positive, closed version. -/
structure Deep (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : Prop where
  mp : 3 * mm a / 2 ≤ ‖x p - C q‖
  mq : 3 * mm a / 2 ≤ ‖x q - C p‖
  ep : exc (C p) (C q) a (x p) ≤ 3 * Lam a / 4
  eq : exc (C q) (C p) a (x q) ≤ 3 * Lam a / 4
  t : ti C a p x + ti C a q x ≤ a + 4 * K * Real.log a
  third : ∀ i, i ≠ p → i ≠ q → ti C a i x ≤ 4 * K * Real.log a

/-- Where the barriers do not exceed the main term, the point is deep inside `Ω`. -/
theorem deep (L : Lg a A K) (hC : Equi a C) (hpq : p ≠ q) (hb : 0 < b) (hbA : -Real.log b ≤ A)
    (hY : IdGe c C a b) {C5 : ℝ} {x : Pos n}
    (hM : Mt C5 C a p q x ≤ Uprod C x * Real.exp (2 * Real.log a + A + 1))
    (h0 : 0 ≤ lowF c C5 K C a p q x) : Deep C a K p q x := by
  have ha := L.a0
  have hA := L.hA
  have hAl := L.hAl
  have hl := L.hlog
  have hK := L.hK
  have hc0 : c0 = 1 / 40000 := rfl
  have hw : ∀ v : Fin n → Ver n, 0 ≤ Yfun c C a v x := fun v => Y_nonneg L hC hpq hb hY v x
  have hrp : a ^ (-c0 * K) = Real.exp (-c0 * K * Real.log a) := by
    rw [Real.rpow_def_of_pos ha]; ring_nf
  have hS : ∀ u w : Fin n, 0 ≤ Sb C a u w x := fun u w =>
    mul_nonneg (Uprod_pos C x).le (Real.exp_pos _).le
  -- the five kinds of pieces
  set t1 := a ^ (-c0 * K) * Real.exp (-c0 * a) * Yfun c C a (vfr p q) x with e1
  set t2 := Real.exp (-c0 * Lam a / 4) * Yfun c C a (vlat p q) x with e2
  set t3 := Real.exp (-c0 * Lam a / 4) * Yfun c C a (vlat q p) x with e3
  set t4 := ∑ i ∈ (Finset.univ.erase p).erase q, a ^ (-c0 * K) * Yfun c C a (vone i) x with e4
  have n1 : 0 ≤ t1 := mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le) (hw _)
  have n2 : 0 ≤ t2 := mul_nonneg (Real.exp_pos _).le (hw _)
  have n3 : 0 ≤ t3 := mul_nonneg (Real.exp_pos _).le (hw _)
  have n4' : ∀ i ∈ (Finset.univ.erase p).erase q, 0 ≤ a ^ (-c0 * K) * Yfun c C a (vone i) x :=
    fun i _ => mul_nonneg (Real.rpow_nonneg ha.le _) (hw _)
  have n4 : 0 ≤ t4 := Finset.sum_nonneg n4'
  have eb : barr c K C a p q x = t1 + (t2 + t3) + t4 := by
    unfold barr
    rw [e2, e3, ← mul_add]
  have hsum : t1 + t2 + t3 + t4 + Sb C a p q x + Sb C a q p x
      ≤ Uprod C x * Real.exp (2 * Real.log a + A + 1) := by
    rw [lowF_eq, eb] at h0
    linarith
  have sp := hS p q
  have sq := hS q p
  have small : ∀ P : ℝ, Uprod C x * Real.exp (2 * Real.log a + A + 1) < P →
      P ≤ t1 + t2 + t3 + t4 + Sb C a p q x + Sb C a q p x → False := fun P h1 h2 =>
    absurd (h1.trans_le (h2.trans hsum)) (lt_irrefl _)
  have hbeta : ∀ (v : Fin n → Ver n), (∀ i, v i ≠ .lat i) → ∀ i ∈ Finset.univ,
      0 ≤ betaO C a i (v i) (x i) := fun v hv i _ => betaO_nonneg L hC i (hv i) _
  have hSgt : ∀ u w : Fin n, ‖x u - C w‖ < 3 * mm a / 2 →
      Uprod C x * Real.exp (2 * Real.log a + A + 1) < Sb C a u w x := fun u w h => by
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (Uprod_pos C x)
    have h1 := L.Lam_mm
    have h2 := L.hLam
    unfold Gb
    linarith
  have hlat : ∀ u w : Fin n, u ≠ w → 3 * Lam a / 4 < exc (C u) (C w) a (x u) →
      Uprod C x * Real.exp (2 * Real.log a + A + 1)
        < Real.exp (-c0 * Lam a / 4) * Yfun c C a (vlat u w) x := by
    intro u w huw h
    have hL := L.hLam
    have hr : 2 * R0 a ≤ ‖x u - C u‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (x u) (C u) (C w)
      rw [hC u w huw] at h1
      unfold exc at h
      unfold R0
      linarith
    have hsig : sig (‖x u - C u‖ / R0 a - 1) = 1 := by
      have hR := L.R0_ge
      have : 1 ≤ ‖x u - C u‖ / R0 a - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith
      unfold sig
      rw [ite_eq_right (by linarith), ite_eq_left this]
    refine piece_gt L hC hpq hb hbA hY (vlat u w) x
      (t := c0 * exc (C u) (C w) a (x u)) ?_ ?_
    · refine le_trans ?_ (Finset.single_le_sum (hbeta _ (vlat_ok huw)) (Finset.mem_univ u))
      have hv : vlat u w u = .lat w := by simp [vlat]
      rw [hv]
      change c0 * exc (C u) (C w) a (x u) ≤ c0 * exc (C u) (C w) a (x u)
        * sig (‖x u - C u‖ / R0 a - 1)
        + ∫ t in (0 : ℝ)..tau (R0 a) ‖x u - C u‖, kl1 a t
      rw [hsig, mul_one, le_add_iff_nonneg_right]
      refine intervalIntegral.integral_nonneg (tau_nonneg' L.R0_ge (norm_nonneg _))
        fun t ht => ?_
      have hR := L.R0_ge
      have h0' : 0 ≤ t + R0 a := by linarith [ht.1]
      unfold kl1
      exact mul_nonneg (mul_nonneg (by norm_num) (by rw [hc0]; norm_num))
        (add_nonneg (div_nonneg zero_le_one h0') (div_nonneg zero_le_one (Real.sqrt_nonneg _)))
    · rw [hc0]
      linarith
  have hcK : Real.log a ≤ c0 * K * Real.log a :=
    le_mul_of_one_le_left (by linarith) (by rw [hc0]; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h
    exact small _ (hSgt p q (not_le.1 h)) (by linarith)
  · by_contra h
    exact small _ (hSgt q p (not_le.1 h)) (by linarith)
  · by_contra h
    exact small _ (hlat p q hpq (not_le.1 h)) (by rw [← e2]; linarith)
  · by_contra h
    exact small _ (hlat q p hpq.symm (not_le.1 h)) (by rw [← e3]; linarith)
  · by_contra h
    push Not at h
    have h1 : Uprod C x * Real.exp (2 * Real.log a + A + 1) < t1 := by
      rw [e1, hrp, ← Real.exp_add]
      refine piece_gt L hC hpq hb hbA hY (vfr p q) x
        (t := c0 * (ti C a p x + ti C a q x)) ?_ ?_
      · have hp : betaO C a p (vfr p q p) (x p) = c0 * ti C a p x := by
          have : vfr p q p = .front := by simp [vfr]
          rw [this]; rfl
        have hq : betaO C a q (vfr p q q) (x q) = c0 * ti C a q x := by
          have : vfr p q q = .front := by simp [vfr]
          rw [this]; rfl
        rw [mul_add, ← hp, ← hq,
          ← Finset.sum_pair (f := fun i => betaO C a i (vfr p q i) (x i)) hpq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i hi _ => hbeta _ vfr_ok i hi
      · have h2 := mul_lt_mul_of_pos_left h (show 0 < c0 by rw [hc0]; norm_num)
        have e : c0 * (a + 4 * K * Real.log a) = c0 * a + 4 * (c0 * K * Real.log a) := by ring
        have e' : -c0 * K * Real.log a + -c0 * a = -(c0 * K * Real.log a) - c0 * a := by ring
        rw [e', mul_add c0 (ti C a p x)]
        rw [e, mul_add c0 (ti C a p x)] at h2
        linarith
    exact small _ h1 (by linarith)
  · intro i hp hq
    by_contra h
    push Not at h
    have hi : i ∈ (Finset.univ.erase p).erase q :=
      Finset.mem_erase.2 ⟨hq, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩⟩
    have h1 : Uprod C x * Real.exp (2 * Real.log a + A + 1)
        < a ^ (-c0 * K) * Yfun c C a (vone i) x := by
      rw [hrp]
      refine piece_gt L hC hpq hb hbA hY (vone i) x (t := c0 * ti C a i x) ?_ ?_
      · have hv : betaO C a i (vone i i) (x i) = c0 * ti C a i x := by
          have : vone i i = .front := by simp [vone]
          rw [this]; rfl
        rw [← hv]
        exact Finset.single_le_sum (hbeta _ (vone_ok i)) (Finset.mem_univ i)
      · have h2 := mul_lt_mul_of_pos_left h (show 0 < c0 by rw [hc0]; norm_num)
        have e : c0 * (4 * K * Real.log a) = 4 * (c0 * K * Real.log a) := by ring
        have e' : -c0 * K * Real.log a = -(c0 * K * Real.log a) := by ring
        rw [e']
        rw [e] at h2
        linarith
    have h2 : a ^ (-c0 * K) * Yfun c C a (vone i) x ≤ t4 :=
      Finset.single_le_sum n4' hi
    exact small _ h1 (by linarith)

end

end Results.Exchange.Low
