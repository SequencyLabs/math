import Results.Exchange.Upper.Size

/-! The barriers pay the cost of the cut-off, layer by layer. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

variable {At K C5 a : ℝ} {C : Fin n → E3} {p q : Fin n}

/-- The cost of the cut-off is at most what the barriers give. -/
theorem pay (F : Fix At K C5 a C p q) {c : Ch} {b Af E : ℝ} (h3 : 1 ≤ c.C3) (hb : 0 < b)
    {MF C4 : ℝ} (MF0 : 0 ≤ MF) (hMF : MF = 1000000 * (2 * Af ^ 2 * Real.exp 1))
    (hC4 : C4 = MF * 160 / (3 * c.C3 * b))
    (hbig : 4 * MF / b ≤ a ^ (5 / 6 : ℝ)) (hbigLam : 320000 * Real.log a ≤ Lam a)
    {x : Pos n} (hx : x ∈ Zs C a K p q)
    (Qch : ∀ v : Fin n → Ver n, Vok v →
      A0 a / 4 * Yfun c C a v x ≤ Qo (pot1 C a) E (Yfun c C a v) x ∧
      ((∀ i, goodO C a i (x i)) →
        (∃ i j, j ≠ i ∧ a - mm a ≤ ‖x i - C i‖ ∧ ‖x i - C j‖ ≤ mm a) →
        3 * c.C3 / (80 * mm a) * Ychan c C a v id x ≤ Qo (pot1 C a) E (Yfun c C a v) x))
    (Ypos : ∀ v : Fin n → Ver n, Vok v → 0 < Yfun c C a v x)
    (Ylow : ∀ v : Fin n → Ver n, b * G0 C a p q x
      * Real.exp (∑ i, betaO C a i (v i) (x i)) ≤ Ychan c C a v id x
      ∧ Ychan c C a v id x ≤ Yfun c C a v x)
    (Φgen : Phm C5 C a p q x ≤ 2 * Af ^ 2 * Real.exp 1 * G0 C a p q x)
    (Φnear : ∀ i j : Fin n, (i = p ∧ j = q) ∨ (i = q ∧ j = p) → ‖x i - C j‖ ≤ mm a →
      Phm C5 C a p q x ≤ 2 * Af ^ 2 * √(mm a / a) * Real.exp 1 * G0 C a p q x) :
    Phm C5 C a p q x * (1000000 * layers C a K p q x)
      ≤ C4 * √(mm a / a) * Qo (pot1 C a) E (Yfun c C a (fun _ => .plain)) x
        + a ^ (-c0 * K) * Real.exp (-c0 * a) * Qo (pot1 C a) E (Yfun c C a (vfr p q)) x
        + Real.exp (-c0 * Lam a / 4) * Qo (pot1 C a) E (Yfun c C a (vlat p q)) x
        + Real.exp (-c0 * Lam a / 4) * Qo (pot1 C a) E (Yfun c C a (vlat q p)) x
        + ∑ i ∈ (Finset.univ.erase p).erase q,
          a ^ (-c0 * K) * Qo (pot1 C a) E (Yfun c C a (vone i)) x := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  have Z := inZ F.B F.T (by linarith [F.K30]) hx
  have hpq := F.hpq
  have hK30 := F.K30
  have C30 : 0 < c.C3 := by linarith
  have C40 : 0 ≤ C4 := by
    rw [hC4]; exact div_nonneg (by linarith) (by positivity)
  have A00 : 0 ≤ A0 a := Real.rpow_nonneg ha0.le _
  set V := pot1 C a with hV
  set k0 := C4 * √(mm a / a) with hk0
  set k1 := a ^ (-c0 * K) * Real.exp (-c0 * a) with hk1
  set k2 := Real.exp (-c0 * Lam a / 4) with hk2
  set k3 := a ^ (-c0 * K) with hk3
  have k00 : 0 ≤ k0 := mul_nonneg C40 (Real.sqrt_nonneg _)
  have k30 : 0 ≤ k3 := Real.rpow_nonneg ha0.le _
  have k10 : 0 ≤ k1 := mul_nonneg k30 (Real.exp_pos _).le
  have k20 : 0 ≤ k2 := (Real.exp_pos _).le
  set I := (Finset.univ.erase p).erase q with hI
  set Y0 := Yfun c C a (fun _ : Fin n => Ver.plain) with hY0
  have v0 : Vok (fun _ : Fin n => Ver.plain) := vok_const
  have v1 : Vok (vfr p q) := vok_vfr p q
  have v2 : Vok (vlat p q) := vok_vlat hpq
  have v3 : Vok (vlat q p) := vok_vlat (Ne.symm hpq)
  have q0 : ∀ v, Vok v → 0 ≤ Qo V E (Yfun c C a v) x := fun v hv =>
    le_trans (mul_nonneg (by linarith) (Ypos v hv).le) (Qch v hv).1
  have B00 : 0 ≤ k0 * Qo V E Y0 x := mul_nonneg k00 (q0 _ v0)
  have B10 : 0 ≤ k1 * Qo V E (Yfun c C a (vfr p q)) x := mul_nonneg k10 (q0 _ v1)
  have B40 : ∀ i, 0 ≤ k3 * Qo V E (Yfun c C a (vone i)) x := fun i =>
    mul_nonneg k30 (q0 _ (vok_vone i))
  set Φ := Phm C5 C a p q with hΦ
  set g := G0 C a p q x with hg
  set B0 := k0 * Qo V E Y0 x with hB0
  set B1 := k1 * Qo V E (Yfun c C a (vfr p q)) x with hB1
  have g00 : 0 < g := G0_pos C a p q x
  -- the large factors
  have big : MF ≤ A0 a / 4 * b * a ^ 2 := by
    have e : A0 a * a ^ 2 = a ^ (5 / 6 : ℝ) := by
      unfold A0
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
    have h := (div_le_iff₀ hb).1 hbig
    rw [← e] at h
    linear_combination h / 4
  have bar : ∀ v : Fin n → Ver n, Vok v → ∀ s t : ℝ, 0 ≤ s → t ≤ ∑ i, betaO C a i (v i) (x i) →
      MF ≤ A0 a / 4 * b * (s * Real.exp t) → Φ x * 1000000 ≤ s * Qo V E (Yfun c C a v) x := by
    intro v hv s t s0 ht hM'
    have h1 := (Ylow v).1.trans (Ylow v).2
    have h2 : b * g * Real.exp t ≤ Yfun c C a v x := by
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht) (mul_nonneg hb.le g00.le)
    have h3 := (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ A0 a / 4)).trans
      (Qch v hv).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 s0)
    refine (mul_le_mul_of_nonneg_right Φgen (by norm_num)).trans ?_
    have e : 2 * Af ^ 2 * Real.exp 1 * g * 1000000 = MF * g := by rw [hMF]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right hM' g00.le).trans (le_of_eq (by ring))
  have a2le : 1 ≤ a ^ 2 := one_le_pow₀ ha1
  -- the layers of `R`
  have LR : ∀ i j : Fin n, (i = p ∧ j = q) ∨ (i = q ∧ j = p) →
      Φ x * 1000000 * (chi (th1 C a i j x) / mm a) ≤ B0 / 2 := by
    intro i j hij
    unfold chi
    split_ifs with h
    swap
    · rw [zero_div, mul_zero]; linarith
    have hR : ‖x i - C j‖ ≤ mm a := by
      have := h.2
      unfold th1 at this
      rw [div_le_one (by linarith)] at this
      linarith
    have hc' : ‖C i - C j‖ = a := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hcpq, hcqp]
    have h48 := F.B.hL
    have ri : a - mm a ≤ ‖x i - C i‖ := by
      have t := norm_sub_le_norm_sub_add_norm_sub (C i) (x i) (C j)
      rw [norm_sub_rev (C i) (x i), hc'] at t
      linarith
    have good : ∀ k, goodO C a k (x k) := by
      intro k l hlk hl
      have xi : ∀ k l : Fin n, mm a / 2 ≤ ‖x k - C l‖ → exc (C k) (C l) a (x k) ≤ Lam a →
          1000 < xij (C k) (C l) a (x k) := by
        intro k l u w
        have e : xij (C k) (C l) a (x k)
            = 2 * ‖x k - C l‖ - exc (C k) (C l) a (x k) := by
          unfold xij exc; ring
        rw [e]
        linarith [Nm.Lge, Nm.Lm]
      have other : ∀ k k' l : Fin n, ‖C k - C k'‖ = a → ‖C k - C l‖ = a → ‖C l - C k'‖ = a →
          ‖x k - C l‖ ≤ mm a → exc (C k) (C k') a (x k) ≤ Lam a → False := by
        intro k k' l e1 e2 e3 u w
        have t1 := norm_sub_le_norm_sub_add_norm_sub (C k) (x k) (C l)
        have t2 := norm_sub_le_norm_sub_add_norm_sub (C l) (x k) (C k')
        rw [norm_sub_rev (C k) (x k), e2] at t1
        rw [norm_sub_rev (C l) (x k), e3] at t2
        unfold exc at w
        linarith [Nm.Lm, Nm.ma, Nm.Lge]
      obtain ⟨_, _, hxp, hxq, _, _⟩ := id hx
      by_cases hkp : k = p
      · subst hkp
        by_cases hlq : l = q
        · subst hlq; exact xi _ _ hx.1 hxp
        · exact (other k q l hcpq (F.eq k l (Ne.symm hlk)) (F.eq l q hlq) hl hxp).elim
      by_cases hkq : k = q
      · subst hkq
        by_cases hlp : l = p
        · subst hlp; exact xi _ _ hx.2.1 hxq
        · exact (other k p l hcqp (F.eq k l (Ne.symm hlk)) (F.eq l p hlp) hl hxq).elim
      exfalso
      have rk := Z.rk k hkp hkq
      have t := norm_sub_le_norm_sub_add_norm_sub (C k) (x k) (C l)
      rw [norm_sub_rev (C k) (x k), F.eq k l (Ne.symm hlk)] at t
      have : 100 * K * Real.log a ≤ mm a := F.B.hK
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) hl0, Nm.ma, Nm.Lge, Nm.Lm]
    have hji : j ≠ i := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Ne.symm hpq, hpq]
    have h2 := (Qch _ v0).2 good ⟨i, j, hji, ri, hR⟩
    rw [← hY0] at h2
    have h3 := (Ylow (fun _ => Ver.plain)).1
    have e0 : ∑ k : Fin n, betaO C a k Ver.plain (x k) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rw [e0, Real.exp_zero, mul_one] at h3
    have h4 : 3 * c.C3 / (80 * mm a) * (b * g) ≤ Qo V E Y0 x :=
      (mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith) (by linarith))).trans h2
    have h5' := mul_le_mul_of_nonneg_left h4 k00
    have h6 := Φnear i j hij hR
    set w := √(mm a / a) with hw
    have w0 : 0 ≤ w := Real.sqrt_nonneg _
    have e1 : k0 * (3 * c.C3 / (80 * mm a) * (b * g)) = 2 * (MF * w * g / mm a) := by
      rw [hk0, hC4]
      field_simp
      ring
    have e2 : 2 * Af ^ 2 * w * Real.exp 1 * g * 1000000 * (1 / mm a) = MF * w * g / mm a := by
      rw [hMF]; ring
    have h7 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h6 (by norm_num : (0 : ℝ) ≤ 1000000))
      (by positivity : (0 : ℝ) ≤ 1 / mm a)
    rw [e2] at h7
    rw [e1] at h5'
    linarith
  -- the layers of `E`
  have LE : ∀ i j : Fin n, i ≠ j → ‖C i - C j‖ = a → Vok (vlat i j) →
      Φ x * 1000000 * chi (th3 C a i j x)
        ≤ k2 * Qo V E (Yfun c C a (vlat i j)) x := by
    intro i j hij hc' hv
    unfold chi
    split_ifs with h
    swap
    · rw [mul_zero]; exact mul_nonneg k20 (q0 _ hv)
    rw [mul_one]
    have hE : Lam a / 2 ≤ exc (C i) (C j) a (x i) := by
      have := h.2
      unfold th3 at this
      rw [div_le_one (by linarith)] at this
      linarith
    have h48 := F.B.hL
    have rE : exc (C i) (C j) a (x i) ≤ 2 * ‖x i - C i‖ := by
      have t := norm_sub_le_norm_sub_add_norm_sub (x i) (C i) (C j)
      rw [hc'] at t
      unfold exc; linarith
    have ri : 2 * R0 a ≤ ‖x i - C i‖ := by
      have : R0 a = 3 * Real.log a := rfl
      linarith
    have beta : c0 * (Lam a / 2) ≤ ∑ k, betaO C a k (vlat i j k) (x k) := by
      have hz : ∀ k, k ≠ i → betaO C a k (vlat i j k) (x k) = 0 := by
        intro k hk
        unfold vlat
        rw [ite_eq_right hk]
        rfl
      rw [Finset.sum_eq_single i (fun k _ hk => hz k hk) (by simp)]
      have e : vlat i j i = .lat j := by unfold vlat; rw [ite_eq_left rfl]
      rw [e]
      have s1 : sig (‖x i - C i‖ / R0 a - 1) = 1 := by
        refine sig_high ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hR0]; linarith
      have t0 : 0 ≤ tau (R0 a) ‖x i - C i‖ :=
        (F.T (R0 a) ‖x i - C i‖ hR5 (norm_nonneg _)).1
      have I0 : 0 ≤ ∫ t in (0 : ℝ)..tau (R0 a) ‖x i - C i‖, kl1 a t := by
        refine intervalIntegral.integral_nonneg t0 fun t ht => ?_
        unfold kl1 c0
        have : 0 ≤ t + R0 a := by linarith [ht.1]
        positivity
      show _ ≤ c0 * exc (C i) (C j) a (x i) * sig (‖x i - C i‖ / R0 a - 1) + _
      rw [s1, mul_one]
      have := mul_le_mul_of_nonneg_left hE (by unfold c0; norm_num : (0 : ℝ) ≤ c0)
      linarith
    refine bar _ hv k2 _ k20 beta ?_
    have e : k2 * Real.exp (c0 * (Lam a / 2)) = Real.exp (c0 * Lam a / 4) := by
      rw [hk2, ← Real.exp_add]; congr 1; ring
    rw [e]
    have l2 : a ^ 2 ≤ Real.exp (c0 * Lam a / 4) := by
      have e2 : a ^ 2 = Real.exp (2 * Real.log a) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log ha0]
      rw [e2]
      refine Real.exp_le_exp.2 ?_
      have := hbigLam
      unfold c0; linarith
    exact big.trans (mul_le_mul_of_nonneg_left l2
      (mul_nonneg (by linarith) hb.le))
  -- the layers of the residence times
  have pw : ∀ t : ℝ, a ^ (-c0 * K) * Real.exp (c0 * t) = Real.exp (c0 * (t - K * Real.log a)) := by
    intro t
    rw [Real.rpow_def_of_pos ha0, ← Real.exp_add]
    congr 1; ring
  have l3 : a ^ 2 ≤ Real.exp (c0 * (3 * K * Real.log a)) := by
    have e2 : a ^ 2 = Real.exp (2 * Real.log a) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log ha0]
    rw [e2]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hK30 hl0
    unfold c0; linarith
  have L5 : Φ x * 1000000 * chi (th5 C a K p q x) ≤ B1 := by
    unfold chi
    split_ifs with h
    swap
    · rw [mul_zero]; exact B10
    rw [mul_one]
    have ht : a + 4 * K * Real.log a ≤ ti C a p x + ti C a q x := by
      have := h.2
      unfold th5 at this
      rw [div_le_one (by linarith)] at this
      linarith
    have beta : c0 * (a + 4 * K * Real.log a) ≤ ∑ k, betaO C a k (vfr p q k) (x k) := by
      have hz : ∀ k, k ≠ p ∧ k ≠ q → betaO C a k (vfr p q k) (x k) = 0 := by
        intro k hk
        unfold vfr
        rw [ite_eq_right (not_or.2 hk)]
        rfl
      rw [Finset.sum_eq_add p q hpq (fun k _ hk => hz k hk) (by simp) (by simp)]
      have e1 : vfr p q p = .front := by unfold vfr; rw [ite_eq_left (Or.inl rfl)]
      have e2 : vfr p q q = .front := by unfold vfr; rw [ite_eq_left (Or.inr rfl)]
      rw [e1, e2]
      show _ ≤ c0 * ti C a p x + c0 * ti C a q x
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ht (by unfold c0; norm_num)
    refine bar _ v1 k1 _ k10 beta (big.trans (mul_le_mul_of_nonneg_left
      (l3.trans (le_of_eq ?_)) (mul_nonneg (by linarith) hb.le)))
    rw [hk1, hk3, mul_right_comm (a ^ (-c0 * K)), pw, ← Real.exp_add]
    congr 1; ring
  have L6 : ∀ i ∈ I, Φ x * 1000000 * chi (th6 C a K i x)
      ≤ k3 * Qo V E (Yfun c C a (vone i)) x := by
    intro i _
    unfold chi
    split_ifs with h
    swap
    · rw [mul_zero]; exact B40 i
    rw [mul_one]
    have ht : 4 * K * Real.log a ≤ ti C a i x := by
      have := h.2
      unfold th6 at this
      rw [div_le_one (by linarith)] at this
      linarith
    have beta : c0 * (4 * K * Real.log a) ≤ ∑ k, betaO C a k (vone i k) (x k) := by
      have hz : ∀ k, k ≠ i → betaO C a k (vone i k) (x k) = 0 := by
        intro k hk
        unfold vone
        rw [ite_eq_right hk]
        rfl
      rw [Finset.sum_eq_single i (fun k _ hk => hz k hk) (by simp)]
      have e : vone i i = .front := by unfold vone; rw [ite_eq_left rfl]
      rw [e]
      exact mul_le_mul_of_nonneg_left ht (by unfold c0; norm_num)
    refine bar _ (vok_vone i) k3 _ k30 beta (big.trans (mul_le_mul_of_nonneg_left
      (l3.trans (le_of_eq ?_)) (mul_nonneg (by linarith) hb.le)))
    rw [hk3, pw]
    congr 1; ring
  have e : Φ x * (1000000 * layers C a K p q x)
      = Φ x * 1000000 * (chi (th1 C a p q x) / mm a)
      + Φ x * 1000000 * (chi (th1 C a q p x) / mm a)
      + Φ x * 1000000 * chi (th3 C a p q x)
      + Φ x * 1000000 * chi (th3 C a q p x)
      + Φ x * 1000000 * chi (th5 C a K p q x)
      + ∑ i ∈ I, Φ x * 1000000 * chi (th6 C a K i x) := by
    unfold layers
    rw [← hI, ← Finset.mul_sum]
    ring
  rw [e]
  have r1 := LR p q (Or.inl ⟨rfl, rfl⟩)
  have r2 := LR q p (Or.inr ⟨rfl, rfl⟩)
  have r3 := LE p q hpq hcpq v2
  have r4 := LE q p (Ne.symm hpq) hcqp v3
  have r6 := Finset.sum_le_sum L6
  linarith

end Results.Exchange.Up
