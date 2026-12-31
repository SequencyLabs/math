import Results.Exchange.OneElectron.Residual

/-! Package B13, helpers: the wrong electron (Lemma 12). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange

variable {n : ℕ}

namespace OneE

/-- The version part of the slope of a wrong electron. -/
def sW : Ver n → ℝ
  | .plain => 0
  | .front => c0
  | .lat _ => 2 * c0

/-- `κ` of a wrong electron. -/
def kW (c : Ch) (a : ℝ) (k : ℕ) (v : Ver n) (t : ℝ) : ℝ :=
  (c.C1 / a + sW v) * t + k * Real.log (Pch n a t)

/-- The constant part of `log Q`. -/
def qc (a : ℝ) (j : Fin n) : Ver n → ℝ
  | .plain => -a
  | .front => -a + c0 * (a + R0 a + 2 * Real.log a)
  | .lat l => -a + c0 * ((if j = l then 0 else a) + 2 * R0 a) + 2000 * c0 * Real.log a

/-- `log Q` split into its parts. -/
theorem logQ_eq (c : Ch) (C : Fin n → E3) (a : ℝ) (k : ℕ) (j : Fin n) (v : Ver n) (z : E3) :
    logQ c C a k j v z = -‖z - C j‖ + (∑ l ∈ Finset.univ.erase j, -1 * cusp ‖z - C l‖
      + (kW c a k v (tau (R0 a) ‖z - C j‖) + qc a j v)) := by
  have e : ∑ l ∈ Finset.univ.erase j, -1 * cusp ‖z - C l‖
      = -∑ l ∈ Finset.univ.erase j, cusp ‖z - C l‖ := by
    rw [← Finset.mul_sum, neg_one_mul]
  rw [e]
  cases v <;> simp only [logQ, betaW, kW, sW, qc] <;> ring

/-- `κ` of a wrong electron is `C²` on `(-1, ∞)`. -/
theorem d2_kW (c : Ch) {a t : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n) (ht : -1 < t) :
    D2 (kW c a k v) t (c.C1 / a + sW v + k * lP1 n a t) (k * lP2 n a t) := by
  refine D2.of_open (k := kW c a k v) (k1 := fun t => c.C1 / a + sW v + k * lP1 n a t)
    (k2 := fun t => k * lP2 n a t) (s := Ioi (-1)) isOpen_Ioi (fun s hs => ?_)
    (fun s hs => ?_) ?_ ht
  · exact (((hasDerivAt_id s).const_mul (c.C1 / a + sW v)).add
      ((hasDerivAt_logP hn hB.a12 hs).1.const_mul (k : ℝ))).congr_deriv (by ring)
  · exact ((hasDerivAt_logP hn hB.a12 hs).2.const_mul (k : ℝ)).const_add _
  · have hP : ContinuousOn (Pch n a) (Ioi (-1)) := by
      have hq : Continuous fun s : ℝ => 1 + s / a ^ 2 :=
        continuous_const.add (continuous_id.div_const _)
      have : ContinuousOn (fun s : ℝ => 1 + s / (1 + s / a ^ 2) / (20000 * n)) (Ioi (-1)) :=
        continuousOn_const.add ((continuousOn_id.div hq.continuousOn fun s hs =>
          (Pch_pos hn hB.a12 hs).1.ne').div_const _)
      exact this
    have hP0 : ∀ s ∈ Ioi (-1 : ℝ), Pch n a s ≠ 0 := fun s hs =>
      (lt_of_lt_of_le (by norm_num) (Pch_pos hn hB.a12 hs).2).ne'
    have hl : ContinuousOn (lP1 n a) (Ioi (-1)) := fun s hs =>
      (hasDerivAt_logP hn hB.a12 hs).2.continuousAt.continuousWithinAt
    have hp : ContinuousOn (pP2 n a) (Ioi (-1)) := by
      have hq : Continuous fun s : ℝ => (1 + s / a ^ 2) ^ 3 :=
        (continuous_const.add (continuous_id.div_const _)).pow 3
      have : ContinuousOn (fun s : ℝ => -(2 / a ^ 2) / (1 + s / a ^ 2) ^ 3) (Ioi (-1)) :=
        ContinuousOn.div continuousOn_const hq.continuousOn fun s hs =>
          pow_ne_zero 3 (Pch_pos hn hB.a12 hs).1.ne'
      exact this.div_const _
    exact ((hp.div hP hP0).sub (hl.pow 2)).const_smul (k : ℝ)

/-- `slW` is the derivative. -/
theorem slW_eq (c : Ch) {a t : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n) (ht : -1 < t) :
    slW c a k v t = c.C1 / a + sW v + k * lP1 n a t := by
  unfold slW
  rw [(hasDerivAt_logP hn hB.a12 ht).1.deriv]
  cases v <;> simp only [sW] <;> ring

/-- The derivative of `slW`. -/
theorem deriv_slW (c : Ch) {a t : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n)
    (ht : -1 < t) : deriv (slW c a k v) t = k * lP2 n a t := by
  have e : slW c a k v =ᶠ[𝓝 t] fun s => c.C1 / a + sW v + k * lP1 n a s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using slW_eq c hB hn k v hs
  rw [e.deriv_eq]
  exact (((hasDerivAt_logP hn hB.a12 ht).2.const_mul (k : ℝ)).const_add _).deriv

/-- (6.4) for a wrong electron. -/
theorem slW_bounds (c : Ch) (h1 : 0 ≤ c.C1) {a : ℝ} (hB : Big a) (hC1 : c.C1 / a ≤ 1 / 10 ^ 6)
    (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) (v : Ver n) {t : ℝ} (ht : 0 ≤ t) :
    c.C1 / a ≤ slW c a k v t ∧ slW c a k v t ≤ 1 / 6400 ∧
      |deriv (slW c a k v) t| ≤ slW c a k v t / 6400 := by
  have ht' : -1 < t := lt_of_lt_of_le neg_one_lt_zero ht
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  obtain ⟨p1, p2, p3⟩ := lP_bounds (n := n) hn hB.a12 ht
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hkp : (k : ℝ) * lP1 n a t ≤ 1 / 20000 := by
    refine (mul_le_mul hkn p2 p1 hn0.le).trans (le_of_eq ?_)
    field_simp
  have hkp0 : 0 ≤ (k : ℝ) * lP1 n a t := mul_nonneg hk0 p1
  have hs : 0 ≤ sW v ∧ sW v ≤ 2 * c0 := by
    cases v <;> simp only [sW] <;> norm_num [c0]
  have hc : c0 = 1 / 40000 := rfl
  have h0 : 0 ≤ c.C1 / a := div_nonneg h1 ha.le
  have hlp : |(k : ℝ) * lP2 n a t| ≤ (k : ℝ) * lP1 n a t / 6400 := by
    rw [abs_mul, abs_of_nonneg hk0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (p3.trans (by linarith)) hk0
  rw [deriv_slW c hB hn k v ht', slW_eq c hB hn k v ht']
  rw [hc] at hs
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The part of one other nucleus: bounded from below together with its pole. -/
theorem cusp_part {ν e : E3} (hν : ‖ν‖ = 1) (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖(-1 : ℝ) • (cusp1 ρ • ν)‖ ≤ 1 ∧
      -5 ≤ Lq e ((-1 : ℝ) • (cusp1 ρ • ν)) (-1 * (cusp2 ρ + 2 * cusp1 ρ / ρ)) - 1 / ρ := by
  obtain ⟨c10, c11, c20, c21⟩ := cusp12_bounds hρ.le
  have ng : ‖(-1 : ℝ) • (cusp1 ρ • ν)‖ = cusp1 ρ := by
    rw [neg_one_smul, norm_neg, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg c10]
  refine ⟨ng.le.trans c11, ?_⟩
  have h1 : (1 - cusp1 ρ) / ρ ≤ 2 := by
    rw [div_le_iff₀ hρ]
    unfold cusp1
    split_ifs with h
    · nlinarith [mul_nonneg hρ.le (sq_nonneg (ρ - 3 / 4))]
    · linarith
  have h2 : ⟪e, (-1 : ℝ) • (cusp1 ρ • ν)⟫ ≥ -1 := by
    have := abs_real_inner_le_norm e ((-1 : ℝ) • (cusp1 ρ • ν))
    rw [he, one_mul, ng] at this
    linarith [(abs_le.1 this).1]
  have h3 : cusp1 ρ ^ 2 ≤ 1 := pow_le_one₀ c10 c11
  have e1 : Lq e ((-1 : ℝ) • (cusp1 ρ • ν)) (-1 * (cusp2 ρ + 2 * cusp1 ρ / ρ)) - 1 / ρ
      = ⟪e, (-1 : ℝ) • (cusp1 ρ • ν)⟫ + cusp2 ρ / 2 - cusp1 ρ ^ 2 / 2 - (1 - cusp1 ρ) / ρ := by
    unfold Lq
    rw [ng]; ring
  rw [e1]; linarith

/-- Beyond distance `1` the other nucleus has no part. -/
theorem cusp_part_far {ν : E3} {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (-1 : ℝ) • (cusp1 ρ • ν) = 0 ∧ -1 * (cusp2 ρ + 2 * cusp1 ρ / ρ) = 0 := by
  have h : cusp1 ρ = 0 ∧ cusp2 ρ = 0 := by
    rcases hρ.lt_or_eq with h | h
    · simp [cusp1, cusp2, not_le.2 h]
    · subst h; norm_num [cusp1, cusp2]
  simp [h.1, h.2]

/-- Lemma 12 for one `a`. -/
theorem wrong_at (c : Ch) (h1 : 0 ≤ c.C1) {a : ℝ} (hL : Large c a) (hn : n = 2 ∨ n = 3)
    {C : Fin n → E3} {k : ℕ} (hk : k ≤ n) (j : Fin n) (v : Ver n) {y : E3}
    (hy : ∀ l, y ≠ C l) :
    -20 ≤ rho C (logQ c C a k j v) y ∧
      ((∀ l, l ≠ j → 1 ≤ ‖y - C l‖) →
        -(∑ l ∈ Finset.univ.erase j, 1 / ‖y - C l‖)
          + slW c a k v (tau (R0 a) ‖y - C j‖) * (3 / 4 * wR (R0 a) ‖y - C j‖ - cR (R0 a))
          ≤ rho C (logQ c C a k j v) y) := by
  have hB := hL.big
  have hn1 : 1 ≤ n := by omega
  have hR : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hyj := hy j
  have hr0 : 0 < ‖y - C j‖ := norm_pos_iff.2 (sub_ne_zero.2 hyj)
  obtain ⟨A, hA⟩ := tau_size
  have hτ : 0 ≤ tau (R0 a) ‖y - C j‖ := (hA _ _ hR hr0.le).1
  have hτ' : -1 < tau (R0 a) ‖y - C j‖ := lt_of_lt_of_le neg_one_lt_zero hτ
  obtain ⟨s1, s2, s3⟩ := slW_bounds c h1 hB hL.hC1 hn1 hk v hτ
  rw [deriv_slW c hB hn1 k v hτ'] at s3
  have s0 : 0 ≤ slW c a k v (tau (R0 a) ‖y - C j‖) :=
    le_trans (div_nonneg h1 (le_trans (by positivity) hB.a12)) s1
  have hgain := (gain hR hr0 s0 s2 s3).1
  obtain ⟨t0, t1⟩ := tau1_bounds hR hr0
  obtain ⟨⟨c00, c01⟩, -⟩ := cR_small hB
  have w0 : 0 ≤ wR (R0 a) ‖y - C j‖ := le_min zero_le_one (Real.exp_pos _).le
  have w1 : wR (R0 a) ‖y - C j‖ ≤ 1 := min_le_left _ _
  have HK := (((jet_radial hyj (d2_tau hR hr0)).comp (d2_kW c hB hn1 k v hτ')).add
    (jet_const (qc a j v) y))
  rw [← slW_eq c hB hn1 k v hτ'] at HK
  set J := Finset.univ.erase j with hJ
  set K1 := slW c a k v (tau (R0 a) ‖y - C j‖)
  set K2 := (k : ℝ) * lP2 n a (tau (R0 a) ‖y - C j‖)
  set T := tau1 (R0 a) ‖y - C j‖
  set w := wR (R0 a) ‖y - C j‖
  set cc := cR (R0 a)
  set e := nv (C j) y
  have he : ‖e‖ = 1 := norm_nv hyj
  obtain ⟨g, hg⟩ : ∃ g : Fin n → E3, g = fun l => (-1 : ℝ) • (cusp1 ‖y - C l‖ • nv (C l) y) :=
    ⟨_, rfl⟩
  obtain ⟨lp, hlp⟩ : ∃ lp : Fin n → ℝ, lp = fun l => -1 *
      (cusp2 ‖y - C l‖ + 2 * cusp1 ‖y - C l‖ / ‖y - C l‖) := ⟨_, rfl⟩
  have hjet : ∀ l ∈ J, Jet (fun z => -1 * cusp ‖z - C l‖) y (g l) (lp l) := by
    intro l _
    rw [hg, hlp]
    exact (jet_radial (hy l) (d2_cusp _)).const_mul (-1)
  have H := (jet_sum J hjet).add HK
  have hrho := rho_eq (C := C) (j := j) (g := logQ c C a k j v) hyj H
    (fun z => logQ_eq c C a k j v z)
  rw [← hJ] at hrho
  set gK : E3 := K1 • T • e + 0 with hgK
  set lK : ℝ := K1 * (2 * T - 2 * T / ‖y - C j‖ - 2 * (w - cc) + 2 * T / ‖y - C j‖)
    + K2 * ‖T • e‖ ^ 2 + 0 with hlK
  have egK : gK = (K1 * T) • e := by rw [hgK, add_zero, smul_smul]
  have nT : ‖T • e‖ ^ 2 = T ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hKle : 3 / 4 * K1 * w - K1 * cc ≤ Lq e gK lK := by
    have e1 : Lq e gK lK = K1 * (w - cc) - 1 / 2 * (K2 + K1 ^ 2) * T ^ 2 := by
      unfold Lq
      rw [hlK, nT, egK, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, he,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    rw [e1]; exact hgain
  constructor
  · have hcard : J.card ≤ 2 := by
      rw [hJ, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    have hc2 : (J.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hρ : ∀ l, 0 < ‖y - C l‖ := fun l => norm_pos_iff.2 (sub_ne_zero.2 (hy l))
    have ng : ∀ l, ‖g l‖ ≤ 1 ∧ -5 ≤ Lq e (g l) (lp l) - 1 / ‖y - C l‖ := by
      intro l
      rw [hg, hlp]
      exact cusp_part (norm_nv (hy l)) he (hρ l)
    have ngK : ‖gK‖ ≤ 1 := by
      rw [egK, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg s0 t0)]
      have := mul_le_mul s2 (t1.trans (mul_le_mul_of_nonneg_left w1 (by norm_num))) t0
        (by norm_num)
      exact this.trans (by norm_num)
    have q1 : -10 ≤ ∑ l ∈ J, (Lq e (g l) (lp l) - 1 / ‖y - C l‖) := by
      refine le_trans ?_ (Finset.card_nsmul_le_sum J _ (-5) fun l _ => (ng l).2)
      rw [nsmul_eq_mul]; linarith
    have q2 : ∑ l ∈ J, ∑ m ∈ J.erase l, ⟪g l, g m⟫ ≤ 4 := by
      have : ∀ l ∈ J, ∑ m ∈ J.erase l, ⟪g l, g m⟫ ≤ 2 := by
        intro l _
        refine (Finset.sum_le_card_nsmul _ _ 1 fun m _ => ?_).trans ?_
        · exact (real_inner_le_norm _ _).trans
            ((mul_le_mul (ng l).1 (ng m).1 (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
        · rw [nsmul_eq_mul, mul_one]
          exact le_trans (by exact_mod_cast Finset.card_erase_le) hc2
      refine (Finset.sum_le_card_nsmul _ _ 2 this).trans ?_
      rw [nsmul_eq_mul]; linarith
    have q3 : ∑ l ∈ J, ⟪g l, gK⟫ ≤ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans ?_
      · exact (real_inner_le_norm _ _).trans
          ((mul_le_mul (ng l).1 ngK (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
      · rw [nsmul_eq_mul, mul_one]; exact hc2
    have q4 : -1 ≤ 3 / 4 * K1 * w - K1 * cc := by
      have h3 := mul_le_mul s2 c01 c00 (by norm_num)
      have h4 := mul_nonneg s0 w0
      linarith
    rw [hrho, Lq_add, Lq_sum, sum_inner]
    rw [Finset.sum_sub_distrib] at q1
    linarith
  · intro hfar
    have hz : ∀ l ∈ J, g l = 0 ∧ lp l = 0 := by
      intro l hl
      rw [hg, hlp]
      exact cusp_part_far (hfar l (Finset.ne_of_mem_erase hl))
    rw [hrho, Finset.sum_eq_zero fun l hl => (hz l hl).1,
      Finset.sum_eq_zero fun l hl => (hz l hl).2, zero_add, zero_add]
    have e2 : K1 * (3 / 4 * w - cc) = 3 / 4 * K1 * w - K1 * cc := by ring
    linarith

end OneE

end Results.Exchange
