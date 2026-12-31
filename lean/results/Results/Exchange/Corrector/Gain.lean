import Results.Exchange.Corrector.Electron
import Results.Exchange.MainResidual

/-! The inequality for one moving electron: what the corrector gains and what it pays. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Cor

variable {a u A t C5 : ℝ} {c c' z y : E3}

/-- `M ≤ 1/s` far up the slab. -/
theorem M_le_inv {M s D ξ : ℝ} (hM : M ≤ (√(D * (1 + ξ)))⁻¹) (hs : 0 < s) (hD : s ≤ D)
    (hξ : s ≤ ξ) : M ≤ 1 / s := by
  refine hM.trans ?_
  rw [one_div]
  refine inv_anti₀ hs (Real.le_sqrt_of_sq_le ?_)
  rw [sq]
  exact mul_le_mul hD (by linarith) hs.le (by linarith)

/-- The repulsion factor, in terms of the slab coordinate. -/
theorem M_facts {d e : E3} (he : ‖e‖ = 1) {M : ℝ} (M0 : 0 ≤ M) (M1 : M ≤ 1)
    (M2 : M ≤ (√(‖d‖ * (1 + (‖d‖ + ⟪d, e⟫_ℝ))))⁻¹) :
    M ≤ 4 * qs ⟪d, e⟫_ℝ ∧ (0 < ⟪d, e⟫_ℝ → M ≤ 1 / ⟪d, e⟫_ℝ) := by
  have h1 : |⟪d, e⟫_ℝ| ≤ ‖d‖ := by
    have := abs_real_inner_le_norm d e
    rwa [he, mul_one] at this
  have h2 := le_abs_self ⟪d, e⟫_ℝ
  refine ⟨M_le_qs M0 M1 M2 h1 (X_nonneg he d) (by linarith), fun hs => ?_⟩
  exact M_le_inv M2 hs (h2.trans h1) (by have := norm_nonneg d; linarith)

/-- The gain of one electron exceeds its part of the bound of Proposition 8. -/
theorem electron_pay (E : Elec a t c c' z y) (F : Fine a u C5 A) {CB M : ℝ} (hCB : 0 ≤ CB)
    (hC : C5 = 200 * CB) (M0 : 0 ≤ M) (M1 : M ≤ 1)
    (M2 : M ≤ (√(‖z - star a c y‖ * (1 + (‖z - star a c y‖
      + ⟪z - star a c y, a⁻¹ • (c' - c)⟫_ℝ))))⁻¹) :
    CB * (Bone a ‖y - c‖ ‖y - c'‖ + if 2 * R0 a ≤ ‖y - c‖ then
        (min 2 √(2 * Lam a / ‖y - c‖) + 1 / mm a) * M else 0)
      ≤ kc1 C5 a (tau (R0 a) ‖y - c‖) * wR (R0 a) ‖y - c‖ / 2
        + if 8 * Lam a ≤ ‖y - c‖ then ks1 C5 a ⟪z - star a c y, a⁻¹ • (c' - c)⟫_ℝ / 2
          else 0 := by
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, hL7⟩ := F.facts
  obtain ⟨hr, hra, htri, hnear, hlow, _, _⟩ := E.geom F
  set r := ‖y - c‖ with hr_def
  set R := ‖y - c'‖ with hR_def
  set e := a⁻¹ • (c' - c) with he_def
  set s := ⟪z - star a c y, e⟫_ℝ with hs_def
  have e1 : ‖e‖ = 1 := norm_axis ha E.hc
  have hlg := F.lg
  obtain ⟨τ0, τlo, τhi⟩ := tau_near F hr.le hra
  set τ := tau (R0 a) r with hτ
  have N : Near a r (τ + R0 a) R := by
    refine ⟨hr, hra, by linarith, ?_, E.far, htri⟩
    rw [abs_le]
    have h1 := le_max_left (r - R0 a) 0
    have h2 : max (r - R0 a) 0 ≤ r := max_le (by linarith) hr.le
    have h3 : r - R0 a ≤ max (r - R0 a) 0 := h1
    constructor <;> linarith
  obtain ⟨p1, p2, p3⟩ := pay_kr F.sc (by linarith) F.hL hR0 N
  rw [kc1_eq, ks1_eq]
  set K := kr a (τ + R0 a) with hK
  set w := wR (R0 a) r with hw
  have hrt : 0 ≤ τ + R0 a := by linarith
  have K0 : 0 ≤ K := kr_nonneg ha hrt
  have w0 : 0 ≤ w := le_min zero_le_one (Real.exp_pos _).le
  have hks := ks_parts_nonneg ha s
  set κ := ksq a s + ksp a s with hκ
  have κ0 : 0 ≤ κ := add_nonneg hks.1 hks.2
  have hC0 : 0 ≤ C5 := le_trans zero_le_one F.C1
  -- terms (i) and (ii)
  have hB : Bone a r R ≤ 45 * (K * w) := by
    unfold Bone
    rw [← hw]
    have t1' : w * min 1 (Lam a / r) / R ≤ 12 * (K * w) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left p1 w0).trans (le_of_eq (by ring))
    have t2' : w * Lam a / R ^ 2 ≤ 16 * (K * w) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left p2 w0).trans (le_of_eq (by ring))
    have t3' : (if r ≤ 2 * R0 a ∨ r ≤ 4 * Lam a then w / mm a else 0) ≤ 17 * (K * w) := by
      split_ifs with h
      · have h8 : r ≤ 8 * Lam a := by
          rcases h with h | h <;> linarith
        have h9 := mul_le_mul_of_nonneg_left (p3 h8) w0
        rw [mul_one_div] at h9
        exact h9.trans (le_of_eq (by ring))
      · exact mul_nonneg (by norm_num) (mul_nonneg K0 w0)
    linarith
  -- term (iii)
  have hI : (if 2 * R0 a ≤ r then (min 2 √(2 * Lam a / r) + 1 / mm a) * M else 0)
      ≤ 40 * (K * w + if 8 * Lam a ≤ r then κ else 0) := by
    have hif : 0 ≤ (if 8 * Lam a ≤ r then κ else 0) := by
      split_ifs
      exacts [κ0, le_rfl]
    split_ifs at hif ⊢ with h h8 h8
    all_goals try exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg K0 w0) hif)
    all_goals
      have hw1 : w = 1 := by
        rw [hw]
        unfold wR
        exact min_eq_left (Real.one_le_exp (by linarith))
      obtain ⟨Mq, Ms⟩ := M_facts e1 M0 M1 M2
      have K4 := pay_far F.sc (by linarith) hR0 N h
      have h2 := pay_two (κ := κ) F.sc hr M0 Mq Ms hnear hlow le_rfl K0 K4 p3
      rw [hw1, mul_one]
    · rwa [ite_eq_left h8] at h2
    · rwa [ite_eq_right h8] at h2
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hB hI) hCB
  refine hsum.trans ?_
  have hKw : 0 ≤ CB * (K * w) := mul_nonneg hCB (mul_nonneg K0 w0)
  rw [hC]
  split_ifs with h8
  · have : 0 ≤ CB * κ := mul_nonneg hCB κ0
    linear_combination 15 * hKw + 60 * this
  · linear_combination 15 * hKw

set_option maxHeartbeats 400000 in
/-- One moving electron: the corrector minus the cross term and the square. -/
theorem electron_gain (E : Elec a t c c' z y) (F : Fine a u C5 A) :
    let r := ‖y - c‖
    let n := ‖y - c‖⁻¹ • (y - c)
    let s := ⟪z - star a c y, a⁻¹ • (c' - c)⟫_ℝ
    let K := Kone C5 a c c' z
    let H := Hone a c c' z t
    ContDiffAt ℝ 2 K y ∧ ContDiffAt ℝ 2 H y ∧
    kc1 C5 a (tau (R0 a) r) * wR (R0 a) r / 2
        + (if 8 * Lam a ≤ r then ks1 C5 a s / 2 else 0)
        + A0 a * (9 / 10 * wR (Rs a) r - cR (Rs a)) - 8 / a ^ 3
      ≤ ⟪n, gradient K y⟫_ℝ - 1 / 2 * Laplacian.laplacian K y
        - ⟪gradient H y, gradient K y⟫_ℝ - 1 / 2 * ‖gradient K y‖ ^ 2 := by
  intro r n s K H
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, hL7⟩ := F.facts
  obtain ⟨hr, hra, htri, hnear, hlow, hθ, hne⟩ := E.geom F
  have hlg := F.lg
  have hRs : 5 ≤ Rs a := by unfold Rs; linarith
  have h5 : 5 ≤ R0 a := by linarith
  have hC1 := F.C1
  have hC0 : 0 ≤ C5 := by linarith
  set e := a⁻¹ • (c' - c) with he_def
  have e1 : ‖e‖ = 1 := norm_axis ha E.hc
  have hu : 10000000 * C5 ≤ u := F.big
  have hu7 : 10000000 ≤ u := le_trans (by linarith) hu
  have hu0 : 0 < u := by linarith
  obtain ⟨KC, Kg, Kd⟩ := K_facts (c' := c') (z := z) ha h5 hRs E.ne C5
  obtain ⟨HC, gA, hgA, Hg⟩ := H_facts E F
  refine ⟨KC, HC, ?_⟩
  have Kg' : gradient K y = (kc1 C5 a (tau (R0 a) r) * tau1 (R0 a) r
      + A0 a * tau1 (Rs a) r) • n + ks1 C5 a s • Pm a c y e := Kg
  have Kd' : ⟪n, gradient K y⟫_ℝ - 1 / 2 * Laplacian.laplacian K y
      = (kc1 C5 a (tau (R0 a) r) * (wR (R0 a) r - cR (R0 a))
          - 1 / 2 * (C5 * kr1 a (tau (R0 a) r + R0 a)) * tau1 (R0 a) r ^ 2)
        + A0 a * (wR (Rs a) r - cR (Rs a))
        + (ks1 C5 a s * ⟪n, Pm a c y e⟫_ℝ - 1 / 2 * (ks1 C5 a s * lw a c e y)
          + 1 / 2 * (ks2 C5 a s * ‖Pm a c y e‖ ^ 2)) := Kd
  have Hg' : gradient H y = -(L1 (‖z - star a c y‖ + ⟪z - star a c y, e⟫_ℝ)
        • Pm a c y (‖z - star a c y‖⁻¹ • (z - star a c y) + e)) - gA
        + (k1 a t (tau (R0 a) r) * tau1 (R0 a) r) • n := Hg
  rw [Kd', Hg']
  set d := z - star a c y with hd_def
  have hd : d ≠ 0 := E.hd
  have hs : s = ⟪d, e⟫_ℝ := rfl
  set τ := tau (R0 a) r with hτ
  set τ1 := tau1 (R0 a) r with hτ1
  set σ1 := tau1 (Rs a) r with hσ1
  set w := wR (R0 a) r with hw
  set ws := wR (Rs a) r with hws
  set k' := kc1 C5 a τ with hk'
  set κ := ks1 C5 a s with hκ
  set χ : ℝ := if r ≤ R0 a then 0 else 1 with hχ
  have χ01 : 0 ≤ χ ∧ χ ≤ 1 := by
    rw [hχ]; split_ifs <;> norm_num
  -- sizes
  obtain ⟨τ0, _, _⟩ := tau_near F hr.le hra
  obtain ⟨t10, t11⟩ := tau1_bounds h5 hr
  obtain ⟨s10, s11⟩ := tau1_bounds hRs hr
  have w0 : 0 ≤ w := le_min zero_le_one (Real.exp_pos _).le
  have w1 : w ≤ 1 := min_le_left _ _
  have ws0 : 0 ≤ ws := le_min zero_le_one (Real.exp_pos _).le
  have ws1 : ws ≤ 1 := min_le_left _ _
  have A00 : 0 ≤ A0 a := (Real.rpow_pos_of_pos ha _).le
  have A01 := F.hA0
  have hrt : 0 ≤ τ + R0 a := by linarith
  have k'0 : 0 ≤ k' := by
    rw [hk', kc1_eq]; exact mul_nonneg hC0 (kr_nonneg ha hrt)
  have k'u : k' ≤ 1 / 2000000 := by
    have h1 : k' ≤ C5 * (4 / u) := by
      rw [hk', kc1_eq]; exact mul_le_mul_of_nonneg_left (kr_le F.sc hrt) hC0
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ hu0]
    linarith
  have κ0 : 0 ≤ κ := ks1_nonneg ha hC0 s
  have κu : κ ≤ 1 / 1000000 := by
    refine (ks1_le F.sc hC0 s).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hu0 3)]
    have h1 : u ≤ u ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set kt := k' * τ1 + A0 a * σ1 with hkt
  have kt0 : 0 ≤ kt := add_nonneg (mul_nonneg k'0 t10) (mul_nonneg A00 s10)
  have ktw : kt ≤ 40 * (k' * w) + 40 * (A0 a * ws) := by
    have h1 := mul_le_mul_of_nonneg_left t11 k'0
    have h2 := mul_le_mul_of_nonneg_left s11 A00
    rw [← hw] at h1
    rw [← hws] at h2
    linear_combination h1 + h2
  have ktu : kt ≤ 1 / 1000 := by
    have h1 := mul_le_mul k'u w1 w0 (by norm_num : (0 : ℝ) ≤ 1 / 2000000)
    have h2 := mul_le_mul A01 ws1 ws0 (by norm_num : (0 : ℝ) ≤ 1 / 10000000)
    linarith
  -- the smoothing
  have Pn : ∀ v : E3, ‖Pm a c y v‖ ≤ 5 * χ * ‖v‖ := by
    intro v
    rw [hχ]
    split_ifs with h
    · rw [Pm_low (by linarith) h]
      simp
    · rw [mul_one]; exact Pm_norm (by linarith) v
  have Pe : ‖Pm a c y e‖ ≤ 5 * χ := by
    have := Pn e
    rwa [e1, mul_one] at this
  have nn : ‖n‖ = 1 := by
    show ‖‖y - c‖⁻¹ • (y - c)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  change ‖n - e‖ ≤ min 2 √(2 * Lam a / r) at hθ
  change 8 * Lam a ≤ r → 7 / 8 ≤ ⟪n, e⟫_ℝ at hne
  have hr_def : r = ‖y - c‖ := rfl
  clear_value n
  set v := kt • n + κ • Pm a c y e with hv
  have Kv : gradient K y = v := Kg'
  rw [Kv]
  have vn : ‖v‖ ≤ kt + 5 * χ * κ := by
    refine (norm_add_le _ _).trans ?_
    have n1 : ‖kt • n‖ = kt := by rw [norm_smul, Real.norm_of_nonneg kt0, nn, mul_one]
    have n2 : ‖κ • Pm a c y e‖ = κ * ‖Pm a c y e‖ := by
      rw [norm_smul, Real.norm_of_nonneg κ0]
    rw [n1, n2]
    have := mul_le_mul_of_nonneg_left Pe κ0
    linear_combination this
  have v0 : 0 ≤ kt + 5 * χ * κ := (norm_nonneg _).trans vn
  -- the cross term
  set L := L1 (‖d‖ + ⟪d, e⟫_ℝ) with hL
  set m := mm a with hm
  have m0 : 0 < m := by linarith
  have L0 : 0 ≤ L := L1_nonneg (X_nonneg e1 d)
  set nd := ‖d‖⁻¹ • d + e with hnd
  set M := min 1 (√(‖d‖ * (1 + (‖d‖ + ⟪d, e⟫_ℝ))))⁻¹ with hM
  have M0 : 0 ≤ M := le_min zero_le_one (inv_nonneg.2 (Real.sqrt_nonneg _))
  have M1 : M ≤ 1 := min_le_left _ _
  have M2 : M ≤ (√(‖d‖ * (1 + (‖d‖ + ⟪d, e⟫_ℝ))))⁻¹ := min_le_right _ _
  have LM : L * ‖nd‖ ≤ 2 * M := (gE_facts e1 hd).2
  obtain ⟨_, Ms⟩ := M_facts e1 M0 M1 M2
  rw [← hs] at Ms
  have Mfar : m / 4 ≤ s → M ≤ 4 / m := by
    intro h
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith) h
    refine (Ms hs0).trans ?_
    rw [div_le_div_iff₀ hs0 m0]
    linarith
  have rest : ⟪-gA + (k1 a t τ * τ1) • n, v⟫_ℝ ≤ 140 / m * (kt + 5 * χ * κ) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul ?_ vn (norm_nonneg _)
      (div_nonneg (by norm_num) m0.le))
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, nn, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg t10]
    have h1 : ‖gA‖ ≤ 20 / m := by
      refine hgA.trans ?_
      split_ifs
      · exact div_nonneg (by norm_num) m0.le
      · exact le_rfl
    have h2 : |k1 a t τ| ≤ 3 / m := by
      refine (k1_bound ha (Q := m / 6) (by linarith) E.hq).trans (le_of_eq ?_)
      field_simp
      ring
    have h3 : τ1 ≤ 40 := by linarith
    have h4 := mul_le_mul h2 h3 t10 (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) m0.le)
    have h5 : 3 / m * 40 = 120 / m := by ring
    have h6 : 20 / m + 120 / m = 140 / m := by ring
    linarith
  have first : -(L * ⟪Pm a c y nd, v⟫_ℝ) ≤ 1 / 2000 * kt + 40 / m * (kt + 5 * χ * κ) := by
    have h40 : 0 ≤ 40 / m * (kt + 5 * χ * κ) := mul_nonneg (div_nonneg (by norm_num) m0.le) v0
    by_cases h2 : 2 * R0 a ≤ r
    · have hP : ∀ x : E3, Pm a c y x = x := Pm_high (by linarith) h2
      rw [hv, hP, hP]
      have q1 : 0 ≤ ⟪nd, e⟫_ℝ := by
        have h3 : ⟪nd, e⟫_ℝ = ‖d‖⁻¹ * (‖d‖ + ⟪d, e⟫_ℝ) := by
          rw [hnd, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, e1, mul_add,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]
          ring
        rw [h3]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (X_nonneg e1 d)
      set θ := min 2 √(2 * Lam a / r) with hθd
      have θ0 : 0 ≤ θ := le_min (by norm_num) (Real.sqrt_nonneg _)
      have q2 : -(‖nd‖ * θ) ≤ ⟪nd, n⟫_ℝ := by
        have h3 : ⟪nd, n⟫_ℝ = ⟪nd, e⟫_ℝ + ⟪nd, n - e⟫_ℝ := by
          rw [inner_sub_right]; ring
        have h4 := (abs_le.1 (abs_real_inner_le_norm nd (n - e))).1
        have h5 := mul_le_mul_of_nonneg_left hθ (norm_nonneg nd)
        change ‖nd‖ * ‖n - e‖ ≤ ‖nd‖ * θ at h5
        linarith
      have Mθ : M * θ ≤ 1 / 4000 := by
        by_cases hs4 : s < m / 4
        · have h3 : m / 5 ≤ r := hlow hs4
          have h4 : θ ≤ 1 / 4000 := by
            refine (min_le_right _ _).trans ?_
            rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hr]
            have h6 : 1000000000 * Lam a ≤ m := by
              rw [hm, F.sc.L, F.sc.m, show u ^ 8 = u ^ 6 * u ^ 2 by ring]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have h7 : (10000000 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu7 6
              exact le_trans (by norm_num) h7
            linarith
          exact (mul_le_mul M1 h4 θ0 zero_le_one).trans (by norm_num)
        · have h3 := Mfar (le_of_not_gt hs4)
          refine (mul_le_mul h3 (min_le_left _ _) θ0 (div_nonneg (by norm_num) m0.le)).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ m0]
          linarith
      have q3 : -(L * ⟪nd, kt • n + κ • e⟫_ℝ) ≤ kt * (L * ‖nd‖ * θ) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h3 := mul_le_mul_of_nonneg_left q2 (mul_nonneg L0 kt0)
        have h4 : 0 ≤ L * (κ * ⟪nd, e⟫_ℝ) := mul_nonneg L0 (mul_nonneg κ0 q1)
        linear_combination h3 + h4
      have q4 : L * ‖nd‖ * θ ≤ 1 / 2000 := by
        have := mul_le_mul_of_nonneg_right LM θ0
        linarith
      have q5 := mul_le_mul_of_nonneg_left q4 kt0
      linarith
    · have h8 : r ≤ 8 * Lam a := by linarith
      have hMf := Mfar (hnear h8)
      have h3 : -(L * ⟪Pm a c y nd, v⟫_ℝ) ≤ L * (‖Pm a c y nd‖ * ‖v‖) := by
        rw [← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ L0
        exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have h4 : L * ‖Pm a c y nd‖ ≤ 40 / m := by
        have h5 := mul_le_mul_of_nonneg_left (Pn nd) L0
        have h6 : L * ‖nd‖ ≤ 8 / m := by
          refine LM.trans ?_
          have : 2 * (4 / m) = 8 / m := by ring
          linarith
        have h7 := mul_le_mul_of_nonneg_left h6
          (show 0 ≤ 5 * χ from mul_nonneg (by norm_num) χ01.1)
        have h9 : 5 * χ * (8 / m) ≤ 40 / m := by
          have := mul_le_mul_of_nonneg_right χ01.2 (show 0 ≤ 40 / m from
            div_nonneg (by norm_num) m0.le)
          linear_combination this
        linear_combination h5 + h7 + h9
      have h5 : L * (‖Pm a c y nd‖ * ‖v‖) ≤ 40 / m * (kt + 5 * χ * κ) := by
        rw [← mul_assoc]
        exact mul_le_mul h4 vn (norm_nonneg _) (div_nonneg (by norm_num) m0.le)
      have h6 : 0 ≤ 1 / 2000 * kt := mul_nonneg (by norm_num) kt0
      linarith
  have cross : ⟪-(L • Pm a c y nd) - gA + (k1 a t τ * τ1) • n, v⟫_ℝ
      ≤ 1 / 1000 * (kt + χ * κ) := by
    have h1 : ⟪-(L • Pm a c y nd) - gA + (k1 a t τ * τ1) • n, v⟫_ℝ
        = -(L * ⟪Pm a c y nd, v⟫_ℝ) + ⟪-gA + (k1 a t τ * τ1) • n, v⟫_ℝ := by
      rw [sub_eq_add_neg, add_assoc, inner_add_left, inner_neg_left, real_inner_smul_left]
    rw [h1]
    have h2 : 180 / m ≤ 1 / 10000 := by
      rw [div_le_iff₀ m0]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 v0
    have h4 : 180 / m * (kt + 5 * χ * κ)
        = 40 / m * (kt + 5 * χ * κ) + 140 / m * (kt + 5 * χ * κ) := by ring
    have h5 : 0 ≤ χ * κ := mul_nonneg χ01.1 κ0
    linarith
  have square : 1 / 2 * ‖v‖ ^ 2 ≤ 1 / 1000 * kt + 25 / 1000 * (χ * κ) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) vn 2
    have h2 : kt * kt ≤ 1 / 1000 * kt := mul_le_mul_of_nonneg_right ktu kt0
    have h3 : κ * κ ≤ 1 / 1000 * κ := mul_le_mul_of_nonneg_right (by linarith) κ0
    have h4 : χ * χ = χ := by
      rw [hχ]; split_ifs <;> norm_num
    have h5 := mul_le_mul_of_nonneg_left h3 χ01.1
    have h6 : (kt + 5 * χ * κ) ^ 2 ≤ 2 * (kt * kt) + 50 * (χ * (κ * κ)) := by
      have h7 := two_mul_le_add_sq kt (5 * χ * κ)
      have h8 : (5 * χ * κ) ^ 2 = 25 * (χ * (κ * κ)) := by
        linear_combination (25 * κ * κ) * h4
      rw [add_sq, h8]
      rw [h8] at h7
      linear_combination h7
    linarith
  -- the gain lemma
  have gainK : 3 / 4 * (k' * w) - 8 / a ^ 3
      ≤ k' * (w - cR (R0 a)) - 1 / 2 * (C5 * kr1 a (τ + R0 a)) * τ1 ^ 2 := by
    have h2 : |C5 * kr1 a (τ + R0 a)| ≤ k' / 6400 := by
      rw [abs_mul, abs_of_nonneg hC0, hk', kc1_eq, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (kr1_bound ha (by linarith) (by linarith) ?_) hC0
      linarith
    have h3 := (gain h5 hr k'0 (by linarith) h2).1
    rw [← hw, ← hτ1] at h3
    have h4 : k' * cR (R0 a) ≤ 8 / a ^ 3 := by
      have c1 := cR_bounds h5
      have c2 : Real.exp (-R0 a) = (a ^ 3)⁻¹ := by
        rw [Real.exp_neg, hR0, show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num,
          Real.exp_natCast_mul, Real.exp_log ha]
      rw [c2] at c1
      have c3 := mul_le_mul (show k' ≤ 1 by linarith) c1.2 c1.1.le zero_le_one
      rw [one_mul, ← div_eq_mul_inv] at c3
      exact c3
    have h6 : 0 ≤ 1 / 2 * k' ^ 2 * τ1 ^ 2 := by positivity
    linear_combination h3 + h4 + h6
  -- the slab term
  set T := κ * ⟪n, Pm a c y e⟫_ℝ - 1 / 2 * (κ * lw a c e y)
      + 1 / 2 * (ks2 C5 a s * ‖Pm a c y e‖ ^ 2) with hT
  have κ2 : |ks2 C5 a s| ≤ κ / 8 := ks2_bound ha hC0 (by linarith) s
  have Tlow : -(9 * (χ * κ)) ≤ T := by
    by_cases h : r ≤ R0 a
    · have h0 : Pm a c y e = 0 := Pm_low (by linarith) h e
      obtain ⟨_, b1, b2⟩ := B_low (a := a) (by linarith) h
      have l0 : lw a c e y = 0 := by
        unfold lw; rw [← hr_def, b1, b2]; simp
      have χ0 : χ = 0 := by rw [hχ, ite_eq_left h]
      rw [hT, h0, l0, χ0, norm_zero, inner_zero_right, zero_pow two_ne_zero]
      simp only [mul_zero, zero_mul, neg_zero, sub_zero, add_zero, le_refl]
    · have χ1 : χ = 1 := by rw [hχ, ite_eq_right h]
      rw [χ1, one_mul]
      rw [χ1, mul_one] at Pe
      have q1 : |⟪n, Pm a c y e⟫_ℝ| ≤ 5 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [nn, one_mul]; exact Pe
      have q2 : |lw a c e y| ≤ 3 := by
        obtain ⟨_, _, _, b4⟩ := B_size (a := a) (by linarith) hr.le
        have q3 : |⟪y - c, e⟫_ℝ| ≤ r := by
          refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
          rw [e1, mul_one]
        unfold lw
        rw [← hr_def, abs_mul]
        refine (mul_le_mul q3 (abs_add_le _ _) (abs_nonneg _) hr.le).trans (le_trans ?_ b4)
        rw [abs_div, abs_mul, abs_of_nonneg hr.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        refine le_of_eq ?_
        rw [hr_def]
        field_simp
      have q4 : ‖Pm a c y e‖ ^ 2 ≤ 25 := by
        have := pow_le_pow_left₀ (norm_nonneg _) Pe 2
        linarith
      have t1' : -(5 * κ) ≤ κ * ⟪n, Pm a c y e⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left (abs_le.1 q1).1 κ0
        linarith
      have t2' : κ * lw a c e y ≤ 3 * κ := by
        have := mul_le_mul_of_nonneg_left (abs_le.1 q2).2 κ0
        linarith
      have t3' : -(25 / 8 * κ) ≤ ks2 C5 a s * ‖Pm a c y e‖ ^ 2 := by
        have h1 : |ks2 C5 a s * ‖Pm a c y e‖ ^ 2| ≤ κ / 8 * 25 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖Pm a c y e‖)]
          exact mul_le_mul κ2 q4 (sq_nonneg _) (by linarith)
        have := (abs_le.1 h1).1
        linarith
      rw [hT]
      linarith
  have Thigh : 8 * Lam a ≤ r → 13 / 16 * κ ≤ T ∧ χ = 1 := by
    intro h
    have h2 : 2 * R0 a < r := by linarith
    have h0 : Pm a c y e = e := Pm_high (by linarith) h2.le e
    obtain ⟨b1, b2⟩ := B_top (a := a) (by linarith) h2
    have l0 : lw a c e y = 0 := by
      unfold lw; rw [← hr_def, b1, b2]; simp
    have χ1 : χ = 1 := by rw [hχ, ite_eq_right (not_le.2 (by linarith : R0 a < r))]
    refine ⟨?_, χ1⟩
    have q1 : 7 / 8 ≤ ⟪n, e⟫_ℝ := hne h
    have t1' := mul_le_mul_of_nonneg_left q1 κ0
    have t3' := (abs_le.1 κ2).1
    rw [hT, h0, l0, e1]
    linarith
  -- assembly
  clear_value T kt κ k' w ws τ1 σ1 τ χ L nd s
  have ktX : 2 / 1000 * kt ≤ 8 / 100 * (k' * w) + 8 / 100 * (A0 a * ws) := by linarith
  have kw0 : 0 ≤ k' * w := mul_nonneg k'0 w0
  have Aw0 : 0 ≤ A0 a * ws := mul_nonneg A00 ws0
  have total : 67 / 100 * (k' * w) + T - 26 / 1000 * (χ * κ) + A0 a * (9 / 10 * ws - cR (Rs a))
      - 8 / a ^ 3
      ≤ k' * (w - cR (R0 a)) - 1 / 2 * (C5 * kr1 a (τ + R0 a)) * τ1 ^ 2
        + A0 a * (ws - cR (Rs a)) + T
        - ⟪-(L • Pm a c y nd) - gA + (k1 a t τ * τ1) • n, v⟫_ℝ - 1 / 2 * ‖v‖ ^ 2 := by
    linear_combination gainK + cross + square + ktX + (2 / 100 : ℝ) * Aw0
  refine le_trans ?_ total
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Thigh h
    rw [h2, one_mul]
    linarith
  · have key : k' * w / 2 ≤ 67 / 100 * (k' * w) - 91 / 10 * (χ * κ) := by
      by_cases h1 : r ≤ R0 a
      · have χ0 : χ = 0 := by rw [hχ, ite_eq_left h1]
        rw [χ0]; linarith
      · have χ1 : χ = 1 := by rw [hχ, ite_eq_right h1]
        have hw1 : w = 1 := by
          rw [hw]; unfold wR
          exact min_eq_left (Real.one_le_exp (by linarith [not_le.1 h1]))
        have h8 : r ≤ 8 * Lam a := le_of_not_ge h
        have hs4 := hnear h8
        have κf : κ ≤ C5 * (33 / u ^ 11) := by
          rw [hκ]
          refine ks1_far F.sc hC0 ?_
          rw [← F.sc.m, ← hm, hs]; exact hs4
        obtain ⟨τ0', τlo, τhi⟩ := tau_near F hr.le hra
        have N : Near a r (τ + R0 a) ‖y - c'‖ := by
          refine ⟨hr, hra, by linarith, ?_, E.far, htri⟩
          rw [abs_le]
          have p1 := le_max_left (r - R0 a) 0
          have p2 : max (r - R0 a) 0 ≤ r := max_le (by linarith) hr.le
          constructor <;> linarith
        have p3 := (pay_kr F.sc (by linarith) F.hL hR0 N).2.2 h8
        rw [F.sc.m] at p3
        have klow : C5 * (u ^ 8)⁻¹ ≤ 17 * k' := by
          have := mul_le_mul_of_nonneg_left p3 hC0
          rw [one_div] at this
          rw [hk', kc1_eq]
          linear_combination this
        have h9 : C5 * (33 / u ^ 11) * 1000000 ≤ C5 * (u ^ 8)⁻¹ := by
          have h10 : 33000000 ≤ u ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num) hu7 3
            exact le_trans (by norm_num) this
          have e' : C5 * (u ^ 8)⁻¹ = C5 * ((u ^ 11)⁻¹ * u ^ 3) := by
            field_simp
          rw [e', show C5 * (33 / u ^ 11) * 1000000 = C5 * ((u ^ 11)⁻¹ * 33000000) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h10 (by positivity)) hC0
        rw [χ1, hw1]
        linarith
    linarith

end Results.Exchange.Cor
