import Results.Exchange.Channels.Slopes
import Results.Exchange.Channels.Moves

/-! A sharp form of the estimate for a sitting own electron (part of package B14).  The agreed
statement `own_sitting` of B13 loses `1/(100 a)`, which is more than `A_0`; in the region where all
electrons sit at their own nuclei nothing pays for that loss, so the sharp form is proved here. -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set

namespace Results.Exchange
namespace Chan

variable {n : ℕ}

/-- The algebra of the sitting estimate: the gain lemma and the term `A_0 τ^s`. -/
theorem sitting_algebra {R S r k1 k2 A : ℝ} (hR : 5 ≤ R) (hS : 5 ≤ S) (hr : 0 < r)
    (h0 : 0 ≤ k1) (h1 : k1 ≤ 1 / 6400) (h2 : |k2| ≤ k1 / 6400) (hA : 0 ≤ A)
    (hA' : A ≤ 1 / 16000) :
    -(k1 * cR R) + A * (7 / 10 * wR S r - cR S) ≤
      (k1 * tau1 R r + A * tau1 S r) - (k1 * tau1 R r + A * tau1 S r) / r
        - (k2 * tau1 R r ^ 2
            + k1 * (2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R))
            + A * (2 * tau1 S r - 2 * tau1 S r / r - 2 * (wR S r - cR S))) / 2
        - (k1 * tau1 R r + A * tau1 S r) ^ 2 / 2 := by
  have g := (gain hR hr h0 h1 h2).1
  have w0 : 0 ≤ wR R r := (wR_mem R r).1
  have s0 : 0 ≤ wR S r := (wR_mem S r).1
  have s1 : wR S r ≤ 1 := (wR_mem S r).2
  obtain ⟨t0, t1⟩ := tau1_bounds hR hr
  obtain ⟨u0, u1⟩ := tau1_bounds hS hr
  have t2 : tau1 R r ≤ 40 := by have := (wR_mem R r).2; linarith
  have c1 : k1 * tau1 R r * tau1 S r ≤ wR S r / 4 := by
    have q : k1 * tau1 R r ≤ 1 / 160 := by
      have := mul_le_mul h1 t2 t0 (by norm_num : (0 : ℝ) ≤ 1 / 6400)
      linarith
    have := mul_le_mul q u1 u0 (by norm_num : (0 : ℝ) ≤ 1 / 160)
    linarith
  have c2 : A * tau1 S r ^ 2 ≤ wR S r / 10 := by
    have q : tau1 S r ^ 2 ≤ 1600 * wR S r := by
      have := mul_le_mul u1 u1 u0 (by positivity : (0 : ℝ) ≤ 40 * wR S r)
      have := mul_le_of_le_one_left s0 s1
      nlinarith
    have := mul_le_mul hA' q (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 16000)
    linarith
  have c3 : A * (k1 * tau1 R r * tau1 S r + A * tau1 S r ^ 2 / 2) ≤ A * (3 / 10 * wR S r) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have e : (k1 * tau1 R r + A * tau1 S r) - (k1 * tau1 R r + A * tau1 S r) / r
        - (k2 * tau1 R r ^ 2
            + k1 * (2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R))
            + A * (2 * tau1 S r - 2 * tau1 S r / r - 2 * (wR S r - cR S))) / 2
        - (k1 * tau1 R r + A * tau1 S r) ^ 2 / 2
      = (k1 * (wR R r - cR R) - 1 / 2 * (k2 + k1 ^ 2) * tau1 R r ^ 2)
        + A * (wR S r - cR S) - A * (k1 * tau1 R r * tau1 S r + A * tau1 S r ^ 2 / 2) := by
    ring
  rw [e]
  have := mul_nonneg h0 w0
  linarith

/-- For `r < R_0` the exponent of an own electron is radial. -/
theorem logO_sitting (c : Ch) {a : ℝ} (ha : 0 < a) (hR1 : R0 a ≤ a - 2 * mm a) (hm : 0 < mm a)
    (C : Fin n → E3) (k : ℕ) (i : Fin n) (v : Ver n) (z : E3) (hr : ‖z - C i‖ < R0 a)
    (hfar : ∀ j ∈ Finset.univ.erase i, 1 < ‖z - C j‖) (hC : Equi a C) :
    logO c C a k i v z = -‖z - C i‖ + kap c a k v (tau (R0 a) ‖z - C i‖)
      + A0 a * tau (Rs a) ‖z - C i‖ - ∑ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ) := by
  have hR0 : 0 < R0 a := lt_of_le_of_lt (norm_nonneg _) hr
  have hs : sig (‖z - C i‖ / R0 a - 1) = 0 := by
    refine sig_of_nonpos (sub_nonpos.2 ?_)
    rw [div_le_one hR0]; exact hr.le
  have hstar : star a (C i) z = C i := by unfold star; rw [hs, zero_smul, add_zero]
  have hbe : be a ‖z - C i‖ = 0 := by
    unfold be
    exact sig_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
  have hsum : ∑ j ∈ Finset.univ.erase i,
      (-Real.log ((1 + xij (C i) (C j) a (star a (C i) z)) / (1 + 2 * a))
        + be a ‖z - C i‖ * ell a (xij (C i) (C j) a z) - cusp ‖z - C j‖)
      = -∑ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hx : xij (C i) (C j) a (C i) = 2 * a := by
      unfold xij
      rw [sub_self, norm_zero, hC i j (Ne.symm hji)]; ring
    have h1 : (1 + 2 * a) / (1 + 2 * a) = 1 := div_self (by linarith : (0 : ℝ) < 1 + 2 * a).ne'
    have hc : cusp ‖z - C j‖ = 1 / 2 := by
      unfold cusp
      rw [ite_eq_right (not_le.2 (hfar j hj))]
    rw [hstar, hx, h1, Real.log_one, hbe, hc]
    ring
  unfold logO
  rw [hsum]
  unfold kap betaO
  cases v with
  | plain => simp only; ring
  | front => simp only; ring
  | lat l => simp only; rw [hs, mul_zero, zero_add]; ring

/-- The sharp estimate for a sitting own electron. -/
theorem sitting_sharp (c : Ch) {K a : ℝ} (h : Big K a) {C : Fin n → E3} (hC : Equi a C)
    (k : ℕ) (i : Fin n) (v : Ver n) (y : E3) (hy : ∀ l, y ≠ C l) (hr : ‖y - C i‖ < R0 a)
    (hsm : ContDiffAt ℝ 2 (logO c C a k i v) y)
    (hsl : ∀ t, 0 ≤ t → 0 ≤ slO c a k v t ∧ slO c a k v t ≤ 1 / 6400 ∧
      |deriv (slO c a k v) t| ≤ slO c a k v t / 6400) :
    -(∑ j ∈ Finset.univ.erase i, 1 / ‖y - C j‖) - (1 / a) ^ 3
      + A0 a * (7 / 10 * wR (Rs a) ‖y - C i‖ - cR (Rs a)) ≤ rho C (logO c C a k i v) y := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have h3 := h.log_m
  have h4 := h.m_le
  have ha0 : 0 < a := by linarith
  have hm : 0 < mm a := by linarith
  have hR3 : R0 a = 3 * Real.log a := rfl
  have hR : 5 ≤ R0 a := by linarith
  have hS : 5 ≤ Rs a := by unfold Rs; linarith
  have hRa : R0 a ≤ a - 2 * mm a := by
    have := Real.log_le_sub_one_of_pos (show 0 < a / 100 by positivity)
    rw [Real.log_div ha0.ne' (by norm_num)] at this
    have l100 : Real.log 100 ≤ 7 := by
      have h27 := Real.log_le_log (show (0 : ℝ) < 100 by norm_num)
        (show (100 : ℝ) ≤ 2 ^ 7 by norm_num)
      rw [Real.log_pow] at h27
      have := Real.log_two_lt_d9
      push_cast at h27
      linarith
    linarith
  set cc := C i with hcc
  set r := ‖y - cc‖ with hrr
  have r0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (hy i))
  set F : ℝ → ℝ := fun s => -s + kap c a k v (tau (R0 a) s) + A0 a * tau (Rs a) s
    - ∑ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ) with hF
  -- the neighbourhood on which the exponent is radial
  set U : Set E3 := {z | ‖z - cc‖ < R0 a ∧ 0 < ‖z - cc‖ ∧
    ∀ j ∈ Finset.univ.erase i, 1 < ‖z - C j‖} with hU
  have Uopen : IsOpen U := by
    have c1 : Continuous fun z : E3 => ‖z - cc‖ := (continuous_id.sub continuous_const).norm
    have e : U = {z | ‖z - cc‖ < R0 a} ∩ ({z | 0 < ‖z - cc‖}
        ∩ ⋂ j ∈ Finset.univ.erase i, {z : E3 | 1 < ‖z - C j‖}) := by
      ext z; simp [hU]
    rw [e]
    refine (isOpen_lt c1 continuous_const).inter ((isOpen_lt continuous_const c1).inter ?_)
    exact isOpen_biInter_finset fun j _ =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have yU : y ∈ U := by
    refine ⟨hr, r0, fun j hj => ?_⟩
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have t := norm_sub_le_norm_sub_add_norm_sub cc y (C j)
    rw [norm_sub_rev cc y] at t
    have := hC i j (Ne.symm hji)
    rw [← hcc] at this
    linarith
  have radialU : ∀ z ∈ U, logO c C a k i v z = F ‖z - cc‖ := fun z hz =>
    logO_sitting c ha0 hRa hm C k i v z hz.1 hz.2.2 hC
  have evy : logO c C a k i v =ᶠ[𝓝 y] fun z => F ‖z - cc‖ :=
    Filter.eventuallyEq_of_mem (Uopen.mem_nhds yU) radialU
  -- smoothness of the radial function
  set u : E3 := r⁻¹ • (y - cc) with hu
  have un : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, ← hrr, inv_mul_cancel₀ r0.ne']
  have ur : cc + r • u = y := by
    rw [hu, smul_smul, mul_inv_cancel₀ r0.ne', one_smul]; abel
  have Fsm : ContDiffAt ℝ 2 F r := by
    have ev : ∀ᶠ s in 𝓝 r, F s = logO c C a k i v (cc + s • u) := by
      have c1 : Continuous fun s : ℝ => cc + s • u :=
        continuous_const.add (continuous_id.smul continuous_const)
      have m1 : (fun s : ℝ => cc + s • u) ⁻¹' U ∈ 𝓝 r :=
        (Uopen.preimage c1).mem_nhds (by simpa only [mem_preimage, ur] using yU)
      filter_upwards [m1, Ioi_mem_nhds r0] with s hs s0
      rw [radialU _ hs, add_sub_cancel_left, norm_smul, un, mul_one,
        Real.norm_of_nonneg (le_of_lt s0)]
    have c2 : ContDiffAt ℝ 2 (fun s : ℝ => cc + s • u) r := by fun_prop
    have c3 : ContDiffAt ℝ 2 (logO c C a k i v) ((fun s : ℝ => cc + s • u) r) := by
      simpa only [ur] using hsm
    exact (ContDiffAt.comp r c3 c2).congr_of_eventuallyEq
      (show F =ᶠ[𝓝 r] (logO c C a k i v) ∘ (fun s : ℝ => cc + s • u) from ev)
  obtain ⟨g1, g2⟩ := radial (g := F) (c := cc) (y := y) (hy i) Fsm
  -- the derivatives of the radial function
  set q : ℝ → ℝ := fun s => slO c a k v (tau (R0 a) s) * tau1 (R0 a) s
    + A0 a * tau1 (Rs a) s with hq
  have dF : ∀ s : ℝ, 0 < s → HasDerivAt F (-1 + q s) s := by
    intro s s0
    have d1 := (tau_deriv hR s0).1
    have d2 := (tau_deriv hS s0).1
    have t0 := tau_nonneg (R0 a) s0.le
    have d3 := (kap_hasDerivAt c (a := a) (by linarith) hm (by linarith) k v
      (show -1 < tau (R0 a) s by linarith)).comp s d1
    have d4 := (((hasDerivAt_id s).neg.add d3).add (d2.const_mul (A0 a))).sub_const
      (∑ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ))
    refine d4.congr_deriv ?_
    simp only [hq]; ring
  have ev' : deriv F =ᶠ[𝓝 r] fun s => -1 + q s := by
    filter_upwards [Ioi_mem_nhds r0] with s s0 using (dF s s0).deriv
  have t0 := tau_nonneg (R0 a) r0.le
  have dq : HasDerivAt (fun s => -1 + q s)
      (deriv (slO c a k v) (tau (R0 a) r) * tau1 (R0 a) r ^ 2
        + slO c a k v (tau (R0 a) r) * (2 * tau1 (R0 a) r - 2 * tau1 (R0 a) r / r
            - 2 * (wR (R0 a) r - cR (R0 a)))
        + A0 a * (2 * tau1 (Rs a) r - 2 * tau1 (Rs a) r / r - 2 * (wR (Rs a) r - cR (Rs a))))
      r := by
    have d1 := tau_deriv hR r0
    have d2 := tau_deriv hS r0
    have d3 := ((slO_differentiableAt c (a := a) (by linarith) hm (by linarith) k v
      (show -1 < tau (R0 a) r by linarith)).hasDerivAt.comp r d1.1)
    have d4 := ((d3.mul d1.2).add (d2.2.const_mul (A0 a))).const_add (-1)
    refine d4.congr_deriv ?_
    simp only [Function.comp]; ring
  have dF1 : deriv F r = -1 + q r := (dF r r0).deriv
  have dF2 := ev'.deriv_eq.trans dq.deriv
  -- the residual
  have eg : gradient (logO c C a k i v) y = (deriv F r / r) • (y - cc) := by
    rw [evy.gradient_eq, g1]
  have el : Laplacian.laplacian (logO c C a k i v) y
      = deriv (deriv F) r + 2 * deriv F r / r := by
    rw [(InnerProductSpace.laplacian_congr_nhds evy).eq_of_nhds, g2]
  have en : ‖gradient (logO c C a k i v) y‖ ^ 2 = deriv F r ^ 2 := by
    rw [eg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hrr]
    field_simp
  have esum : ∑ l, 1 / ‖y - C l‖ = 1 / r + ∑ j ∈ Finset.univ.erase i, 1 / ‖y - C j‖ := by
    rw [← Finset.add_sum_erase _ (fun l => 1 / ‖y - C l‖) (Finset.mem_univ i)]
  unfold rho
  rw [el, en, esum, dF1, dF2]
  obtain ⟨s0, s1, s2⟩ := hsl (tau (R0 a) r) t0
  have hA : 0 ≤ A0 a := (Real.rpow_pos_of_pos ha0 _).le
  have hA' : A0 a ≤ 1 / 16000 := by
    have : A0 a ≤ a ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at this
    refine this.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have alg := sitting_algebra hR hS r0 s0 s1 s2 hA hA'
  have small : slO c a k v (tau (R0 a) r) * cR (R0 a) ≤ (1 / a) ^ 3 := by
    have c1 := (cR_mem (R0 a)).2
    have c0' := (cR_mem (R0 a)).1
    have he : Real.exp (-R0 a) = (1 / a) ^ 3 := by
      rw [hR3, Real.exp_neg, one_div, inv_pow]
      congr 1
      rw [show (3 : ℝ) * Real.log a = (3 : ℕ) * Real.log a by norm_num, Real.exp_natCast_mul,
        Real.exp_log ha0]
    rw [he] at c1
    have := mul_le_mul s1 c1 c0' (by norm_num : (0 : ℝ) ≤ 1 / 6400)
    have p : 0 ≤ (1 / a) ^ 3 := by positivity
    linarith
  have e : (1 : ℝ) / 2
        - 1 / 2 * (deriv (slO c a k v) (tau (R0 a) r) * tau1 (R0 a) r ^ 2
          + slO c a k v (tau (R0 a) r) * (2 * tau1 (R0 a) r - 2 * tau1 (R0 a) r / r
              - 2 * (wR (R0 a) r - cR (R0 a)))
          + A0 a * (2 * tau1 (Rs a) r - 2 * tau1 (Rs a) r / r - 2 * (wR (Rs a) r - cR (Rs a)))
          + 2 * (-1 + q r) / r)
        - 1 / 2 * (-1 + q r) ^ 2 - (1 / r + ∑ j ∈ Finset.univ.erase i, 1 / ‖y - C j‖)
      = q r - q r / r
        - (deriv (slO c a k v) (tau (R0 a) r) * tau1 (R0 a) r ^ 2
          + slO c a k v (tau (R0 a) r) * (2 * tau1 (R0 a) r - 2 * tau1 (R0 a) r / r
              - 2 * (wR (R0 a) r - cR (R0 a)))
          + A0 a * (2 * tau1 (Rs a) r - 2 * tau1 (Rs a) r / r
              - 2 * (wR (Rs a) r - cR (Rs a)))) / 2
        - q r ^ 2 / 2 - ∑ j ∈ Finset.univ.erase i, 1 / ‖y - C j‖ := by
    field_simp
    ring
  rw [e]
  simp only [hq]
  linarith

end Chan
end Results.Exchange
