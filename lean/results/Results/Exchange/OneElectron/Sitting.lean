import Results.Exchange.OneElectron.Residual

/-! Package B13, helpers: the sitting own electron, `r ≤ R_0` (Lemma 10). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

variable {n : ℕ}

/-- Composition with a function of a jet with vanishing derivatives. -/
theorem Jet.comp_zero {f : E3 → ℝ} {y : E3} {k : ℝ → ℝ} {k1 k2 : ℝ} (hf : Jet f y 0 0)
    (hk : D2 k (f y) k1 k2) : Jet (fun z => k (f z)) y 0 0 :=
  (hf.comp hk).of_eq (smul_zero _) (by simp)

/-- The smoothing factor and the smoothed radius are flat for `r ≤ R_0`. -/
theorem jet_s_sit {ci y : E3} {a : ℝ} (hR : 0 < R0 a) (hi : y ≠ ci) (h : ‖y - ci‖ ≤ R0 a) :
    (Jet (fun z => sig (‖z - ci‖ / R0 a - 1)) y 0 0 ∧ sig (‖y - ci‖ / R0 a - 1) = 0) ∧
      Jet (fun z => ‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1)) y 0 0 := by
  have ht : ‖y - ci‖ / R0 a - 1 ≤ 0 := by
    have : ‖y - ci‖ / R0 a ≤ 1 := (div_le_one hR).2 h
    linarith
  have s0 : sig (‖y - ci‖ / R0 a - 1) = 0 := sig_of_le ht
  have s1 : sig1 (‖y - ci‖ / R0 a - 1) = 0 := by simp [sig1, clamp_of_le ht]
  have s2 : sig2 (‖y - ci‖ / R0 a - 1) = 0 := by simp [sig2, clamp_of_le ht]
  refine ⟨⟨?_, s0⟩, ?_⟩
  · exact (jet_radial hi (d2_s a ‖y - ci‖)).of_eq (by simp [s1]) (by simp [s1, s2])
  · exact (jet_radial hi (d2_g1 a ‖y - ci‖)).of_eq (by simp [s0, s1]) (by simp [s0, s1, s2])

/-- The factor of one other nucleus is flat for `r ≤ R_0`. -/
theorem jet_fj_sit {ci cj y : E3} {a : ℝ} (hB : Big a) (hc : ‖ci - cj‖ = a) (hi : y ≠ ci)
    (hj : y ≠ cj) (h1 : ‖y - ci‖ ≤ R0 a) : Jet (fj ci cj a) y 0 0 := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have hR : (10 : ℝ) ^ 5 ≤ R0 a := hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hR
  have hRa := hB.r0a
  have hm : (10 : ℝ) ^ 12 ≤ mm a := hB.m12
  have hma := hB.ma
  obtain ⟨-, -, -, t1, -, -⟩ := geo hc hi hj
  obtain ⟨⟨hs, s0⟩, hg⟩ := jet_s_sit hR0 hi h1
  have hw := jet_affine (ci - cj) ci 0 y
  have hsw : Jet (fun z => sig (‖z - ci‖ / R0 a - 1) * (⟪ci - cj, z - ci⟫ + 0)) y 0 0 :=
    (hs.mul hw).of_eq (by simp [s0]) (by simp [s0])
  have hg2 := hg.comp_zero (d2_sq (‖y - ci‖ * sig (‖y - ci‖ / R0 a - 1)))
  have hF : Jet (fun z => a ^ 2 + 2 * (sig (‖z - ci‖ / R0 a - 1) * (⟪ci - cj, z - ci⟫ + 0))
      + (‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1)) ^ 2) y 0 0 :=
    (((jet_const (a ^ 2) y).add (hsw.const_mul 2)).add hg2).of_eq (by simp) (by simp)
  have hFy : a ^ 2 + 2 * (sig (‖y - ci‖ / R0 a - 1) * (⟪ci - cj, y - ci⟫ + 0))
      + (‖y - ci‖ * sig (‖y - ci‖ / R0 a - 1)) ^ 2 = a ^ 2 := by
    rw [s0]; ring
  have hsqrt : Jet (fun z => √(a ^ 2 + 2 * (sig (‖z - ci‖ / R0 a - 1) * (⟪ci - cj, z - ci⟫ + 0))
      + (‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1)) ^ 2)) y 0 0 := by
    refine hF.comp_zero (d2_sqrt ?_)
    rw [hFy]; positivity
  have hxi : Jet (fun z => xij ci cj a (star a ci z)) y 0 0 := by
    have H := (hsqrt.add (hg.const_mul (-1))).add (jet_const a y)
    refine (H.congr (Eventually.of_forall fun z => ?_)).of_eq (by simp) (by simp)
    have hsq : ‖star a ci z - cj‖ ^ 2
        = a ^ 2 + 2 * (sig (‖z - ci‖ / R0 a - 1) * (⟪ci - cj, z - ci⟫ + 0))
          + (‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1)) ^ 2 := by
      have e : star a ci z - cj = (ci - cj) + sig (‖z - ci‖ / R0 a - 1) • (z - ci) := by
        rw [star]; abel
      rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, hc, Real.norm_eq_abs,
        abs_of_nonneg (sig_mem _).1]
      ring
    have hg1 : ‖star a ci z - ci‖ = ‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1) := by
      rw [star, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sig_mem _).1,
        mul_comm]
    unfold xij
    beta_reduce
    rw [← hsq, Real.sqrt_sq (norm_nonneg _), hg1]; ring
  have hxiy : xij ci cj a (star a ci y) = 2 * a := by
    have e : star a ci y = ci := by rw [star, s0, zero_smul, add_zero]
    rw [e, xij, sub_self, norm_zero, hc]; ring
  have hlog := hxi.comp_zero (d2_hh (a := a) ha (t := xij ci cj a (star a ci y))
    (by rw [hxiy]; linarith))
  have hcont : Continuous fun z : E3 => ‖z - ci‖ := (continuous_id.sub continuous_const).norm
  have hbe : ∀ᶠ z in 𝓝 y, be a ‖z - ci‖ = 0 := by
    have : ‖y - ci‖ < a - 2 * mm a := by linarith
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds this] with z hz
    refine sig_of_le (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    have : ‖z - ci‖ < a - 2 * mm a := hz
    linarith
  have hcusp : ∀ᶠ z in 𝓝 y, cusp ‖z - cj‖ = 1 / 2 := by
    have hcont' : Continuous fun z : E3 => ‖z - cj‖ := (continuous_id.sub continuous_const).norm
    have : 1 < ‖y - cj‖ := by linarith
    have ho : IsOpen {z : E3 | 1 < ‖z - cj‖} := isOpen_lt continuous_const hcont'
    filter_upwards [ho.mem_nhds this] with z hz
    exact ite_eq_right (not_le.2 hz)
  have H := hlog.add (jet_const (-(1 / 2)) y)
  refine (H.congr ?_).of_eq (add_zero _) (add_zero _)
  filter_upwards [hbe, hcusp] with z z1 z2
  unfold fj
  rw [z1, z2]; ring

/-- The lateral term is flat for `r ≤ R_0`. -/
theorem jet_Vt_sit {C : Fin n → E3} {a : ℝ} (hR : 0 < R0 a) {i : Fin n} {v : Ver n} {y : E3}
    (hv : v ≠ .lat i) (hy : ∀ l, y ≠ C l) (h1 : ‖y - C i‖ ≤ R0 a) :
    Jet (Vt C a i v) y 0 0 := by
  cases v with
  | plain => exact jet_const 0 y
  | front => exact jet_const 0 y
  | lat j =>
    obtain ⟨⟨hs, s0⟩, -⟩ := jet_s_sit hR (hy i) h1
    exact (((jet_exc a (hy i) (hy j)).const_mul c0).mul hs).of_eq (by simp [s0]) (by simp [s0])

/-- The radial part for `r ≤ R_0`. -/
theorem jet_K_sit (c : Ch) {a : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n) {ci y : E3}
    (hy : y ≠ ci) (hτ : 0 ≤ tau (R0 a) ‖y - ci‖)
    (k0 : 0 ≤ kap1 c a k v (tau (R0 a) ‖y - ci‖))
    (k1 : kap1 c a k v (tau (R0 a) ‖y - ci‖) ≤ 1 / 6400)
    (k2 : |kap2 c a k v (tau (R0 a) ‖y - ci‖)|
      ≤ kap1 c a k v (tau (R0 a) ‖y - ci‖) / 6400) :
    ∃ g l, Jet (fun z => kap c a k v (tau (R0 a) ‖z - ci‖) + A0 a * tau (Rs a) ‖z - ci‖) y g l ∧
      -(1 / a ^ 2) + A0 a * (3 / 4 * wR (Rs a) ‖y - ci‖ - cR (Rs a)) ≤ Lq (nv ci y) g l := by
  have h0 : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hs : (5 : ℝ) ≤ Rs a := le_trans (by norm_num) hB.rs
  have hr0 : 0 < ‖y - ci‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have H := ((jet_radial hy (d2_tau h0 hr0)).comp (d2_kap c hB hn k v
    (lt_of_lt_of_le neg_one_lt_zero hτ))).add ((jet_radial hy (d2_tau hs hr0)).const_mul (A0 a))
  refine ⟨_, _, H, ?_⟩
  obtain ⟨t0, t1⟩ := tau1_bounds h0 hr0
  obtain ⟨s0, s1⟩ := tau1_bounds hs hr0
  have hgain := (gain h0 hr0 k0 k1 k2).1
  have hcR : cR (R0 a) ≤ 8 / a ^ 3 := by
    have e : Real.exp (R0 a) = a ^ 3 := by
      rw [R0, show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num,
        Real.exp_natCast_mul, Real.exp_log ha]
    have := (cR_bounds h0).2
    rwa [Real.exp_neg, e, ← div_eq_mul_inv] at this
  have hc0 := (cR_bounds h0).1
  set r := ‖y - ci‖ with hrdef
  set τ := tau (R0 a) r
  set K1 := kap1 c a k v τ
  set K2 := kap2 c a k v τ
  set T := tau1 (R0 a) r
  set S := tau1 (Rs a) r
  set w := wR (R0 a) r
  set ws := wR (Rs a) r
  set cc := cR (R0 a)
  set cs := cR (Rs a)
  have w0 : 0 ≤ w := le_min zero_le_one (Real.exp_pos _).le
  have ws0 : 0 ≤ ws := le_min zero_le_one (Real.exp_pos _).le
  have ws1 : ws ≤ 1 := min_le_left _ _
  have hA := hB.a0p
  have hA1 := hB.a0
  have hS40 : S ≤ 40 := s1.trans (by linarith)
  have e : Lq (nv ci y) (K1 • T • nv ci y + A0 a • S • nv ci y)
      (K1 * (2 * T - 2 * T / r - 2 * (w - cc) + 2 * T / r) + K2 * ‖T • nv ci y‖ ^ 2
        + A0 a * (2 * S - 2 * S / r - 2 * (ws - cs) + 2 * S / r))
      = (K1 * (w - cc) - 1 / 2 * (K2 + K1 ^ 2) * T ^ 2) + A0 a * (ws - cs)
        - K1 * A0 a * (T * S) - A0 a ^ 2 * S ^ 2 / 2 := by
    have eg : K1 • T • nv ci y + A0 a • S • nv ci y = (K1 * T + A0 a * S) • nv ci y := by module
    unfold Lq
    rw [eg, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_smul,
      norm_nv hy, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [e]
  have h3 : T * S ≤ 1600 * w := by
    have := mul_le_mul t1 hS40 s0 (by linarith)
    linarith
  have h4 : K1 * A0 a * (T * S) ≤ 3 / 4 * K1 * w := by
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg k0 hA.le)
    have h6 := mul_le_mul_of_nonneg_right (by linarith : A0 a * 1600 ≤ 3 / 4)
      (mul_nonneg k0 w0)
    linarith
  have h7 : A0 a ^ 2 * S ^ 2 / 2 ≤ A0 a * ws / 4 := by
    have h8 : S ^ 2 ≤ 1600 * ws := by
      have h9 := pow_le_pow_left₀ s0 s1 2
      have h10 := mul_le_mul_of_nonneg_left ws1 ws0
      linarith
    have h11 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (A0 a))
    have h12 := mul_le_mul_of_nonneg_right (by linarith : 3200 * A0 a ≤ 1)
      (mul_nonneg hA.le ws0)
    linarith
  have h13 : K1 * cc ≤ 1 / a ^ 2 := by
    have h14 := mul_le_mul k1 hcR hc0.le (by norm_num)
    have h15 : 8 / a ^ 3 ≤ 8 / a ^ 2 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact pow_le_pow_right₀ (le_trans (by norm_num) hB.a12) (by norm_num)
    have h16 : (1 : ℝ) / 6400 * (8 / a ^ 2) ≤ 1 / a ^ 2 := by
      have : 0 ≤ 1 / a ^ 2 := by positivity
      have e' : (1 : ℝ) / 6400 * (8 / a ^ 2) = 1 / 800 * (1 / a ^ 2) := by ring
      linarith
    exact h14.trans ((mul_le_mul_of_nonneg_left h15 (by norm_num)).trans h16)
  linarith

/-- Lemma 10 for one `a`. -/
theorem sitting_at (c : Ch) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) {a : ℝ} (hL : Large c a)
    (hn : n = 2 ∨ n = 3) {C : Fin n → E3} (hC : Equi a C) {k : ℕ} (hk : k ≤ n) {i : Fin n}
    {v : Ver n} (hv : v ≠ .lat i) {y : E3} (hy : ∀ l, y ≠ C l) (hr : ‖y - C i‖ ≤ R0 a) :
    -(∑ j ∈ Finset.univ.erase i, 1 / ‖y - C j‖) - 1 / a ^ 2
      + A0 a * (3 / 4 * wR (Rs a) ‖y - C i‖ - cR (Rs a)) ≤ rho C (logO c C a k i v) y := by
  have hB := hL.big
  have hn1 : 1 ≤ n := by omega
  have hR : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by norm_num) hR
  have hr0 : 0 < ‖y - C i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy i))
  obtain ⟨A, hA⟩ := tau_size
  have hτ : 0 ≤ tau (R0 a) ‖y - C i‖ := (hA _ _ hR hr0.le).1
  obtain ⟨-, -, b3, b4, b5⟩ := kap_bounds c h1 h3 hB hL.hC1 hL.hC3 hn1 hk v hτ
  obtain ⟨g, l, hK, hle⟩ := jet_K_sit c hB hn1 k v (hy i) hτ b3 b4 b5
  have hJ : ∀ j ∈ Finset.univ.erase i, Jet (fj (C i) (C j) a) y 0 0 := by
    intro j hj
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact jet_fj_sit hB (hC i j hji) (hy i) (hy j) hr
  have H := ((jet_sum _ hJ).add hK).add (jet_Vt_sit hR0 hv hy hr)
  have H' : Jet (fun z => ∑ j ∈ Finset.univ.erase i, fj (C i) (C j) a z
      + (kap c a k v (tau (R0 a) ‖z - C i‖) + A0 a * tau (Rs a) ‖z - C i‖) + Vt C a i v z)
      y g l := H.of_eq (by simp) (by simp)
  rw [rho_eq (C := C) (j := i) (g := logO c C a k i v) (hy i) H' (fun z => by
    have := logO_eq c C a k i v z
    beta_reduce
    linarith)]
  linarith

end Results.Exchange.OneE
