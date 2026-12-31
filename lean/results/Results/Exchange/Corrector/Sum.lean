import Results.Exchange.Corrector.Gain

/-! Proposition 9 for one large `a`: the split over the electrons. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Cor

variable {n : ℕ} {a u A C5 : ℝ}

/-- The geometry of two moving electrons of `D_f` gives the situation of the first one. -/
theorem mk_elec (F : Fine a u C5 A) {c c' y y' : E3} (hc : ‖c - c'‖ = a) (hy : y ≠ c)
    (hyy : y ≠ y') (ex : exc c c' a y ≤ Lam a) (ex' : exc c' c a y' ≤ Lam a)
    (far : mm a / 2 ≤ ‖y - c'‖) (far' : mm a / 2 ≤ ‖y' - c‖) :
    Elec a (tau (R0 a) ‖y' - c'‖) c c' (star a c' y') y := by
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, hL7⟩ := F.facts
  have hc' : ‖c' - c‖ = a := by rw [norm_sub_rev, hc]
  have hr' : ‖y' - c'‖ ≤ a + Lam a - mm a / 2 := by
    have h : ‖y' - c'‖ + ‖y' - c‖ - a ≤ Lam a := ex'
    linarith
  have hr : ‖y - c‖ ≤ a + Lam a - mm a / 2 := by
    have h : ‖y - c‖ + ‖y - c'‖ - a ≤ Lam a := ex
    linarith
  set e := a⁻¹ • (c' - c) with he
  have e1 : ‖e‖ = 1 := norm_axis ha hc
  have along : ∀ (w d f : E3), ‖f‖ = 1 → ‖w - d‖ ≤ ‖w - d‖ ∧ -‖w - d‖ ≤ ⟪w - d, f⟫_ℝ
      ∧ ⟪w - d, f⟫_ℝ ≤ ‖w - d‖ := by
    intro w d f hf
    have h := abs_le.1 (abs_real_inner_le_norm (w - d) f)
    rw [hf, mul_one] at h
    exact ⟨le_rfl, h.1, h.2⟩
  have cross : ∀ (v v' w : E3), ‖v - v'‖ = a → ‖w - v'‖ ≤ a + Lam a - mm a / 2 →
      mm a / 2 - Lam a ≤ ⟪w - v, a⁻¹ • (v' - v)⟫_ℝ := by
    intro v v' w hv hw
    have f1 : ‖a⁻¹ • (v' - v)‖ = 1 := norm_axis ha hv
    have e2 : ⟪w - v, a⁻¹ • (v' - v)⟫_ℝ = ⟪w - v', a⁻¹ • (v' - v)⟫_ℝ + a := by
      have h1 : w - v = (w - v') + a • (a⁻¹ • (v' - v)) := by
        rw [smul_inv_smul₀ ha.ne']; abel
      rw [h1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, f1]
      ring
    have := (along w v' _ f1).2.1
    rw [e2]
    linarith
  have hz : mm a / 2 - Lam a ≤ ⟪star a c' y' - c, e⟫_ℝ :=
    cross c c' _ hc ((star_dist a c' y').trans hr')
  have hz' : mm a / 2 - Lam a ≤ ⟪star a c y - c', a⁻¹ • (c - c')⟫_ℝ :=
    cross c' c _ hc' ((star_dist a c y).trans hr)
  have hd : star a c' y' - star a c y ≠ 0 := by
    intro h0
    have heq : star a c' y' = star a c y := sub_eq_zero.1 h0
    have small : ∀ (v v' w w' : E3), ‖v - v'‖ = a → ‖w - v‖ ≤ 8 * Lam a →
        mm a / 2 - Lam a ≤ ⟪star a v' w' - v, a⁻¹ • (v' - v)⟫_ℝ →
        star a v' w' = star a v w → False := by
      intro v v' w w' hv hw h1 h2
      have f1 : ‖a⁻¹ • (v' - v)‖ = 1 := norm_axis ha hv
      rw [h2] at h1
      have h3 := (along (star a v w) v _ f1).2.2
      have h4 := star_dist a v w
      linarith
    rcases le_total ‖y - c‖ (8 * Lam a) with h1 | h1
    · exact small c c' y y' hc h1 hz heq
    rcases le_total ‖y' - c'‖ (8 * Lam a) with h2 | h2
    · exact small c' c y' y hc' h2 hz' heq.symm
    have id_of : ∀ v w : E3, 8 * Lam a ≤ ‖w - v‖ → star a v w = w := by
      intro v w hw
      have h3 := (B_high (a := a) (r := ‖w - v‖) (by linarith) (by linarith)).1
      unfold B0 at h3
      unfold star
      rw [h3, one_smul, add_sub_cancel]
    rw [id_of c' y' h2, id_of c y h1] at heq
    exact hyy heq.symm
  have τle : ∀ r : ℝ, 0 ≤ r → r ≤ a + Lam a - mm a / 2 →
      0 ≤ tau (R0 a) r ∧ tau (R0 a) r ≤ a - mm a / 6 := by
    intro r r0 r1
    obtain ⟨t0, _, t2⟩ := tau_near F r0 (by linarith)
    refine ⟨t0, t2.trans ?_⟩
    have hlg := F.lg
    rcases le_total (R0 a) r with h | h
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  refine ⟨hc, hy, ex, far, hz, hd, ?_⟩
  obtain ⟨t1, t2⟩ := τle _ (norm_nonneg _) hr
  obtain ⟨t3, t4⟩ := τle _ (norm_nonneg _) hr'
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `𝓛(h ± K)` for functions that split over the electrons. -/
theorem Lc_split (C : Fin n → E3) (h K : Pos n → ℝ) (x : Pos n) (f g : Fin n → E3 → ℝ)
    (kf kg : Fin n → ℝ) (hf : ∀ i u, h (Function.update x i u) = f i u + kf i)
    (hg : ∀ i u, K (Function.update x i u) = g i u + kg i)
    (cf : ∀ i, ContDiffAt ℝ 2 (f i) (x i)) (cg : ∀ i, ContDiffAt ℝ 2 (g i) (x i)) :
    let D := fun i => ⟪‖x i - C i‖⁻¹ • (x i - C i), gradient (g i) (x i)⟫_ℝ
        - 1 / 2 * Laplacian.laplacian (g i) (x i) - ⟪gradient (f i) (x i), gradient (g i) (x i)⟫_ℝ
    let Q := fun i => 1 / 2 * ‖gradient (g i) (x i)‖ ^ 2
    Lc C (fun y => h y + K y) x = Lc C h x + ∑ i, (D i - Q i) ∧
    Lc C (fun y => h y - K y) x = Lc C h x - ∑ i, (D i + Q i) := by
  intro D Q
  have term : ∀ (σ : ℝ) (i : Fin n),
      (⟪‖x i - C i‖⁻¹ • (x i - C i), gradi i (fun y => h y + σ * K y) x⟫_ℝ
        - 1 / 2 * lapi i (fun y => h y + σ * K y) x
        - 1 / 2 * ‖gradi i (fun y => h y + σ * K y) x‖ ^ 2)
      = (⟪‖x i - C i‖⁻¹ • (x i - C i), gradi i h x⟫_ℝ - 1 / 2 * lapi i h x
          - 1 / 2 * ‖gradi i h x‖ ^ 2) + (σ * D i - σ ^ 2 * Q i) := by
    intro σ i
    have eh : (fun u => h (Function.update x i u)) = fun u => f i u + kf i := funext (hf i)
    have eK : (fun u => h (Function.update x i u) + σ * K (Function.update x i u))
        = (fun u => f i u + kf i) + σ • fun u => g i u + kg i := by
      funext u
      rw [hf, hg]; rfl
    have c1 : ContDiffAt ℝ 2 (fun u => f i u + kf i) (x i) := (cf i).add contDiffAt_const
    have c2 : ContDiffAt ℝ 2 (fun u => g i u + kg i) (x i) := (cg i).add contDiffAt_const
    have c3 : ContDiffAt ℝ 2 (σ • fun u => g i u + kg i) (x i) := c2.const_smul σ
    have shift : ∀ (v : E3 → ℝ) (k : ℝ), ContDiffAt ℝ 2 v (x i) →
        HasFDerivAt (fun u => v u + k) (innerSL ℝ (gradient v (x i))) (x i) ∧
        Laplacian.laplacian (fun u => v u + k) (x i) = Laplacian.laplacian v (x i) := by
      intro v k hv
      refine ⟨?_, ?_⟩
      · have h1 := (hv.differentiableAt (by simp)).hasFDerivAt
        refine (h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)).add_const k
        rw [innerSL_apply_apply, inner_gradient_left]
      · have e : (fun u => v u + k) = v + fun _ => k := rfl
        have l0 : Laplacian.laplacian (fun _ : E3 => k) (x i) = 0 := by
          rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
          simp [iteratedFDeriv_const_of_ne]
        rw [e, hv.laplacian_add contDiffAt_const, l0, add_zero]
    obtain ⟨d1, l1⟩ := shift (f i) (kf i) (cf i)
    obtain ⟨d2, l2⟩ := shift (g i) (kg i) (cg i)
    have G1 : gradi i h x = gradient (f i) (x i) := by
      unfold gradi; rw [eh]; exact gradient_of d1
    have L1' : lapi i h x = Laplacian.laplacian (f i) (x i) := by
      unfold lapi; rw [eh, l1]
    have G2 : gradi i (fun y => h y + σ * K y) x
        = gradient (f i) (x i) + σ • gradient (g i) (x i) := by
      unfold gradi
      rw [eK]
      refine gradient_of ?_
      rw [map_add, map_smul]
      exact d1.add (d2.const_smul σ)
    have L2' : lapi i (fun y => h y + σ * K y) x
        = Laplacian.laplacian (f i) (x i) + σ * Laplacian.laplacian (g i) (x i) := by
      unfold lapi
      rw [eK, c1.laplacian_add c3, InnerProductSpace.laplacian_smul σ c2, l1, l2, smul_eq_mul]
    rw [G1, L1', G2, L2', norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [D, Q]
    ring
  have total : ∀ σ : ℝ, Lc C (fun y => h y + σ * K y) x
      = Lc C h x + ∑ i, (σ * D i - σ ^ 2 * Q i) := by
    intro σ
    unfold Lc
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => term σ i
  constructor
  · have := total 1
    simpa only [one_mul, one_pow] using this
  · have := total (-1)
    have e : (fun y => h y - K y) = fun y => h y + -1 * K y := by
      funext y; ring
    have e2 : ∑ i, (-1 * D i - (-1) ^ 2 * Q i) = -∑ i, (D i + Q i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, this, e2, ← sub_eq_add_neg]

/-- The gain of an electron that does not move. -/
theorem third_gain (F : Fine a u C5 A) {c y : E3} (hy : y ≠ c) :
    ContDiffAt ℝ 2 (fun w => A0 a * tau (Rs a) ‖w - c‖) y ∧
    A0 a * (9 / 10 * wR (Rs a) ‖y - c‖ - cR (Rs a))
      ≤ ⟪‖y - c‖⁻¹ • (y - c), gradient (fun w => A0 a * tau (Rs a) ‖w - c‖) y⟫_ℝ
        - 1 / 2 * Laplacian.laplacian (fun w => A0 a * tau (Rs a) ‖w - c‖) y
        - 1 / 2 * ‖gradient (fun w => A0 a * tau (Rs a) ‖w - c‖) y‖ ^ 2 := by
  have hlg := F.lg
  have hRs : 5 ≤ Rs a := by unfold Rs; linarith
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have did : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun x => (hasDerivAt_id x).deriv
  obtain ⟨V1, V2, V3⟩ := radial_tau (c := c) (y := y) hRs hy (k := id) (k' := 1) (k'' := 0)
    contDiffAt_id (by rw [did]) (by rw [did]; simp)
  simp only [id_eq] at V1 V2 V3
  set V : E3 → ℝ := fun w => tau (Rs a) ‖w - c‖ with hV
  have e : (fun w => A0 a * tau (Rs a) ‖w - c‖) = (A0 a) • V := rfl
  have C1 : ContDiffAt ℝ 2 ((A0 a) • V) y := V1.const_smul (A0 a)
  rw [e]
  refine ⟨C1, ?_⟩
  have g : gradient ((A0 a) • V) y = A0 a • gradient V y := by
    refine gradient_of ?_
    have h1 := (V1.differentiableAt (by simp)).hasFDerivAt
    rw [map_smul]
    refine (h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)).const_smul (A0 a)
    rw [innerSL_apply_apply, inner_gradient_left]
  have l : Laplacian.laplacian ((A0 a) • V) y = A0 a * Laplacian.laplacian V y := by
    rw [InnerProductSpace.laplacian_smul (A0 a) V1, smul_eq_mul]
  set n := ‖y - c‖⁻¹ • (y - c) with hn
  have nn : ‖n‖ = 1 := by
    rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  obtain ⟨s10, s11⟩ := tau1_bounds hRs hr
  set w := wR (Rs a) ‖y - c‖ with hw
  have w0 : 0 ≤ w := le_min zero_le_one (Real.exp_pos _).le
  have w1 : w ≤ 1 := min_le_left _ _
  have A00 : 0 ≤ A0 a := (Real.rpow_pos_of_pos F.sc.ha _).le
  have A01 := F.hA0
  have sq : ‖A0 a • gradient V y‖ ^ 2 = A0 a ^ 2 * tau1 (Rs a) ‖y - c‖ ^ 2 := by
    rw [V2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_mul, norm_smul, nn, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [g, l, sq, real_inner_smul_right]
  have h1 : A0 a ^ 2 * tau1 (Rs a) ‖y - c‖ ^ 2 ≤ A0 a * (w / 5) := by
    have h2 : tau1 (Rs a) ‖y - c‖ ^ 2 ≤ 1600 * w := by
      have := pow_le_pow_left₀ s10 s11 2
      have h3 : w * w ≤ w * 1 := mul_le_mul_of_nonneg_left w1 w0
      linear_combination this + 1600 * h3
    have h4 : A0 a * tau1 (Rs a) ‖y - c‖ ^ 2 ≤ w / 5 := by
      have := mul_le_mul A01 h2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10000000)
      linarith
    have := mul_le_mul_of_nonneg_left h4 A00
    linear_combination this
  have h5 := congrArg (A0 a * ·) V3
  linear_combination -h5 + (1 / 2 : ℝ) * h1

end Results.Exchange.Cor
