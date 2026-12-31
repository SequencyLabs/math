import Results.Wall.TwoCharge.Potential

/-! `∫ |∇ pot f|² ≤ 4π en f f` on large balls, by cutting off at large radius. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Convolution RealInnerProductSpace
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoCharge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The squared gradient of the potential. -/
def gsq (f : E3 → H) (x : E3) : ℝ := ∑ a, ‖pdv a (pot f) x‖ ^ 2

omit [CompleteSpace H] in
theorem gsq_nonneg (f : E3 → H) (x : E3) : 0 ≤ gsq f x :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [CompleteSpace H] in
theorem continuous_gsq {f : E3 → H} (hf : Smooth f) : Continuous (gsq f) :=
  continuous_finsetSum _ fun a _ =>
    (contDiff_pdv (contDiff_pot hf) a).continuous.norm.pow 2

omit [CompleteSpace H] in
/-- The potential decays like `1/|x|`. -/
theorem norm_pot_le {f : E3 → H} (hf : Charge f) {R : ℝ} (hR : ∀ y, f y ≠ 0 → ‖y‖ ≤ R)
    {x : E3} (hx : 2 * R ≤ ‖x‖) (hx0 : 0 < ‖x‖) :
    ‖pot f x‖ ≤ 2 / ‖x‖ * ∫ y, ‖f y‖ := by
  have hi : Integrable f := hf.1.integrable_of_hasCompactSupport hf.2
  rw [pot_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (ae_of_all _ fun y => ?_)
  rcases eq_or_ne (f y) 0 with h0 | h0
  · simp [h0]
  have hy := hR y h0
  have h1 : ‖x‖ / 2 ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  have h2 : cou (x - y) ≤ 2 / ‖x‖ := by
    rw [cou, show 2 / ‖x‖ = 1 / (‖x‖ / 2) by field_simp]
    exact one_div_le_one_div_of_le (by positivity) h1
  rw [norm_smul, Real.norm_of_nonneg (by unfold cou; positivity)]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- The potential of a charge with total zero decays like `1/|x|²`. -/
theorem norm_pot_le_two {f : E3 → H} (hf : Charge f) (h0 : ∫ y, f y = 0) {R : ℝ}
    (hR : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) (hR0 : 0 ≤ R) {x : E3} (hx : 2 * R ≤ ‖x‖)
    (hx0 : 0 < ‖x‖) : ‖pot f x‖ ≤ 2 * R / ‖x‖ ^ 2 * ∫ y, ‖f y‖ := by
  have hi : Integrable f := hf.1.integrable_of_hasCompactSupport hf.2
  have hi2 : Integrable (fun y => cou (x - y) • f y) := by
    have := (convEx hf x).integrable_swap
    simpa using this
  have e : pot f x = ∫ y, (cou (x - y) - cou x) • f y := by
    simp only [sub_smul]
    rw [integral_sub hi2 (show Integrable (fun y => cou x • f y) from hi.smul (cou x)),
      integral_smul, h0, smul_zero, sub_zero, pot_eq]
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (ae_of_all _ fun y => ?_)
  rcases eq_or_ne (f y) 0 with hy0 | hy0
  · simp [hy0]
  have hy := hR y hy0
  have h1 : ‖x‖ / 2 ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  have h1' : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) h1
  have h2 : |cou (x - y) - cou x| ≤ 2 * R / ‖x‖ ^ 2 := by
    have e1 : cou (x - y) - cou x = (‖x‖ - ‖x - y‖) / (‖x - y‖ * ‖x‖) := by
      unfold cou
      field_simp
    have e2 : |‖x‖ - ‖x - y‖| ≤ R := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rwa [sub_sub_cancel]
    rw [e1, abs_div, abs_of_pos (mul_pos h1' hx0), div_le_div_iff₀ (mul_pos h1' hx0)
      (by positivity)]
    have h3 : |‖x‖ - ‖x - y‖| * ‖x‖ ^ 2 ≤ R * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    have h4 : R * ‖x‖ * (‖x‖ / 2) ≤ R * ‖x‖ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- The integral of a derivative of a smooth charge vanishes. -/
theorem integral_pdv_eq_zero {f : E3 → H} (hf : Smooth f) (a : Fin 3) :
    ∫ y, pdv a f y = 0 := by
  have hi : Integrable f := hf.charge.1.integrable_of_hasCompactSupport hf.2
  have hi' : Integrable (pdv a f) :=
    (hf.pdv a).charge.1.integrable_of_hasCompactSupport (hf.pdv a).2
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : E3 => (1 : ℝ)) (g := f) (v := bv a) (by simp)
    (by simp only [one_smul]; exact hi') (by simp only [one_smul]; exact hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.1.differentiable (by simp) x)
  simpa [pdv] using h

/-- Green's formula for the cut-off potential. -/
theorem cut_identity {f : E3 → H} (hf : Smooth f) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (h1 : ∀ x, f x ≠ 0 → χ x = 1) :
    ∫ x, χ x * gsq f x
      = 4 * Real.pi * en f f - ∑ a, ∫ x, pdv a χ x * ⟪pot f x, pdv a (pot f) x⟫ := by
  set u := pot f with hu
  have hus : ContDiff ℝ ∞ u := contDiff_pot hf
  have hud : ∀ a, ContDiff ℝ ∞ (pdv a u) := fun a => contDiff_pdv hus a
  have hw : ContDiff ℝ ∞ (fun x => χ x • u x) := hχ.smul hus
  have hwc : HasCompactSupport (fun x => χ x • u x) := hc.smul_right
  have hwd : ∀ a x, pdv a (fun x => χ x • u x) x = χ x • pdv a u x + pdv a χ x • u x := by
    intro a x
    simp only [pdv]
    rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (hus.differentiable (by simp) x)]
    simp
  -- integrability of the pieces
  have i1 : ∀ a, Integrable (fun x => χ x * ‖pdv a u x‖ ^ 2) := fun a =>
    (hχ.continuous.mul ((hud a).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      hc.mul_right
  have i2 : ∀ a, Integrable (fun x => pdv a χ x * ⟪u x, pdv a u x⟫) := fun a =>
    ((contDiff_pdv hχ a).continuous.mul (hus.continuous.inner (hud a).continuous)
      ).integrable_of_hasCompactSupport (compact_pdv hc a).mul_right
  have i3 : ∀ a, Integrable (fun x => ⟪χ x • u x, pdv a (pdv a u) x⟫) := fun a =>
    (hw.continuous.inner (contDiff_pdv (hud a) a).continuous).integrable_of_hasCompactSupport
      (hwc.mono fun x hx h => hx (by simp [h]))
  have ibp : ∀ a, ∫ x, ⟪χ x • u x, pdv a (pdv a u) x⟫
      = -((∫ x, χ x * ‖pdv a u x‖ ^ 2) + ∫ x, pdv a χ x * ⟪u x, pdv a u x⟫) := by
    intro a
    have j1 : Integrable (fun x => ⟪pdv a (fun x => χ x • u x) x, pdv a u x⟫) :=
      ((contDiff_pdv hw a).continuous.inner (hud a).continuous).integrable_of_hasCompactSupport
        ((compact_pdv hwc a).mono fun x hx h => hx (by simp [h]))
    have j3 : Integrable (fun x => ⟪χ x • u x, pdv a u x⟫) :=
      (hw.continuous.inner (hud a).continuous).integrable_of_hasCompactSupport
        (hwc.mono fun x hx h => hx (by simp [h]))
    have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
      (B := innerSL ℝ) (f := fun x => χ x • u x) (g := pdv a u) (v := bv a)
      j1 (i3 a) j3 (fun x _ => hw.differentiable (by simp) x)
      (fun x _ => (hud a).differentiable (by simp) x)
    change (∫ x, ⟪χ x • u x, pdv a (pdv a u) x⟫)
      = -∫ x, ⟪pdv a (fun x => χ x • u x) x, pdv a u x⟫ at h
    rw [h, ← integral_add (i1 a) (i2 a)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hwd, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have lhs : ∑ a, ∫ x, ⟪χ x • u x, pdv a (pdv a u) x⟫ = -(4 * Real.pi) * en f f := by
    rw [← integral_finsetSum _ (fun a _ => i3 a), en, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← inner_sum, show (∑ a, pdv a (pdv a u) x) = lap u x from rfl, hu, lap_pot hf,
      real_inner_smul_left, real_inner_smul_right]
    rcases eq_or_ne (f x) 0 with h0 | h0
    · simp [h0]
    · rw [h1 x h0, one_mul, real_inner_comm]
  have hg : ∫ x, χ x * gsq f x = ∑ a, ∫ x, χ x * ‖pdv a u x‖ ^ 2 := by
    rw [← integral_finsetSum _ (fun a _ => i1 a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [gsq]
    rw [Finset.mul_sum]
  simp only [ibp, Finset.sum_neg_distrib, Finset.sum_add_distrib] at lhs
  rw [hg]
  linarith

/-- The cut-off energy of the gradient is at most `4π en f f + ε` on large balls. -/
theorem exists_cut {f : E3 → H} (hf : Smooth f) (ρ₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ρ₁ ≤ R ∧ ∫ x in closedBall (0 : E3) R, gsq f x ≤ 4 * Real.pi * en f f + ε := by
  obtain ⟨b, hb⟩ : ∃ b : ContDiffBump (0 : E3), b.rIn = 1 ∧ b.rOut = 2 :=
    ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  have hbs : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨K, hK⟩ := (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨R0', hR0'⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : E3)
  set R0 : ℝ := max R0' 1 with hR0
  have hR01 : 1 ≤ R0 := le_max_right _ _
  have hfz : ∀ y, f y ≠ 0 → ‖y‖ ≤ R0 := fun y hy => by
    have := hR0' (subset_tsupport _ hy)
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  have hdz : ∀ a y, pdv a f y ≠ 0 → ‖y‖ ≤ R0 := by
    intro a y hy
    have h2 : y ∈ tsupport f := by
      refine support_fderiv_subset ℝ (f := f) ?_
      intro h
      exact hy (by simp [pdv, h])
    have := hR0' h2
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  set A : ℝ := ∫ y, ‖f y‖ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  set B : ℝ := ∑ a, ∫ y, ‖pdv a f y‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  set V : ℝ := volume.real (closedBall (0 : E3) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- the constant of the boundary term
  set C : ℝ := 3 * (K * (2 * A) * (2 * R0 * B)) * (8 * V) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  set R : ℝ := max (max ρ₁ (2 * R0)) (C / ε) with hR
  have hR1 : ρ₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : 2 * R0 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR3 : C / ε ≤ R := le_max_right _ _
  have hRpos : 0 < R := by linarith
  refine ⟨R, hR1, ?_⟩
  set χ : E3 → ℝ := fun x => b (R⁻¹ • x) with hχdef
  have hχ : ContDiff ℝ ∞ χ := hbs.comp (contDiff_const_smul _)
  have hχc : HasCompactSupport χ :=
    b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hRpos.ne'))
  have hχ1 : ∀ x, ‖x‖ ≤ R → χ x = 1 := by
    intro x hx
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hRpos.le, hb.1,
      inv_mul_le_iff₀ hRpos, mul_one]
    exact hx
  have hid := cut_identity hf hχ hχc (fun x hx => hχ1 x (by linarith [hfz x hx]))
  have hgc : Continuous (gsq f) := continuous_gsq hf
  have hle : ∫ x in closedBall (0 : E3) R, gsq f x ≤ ∫ x, χ x * gsq f x := by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_mono ?_ ?_ fun x => ?_
    · exact (hgc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    · exact (hχ.continuous.mul hgc).integrable_of_hasCompactSupport hχc.mul_right
    · by_cases hx : x ∈ closedBall (0 : E3) R
      · rw [indicator_of_mem hx, hχ1 x (by simpa using hx), one_mul]
      · rw [indicator_of_notMem hx]
        exact mul_nonneg b.nonneg (gsq_nonneg _ _)
  -- the derivative of the cut-off
  have hχd : ∀ a x, pdv a χ x = R⁻¹ * fderiv ℝ b (R⁻¹ • x) (bv a) := by
    intro a x
    have h2 : HasFDerivAt χ ((fderiv ℝ b (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E3))
        x :=
      ((hbs.differentiable (by simp) _).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul R⁻¹)
    simp only [pdv]
    rw [h2.fderiv]
    simp
  have hbd : ∀ a, |∫ x, pdv a χ x * ⟪pot f x, pdv a (pot f) x⟫|
      ≤ K * (2 * A) * (2 * R0 * B) * (8 * V) / R := by
    intro a
    have hpt : ∀ x, ‖pdv a χ x * ⟪pot f x, pdv a (pot f) x⟫‖
        ≤ (closedBall (0 : E3) (2 * R)).indicator
            (fun _ => K * (2 * A) * (2 * R0 * B) / R ^ 4) x := by
      intro x
      by_cases hin : ‖x‖ < R
      · have h0 : fderiv ℝ b (R⁻¹ • x) = 0 := by
          have h3 : (b : E3 → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] fun _ => 1 := by
            refine b.eventuallyEq_one_of_mem_ball ?_
            rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hRpos.le, hb.1,
              inv_mul_lt_iff₀ hRpos, mul_one]
            exact hin
          rw [h3.fderiv_eq]
          simp
        rw [hχd, h0]
        simp only [zero_apply, mul_zero, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      by_cases hout : 2 * R < ‖x‖
      · have h0 : fderiv ℝ b (R⁻¹ • x) = 0 := by
          refine fderiv_of_notMem_tsupport ℝ (f := (b : E3 → ℝ)) ?_
          rw [b.tsupport_eq, mem_closedBall_zero_iff, norm_smul, norm_inv,
            Real.norm_of_nonneg hRpos.le, hb.2, inv_mul_le_iff₀ hRpos]
          linarith
        rw [hχd, h0]
        simp only [zero_apply, mul_zero, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      rw [indicator_of_mem (by simpa using not_lt.1 hout)]
      have hxR : R ≤ ‖x‖ := not_lt.1 hin
      have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hRpos hxR
      have b1 : ‖pdv a χ x‖ ≤ K / R := by
        rw [hχd, norm_mul, norm_inv, Real.norm_of_nonneg hRpos.le, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_bv, mul_one]
        exact hK _
      have b2 : ‖pot f x‖ ≤ 2 * A / R := by
        refine (norm_pot_le hf.charge hfz (hR2.trans hxR) hx0).trans ?_
        rw [div_mul_eq_mul_div, ← hA]
        exact div_le_div_of_nonneg_left (by positivity) hRpos hxR
      have b3 : ‖pdv a (pot f) x‖ ≤ 2 * R0 * B / R ^ 2 := by
        rw [pdv_pot hf]
        refine (norm_pot_le_two (hf.pdv a).charge (integral_pdv_eq_zero hf a) (hdz a)
          (by positivity) (hR2.trans hxR) hx0).trans ?_
        have h5 : ∫ y, ‖pdv a f y‖ ≤ B :=
          Finset.single_le_sum (f := fun a => ∫ y, ‖pdv a f y‖)
            (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ a)
        rw [div_mul_eq_mul_div]
        refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · exact mul_le_mul_of_nonneg_left h5 (by positivity)
        · exact pow_le_pow_left₀ hRpos.le hxR 2
      rw [norm_mul]
      refine (mul_le_mul b1 ((norm_inner_le_norm _ _).trans
        (mul_le_mul b2 b3 (norm_nonneg _) (by positivity))) (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_)
      field_simp
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ?_ (ae_of_all _ hpt)).trans (le_of_eq ?_)
    · exact (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      have h6 : volume.real (closedBall (0 : E3) (2 * R)) = (2 * R) ^ 3 * V := by
        rw [hV, Measure.addHaar_real_closedBall' volume (0 : E3) (by positivity),
          finrank_euclideanSpace_fin]
      rw [h6]
      field_simp
      ring
  have hsum : -∑ a, ∫ x, pdv a χ x * ⟪pot f x, pdv a (pot f) x⟫ ≤ C / R := by
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine (Finset.sum_le_sum fun a _ => hbd a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hC]
    ring
  have hCR : C / R ≤ ε := by
    rw [div_le_iff₀ hRpos]
    rw [div_le_iff₀ hε] at hR3
    linarith
  linarith

/-- The Coulomb energy of a smooth charge is nonnegative. -/
theorem en_nonneg_smooth {f : E3 → H} (hf : Smooth f) : 0 ≤ en f f := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hπ := Real.pi_pos
  obtain ⟨R, -, h⟩ := exists_cut hf 0 (ε := 4 * Real.pi * ε) (by positivity)
  have h0 : 0 ≤ ∫ x in closedBall (0 : E3) R, gsq f x :=
    integral_nonneg fun _ => gsq_nonneg _ _
  have h2 : 0 ≤ 4 * Real.pi * (en f f + ε) := by
    rw [mul_add]; linarith
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

end Results.Wall.TwoCharge
