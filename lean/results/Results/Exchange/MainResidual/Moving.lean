import Results.Exchange.MainResidual.One

/-! The one-electron residual of an electron whose position is not smoothed. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

/-- Away from `2R₀` the smoothing does nothing. -/
theorem star_far {a : ℝ} (hR : 0 < R0 a) {c y : E3} (h : 2 * R0 a ≤ ‖y - c‖) :
    star a c y = y := by
  have h1 : 1 ≤ ‖y - c‖ / R0 a - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hR]; linarith
  have h2 : sig (‖y - c‖ / R0 a - 1) = 1 := by
    have h3 : ¬ ‖y - c‖ / R0 a - 1 ≤ 0 := by linarith
    simp [sig, h3, h1]
  unfold star
  rw [h2, one_smul, add_sub_cancel]

/-- The attraction logarithm: smoothness, identity (4.4) and gradient. -/
theorem attr_facts {c c' y : E3} {a : ℝ} (_ha : 0 < a) (hc : ‖c - c'‖ = a) (hi : y ≠ c)
    (hj : y ≠ c') :
    ContDiffAt ℝ 2 (fun w => -Real.log (1 + xij c c' a w)) y ∧
    ‖gradient (fun w => -Real.log (1 + xij c c' a w)) y‖ ≤ 2 / (1 + xij c c' a y) := by
  have hxi : ∀ w : E3, 0 ≤ xij c c' a w := by
    intro w
    have h := norm_sub_le_norm_sub_add_norm_sub w c' c
    rw [norm_sub_rev c' c, hc] at h
    unfold xij; linarith
  have h1 : ContDiffAt ℝ 2 (xij c c' a) y :=
    (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hj)).sub
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hi))).add contDiffAt_const
  have hp : 0 < 1 + xij c c' a y := by linarith [hxi y]
  refine ⟨((contDiffAt_const.add h1).log hp.ne').neg, ?_⟩
  have hL : LipschitzWith 2 (xij c c' a) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h2 := abs_norm_sub_norm_le (u - c') (v - c')
    have h3 := abs_norm_sub_norm_le (u - c) (v - c)
    rw [sub_sub_sub_cancel_right] at h2 h3
    have e : xij c c' a u - xij c c' a v
        = (‖u - c'‖ - ‖v - c'‖) - (‖u - c‖ - ‖v - c‖) := by unfold xij; ring
    rw [e, show ((2 : NNReal) : ℝ) * ‖u - v‖ = ‖u - v‖ + ‖u - v‖ by push_cast; ring]
    exact (abs_sub _ _).trans (add_le_add h2 h3)
  have hd := (h1.differentiableAt (by simp)).hasFDerivAt
  have h4 := ((hd.const_add 1).log hp.ne').neg
  have e : ‖gradient (fun w => -Real.log (1 + xij c c' a w)) y‖
      = ‖fderiv ℝ (fun w => -Real.log (1 + xij c c' a w)) y‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  have h5 : fderiv ℝ (fun w => -Real.log (1 + xij c c' a w)) y
      = -((1 + xij c c' a y)⁻¹ • fderiv ℝ (xij c c' a) y) := h4.fderiv
  rw [e, h5, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) hp.le

/-- Identity for an electron with `r > 2R₀`. -/
theorem moving_id {c c' y z : E3} {a t Q : ℝ} (ha : 0 < a) (hR : 5 ≤ R0 a) (hc : ‖c - c'‖ = a)
    (hy : y ≠ c) (hy' : y ≠ c') (hfar : 2 * R0 a < ‖y - c‖) (hd : z - y ≠ 0) (hQ : 0 < Q)
    (hq : |tau (R0 a) ‖y - c‖ - t| ≤ a - Q) :
    let e := a⁻¹ • (c' - c)
    let G := gradient (gE e) (z - y)
    let GA := gradient (fun w => -Real.log (1 + xij c c' a w)) y
    let GF := gradient (fun w => Fpq a (tau (R0 a) ‖w - c‖) t) y
    let τ := tau (R0 a) ‖y - c‖
    L3 c (Hone c c' a z t) y
      = -⟪‖y - c‖⁻¹ • (y - c) - e, G⟫_ℝ - 1 / (2 * ‖z - y‖)
        + L3 c (fun w => -Real.log (1 + xij c c' a w)) y
        + (k1 a t τ * (wR (R0 a) ‖y - c‖ - cR (R0 a))
          - 1 / 2 * (k2 a t τ + k1 a t τ ^ 2) * tau1 (R0 a) ‖y - c‖ ^ 2)
        - (⟪-G, GA⟫_ℝ + ⟪-G, GF⟫_ℝ + ⟪GA, GF⟫_ℝ) := by
  intro e G GA GF τ
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, norm_sub_rev, hc, inv_mul_cancel₀ ha.ne']
  obtain ⟨g1, _, g3, _⟩ := gE_facts he hd
  obtain ⟨p1, p2, p3⟩ := reflect (g := gE e) (z := z) (y := y) g1
  obtain ⟨a1, _⟩ := attr_facts ha hc hy hy'
  obtain ⟨f1, _, f3⟩ := F_facts ha hR hy hQ hq
  have hev : Hone c c' a z t =ᶠ[𝓝 y] fun w => (gE e (z - w) + -Real.log (1 + xij c c' a w))
      + Fpq a (tau (R0 a) ‖w - c‖) t := by
    have h : ∀ᶠ w in 𝓝 y, 2 * R0 a < ‖w - c‖ :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt hfar
    filter_upwards [h] with w hw
    unfold Hone
    rw [star_far (by linarith) hw.le, sub_eq_add_neg (gE (a⁻¹ • (c' - c)) (z - w))]
  have hsum : ContDiffAt ℝ 2 (fun w => gE e (z - w) + -Real.log (1 + xij c c' a w)) y := p1.add a1
  have h1 : L3 c (Hone c c' a z t) y = L3 c (fun w => (gE e (z - w)
      + -Real.log (1 + xij c c' a w)) + Fpq a (tau (R0 a) ‖w - c‖) t) y := by
    have e1 := hev.gradient_eq
    have e2 := (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
    unfold L3
    rw [e1, e2]
  have h2 := L3_add (c := c) hsum f1
  have h3 := L3_add (c := c) p1 a1
  have h4 : gradient (fun w => gE e (z - w) + -Real.log (1 + xij c c' a w)) y = -G + GA := by
    rw [gradient_add' (p1.differentiableAt (by simp)) (a1.differentiableAt (by simp)), p2]
  have h5 : L3 c (fun w => gE e (z - w)) y
      = -⟪‖y - c‖⁻¹ • (y - c) - e, G⟫_ℝ - 1 / (2 * ‖z - y‖) := by
    unfold L3
    rw [p2, p3, g3, inner_neg_right, norm_neg, inner_sub_left]
    change -⟪‖y - c‖⁻¹ • (y - c), G⟫_ℝ - 1 / 2 * (1 / ‖z - y‖ - 2 * ⟪e, G⟫_ℝ - ‖G‖ ^ 2)
      - 1 / 2 * ‖G‖ ^ 2 = _
    ring
  have h6 : ⟪gradient (fun w => gE e (z - w)) y,
      gradient (fun w => -Real.log (1 + xij c c' a w)) y⟫_ℝ = ⟪-G, GA⟫_ℝ := by rw [p2]
  rw [h1, h2, h3, h4, h5, h6, f3, inner_add_left]
  ring

end Results.Exchange.MR
