import Results.Exchange.MainResidual.Funs

/-! The main function as a function of one electron: its three pieces. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

/-- `log f(|d| + d·e)`. -/
def gE (e d : E3) : ℝ := Real.log (frep (‖d‖ + ⟪d, e⟫_ℝ))

/-- The part of `h` that depends on one electron at `y`; the other has starred position `z` and
`τ = t`. -/
def Hone (c c' : E3) (a : ℝ) (z : E3) (t : ℝ) (y : E3) : ℝ :=
  gE (a⁻¹ • (c' - c)) (z - star a c y) - Real.log (1 + xij c c' a (star a c y))
    + Fpq a (tau (R0 a) ‖y - c‖) t

/-- A `C²` function has jets along lines. -/
theorem jet_of_contDiffAt {u : E3 → ℝ} {y v : E3} (hu : ContDiffAt ℝ 2 u y) :
    Jet (fun s : ℝ => u (y + s • v)) (fderiv ℝ u y v) (iteratedFDeriv ℝ 2 u y ![v, v]) := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hc : Tendsto (fun s : ℝ => y + s • v) (𝓝 0) (𝓝 y) := by
    have := (hl 0).continuousAt
    simpa [ContinuousAt] using this
  have he : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u z := by
    filter_upwards [hu.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  refine ⟨fun s => fderiv ℝ u (y + s • v) v, ?_, ?_, ?_⟩
  · filter_upwards [hc.eventually he] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hl s)
  · exact congrArg (fun z => fderiv ℝ u z v) (by rw [zero_smul, add_zero])
  · have h6 : HasFDerivAt (fun z => fderiv ℝ u z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hf.hasFDerivAt
    have h7 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
    rw [← h7] at h6
    have h8 := h6.comp_hasDerivAt (0 : ℝ) (hl 0)
    rw [h7] at h8
    rw [iteratedFDeriv_two_apply]
    exact h8

/-- Gradient and Laplacian of `w ↦ g(z - w)`. -/
theorem reflect {g : E3 → ℝ} {z y : E3} (hg : ContDiffAt ℝ 2 g (z - y)) :
    ContDiffAt ℝ 2 (fun w => g (z - w)) y ∧
    gradient (fun w => g (z - w)) y = -gradient g (z - y) ∧
    Laplacian.laplacian (fun w => g (z - w)) y = Laplacian.laplacian g (z - y) := by
  have hc : ContDiffAt ℝ 2 (fun w => g (z - w)) y :=
    hg.comp y (contDiffAt_const.sub contDiffAt_id)
  have key : ∀ v : E3, fderiv ℝ (fun w => g (z - w)) y v = -(fderiv ℝ g (z - y) v) ∧
      iteratedFDeriv ℝ 2 (fun w => g (z - w)) y ![v, v]
        = iteratedFDeriv ℝ 2 g (z - y) ![v, v] := by
    intro v
    have j := jet_of_contDiffAt (v := -v) hg
    have e : (fun s : ℝ => g (z - y + s • -v)) = fun s : ℝ => g (z - (y + s • v)) := by
      funext s; rw [smul_neg]; congr 1; abel
    rw [e] at j
    have h := jet_apply (u := fun w => g (z - w)) hc j
    refine ⟨by rw [h.1, map_neg], ?_⟩
    rw [h.2, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp
  refine ⟨hc, ?_, ?_⟩
  · refine ext_inner_right ℝ fun v => ?_
    rw [inner_neg_left, inner_gradient_left, inner_gradient_left]
    exact (key v).1
  · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact Finset.sum_congr rfl fun i _ => (key _).2

/-- `|d| + d·e ≥ 0` for a unit vector `e`. -/
theorem X_nonneg {e : E3} (he : ‖e‖ = 1) (d : E3) : 0 ≤ ‖d‖ + ⟪d, e⟫_ℝ := by
  have := (abs_le.1 (abs_real_inner_le_norm d e)).1
  rw [he, mul_one] at this
  linarith

/-- The repulsion logarithm: smoothness, gradient and Laplacian. -/
theorem gE_facts {e d : E3} (he : ‖e‖ = 1) (hd : d ≠ 0) :
    ContDiffAt ℝ 2 (gE e) d ∧
    gradient (gE e) d = L1 (‖d‖ + ⟪d, e⟫_ℝ) • (‖d‖⁻¹ • d + e) ∧
    Laplacian.laplacian (gE e) d
      = 1 / ‖d‖ - 2 * ⟪e, gradient (gE e) d⟫_ℝ - ‖gradient (gE e) d‖ ^ 2 ∧
    ‖gradient (gE e) d‖ ≤ 2 * min 1 (√(‖d‖ * (1 + (‖d‖ + ⟪d, e⟫_ℝ))))⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := frep_E3 he hd
  have hc : ContDiffAt ℝ 2 (gE e) d := h1
  have hX := X_nonneg he d
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have hpos : ∀ d : E3, 0 < frep (‖d‖ + ⟪d, e⟫_ℝ) := fun d => by
    have := one_le_frep (X_nonneg he d); linarith
  have hgrad : gradient (gE e) d = L1 (‖d‖ + ⟪d, e⟫_ℝ) • (‖d‖⁻¹ • d + e) := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left]
    have jn := (Jet.line d v).norm (by simpa using hd)
    have ji := (Jet.line d v).inner (Jet.const e)
    have jX := jn.add ji
    have h0 : d + (0 : ℝ) • v = d := by rw [zero_smul, add_zero]
    have hL := hasDerivAt_logf hX
    have jg := jX.comp (f := fun t => Real.log (frep t)) (f1 := L1) (f2 := L2 (‖d‖ + ⟪d, e⟫_ℝ))
      (by simpa only [h0] using hL.1) (by simpa only [h0] using hL.2)
    have h := (jet_apply (u := gE e) (v := v) hc jg).1
    rw [h]
    simp only [h0, inner_zero_right, zero_add]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_comm e v]
    ring
  refine ⟨hc, hgrad, ?_, h3⟩
  have hexp : (fun d => Real.exp (gE e d)) = fun d => frep (‖d‖ + ⟪d, e⟫_ℝ) :=
    funext fun d => Real.exp_log (hpos d)
  have h4 := comp_E3 (k := Real.exp) (g := gE e) (y := d) Real.contDiff_exp.contDiffAt hc
  rw [hexp, Real.deriv_exp, Real.deriv_exp,
    show Real.exp (gE e d) = frep (‖d‖ + ⟪d, e⟫_ℝ) from congrFun hexp d] at h4
  rw [h4.1, h4.2, real_inner_smul_right] at h2
  have hf := hpos d
  have h5 : frep (‖d‖ + ⟪d, e⟫_ℝ) * (-Laplacian.laplacian (gE e) d
      - ‖gradient (gE e) d‖ ^ 2 - 2 * ⟪e, gradient (gE e) d⟫_ℝ + 1 / ‖d‖) = 0 := by
    linear_combination h2
  have h6 := (mul_eq_zero.1 h5).resolve_left hf.ne'
  linarith

/-- The part `F` of `h`, as a function of one electron. -/
theorem F_facts {c y : E3} {a t Q : ℝ} (ha : 0 < a) (hR : 5 ≤ R0 a) (hy : y ≠ c) (hQ : 0 < Q)
    (hq : |tau (R0 a) ‖y - c‖ - t| ≤ a - Q) :
    ContDiffAt ℝ 2 (fun w => Fpq a (tau (R0 a) ‖w - c‖) t) y ∧
    ‖gradient (fun w => Fpq a (tau (R0 a) ‖w - c‖) t) y‖ ≤ 20 * wR (R0 a) ‖y - c‖ / Q ∧
    L3 c (fun w => Fpq a (tau (R0 a) ‖w - c‖) t) y
      = k1 a t (tau (R0 a) ‖y - c‖) * (wR (R0 a) ‖y - c‖ - cR (R0 a))
        - 1 / 2 * (k2 a t (tau (R0 a) ‖y - c‖) + k1 a t (tau (R0 a) ‖y - c‖) ^ 2)
          * tau1 (R0 a) ‖y - c‖ ^ 2 := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  set τ := tau (R0 a) ‖y - c‖ with hτ
  have hlt : |τ - t| < a := by linarith
  have hk : ContDiffAt ℝ 2 (fun x => Fpq a x t) τ := contDiffAt_Fpq ha hlt
  have ht := contDiffAt_tau hR hr
  have hg : ContDiffAt ℝ 2 (fun r => Fpq a (tau (R0 a) r) t) ‖y - c‖ := by
    exact ContDiffAt.comp (g := fun x => Fpq a x t) (f := tau (R0 a)) ‖y - c‖ hk ht
  have hcomp : ContDiffAt ℝ 2 (fun w => Fpq a (tau (R0 a) ‖w - c‖) t) y :=
    hg.comp (f := fun w => ‖w - c‖) y
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy))
  have hd1 : deriv (fun x => Fpq a x t) τ = k1 a t τ := (hasDerivAt_Fpq ha hlt).deriv
  have hev : ∀ᶠ x in 𝓝 τ, deriv (fun x => Fpq a x t) x = k1 a t x := by
    have : ∀ᶠ x in 𝓝 τ, |x - t| < a :=
      (continuous_abs.comp (continuous_sub_right t)).continuousAt.eventually_lt_const hlt
    filter_upwards [this] with x hx using (hasDerivAt_Fpq ha hx).deriv
  have hd2 : deriv (deriv (fun x => Fpq a x t)) τ = k2 a t τ := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    exact (hasDerivAt_k1 ha hlt).deriv
  refine ⟨hcomp, ?_, ?_⟩
  · have h := (radial (g := fun r => Fpq a (tau (R0 a) r) t) hy hg).1
    have hd : deriv (fun r => Fpq a (tau (R0 a) r) t) ‖y - c‖
        = k1 a t τ * tau1 (R0 a) ‖y - c‖ :=
      (HasDerivAt.comp (h₂ := fun x => Fpq a x t) (h := tau (R0 a)) ‖y - c‖
        (hasDerivAt_Fpq ha hlt) (tau_deriv hR hr).1).deriv
    rw [h, hd, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hr.ne', Real.norm_eq_abs,
      abs_mul]
    have b1 := (k_bounds ha hQ hq).1
    obtain ⟨t0, t1⟩ := tau1_bounds hR hr
    rw [abs_of_nonneg t0]
    refine (mul_le_mul b1 t1 t0 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  · rw [L3_tau hR hy (k := fun x => Fpq a x t) hk, ← hτ, hd1, hd2]

end Results.Exchange.MR
