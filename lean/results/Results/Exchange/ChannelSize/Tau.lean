import Results.Exchange.Channels.Tau
import Results.Exchange.ChannelSize.Fun

/-! Derivatives of the residence function `τ_R` (part of package B15). -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Results.Exchange
namespace ChanSize

/-- `C²` from two derivatives on an open set. -/
theorem contDiffAt_two_on {f g h : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ x ∈ s, HasDerivAt f (g x) x) (hg : ∀ x ∈ s, HasDerivAt g (h x) x)
    (hh : ContinuousOn h s) {x : ℝ} (hx : x ∈ s) : ContDiffAt ℝ 2 f x := by
  have g1 : ContDiffOn ℝ 1 g s := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun y hy => (hg y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hh.congr fun y hy => (hg y hy).deriv
  have f2 : ContDiffOn ℝ 2 f s := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun y hy => (hf y hy).differentiableAt.differentiableWithinAt, by simp,
      g1.congr fun y hy => (hf y hy).deriv⟩
  exact f2.contDiffAt (hs.mem_nhds hx)

/-- `τ_R''`, from the equation of `τ_R`. -/
def tau2 (R r : ℝ) : ℝ := 2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R)

/-- The derivative of `τ_R'`. -/
theorem hasDerivAt_tau1 (R : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (tau1 R) (tau2 R r) r := by
  have gc := Chan.gt_continuous R
  have hG : HasDerivAt (fun r => -∫ q in (0 : ℝ)..r, Chan.gt R q) (-Chan.gt R r) r :=
    ((gc.integral_hasStrictDerivAt 0 r).hasDerivAt).neg
  have hA : HasDerivAt (fun r : ℝ => 2 * (r ^ 2)⁻¹) (2 * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    refine (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul 2).congr_deriv ?_
    norm_num
  have hE : HasDerivAt (fun r : ℝ => Real.exp (2 * r)) (Real.exp (2 * r) * 2) r := by
    simpa using ((hasDerivAt_id r).const_mul 2).exp
  have h := (hA.mul hE).mul hG
  have e : tau1 R =ᶠ[𝓝 r] fun r => 2 * (r ^ 2)⁻¹ * Real.exp (2 * r)
      * -∫ q in (0 : ℝ)..r, Chan.gt R q := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    rw [Chan.tau1_G, Chan.gt_Ioi R hs.le]
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  have v : tau1 R r = 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * -∫ q in (0 : ℝ)..r, Chan.gt R q :=
    e.self_of_nhds
  unfold tau2
  rw [v]
  simp only [Pi.mul_apply]
  unfold Chan.gt
  rw [neg_mul, Real.exp_neg]
  field_simp
  ring

/-- `0 ≤ τ_R' ≤ 3`. -/
theorem tau1_mem {R : ℝ} (hR : 10 ≤ R) {r : ℝ} (hr : 0 < r) : 0 ≤ tau1 R r ∧ tau1 R r ≤ 3 := by
  refine ⟨Chan.tau1_nonneg R hr.le, ?_⟩
  rcases le_or_gt r 1 with h | h
  · linarith [Chan.tau1_le_near hR hr h]
  · have h1 := Chan.tau1_le_far R hr
    have h2 : 1 / r ≤ 1 := by rw [div_le_one hr]; exact h.le
    have h3 : 1 / (2 * r ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith

/-- The derivative of `τ_R` away from the origin. -/
theorem hasDerivAt_tau {R : ℝ} (hR : 10 ≤ R) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (tau R) (tau1 R r) r := by
  have hc : ContinuousOn (tau1 R) (Ioi 0) := fun s hs =>
    (hasDerivAt_tau1 R hs).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (Chan.tau1_int hR le_rfl hr.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hasDerivAt_tau1 R hr).continuousAt

/-- `τ_R` is `C²` away from the origin. -/
theorem contDiffAt_tau {R : ℝ} (hR : 10 ≤ R) {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (tau R) r := by
  refine contDiffAt_two_on (s := Ioi 0) (g := tau1 R) (h := tau2 R) isOpen_Ioi
    (fun t ht => hasDerivAt_tau hR ht) (fun t ht => hasDerivAt_tau1 R ht) ?_ hr
  have h1 : ContinuousOn (tau1 R) (Ioi 0) := fun s hs =>
    (hasDerivAt_tau1 R hs).continuousAt.continuousWithinAt
  unfold tau2
  exact ((continuousOn_const.mul h1).sub ((continuousOn_const.mul h1).div continuousOn_id
    fun s (hs : 0 < s) => hs.ne')).sub
    (continuousOn_const.mul ((Chan.wR_continuous R).continuousOn.sub continuousOn_const))

/-- `τ_R` is `3`-Lipschitz on the half line. -/
theorem tau_lip {R : ℝ} (hR : 10 ≤ R) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |tau R r - tau R s| ≤ 3 * |r - s| := by
  wlog h : s ≤ r generalizing r s
  · rw [abs_sub_comm, abs_sub_comm r]
    exact this hs hr (le_of_not_ge h)
  have e : tau R r - tau R s = ∫ q in s..r, tau1 R q := by
    have := intervalIntegral.integral_add_adjacent_intervals (Chan.tau1_int hR le_rfl hs)
      (Chan.tau1_int hR hs h)
    unfold tau
    linarith
  rw [e, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun q hq => ?_
  rw [uIoc_of_le h] at hq
  have q0 : 0 < q := lt_of_le_of_lt hs hq.1
  rw [Real.norm_of_nonneg (tau1_mem hR q0).1]
  exact (tau1_mem hR q0).2

end ChanSize
end Results.Exchange
