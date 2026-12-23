module

public import NextOrder.Dynamics.Nodes

/-!
# The phase near a return (node PHASE of RETURNS)

Let `z = (x,p)` be on the energy surface, `(q_s,p_s) = Φ^s z` and `δ_s = ∫_0^s 2W(q)`.  The function
`θ(s) = δ_s + p_s·(x - q_s)` has the derivative `∇W(q_s)·(x - q_s)`.  At a return `s₀` it vanishes,
and its own derivative there is `-2p·∇W(x)`.  So `θ(s₀+σ) = θ(s₀) - σ² p·∇W(x) + o(σ²)`
(`Ret.phase_return` with `σ = √h t'`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Asymptotics
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-- Taylor's formula of order two at a critical point: `θ(s₀+σ) = θ(s₀) + (a/2)σ² + o(σ²)`, if
`θ'(s₀) = 0` and `θ''(s₀) = a`.  Nothing is assumed about `θ''` near `s₀`. -/
theorem taylor_two {θ θ' : ℝ → ℝ} {s₀ a : ℝ} (h : ∀ s, HasDerivAt θ (θ' s) s) (h0 : θ' s₀ = 0)
    (h2 : HasDerivAt θ' a s₀) :
    (fun σ => θ (s₀ + σ) - θ s₀ - a / 2 * σ ^ 2) =o[𝓝 0] fun σ => σ ^ 2 := by
  rw [isLittleO_iff]
  intro ε hε
  have h3 := (hasDerivAt_iff_isLittleO_nhds_zero.1 h2).def hε
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun σ hσ => ?_⟩
  have h5 (u : ℝ) : HasDerivAt (fun σ => θ (s₀ + σ) - θ s₀ - a / 2 * σ ^ 2)
      (θ' (s₀ + u) - a * u) u := by
    have e1 : HasDerivAt (fun σ => θ (s₀ + σ)) (θ' (s₀ + u)) u :=
      (h (s₀ + u)).comp_const_add s₀ u
    refine ((e1.sub_const _).sub ((hasDerivAt_pow 2 u).const_mul (a / 2))).congr_deriv ?_
    push_cast; ring
  have h6 := (convex_uIcc 0 σ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε * ‖σ‖)
    (fun u _ => (h5 u).hasDerivWithinAt) (fun u hu => ?_) left_mem_uIcc right_mem_uIcc
  · simp only [add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at h6
    rwa [mul_assoc, ← pow_two, ← norm_pow] at h6
  · have h7 : ‖u‖ ≤ ‖σ‖ := by simpa using abs_sub_left_of_mem_uIcc hu
    have h8 := h4 u (mem_ball_zero_iff.2 (h7.trans_lt (mem_ball_zero_iff.1 hσ)))
    rw [h0, sub_zero, smul_eq_mul, mul_comm u a] at h8
    exact h8.trans (by gcongr)

/-- PHASE.  The phase near a return, on the scale `√h` in time. -/
theorem phase_return {v₀ B : ℝ} (hW : Pots W V v₀ B) {z : Phase d} (hz : z ∈ shell W) {s₀ : ℝ}
    (h0 : flow W s₀ z = z) (t' : ℝ) :
    Tendsto (fun h : ℝ => (orbInt W (fun x => 2 * W x) z (s₀ + √h * t') -
        orbInt W (fun x => 2 * W x) z s₀ +
        ⟪(flow W (s₀ + √h * t') z).2, z.1 - (flow W (s₀ + √h * t') z).1⟫_ℝ) / h) (𝓝[>] 0)
      (𝓝 (-(t' ^ 2 * ⟪z.2, gradient W z.1⟫_ℝ))) := by
  have hP := hW.isPotential
  have hΦ := Dyn.isGlobalFlow hP
  have hWc : Continuous W := hP.smooth.continuous
  set q : ℝ → Pos d := fun s => (flow W s z).1 with hq
  set p : ℝ → Pos d := fun s => (flow W s z).2 with hp
  have hq0 : q s₀ = z.1 := by simp only [hq, h0]
  have hp0 : p s₀ = z.2 := by simp only [hp, h0]
  have hq' (s : ℝ) : HasDerivAt q ((2 : ℝ) • p s) s := (hΦ.hasDerivAt s z).fst
  have hp' (s : ℝ) : HasDerivAt p (gradient W (q s)) s := (hΦ.hasDerivAt s z).snd
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun s => (hq' s).continuousAt
  have hx (s : ℝ) : HasDerivAt (fun s => z.1 - q s) (-((2 : ℝ) • p s)) s := (hq' s).const_sub z.1
  -- the function `θ` and its derivative
  let θ : ℝ → ℝ := fun s => orbInt W (fun x => 2 * W x) z s + ⟪p s, z.1 - q s⟫_ℝ
  have hθ (s : ℝ) : HasDerivAt θ ⟪gradient W (q s), z.1 - q s⟫_ℝ s := by
    have h1 : HasDerivAt (fun s => orbInt W (fun x => 2 * W x) z s) (2 * W (q s)) s :=
      (show Continuous fun s => 2 * W (q s) by fun_prop).integral_hasStrictDerivAt 0 s |>.hasDerivAt
    have h2 := (hp' s).inner ℝ (hx s)
    have h3 : ‖p s‖ ^ 2 = W (q s) := (Dyn.flow_mem_shell hP s z).2 hz
    refine (h1.add h2).congr_deriv ?_
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, h3]
    ring
  -- its derivative at the return
  have hG : Differentiable ℝ (gradient W) :=
    (Dyn.contDiff_gradient (n := 1) (hP.smooth.of_le (by norm_cast))).differentiable (by simp)
  have hθ' : HasDerivAt (fun s => ⟪gradient W (q s), z.1 - q s⟫_ℝ)
      (-(2 * ⟪z.2, gradient W z.1⟫_ℝ)) s₀ := by
    have h1 := ((hG (q s₀)).hasFDerivAt.comp_hasDerivAt s₀ (hq' s₀)).inner ℝ (hx s₀)
    refine h1.congr_deriv ?_
    simp only [hq0, hp0, Function.comp_apply, sub_self, inner_zero_right, add_zero]
    rw [inner_neg_right, inner_smul_right, real_inner_comm]
  have hT := taylor_two hθ (by simp only [hq0, sub_self, inner_zero_right]) hθ'
  have h1 : θ s₀ = orbInt W (fun x => 2 * W x) z s₀ := by
    simp only [θ, hq0, sub_self, inner_zero_right, add_zero]
  -- the substitution `σ = √h t'`
  have hs : Tendsto (fun h : ℝ => √h * t') (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => √h * t' := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : (fun h : ℝ => θ (s₀ + √h * t') - θ s₀ - -(2 * ⟪z.2, gradient W z.1⟫_ℝ) / 2 *
      (√h * t') ^ 2) =o[𝓝[>] 0] fun h : ℝ => h := by
    refine (hT.comp_tendsto hs).trans_isBigO (.of_bound (t' ^ 2) ?_)
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Function.comp_apply]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hh), norm_mul, mul_comm, Real.norm_of_nonneg (sq_nonneg t')]
  have h3 := h2.tendsto_div_nhds_zero.const_add (-(t' ^ 2 * ⟪z.2, gradient W z.1⟫_ℝ))
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := ne_of_gt hh
  rw [h1, mul_pow, Real.sq_sqrt (le_of_lt hh)]
  simp only [θ]
  field_simp
  ring

end Ret

end NextOrder
