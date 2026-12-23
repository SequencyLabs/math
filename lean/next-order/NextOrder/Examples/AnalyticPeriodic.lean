module

public import NextOrder.Examples.Atoms
public import NextOrder.Stub.X11
public import NextOrder.Stub.X12

/-!
# Real analytic periodic potentials (Corollary 9.3 (c))

`null_of_analytic_periodic`: if `W` is real analytic and periodic, then `σ(𝒵) = 0`.

Proof.  Suppose `σ(𝒵) > 0`.  On a ball of parameters `y = (x,v)` there is an analytic return time
`θ(y)` of `s(y) = (x, √W(x) v/|v|)`, and the action integral over it is a constant `s₁ > 0`
(`Atoms.lean`).  For every point `z ∈ Σ` let `T(z)` be the time when the action integral is equal to
`s₁` (`actTime`).  It is at most `s₁/(2c)` if `W ≥ c > 0`, and `T(s(y))` is analytic for `v ≠ 0`,
by the implicit function theorem.  So `Φ^{T(s(y))}(s(y)) - s(y)` is analytic on the connected set
`{v ≠ 0}` and vanishes on a ball: it vanishes everywhere.  Hence every orbit on `Σ` has a period
`≤ s₁/(2c)` and stays in a ball of a fixed radius around its initial position.  But any two points
of `ℝ^d` are connected by an orbit on `Σ` (`exists_connecting_flow`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Ex

variable {d : ℕ} {W : Pos d → ℝ}

/-! ### The time after which the action integral has a given value -/

theorem strictMono_act (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W) :
    StrictMono fun t => act W t z := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(Dyn.hasDerivAt_act hW t z).deriv,
    show ‖(flow W t z).2‖ ^ 2 = W (flow W t z).1 from (Dyn.flow_mem_shell hW t z).2 hz]
  exact mul_pos two_pos (hW.pos _)

/-- The action integral grows at least like `2ct` if `W ≥ c`. -/
theorem le_act (hW : IsPotential W) {c : ℝ} (hc : ∀ x, c ≤ W x) {z : Phase d} (hz : z ∈ shell W)
    {t : ℝ} (ht : 0 ≤ t) : 2 * c * t ≤ act W t z := by
  have h1 := intervalIntegral.integral_mono_on (a := 0) (b := t) (f := fun _ => 2 * c)
    (g := fun s => 2 * ‖(flow W s z).2‖ ^ 2) (μ := volume) ht
    intervalIntegrable_const ((Dyn.continuous_actIntegrand hW z).intervalIntegrable _ _)
    fun s _ => by
      rw [show ‖(flow W s z).2‖ ^ 2 = W (flow W s z).1 from (Dyn.flow_mem_shell hW s z).2 hz]
      linarith [hc (flow W s z).1]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [act]; linarith

theorem exists_act_eq (hW : IsPotential W) {c : ℝ} (hc0 : 0 < c) (hc : ∀ x, c ≤ W x) {s₁ : ℝ}
    (hs : 0 < s₁) {z : Phase d} (hz : z ∈ shell W) :
    ∃ t ∈ Ioc 0 (s₁ / (2 * c)), act W t z = s₁ := by
  have h0 : 0 ≤ s₁ / (2 * c) := by positivity
  have h1 := le_act hW hc hz h0
  rw [mul_div_cancel₀ _ (by positivity)] at h1
  have hcont : Continuous fun t => act W t z :=
    continuous_iff_continuousAt.2 fun t => (Dyn.hasDerivAt_act hW t z).continuousAt
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc h0 hcont.continuousOn
    ⟨by simp only [Dyn.act_zero]; exact hs.le, h1⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, ht.2⟩, e⟩
  rw [← h] at e
  simp only [Dyn.act_zero] at e
  exact hs.ne e

open Classical in
/-- The time `T(z)` with `∫_0^{T(z)} 2|p(t)|² dt = s₁`. -/
def actTime (W : Pos d → ℝ) (s₁ : ℝ) (z : Phase d) : ℝ :=
  if h : ∃ t, act W t z = s₁ then h.choose else 0

theorem actTime_eq (hW : IsPotential W) {s₁ t : ℝ} {z : Phase d} (hz : z ∈ shell W)
    (h : act W t z = s₁) : actTime W s₁ z = t := by
  have h1 : ∃ t, act W t z = s₁ := ⟨t, h⟩
  rw [actTime, dite_eq_left h1]
  exact (strictMono_act hW hz).injective (h1.choose_spec.trans h.symm)

/-- `T` is continuous on `Σ`. -/
theorem tendsto_actTime (hW : IsPotential W) {c : ℝ} (hc0 : 0 < c) (hc : ∀ x, c ≤ W x)
    {s₁ : ℝ} (hs : 0 < s₁) {z : Phase d} (hz : z ∈ shell W) :
    Tendsto (actTime W s₁) (𝓝[shell W] z) (𝓝 (actTime W s₁ z)) := by
  obtain ⟨t, -, ht⟩ := exists_act_eq hW hc0 hc hs hz
  rw [actTime_eq hW hz ht]
  have hact : ∀ t, Continuous (act W t) := fun t =>
    continuous_iff_continuousAt.2 fun z => (Dyn.hasFDerivAt_act hW t z).continuousAt
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : act W a z < s₁ := ht ▸ strictMono_act hW hz ha
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hact a).continuousAt.eventually_lt_const h1)] with y hy h2
    obtain ⟨t', -, ht'⟩ := exists_act_eq hW hc0 hc hs hy
    rw [actTime_eq hW hy ht']
    exact (strictMono_act hW hy).lt_iff_lt.1 (h2.trans_eq ht'.symm)
  · have h1 : s₁ < act W a z := ht ▸ strictMono_act hW hz ha
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hact a).continuousAt.eventually_const_lt h1)] with y hy h2
    obtain ⟨t', -, ht'⟩ := exists_act_eq hW hc0 hc hs hy
    rw [actTime_eq hW hy ht']
    exact (strictMono_act hW hy).lt_iff_lt.1 (ht'.trans_lt h2)

/-- `y ↦ T(shellMap W y)` is analytic for `v ≠ 0` if `W` is analytic. -/
theorem contDiffAt_actTime (hW : IsPotential W) (hWω : ContDiff ℝ ω W) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x, c ≤ W x) {s₁ : ℝ} (hs : 0 < s₁) {y : Phase d} (hy : y.2 ≠ 0) :
    ContDiffAt ℝ ω (fun y => actTime W s₁ (shellMap W y)) y := by
  have hz := Dyn.shellMap_mem_shell hW.pos hy
  obtain ⟨t, -, ht⟩ := exists_act_eq hW hc0 hc hs hz
  have hT := actTime_eq hW hz ht
  have hA : ContDiff ℝ ω fun q : ℝ × Phase d => act W q.1 q.2 := Dyn.contDiff_act hW hWω
  have hG : ContDiff ℝ ω fun q : Phase d × ℝ => act W q.2 q.1 - s₁ :=
    (hA.comp (contDiff_snd.prodMk contDiff_fst)).sub contDiff_const
  have hd : fderiv ℝ (fun q : Phase d × ℝ => act W q.2 q.1 - s₁) (shellMap W y, t) (0, 1) ≠ 0 := by
    have h1 : HasDerivAt (fun s : ℝ => act W s (shellMap W y) - s₁)
        (fderiv ℝ (fun q : Phase d × ℝ => act W q.2 q.1 - s₁) (shellMap W y, t) (0, 1)) t := by
      have h2 := HasFDerivAt.comp_hasDerivAt (l := fun q : Phase d × ℝ => act W q.2 q.1 - s₁)
        (f := fun s : ℝ => (shellMap W y, s)) t
        ((hG.differentiable (by simp)) (shellMap W y, t)).hasFDerivAt
        ((hasDerivAt_const t (shellMap W y)).prodMk (hasDerivAt_id t))
      simpa [Function.comp_def] using h2
    rw [h1.unique ((Dyn.hasDerivAt_act hW t (shellMap W y)).sub_const s₁),
      show ‖(flow W t (shellMap W y)).2‖ ^ 2 = W (flow W t (shellMap W y)).1 from
        (Dyn.flow_mem_shell hW t _).2 hz]
    exact (mul_pos two_pos (hW.pos _)).ne'
  obtain ⟨O, U, θ, hO, hqO, hU, hθ, hOU⟩ := Dyn.exists_implicit (n := ω) (by simp) hG
    (q := (shellMap W y, t)) (sub_eq_zero.2 ht) hd
  have h1 : ContDiffAt ℝ ω (fun y => θ (shellMap W y)) y :=
    (hθ.contDiffAt (hU.mem_nhds (hOU _ hqO).1)).comp y (contDiffAt_shellMap hW hWω hy)
  refine h1.congr_of_eventuallyEq ?_
  have hsc : ContinuousAt (shellMap W) y := (contDiffAt_shellMap hW hWω hy).continuousAt
  have h2 : ∀ᶠ y' : Phase d in 𝓝 y, y'.2 ≠ 0 := continuousAt_snd.eventually_ne hy
  have h3 : Tendsto (shellMap W) (𝓝 y) (𝓝[shell W] (shellMap W y)) :=
    tendsto_nhdsWithin_iff.2 ⟨hsc, h2.mono fun _ h => Dyn.shellMap_mem_shell hW.pos h⟩
  have h4 : Tendsto (fun y' => (shellMap W y', actTime W s₁ (shellMap W y'))) (𝓝 y)
      (𝓝 (shellMap W y, t)) := by
    have h5 := (tendsto_actTime hW hc0 hc hs hz).comp h3
    rw [hT] at h5
    exact hsc.prodMk_nhds h5
  filter_upwards [h2, h4.eventually (hO.mem_nhds hqO)] with y' hy' h5
  have hz' := Dyn.shellMap_mem_shell hW.pos hy'
  obtain ⟨t', -, ht'⟩ := exists_act_eq hW hc0 hc hs hz'
  refine ((hOU _ h5).2 ?_).symm
  simp only [actTime_eq hW hz' ht', ht', sub_self]

/-! ### Corollary 9.3 (c) -/

/-- The set `{v ≠ 0}` of parameters is connected if `d ≥ 2`. -/
theorem isPreconnected_snd_ne_zero (hd : 2 ≤ d) : IsPreconnected {y : Phase d | y.2 ≠ 0} := by
  have h1 : IsPreconnected ({0}ᶜ : Set (Pos d)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hd) 0).isPreconnected
  have h2 : {y : Phase d | y.2 ≠ 0} = (univ : Set (Pos d)) ×ˢ ({0}ᶜ : Set (Pos d)) := by
    ext y; simp
  rw [h2]
  exact isPreconnected_univ.prod h1

/-- If `W` is real analytic, `W ≥ c > 0` and `σ(𝒵) > 0`, then all orbits on `Σ` are closed, with a
common bound for the periods. -/
theorem exists_period_bound_of_analytic (hd : 2 ≤ d) (hW : IsPotential W)
    (ha : AnalyticOnNhd ℝ W univ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ x, c ≤ W x)
    (h0 : 0 < liouvilleOn W univ (closedPts W)) :
    ∃ M : ℝ, ∀ z ∈ shell W, ∃ t ∈ Ioc 0 M, flow W t z = z := by
  have hWω : ContDiff ℝ ω W := contDiff_omega_iff_analyticOnNhd.2 ha
  have hFl : ContDiff ℝ ω fun q : ℝ × Phase d => flow W q.1 q.2 := Dyn.contDiff_flow' hW hWω
  obtain ⟨y₀, r, θ, hr, h1, h2, h3, h4⟩ := exists_ball_of_analytic hd hW ha h0
  have hy₀ := Metric.mem_ball_self (x := y₀) hr
  set s₁ : ℝ := act W (θ y₀) (shellMap W y₀) with hs₁
  have hs : 0 < s₁ := by
    have := strictMono_act hW (Dyn.shellMap_mem_shell hW.pos (h1 _ hy₀)) (h3 _ hy₀)
    simpa only [Dyn.act_zero] using this
  have hT : ∀ y ∈ Metric.ball y₀ r, actTime W s₁ (shellMap W y) = θ y := fun y hy =>
    actTime_eq hW (Dyn.shellMap_mem_shell hW.pos (h1 y hy))
      (act_const_of_return hW Metric.isOpen_ball (convex_ball _ _).isPreconnected h1
        (fun y hy => (h2 y hy).differentiableAt.differentiableWithinAt) h4 hy hy₀)
  have hF : AnalyticOnNhd ℝ (fun y => flow W (actTime W s₁ (shellMap W y)) (shellMap W y) -
      shellMap W y) {y : Phase d | y.2 ≠ 0} := fun y hy =>
    ((ContDiffAt.comp (g := fun q : ℝ × Phase d => flow W q.1 q.2) y hFl.contDiffAt
      ((contDiffAt_actTime hW hWω hc0 hc hs hy).prodMk (contDiffAt_shellMap hW hWω hy))).sub
        (contDiffAt_shellMap hW hWω hy)).analyticAt
  have hzero := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_snd_ne_zero hd)
    (h1 _ hy₀) (by
      filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
      simp only [hT y hy, h4 y hy, sub_self, Pi.zero_apply])
  refine ⟨s₁ / (2 * c), fun z hz => ?_⟩
  obtain ⟨t, ht, e⟩ := exists_act_eq hW hc0 hc hs hz
  have h5 := hzero (Dyn.snd_ne_zero_of_mem_shell hW.pos hz)
  simp only [Dyn.shellMap_of_mem_shell hz, actTime_eq hW hz e, Pi.zero_apply] at h5
  exact ⟨t, ht, sub_eq_zero.1 h5⟩

/-- X17, Corollary 9.3 (c).  If `W` is real analytic and periodic, then `σ(𝒵) = 0`. -/
theorem null_of_analytic_periodic (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W)
    (ha : AnalyticOnNhd ℝ W univ) : liouville (.periodic Λ) W (closedPts W) = 0 := by
  have hP := hW.toIsPotential
  have hΛ : 0 < Λ := hW.proper
  rw [Dyn.liouville_eq_zero_iff hW (Dyn.closedPts_invariant hW)]
  by_contra hne
  obtain ⟨c, hc0, hc⟩ := GenOpen.exists_pos_le hΛ hP.smooth.continuous hW.invariant hP.pos
  obtain ⟨G, -, hG⟩ := GenOpen.exists_norm_le hΛ (Dyn.continuous_gradient hP)
    (GenOpen.invariant_gradient hW.invariant)
  obtain ⟨B, hB⟩ := hP.bdd
  obtain ⟨M, hM⟩ := exists_period_bound_of_analytic hd hP ha hc0 hc (pos_iff_ne_zero.2 hne)
  -- all orbits on `Σ` stay in a ball of radius `R` around the initial position
  have hB' : ∀ x, W x ≤ √B ^ 2 := fun x => by
    rw [Real.sq_sqrt ((hP.pos x).le.trans (hB x))]; exact hB x
  set R : ℝ := 2 * √B * max M 0 with hR
  have hR0 : 0 ≤ R := by positivity
  have hstay : ∀ z ∈ shell W, ∀ t, ‖(flow W t z).1 - z.1‖ ≤ R := fun z hz t => by
    obtain ⟨T, hT, e⟩ := hM z hz
    have hzc : z ∈ closedPts W := ⟨hz, T, hT.1, e⟩
    have hper : Function.Periodic (fun t => flow W t z) (period W z) := fun t => by
      simp only [(Dyn.isGlobalFlow hP).add, (Dyn.period_spec hP hzc).2]
    obtain ⟨s, hs, e'⟩ := hper.exists_mem_Ico₀ (Dyn.period_spec hP hzc).1 t
    rw [e']
    refine (Dyn.norm_pos_sub_le hP (Real.sqrt_nonneg B) hB' hz s).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg hs.1]
    exact hs.2.le.trans (((Dyn.period_le hT.1 e).trans hT.2).trans (le_max_left _ _))
  -- but two points at the distance `R + 1` are connected by an orbit
  have hd0 : 0 < d := by omega
  set x : Pos d := (R + 1) • eb ⟨0, hd0⟩ with hx
  have hxn : ‖x‖ = R + 1 := by
    have h1 : ‖eb (⟨0, hd0⟩ : Fin d)‖ = 1 := by simp
    rw [hx, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hx0 : (0 : Pos d) ≠ x := fun h => by
    rw [← h, norm_zero] at hxn; linarith
  obtain ⟨T, -, z, hz, hz0, hzT⟩ := exists_connecting_flow hP hc0 hc hG hx0
  have := hstay z hz T
  rw [hz0, hzT, sub_zero, hxn] at this
  linarith

end NextOrder.Ex
