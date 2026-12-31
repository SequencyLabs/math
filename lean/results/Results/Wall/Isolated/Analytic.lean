import Results.Wall.Defs
import Results.Wall.UltraProd

/-! The analytic step of Lemma 10.1: a limit of probabilities that is, up to a vanishing error, a
limit of uniformly bounded holomorphic functions and vanishes on an interval, vanishes at 0. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Results.Wall.IsolatedAux

/-- `t ↦ ⟨U(conj t), V(t)⟩` is holomorphic if `U` and `V` are. -/
lemma differentiableOn_inner_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℝ} {U V : ℂ → E} (hU : DifferentiableOn ℂ U (Metric.ball 0 r))
    (hV : DifferentiableOn ℂ V (Metric.ball 0 r)) :
    DifferentiableOn ℂ (fun t => inner ℂ (U (conj t)) (V t)) (Metric.ball 0 r) := by
  intro t₀ ht₀
  have hc : conj t₀ ∈ Metric.ball (0 : ℂ) r := by
    rwa [mem_ball_zero_iff, RCLike.norm_conj, ← mem_ball_zero_iff]
  have hU' : HasDerivAt U (deriv U (conj t₀)) (conj t₀) :=
    (hU.differentiableAt (Metric.isOpen_ball.mem_nhds hc)).hasDerivAt
  have hV' : HasDerivAt V (deriv V t₀) t₀ :=
    (hV.differentiableAt (Metric.isOpen_ball.mem_nhds ht₀)).hasDerivAt
  have hL : HasDerivAt (fun t => innerSL ℂ (U (conj t))) (innerSL ℂ (deriv U (conj t₀))) t₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hj : Tendsto (fun t : ℂ => conj t) (𝓝[≠] t₀) (𝓝[≠] (conj t₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => ht ((starRingEnd ℂ).injective h)
    have h1 := ((innerSL ℂ (E := E)).continuous.tendsto _).comp
      ((hasDerivAt_iff_tendsto_slope.1 hU').comp hj)
    refine h1.congr fun t => ?_
    simp only [Function.comp_apply, slope_def_module]
    rw [map_smulₛₗ, map_sub, map_inv₀, map_sub, Complex.conj_conj, Complex.conj_conj]
  exact (hL.clm_apply hV').differentiableAt.differentiableWithinAt

/-- Transfer of vanishing from an interval to the point `0`. -/
lemma transfer (𝒰 : Ultrafilter ℕ) {r C : ℝ} (G : ℕ → ℂ → ℂ) (F : ℕ → ℝ → ℝ) (hC : 0 ≤ C)
    (hd : ∀ k, DifferentiableOn ℂ (G k) (Metric.ball 0 r))
    (hb : ∀ k, ∀ t ∈ Metric.ball (0 : ℂ) r, ‖G k t‖ ≤ C)
    (hFG : ∀ t : ℝ, |t| < r → Tendsto (fun k => (F k t : ℂ) - G k t) 𝒰 (𝓝 0))
    {t₀ η : ℝ} (ht₀ : |t₀| < r) (hη : 0 < η)
    (h0 : ∀ t, |t - t₀| < η → Tendsto (fun k => F k t) 𝒰 (𝓝 0)) :
    Tendsto (fun k => F k 0) 𝒰 (𝓝 0) := by
  have hr : 0 < r := (abs_nonneg t₀).trans_lt ht₀
  obtain ⟨𝒦, i1, i2, i3, cl, -, hlim, hhol⟩ := ultraproduct 𝒰 fun _ => ℂ
  set one : ℕ → ℂ := fun _ => 1
  set L : ℂ → 𝒦 := fun t => cl fun k => G k t with hLdef
  have hL : DifferentiableOn ℂ L (Metric.ball 0 r) := hhol C r G hC hd hb
  set g : ℂ → ℂ := fun t => inner ℂ (cl one) (L t) with hgdef
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    (innerSL ℂ (cl one)).differentiable.comp_differentiableOn hL
  have htend : ∀ t ∈ Metric.ball (0 : ℂ) r, Tendsto (fun k => G k t) 𝒰 (𝓝 (g t)) := by
    intro t ht
    have := hlim one (fun k => G k t) ⟨1, fun _ => by simp [one]⟩ ⟨C, fun k => hb k t ht⟩
    simpa [one, RCLike.inner_apply, hgdef, hLdef] using this
  have hmem : ∀ t : ℝ, |t| < r → (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hzero : ∀ t : ℝ, |t| < r → |t - t₀| < η → g t = 0 := by
    intro t ht htη
    have h1 : Tendsto (fun k => (F k t : ℂ)) 𝒰 (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp (h0 t htη)
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun k => G k t) 𝒰 (𝓝 0) := by
      have := h1.sub (hFG t ht)
      simpa using this
    exact tendsto_nhds_unique (htend _ (hmem t ht)) h2
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), g z = 0 := by
    have hT : Tendsto (fun h : ℝ => ((t₀ + h : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (t₀ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun h : ℝ => ((t₀ + h : ℝ) : ℂ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
        intro e
        have : (0 : ℝ) < h := hh
        linarith
    refine hT.frequently (Eventually.frequently ?_)
    have h3 : ∀ᶠ h in 𝓝 (0 : ℝ), |t₀ + h| < r ∧ |t₀ + h - t₀| < η := by
      refine Filter.Eventually.and ?_ ?_
      · have : Continuous fun h : ℝ => |t₀ + h| := by fun_prop
        exact this.continuousAt.eventually_lt_const (by simpa using ht₀)
      · have : Continuous fun h : ℝ => |t₀ + h - t₀| := by fun_prop
        exact this.continuousAt.eventually_lt_const (by simpa using hη)
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds] with h hh
    exact hzero _ hh.1 hh.2
  have hall := (hg.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected (hmem t₀ ht₀) hfreq
  have h00 : g 0 = 0 := hall (Metric.mem_ball_self hr)
  have h1 := htend 0 (Metric.mem_ball_self hr)
  rw [h00] at h1
  have h2 := (hFG 0 (by simpa using hr)).add (show Tendsto (fun k => G k ((0 : ℝ) : ℂ)) 𝒰 (𝓝 0) by
    simpa using h1)
  simp only [sub_add_cancel, add_zero] at h2
  have h3 := (Complex.continuous_re.tendsto 0).comp h2
  simpa [Function.comp_def] using h3

end Results.Wall.IsolatedAux
