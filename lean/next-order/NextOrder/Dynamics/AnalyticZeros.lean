module

public import NextOrder.Dynamics.Density

/-!
# Zeros of real analytic functions of several variables

`analytic_eq_zero_of_measure`: a real analytic function on a connected open set that vanishes on a
set of positive measure is zero.  Proof: at almost every point of the zero set all derivatives
vanish, by induction over the order, because almost every point of a set is a point of density.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

/-- The zeros in an open set of a function that is continuous there form a Borel set. -/
theorem measurableSet_zeros {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {G : Set E} (hG : IsOpen G) {f : E → F} (hf : ContinuousOn f G) :
    MeasurableSet {z | z ∈ G ∧ f z = 0} := by
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hf {0} isClosed_singleton
  have : {z | z ∈ G ∧ f z = 0} = f ⁻¹' {0} ∩ G := by ext z; simp [and_comm]
  rw [this, hu']
  exact hu.measurableSet.inter hG.measurableSet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At almost every zero of a differentiable function its derivative vanishes. -/
theorem ae_fderiv_eq_zero_of_zero (μ : Measure E) [μ.IsAddHaarMeasure] {G : Set E} (hG : IsOpen G)
    {f : E → F} (hf : DifferentiableOn ℝ f G) :
    ∀ᵐ z ∂μ, z ∈ G → f z = 0 → fderiv ℝ f z = 0 := by
  filter_upwards [ae_tendsto_ball_diff μ (measurableSet_zeros hG hf.continuousOn)] with z hz hzG h0
  exact fderiv_eq_zero_of_density μ (hz ⟨hzG, h0⟩)
    ((hf z hzG).differentiableAt (hG.mem_nhds hzG)).hasFDerivAt h0 fun s hs => hs.2

/-- At almost every zero of a smooth function all derivatives vanish. -/
theorem ae_iteratedFDeriv_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {G : Set E} (hG : IsOpen G)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f G) :
    ∀ᵐ z ∂μ, z ∈ G → f z = 0 → ∀ n : ℕ, iteratedFDeriv ℝ n f z = 0 := by
  have hd : ∀ n : ℕ, DifferentiableOn ℝ (iteratedFDeriv ℝ n f) G := fun n z hz =>
    ((hf.contDiffAt (hG.mem_nhds hz)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top n)).differentiableWithinAt
  filter_upwards [ae_all_iff.2 fun n => ae_fderiv_eq_zero_of_zero μ hG (hd n)] with z hz hzG h0 n
  induction n with
  | zero =>
    ext m
    simpa using h0
  | succ n ih =>
    have h1 := hz n hzG ih
    rw [fderiv_iteratedFDeriv, Function.comp_apply] at h1
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h1

/-- **Zeros of analytic functions.**  A real analytic function on a connected open set that vanishes
on a set of positive measure is zero. -/
theorem analytic_eq_zero_of_measure (μ : Measure E) [μ.IsAddHaarMeasure] [CompleteSpace F]
    {G : Set E} (hG : IsOpen G) (hG' : IsPreconnected G) {f : E → F} (hf : AnalyticOnNhd ℝ f G)
    (h : 0 < μ {z | z ∈ G ∧ f z = 0}) : ∀ z ∈ G, f z = 0 := by
  have hc : ContDiffOn ℝ ∞ f G := fun z hz => (hf z hz).contDiffAt.contDiffWithinAt
  obtain ⟨z, ⟨hzG, h0⟩, hz⟩ : ∃ z ∈ {z | z ∈ G ∧ f z = 0},
      ∀ n : ℕ, iteratedFDeriv ℝ n f z = 0 := by
    by_contra hcon
    push Not at hcon
    refine h.ne' (measure_mono_null (fun z hz => ?_) (ae_iff.1 (ae_iteratedFDeriv_eq_zero μ hG hc)))
    obtain ⟨n, hn⟩ := hcon z hz
    exact fun hall => hn (hall hz.1 hz.2 n)
  obtain ⟨p, r, hp⟩ := hf z hzG
  have h1 : f =ᶠ[𝓝 z] 0 := by
    have h2 : ∀ᶠ y in 𝓝 z, y - z ∈ Metric.eball (0 : E) r := by
      have h3 : Continuous fun y : E => y - z := by fun_prop
      refine h3.continuousAt.eventually (Metric.isOpen_eball.mem_nhds ?_)
      simpa using hp.r_pos
    filter_upwards [h2] with y hy
    have h4 := hp.hasSum_iteratedFDeriv hy
    simp only [hz, zero_apply, smul_zero, add_sub_cancel] at h4
    exact h4.unique hasSum_zero
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hG' hzG h1

end NextOrder.Dyn
