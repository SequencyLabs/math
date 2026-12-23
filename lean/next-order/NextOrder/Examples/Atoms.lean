module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Examples.ActionMeasure
public import NextOrder.Stub.X1

/-!
# Atoms of the distribution of the actions, analytic potentials (Corollary 9.3 (a), (b))

* `not_actRaj_of_atom`: if a level set of the action has positive measure, the measure `ν` of
  Section 9 is not a Rajchman measure.  Proof: the indicator function of a point is a density.
* `exists_ball_of_analytic`: if `W` is real analytic and `σ(𝒵) > 0`, there are a ball of parameters
  `y = (x,v)` and an analytic `θ > 0` on it such that `θ(y)` is a period of the point
  `shellMap W y = (x, √W(x) v/|v|)` of `Σ` for **every** `y` in the ball.
* `act_const_of_return`: then the action integral over the time `θ(y)` is constant.
* `containsOpen_of_analytic`: if `W` is real analytic and `σ(𝒵) > 0`, then `𝒵` contains a non-empty
  open subset of `Σ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Ex

variable {d : ℕ} {g : Geom} {W : Pos d → ℝ}

/-! ### Atoms -/

/-- A finite measure on the line with an atom is not a Rajchman measure. -/
theorem not_isRajchman_of_atom {ν : Measure ℝ} {a : ℝ} (ha : 0 < ν {a}) : ¬ IsRajchman ν := by
  rintro ⟨hfin, h⟩
  have h1 := raj_L1 ν (S := fun x => x) aemeasurable_id h (b := ({a} : Set ℝ).indicator fun _ => 1)
    ((integrable_const (1 : ℂ)).indicator (measurableSet_singleton a))
  have h2 : ∀ ξ : ℝ, ∫ x, ({a} : Set ℝ).indicator (fun _ => (1 : ℂ)) x * cexp (I * ξ * x) ∂ν =
      ν.real {a} * cexp (I * ξ * a) := fun ξ => by
    have e : ∀ x : ℝ, ({a} : Set ℝ).indicator (fun _ => (1 : ℂ)) x * cexp (I * ξ * x) =
        ({a} : Set ℝ).indicator (fun x : ℝ => cexp (I * ξ * x)) x := fun x => by
      by_cases hx : x ∈ ({a} : Set ℝ) <;> simp [hx]
    simp only [e]
    rw [integral_indicator (measurableSet_singleton a), integral_singleton, Complex.real_smul]
  simp only [h2] at h1
  have h3 := h1.norm
  simp only [norm_mul, norm_osc, mul_one, norm_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (measureReal_nonneg : 0 ≤ ν.real {a})] at h3
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  exact (ENNReal.toReal_pos ha.ne' (measure_ne_top ν _)).ne h4

/-- X15 (1), the first part of Corollary 9.3 (a).  If a level set of the action has positive
measure, then `∫_𝒵 ω² e^{iξS} dσ` does not tend to `0`. -/
theorem not_actRaj_of_atom (hd : 2 ≤ d) (hW : Adm g W) {a : ℝ}
    (ha : 0 < liouville g W {z | z ∈ closedPts W ∧ action W z = a}) : ¬ ActRaj g W := by
  rw [← isRajchman_iff hd hW]
  refine not_isRajchman_of_atom (a := a) (pos_iff_ne_zero.2 fun h0 => ha.ne' ?_)
  have hP := hW.toIsPotential
  have hZ := Dyn.measurableSet_closedPts hP
  have hS : AEMeasurable (action W) (((liouville g W).restrict (closedPts W)).withDensity
      fun z => ENNReal.ofReal (cPi d * frequency W z ^ 2)) :=
    (Dyn.aemeasurable_action (g := g) hP).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [actionMeasure, Measure.map_apply_of_aemeasurable hS (measurableSet_singleton a)] at h0
  have h1 : (liouville g W).restrict (closedPts W) (action W ⁻¹' {a}) = 0 := by
    refine withDensity_absolutelyContinuous' (aemeasurable_actionWeight hP) ?_ h0
    filter_upwards [ae_restrict_mem hZ] with z hz
    exact (ENNReal.ofReal_pos.2 (mul_pos (Dyn.cPi_pos d)
      (pow_pos (Dyn.frequency_pos hP hz) 2))).ne'
  rw [Measure.restrict_apply' hZ] at h1
  refine measure_mono_null (t := action W ⁻¹' {a} ∩ closedPts W) ?_ h1
  exact fun z hz => ⟨hz.2, hz.1⟩

/-! ### The action integral over a return time -/

/-- X15 (4).  Let `B` be an open connected set of parameters `y = (x,v)`, `v ≠ 0`, and let `θ(y)` be
a period of the point `shellMap W y`, for all `y ∈ B`.  If `θ` is differentiable, the action
integral over the time `θ(y)` is constant on `B` (first variation formula). -/
theorem act_const_of_return (hW : IsPotential W) {B : Set (Phase d)} (hB : IsOpen B)
    (hB' : IsPreconnected B) (h0 : ∀ y ∈ B, y.2 ≠ 0) {θ : Phase d → ℝ}
    (hθ : DifferentiableOn ℝ θ B)
    (hret : ∀ y ∈ B, flow W (θ y) (shellMap W y) = shellMap W y) {y y' : Phase d} (hy : y ∈ B)
    (hy' : y' ∈ B) : act W (θ y) (shellMap W y) = act W (θ y') (shellMap W y') := by
  set s : Phase d → ℝ := fun y => act W (θ y) (shellMap W y) with hs
  have hsd : ∀ y ∈ B, HasFDerivAt s (0 : Phase d →L[ℝ] ℝ) y := by
    intro y hy
    obtain ⟨P, hP, -, hPo, -⟩ := Dyn.exists_hasFDerivAt_shellMap hW (h0 y hy)
    have hθy : HasFDerivAt θ (fderiv ℝ θ y) y :=
      ((hθ y hy).differentiableAt (hB.mem_nhds hy)).hasFDerivAt
    set z := shellMap W y with hz
    have hr : flow W (θ y) z = z := hret y hy
    have hpair : HasFDerivAt (fun y => (θ y, shellMap W y)) ((fderiv ℝ θ y).prod P) y :=
      hθy.prodMk hP
    have hG : HasFDerivAt (fun y => flow W (θ y) (shellMap W y))
        (((fderiv ℝ θ y)).smulRight (hamField W (flow W (θ y) z)) +
          (fderiv ℝ (flow W (θ y)) z).comp P) y :=
      HasFDerivAt.comp (g := fun q : ℝ × Phase d => flow W q.1 q.2)
        (f := fun y => (θ y, shellMap W y)) y
        (Dyn.hasFDerivAt_flow (Dyn.isGlobalFlow hW) (Dyn.IsPotential.contDiff_field_one hW)
          (θ y) z) hpair
    rw [hr] at hG
    -- the derivative of the equation `Φ^θ(z) = z`
    have h1 : HasFDerivAt (fun y => flow W (θ y) (shellMap W y)) P y :=
      hP.congr_of_eventuallyEq (by
        filter_upwards [hB.mem_nhds hy] with y' hy' using hret y' hy')
    have h2 : ∀ w, fderiv ℝ θ y w • hamField W z + fderiv ℝ (flow W (θ y)) z (P w) = P w :=
      fun w => congrArg (fun L : Phase d →L[ℝ] Phase d => L w) (hG.unique h1)
    -- the derivative of `s`
    have h3 : ContDiff ℝ 1 fun q : ℝ × Phase d => act W q.1 q.2 :=
      Dyn.contDiff_act hW (by exact_mod_cast Dyn.IsPotential.contDiffNat hW 2)
    have h4 := HasFDerivAt.comp (g := fun q : ℝ × Phase d => act W q.1 q.2)
      (f := fun y => (θ y, shellMap W y)) y
      (Dyn.hasFDerivAt_of_partial (F := fun q : ℝ × Phase d => act W q.1 q.2)
        ((h3.differentiable one_ne_zero) (θ y, z)) (Dyn.hasDerivAt_act hW (θ y) z)
        (Dyn.hasFDerivAt_act hW (θ y) z)) hpair
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have h6 : (fderiv ℝ (flow W (θ y)) z (P w)).1 = (P w).1 - (fderiv ℝ θ y w * 2) • z.2 := by
      have h7 := congrArg Prod.fst (h2 w)
      simp only [Prod.fst_add, Prod.smul_fst, hamField, smul_smul] at h7
      rw [← h7, add_sub_cancel_left]
    have h7 := Dyn.fderiv_act hW (θ y) z (P w)
    unfold linFlow at h7
    rw [hr, h6, hPo w, mul_zero, add_zero, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at h7
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, smul_eq_mul, hr, h7]
    ring
  exact hB.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hB'
    (fun y hy => (hsd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hsd y hy).fderiv) hy hy'

/-! ### Analytic potentials -/

/-- The parametrisation of `Σ` is analytic for `v ≠ 0` if `W` is analytic. -/
theorem contDiffAt_shellMap {n : ℕ∞ω} (hW : IsPotential W) (hWn : ContDiff ℝ n W) {y : Phase d}
    (hy : y.2 ≠ 0) : ContDiffAt ℝ n (shellMap W) y := by
  have h1 : ContDiffAt ℝ n (fun y : Phase d => √(W y.1)) y :=
    (hWn.comp contDiff_fst).contDiffAt.sqrt (hW.pos _).ne'
  have h2 : ContDiffAt ℝ n (fun y : Phase d => ‖y.2‖) y := contDiffAt_snd.norm ℝ hy
  exact contDiffAt_fst.prodMk ((h1.div h2 (norm_ne_zero_iff.2 hy)).smul contDiffAt_snd)

/-- X15 (3).  Let `W` be real analytic and `σ(𝒵) > 0`.  Then there are a ball of parameters
`y = (x,v)`, `v ≠ 0`, and an analytic function `θ > 0` on it such that `θ(y)` is a period of the
point `shellMap W y` of `Σ` for every `y` in the ball. -/
theorem exists_ball_of_analytic (hd : 2 ≤ d) (hW : IsPotential W) (ha : AnalyticOnNhd ℝ W univ)
    (h0 : 0 < liouvilleOn W univ (closedPts W)) :
    ∃ (y₀ : Phase d) (r : ℝ) (θ : Phase d → ℝ), 0 < r ∧ (∀ y ∈ Metric.ball y₀ r, y.2 ≠ 0) ∧
      AnalyticOnNhd ℝ θ (Metric.ball y₀ r) ∧ (∀ y ∈ Metric.ball y₀ r, 0 < θ y) ∧
      ∀ y ∈ Metric.ball y₀ r, flow W (θ y) (shellMap W y) = shellMap W y := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hWω : ContDiff ℝ ω W := contDiff_omega_iff_analyticOnNhd.2 ha
  have hFl : ContDiff ℝ ω fun q : ℝ × Phase d => flow W q.1 q.2 := Dyn.contDiff_flow' hW hWω
  -- the parameters of the closed orbits have positive Lebesgue measure
  set E : Set (Phase d) := {y | y.2 ≠ 0 ∧ shellMap W y ∈ closedPts W} with hE
  have hE0 : volume E ≠ 0 := fun h => h0.ne' <| by
    have h1 : ∀ᵐ y : Phase d, y.2 ≠ 0 → shellMap W y ∉ closedPts W := by
      refine ae_iff.2 (measure_mono_null (fun y hy => ?_) h)
      simpa [hE] using hy
    have h2 := Dyn.ae_liouvilleOn_of_ae (p := fun z => z ∉ closedPts W) (by omega : 0 < d)
      hW.smooth.continuous.measurable hW.pos univ h1
    simpa using ae_iff.1 h2
  -- they are covered by the zeros of countably many analytic functions
  obtain ⟨ι, _, U, θ, hU, hcov⟩ := Dyn.exists_return_functions (n := ω) (by simp) hW hWω
  set N : ι → Set (Phase d) := fun i =>
    {y | y.2 ≠ 0} ∩ shellMap W ⁻¹' (U i ∩ θ i ⁻¹' Ioi 0) with hN
  have hNo : ∀ i, IsOpen (N i) := fun i =>
    (Dyn.continuousOn_shellMap hW.smooth.continuous).isOpen_inter_preimage
      (isOpen_ne.preimage continuous_snd)
      ((hU i).2.continuousOn.isOpen_inter_preimage (hU i).1 isOpen_Ioi)
  set F : ι → Phase d → Phase d := fun i y =>
    flow W (θ i (shellMap W y)) (shellMap W y) - shellMap W y with hF
  have hθa : ∀ i, ∀ y ∈ N i, ContDiffAt ℝ ω (fun y => θ i (shellMap W y)) y := fun i y hy =>
    ((hU i).2.contDiffAt ((hU i).1.mem_nhds hy.2.1)).comp y (contDiffAt_shellMap hW hWω hy.1)
  have hFa : ∀ i, ∀ y ∈ N i, AnalyticAt ℝ (F i) y := fun i y hy =>
    ((ContDiffAt.comp (g := fun q : ℝ × Phase d => flow W q.1 q.2) y hFl.contDiffAt
      ((hθa i y hy).prodMk (contDiffAt_shellMap hW hWω hy.1))).sub
        (contDiffAt_shellMap hW hWω hy.1)).analyticAt
  have hEi : E ⊆ ⋃ i, {y | y ∈ N i ∧ F i y = 0} := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨hτ0, hτ⟩ := Dyn.period_spec hW hy2
    obtain ⟨i, hi, hit⟩ := hcov _ (period W (shellMap W y)) (by rw [hτ])
      (by rw [hτ]; exact Dyn.snd_ne_zero_of_mem_shell hW.pos hy2.1)
    refine mem_iUnion.2 ⟨i, ⟨hy1, hi, ?_⟩, ?_⟩
    · rw [mem_preimage, hit]; exact hτ0
    · simp only [hF, hit, hτ, sub_self]
  obtain ⟨i, hi⟩ : ∃ i, volume {y | y ∈ N i ∧ F i y = 0} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hE0 (measure_mono_null hEi (measure_iUnion_null hcon))
  -- a ball where the zeros have positive measure
  obtain ⟨y₀, hy₀, hpos⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hNo i) y₀ hy₀.1
  have hzero := Dyn.analytic_eq_zero_of_measure volume (Metric.isOpen_ball (x := y₀) (ε := r))
    (convex_ball _ _).isPreconnected (fun y hy => hFa i y (hball hy)) (by
      refine (hpos _ (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds y₀ hr))).trans_le
        (measure_mono ?_)
      rintro y ⟨hy1, hy2⟩
      exact ⟨hy2, hy1.2⟩)
  exact ⟨y₀, r, fun y => θ i (shellMap W y), hr, fun y hy => (hball hy).1,
    fun y hy => (hθa i y (hball hy)).analyticAt, fun y hy => (hball hy).2.2,
    fun y hy => sub_eq_zero.1 (hzero y hy)⟩

/-- An open set of parameters `y = (x,v)` whose points `shellMap W y` have closed orbits gives an
open subset of `Σ` in `𝒵`. -/
theorem containsOpen_of_isOpen (hW : IsPotential W) {B : Set (Phase d)} (hB : IsOpen B)
    {y₀ : Phase d} (hy₀ : y₀ ∈ B) (hy₀2 : y₀.2 ≠ 0)
    (h : ∀ y ∈ B, y.2 ≠ 0 → shellMap W y ∈ closedPts W) : ContainsOpen W := by
  have h2 : 0 < ‖y₀.2‖ := norm_pos_iff.2 hy₀2
  set T : Phase d → Phase d := fun z => (z.1, (‖y₀.2‖ / ‖z.2‖) • z.2) with hT
  have hTc : ContinuousOn T {z : Phase d | z.2 ≠ 0} := by
    refine continuousOn_fst.prodMk ((ContinuousOn.div continuousOn_const
      continuous_snd.norm.continuousOn fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_snd)
  refine ⟨{z | z.2 ≠ 0} ∩ T ⁻¹' B,
    hTc.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd) hB,
    ⟨shellMap W y₀, ⟨?_, ?_⟩, Dyn.shellMap_mem_shell hW.pos hy₀2⟩, ?_⟩
  · exact Dyn.snd_ne_zero_of_mem_shell hW.pos (Dyn.shellMap_mem_shell hW.pos hy₀2)
  · have h3 : 0 < √(W y₀.1) := Real.sqrt_pos.2 (hW.pos _)
    have : T (shellMap W y₀) = y₀ := by
      ext1
      · rfl
      · simp only [shellMap, hT, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos h3,
          div_mul_cancel₀ _ h2.ne', smul_smul]
        rw [div_mul_div_cancel₀ h3.ne', div_self h2.ne', one_smul]
    rw [mem_preimage, this]; exact hy₀
  · rintro z ⟨⟨hz1, hz3⟩, hz2⟩
    have h1 : 0 < ‖z.2‖ := norm_pos_iff.2 hz1
    have h3 : √(W z.1) = ‖z.2‖ := by
      rw [← show ‖z.2‖ ^ 2 = W z.1 from hz2, Real.sqrt_sq (norm_nonneg _)]
    have h4 : shellMap W (T z) = z := by
      ext1
      · rfl
      · simp only [shellMap, hT, norm_smul, norm_div, norm_norm, h3, smul_smul,
          div_mul_cancel₀ _ h1.ne']
        rw [div_mul_div_cancel₀ h2.ne', div_self h1.ne', one_smul]
    rw [← h4]
    exact h _ hz3 (smul_ne_zero (div_pos h2 h1).ne' hz1)

/-- X15 (3), Corollary 9.3 (b).  If `W` is real analytic and `σ(𝒵) > 0`, then `𝒵` contains a
non-empty open subset of `Σ`. -/
theorem containsOpen_of_analytic (hd : 2 ≤ d) (hW : IsPotential W) (ha : AnalyticOnNhd ℝ W univ)
    (h0 : 0 < liouvilleOn W univ (closedPts W)) : ContainsOpen W := by
  obtain ⟨y₀, r, θ, hr, h1, -, h3, h4⟩ := exists_ball_of_analytic hd hW ha h0
  exact containsOpen_of_isOpen hW Metric.isOpen_ball (Metric.mem_ball_self hr)
    (h1 _ (Metric.mem_ball_self hr)) fun y hy hy2 =>
      ⟨Dyn.shellMap_mem_shell hW.pos hy2, θ y, h3 y hy, h4 y hy⟩

end NextOrder.Ex
