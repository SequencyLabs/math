module

public import NextOrder.Defs
public import NextOrder.Dynamics.Compare
public import NextOrder.Dynamics.SigmaFacts
public import NextOrder.Dynamics.Density
public import NextOrder.Dynamics.WellPosed

/-!
# Periodic densities with few short closed orbits form an open set

Node X18, a step of Corollary 9.4.  `paramBox d Λ` is a compact set of parameters `y = (x,v)` of the
energy surface of a periodic potential `W`, through `shellMap W y = (x, √W(x) v/|v|)`, and
`shortSet Λ M W` is the set of those `y` for which the orbit of `shellMap W y` has a period `≤ M`.

* `isOpen_short`: `{ρ : |shortSet Λ M (potential ρ)| < ε}` is open in the `C^∞` topology of the
  statement file.  Only the `C¹` convergence of `W = potential ρ` is used
  (`GenOpen.tendstoUniformly_potential`).
* `null_iff_short`: `σ(𝒵) = 0` per cell if and only if `|shortSet Λ M W| = 0` for all `M ∈ ℕ`.

**Proof of the first statement.**  Let `O` be an open set of measure `< ε` that contains the short
set of `ρ₀`.  For `ρ` near `ρ₀` there is no return before a time `s > 0` that does not depend on `ρ`
(`Dyn.no_return`).  On the compact set of all `(y,t)` with `y ∈ paramBox \ O`, `s ≤ t ≤ M`, there is
no return for `ρ₀`, and the flow is jointly continuous in `(ρ,t,z)` at `ρ₀` (Gronwall's inequality,
`GenOpen.tendsto_flow`).  So for `ρ` near `ρ₀` there is no return on this set either, and the short
set of `ρ` lies in `O`.

**Proof of the second statement.**  `σ` of a set of points of the energy surface and the Lebesgue
measure of the cone over it vanish together (`Dyn.volume_cone`), and closed orbits stay closed
orbits under the translations of the lattice.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Ex

variable {d : ℕ} {W W₀ : Pos d → ℝ}

namespace GenOpen

variable {Λ : ℝ}

/-! ### Bounds for periodic functions -/

/-- A continuous periodic function is bounded. -/
theorem exists_norm_le {F : Type*} [NormedAddCommGroup F] (hΛ : 0 < Λ) {f : Pos d → F}
    (hf : Continuous f) (hp : Geom.Invariant f (.periodic Λ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := Dyn.bddAbove_of_periodic hΛ (f := fun x => ‖f x‖) hf.norm
    fun k x => by simp only [hp k x]
  exact ⟨max B 1, lt_max_of_lt_right one_pos, fun x => (hB x).trans (le_max_left _ _)⟩

/-- A continuous positive periodic function is bounded from below by a positive constant. -/
theorem exists_pos_le (hΛ : 0 < Λ) {f : Pos d → ℝ} (hf : Continuous f)
    (hp : Geom.Invariant f (.periodic Λ)) (h0 : ∀ x, 0 < f x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ f x := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_le hΛ (f := fun x => (f x)⁻¹)
    (hf.inv₀ fun x => (h0 x).ne') fun k x => by simp only [hp k x]
  refine ⟨B⁻¹, inv_pos.2 hB0, fun x => ?_⟩
  have h1 : (f x)⁻¹ ≤ B := (le_abs_self _).trans (hB x)
  exact inv_le_of_inv_le₀ (h0 x) h1

/-- The derivative of a periodic function is periodic. -/
theorem invariant_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Pos d → F}
    (hp : Geom.Invariant f (.periodic Λ)) : Geom.Invariant (fderiv ℝ f) (.periodic Λ) := by
  intro k x
  rw [← fderiv_comp_add_right]
  congr 1; funext y; exact hp k y

/-- The gradient of a periodic function is periodic. -/
theorem invariant_gradient (hp : Geom.Invariant W (.periodic Λ)) :
    Geom.Invariant (gradient W) (.periodic Λ) := fun k x => by
  simp only [gradient, invariant_fderiv hp k x]

/-- The field of a smooth periodic potential is globally Lipschitz continuous. -/
theorem exists_lipschitzWith (hΛ : 0 < Λ) (hW : ContDiff ℝ ∞ W)
    (hp : Geom.Invariant W (.periodic Λ)) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzWith K (hamField W) := by
  have h1 : ContDiff ℝ 1 (gradient W) := Dyn.contDiff_gradient (hW.of_le (by norm_cast))
  obtain ⟨B, hB0, hB⟩ := exists_norm_le hΛ (h1.continuous_fderiv one_ne_zero)
    (invariant_fderiv (invariant_gradient hp))
  have h2 : LipschitzWith ⟨B, hB0.le⟩ (gradient W) :=
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (h1.differentiable one_ne_zero) fun x => hB x
  have h3 : LipschitzWith 2 fun z : Phase d => (2 : ℝ) • z.2 := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [dist_smul₀, Real.norm_eq_abs, abs_two]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
  refine ⟨max 2 (⟨B, hB0.le⟩ * 1), lt_max_of_lt_left two_pos, ?_⟩
  exact h3.prodMk (h2.comp LipschitzWith.prod_fst)

/-! ### Dependence of the flow on the potential -/

/-- Gronwall's inequality for two potentials whose gradients are close. -/
theorem dist_flow_le (hW : Dyn.IsPotential W) (hW₀ : Dyn.IsPotential W₀) {K : ℝ≥0}
    (hK : LipschitzWith K (hamField W₀)) {η : ℝ}
    (hη : ∀ x, ‖gradient W x - gradient W₀ x‖ ≤ η) {t : ℝ} (ht : 0 ≤ t) (z z₀ : Phase d) :
    dist (flow W t z) (flow W₀ t z₀) ≤ gronwallBound (dist z z₀) K η t := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ => hamField W₀) (K := K)
    (f := fun s => flow W s z) (g := fun s => flow W₀ s z₀)
    (f' := fun s => hamField W (flow W s z)) (g' := fun s => hamField W₀ (flow W₀ s z₀))
    (a := 0) (b := t) (εf := η) (εg := 0) (δ := dist z z₀) (fun _ => hK)
    (Dyn.continuous_flow_left hW z).continuousOn
    (fun s _ => (hW.isGlobalFlow.hasDerivAt s z).hasDerivWithinAt) (fun s _ => ?_)
    (Dyn.continuous_flow_left hW₀ z₀).continuousOn
    (fun s _ => (hW₀.isGlobalFlow.hasDerivAt s z₀).hasDerivWithinAt) (fun s _ => by simp)
    (by rw [hW.isGlobalFlow.zero, hW₀.isGlobalFlow.zero]) t ⟨ht, le_rfl⟩
  · simpa using h
  · refine max_le (by simp [hamField, hη0]) ?_
    rw [dist_eq_norm]
    exact hη _

/-- Gronwall's bound is continuous in the two errors and in the time. -/
theorem continuous_gronwall {K : ℝ} (hK : K ≠ 0) :
    Continuous fun q : ℝ × ℝ × ℝ => gronwallBound q.2.1 K q.1 q.2.2 := by
  simp only [gronwallBound_of_K_ne_0 hK]
  fun_prop

/-- If the gradients converge uniformly, the flows converge at converging points of space and
time. -/
theorem tendsto_flow {ι : Type*} {l : Filter ι} {W : ι → Pos d → ℝ}
    (hW : ∀ i, Dyn.IsPotential (W i)) (hW₀ : Dyn.IsPotential W₀) {K : ℝ≥0} (hK0 : 0 < K)
    (hK : LipschitzWith K (hamField W₀))
    (hg : TendstoUniformly (fun i => gradient (W i)) (gradient W₀) l) {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) (ht0 : ∀ᶠ i in l, 0 ≤ t i) {z : ι → Phase d} {z₀ : Phase d}
    (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => flow (W i) (t i) (z i)) l (𝓝 (flow W₀ t₀ z₀)) := by
  have h1 : Tendsto (fun i => flow W₀ (t i) z₀) l (𝓝 (flow W₀ t₀ z₀)) :=
    ((Dyn.continuous_flow_left hW₀ z₀).tendsto t₀).comp ht
  refine h1.congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have h2 := (continuous_gronwall (K := K) (by exact_mod_cast hK0.ne')).tendsto (0, 0, t₀)
  rw [gronwallBound_ε0_δ0, nhds_prod_eq] at h2
  obtain ⟨η, hη, hη0⟩ := ((h2.eventually (gt_mem_nhds hε)).curry.filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h3 : Tendsto (fun i => (dist (z i) z₀, t i)) l (𝓝 (0, t₀)) :=
    (tendsto_iff_dist_tendsto_zero.1 hz).prodMk_nhds ht
  filter_upwards [h3.eventually hη, Metric.tendstoUniformly_iff.1 hg η hη0, ht0] with i h4 h5 h6
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  refine (dist_flow_le (hW i) hW₀ hK (fun x => ?_) h6 _ _).trans_lt h4
  rw [← dist_eq_norm, dist_comm]
  exact (h5 x).le

/-- If the potentials converge uniformly, the points of the energy surfaces converge. -/
theorem tendsto_shellMap {ι : Type*} {l : Filter ι} {W : ι → Pos d → ℝ} (hW₀ : Continuous W₀)
    (h : TendstoUniformly W W₀ l) {y : ι → Phase d} {y₀ : Phase d} (hy₀ : y₀.2 ≠ 0)
    (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i => shellMap (W i) (y i)) l (𝓝 (shellMap W₀ y₀)) := by
  have h1 : Tendsto (fun i => (y i).1) l (𝓝 y₀.1) := (continuous_fst.tendsto _).comp hy
  have h2 : Tendsto (fun i => (y i).2) l (𝓝 y₀.2) := (continuous_snd.tendsto _).comp hy
  have h3 := h.tendsto_comp hW₀.continuousAt h1
  exact h1.prodMk_nhds
    (((h3.sqrt).div h2.norm (norm_ne_zero_iff.2 hy₀)).smul h2)

/-! ### The topology of the space of densities -/

/-- Convergence of densities means uniform convergence of every derivative. -/
theorem tendstoUniformly_iterated (ρ₀ : PeriodicDensity d Λ) (k : ℕ) :
    TendstoUniformly (fun (ρ : PeriodicDensity d Λ) => iteratedFDeriv ℝ k ρ.1)
      (iteratedFDeriv ℝ k ρ₀.1) (𝓝 ρ₀) := by
  have h : Continuous fun ρ : PeriodicDensity d Λ =>
      UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1) :=
    continuous_iInf_dom (i := k) continuous_induced_dom
  exact UniformFun.tendsto_iff_tendstoUniformly.1 (h.tendsto ρ₀)

theorem tendstoUniformly_val (ρ₀ : PeriodicDensity d Λ) :
    TendstoUniformly (fun (ρ : PeriodicDensity d Λ) => ρ.1) ρ₀.1 (𝓝 ρ₀) :=
  (continuousMultilinearCurryFin0 ℝ (Pos d) ℝ).isometry.uniformContinuous.comp_tendstoUniformly
    (tendstoUniformly_iterated ρ₀ 0)

theorem tendstoUniformly_fderiv (ρ₀ : PeriodicDensity d Λ) :
    TendstoUniformly (fun (ρ : PeriodicDensity d Λ) => fderiv ℝ ρ.1) (fderiv ℝ ρ₀.1) (𝓝 ρ₀) := by
  have h := (continuousMultilinearCurryFin1 ℝ (Pos d) ℝ).isometry.uniformContinuous
    |>.comp_tendstoUniformly (tendstoUniformly_iterated ρ₀ 1)
  have e : ∀ f : Pos d → ℝ, (continuousMultilinearCurryFin1 ℝ (Pos d) ℝ) ∘ iteratedFDeriv ℝ 1 f =
      fderiv ℝ f := fun f => by
    funext x; ext v; simp [iteratedFDeriv_one_apply]
  simpa only [e] using h

/-- **The potential depends continuously on the density in the `C¹` norm.** -/
theorem tendstoUniformly_potential (hΛ : 0 < Λ) (ρ₀ : PeriodicDensity d Λ) :
    TendstoUniformly (fun ρ : PeriodicDensity d Λ => potential ρ.1) (potential ρ₀.1) (𝓝 ρ₀) ∧
    TendstoUniformly (fun ρ : PeriodicDensity d Λ => gradient (potential ρ.1))
      (gradient (potential ρ₀.1)) (𝓝 ρ₀) := by
  have hL := Dyn.L0_pos d
  have hs1 : ∀ ρ : PeriodicDensity d Λ, ContDiff ℝ 1 ρ.1 := fun ρ =>
    ρ.2.smooth.of_le (by norm_cast)
  obtain ⟨b, hb0, hb⟩ := exists_pos_le hΛ ρ₀.2.smooth.continuous ρ₀.2.geom.2 ρ₀.2.pos
  obtain ⟨B, hB0, hB⟩ := exists_norm_le hΛ ρ₀.2.smooth.continuous ρ₀.2.geom.2
  obtain ⟨G, hG0, hG⟩ := exists_norm_le hΛ ((hs1 ρ₀).continuous_fderiv one_ne_zero)
    (invariant_fderiv ρ₀.2.geom.2)
  set S : Set (ℝ × (Pos d →L[ℝ] ℝ)) :=
    Icc (b / 2) (B + 1) ×ˢ Metric.closedBall (0 : Pos d →L[ℝ] ℝ) (G + 1) with hS
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have h0 := tendstoUniformly_val ρ₀
  have h1 := tendstoUniformly_fderiv ρ₀
  have h2 : TendstoUniformly (fun (ρ : PeriodicDensity d Λ) x => (ρ.1 x, fderiv ℝ ρ.1 x))
      (fun x => (ρ₀.1 x, fderiv ℝ ρ₀.1 x)) (𝓝 ρ₀) := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 h0 ε hε,
      Metric.tendstoUniformly_iff.1 h1 ε hε] with ρ h3 h4 x
    exact max_lt (h3 x) (h4 x)
  have hmem₀ : ∀ x, (ρ₀.1 x, fderiv ℝ ρ₀.1 x) ∈ S := fun x =>
    ⟨⟨by linarith [hb x], by linarith [(le_abs_self _).trans (hB x)]⟩,
      mem_closedBall_zero_iff.2 (by linarith [hG x])⟩
  have hmem : ∀ᶠ ρ : PeriodicDensity d Λ in 𝓝 ρ₀, ∀ x, (ρ.1 x, fderiv ℝ ρ.1 x) ∈ S := by
    filter_upwards [Metric.tendstoUniformly_iff.1 h0 (min (b / 2) 1) (by positivity),
      Metric.tendstoUniformly_iff.1 h1 1 one_pos] with ρ h3 h4 x
    have h5 := h3 x
    rw [Real.dist_eq, abs_lt] at h5
    have h6 := h5.1
    have h7 := h5.2
    have h8 := min_le_left (b / 2) 1
    have h9 := min_le_right (b / 2) 1
    refine ⟨⟨by linarith [hb x], by linarith [(le_abs_self _).trans (hB x)]⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    have h10 := h4 x
    rw [dist_comm, dist_eq_norm] at h10
    have := norm_le_norm_add_norm_sub' (fderiv ℝ ρ.1 x) (fderiv ℝ ρ₀.1 x)
    linarith [hG x]
  have hpos : ∀ q ∈ S, q.1 / L0 d ≠ 0 := fun q hq =>
    (div_pos (by linarith [hq.1.1]) hL).ne'
  have hF1 : ContinuousOn (fun q : ℝ × (Pos d →L[ℝ] ℝ) => (q.1 / L0 d) ^ (2 / d : ℝ)) S :=
    (by fun_prop : Continuous fun q : ℝ × (Pos d →L[ℝ] ℝ) => q.1 / L0 d).continuousOn.rpow_const
      fun q hq => .inl (hpos q hq)
  have hF2 : ContinuousOn (fun q : ℝ × (Pos d →L[ℝ] ℝ) =>
      ((2 / d : ℝ) * (q.1 / L0 d) ^ ((2 / d : ℝ) - 1) * (L0 d)⁻¹) • q.2) S := by
    have h3 : ContinuousOn (fun q : ℝ × (Pos d →L[ℝ] ℝ) => (q.1 / L0 d) ^ ((2 / d : ℝ) - 1)) S :=
      (by fun_prop : Continuous fun q : ℝ × (Pos d →L[ℝ] ℝ) =>
        q.1 / L0 d).continuousOn.rpow_const fun q hq => .inl (hpos q hq)
    fun_prop
  have hder : ∀ (ρ : PeriodicDensity d Λ) x, fderiv ℝ (potential ρ.1) x =
      ((2 / d : ℝ) * (ρ.1 x / L0 d) ^ ((2 / d : ℝ) - 1) * (L0 d)⁻¹) • fderiv ℝ ρ.1 x := by
    intro ρ x
    have h3 : HasFDerivAt ρ.1 (fderiv ℝ ρ.1 x) x :=
      ((hs1 ρ).differentiable one_ne_zero x).hasFDerivAt
    have h4 := (h3.mul_const (L0 d)⁻¹).rpow_const (p := (2 / d : ℝ))
      (.inl (mul_pos (ρ.2.pos x) (inv_pos.2 hL)).ne')
    change HasFDerivAt (potential ρ.1) _ x at h4
    rw [h4.fderiv, smul_smul, div_eq_mul_inv (ρ.1 x)]
  refine ⟨(hSc.uniformContinuousOn_of_continuous hF1).comp_tendstoUniformly_eventually hmem
    hmem₀ h2, ?_⟩
  have h5 := (hSc.uniformContinuousOn_of_continuous hF2).comp_tendstoUniformly_eventually hmem
    hmem₀ h2
  have h6 := (InnerProductSpace.toDual ℝ (Pos d)).symm.isometry.uniformContinuous
    |>.comp_tendstoUniformly h5
  have e : ∀ ρ : PeriodicDensity d Λ, gradient (potential ρ.1) =
      (InnerProductSpace.toDual ℝ (Pos d)).symm ∘ fun x =>
        ((2 / d : ℝ) * (ρ.1 x / L0 d) ^ ((2 / d : ℝ) - 1) * (L0 d)⁻¹) • fderiv ℝ ρ.1 x := by
    intro ρ; funext x
    simp only [gradient, hder, Function.comp_apply]
  simp only [e]
  exact h6

/-! ### Openness -/

/-- The set of parameters is compact. -/
theorem isCompact_paramBox (d : ℕ) (Λ : ℝ) : IsCompact (paramBox d Λ) := by
  have h1 : IsCompact {x : Pos d | ∀ j, x j ∈ Icc 0 Λ} := by
    have h := (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := Λ))
    have h' := h.image (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ)
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mpr h'
    refine ⟨fun hx => ⟨x.ofLp, fun j _ => hx j, rfl⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩ j
    exact hu j (mem_univ j)
  have h2 : IsCompact {v : Pos d | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2} := by
    refine (isCompact_closedBall (0 : Pos d) 2).of_isClosed_subset ?_ fun v hv =>
      mem_closedBall_zero_iff.2 hv.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact h1.prod h2

theorem snd_ne_zero {y : Phase d} (hy : y ∈ paramBox d Λ) : y.2 ≠ 0 := fun h => by
  have := hy.2.1
  rw [h, norm_zero] at this
  linarith

/-- For densities near `ρ₀` the parameters of the short closed orbits lie in a given neighbourhood
of those of `ρ₀`. -/
theorem eventually_shortSet_subset (hΛ : 0 < Λ) (M : ℝ) (ρ₀ : PeriodicDensity d Λ)
    {O : Set (Phase d)} (hO : IsOpen O) (h : shortSet Λ M (potential ρ₀.1) ⊆ O) :
    ∀ᶠ ρ : PeriodicDensity d Λ in 𝓝 ρ₀, shortSet Λ M (potential ρ.1) ⊆ O := by
  have hP : ∀ ρ : PeriodicDensity d Λ, Dyn.IsPotential (potential ρ.1) := fun ρ =>
    Dyn.isPotential_of_inClass ρ.2
  have hper : Geom.Invariant (potential ρ₀.1) (.periodic Λ) := Dyn.invariant_potential ρ₀.2
  obtain ⟨hu, hg⟩ := tendstoUniformly_potential hΛ ρ₀
  obtain ⟨b, hb0, hb⟩ := exists_pos_le hΛ (hP ρ₀).continuous hper (hP ρ₀).pos
  obtain ⟨G, hG0, hG⟩ := exists_norm_le hΛ
    (Dyn.contDiff_gradient (n := 0) (by simpa using (hP ρ₀).contDiff_one)).continuous
    (invariant_gradient hper)
  obtain ⟨K, hK0, hK⟩ := exists_lipschitzWith hΛ (hP ρ₀).smooth hper
  -- no return before the time `s`, uniformly near `ρ₀`
  set s : ℝ := √(b / 2) / (G + 1) with hs
  have hs0 : 0 < s := by positivity
  have h1 : ∀ᶠ ρ : PeriodicDensity d Λ in 𝓝 ρ₀, ∀ z ∈ shell (potential ρ.1), ∀ t, 0 < t →
      t ≤ s → flow (potential ρ.1) t z ≠ z := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hu (b / 2) (by positivity),
      Metric.tendstoUniformly_iff.1 hg 1 one_pos] with ρ h2 h3 z hz t ht hts heq
    refine Dyn.no_return (hP ρ) (Real.sqrt_pos.2 (half_pos hb0)) (by positivity : 0 < G + 1)
      (fun x => ?_) (fun x => ?_) hz ht.ne' (by rwa [abs_of_pos ht]) (by rw [heq])
    · rw [Real.sq_sqrt (half_pos hb0).le]
      have h4 := h2 x
      rw [Real.dist_eq, abs_lt] at h4
      linarith [hb x, h4.2]
    · have h4 := h3 x
      rw [dist_comm, dist_eq_norm] at h4
      have := norm_le_norm_add_norm_sub' (gradient (potential ρ.1) x)
        (gradient (potential ρ₀.1) x)
      linarith [hG x]
  -- no return for times in `[s, M]` and parameters outside `O`
  have hC : IsCompact ((paramBox d Λ \ O) ×ˢ Icc s M) :=
    ((isCompact_paramBox d Λ).diff hO).prod isCompact_Icc
  have h2 : ∀ᶠ ρ : PeriodicDensity d Λ in 𝓝 ρ₀, ∀ q ∈ (paramBox d Λ \ O) ×ˢ Icc s M,
      flow (potential ρ.1) q.2 (shellMap (potential ρ.1) q.1) ≠
        shellMap (potential ρ.1) q.1 := by
    refine hC.eventually_forall_of_forall_eventually fun q hq => ?_
    have hy0 := snd_ne_zero hq.1.1
    have ht0 : 0 < q.2 := hs0.trans_le hq.2.1
    have hne : flow (potential ρ₀.1) q.2 (shellMap (potential ρ₀.1) q.1) ≠
        shellMap (potential ρ₀.1) q.1 := fun heq =>
      hq.1.2 (h ⟨hq.1.1, q.2, ⟨ht0, hq.2.2⟩, heq⟩)
    have hfst : Tendsto (fun r : PeriodicDensity d Λ × (Phase d × ℝ) => r.1) (𝓝 (ρ₀, q)) (𝓝 ρ₀) :=
      continuous_fst.tendsto _
    have hy : Tendsto (fun r : PeriodicDensity d Λ × (Phase d × ℝ) => r.2.1) (𝓝 (ρ₀, q))
        (𝓝 q.1) := (continuous_fst.comp continuous_snd).tendsto _
    have ht : Tendsto (fun r : PeriodicDensity d Λ × (Phase d × ℝ) => r.2.2) (𝓝 (ρ₀, q))
        (𝓝 q.2) := (continuous_snd.comp continuous_snd).tendsto _
    have h3 := tendsto_shellMap (W := fun r : PeriodicDensity d Λ × (Phase d × ℝ) =>
      potential r.1.1) (hP ρ₀).continuous (fun u hu' => hfst.eventually (hu u hu')) hy0 hy
    have h4 := tendsto_flow (W := fun r : PeriodicDensity d Λ × (Phase d × ℝ) =>
      potential r.1.1) (fun r => hP r.1) (hP ρ₀) hK0 hK
      (fun u hu' => hfst.eventually (hg u hu')) ht (ht.eventually (Ici_mem_nhds ht0)) h3
    exact (h4.prodMk_nhds h3).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  filter_upwards [h1, h2] with ρ h3 h4 y hy
  obtain ⟨hy1, t, ht, heq⟩ := hy
  by_contra hyO
  rcases le_total t s with hts | hts
  · exact h3 _ (Dyn.shellMap_mem_shell (hP ρ).pos (snd_ne_zero hy1)) t ht.1 hts heq
  · exact h4 (y, t) ⟨⟨hy1, hyO⟩, hts, ht.2⟩ heq

end GenOpen

/-- **Openness.**  For every `M` and `ε` the periodic densities for which the parameters of the
closed orbits with a period at most `M` have Lebesgue measure less than `ε` form an open set in the
`C^∞` topology. -/
theorem isOpen_short (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 0 < Λ) (M : ℝ) (ε : ℝ≥0∞) :
    IsOpen {ρ : PeriodicDensity d Λ | volume (shortSet Λ M (potential ρ.1)) < ε} := by
  have _ := hd
  refine isOpen_iff_mem_nhds.2 fun ρ₀ h => ?_
  obtain ⟨O, h1, hO, h2⟩ := Set.exists_isOpen_lt_of_lt _ _ h
  filter_upwards [GenOpen.eventually_shortSet_subset hΛ M ρ₀ hO h1] with ρ h3
  exact (measure_mono h3).trans_lt h2

namespace GenOpen

variable {Λ : ℝ}

/-! ### Null sets -/

/-- The parameters in `shortSet Λ M W` are those of the closed orbits with a least period `≤ M`. -/
theorem mem_shortSet_iff (hW : Dyn.IsPotential W) {M : ℝ} {y : Phase d} :
    y ∈ shortSet Λ M W ↔ y ∈ paramBox d Λ ∧
      shellMap W y ∈ {z | z ∈ closedPts W ∧ period W z ≤ M} := by
  refine and_congr_right fun hy => ⟨?_, ?_⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨Dyn.shellMap_mem_shell hW.pos (snd_ne_zero hy), t, ht.1, h⟩,
      (Dyn.period_le ht.1 h).trans ht.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨(Dyn.period_spec hW h1).1, h2⟩, (Dyn.period_spec hW h1).2⟩

/-- `W^{d/2-1}/2` is bounded from above and from below by positive constants. -/
theorem exists_shellDens_bounds (hd : 2 ≤ d) (hW : Adm (.periodic Λ) W) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ Dyn.shellDens W x ∧ Dyn.shellDens W x ≤ b := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_le hW.proper hW.smooth.continuous hW.invariant hW.pos
  obtain ⟨B, hB⟩ := hW.bdd
  have he : 0 ≤ (d : ℝ) / 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨c ^ ((d : ℝ) / 2 - 1) / 2, B ^ ((d : ℝ) / 2 - 1) / 2, by positivity, fun x => ⟨?_, ?_⟩⟩
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hc0.le (hc x) he) zero_le_two
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (hW.pos x).le (hB x) he) zero_le_two

end GenOpen

open GenOpen in
/-- **Null sets.**  The closed orbits have `σ`-measure `0` per cell if and only if for every `M` the
parameters of the closed orbits with a period at most `M` have Lebesgue measure `0`. -/
theorem null_iff_short (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) :
    liouville (.periodic Λ) W (closedPts W) = 0 ↔ ∀ M : ℕ, volume (shortSet Λ M W) = 0 := by
  have hP : Dyn.IsPotential W := hW.toIsPotential
  have hm := hP.continuous.measurable
  have hd0 : 0 < d := by omega
  have hΛ : 0 < Λ := hW.proper
  obtain ⟨a, b, ha, hab⟩ := exists_shellDens_bounds hd hW
  constructor
  · intro h M
    have h1 : liouvilleOn W univ (closedPts W) = 0 :=
      Dyn.liouvilleOn_null_of_liouville_null hP (by rintro _ ⟨⟩; exact hΛ) hW.invariant
        (fun p k x => propext (Dyn.closedPts_translate hP (hW.invariant k) (x, p))) h
    have hS := (Dyn.isClosed_period_le hP M).measurableSet
    set S := {z | z ∈ closedPts W ∧ period W z ≤ M} with hSdef
    have h2 : Dyn.sphMass W S = 0 := by
      have hsub : S ⊆ closedPts W := fun z hz => hz.1
      have h3 := (Dyn.sphMass_le_liouvilleOn hm hS (a := a) fun z _ => (hab z.1).1).trans
        ((measure_mono hsub).trans h1.le)
      exact (mul_eq_zero.1 (le_antisymm h3 zero_le)).resolve_left (ENNReal.ofReal_pos.2 ha).ne'
    have h4 := Dyn.volume_cone hd0 hm (a := 1 / 2) (b := 3) (by norm_num) hS
    rw [h2, mul_zero] at h4
    refine measure_mono_null (fun y hy => ?_) h4
    have h5 := (mem_shortSet_iff hP).1 hy
    exact ⟨⟨by linarith [h5.1.2.1], by linarith [h5.1.2.2]⟩, h5.2⟩
  · intro h
    have hcell := Dyn.measurableSet_cell (d := d) (.periodic Λ)
    have e : closedPts W = ⋃ M : ℕ, {z | z ∈ closedPts W ∧ period W z ≤ M} := by
      ext z
      simp only [mem_iUnion, mem_ofPred_eq, exists_and_left]
      exact ⟨fun h => ⟨h, exists_nat_ge _⟩, fun h => h.1⟩
    rw [e]
    refine measure_iUnion_null fun M => ?_
    have hS := (Dyn.isClosed_period_le hP M).measurableSet
    set S := {z | z ∈ closedPts W ∧ period W z ≤ M} with hSdef
    rw [liouville, Dyn.liouvilleOn_eq_restrict hm hcell, Measure.restrict_apply hS]
    have hS' : MeasurableSet (S ∩ {z | z.1 ∈ Geom.cell d (.periodic Λ)}) :=
      hS.inter (measurable_fst hcell)
    refine le_antisymm ((Dyn.liouvilleOn_le_sphMass hm hS' (b := b) fun z _ =>
      (hab z.1).2).trans ?_) zero_le
    have h4 := Dyn.volume_cone hd0 hm (a := 1) (b := 2) zero_le_one hS'
    have h5 : volume {y : Phase d | ‖y.2‖ ∈ Ioo (1 : ℝ) 2 ∧
        shellMap W y ∈ S ∩ {z | z.1 ∈ Geom.cell d (.periodic Λ)}} = 0 := by
      refine measure_mono_null (fun y hy => ?_) (h M)
      refine (mem_shortSet_iff hP).2 ⟨⟨fun j => ?_, hy.1.1.le, hy.1.2.le⟩, hy.2.1⟩
      have h6 : y.1 ∈ Geom.cell d (.periodic Λ) := hy.2.2
      exact ⟨(h6 j).1, (h6 j).2.le⟩
    have h7 : (∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (d - 1))) ≠ 0 := by
      refine ((ENNReal.ofReal_pos.2 one_pos).trans_le ?_).ne'
      calc ENNReal.ofReal 1 = ∫⁻ _ in Ioo (1 : ℝ) 2, 1 := by
            rw [setLIntegral_one, Real.volume_Ioo]; norm_num
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun r hr => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hr.1.le)
    rw [(mul_eq_zero.1 (h4.symm.trans h5)).resolve_left h7, mul_zero]

end NextOrder.Ex
