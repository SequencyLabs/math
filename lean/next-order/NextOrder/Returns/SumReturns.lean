module

public import NextOrder.Returns.ReturnLimit
public import NextOrder.Stub.R2

/-!
# All returns together (node SUM of RETURNS)

Let `z = (x,√W(x) ζ)` be a point whose orbit passes the position `x` only at the times with
`Φ^s z = z` (`hloop`; true for almost every `(x,ζ)`).  The packet with the momentum
`(√W + √h u)ζ` is the packet at `z` with the profile `g_{uζ}` (`pk_shift`), so
`F_h = h^{-1/2} ∫ w(-s) a_h(s) ds`, `|a_h(s)| ≤ A(1 + |x-q_s|/√h)⁻²`.

* `tendsto_near`, `tendsto_sum_returns`: such an integral concentrates at the zeros of `|x-q_s|`, on
  the scale `√h` in time;
* `return_bound`: the bound of `a_h`;
* `pointwise_aux`: `return_limit` at every return `t_k`;
* `orbInt_int_mul`, `amp_gau_sign`, `sum_returns_eq`: over `k` periods the phases are multiplied by
  `k`, the root gives the sign `(-1)^{kμ}`, and the sum over the periods is `orbSum`;
* `pointwise`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-! ## 1. An integral that concentrates at finitely many points -/

theorem integrable_inv_sq_mul (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable fun u : ℝ => C * ((1 + c * |u|) ^ 2)⁻¹ := by
  have h1 := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).comp_mul_left'
    hc.ne'
  refine (h1.const_mul C).congr (.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  rw [Real.rpow_neg (by positivity)]; norm_cast

/-- The contribution of one point: the substitution `s = t + √h u` and dominated convergence. -/
theorem tendsto_near {β : ℝ → ℝ → ℂ} {D : ℝ → ℝ} {c τ₀ ε C θ t : ℝ} {ℓ : ℝ → ℂ} (hc : 0 < c)
    (hε : 0 < ε) (hετ : ε ≤ τ₀) (hC : 0 ≤ C) (hβc : ∀ h, 0 < h → h ≤ 1 → Continuous (β h))
    (hb : ∀ h, 0 < h → h ≤ 1 → ∀ s, ‖β h s‖ ≤ C * ((1 + D s / √h) ^ 2)⁻¹)
    (hsp : ∀ s, |s - t| ≤ τ₀ → c * |s - t| ≤ D s)
    (hlim : ∀ u : ℝ, Tendsto (fun h : ℝ => cexp (-(I * ((θ / h : ℝ) : ℂ))) * β h (t + √h * u))
      (𝓝[>] 0) (𝓝 (ℓ u))) :
    Tendsto (fun h : ℝ => (((√h)⁻¹ : ℝ) : ℂ) * (∫ s in Metric.ball t ε, β h s) -
      cexp (I * ((θ / h : ℝ) : ℂ)) * ∫ u, ℓ u) (𝓝[>] 0) (𝓝 0) := by
  -- the function after the substitution
  let F : ℝ → ℝ → ℂ := fun h u =>
    cexp (-(I * ((θ / h : ℝ) : ℂ))) * (Metric.ball t ε).indicator (β h) (t + √h * u)
  have h01 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
  have n1 (a : ℝ) : ‖cexp (-(I * (a : ℂ)))‖ = 1 := by
    rw [← mul_neg, ← ofReal_neg, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hF : Tendsto (fun h => ∫ u, F h u) (𝓝[>] 0) (𝓝 (∫ u, ℓ u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C * ((1 + c * |u|) ^ 2)⁻¹)
      ?_ ?_ (integrable_inv_sq_mul C hc) (.of_forall fun u => ?_)
    · filter_upwards [self_mem_nhdsWithin, h01] with h hh hh1
      refine AEStronglyMeasurable.const_mul (Measurable.aestronglyMeasurable ?_) _
      exact ((hβc h hh hh1).measurable.indicator Metric.isOpen_ball.measurableSet).comp
        (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin, h01] with h hh hh1
      refine .of_forall fun u => ?_
      have hs : 0 < √h := Real.sqrt_pos.2 hh
      simp only [F, norm_mul, n1, one_mul]
      by_cases hu : t + √h * u ∈ Metric.ball t ε
      · rw [indicator_of_mem hu]
        have h1 : |t + √h * u - t| ≤ τ₀ := (Metric.mem_ball.1 hu).le.trans hετ
        have h2 := hsp _ h1
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hs] at h2
        refine (hb h hh hh1 _).trans ?_
        gcongr
        rw [le_div_iff₀ hs]
        linarith
      · rw [indicator_of_notMem hu, norm_zero]
        positivity
    · refine (hlim u).congr' ?_
      have h1 : Tendsto (fun h : ℝ => t + √h * u) (𝓝[>] 0) (𝓝 t) := by
        have : Continuous fun h : ℝ => t + √h * u := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [h1 (Metric.ball_mem_nhds t hε)] with h hh
      have hh : t + √h * u ∈ Metric.ball t ε := hh
      simp only [F, indicator_of_mem hh]
  have h1 : Tendsto (fun h => ‖(∫ u, F h u) - ∫ u, ℓ u‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hF.sub_const (∫ u, ℓ u)).norm
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h2 : ∫ u, F h u = cexp (-(I * ((θ / h : ℝ) : ℂ))) *
      ((((√h)⁻¹ : ℝ) : ℂ) * ∫ s in Metric.ball t ε, β h s) := by
    simp only [F]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun v => (Metric.ball t ε).indicator (β h) (t + v)) (√h),
      integral_add_left_eq_self (fun v => (Metric.ball t ε).indicator (β h) v) t,
      integral_indicator Metric.isOpen_ball.measurableSet, abs_of_pos (inv_pos.2 hs),
      Complex.real_smul]
  have h3 : cexp (I * ((θ / h : ℝ) : ℂ)) * cexp (-(I * ((θ / h : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h4 : (((√h)⁻¹ : ℝ) : ℂ) * (∫ s in Metric.ball t ε, β h s) -
      cexp (I * ((θ / h : ℝ) : ℂ)) * ∫ u, ℓ u =
      cexp (I * ((θ / h : ℝ) : ℂ)) * ((∫ u, F h u) - ∫ u, ℓ u) := by
    rw [h2]
    linear_combination (-((((√h)⁻¹ : ℝ) : ℂ) * ∫ s in Metric.ball t ε, β h s)) * h3
  rw [h4, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The integral `h^{-1/2} ∫ β_h` concentrates at the zeros `t_i` of `D`, if
`|β_h| ≤ C(1+D/√h)⁻²` and `D` grows linearly near its zeros. -/
theorem tendsto_sum_returns {ι : Type*} {β : ℝ → ℝ → ℂ} {D : ℝ → ℝ} {M c τ₀ C : ℝ} {S : Finset ι}
    {t θ : ι → ℝ} {ℓ : ι → ℝ → ℂ} (hc : 0 < c) (hτ : 0 < τ₀) (hC : 0 ≤ C)
    (hβc : ∀ h, 0 < h → h ≤ 1 → Continuous (β h)) (hβ0 : ∀ h s, M ≤ |s| → β h s = 0)
    (hD : Continuous D) (hD0 : ∀ s, 0 ≤ D s)
    (hb : ∀ h, 0 < h → h ≤ 1 → ∀ s, ‖β h s‖ ≤ C * ((1 + D s / √h) ^ 2)⁻¹)
    (hsp : ∀ i ∈ S, ∀ s, |s - t i| ≤ τ₀ → c * |s - t i| ≤ D s)
    (hzero : ∀ s, |s| ≤ M → D s = 0 → ∃ i ∈ S, s = t i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → τ₀ ≤ |t i - t j|)
    (hlim : ∀ i ∈ S, ∀ u : ℝ, Tendsto
      (fun h : ℝ => cexp (-(I * ((θ i / h : ℝ) : ℂ))) * β h (t i + √h * u)) (𝓝[>] 0)
        (𝓝 (ℓ i u))) :
    Tendsto (fun h : ℝ => (((√h)⁻¹ : ℝ) : ℂ) * (∫ s, β h s) -
      ∑ i ∈ S, cexp (I * ((θ i / h : ℝ) : ℂ)) * ∫ u, ℓ i u) (𝓝[>] 0) (𝓝 0) := by
  set ε : ℝ := τ₀ / 2 with hε
  have hε0 : 0 < ε := half_pos hτ
  set U : Set ℝ := ⋃ i ∈ S, Metric.ball (t i) ε with hU
  have hUo : IsOpen U := isOpen_biUnion fun i _ => Metric.isOpen_ball
  set K : Set ℝ := Icc (-M) M \ U with hK
  have hKc : IsCompact K := isCompact_Icc.diff hUo
  -- `D` is bounded from below on `K`
  obtain ⟨ε', hε', hK'⟩ : ∃ ε', 0 < ε' ∧ ∀ s ∈ K, ε' ≤ D s := by
    refine hKc.exists_forall_le' hD.continuousOn fun s hs => ?_
    refine lt_of_le_of_ne (hD0 s) fun h => hs.2 ?_
    obtain ⟨i, hi, rfl⟩ := hzero s (abs_le.2 hs.1) h.symm
    exact mem_biUnion hi (Metric.mem_ball_self hε0)
  have h01 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
  -- the far part
  have hfar : Tendsto (fun h : ℝ => (((√h)⁻¹ : ℝ) : ℂ) * ∫ s in K, β h s) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => C * (√h / ε' ^ 2) * volume.real K) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => C * (√h / ε' ^ 2) * volume.real K := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin, h01] with h hh hh1
    have hs : 0 < √h := Real.sqrt_pos.2 hh
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖∫ s in K, β h s‖ ≤ C * (√h ^ 2 / ε' ^ 2) * volume.real K := by
      refine norm_setIntegral_le_of_norm_le_const hKc.measure_lt_top fun s hs' => ?_
      refine (hb h hh hh1 s).trans ?_
      gcongr
      rw [← inv_div (ε' ^ 2) (√h ^ 2), ← div_pow]
      refine inv_anti₀ (by positivity) ?_
      gcongr
      have : ε' / √h ≤ D s / √h := by gcongr; exact hK' s hs'
      linarith
    calc _ ≤ (√h)⁻¹ * (C * (√h ^ 2 / ε' ^ 2) * volume.real K) := by gcongr
      _ = _ := by field_simp
  -- the near parts
  have hnear : Tendsto (fun h : ℝ => ∑ i ∈ S, ((((√h)⁻¹ : ℝ) : ℂ) *
      (∫ s in Metric.ball (t i) ε, β h s) - cexp (I * ((θ i / h : ℝ) : ℂ)) * ∫ u, ℓ i u))
        (𝓝[>] 0) (𝓝 0) := by
    have hετ : ε ≤ τ₀ := by linarith
    have := tendsto_finsetSum S fun i hi =>
      tendsto_near hc hε0 hετ hC hβc hb (hsp i hi) (hlim i hi)
    rwa [Finset.sum_const_zero] at this
  have hsum := hfar.add hnear
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h01] with h hh hh1
  have hi : Integrable (β h) := (hβc h hh hh1).integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun s hs => by
      by_contra hcon
      exact hs (hβ0 h s (le_of_lt (not_le.1 fun hl => hcon (abs_le.1 hl))))
  have e1 : ∫ s in K, β h s = ∫ s in Uᶜ, β h s := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUo.measurableSet.compl
      (show K ⊆ Uᶜ from fun s hs => hs.2) fun s (hs : s ∈ Uᶜ \ K) => hβ0 h s ?_).symm
    by_contra hcon
    exact hs.2 ⟨abs_le.1 (not_le.1 hcon).le, hs.1⟩
  have e2 : ∫ s in U, β h s = ∑ i ∈ S, ∫ s in Metric.ball (t i) ε, β h s := by
    refine integral_biUnion_finset S (fun i _ => Metric.isOpen_ball.measurableSet) ?_
      fun i _ => hi.integrableOn
    intro i hi j hj hij
    refine Metric.ball_disjoint_ball ?_
    rw [Real.dist_eq]
    have := hsep i hi j hj hij
    linarith
  rw [← integral_add_compl hUo.measurableSet hi, e1, e2, Finset.sum_sub_distrib, mul_add,
    Finset.mul_sum]
  ring

/-! ## 2. The contribution of all returns -/

/-- (P-packet), (P-mult), (P-prop) and (P-eval) for the evolved packet: it is concentrated at the
position of the classical orbit. -/
theorem return_bound {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    {z : Phase d} (hz : z ∈ shell W) (η : Pos d) (M : ℝ) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
      ∀ (x : Pos d) (s : ℝ), |s| ≤ M → h ^ (d / 4 : ℝ) *
        ‖⟪pt h x f₁, Ug h C.m (fun x => W x + h * V x) (-s) (pkf h z f₂ (gau0 η))⟫_ℂ‖ ≤
          A * ((1 + ‖x - (flow W s z).1‖ / √h) ^ 2)⁻¹ := by
  choose γ hγ0 hγ using fun i j => (gau0 η).decay i j
  obtain ⟨A₁, hA₁, h1⟩ := packet_mem (d := d) (d + 2 + 0) γ
  obtain ⟨A₂, hA₂, h2⟩ := packet_mult (d + 2 + 0) f₂
  obtain ⟨A₃, hA₃, h3⟩ := packet_prop C hW M (d + 2 + 0)
  obtain ⟨A₄, hA₄, h4⟩ := packet_eval 2 0 f₁
  refine ⟨A₄ * (A₃ * (A₂ * A₁)), by positivity, fun h hh hh1 x s hs => ?_⟩
  have h5 := h3 h hh hh1 z s hs _ _ (by positivity)
    (h2 h hh hh1 z _ _ hA₁ (h1 (gau0 η) hγ h hh z))
  rw [Dyn.flowM_eq_flow C hW hz] at h5
  have h6 := h4 h hh hh1 _ x _ _ (by positivity) h5
  rwa [pow_zero, inv_one, mul_one] at h6

/-- SUM for a finite list of returns: `t_k`, `k ∈ S`, are all times `|s| ≤ M` with `Φ^s z = z`, and
other times with `Φ^s z = z`.  Every other passage through the position `x` is excluded by
`hloop`. -/
theorem pointwise_aux {ι : Type*} {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B)
    (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : Continuous w) {M : ℝ} (hM : ∀ t, M ≤ |t| → w t = 0)
    {z : Phase d} (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r)
    (hloop : ∀ t : ℝ, (flow W t z).1 = z.1 → flow W t z = z) (η : Pos d) {S : Finset ι} {t : ι → ℝ}
    (ht : ∀ k ∈ S, flow W (t k) z = z) (hinj : Set.InjOn t S)
    (hall : ∀ s, |s| ≤ M → flow W s z = z → ∃ k ∈ S, s = t k) :
    Tendsto (fun h : ℝ => ((h ^ (-(1 / 2 : ℝ) + d / 4) : ℝ) : ℂ) *
        (∫ s : ℝ, w s * ⟪pt h z.1 f₁, Ug h C.m (fun x => W x + h * V x) s
          (pkf h z f₂ (gau0 η))⟫_ℂ) -
      ∑ k ∈ S, cexp (I * ((orbInt W (fun x => 2 * W x) z (t k) / h : ℝ) : ℂ)) *
        (w (-(t k)) * (conj (f₁ z.2) * f₂ z.2 * cexp (I * (orbInt W V z (t k) : ℂ))) *
          amp z.2 (gradient W z.1) (gau (r (t k)) (cornerP (linFlow W (t k) z))
            (cornerR (linFlow W (t k) z)) η))) (𝓝[>] 0) (𝓝 0) := by
  have hP := hW.isPotential
  have hflow := Dyn.continuous_flow_left hP z
  obtain ⟨c, τ₀, hc, hτ, hspeed⟩ := speed C hW
  obtain ⟨A, hA, hb⟩ := return_bound C hW f₁ f₂ hz η M
  obtain ⟨F, hF0, hF⟩ : ∃ F : ℝ, 0 ≤ F ∧ ∀ s, ‖w s‖ ≤ F := by
    have hcs : HasCompactSupport w :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
        fun s hs => by
          by_contra hcon
          exact hs (hM s (le_of_lt (not_le.1 fun hl => hcon (abs_le.1 hl))))
    obtain ⟨F, hF⟩ := hcs.exists_bound_of_continuous hw
    exact ⟨F, (norm_nonneg _).trans (hF 0), hF⟩
  -- the speed on the energy surface
  have hE : |C.m z.2 - W z.1| ≤ min (v₀ / 2) 1 := by
    have h1 : ‖z.2‖ ^ 2 = W z.1 := hz
    rw [C.m_eq _ (C.norm_lt hW.upper hz).le, h1, sub_self, abs_zero]
    exact le_min (half_pos hW.v₀_pos).le zero_le_one
  have hsp (k : ι) (hk : k ∈ S) (s : ℝ) (hs : |s - t k| ≤ τ₀) :
      c * |s - t k| ≤ ‖z.1 - (flow W s z).1‖ := by
    have h1 := hspeed z hE s (t k) hs
    rwa [Dyn.flowM_eq_flow C hW hz, Dyn.flowM_eq_flow C hW hz, ht k hk, norm_sub_rev] at h1
  let β : ℝ → ℝ → ℂ := fun h s => w (-s) * (((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
    ⟪pt h z.1 f₁, Ug h C.m (fun x => W x + h * V x) (-s) (pkf h z f₂ (gau0 η))⟫_ℂ)
  have key := tendsto_sum_returns (β := β) (D := fun s => ‖z.1 - (flow W s z).1‖) (M := M)
    (S := S) (t := t) (θ := fun k => orbInt W (fun x => 2 * W x) z (t k)) (C := F * A)
    (ℓ := fun k u => w (-(t k)) * (conj (f₁ z.2) * f₂ z.2 * cexp (I * (orbInt W V z (t k) : ℂ)) *
        cexp (-(I * ((u ^ 2 * ⟪z.2, gradient W z.1⟫_ℝ : ℝ) : ℂ))) *
        gau (r (t k)) (cornerP (linFlow W (t k) z)) (cornerR (linFlow W (t k) z)) η
          (-(2 * u) • z.2)))
    hc hτ (by positivity) ?_ ?_ (by fun_prop) (fun s => norm_nonneg _) ?_ hsp ?_ ?_ ?_
  · refine key.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 < h := hh
    congr 1
    · rw [← integral_neg_eq_self (fun s : ℝ => w s * ⟪pt h z.1 f₁,
        Ug h C.m (fun x => W x + h * V x) s (pkf h z f₂ (gau0 η))⟫_ℂ)]
      simp only [β, mul_left_comm (w _)]
      rw [integral_const_mul, ← mul_assoc, ← ofReal_mul]
      congr 2
      rw [Real.rpow_add hh, Real.rpow_neg hh.le, Real.sqrt_eq_rpow]
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [amp, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      ring
  · -- continuity
    intro h hh hh1
    have h1 := Op.continuous_Ug_apply h C.m (fun x => W x + h * V x) (pkf h z f₂ (gau0 η))
    have h2 : Continuous fun s : ℝ => ⟪pt h z.1 f₁, Ug h C.m (fun x => W x + h * V x) (-s)
        (pkf h z f₂ (gau0 η))⟫_ℂ := continuous_const.inner (h1.comp continuous_neg)
    exact (hw.comp continuous_neg).mul (continuous_const.mul h2)
  · intro h s hs
    simp only [β]
    rw [hM _ (by rwa [abs_neg]), zero_mul]
  · -- the bound
    intro h hh hh1 s
    simp only [β]
    rcases le_or_gt M |s| with hs | hs
    · rw [hM _ (by rwa [abs_neg]), zero_mul, norm_zero]; positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc F]
      exact mul_le_mul (hF _) (hb h hh hh1 z.1 s hs.le) (by positivity) hF0
  · -- the zeros of the distance
    intro s hs h0
    exact hall s hs (hloop s (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm)
  · -- the returns are separated
    intro i hi j hj hij
    by_contra hcon
    have h1 := hsp j hj (t i) (not_le.1 hcon).le
    rw [ht i hi, sub_self, norm_zero] at h1
    have h2 : |t i - t j| = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (abs_nonneg _)
    exact hij (hinj hi hj (sub_eq_zero.1 (abs_eq_zero.1 h2)))
  · -- the limit at one return
    intro k hk u
    have h1 : Tendsto (fun h : ℝ => w (-(t k + √h * u))) (𝓝[>] 0) (𝓝 (w (-(t k)))) := by
      have : Continuous fun h : ℝ => w (-(t k + √h * u)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (h1.mul (return_limit C hW f₁ f₂ hz hr (ht k hk) η u)).congr fun h => ?_
    simp only [β]
    ring

/-! ## 3. The sum over the periods -/

/-- Integrals over several periods of a closed orbit. -/
theorem orbInt_int_mul (hW : IsPotential W) (hV : Continuous V) {z : Phase d} {τ : ℝ}
    (h : flow W τ z = z) (k : ℤ) : orbInt W V z (k * τ) = k * orbInt W V z τ := by
  have hc : Continuous fun s => V (flow W s z).1 :=
    hV.comp (continuous_fst.comp (Dyn.continuous_flow_left hW z))
  have hp : Function.Periodic (fun s => V (flow W s z).1) τ := fun s => by
    simp only [(Dyn.isGlobalFlow hW).add, h]
  have h1 := hp.intervalIntegral_add_zsmul_eq k 0 fun a b => hc.intervalIntegrable a b
  simpa only [zero_add, zsmul_eq_mul, orbInt] using h1

/-- The sign of the root is a sign of the Gaussian. -/
theorem amp_gau_sign (p f η : Pos d) (r : ℂ) (P R : CMat d) (m : ℤ) :
    amp p f (gau ((-1 : ℂ) ^ m * r) P R η) = (-1 : ℂ) ^ m * amp p f (gau r P R η) := by
  rw [amp, amp, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [gau]
  rw [mul_inv, ← inv_zpow, show ((-1 : ℂ))⁻¹ = -1 by norm_num]
  ring

/-- The sum over the returns `kτ` is the sum `orbSum`; `N` is so large that `w(kτ) = 0` for
`|k| > N`. -/
theorem sum_returns_eq {w : ℝ → ℂ} {M : ℝ} (hM : ∀ t, M ≤ |t| → w t = 0) {z : Phase d}
    (hz : z ∈ closedPts W) (hτ : 0 < period W z) {N : ℕ} (hN : M < N * period W z) (h : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, w (-(k * period W z)) * (-1 : ℂ) ^ (k * (signExp W z : ℤ)) *
      cexp (I * k * ((action W z / h + orbInt W V z (period W z) : ℝ) : ℂ)) =
        orbSum W V w h z := by
  set T : ℤ → ℂ := fun k => w (k * period W z) * (-1 : ℂ) ^ (k * (signExp W z : ℤ)) *
    cexp (-(I * k * ((action W z / h + orbInt W V z (period W z) : ℝ) : ℂ))) with hT
  have hsum : HasSum (fun k : ℤ => if k = 0 then 0 else T k)
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, if k = 0 then 0 else T k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    have h1 : (N : ℝ) ≤ |(k : ℝ)| := by
      by_contra hcon
      have h2 : |k| < (N : ℤ) := by exact_mod_cast not_le.1 hcon
      exact hk (Finset.mem_Icc.2 (abs_le.1 h2.le))
    have h2 : w (k * period W z) = 0 := by
      refine hM _ (hN.le.trans ?_)
      rw [abs_mul, abs_of_pos hτ]
      gcongr
    simp only [hT, h2, zero_mul, ite_self]
  rw [orbSum, ite_eq_left hz, hsum.tsum_eq]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by simp
  have e0 : w 0 = T 0 := by simp [hT]
  have e1 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (if k = 0 then 0 else T k) =
      ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, T k := by
    rw [← Finset.add_sum_erase _ _ h0, ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)
  rw [e1, e0, Finset.add_sum_erase _ _ h0]
  refine Finset.sum_equiv (Equiv.neg ℤ) (fun k => ?_) fun k _ => ?_
  · simp only [Finset.mem_Icc, Equiv.neg_apply]; omega
  · simp only [hT, Equiv.neg_apply]
    have e2 : (-1 : ℂ) ^ (-k * (signExp W z : ℤ)) = (-1 : ℂ) ^ (k * (signExp W z : ℤ)) := by
      rw [neg_mul, zpow_neg, ← inv_zpow, show ((-1 : ℂ))⁻¹ = -1 by norm_num]
    rw [e2]
    push_cast
    congr 2
    · congr 2; ring
    · ring

/-- SUM.  All returns together: for a direction `ζ` whose orbit passes the position `x` only at
its periods, `F_h` at the momentum `(√W + √h u)ζ` is asymptotic to the sum over the periods times
the integral `amp`. -/
theorem pointwise (_hd : 2 ≤ d) {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B)
    (f₁ f₂ : 𝓢(Pos d, ℂ)) (_hf₂ : HasCompactSupport f₂) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) {x : Pos d} {ζ : Sph d}
    (hloop : ∀ t : ℝ, (flow W t (shellPoint W (x, ζ))).1 = x →
      flow W t (shellPoint W (x, ζ)) = shellPoint W (x, ζ))
    (hgood : shellPoint W (x, ζ) ∈ closedPts W → GoodReturn W (shellPoint W (x, ζ))) (u : ℝ) :
    Tendsto (fun h : ℝ => Fh C.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d)) -
      conj (f₁ (√(W x) • (ζ : Pos d))) * f₂ (√(W x) • (ζ : Pos d)) *
        orbSum W V w h (shellPoint W (x, ζ)) *
        amp (√(W x) • (ζ : Pos d)) (gradient W x) (gau 1 1 (I • 1) (u • (ζ : Pos d))))
      (𝓝[>] 0) (𝓝 0) := by
  have hP := hW.isPotential
  have hW0 : 0 < W x := hP.pos x
  have hζ : ‖(ζ : Pos d)‖ = 1 := mem_sphere_zero_iff_norm.1 ζ.2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t, M ≤ |t| → w t = 0 := by
    obtain ⟨M, hM⟩ := hwc.isCompact.isBounded.subset_ball 0
    refine ⟨M, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have := mem_ball_zero_iff.1 (hM h)
    rw [Real.norm_eq_abs] at this
    linarith
  set z : Phase d := shellPoint W (x, ζ) with hz
  have hz1 : z.1 = x := rfl
  have hz2 : z.2 = √(W x) • (ζ : Pos d) := rfl
  have hnz : ‖z.2‖ = √(W x) := by
    rw [hz2, norm_smul, hζ, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hshell : z ∈ shell W := by
    change ‖z.2‖ ^ 2 = W z.1
    rw [hnz, hz1, Real.sq_sqrt hW0.le]
  have hr := Dyn.isRootAlong_linFlow hP z
  set r := Dyn.pathRoot (Dyn.orbPath W z) (Dyn.orbVel W z) 0
  -- the packet starts on the energy surface
  have hF : ∀ᶠ h : ℝ in 𝓝[>] 0, Fh C.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d)) =
      ((h ^ (-(1 / 2 : ℝ) + d / 4) : ℝ) : ℂ) *
        (∫ s : ℝ, w s * ⟪pt h z.1 f₁, Ug h C.m (fun x => W x + h * V x) s
          (pkf h z f₂ (gau0 (u • (ζ : Pos d))))⟫_ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h1 : pkf h (x, (√(W x) + √h * u) • (ζ : Pos d)) f₂ (gau0 0) =
        pkf h z f₂ (gau0 (u • (ζ : Pos d))) := by
      rw [pkf, pkf, add_smul, pk_shift hh]; rfl
    rw [Fh, h1, hz1]
  change Tendsto (fun h : ℝ => Fh C.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d)) -
    conj (f₁ z.2) * f₂ z.2 * orbSum W V w h z *
      amp z.2 (gradient W z.1) (gau 1 1 (I • 1) (u • (ζ : Pos d)))) (𝓝[>] 0) (𝓝 0)
  by_cases hcl : z ∈ closedPts W
  · -- a closed orbit: the returns are the multiples of the period
    obtain ⟨hτ, hper⟩ := Dyn.period_spec hP hcl
    have hg := hgood hcl
    have hr₂ := Dyn.isRootAlong_returnPath hP hg
    obtain ⟨N, hN⟩ := exists_nat_gt (M / period W z)
    rw [div_lt_iff₀ hτ] at hN
    have key := pointwise_aux C hW f₁ f₂ hw.continuous hM hshell hr hloop (u • (ζ : Pos d))
      (S := Finset.Icc (-(N : ℤ)) N) (t := fun k : ℤ => (k : ℝ) * period W z)
      (fun k _ => Dyn.flow_int_mul hP hper k)
      (fun k _ k' _ h => by exact_mod_cast mul_right_cancel₀ hτ.ne' h) fun s hs h => by
        obtain ⟨k, rfl⟩ := (Dyn.flow_eq_self_iff hP hcl s).1 h
        refine ⟨k, ?_, rfl⟩
        rw [abs_mul, abs_of_pos hτ] at hs
        have h1 : |(k : ℝ)| < N := lt_of_mul_lt_mul_right (hs.trans_lt hN) hτ.le
        have h2 : |k| < (N : ℤ) := by exact_mod_cast h1
        exact Finset.mem_Icc.2 (abs_le.1 h2.le)
    refine key.congr' ?_
    filter_upwards [hF] with h hh
    rw [hh]
    congr 1
    rw [← sum_returns_eq (V := V) hM hcl hτ hN h, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : u • (ζ : Pos d) = (u / ‖z.2‖) • z.2 := by
      rw [hnz, hz2, smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.2 hW0).ne']
    have e2 : r (k * period W z) = _ := Dyn.root_int_mul hP hg hr hr₂ k
    rw [Dyn.linFlow_int_mul hP hg k, e2, amp_gau_sign, e1, amp_return hP hg hr₂ k u,
      orbInt_int_mul hP (by have := hP.smooth.continuous; fun_prop) hper k,
      orbInt_int_mul hP hW.V_smooth.continuous hper k]
    have e3 : cexp (I * k * ((action W z / h + orbInt W V z (period W z) : ℝ) : ℂ)) =
        cexp (I * ((k * orbInt W (fun x => 2 * W x) z (period W z) / h : ℝ) : ℂ)) *
          cexp (I * ((k * orbInt W V z (period W z) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [show action W z = orbInt W (fun x => 2 * W x) z (period W z) from rfl]
      push_cast; ring
    rw [e3]
    ring
  · -- no closed orbit: the only return is the time `0`
    have h00 (s : ℝ) (h : flow W s z = z) : s = 0 := by
      by_contra hs
      rcases lt_or_gt_of_ne hs with h1 | h1
      · refine hcl ⟨hshell, -s, neg_pos.2 h1, ?_⟩
        have h2 := (Dyn.isGlobalFlow hP).add (-s) s z
        rw [neg_add_cancel, (Dyn.isGlobalFlow hP).zero, h] at h2
        exact h2.symm
      · exact hcl ⟨hshell, s, h1, h⟩
    have key := pointwise_aux C hW f₁ f₂ hw.continuous hM hshell hr hloop (u • (ζ : Pos d))
      (S := {(0 : ℤ)}) (t := fun _ => (0 : ℝ)) (fun _ _ => (Dyn.isGlobalFlow hP).zero z)
      (by simp) fun s _ h => ⟨0, by simp, h00 s h⟩
    refine key.congr' ?_
    filter_upwards [hF] with h hh
    have e1 : linFlow W 0 z = 1 := Dyn.orbPath_zero hP z
    rw [hh, Finset.sum_singleton, orbSum, ite_eq_right hcl, e1, cornerP_one, cornerR_one, hr.start]
    simp only [orbInt, intervalIntegral.integral_same, zero_div, ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, mul_one, neg_zero, add_zero]
    ring

end Ret

end NextOrder
