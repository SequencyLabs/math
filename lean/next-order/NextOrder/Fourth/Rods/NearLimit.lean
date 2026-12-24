module

public import NextOrder.Fourth.Rods.NearBounds
public import NextOrder.Fourth.Rods.ToolsPackets
public import NextOrder.Fourth.Stub.R8
public import NextOrder.Fourth.Stub.R10

/-!
# The near part, 2: the limit (T8b)

`W = soloW d` is one rod, `z₀ = circPt d r₀`, `T = circT r₀`, `S = circS r₀`.

* `R11.tendsto_mel`: one matrix element at `z₀ + √h secL σ` and at the time `T + √h u`;
* `R11.integrable_matLim`, `R11.tendsto_tel`: the integral over the time, for fixed `σ`, `s`;
* `R11.decay_matLim`: the limit inherits the uniform bound; this is the hypothesis of
  `amplitude_ne_zero`;
* `R11.tendsto_avgR`, `R11.tendsto_section`: the integrals over `s` and over the section;
* `near_part_limit`: **the near part** has the size `h^{(d+2)/2}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods.R11

variable {d : ℕ}

/-! ### The limit for fixed parameters -/

theorem tendsto_sqrt_zero : Tendsto (fun h : ℝ => √h) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rwa [Real.sqrt_zero] at h

/-- `|e^{ix}| = 1`. -/
theorem norm_cexp_I (x : ℝ) : ‖cexp (I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, norm_exp_ofReal_mul_I]

/-- The points `χU_zv` and `U_zv` give the same limit. -/
theorem norm_inner_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : E →L[ℂ] E}
    (hG : ∀ u, ‖G u‖ = ‖u‖) (a b : E) :
    ‖⟪a, G a⟫_ℂ - ⟪b, G b⟫_ℂ‖ ≤ ‖a - b‖ * (‖a - b‖ + 2 * ‖b‖) := by
  have e : ⟪a, G a⟫_ℂ - ⟪b, G b⟫_ℂ = ⟪a - b, G a⟫_ℂ + ⟪b, G (a - b)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have h1 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := norm_le_norm_sub_add _ _
  rw [e]
  calc _ ≤ ‖a - b‖ * ‖G a‖ + ‖b‖ * ‖G (a - b)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖a - b‖ * (‖a - b‖ + ‖b‖) + ‖b‖ * ‖a - b‖ := by rw [hG, hG]; gcongr
    _ = _ := by ring

/-- The potential of one rod, with the bounds. -/
theorem pots_solo {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (s : ℝ) :
    Pots (soloW d) (fun x => 2 * s * soloW d x) 1 B := by
  obtain ⟨Bn, -, hW⟩ := exists_bounds_rods d
  have hV := hW.const_mul (2 * s)
  exact ⟨hW.smooth, fun n => ⟨_, hW.norm_iteratedFDeriv_le n⟩, hV.smooth,
    fun n => ⟨_, hV.norm_iteratedFDeriv_le n⟩, one_pos, one_le_soloW d, fun x => by
      linarith [hB x, soloW_le_bumpW d x]⟩

/-- `∫_0^T 2sW = sS` along the circle. -/
theorem orbInt_circ (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) (s : ℝ) :
    orbInt (soloW d) (fun x => 2 * s * soloW d x) (circPt d r₀) (circT r₀) = s * circS r₀ := by
  obtain ⟨hz, -, ha⟩ := circPt_closed hd hr
  rw [← ha, act, orbInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : ‖(flow (soloW d) t (circPt d r₀)).2‖ ^ 2 = soloW d (flow (soloW d) t (circPt d r₀)).1 :=
    (Dyn.flow_mem_shell (isPotential_solo d) t _).2 hz
  simp only [h1]; ring

section Limit

variable {B : ℝ} {C : Cut d B} {r₁ r₀ ε₀ h₀ G : ℝ} {Bn : ℕ → ℝ}

/-- One matrix element, for fixed `σ`, `s`, `u`. -/
theorem tendsto_mel (hd : 2 ≤ d) (hB : ∀ x, bumpW d x + 1 ≤ B) (hr : IsShape r₁ r₀)
    (H : OrbitData C r₀ Bn ε₀ h₀ G) {r : ℝ → ℂ}
    (hroot : IsRootAlong (fun t => linFlow (soloW d) t (circPt d r₀)) r)
    (s : ℝ) (σ : Fin (d + 1) → ℝ) (u : ℝ) :
    Tendsto (fun h : ℝ => cexp (-(I * ((circS r₀ / h : ℝ) : ℂ))) *
      mel C (soloW d) h s (circPt d r₀ + secL d (√h • σ)) (circT r₀ + √h * u)) (𝓝[>] 0)
      (𝓝 (cexp (I * ((s * circS r₀ : ℝ) : ℂ)) *
        matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u))) := by
  obtain ⟨hz, hT, ha⟩ := circPt_closed hd hr
  have k1 := matrix_limit C (pots_solo hB s) hz hT hroot (secL d σ) u
  rw [orbInt_circ hd hr, ha] at k1
  obtain ⟨A, hA, k2⟩ := pkf_sub_pk C (gau0 (d := d) 0) 1
  set g := ‖(gau0 (d := d) 0).toLp 2 (volume : Measure (Pos d))‖
  have hs0 := tendsto_sqrt_zero
  have hh0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : Tendsto (fun h : ℝ => A * h * (A * h + 2 * g)) (𝓝[>] 0) (𝓝 0) := by
    have := (hh0.const_mul A).mul ((hh0.const_mul A).add_const (2 * g))
    simpa using this
  have hσs : Tendsto (fun h : ℝ => ‖√h • σ‖) (𝓝[>] 0) (𝓝 0) := by
    have := (hs0.smul_const σ).norm
    simpa using this
  have hsw : Tendsto (fun h : ℝ => |s| * √h) (𝓝[>] 0) (𝓝 0) := by simpa using hs0.const_mul |s|
  refine (tendsto_iff_of_dist ?_).1 k1
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hsmall
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT H.h₀_pos, hσs.eventually_le_const H.ε₀_pos,
    hsw.eventually_le_const one_pos] with h hh hle hσ hsm
  have hh' : 0 < h := hh
  obtain ⟨-, h4⟩ := H.orbit h hh' hle.2 s (mem_win_of_le hh' hsm)
  obtain ⟨q, p, -, h0, -, hp, -⟩ := h4 _ hσ
  have hp' : ‖(circPt d r₀ + secL d (√h • σ)).2‖ ^ 2 ≤ B + 1 := by rw [← h0]; exact hp
  have k3 := k2 h hh' (hle.2.trans H.h₀_le) _ hp'
  rw [pow_one] at k3
  have e : (fun x => soloW d x + h * (2 * s * soloW d x)) = potS (soloW d) h s := by
    funext x; simp only [potS]; ring
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← mul_neg, ← ofReal_neg, norm_cexp_I, one_mul, ← secL_smul,
    e, norm_sub_rev, mel]
  refine (norm_inner_sub_le (fun u => Op.norm_Ug_apply _ _ _ _ u) _ _).trans ?_
  have hg : ‖pk h (circPt d r₀ + secL d (√h • σ)) (gau0 0)‖ = g :=
    Op.norm_pkt (c := cen h _) (Real.sqrt_pos.2 hh') _
  rw [hg]
  have := norm_nonneg (gau0 (d := d) 0 |>.toLp 2 (volume : Measure (Pos d)))
  gcongr

theorem integral_affine {f : ℝ → ℂ} (T : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ t, f t = (a : ℂ) * ∫ u, f (T + a * u) := by
  rw [Measure.integral_comp_mul_left (fun t => f (T + t)) a, integral_add_left_eq_self,
    abs_of_pos (inv_pos.2 ha), real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ha.ne',
    ofReal_one, one_mul]

/-- The bound of `mel_bound` in the scaled variables. -/
theorem mel_bound_scaled (H : OrbitData C r₀ Bn ε₀ h₀ G) : ∃ A, 0 ≤ A ∧
    ∀ (s : ℝ) (σ : Fin (d + 1) → ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u : ℝ, √h * |u| ≤ ε₀ →
      ‖mel C (soloW d) h s (circPt d r₀ + secL d (√h • σ)) (circT r₀ + √h * u)‖ ≤
        A * (1 + ‖σ‖) ^ 2 * ((1 + |u|) ^ 2)⁻¹ := by
  obtain ⟨A, hA, key⟩ := mel_bound H
  refine ⟨A, hA, fun s σ => ?_⟩
  have hs0 := tendsto_sqrt_zero
  have hσs : Tendsto (fun h : ℝ => ‖√h • σ‖) (𝓝[>] 0) (𝓝 0) := by
    have := (hs0.smul_const σ).norm
    simpa using this
  have hsw : Tendsto (fun h : ℝ => |s| * √h) (𝓝[>] 0) (𝓝 0) := by simpa using hs0.const_mul |s|
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT H.h₀_pos, hσs.eventually_le_const H.ε₀_pos,
    hsw.eventually_le_const one_pos] with h hh hle hσ hsm u hu
  have hq : 0 < √h := Real.sqrt_pos.2 hh
  have e : |circT r₀ + √h * u - circT r₀| = √h * |u| := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hq]
  have := key h hh hle.2 s (mem_win_of_le hh hsm) _ hσ (circT r₀ + √h * u) (by rw [e]; exact hu)
  rwa [e, mul_div_cancel_left₀ _ hq.ne', norm_smul, Real.norm_of_nonneg hq.le,
    mul_div_cancel_left₀ _ hq.ne'] at this

theorem integrable_window : Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
  simpa using (integral_window one_pos 0).1

/-- `matLim` is integrable in `u`. -/
theorem integrable_matLim (hd : 2 ≤ d) (hB : ∀ x, bumpW d x + 1 ≤ B) (hr : IsShape r₁ r₀)
    (H : OrbitData C r₀ Bn ε₀ h₀ G) {r : ℝ → ℂ}
    (hroot : IsRootAlong (fun t => linFlow (soloW d) t (circPt d r₀)) r) (σ : Fin (d + 1) → ℝ) :
    Integrable fun u => matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u) := by
  obtain ⟨A, hA, key⟩ := mel_bound_scaled H
  have hs0 := tendsto_sqrt_zero
  have k1 := fun u => tendsto_mel hd hB hr H hroot 0 σ u
  simp only [zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at k1
  have hm : AEStronglyMeasurable (fun u => matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀))
      (secL d σ, u)) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) (u : ℝ) =>
      cexp (-(I * ((circS r₀ / (1 / ((n : ℝ) + 1)) : ℝ) : ℂ))) *
        mel C (soloW d) (1 / ((n : ℝ) + 1)) 0 (circPt d r₀ + secL d (√(1 / ((n : ℝ) + 1)) • σ))
          (circT r₀ + √(1 / ((n : ℝ) + 1)) * u)) (fun n => ?_)
      (.of_forall fun u => (k1 u).comp h1)
    have h2 := (continuous_mel C H.cbW (h := 1 / ((n : ℝ) + 1)) (by positivity)).comp
      (g := fun q : (ℝ × Phase d) × ℝ => mel C (soloW d) (1 / ((n : ℝ) + 1)) q.1.1 q.1.2 q.2)
      (f := fun u : ℝ => ((0, circPt d r₀ + secL d (√(1 / ((n : ℝ) + 1)) • σ)),
        circT r₀ + √(1 / ((n : ℝ) + 1)) * u)) (by fun_prop)
    exact (continuous_const.mul h2).aestronglyMeasurable
  refine (integrable_window.const_mul (A * (1 + ‖σ‖) ^ 2)).mono' hm (.of_forall fun u => ?_)
  refine le_of_tendsto (k1 u).norm ?_
  have h2 : Tendsto (fun h : ℝ => √h * |u|) (𝓝[>] 0) (𝓝 0) := by simpa using hs0.mul_const |u|
  filter_upwards [key 0 σ, h2.eventually_le_const H.ε₀_pos] with h h3 h4
  rw [norm_mul, ← mul_neg, ← ofReal_neg, norm_cexp_I, one_mul]
  exact h3 u h4

/-- **The time integral**, for fixed `σ`, `s`. -/
theorem tendsto_tel (hd : 2 ≤ d) (hB : ∀ x, bumpW d x + 1 ≤ B) (hr : IsShape r₁ r₀)
    (H : OrbitData C r₀ Bn ε₀ h₀ G) {r : ℝ → ℂ}
    (hroot : IsRootAlong (fun t => linFlow (soloW d) t (circPt d r₀)) r)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, ε₀ ≤ |t - circT r₀| → w t = 0)
    (s : ℝ) (σ : Fin (d + 1) → ℝ) :
    Tendsto (fun h : ℝ => (((√h)⁻¹ : ℝ) : ℂ) * (cexp (-(I * ((circS r₀ / h : ℝ) : ℂ))) *
      tel C (soloW d) w h s (circPt d r₀ + secL d (√h • σ)))) (𝓝[>] 0)
      (𝓝 (w (circT r₀) * (cexp (I * ((s * circS r₀ : ℝ) : ℂ)) *
        ∫ u, matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u)))) := by
  obtain ⟨A, hA, key⟩ := mel_bound_scaled H
  have hs0 := tendsto_sqrt_zero
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (circT r₀) ε₀)
      fun t ht => ?_
    by_contra h
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at h
    exact ht (hw0 t h.le)
  obtain ⟨M, hM⟩ := hwc.exists_bound_of_continuous hw.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have e1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫ u, w (circT r₀ + √h * u) *
      (cexp (-(I * ((circS r₀ / h : ℝ) : ℂ))) *
        mel C (soloW d) h s (circPt d r₀ + secL d (√h • σ)) (circT r₀ + √h * u)) =
      (((√h)⁻¹ : ℝ) : ℂ) * (cexp (-(I * ((circS r₀ / h : ℝ) : ℂ))) *
        tel C (soloW d) w h s (circPt d r₀ + secL d (√h • σ))) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hq : 0 < √h := Real.sqrt_pos.2 hh
    have hq' : (√h : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [tel, integral_affine (f := fun t => w t * mel C (soloW d) h s
      (circPt d r₀ + secL d (√h • σ)) t) (circT r₀) hq, ofReal_inv, mul_left_comm (cexp _),
      inv_mul_cancel_left₀ hq', ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun u => by simp only; ring)
  refine Tendsto.congr' e1 ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => M * (A * (1 + ‖σ‖) ^ 2 * ((1 + |u|) ^ 2)⁻¹)) ?_ ?_
    ((integrable_window.const_mul _).const_mul M) (.of_forall fun u => ?_)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have h2 := (continuous_mel C H.cbW (h := h) hh).comp
      (g := fun q : (ℝ × Phase d) × ℝ => mel C (soloW d) h q.1.1 q.1.2 q.2)
      (f := fun u : ℝ => ((s, circPt d r₀ + secL d (√h • σ)), circT r₀ + √h * u)) (by fun_prop)
    have h3 : Continuous fun u : ℝ => w (circT r₀ + √h * u) := hw.continuous.comp (by fun_prop)
    exact (h3.mul (continuous_const.mul h2)).aestronglyMeasurable
  · filter_upwards [key s σ, self_mem_nhdsWithin] with h h1 hh
    have hq : 0 < √h := Real.sqrt_pos.2 hh
    refine .of_forall fun u => ?_
    rw [norm_mul, norm_mul, ← mul_neg, ← ofReal_neg, norm_cexp_I, one_mul]
    by_cases hu : √h * |u| ≤ ε₀
    · gcongr
      · exact hM _
      · exact h1 u hu
    · rw [hw0 _ (by rw [add_sub_cancel_left, abs_mul, abs_of_pos hq]; exact (not_le.1 hu).le),
        norm_zero, zero_mul]
      positivity
  · have h1 : Tendsto (fun h : ℝ => w (circT r₀ + √h * u)) (𝓝[>] 0) (𝓝 (w (circT r₀))) := by
      have h2 : Tendsto (fun h : ℝ => circT r₀ + √h * u) (𝓝[>] 0) (𝓝 (circT r₀)) := by
        simpa using (hs0.mul_const u).const_add (circT r₀)
      exact (hw.continuous.tendsto _).comp h2
    exact h1.mul (tendsto_mel hd hB hr H hroot s σ u)

/-- `σ` is small and `h` is small: the point of the section belongs to the uniform bounds. -/
theorem eventually_small (H : OrbitData C r₀ Bn ε₀ h₀ G) (σ : Fin (d + 1) → ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ h₀ ∧ ‖√h • σ‖ ≤ ε₀ := by
  have hσs : Tendsto (fun h : ℝ => ‖√h • σ‖) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_sqrt_zero.smul_const σ).norm
    simpa using this
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT H.h₀_pos,
    hσs.eventually_le_const H.ε₀_pos] with h hh hle hσ
  exact ⟨hh, hle.2, hσ⟩

theorem norm_scaled {h : ℝ} (hh : 0 < h) (σ : Fin (d + 1) → ℝ) : ‖√h • σ‖ / √h = ‖σ‖ := by
  have hq : 0 < √h := Real.sqrt_pos.2 hh
  rw [norm_smul, Real.norm_of_nonneg hq.le, mul_div_cancel_left₀ _ hq.ne']

/-- The hypothesis of `amplitude_ne_zero`: the uniform bound passes to the limit. -/
theorem decay_matLim (hd : 2 ≤ d) (hB : ∀ x, bumpW d x + 1 ≤ B) (hr : IsShape r₁ r₀)
    (H : OrbitData C r₀ Bn ε₀ h₀ G) {r : ℝ → ℂ}
    (hroot : IsRootAlong (fun t => linFlow (soloW d) t (circPt d r₀)) r) :
    ∃ A, ∀ σ : Fin (d + 1) → ℝ, Integrable (fun u =>
        matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u)) ∧
      ‖∫ u, matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u)‖ ≤
        A * ((1 + ‖σ‖) ^ (d + 2))⁻¹ := by
  let b : ContDiffBump (circT r₀) := ⟨ε₀ / 2, ε₀, by have := H.ε₀_pos; positivity,
    by have := H.ε₀_pos; linarith⟩
  have hw : ContDiff ℝ ∞ fun t => ((b t : ℝ) : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  have hw0 : ∀ t, ε₀ ≤ |t - circT r₀| → ((b t : ℝ) : ℂ) = 0 := fun t ht => by
    rw [b.zero_of_le_dist (by simpa [Real.dist_eq] using ht), ofReal_zero]
  have hw1 : ((b (circT r₀) : ℝ) : ℂ) = 1 := by
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), ofReal_one]
  obtain ⟨A, hA, key⟩ := tel_bound H hw hw0
  refine ⟨A, fun σ => ⟨integrable_matLim hd hB hr H hroot σ, ?_⟩⟩
  have k1 := tendsto_tel hd hB hr H hroot hw hw0 0 σ
  rw [hw1, one_mul, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at k1
  refine le_of_tendsto k1.norm ?_
  filter_upwards [eventually_small H σ] with h ⟨hh, hle, hσ⟩
  have hq : 0 < √h := Real.sqrt_pos.2 hh
  have k2 := key h hh hle 0 (mem_win_of_le hh (by simp)) _ hσ
  rw [norm_scaled hh] at k2
  rw [norm_mul, norm_mul, ← mul_neg, ← ofReal_neg, norm_cexp_I, one_mul, norm_real,
    Real.norm_of_nonneg (inv_pos.2 hq).le, inv_mul_le_iff₀ hq]
  calc _ ≤ _ := k2
    _ = _ := by ring

/-- The uniform bound after the integration over `s`. -/
theorem avgR_bound (H : OrbitData C r₀ Bn ε₀ h₀ G) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ t, ε₀ ≤ |t - circT r₀| → w t = 0) {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ σ : Fin (d + 1) → ℝ, ‖σ‖ ≤ ε₀ →
      ‖avgR C (soloW d) κ (circS r₀) w h (circPt d r₀ + secL d σ)‖ ≤
        A * √h * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹ := by
  obtain ⟨A, hA, key⟩ := tel_bound H hw hw0
  refine ⟨A, hA, fun h hh hle σ hσ => ?_⟩
  rw [avgR_eq]
  set E := A * √h * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹
  have hE : 0 ≤ E := by positivity
  have h1 : ∀ᵐ s ∂volume.restrict (win h), ‖(κ s : ℂ) * cexp (-(I * circS r₀ * s)) *
      tel C (soloW d) w h s (circPt d r₀ + secL d σ)‖ ≤ κ s * E := by
    refine (ae_restrict_iff' (measurableSet_win h)).2 (.of_forall fun s hs => ?_)
    have e : cexp (-(I * circS r₀ * s)) = cexp (I * ((-(circS r₀ * s) : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [norm_mul, norm_mul, e, norm_cexp_I, mul_one, norm_real, Real.norm_of_nonneg (hκ.nonneg s)]
    exact mul_le_mul_of_nonneg_left (key h hh hle s hs σ hσ) (hκ.nonneg s)
  refine (norm_integral_le_of_norm_le (hκ.integrable.mul_const E).integrableOn h1).trans ?_
  refine (setIntegral_le_integral (hκ.integrable.mul_const E)
    (.of_forall fun s => mul_nonneg (hκ.nonneg s) hE)).trans (le_of_eq ?_)
  rw [integral_mul_const, hκ.mass, one_mul]

/-- The integral over `s` of the limits. -/
theorem tendsto_avgR (hd : 2 ≤ d) (hB : ∀ x, bumpW d x + 1 ≤ B) (hr : IsShape r₁ r₀)
    (H : OrbitData C r₀ Bn ε₀ h₀ G) {r : ℝ → ℂ}
    (hroot : IsRootAlong (fun t => linFlow (soloW d) t (circPt d r₀)) r)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, ε₀ ≤ |t - circT r₀| → w t = 0)
    (hwc : HasCompactSupport w) {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (σ : Fin (d + 1) → ℝ) :
    Tendsto (fun h : ℝ => (((√h)⁻¹ : ℝ) : ℂ) * (cexp (-(I * ((circS r₀ / h : ℝ) : ℂ))) *
      avgR C (soloW d) κ (circS r₀) w h (circPt d r₀ + secL d (√h • σ)))) (𝓝[>] 0)
      (𝓝 (w (circT r₀) *
        ∫ u, matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u))) := by
  set S := circS r₀
  set M := ∫ u, matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u)
  obtain ⟨A, hA, key⟩ := tel_bound H hw hw0
  have e1 : ∀ h : ℝ, ∫ s, (win h).indicator (fun s => (κ s : ℂ) * cexp (-(I * S * s)) *
      ((((√h)⁻¹ : ℝ) : ℂ) * (cexp (-(I * ((S / h : ℝ) : ℂ))) *
        tel C (soloW d) w h s (circPt d r₀ + secL d (√h • σ))))) s =
      (((√h)⁻¹ : ℝ) : ℂ) * (cexp (-(I * ((S / h : ℝ) : ℂ))) *
        avgR C (soloW d) κ S w h (circPt d r₀ + secL d (√h • σ))) := fun h => by
    rw [integral_indicator (measurableSet_win h), avgR_eq, ← integral_const_mul,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s => by simp only; ring)
  have e2 : w (circT r₀) * M = ∫ s, (κ s : ℂ) * cexp (-(I * S * s)) *
      (w (circT r₀) * (cexp (I * ((s * S : ℝ) : ℂ)) * M)) := by
    have e3 : ∀ s : ℝ, (κ s : ℂ) * cexp (-(I * S * s)) * (w (circT r₀) *
        (cexp (I * ((s * S : ℝ) : ℂ)) * M)) = (κ s : ℂ) * (w (circT r₀) * M) := fun s => by
      have e4 : cexp (-(I * S * s)) * cexp (I * ((s * S : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
      linear_combination (κ s : ℂ) * (w (circT r₀) * M) * e4
    simp only [e3]
    rw [integral_mul_const, integral_complex_ofReal, hκ.mass, ofReal_one, one_mul]
  rw [e2]
  refine Tendsto.congr e1 ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => κ s * (A * ((1 + ‖σ‖) ^ (d + 2))⁻¹)) ?_ ?_ (hκ.integrable.mul_const _)
    (.of_forall fun s => ?_)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have h1 : Continuous fun s : ℝ => tel C (soloW d) w h s (circPt d r₀ + secL d (√h • σ)) :=
      (continuous_tel C H.cbW hw.continuous hwc (h := h) hh).comp
        (g := fun q : ℝ × Phase d => tel C (soloW d) w h q.1 q.2)
        (f := fun s : ℝ => (s, circPt d r₀ + secL d (√h • σ))) (by fun_prop)
    have h2 := hκ.continuous
    have h3 : Continuous fun s : ℝ => (κ s : ℂ) * cexp (-(I * S * s)) *
      ((((√h)⁻¹ : ℝ) : ℂ) * (cexp (-(I * ((S / h : ℝ) : ℂ))) *
        tel C (soloW d) w h s (circPt d r₀ + secL d (√h • σ)))) := by fun_prop
    exact h3.aestronglyMeasurable.indicator (measurableSet_win h)
  · filter_upwards [eventually_small H σ] with h ⟨hh, hle, hσ⟩
    have hq : 0 < √h := Real.sqrt_pos.2 hh
    refine .of_forall fun s => ?_
    by_cases hs : s ∈ win h
    · have k2 := key h hh hle s hs _ hσ
      rw [norm_scaled hh] at k2
      have e : cexp (-(I * S * s)) = cexp (I * ((-(S * s) : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [indicator_of_mem hs, norm_mul, norm_mul, e, norm_cexp_I, mul_one, norm_real,
        Real.norm_of_nonneg (hκ.nonneg s), norm_mul, norm_mul, ← mul_neg, ← ofReal_neg,
        norm_cexp_I, one_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 hq).le]
      refine mul_le_mul_of_nonneg_left ?_ (hκ.nonneg s)
      rw [inv_mul_le_iff₀ hq]
      exact k2.trans_eq (by ring)
    · rw [indicator_of_notMem hs, norm_zero]
      exact mul_nonneg (hκ.nonneg s) (by positivity)
  · refine Tendsto.congr' ?_ ((tendsto_tel hd hB hr H hroot hw hw0 s σ).const_mul
      ((κ s : ℂ) * cexp (-(I * S * s))))
    have hsw : Tendsto (fun h : ℝ => |s| * √h) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sqrt_zero.const_mul |s|
    filter_upwards [self_mem_nhdsWithin, hsw.eventually_le_const one_pos] with h hh hsm
    rw [indicator_of_mem (mem_win_of_le hh hsm)]

theorem integrable_section (d : ℕ) :
    Integrable fun σ : Fin (d + 1) → ℝ => ((1 + ‖σ‖) ^ (d + 2))⁻¹ := by
  have := integrable_one_add_norm (E := Fin (d + 1) → ℝ) (μ := volume) (r := ((d + 2 : ℕ) : ℝ)) (by
    rw [Module.finrank_fin_fun]; push_cast; linarith)
  refine this.congr (.of_forall fun u => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- **The integral over the section.** -/
theorem tendsto_section (hd : 2 ≤ d) (hB : ∀ x, bumpW d x + 1 ≤ B) (hr : IsShape r₁ r₀)
    (H : OrbitData C r₀ Bn ε₀ h₀ G) {r : ℝ → ℂ}
    (hroot : IsRootAlong (fun t => linFlow (soloW d) t (circPt d r₀)) r)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, ε₀ ≤ |t - circT r₀| → w t = 0)
    (hwc : HasCompactSupport w) {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ ε₀) :
    Tendsto (fun h : ℝ => ((h ^ (-((d : ℝ) + 2) / 2) : ℝ) : ℂ) *
      cexp (-(I * ((circS r₀ / h : ℝ) : ℂ))) *
        ∫ σ in {σ : Fin (d + 1) → ℝ | ‖σ‖ < ε}, ((√r₀ + σ 0 : ℝ) : ℂ) *
          avgR C (soloW d) κ (circS r₀) w h (circPt d r₀ + secL d σ)) (𝓝[>] 0)
      (𝓝 (w (circT r₀) * (√r₀ * ∫ σ : Fin (d + 1) → ℝ, ∫ u,
        matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u)))) := by
  set S := circS r₀
  obtain ⟨A, hA, key⟩ := avgR_bound H hw hw0 hκ
  have hm : MeasurableSet {σ : Fin (d + 1) → ℝ | ‖σ‖ < ε} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  set F : ℝ → (Fin (d + 1) → ℝ) → ℂ := fun h => {σ : Fin (d + 1) → ℝ | ‖σ‖ < ε}.indicator
    fun σ => ((√r₀ + σ 0 : ℝ) : ℂ) * avgR C (soloW d) κ S w h (circPt d r₀ + secL d σ) with hF
  have e1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫ σ, (((√h)⁻¹ : ℝ) : ℂ) *
      (cexp (-(I * ((S / h : ℝ) : ℂ))) * F h (√h • σ)) =
      ((h ^ (-((d : ℝ) + 2) / 2) : ℝ) : ℂ) * cexp (-(I * ((S / h : ℝ) : ℂ))) *
        ∫ σ in {σ : Fin (d + 1) → ℝ | ‖σ‖ < ε}, ((√r₀ + σ 0 : ℝ) : ℂ) *
          avgR C (soloW d) κ S w h (circPt d r₀ + secL d σ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hq : 0 < √h := Real.sqrt_pos.2 hh
    have hh' : 0 < h := hh
    have e2 : h ^ (-((d : ℝ) + 2) / 2) = (√h)⁻¹ * (√h ^ (d + 1))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh'.le, ← Real.rpow_neg hh'.le,
        ← Real.rpow_neg hh'.le, ← Real.rpow_add hh']
      congr 1; push_cast; ring
    have e3 : ∫ σ in {σ : Fin (d + 1) → ℝ | ‖σ‖ < ε}, ((√r₀ + σ 0 : ℝ) : ℂ) *
        avgR C (soloW d) κ S w h (circPt d r₀ + secL d σ) = ∫ σ, F h σ :=
      (integral_indicator hm).symm
    rw [integral_const_mul, integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _
      (hR := hq.le), Module.finrank_fin_fun, e3, e2, real_smul]
    push_cast; ring
  refine Tendsto.congr' e1 ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun σ => (√r₀ + ε) * A * ((1 + ‖σ‖) ^ (d + 2))⁻¹) ?_ ?_ ((integrable_section d).const_mul _)
    (.of_forall fun σ => ?_)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have h1 : Continuous fun z : Phase d => avgR C (soloW d) κ S w h z :=
      continuous_avgR C H.cbW hκ.continuous S hw.continuous hwc hh
    have h2 : Continuous fun σ : Fin (d + 1) → ℝ => ((√r₀ + σ 0 : ℝ) : ℂ) *
        avgR C (soloW d) κ S w h (circPt d r₀ + secL d σ) :=
      Continuous.mul (by fun_prop) (h1.comp (continuous_const.add (continuous_secL d)))
    have h3 : Measurable (F h) := h2.measurable.indicator hm
    exact ((h3.comp (measurable_const_smul (√h))).const_mul _).const_mul _ |>.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT H.h₀_pos] with h hh
    have hq : 0 < √h := Real.sqrt_pos.2 hh.1
    refine .of_forall fun σ => ?_
    rw [norm_mul, norm_mul, ← mul_neg, ← ofReal_neg, norm_cexp_I, one_mul, norm_real,
      Real.norm_of_nonneg (inv_pos.2 hq).le]
    by_cases hσ : ‖√h • σ‖ < ε
    · have k2 := key h hh.1 hh.2 (√h • σ) (hσ.le.trans hε')
      rw [norm_scaled hh.1] at k2
      have h4 : ‖((√r₀ + (√h • σ) 0 : ℝ) : ℂ)‖ ≤ √r₀ + ε := by
        rw [norm_real]
        refine (norm_add_le _ _).trans ?_
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
        exact (norm_le_pi_norm (√h • σ) 0).trans hσ.le
      rw [hF]
      simp only
      rw [indicator_of_mem (by exact hσ), norm_mul, inv_mul_le_iff₀ hq]
      calc _ ≤ (√r₀ + ε) * (A * √h * ((1 + ‖σ‖) ^ (d + 2))⁻¹) := by gcongr
        _ = _ := by ring
    · rw [hF]
      simp only
      rw [indicator_of_notMem (by exact hσ), norm_zero, mul_zero]
      positivity
  · have h1 : Tendsto (fun h : ℝ => ((√r₀ + (√h • σ) 0 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (√r₀ : ℂ)) := by
      have h2 : Tendsto (fun h : ℝ => √r₀ + (√h • σ) 0) (𝓝[>] 0) (𝓝 (√r₀)) := by
        simpa using (tendsto_sqrt_zero.mul_const (σ 0)).const_add √r₀
      exact (continuous_ofReal.tendsto _).comp h2
    have h3 := h1.mul (tendsto_avgR hd hB hr H hroot hw hw0 hwc hκ σ)
    have hσs : Tendsto (fun h : ℝ => ‖√h • σ‖) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_sqrt_zero.smul_const σ).norm
      simpa using this
    rw [mul_left_comm] at h3
    refine Tendsto.congr' ?_ h3
    filter_upwards [hσs.eventually_lt_const hε] with h hσ
    rw [hF]
    simp only
    rw [indicator_of_mem (by exact hσ)]
    ring

end Limit

end R11

variable {d : ℕ}

/-- T8b.  **The near part.**  `a = 4π 6^{d-2} √r₀ ∫∫ matLim`, not zero by T5. -/
theorem near_part_limit (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B)
    (hrad : IsRad C) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) :
    ∃ (a : ℂ) (ε : ℝ), a ≠ 0 ∧ 0 < ε ∧ ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w →
      (∀ t, ε ≤ |t - circT r₀| → w t = 0) → ∀ κ δ, IsKernel κ δ →
        Tendsto (fun h : ℝ => ((h ^ (-((d : ℝ) + 2) / 2) : ℝ) : ℂ) *
          cexp (-(I * ((circS r₀ / h : ℝ) : ℂ))) *
            ∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) ∩ circTube d r₀ ε,
              avgR C (bumpW d) κ (circS r₀) w h z) (𝓝[>] 0)
          (𝓝 (w (circT r₀) * a)) := by
  obtain ⟨Bn, ε₀, h₀, G, H⟩ := R11.orbit_data hd hB C hr
  obtain ⟨ε₁, hε₁, hred⟩ := near_reduction hd hB C hrad hr
  have hWP := isPotential_solo d
  obtain ⟨hz, hT, -⟩ := circPt_closed hd hr
  have hroot := Dyn.isRootAlong_linFlow hWP (circPt d r₀)
  set r := Dyn.pathRoot (Dyn.orbPath (soloW d) (circPt d r₀)) (Dyn.orbVel (soloW d) (circPt d r₀)) 0
  have hamp := amplitude_ne_zero hWP hz hT hroot (R11.decay_matLim hd hB hr H hroot)
  set amp := ∫ σ : Fin (d + 1) → ℝ, ∫ u,
    matLim (soloW d) (circPt d r₀) (circT r₀) (r (circT r₀)) (secL d σ, u)
  set K₀ : ℝ := 2 * (2 * Real.pi) * 6 ^ (d - 2)
  have hK : 0 < K₀ := by have := Real.pi_pos; positivity
  have hr₀ : 0 < √r₀ := Real.sqrt_pos.2 (hr.pos.trans hr.lt)
  refine ⟨K₀ * (√r₀ * amp), min ε₀ ε₁, mul_ne_zero (by exact_mod_cast hK.ne')
    (mul_ne_zero (by exact_mod_cast hr₀.ne') hamp), lt_min H.ε₀_pos hε₁, fun w hw hw0 κ δ hκ => ?_⟩
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min H.ε₀_pos hε₁
  have hw0' : ∀ t, ε₀ ≤ |t - circT r₀| → w t = 0 := fun t ht => hw0 t ((min_le_left _ _).trans ht)
  have hw1 : ∀ t, ε₁ ≤ |t - circT r₀| → w t = 0 := fun t ht => hw0 t ((min_le_right _ _).trans ht)
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (circT r₀) ε)
      fun t ht => ?_
    by_contra h
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at h
    exact ht (hw0 t h.le)
  obtain ⟨A, hA, k1⟩ := hred ε hε (min_le_right _ _) w hw hw1 κ δ hκ (d + 3)
  have k2 := (R11.tendsto_section hd hB hr H hroot hw hw0' hwc hκ hε (min_le_left _ _)).const_mul
    (K₀ : ℂ)
  rw [mul_left_comm] at k2
  have k3 : Tendsto (fun h : ℝ => A * h ^ ((d : ℝ) / 2 + 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => h ^ ((d : ℝ) / 2 + 2)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (Real.continuousAt_rpow_const 0 ((d : ℝ) / 2 + 2) (Or.inr (by positivity))).tendsto
      rw [Real.zero_rpow (by positivity)] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    simpa using h1.const_mul A
  refine (tendsto_iff_of_dist ?_).1 k2
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ k3
  filter_upwards [Ioc_mem_nhdsGT one_pos] with h hh
  have k4 := k1 h hh.1 hh.2
  rw [norm_sub_rev] at k4
  have hp : 0 < h ^ (-((d : ℝ) + 2) / 2) := Real.rpow_pos_of_pos hh.1 _
  rw [dist_eq_norm, mul_left_comm, ← mul_sub, norm_mul, norm_mul, ← mul_neg, ← ofReal_neg,
    R11.norm_cexp_I, mul_one, norm_real, Real.norm_of_nonneg hp.le]
  calc _ ≤ h ^ (-((d : ℝ) + 2) / 2) * (A * h ^ (d + 3)) := by gcongr
    _ = A * (h ^ (-((d : ℝ) + 2) / 2) * h ^ ((d + 3 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]; ring
    _ = _ := by
      rw [← Real.rpow_add hh.1]; congr 2; push_cast; ring

end NextOrder.Fourth.Rods
