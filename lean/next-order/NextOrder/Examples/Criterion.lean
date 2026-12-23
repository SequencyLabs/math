module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Stub.D1
public import NextOrder.Stub.D6
public import NextOrder.Stub.K1
public import NextOrder.Stub.X1
public import NextOrder.Stub.X2
public import NextOrder.Stub.X3

/-!
# The criterion: Theorem 9.1 (node X14)

Let `ActRaj g W` be `∫_𝒵 ω² e^{iξS} dσ → 0` (`ξ → ∞`).

* (a) `mh_tendsto_of_actRaj`: `ActRaj` implies `m_h → 0`.  For a fixed trial function `V` the
  Fourier series of `𝖡₂` and densities of Rajchman measures (`raj_L1_mul`) give
  `∫_𝒵 ω² 𝖡₂(α_h - V̄/ω) → 0` (`tendsto_integral_bern2`).  So `limsup J_h(V) ≤ 0`.  The finite net
  of Lemma 4.5 makes this uniform in the maximiser.
* (b) `actRaj_of_mh_le`: if the actions are bounded from below and `limsup m_h ≤ 0`, then `ActRaj`.
  Let `φ > 0` be a trial function (`exists_pos_trial`).  Then
  `(2π)^{-d} ∫_𝒵 ω² 𝖡₂(α_h - tφ̄/ω) = 2J_h(tφ) + t² ∫ n₀φ² ≤ 2m_h + t² ∫ n₀φ²`, and `gap_all`,
  `rajchman_of_gap` apply.
* (c) `actionGap_periodic`: in the periodic case the actions are bounded from below, because the
  potential and the periods are.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Ex

variable {d : ℕ} {g : Geom} {W V : Pos d → ℝ}

/-! ### (a), a fixed trial function -/

section Abstract

variable {Om : Type*} [MeasurableSpace Om] {κ : Measure Om} {w S θ : Om → ℝ}

/-- Bounded densities, with a weight `w ≥ 0` instead of a finite measure. -/
theorem tendsto_weight_osc (hw : Integrable w κ) (hw0 : ∀ z, 0 ≤ w z) (hS : AEMeasurable S κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, (w z : ℂ) * cexp (I * ξ * S z) ∂κ) atTop (𝓝 0)) {b : Om → ℂ}
    (hb : AEStronglyMeasurable b κ) (hb1 : ∀ z, ‖b z‖ ≤ 1) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun ξ : ℝ => ∫ z, (w z : ℂ) * (b z * cexp (I * (c * ξ) * S z)) ∂κ) atTop (𝓝 0) := by
  set l : Measure Om := κ.withDensity fun z => ENNReal.ofReal (w z) with hl
  have hac : l ≪ κ := withDensity_absolutelyContinuous _ _
  have hfin : IsFiniteMeasure l := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hw (.of_forall hw0)]
    exact ENNReal.ofReal_ne_top
  have key : ∀ f : Om → ℂ, ∫ z, f z ∂l = ∫ z, (w z : ℂ) * f z ∂κ := fun f => by
    rw [hl, integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hw0 z), Complex.real_smul]
  simp only [← key] at h ⊢
  exact raj_L1_mul l (hS.mono_ac hac) h
    ((integrable_const (1 : ℝ)).mono' (hb.mono_ac hac) (.of_forall hb1)) hc

/-- If `∫ w e^{iξS} → 0`, then `∫ w 𝖡₂(-ξS/(2π) + θ) → 0`, for every measurable `θ`. -/
theorem tendsto_integral_bern2 (hw : Integrable w κ) (hw0 : ∀ z, 0 ≤ w z) (hS : AEMeasurable S κ)
    (hθ : AEMeasurable θ κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, (w z : ℂ) * cexp (I * ξ * S z) ∂κ) atTop (𝓝 0)) :
    Tendsto (fun ξ : ℝ => ∫ z, w z * bern2 (-(ξ * S z) / (2 * Real.pi) + θ z) ∂κ) atTop (𝓝 0) := by
  set c : ℤ → ℝ := fun k => 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; positivity
  set b : ℤ → Om → ℂ := fun k z => cexp (((2 * Real.pi * k * θ z : ℝ) : ℂ) * I) with hb
  have hbm : ∀ k, AEStronglyMeasurable (b k) κ := fun k => by
    have h1 : AEMeasurable (fun z => 2 * Real.pi * k * θ z) κ := hθ.const_mul _
    exact (Complex.measurable_exp.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable h1).mul_const I)).aestronglyMeasurable
  have hb1 : ∀ k z, ‖b k z‖ ≤ 1 := fun k z => (norm_exp_ofReal_mul_I _).le
  -- the terms of the series
  set F : ℝ → ℤ → Om → ℂ := fun ξ k z =>
    (c k : ℂ) * ((w z : ℂ) * (b k z * cexp (I * (((-k : ℤ) : ℝ) * ξ) * S z))) with hF
  have hF0 : ∀ ξ k z, ‖F ξ k z‖ = c k * w z := fun ξ k z => by
    have h1 : (I * (((-k : ℤ) : ℝ) * ξ) * S z : ℂ) = I * (((-k : ℤ) : ℝ) * ξ : ℝ) * S z := by
      push_cast; ring
    simp only [hF, hb, norm_mul, h1, norm_osc, norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 k), abs_of_nonneg (hw0 z)]
  have hFi : ∀ ξ k, Integrable (F ξ k) κ := fun ξ k => by
    refine (hw.const_mul (c k)).mono' ?_ (.of_forall fun z => (hF0 ξ k z).le)
    have h1 := aestronglyMeasurable_osc hS (((-k : ℤ) : ℝ) * ξ)
    push_cast at h1 ⊢
    exact ((hw.ofReal.aestronglyMeasurable.mul ((hbm k).mul (by simpa using h1))).const_mul _)
  have hsum : Summable fun k => c k * ∫ z, w z ∂κ := summable_bern2_coeff.mul_right _
  have hser : ∀ ξ z, HasSum (fun k => F ξ k z)
      ((w z * bern2 (-(ξ * S z) / (2 * Real.pi) + θ z) : ℝ) : ℂ) := fun ξ z => by
    have h1 := (hasSum_bern2 (-(ξ * S z) / (2 * Real.pi) + θ z)).mul_left (w z : ℂ)
    rw [Complex.ofReal_mul]
    convert h1 using 2 with k
    simp only [hF, hb, hc]
    rw [← Complex.exp_add]
    have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h3 : ((2 * Real.pi * k * θ z : ℝ) : ℂ) * I + I * (((-k : ℤ) : ℝ) * ξ) * S z =
        2 * Real.pi * I * k * ((-(ξ * S z) / (2 * Real.pi) + θ z : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [h3]
    push_cast; ring
  have hint : ∀ ξ, ((∫ z, w z * bern2 (-(ξ * S z) / (2 * Real.pi) + θ z) ∂κ : ℝ) : ℂ) =
      ∑' k, ∫ z, F ξ k z ∂κ := fun ξ => by
    rw [← integral_complex_ofReal]
    have h1 : Summable fun k => ∫ z, ‖F ξ k z‖ ∂κ := by
      simpa only [hF0, integral_const_mul] using hsum
    rw [(hasSum_integral_of_summable_integral_norm (hFi ξ) h1).tsum_eq]
    exact integral_congr_ae (.of_forall fun z => (hser ξ z).tsum_eq.symm)
  have hlim : Tendsto (fun ξ : ℝ => ∑' k, ∫ z, F ξ k z ∂κ) atTop (𝓝 (∑' _ : ℤ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) (.of_forall fun ξ k => ?_)
    · simp only [hF, integral_const_mul]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [hc]
      · have h1 := tendsto_weight_osc hw hw0 hS h (hbm k) (hb1 k) (c := ((-k : ℤ) : ℝ))
          (by simpa using hk)
        simpa using h1.const_mul (c k : ℂ)
    · refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [hF0, integral_const_mul]
  rw [tsum_zero] at hlim
  simp only [← hint] at hlim
  have h1 := (Complex.continuous_re.tendsto _).comp hlim
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using h1

end Abstract

/-- For a fixed trial function `V`: `limsup J_h(V) ≤ -½ ∫ n₀V²`, with a limit. -/
theorem tendsto_functionalJ (hd : 2 ≤ d) (hW : Adm g W) (h : ActRaj g W) (hV : IsTrial g W V) :
    Tendsto (fun h => functionalJ g W h V) (𝓝[>] 0) (𝓝 (-quadTerm g W V / 2)) := by
  have hd0 : 0 < d := by omega
  have hP := hW.toIsPotential
  have hS := Dyn.setting_of_adm hd hW
  have hω := Dyn.aemeasurable_frequency (g := g) hP
  have hμ : AEMeasurable (fun z => (signExp W z : ℝ)) (Dyn.orbMeas g W) :=
    (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp_aemeasurable
      (Dyn.aemeasurable_signExp_liouville hd0 hP g)
  have hθ : AEMeasurable (fun z => (signExp W z : ℝ) / 2 - orbitMean W V z / frequency W z)
      (Dyn.orbMeas g W) := (hμ.div_const 2).sub
    ((Dyn.memLp_orbitMean hd0 hS hV).aestronglyMeasurable.aemeasurable.div hω)
  have h1 := tendsto_integral_bern2 (Dyn.integrable_sq (Dyn.memLp_frequency hS))
    (fun z => sq_nonneg _) (Dyn.aemeasurable_action hP) hθ (by simpa [ActRaj] using h)
  have h2 := ((h1.comp tendsto_inv_nhdsGT_zero).const_mul (cPi d)).const_add (-quadTerm g W V)
  have h3 := h2.const_mul (1 / 2)
  rw [mul_zero, add_zero] at h3
  refine (h3.congr fun η => ?_).trans_eq (by congr 1; ring)
  rw [Dyn.functionalJ_eq]
  congr 3
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Dyn.phaseTerm, phase]
  congr 2
  ring

/-- X14 (a), Theorem 9.1(a). -/
theorem mh_tendsto_of_actRaj (hd : 2 ≤ d) (hW : Adm g W) (h : ActRaj g W) :
    Tendsto (mh g W) (𝓝[>] 0) (𝓝 0) := by
  have hS := Dyn.setting_of_adm hd hW
  have hA := Dyn.orbitWeight_nonneg g W
  have hq0 : quadTerm g W 0 = 0 := by simp [quadTerm]
  rw [Metric.tendsto_nhds]
  intro e he
  -- the net
  set A := orbitWeight g W
  set C := 1 / 2 * (√(A / 2 + 2) + √(A / 4) + √A) with hC
  have hC0 : 0 ≤ C := by positivity
  set ε := min 1 (e / (4 * (C + 1))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : C * ε ≤ e / 4 := by
    have h1 : ε ≤ e / (4 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨κ, hκ⟩ := Op.exists_kernel
  obtain ⟨N, hN, hnet⟩ := Dyn.finite_net hd hW hκ.mollifier hε0
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ V ∈ N, functionalJ g W η V < e / 4 := by
    refine (Finset.eventually_all N).2 fun V hV => ?_
    refine (tendsto_functionalJ hd hW h (hN V hV).1).eventually_lt_const ?_
    have := Dyn.quadTerm_nonneg_of_adm hd hW V
    linarith
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), -e < functionalJ g W η 0 := by
    refine (tendsto_functionalJ hd hW h (Dyn.isTrial_zero g W)).eventually_const_lt ?_
    rw [hq0]; linarith
  filter_upwards [h1, h2, self_mem_nhdsWithin] with η h1 h2 hη
  obtain ⟨V, hV, hmax⟩ := Dyn.exists_max_functionalJ hd hW η
  have e1 : mh g W η = functionalJ g W η V :=
    ((Dyn.isGreatest_mh hd hW η).2 ⟨V, hV, rfl⟩).antisymm' <| by
      obtain ⟨V', hV', h3⟩ := (Dyn.isGreatest_mh hd hW η).1
      rw [← h3]; exact hmax V' hV'
  have h3 := hmax 0 (Dyn.isTrial_zero g W)
  rw [Real.dist_eq, sub_zero, abs_lt, e1]
  refine ⟨h2.trans_le h3, ?_⟩
  -- the maximiser is bounded, and close to an element of the net
  have h4 := Dyn.functionalJ_bounds hd hW hV η
  have h5 : quadTerm g W V ≤ A / 4 := by linarith [h4.1, h4.2]
  obtain ⟨V', hV', h6⟩ := (hnet η hη).1 V hV hmax
  have tV' := (hN V' hV').1
  have h7 := Dyn.quadTerm_le_two hd hW hV tV'
  have h8 : quadTerm g W V' ≤ A / 2 + 2 := by
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    linarith
  have h9 := (abs_sub_comm _ _).trans_le (Dyn.functionalJ_lipschitz hd hW tV' hV η)
  have h10 : √(quadTerm g W (V' - V)) ≤ ε := Real.sqrt_le_iff.2 ⟨hε0.le, h6⟩
  have h11 : 1 / 2 * (√(quadTerm g W V') + √(quadTerm g W V) + √(orbitWeight g W)) *
      √(quadTerm g W (V' - V)) ≤ C * ε := by
    rw [hC]; gcongr
  have h12 := (le_abs_self _).trans (h9.trans h11)
  have h13 := h1 V' hV'
  linarith

/-! ### (b) -/

/-- There is a positive trial function with positive means over almost all closed orbits. -/
theorem exists_pos_trial (hd : 2 ≤ d) (hW : Adm g W) : ∃ φ : Pos d → ℝ, IsTrial g W φ ∧
    ∀ᵐ z ∂Dyn.orbMeas g W, 0 < orbitMean W φ z := by
  have hd0 : 0 < d := by omega
  have hP := hW.toIsPotential
  have hS := Dyn.setting_of_adm hd hW
  have hsf : SigmaFinite (Dyn.trialMeas g W) := by
    unfold Dyn.trialMeas
    exact SigmaFinite.withDensity_ofReal _
  obtain ⟨f, hf0, hfm, hf1⟩ := exists_pos_lintegral_lt_of_sigmaFinite (Dyn.trialMeas g W)
    (ε := 1) one_ne_zero
  set v : Pos d → ℝ := fun x => √(f x) with hv
  have hvm : Measurable v := (measurable_coe_nnreal_real.comp hfm).sqrt
  have hv0 : ∀ x, 0 < v x := fun x => Real.sqrt_pos.2 (hf0 x)
  have hv2 : MemLp v 2 (Dyn.trialMeas g W) := by
    refine (memLp_two_iff_integrable_sq hvm.aestronglyMeasurable).2
      ⟨(hvm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun t => sq_nonneg _)]
    have e1 : ∀ x, ENNReal.ofReal (v x ^ 2) = f x := fun x => by
      rw [hv, Real.sq_sqrt (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    simp only [e1]
    exact hf1.trans ENNReal.one_lt_top
  have hφ := (Dyn.isTrial_red hd0 hS hv2).1
  refine ⟨_, hφ, ?_⟩
  filter_upwards [Dyn.ae_orbMeas hP (Dyn.ae_memLp_orbit hd0 hS hφ), Dyn.ae_mem_closedPts hP]
    with z h1 hz
  have h2 := (Dyn.period_spec hP hz).1
  refine mul_pos (inv_pos.2 h2) (intervalIntegral.intervalIntegral_pos_of_pos ?_
    (fun t => hv0 _) h2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2.le]
  exact h1.integrable (by norm_num)

/-- X14 (b), Theorem 9.1(b), with X04, X05, X06. -/
theorem actRaj_of_mh_le (hd : 2 ≤ d) (hW : Adm g W) (hS : ActionGap g W)
    (h : ∀ η, 0 < η → ∀ᶠ h in 𝓝[>] (0 : ℝ), mh g W h ≤ η) : ActRaj g W := by
  have hd0 : 0 < d := by omega
  have hP := hW.toIsPotential
  have hSet := Dyn.setting_of_adm hd hW
  have hc := Dyn.cPi_pos d
  obtain ⟨φ, hφ, hφ0⟩ := exists_pos_trial hd hW
  obtain ⟨s₀, hs₀, hgap⟩ := hS
  -- measurable versions of the data
  have mω := Dyn.aemeasurable_frequency (g := g) hP
  have mS := Dyn.aemeasurable_action (g := g) hP
  have mμ := Dyn.aemeasurable_signExp_liouville hd0 hP g
  have hψ2 := Dyn.memLp_orbitMean hd0 hSet hφ
  have mψ := hψ2.aestronglyMeasurable.aemeasurable
  set om := mω.mk _ with hom
  set S := mS.mk _ with hSdef
  set ψ := mψ.mk _ with hψdef
  set mu : Phase d → ℝ := fun z => if mμ.mk _ z = 1 then 1 else 0 with hmu
  have eω : frequency W =ᵐ[Dyn.orbMeas g W] om := mω.ae_eq_mk
  have eS : action W =ᵐ[Dyn.orbMeas g W] S := mS.ae_eq_mk
  have eψ : orbitMean W φ =ᵐ[Dyn.orbMeas g W] ψ := mψ.ae_eq_mk
  have eμ : ∀ᵐ z ∂Dyn.orbMeas g W, (signExp W z : ℝ) = mu z := by
    filter_upwards [mμ.ae_eq_mk] with z hz
    simp only [hmu, ← hz]
    unfold signExp
    split_ifs <;> simp_all
  have hdata : PhaseData (Dyn.orbMeas g W) om S mu s₀ := {
    om_meas := mω.measurable_mk
    om_pos := by
      filter_upwards [eω, Dyn.ae_mem_closedPts hP] with z hz hzc
      rw [← hz]; exact Dyn.frequency_pos hP hzc
    om_sq := (Dyn.integrable_sq (Dyn.memLp_frequency hSet)).congr
      (eω.mono fun z hz => by simp only [hz])
    S_meas := mS.measurable_mk
    s₀_pos := hs₀
    S_ge := by
      filter_upwards [eS, Dyn.ae_orbMeas hP hgap] with z hz hzc
      rw [← hz]; exact hzc
    mu_meas := Measurable.ite (mμ.measurable_mk (measurableSet_singleton 1)) measurable_const
      measurable_const
    mu_val := fun z => by simp only [hmu]; split_ifs <;> simp }
  have hψ : MemLp ψ 2 (Dyn.orbMeas g W) := hψ2.ae_eq eψ
  have hψm : Measurable ψ := mψ.measurable_mk
  have hψ0 : ∀ᵐ z ∂Dyn.orbMeas g W, 0 < ψ z := by
    filter_upwards [eψ, hφ0] with z hz h1
    rwa [← hz]
  -- the variation in the direction `φ`
  set A := quadTerm g W φ / cPi d with hA
  have hA0 : 0 ≤ A := div_nonneg (Dyn.quadTerm_nonneg_of_adm hd hW φ) hc.le
  have hG : ∀ t ξ : ℝ, 0 < ξ → Gt (Dyn.orbMeas g W) om S mu ψ t ξ ≤
      2 / cPi d * mh g W ξ⁻¹ + A * t ^ 2 := fun t ξ hξ => by
    have tφ : IsTrial g W fun x => t * φ x := by
      simpa only [zero_mul, add_zero] using Dyn.isTrial_lin hφ hφ t 0
    have h1 := (Dyn.isGreatest_mh hd hW ξ⁻¹).2 ⟨_, tφ, rfl⟩
    have h2 : quadTerm g W (fun x => t * φ x) = t ^ 2 * quadTerm g W φ := by
      rw [quadTerm, quadTerm, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    have h3 : ∀ z, orbitMean W (fun x => t * φ x) z = t * orbitMean W φ z := fun z => by
      rw [orbitMean, orbitMean, intervalIntegral.integral_const_mul]; ring
    have h4 : Gt (Dyn.orbMeas g W) om S mu ψ t ξ =
        ∫ z, Dyn.phaseTerm W ξ⁻¹ (fun x => t * φ x) z ∂Dyn.orbMeas g W := by
      refine integral_congr_ae ?_
      filter_upwards [eω, eS, eψ, eμ] with z h5 h6 h7 h8
      rw [Dyn.phaseTerm, phase, h3, ← h5, ← h6, ← h7, ← h8]
      congr 3
      field_simp
    rw [Dyn.functionalJ_eq, ← h4, h2] at h1
    have h5 : cPi d * Gt (Dyn.orbMeas g W) om S mu ψ t ξ ≤
        2 * mh g W ξ⁻¹ + t ^ 2 * quadTerm g W φ := by linarith
    rw [← le_div_iff₀' hc] at h5
    refine h5.trans_eq ?_
    rw [hA]; ring
  have hlim : ∀ t : ℝ, ∀ η > 0, ∀ᶠ ξ in atTop,
      Gt (Dyn.orbMeas g W) om S mu ψ t ξ ≤ A * t ^ 2 + η := fun t η hη => by
    have h1 := tendsto_inv_atTop_nhdsGT_zero.eventually (h (cPi d / 2 * η) (by positivity))
    filter_upwards [h1, eventually_gt_atTop 0] with ξ h2 hξ
    refine (hG t ξ hξ).trans ?_
    have h3 : 2 / cPi d * mh g W ξ⁻¹ ≤ 2 / cPi d * (cPi d / 2 * η) := by gcongr
    have h4 : 2 / cPi d * (cPi d / 2 * η) = η := by field_simp
    linarith
  -- the abstract theorem
  have h1 := rajchman_of_gap hdata hψ hψm hψ0 fun f hf hfb hfs => by
    obtain ⟨C, hC⟩ := hfb
    obtain ⟨a, ha, b, hs⟩ := hfs
    exact gap_all hdata hψ hψm hA0 hlim hf hC ha hs
  refine h1.congr fun ξ => ?_
  refine integral_congr_ae ?_
  filter_upwards [eω, eS] with z h5 h6
  rw [← h5, ← h6]

/-! ### (c) -/

/-- X14 (c). -/
theorem actionGap_periodic {Λ : ℝ} (hW : Adm (.periodic Λ) W) :
    ActionGap (.periodic Λ) W := by
  have hP := hW.toIsPotential
  obtain ⟨b, hb, h1⟩ := Dyn.exists_lower_of_periodic hW.proper hP.smooth.continuous hW.invariant
    hP.pos
  obtain ⟨t₂, ht, h2⟩ := Dyn.exists_period_ge hW
  refine ⟨2 * b * t₂, by positivity, .of_forall fun z hz => ?_⟩
  have h3 := (Dyn.period_spec hP hz).1
  have hc : Continuous fun t => 2 * W (flow W t z).1 :=
    (hP.smooth.continuous.comp (continuous_fst.comp (Dyn.continuous_flow_left hP z))).const_mul 2
  have h4 := intervalIntegral.integral_mono_on (f := fun _ => 2 * b) h3.le
    intervalIntegrable_const (hc.intervalIntegrable (μ := volume) _ _)
    fun t _ => mul_le_mul_of_nonneg_left (h1 _) zero_le_two
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h4
  refine le_trans ?_ h4
  rw [mul_comm]
  gcongr
  exact h2 z hz

end NextOrder.Ex
