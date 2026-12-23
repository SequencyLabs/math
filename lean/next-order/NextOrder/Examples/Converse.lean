module

public import NextOrder.Examples.ConversePotential
public import NextOrder.Stub.X4
public import NextOrder.Stub.X9

/-!
# Closed orbits do not always destroy the expected term (node X36)

`exists_converse`: Theorem 10.1 of the paper, for the potential.  There is a smooth, positive,
radial potential `W ≤ A (1+|x|)⁻³` on `ℝ^d`, `d ≥ 2`, such that the closed orbits have positive
measure, their actions are bounded from below by a positive number, and `∫_𝒵 ω² e^{iξS} dσ → 0`.

*Proof.*  Take `W`, `K`, `m`, `n` from `exists_converse_potential`.  Up to a set of `σ`-measure `0`
the set `𝒵` is `{L(z) ∈ K}`, and there `τ = n radPeriod(L)`, `S = n radAction(L)`.  The image of `σ`
under the angular momentum has the density `C L^{d-2} radPeriod(L)` on `(0,1)` (`lintegral_angMom`),
so that `∫_𝒵 ω² e^{iξS} dσ = C ∫_K (4π²/n²) L^{d-2} radPeriod(L)⁻¹ e^{iξ n radAction(L)} dL`.  The
first factor is continuous on `K`, hence integrable, and `raj_L1` applies.  The lower bound of the
actions is `radAction L ≥ L turn L`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Complex
open Kinetic (Pos)
open scoped ContDiff ENNReal

namespace NextOrder

variable {d : ℕ} {W : Pos d → ℝ}

namespace Ex

namespace Conv

variable {U u Z : ℝ → ℝ} {Lm : ℝ}

/-! ### Continuity in the angular momentum -/

theorem continuousOn_radPeriod (h : RadialProfile W Lm U u Z) :
    ContinuousOn (radPeriod Lm U u) (Ioi 0) :=
  (Angle.continuousOn_mean (u := fun ζ => 1 / 2 * Real.exp (2 * U ζ) * u ζ)
    ((continuousOn_const.mul (continuousOn_const.mul (Orbit.U_cont h)).rexp).mul h.u_cont)).comp
      Angle.continuous_rad.continuousOn fun _ hL => abs_lt.1 (Angle.abs_rad_lt h.Lm_pos hL)

theorem continuousOn_radAction (h : RadialProfile W Lm U u Z) :
    ContinuousOn (radAction Lm u) (Ioi 0) :=
  (Angle.continuousOn_mean (u := fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ)
    ((continuousOn_const.sub (continuousOn_id.pow 2)).mul h.u_cont)).comp
      Angle.continuous_rad.continuousOn fun _ hL => abs_lt.1 (Angle.abs_rad_lt h.Lm_pos hL)

/-- `turn L > 0`. -/
theorem turn_pos (h : RadialProfile W Lm U u Z) {L : ℝ} (hL : L ∈ Ioo 0 Lm) : 0 < turn Lm u L := by
  have h0 := (Orbit.rad_pos hL).le
  have h1 := Orbit.rad_lt hL
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_const.mul (Orbit.continuous_u_sin h h0 h1)).intervalIntegrable _ _)
    (fun a => mul_pos hL.1 (h.u_pos _ (Orbit.mul_sin_mem h0 h1 a))) Real.two_pi_pos

/-- `radAction L ≥ L turn L`, because `Lm² - R² sin² a ≥ L²`. -/
theorem mul_turn_le_radAction (h : RadialProfile W Lm U u Z) {L : ℝ} (hL : L ∈ Ioo 0 Lm) :
    L * turn Lm u L ≤ radAction Lm u L := by
  have h1 := Orbit.continuous_u_sin h (Orbit.rad_pos hL).le (Orbit.rad_lt hL)
  rw [turn, radAction, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((continuous_const.mul (continuous_const.mul h1)).intervalIntegrable _ _)
    (((by fun_prop : Continuous fun a => Lm ^ 2 - (rad Lm L * Real.sin a) ^ 2).mul
      h1).intervalIntegrable _ _) fun a _ => ?_
  have h2 := h.u_pos _ (Orbit.mul_sin_mem (Orbit.rad_pos hL).le (Orbit.rad_lt hL) a)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h2.le
  have h3 := Orbit.rad_sq hL
  have h4 := Real.sin_sq_le_one a
  rw [mul_pow, h3]
  have h5 : 0 < Lm ^ 2 - L ^ 2 := by rw [← h3]; exact pow_pos (Orbit.rad_pos hL) 2
  nlinarith

theorem sphC_pos (hd : 2 ≤ d) : 0 < sphC d := by
  have h1 (n : ℕ) : 0 < volume.real (Metric.ball (0 : Pos n) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have h2 : 0 < d - 1 := by omega
  have := h1 d
  have := h1 (d - 1)
  unfold sphC
  positivity

/-! ### The image of `σ` under the angular momentum -/

theorem measurable_angMom : Measurable (angMom (d := d)) := by unfold angMom; fun_prop

/-- The image of `σ` under the angular momentum has the density `C L^{d-2} radPeriod(L)`. -/
theorem map_angMom (hd : 2 ≤ d) (hW : IsPotential W) (h : RadialProfile W Lm U u Z) :
    (liouville .whole W).map angMom = (volume.restrict (Ioo 0 Lm)).withDensity
      fun L => ENNReal.ofReal (sphC d * (L ^ (d - 2) * radPeriod Lm U u L)) := by
  ext s hs
  rw [Measure.map_apply measurable_angMom hs, withDensity_apply _ hs,
    ← lintegral_indicator_one (measurable_angMom hs)]
  have h1 := lintegral_angMom hd hW h (f := s.indicator 1) (measurable_one.indicator hs)
  have h2 : ∫⁻ z, (angMom ⁻¹' s).indicator 1 z ∂liouville .whole W =
      ∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (angMom z) ∂liouvilleOn W univ := rfl
  rw [h2, h1, ← lintegral_indicator hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun L => ?_
  by_cases hL : L ∈ s
  · rw [indicator_of_mem hL, indicator_of_mem hL, ENNReal.ofReal_mul (sphC_pos hd).le,
      Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hL, indicator_of_notMem hL, zero_mul, mul_zero]

end Conv

open Conv

/-- X36, Theorem 10.1 of the paper for the potential, with a lower bound of the actions.  For
`d ≥ 2` there is a smooth, positive, radial potential with `W ≤ A (1+|x|)⁻³` and `|∇W| ≤ A W` such
that the closed orbits have positive measure, `S ≥ S₀ > 0` almost everywhere on `𝒵`, and
`∫_𝒵 ω² e^{iξS} dσ → 0` for `ξ → ∞`. -/
theorem exists_converse (hd : 2 ≤ d) : ∃ W : Pos d → ℝ, ContDiff ℝ ∞ W ∧ (∀ x, 0 < W x) ∧
    Radial W ∧ (∃ A, ∀ x, W x ≤ A * (1 + ‖x‖) ^ (-3 : ℝ) ∧ ‖gradient W x‖ ≤ A * W x) ∧
    0 < liouville .whole W (closedPts W) ∧ ActionGap .whole W ∧ ActRaj .whole W := by
  obtain ⟨W, U, u, Z, K, m, n, hs, hp, hrad, hA, hprof, hK, hKs, hK0, hn, hmn, hKt, hKn, hraj⟩ :=
    exists_converse_potential d
  refine ⟨W, hs, hp, hrad, hA, ?_⟩
  have hW : IsPotential W := by
    obtain ⟨A, hA⟩ := hA
    refine ⟨hs, hp, A, fun x => (hA x).1.trans ?_⟩
    have hA0 : 0 < A := by
      have := (hp 0).trans_le (hA 0).1
      simpa using this
    have : (1 + ‖x‖) ^ (-3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
    nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK1 : K ⊆ Ioo 0 1 := hKs.trans (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hK2 : K ⊆ Ioi 0 := fun L hL => (hK1 hL).1
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset hK hKs
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have cT := (continuousOn_radPeriod hprof).mono hK2
  have cS := (continuousOn_radAction hprof).mono hK2
  have hT (L : ℝ) (hL : L ∈ K) : 0 < radPeriod 1 U u L := Orbit.radPeriod_pos hprof (hK1 hL)
  have hm : 0 < m := by
    obtain ⟨L, hL⟩ := nonempty_of_measure_ne_zero hK0.ne'
    have h1 := turn_pos hprof (hK1 hL)
    rw [hKt L hL] at h1
    rcases Nat.eq_zero_or_pos m with rfl | h2
    · simp at h1
    · exact h2
  -- the closed orbits
  have hae : ∀ᵐ z ∂liouville .whole W, (z ∈ closedPts W ↔ angMom z ∈ K) ∧ (angMom z ∈ K →
      period W z = n * radPeriod 1 U u (angMom z) ∧ action W z = n * radAction 1 u (angMom z)) := by
    have h1 := ae_angMom hd hW hprof
      (p := fun L => L ∉ K → ∀ q : ℚ, turn 1 u L ≠ 2 * Real.pi * q) hKn
    have h2 := Dyn.ae_mem_shell hs.continuous hp univ
    change ∀ᵐ z ∂liouvilleOn W univ, _
    filter_upwards [h1, h2] with z h1 h2
    have h3 (h : angMom z ∈ K) := radial_closed hW hprof h2 h1.1 hn hmn (hKt _ h)
    refine ⟨⟨fun h => ?_, fun h => (h3 h).1⟩, fun h => (h3 h).2⟩
    by_contra h4
    exact radial_not_closed hW hprof h2 h1.1 (h1.2 h4) h
  have hmap := map_angMom hd hW hprof
  have hC := sphC_pos hd
  have cD' : ContinuousOn (fun L => sphC d * (L ^ (d - 2) * radPeriod 1 U u L)) (Ioi 0) :=
    continuousOn_const.mul (((continuous_pow (d - 2)).continuousOn).mul
      (continuousOn_radPeriod hprof))
  have cD : AEMeasurable (fun L => ENNReal.ofReal (sphC d * (L ^ (d - 2) * radPeriod 1 U u L)))
      (volume.restrict K) :=
    ((cD'.mono hK2).aestronglyMeasurable hK.measurableSet).aemeasurable.ennreal_ofReal
  refine ⟨?_, ?_, ?_⟩
  · -- positive measure
    have h1 : liouville .whole W (closedPts W) = liouville .whole W (angMom ⁻¹' K) :=
      measure_congr (hae.mono fun z hz => hz.1)
    rw [h1, ← Measure.map_apply measurable_angMom hK.measurableSet, hmap,
      withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.2 hK1, pos_iff_ne_zero, Ne, lintegral_eq_zero_iff' cD]
    intro h2
    have h3 : ∀ᵐ L ∂volume.restrict K, False := by
      filter_upwards [h2, ae_restrict_mem hK.measurableSet] with L h3 hL
      rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h3
      have := mul_pos hC (mul_pos (pow_pos (hK2 hL) (d - 2)) (hT L hL))
      exact absurd h3 this.not_ge
    rw [ae_iff] at h3
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h3
    exact hK0.ne' h3
  · -- the actions
    refine ⟨2 * Real.pi * m * (3 / 8), by positivity, ?_⟩
    filter_upwards [hae] with z hz hzc
    have hL := hz.1.1 hzc
    rw [(hz.2 hL).2]
    have h1 := mul_turn_le_radAction hprof (hK1 hL)
    rw [hKt _ hL] at h1
    have h2 := (hKs hL).1
    calc 2 * Real.pi * m * (3 / 8) ≤ 2 * Real.pi * m * angMom z := by gcongr
      _ = n * (angMom z * (2 * Real.pi * m / n)) := by field_simp
      _ ≤ n * radAction 1 u (angMom z) := by gcongr
  · -- the Rajchman property
    let b : ℝ → ℝ := fun L => (2 * Real.pi / (n * radPeriod 1 U u L)) ^ 2
    let G : ℝ → ℝ → ℂ := fun ξ => K.indicator fun L =>
      (b L : ℂ) * cexp (I * ξ * (n * radAction 1 u L : ℝ))
    have cb : ContinuousOn b K :=
      (continuousOn_const.div (continuousOn_const.mul cT) fun L hL =>
        (mul_pos hn' (hT L hL)).ne').pow 2
    have cG (ξ : ℝ) : ContinuousOn (fun L => (b L : ℂ) *
        cexp (I * ξ * (n * radAction 1 u L : ℝ))) K :=
      (continuous_ofReal.comp_continuousOn cb).mul
        (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul cS))).cexp
    have mG (ξ : ℝ) (μ : Measure ℝ) : AEStronglyMeasurable (G ξ) μ :=
      (aestronglyMeasurable_indicator_iff hK.measurableSet).2
        ((cG ξ).aestronglyMeasurable hK.measurableSet)
    have h1 (ξ : ℝ) : ∫ z in closedPts W, (frequency W z ^ 2 : ℂ) * cexp (I * ξ * action W z)
        ∂liouville .whole W =
        ∫ L in K, ((sphC d * (L ^ (d - 2) * radPeriod 1 U u L) * b L : ℝ) : ℂ) *
          cexp (I * ξ * (n * radAction 1 u L : ℝ)) := by
      have e1 : ∫ z in closedPts W, (frequency W z ^ 2 : ℂ) * cexp (I * ξ * action W z)
          ∂liouville .whole W = ∫ z, G ξ (angMom z) ∂liouville .whole W := by
        rw [← integral_indicator (Dyn.measurableSet_closedPts hW)]
        refine integral_congr_ae (hae.mono fun z hz => ?_)
        beta_reduce
        by_cases hL : angMom z ∈ K
        · simp only [G]
          rw [indicator_of_mem hL, indicator_of_mem (hz.1.2 hL), (hz.2 hL).2, frequency,
            (hz.2 hL).1]
          simp only [b]
          push_cast
          ring
        · simp only [G]
          rw [indicator_of_notMem hL, indicator_of_notMem fun h => hL (hz.1.1 h)]
      rw [e1, ← integral_map measurable_angMom.aemeasurable (mG ξ _), hmap,
        integral_withDensity_eq_integral_toReal_smul₀ ?_
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      · have e2 (L : ℝ) : (ENNReal.ofReal (sphC d * (L ^ (d - 2) * radPeriod 1 U u L))).toReal •
            G ξ L = K.indicator (fun L => ((ENNReal.ofReal (sphC d * (L ^ (d - 2) *
              radPeriod 1 U u L))).toReal : ℂ) * ((b L : ℂ) *
                cexp (I * ξ * (n * radAction 1 u L : ℝ)))) L := by
          by_cases hL : L ∈ K
          · simp only [G]
            rw [indicator_of_mem hL, indicator_of_mem hL, real_smul]
          · simp only [G]
            rw [indicator_of_notMem hL, indicator_of_notMem hL, smul_zero]
        simp_rw [e2]
        rw [setIntegral_indicator hK.measurableSet, inter_eq_right.2 hK1]
        refine setIntegral_congr_fun hK.measurableSet fun L hL => ?_
        rw [ENNReal.toReal_ofReal (mul_pos hC (mul_pos (pow_pos (hK2 hL) (d - 2)) (hT L hL))).le]
        push_cast
        ring
      · exact ((cD'.mono Ioo_subset_Ioi_self).aestronglyMeasurable
          measurableSet_Ioo).aemeasurable.ennreal_ofReal
    rw [ActRaj]
    simp_rw [h1]
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hKfin.lt_top⟩
    refine raj_L1 (volume.restrict K) (S := fun L => n * radAction 1 u L)
      (((continuousOn_const.mul cS).aestronglyMeasurable hK.measurableSet).aemeasurable) hraj ?_
    refine (continuous_ofReal.comp_continuousOn ?_).integrableOn_compact hKc
    exact (continuousOn_const.mul (((continuous_pow (d - 2)).continuousOn).mul cT)).mul cb

end Ex

end NextOrder
