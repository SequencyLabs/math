module

public import NextOrder.Examples.Converse

/-!
# The data of Theorem 10.1 with an explicit potential

`Ex.exists_converse_potential` and `Ex.exists_converse` say that there is a potential with certain
properties, and they do not say which one.  To show that its density is in the class `𝒟` the formula
is needed.  This file repeats the two proofs with the potential `Ex.Conv.pot d q c`:

* `exists_pert_data`: the perturbation `q`, the number `c`, and the data of the angle and of the
  action.  It is the proof of `Ex.exists_converse_potential`.
* `converse_of_data`: for every potential with such data the closed orbits have positive measure,
  their actions are bounded from below, and `∫_𝒵 ω² e^{iξS} dσ → 0`.  It is the proof of
  `Ex.exists_converse`.
* `exists_converse_pot`: both together.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Complex
open Kinetic (Pos)
open scoped ContDiff ENNReal

namespace NextOrder.OneTheorem

open NextOrder.Ex NextOrder.Ex.Conv

variable {d : ℕ}

/-- The data of Lemmas 10.4 and 10.5 of the paper, with the perturbation `q` and the number `c`. -/
theorem exists_pert_data : ∃ (q : ℝ → ℝ) (c M : ℝ) (K : Set ℝ) (m n : ℕ), Pert q c M ∧
    IsClosed K ∧ K ⊆ Icc (3 / 8) (5 / 8) ∧ 0 < volume K ∧ 0 < n ∧ m.Coprime n ∧
    (∀ L ∈ K, turn 1 (pru q c) L = 2 * Real.pi * m / n) ∧
    (∀ᵐ L, L ∈ Ioo (0 : ℝ) 1 → L ∉ K → ∀ r : ℚ, turn 1 (pru q c) L ≠ 2 * Real.pi * r) ∧
    Tendsto (fun ξ : ℝ => ∫ L in K, cexp (I * ξ * (n * radAction 1 (pru q c) L : ℝ))) atTop
      (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨K, v, F, hK, hKs, hK0, hv, hvs, hEK, hEae, hF, hFt⟩ := exists_data
  obtain ⟨Q, hQ, ⟨s₁, hs₁, hQ0⟩, hQv⟩ := exists_abel_of_tsupport hv hvs
  obtain ⟨M, hM0, hM⟩ := exists_pert hQ hs₁.2 hQ0
  obtain ⟨j, hj⟩ := exists_nat_ge (max 2 (2 * (1 / 4 + M)))
  have hj2 : (2 : ℝ) ≤ j := (le_max_left _ _).trans hj
  have hjM : 2 * (1 / 4 + M) ≤ j := (le_max_right _ _).trans hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hj0' : 0 < j := by exact_mod_cast hj0
  have hP : Pert (qOf Q) (1 / j) M := by
    refine hM _ (by positivity) ?_ ?_
    · rw [mul_one_div, div_le_one hj0]; exact hj2
    · rw [one_div_mul_eq_div, div_le_iff₀ hj0]; linarith
  set u := pru (qOf Q) (1 / j) with hu
  have hprof := radialProfile_pot (d := 2) hP
  have hturn (L : ℝ) (hL : L ∈ Ioo (0 : ℝ) 1) :
      turn 1 u L = 2 * Real.pi * (1 + (1 - L + v L / Real.pi) / j) := by
    rw [hu, turn_pru hP.smooth hL, integral_deriv_qOf hQ hs₁.2 hQ0 (hQv L hL) hL]
    field_simp
    ring
  have hK1 (L : ℝ) (hL : L ∈ K) : L ∈ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (by norm_num) (by norm_num) (hKs hL)
  have hturnK (L : ℝ) (hL : L ∈ K) : turn 1 u L = 2 * Real.pi * (2 * j + 1 : ℕ) / (2 * j : ℕ) := by
    rw [hturn L (hK1 L hL), hEK L hL]
    push_cast
    field_simp
  refine ⟨qOf Q, 1 / j, M, K, 2 * j + 1, 2 * j, hP, hK, hKs, hK0, by omega, by simp, hturnK, ?_, ?_⟩
  · filter_upwards [hEae] with L hL hL0 hLK q hq
    rw [hturn L hL0] at hq
    refine hL hL0 hLK (j * (q - 1)) ?_
    have h1 : 1 + (1 - L + v L / Real.pi) / j = q := by
      have h2 : (2 * Real.pi) ≠ 0 := by positivity
      exact mul_left_cancel₀ h2 hq
    push_cast
    rw [← h1]
    field_simp
    ring
  · -- the action
    let G : ℝ → ℝ := fun L => (2 * j : ℕ) * (radAction 1 u L - L * turn 1 u L) +
      2 * Real.pi * (2 * j + 1 : ℕ) * L - 4 * Real.pi * F L
    have hG (L : ℝ) (hL : L ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : HasDerivAt G 0 L := by
      have hL' : L ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hL.1], by linarith [hL.2]⟩
      have h1 := (((radAction_deriv hprof hL').const_mul ((2 * j : ℕ) : ℝ)).add
        ((hasDerivAt_id L).const_mul (2 * Real.pi * (2 * j + 1 : ℕ)))).sub
          ((hF L hL).const_mul (4 * Real.pi))
      refine h1.congr_deriv ?_
      rw [← hu, hturn L hL']
      push_cast
      field_simp
      ring
    obtain ⟨s₀, hs₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (f := G)
      (s := Ioo (1 / 4 : ℝ) (3 / 4)) isPreconnected_Ioo
      (fun L hL => (hG L hL).differentiableAt.differentiableWithinAt) fun L hL => (hG L hL).deriv
    have h1 (L : ℝ) (hL : L ∈ K) :
        (2 * j : ℕ) * radAction 1 u L = s₀ + 4 * Real.pi * F L := by
      have h2 := hs₀ L (Icc_subset_Ioo (by norm_num) (by norm_num) (hKs hL))
      simp only [G] at h2
      rw [hturnK L hL] at h2
      have h3 : ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
      have h4 : ((2 * j : ℕ) : ℝ) * (L * (2 * Real.pi * (2 * j + 1 : ℕ) / (2 * j : ℕ))) =
          2 * Real.pi * (2 * j + 1 : ℕ) * L := by field_simp
      linear_combination h2 + h4
    have h5 (ξ : ℝ) : ∫ L in K, cexp (I * ξ * ((2 * j : ℕ) * radAction 1 u L : ℝ)) =
        cexp (I * ξ * s₀) * ∫ L in K, cexp (I * (4 * Real.pi * ξ : ℝ) * F L) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hK.measurableSet fun L hL => ?_
      rw [h1 L hL, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    refine Tendsto.congr (fun ξ => (h5 ξ).symm) ?_
    refine squeeze_zero_norm (fun ξ => ?_) ((tendsto_zero_iff_norm_tendsto_zero.1 hFt).comp
      (tendsto_id.const_mul_atTop (show 0 < 4 * Real.pi by positivity)))
    rw [norm_mul, norm_osc, one_mul]
    rfl

/-- **Closed orbits, their actions, and the Rajchman property**, for every radial potential with the
data of `exists_pert_data`. -/
theorem converse_of_data (hd : 2 ≤ d) {W : Pos d → ℝ} {U u Z : ℝ → ℝ} {K : Set ℝ} {m n : ℕ}
    (hs : ContDiff ℝ ∞ W) (hp : ∀ x, 0 < W x)
    (hA : ∃ A, ∀ x, W x ≤ A * (1 + ‖x‖) ^ (-3 : ℝ) ∧ ‖gradient W x‖ ≤ A * W x)
    (hprof : RadialProfile W 1 U u Z) (hK : IsClosed K) (hKs : K ⊆ Icc (3 / 8) (5 / 8))
    (hK0 : 0 < volume K) (hn : 0 < n) (hmn : m.Coprime n)
    (hKt : ∀ L ∈ K, turn 1 u L = 2 * Real.pi * m / n)
    (hKn : ∀ᵐ L, L ∈ Ioo (0 : ℝ) 1 → L ∉ K → ∀ q : ℚ, turn 1 u L ≠ 2 * Real.pi * q)
    (hraj : Tendsto (fun ξ : ℝ => ∫ L in K, cexp (I * ξ * (n * radAction 1 u L : ℝ))) atTop
      (𝓝 0)) :
    0 < liouville .whole W (closedPts W) ∧ ActionGap .whole W ∧ ActRaj .whole W := by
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


/-- **Theorem 10.1 for an explicit potential** `Ex.Conv.pot d q c`. -/
theorem exists_converse_pot (hd : 2 ≤ d) : ∃ (q : ℝ → ℝ) (c M : ℝ), Pert q c M ∧
    0 < liouville .whole (pot d q c) (closedPts (pot d q c)) ∧ ActionGap .whole (pot d q c) ∧
      ActRaj .whole (pot d q c) := by
  obtain ⟨q, c, M, K, m, n, hP, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_pert_data
  exact ⟨q, c, M, hP, converse_of_data hd (contDiff_pot hP) (pot_pos hP) (exists_decay hP)
    (radialProfile_pot hP) h1 h2 h3 h4 h5 h6 h7 h8⟩

end NextOrder.OneTheorem
