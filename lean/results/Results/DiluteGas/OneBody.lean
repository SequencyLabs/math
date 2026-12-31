import Results.DiluteGas.OneBody.Potential

/-! Package C2: the minimum of a one-particle potential (Lemma 1 of the proof). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

open OneBody

section
variable {ι : Type} [Fintype ι] {S : Set E3} {M : ℕ} {μ : ι → Measure E3}
  [∀ j, IsProbabilityMeasure (μ j)]

/-- Lemma 1(b): with fewer laws than the volume, `rep μ - bg S` has a negative global minimum,
attained in the closure of `S`. -/
theorem exists_isMinPt (hS : Region S M) (hι : Fintype.card ι + 1 ≤ M) :
    ∃ y ∈ closure S, IsMinPt S μ y ∧ (rep μ y).toReal < bg S y := by
  have hm := hS.meas
  have hb := hS.bdd
  have hMcard : (Fintype.card ι : ℝ) + 1 ≤ M := by exact_mod_cast hι
  have hM1 : (1 : ℝ) ≤ M := le_trans (by simp) hMcard
  have hMpos : (0 : ℝ) < M := by linarith
  have hreal : volume.real S = M := by rw [Measure.real, hS.vol, ENNReal.toReal_natCast]
  -- `V` is negative somewhere.
  obtain ⟨u0, hu0, hneg⟩ : ∃ u, rep μ u ≠ ⊤ ∧ vpot S μ u < 0 := by
    obtain ⟨R1, hR1, hSR⟩ := hb.subset_ball_lt 0 (0 : E3)
    set T : ℝ := (M + 1) * R1 with hT
    have hRT : R1 ≤ T := by rw [hT]; nlinarith
    have hTpos : 0 < T := hR1.trans_le hRT
    have hrep : ∫ u in Metric.ball (0 : E3) T, (rep μ u).toReal
        ≤ Fintype.card ι * (bvol T * (3 / (2 * T))) := by
      rw [integral_rep_eq 0 hTpos]
      have := bvol_pos hTpos
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_rep_ball_le 0 hTpos)
    have hbg : M * (bvol T * (3 / (2 * T) - R1 ^ 2 / (2 * T ^ 3)))
        ≤ ∫ u in Metric.ball (0 : E3) T, bg S u := by
      have : IsFiniteMeasure (volume.restrict S) := ⟨by
        rw [Measure.restrict_apply_univ, hS.vol]; exact ENNReal.natCast_lt_top M⟩
      have e1 : ENNReal.ofReal (∫ u in Metric.ball (0 : E3) T, bg S u)
          = ∫⁻ z in S, ENNReal.ofReal (bvol T * kmean T (0 - z)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_bg hm hb 0 T)
          (.of_forall fun u => bg_nonneg S u), ← lintegral_pot_ball _ 0 hTpos]
        exact lintegral_congr fun u => (pot_restrict hb u).symm
      refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun u => bg_nonneg S u)).1 ?_
      rw [e1, ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast, mul_comm,
        ← hS.vol, ← setLIntegral_const]
      refine setLIntegral_mono' hm fun z hz => ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left ?_ (bvol_pos hTpos).le
      have hz' : ‖z‖ < R1 := by simpa using hSR hz
      rw [kmean, zero_sub, norm_neg, ite_eq_left (hz'.trans_le hRT)]
      gcongr
    have hint : ∫ u in Metric.ball (0 : E3) T, vpot S μ u < 0 := by
      have e : ∫ u in Metric.ball (0 : E3) T, vpot S μ u
          = (∫ u in Metric.ball (0 : E3) T, (rep μ u).toReal)
            - ∫ u in Metric.ball (0 : E3) T, bg S u :=
        integral_sub (integrableOn_rep 0 hTpos) (integrableOn_bg hm hb 0 T)
      have hB := bvol_pos hTpos
      have h1 : Fintype.card ι * (bvol T * (3 / (2 * T)))
          ≤ (M - 1) * (bvol T * (3 / (2 * T))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (M - 1) * (bvol T * (3 / (2 * T)))
          - M * (bvol T * (3 / (2 * T) - R1 ^ 2 / (2 * T ^ 3)))
          = bvol T / (2 * T ^ 3) * (M * R1 ^ 2 - 3 * T ^ 2) := by
        field_simp
        ring
      have h3 : M * R1 ^ 2 - 3 * T ^ 2 < 0 := by
        have : (M : ℝ) < 3 * (M + 1) ^ 2 := by nlinarith
        have := mul_lt_mul_of_pos_right this (pow_pos hR1 2)
        rw [hT]; nlinarith
      have h4 : bvol T / (2 * T ^ 3) * (M * R1 ^ 2 - 3 * T ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) h3
      rw [e]; linarith
    by_contra hcon
    push Not at hcon
    exact absurd hint (not_lt.2 (integral_nonneg_of_ae
      ((ae_rep_ne_top (μ := μ) (0 : E3) hTpos).mono fun u hu => hcon u hu)))
  -- The minimum exists.
  have hcont := continuous_bg hm hb
  have htend := tendsto_bg hm hb
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, bg S y ≤ C := by
    have h1 : ∀ᶠ y in cocompact E3, bg S y ≤ 1 := by
      rw [← Metric.cobounded_eq_cocompact]
      exact htend.eventually_le_const one_pos
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 h1
    obtain ⟨C, hC⟩ := hK.bddAbove_image hcont.continuousOn
    refine ⟨max C 1, fun y => ?_⟩
    by_cases hy : y ∈ K
    · exact le_max_of_le_left (hC ⟨y, hy, rfl⟩)
    · exact le_max_of_le_right (hKs hy)
  set F : E3 → ℝ≥0∞ := fun y => rep μ y + ENNReal.ofReal (C - bg S y) with hF
  have hFlsc : LowerSemicontinuous F :=
    lowerSemicontinuous_rep.add
      (ENNReal.continuous_ofReal.comp (continuous_const.sub hcont)).lowerSemicontinuous
  have hFtop : ∀ y, F y ≠ ⊤ ↔ rep μ y ≠ ⊤ := fun y => by simp [hF, ENNReal.add_eq_top]
  have hFval : ∀ y, rep μ y ≠ ⊤ → (F y).toReal = vpot S μ y + C := fun y hy => by
    rw [hF, ENNReal.toReal_add hy ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hC y)), vpot]
    ring
  obtain ⟨y0, hy0⟩ : ∃ y0, ∀ z, F y0 ≤ F z := by
    have hKc : IsClosed (F ⁻¹' Set.Iic (F u0)) := hFlsc.isClosed_preimage _
    have hKb : Bornology.IsBounded (F ⁻¹' Set.Iic (F u0)) := by
      have h1 : ∀ᶠ y in Bornology.cobounded E3, bg S y < -vpot S μ u0 :=
        htend.eventually_lt_const (by linarith)
      refine (Bornology.isBounded_compl_iff.2 h1).subset fun y hy => ?_
      have hyt : F y ≠ ⊤ := ne_top_of_le_ne_top ((hFtop u0).2 hu0) hy
      have hyr := (hFtop y).1 hyt
      have h2 := ENNReal.toReal_mono ((hFtop u0).2 hu0) hy
      rw [hFval y hyr, hFval u0 hu0] at h2
      have h3 : 0 ≤ (rep μ y).toReal := ENNReal.toReal_nonneg
      change ¬ bg S y < -vpot S μ u0
      unfold vpot at h2 ⊢
      linarith
    have hKcomp := Metric.isCompact_of_isClosed_isBounded hKc hKb
    obtain ⟨y0, hy0K, hmin⟩ := (hFlsc.lowerSemicontinuousOn _).exists_isMinOn
      ⟨u0, le_refl (F u0)⟩ hKcomp
    refine ⟨y0, fun z => ?_⟩
    by_cases hz : F z ≤ F u0
    · exact hmin hz
    · exact le_trans hy0K (not_le.1 hz).le
  -- A point of the closure with a value as small gives the claim.
  have finish : ∀ y ∈ closure S, F y ≤ F y0 →
      ∃ y ∈ closure S, IsMinPt S μ y ∧ (rep μ y).toReal < bg S y := by
    intro y hy hle
    have hmin : ∀ z, F y ≤ F z := fun z => hle.trans (hy0 z)
    have hyr : rep μ y ≠ ⊤ :=
      (hFtop y).1 (ne_top_of_le_ne_top ((hFtop u0).2 hu0) (hmin u0))
    have hV : ∀ z, rep μ z ≠ ⊤ → vpot S μ y ≤ vpot S μ z := fun z hz => by
      have := ENNReal.toReal_mono ((hFtop z).2 hz) (hmin z)
      rw [hFval y hyr, hFval z hz] at this
      linarith
    refine ⟨y, hy, ⟨hyr, hV⟩, ?_⟩
    have := (hV u0 hu0).trans_lt hneg
    unfold vpot at this
    linarith
  by_cases hyS : y0 ∈ closure S
  · exact finish y0 hyS le_rfl
  have hne : (closure S).Nonempty := by
    refine (nonempty_of_measure_ne_zero (μ := volume) (s := S) ?_).closure
    rw [hS.vol]
    exact_mod_cast (by omega : M ≠ 0)
  obtain ⟨y1, hy1, hd⟩ := hb.isCompact_closure.exists_infDist_eq_dist hne y0
  set δ := Metric.infDist y0 (closure S) with hδ
  have hδpos : 0 < δ := (isClosed_closure.notMem_iff_infDist_pos hne).1 hyS
  have hy0r : rep μ y0 ≠ ⊤ :=
    (hFtop y0).1 (ne_top_of_le_ne_top ((hFtop u0).2 hu0) (hy0 u0))
  have hmin0 : IsMinPt S μ y0 := by
    refine ⟨hy0r, fun z hz => ?_⟩
    have := ENNReal.toReal_mono ((hFtop z).2 hz) (hy0 z)
    rw [hFval y0 hy0r, hFval z hz] at this
    unfold vpot at this
    linarith
  have hdS : dS S δ y0 = 0 := by
    refine (setLIntegral_congr_fun (g := fun _ => 0) hm fun z hz => ?_).trans (by simp)
    refine defect_eq_zero hδpos ?_
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (subset_closure hz)
  have hae : ∀ᵐ u ∂volume.restrict (Metric.ball y0 δ),
      rep μ u ≠ ⊤ ∧ vpot S μ u = vpot S μ y0 := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball y0 δ)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hint : Integrable (fun u => vpot S μ u - vpot S μ y0)
        (volume.restrict (Metric.ball y0 δ)) :=
      (integrableOn_vpot hm hb y0 hδpos).sub (integrable_const _)
    have h0 : 0 ≤ᵐ[volume.restrict (Metric.ball y0 δ)]
        fun u => vpot S μ u - vpot S μ y0 :=
      (ae_le_vpot hmin0 y0 hδpos).mono fun u hu => sub_nonneg.2 hu
    have hle : ∫ u in Metric.ball y0 δ, (vpot S μ u - vpot S μ y0) ≤ 0 := by
      rw [integral_sub (integrableOn_vpot hm hb y0 hδpos) (integrable_const _),
        setIntegral_ball_const y0 hδpos, integral_vpot_ball hm hb hy0r hδpos, hdS,
        ENNReal.toReal_zero, ← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (bvol_pos hδpos).le
        (by have := ENNReal.toReal_nonneg (a := drep μ δ y0); linarith)
    have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hint).1
      (le_antisymm hle (integral_nonneg_of_ae h0))
    filter_upwards [hz, ae_rep_ne_top (μ := μ) y0 hδpos] with u hu hu'
    exact ⟨hu', sub_eq_zero.1 hu⟩
  refine finish y1 hy1 ?_
  set A : Set E3 := {u | rep μ u ≠ ⊤ ∧ vpot S μ u = vpot S μ y0} with hA
  have hAF : A ⊆ F ⁻¹' Set.Iic (F y0) := fun u hu => by
    refine le_of_eq ((ENNReal.toReal_eq_toReal_iff' ((hFtop u).2 hu.1) ((hFtop y0).2 hy0r)).1 ?_)
    rw [hFval u hu.1, hFval y0 hy0r, hu.2]
  have hball : Metric.ball y0 δ ⊆ closure A := by
    intro x hx
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hpos : volume (Metric.ball x ε ∩ Metric.ball y0 δ) ≠ 0 :=
      ((Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos volume
        ⟨x, Metric.mem_ball_self hε, hx⟩).ne'
    by_contra hcon
    push Not at hcon
    refine hpos (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hae] with u hu hmem
    have h1 := hcon u (hu hmem.2)
    rw [dist_comm] at h1
    exact absurd hmem.1 (not_lt.2 h1)
  have hy1A : y1 ∈ closure A := by
    have h1 : y1 ∈ closure (Metric.ball y0 δ) := by
      rw [closure_ball y0 hδpos.ne', Metric.mem_closedBall, dist_comm, ← hd]
    exact closure_minimal hball isClosed_closure h1
  exact closure_minimal hAF (hFlsc.isClosed_preimage _) hy1A

/-- Lemma 1(c): every point of a set carrying one of the laws is far from the minimum point. -/
theorem IsMinPt.far {y : E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    (h : IsMinPt S μ y) {j : ι} {K : Set E3} (hK : IsCompact K) (h1 : μ j K = 1) {b : ℝ}
    (hd : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ b) : ∀ z ∈ K, 36 / 100 - b ≤ ‖z - y‖ := by
  obtain ⟨z0, hz0, hfar⟩ : ∃ z0 ∈ K, 36 / 100 ≤ ‖y - z0‖ := by
    by_contra hcon
    push Not at hcon
    have hae : ∀ᵐ z ∂μ j, ‖y - z‖ ≤ 36 / 100 := by
      have : ∀ᵐ z ∂μ j, z ∈ K := (mem_ae_iff_prob_eq_one hK.measurableSet).2 h1
      exact this.mono fun z hz => (hcon z hz).le
    have h2 := le_drep h.1 (r := 1) (t := 36 / 100) (by norm_num) (by norm_num) hae
    have h3 := drep_min_le hm hb h one_pos
    have := Real.pi_lt_d4
    norm_num at h2 h3
    linarith
  intro z hz
  have h2 := hd z hz z0 hz0
  have h3 := norm_sub_le_norm_sub_add_norm_sub y z z0
  rw [norm_sub_rev y z] at h3
  linarith

/-- Lemma 1(d): near a particle the potential is larger than the minimum by at least 13. -/
theorem IsMinPt.gain {y : E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    (h : IsMinPt S μ y) {x : E3} (hx : rep μ x ≠ ⊤) {j : ι}
    (h1 : μ j (Metric.closedBall x (6 / 100)) = 1) :
    (rep μ y).toReal - bg S y + 13 ≤ (rep μ x).toReal - bg S x := by
  have hae : ∀ᵐ z ∂μ j, ‖x - z‖ ≤ 6 / 100 := by
    have : ∀ᵐ z ∂μ j, z ∈ Metric.closedBall x (6 / 100) :=
      (mem_ae_iff_prob_eq_one measurableSet_closedBall).2 h1
    refine this.mono fun z hz => ?_
    rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hz
  have h2 := le_drep hx (r := 1) (t := 6 / 100) (by norm_num) (by norm_num) hae
  have h3 := vpot_min_le hm hb h hx one_pos
  have := Real.pi_lt_d4
  unfold vpot at h3
  norm_num at h2 h3
  linarith

/-- Lemma 1(e): a packet near the minimum point has almost the minimal potential. -/
theorem IsMinPt.packet {y : E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    (h : IsMinPt S μ y) {c : E3} {s D : ℝ} (hs : 0 < s) (hc : ‖c - y‖ ≤ 2 * s) {p : E3 → ℝ}
    (hp : Measurable p) (h0 : ∀ z, 0 ≤ p z) (hD : ∀ z, p z ≤ D)
    (hsupp : ∀ z, p z ≠ 0 → z ∈ Metric.closedBall c s) (h1 : ∫ z, p z = 1) :
    Integrable (fun z => ((rep μ z).toReal - bg S z) * p z) ∧
    ∫ z, ((rep μ z).toReal - bg S z) * p z
      ≤ (rep μ y).toReal - bg S y + 648 / 5 * Real.pi ^ 2 * D * s ^ 5 := by
  have h3s : 0 < 3 * s := by positivity
  have hD0 : 0 ≤ D := (h0 c).trans (hD c)
  set B := Metric.ball y (3 * s) with hB
  -- The packet lives in the ball of radius `3s` about `y`, up to a null set.
  have hsub : Metric.closedBall c s ⊆ Metric.closedBall y (3 * s) := by
    refine Metric.closedBall_subset_closedBall' ?_
    rw [dist_eq_norm]; linarith
  have hzero : ∀ᵐ z : E3, z ∉ B → p z = 0 := by
    have : ∀ᵐ z : E3, z ∉ Metric.sphere y (3 * s) :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume y (3 * s))
    filter_upwards [this] with z hz hzB
    by_contra hpz
    have h2 := Metric.mem_closedBall.1 (hsub (hsupp z hpz))
    exact hz (le_antisymm h2 (not_lt.1 hzB))
  have hpi : Integrable p := by
    by_contra hcon
    rw [integral_undef hcon] at h1
    exact zero_ne_one h1
  have hVi : IntegrableOn (vpot S μ) B := integrableOn_vpot hm hb y h3s
  have hVp : IntegrableOn (fun z => vpot S μ z * p z) B :=
    Integrable.mul_bdd (c := D) hVi hp.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (h0 z)]; exact hD z)
  have hint : Integrable fun z => vpot S μ z * p z := by
    refine hVp.integrable_of_ae_notMem_eq_zero ?_
    filter_upwards [hzero] with z hz hzB
    rw [hz hzB, mul_zero]
  refine ⟨hint, ?_⟩
  change ∫ z, vpot S μ z * p z ≤ vpot S μ y + _
  set m := vpot S μ y with hmdef
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hpos : ∫ z, (vpot S μ z - m) * p z ≤ D * ∫ z in B, (vpot S μ z - m) := by
    have e : ∫ z, (vpot S μ z - m) * p z = ∫ z in B, (vpot S μ z - m) * p z := by
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [hzero] with z hz hzB
      rw [hz hzB, mul_zero]
    rw [e, ← integral_const_mul]
    refine integral_mono_ae ?_ ((hVi.sub (integrable_const m)).const_mul D) ?_
    · have := hVp.sub (hpi.restrict.const_mul m)
      exact this.congr (.of_forall fun z => (sub_mul _ _ _).symm)
    · filter_upwards [ae_le_vpot h y h3s] with z hz
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD z) (sub_nonneg.2 hz)
  have hmean : ∫ z in B, (vpot S μ z - m) ≤ bvol (3 * s) * (2 * Real.pi / 5 * (3 * s) ^ 2) := by
    rw [integral_sub hVi (integrable_const m), setIntegral_ball_const y h3s,
      integral_vpot_ball hm hb h.1 h3s, ← hmdef, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (bvol_pos h3s).le
    have h2 := toReal_dS_le S y h3s
    have h3 := ENNReal.toReal_nonneg (a := drep μ (3 * s) y)
    linarith
  have hsplit : ∫ z, (vpot S μ z - m) * p z = (∫ z, vpot S μ z * p z) - m := by
    simp_rw [sub_mul]
    rw [integral_sub hint (hpi.const_mul m), integral_const_mul, h1, mul_one]
  have hfin := hpos.trans (mul_le_mul_of_nonneg_left hmean hD0)
  have e : D * (bvol (3 * s) * (2 * Real.pi / 5 * (3 * s) ^ 2))
      = 648 / 5 * Real.pi ^ 2 * D * s ^ 5 := by
    unfold bvol; ring
  rw [hsplit, e] at hfin
  linarith
end

end Results.DiluteGas
