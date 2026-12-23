module

public import NextOrder.Locality.Tile
public import NextOrder.Locality.LocalGrad

/-!
# Limits in `L²_loc`

A sequence in `L²(ℝ^d)` that is a Cauchy sequence on every translate of a bounded cell, uniformly in
the cell, has a limit in `L²` on compact sets.  The proof uses the measure `∑_a c_a 1_{Q - v a} dx`
with summable weights `c_a > 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

/-- Integrals against a test function converge if the functions converge in `L²` on compact sets. -/
theorem tendsto_integral_test {φ : Pos d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {h : ℕ → Pos d → ℂ} {H : Pos d → ℂ}
    (hh : ∀ m K, IsCompact K → MemLp (h m) 2 (volume.restrict K))
    (hH : ∀ K, IsCompact K → MemLp H 2 (volume.restrict K))
    (hl : ∀ K, IsCompact K → Tendsto (fun m => ∫⁻ x in K, ‖h m x - H x‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, φ x • h m x) atTop (𝓝 (∫ x, φ x • H x)) := by
  refine tendsto_integral_of_L1 _ (integrable_test_smul hφ hc hH).aestronglyMeasurable
    (.of_forall fun m => integrable_test_smul hφ hc (hh m)) ?_
  set K := tsupport φ with hK
  have hKc : IsCompact K := hc
  have hφ2 : ∫⁻ x in K, ‖φ x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have := lintegral_sq_ne_top
      ((hφ.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc).restrict K)
    simpa using this
  have bound : ∀ m, ∫⁻ x, ‖φ x • h m x - φ x • H x‖ₑ ≤
      (∫⁻ x in K, ‖φ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ x in K, ‖h m x - H x‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := fun m => by
    have e1 : ∫⁻ x, ‖φ x • h m x - φ x • H x‖ₑ = ∫⁻ x in K, ‖φ x‖ₑ * ‖h m x - H x‖ₑ := by
      rw [← setLIntegral_eq_of_support_subset (s := K)]
      · exact lintegral_congr fun x => by rw [← smul_sub, eNorm_smul]
      · intro x hx
        by_contra h0
        exact hx (by simp [image_eq_zero_of_notMem_tsupport h0])
    rw [e1]
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (f := fun x => ‖φ x‖ₑ) (g := fun x => ‖h m x - H x‖ₑ)
      hφ.aestronglyMeasurable.eNorm
      ((hh m K hKc).aestronglyMeasurable.sub (hH K hKc).aestronglyMeasurable).eNorm
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) bound
  have h3 : Tendsto (fun m => (∫⁻ x in K, ‖h m x - H x‖ₑ ^ 2) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp (hl K hKc)
    simpa [Function.comp_def] using this
  simpa using ENNReal.Tendsto.const_mul h3
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hφ2))

/-- The integrals of the squares converge along a sequence that converges in `L²`. -/
theorem tendsto_lintegral_sq {ν : Measure (Pos d)} {h : ℕ → Pos d → ℂ} {H : Pos d → ℂ}
    (hh : ∀ m, MemLp (h m) 2 ν) (hH : MemLp H 2 ν)
    (hl : Tendsto (fun m => ∫⁻ x, ‖h m x - H x‖ₑ ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ x, ‖h m x‖ₑ ^ 2 ∂ν) atTop (𝓝 (∫⁻ x, ‖H x‖ₑ ^ 2 ∂ν)) := by
  have e : ∀ {g : Pos d → ℂ} (hg : MemLp g 2 ν), ‖hg.toLp‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν :=
    fun {g} hg => by
      rw [lp_enorm_sq]
      refine lintegral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
  simp_rw [← e hH, ← fun m => e (hh m)]
  have h1 : Tendsto (fun m => ‖(hh m).toLp - hH.toLp‖ₑ ^ 2) atTop (𝓝 0) := by
    refine hl.congr fun m => ?_
    rw [← MemLp.toLp_sub, e]; rfl
  have h2 : Tendsto (fun m => (hh m).toLp) atTop (𝓝 hH.toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [Function.comp_def, ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_zero] at h3
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h3
  exact ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp h2)

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

/-- A sequence in `L²` with the Cauchy property on all translates of the cell, uniformly in the
cell, has a limit in `L²` on compact sets. -/
theorem exists_local_limit (hQ : IsTiling v Q) (hb : Bornology.IsBounded Q) (h : ℕ → L2 d)
    {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (hC : ∀ m m' a, ∫⁻ x in (fun x => x + v a) ⁻¹' Q, ‖h m x - h m' x‖ₑ ^ 2 ≤ e m + e m') :
    ∃ H : Pos d → ℂ, (∀ K, IsCompact K → MemLp H 2 (volume.restrict K)) ∧
      ∀ K, IsCompact K → Tendsto (fun m => ∫⁻ x in K, ‖h m x - H x‖ₑ ^ 2) atTop (𝓝 0) := by
  have hA := hQ.countable
  obtain ⟨c, c0, cs⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero A
  set P : A → Set (Pos d) := fun a => (fun x => x + v a) ⁻¹' Q with hP
  have mP : ∀ a, MeasurableSet (P a) := fun a => measurable_add_const (v a) hQ.measurableSet
  set μ : Measure (Pos d) := Measure.sum fun a => (c a : ℝ≥0∞) • volume.restrict (P a) with hμ
  have lint : ∀ F : Pos d → ℝ≥0∞, ∫⁻ x, F x ∂μ = ∑' a, (c a : ℝ≥0∞) * ∫⁻ x in P a, F x :=
    fun F => by
      rw [hμ, lintegral_sum_measure]
      exact tsum_congr fun a => by rw [lintegral_smul_measure, smul_eq_mul]
  have ac : μ ≪ volume := Measure.absolutelyContinuous_sum_left fun a =>
    (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  have cover : ∀ K : Set (Pos d), IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ volume.restrict K ≤ C • μ := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    obtain ⟨r', hr'⟩ := hb.exists_norm_le
    have hs := hQ.finite (r + r')
    refine ⟨∑ a ∈ hs.toFinset, (c a : ℝ≥0∞)⁻¹, ?_, Measure.le_iff.2 fun B hB => ?_⟩
    · exact (ENNReal.sum_lt_top.2 fun a _ => ENNReal.inv_lt_top.2 (by simpa using c0 a)).ne
    · have h1 : B ∩ K ⊆ ⋃ a ∈ hs.toFinset, B ∩ P a := fun x hx => by
        obtain ⟨a, ha, -⟩ := hQ.existsUnique x
        have h2 : ‖v a‖ ≤ r + r' := by
          have h3 : v a = (x + v a) - x := by abel
          rw [h3]
          linarith [norm_sub_le (x + v a) x, hr x hx.2, hr' _ ha]
        exact mem_biUnion (by simpa using h2) ⟨hx.1, ha⟩
      have h4 : ∀ a, volume (B ∩ P a) ≤ (c a : ℝ≥0∞)⁻¹ * μ B := fun a => by
        have h5 : (c a : ℝ≥0∞) * volume (B ∩ P a) ≤ μ B := by
          rw [hμ, Measure.sum_apply _ hB]
          refine le_trans (le_of_eq ?_) (le_tsum _ a)
          rw [smul_apply, Measure.restrict_apply hB, smul_eq_mul]
        have h6 : (c a : ℝ≥0∞) ≠ 0 := by simpa using (c0 a).ne'
        rw [← one_mul (volume (B ∩ P a)), ← ENNReal.inv_mul_cancel h6 (by simp), mul_assoc]
        gcongr
      rw [Measure.restrict_apply hB, smul_apply, smul_eq_mul, Finset.sum_mul]
      exact (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun a _ => h4 a))
  have sumle : ∀ {F : Pos d → ℝ≥0∞} {t : ℝ≥0∞}, (∀ a, ∫⁻ x in P a, F x ≤ t) →
      ∫⁻ x, F x ∂μ ≤ t := fun {F t} hF => by
    rw [lint]
    calc ∑' a, (c a : ℝ≥0∞) * ∫⁻ x in P a, F x ≤ ∑' a, (c a : ℝ≥0∞) * t :=
          tsum_le_tsum fun a => mul_le_mul_right (hF a) _
      _ = (∑' a, (c a : ℝ≥0∞)) * t := ENNReal.tsum_mul_right
      _ ≤ 1 * t := by gcongr
      _ = t := one_mul t
  have mh : ∀ m, MemLp (h m) 2 μ := fun m => by
    refine memLp_two_of_lintegral ((Lp.aestronglyMeasurable (h m)).mono_ac ac) ?_
    refine ne_top_of_le_ne_top (lintegral_sq_ne_top (Lp.memLp (h m))) (sumle fun a => ?_)
    exact setLIntegral_le_lintegral _ _
  have nh : ∀ m m', ‖(mh m).toLp - (mh m').toLp‖ₑ ^ 2 ≤ e m + e m' := fun m m' => by
    rw [← MemLp.toLp_sub, lp_enorm_sq]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (sumle (hC m m'))
    filter_upwards [((mh m).sub (mh m')).coeFn_toLp] with x hx
    rw [hx]; rfl
  have hCau : CauchySeq fun m => (mh m).toLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h1 : ∀ᶠ m in atTop, e m < ENNReal.ofReal (ε ^ 2 / 2) :=
      he.eventually (gt_mem_nhds (by simpa using by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨N, fun m hm m' hm' => ?_⟩
    have h2 := (nh m m').trans_lt (ENNReal.add_lt_add (hN m hm) (hN m' hm'))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ← ofReal_norm_sq,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h2
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hCau
  refine ⟨G, fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨C, hC1, hC2⟩ := cover K hK
    exact (Lp.memLp G).of_measure_le_smul hC1 hC2
  · obtain ⟨C, hC1, hC2⟩ := cover K hK
    have h1 : Tendsto (fun m => C * ‖(mh m).toLp - G‖ₑ ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m => ‖(mh m).toLp - G‖ₑ) atTop (𝓝 0) := by
        have := (continuous_eNorm.tendsto _).comp (hG.sub_const G)
        simpa [Function.comp_def] using this
      have h3 := ((ENNReal.continuous_pow 2).tendsto _).comp h2
      simpa [Function.comp_def] using ENNReal.Tendsto.const_mul h3 (Or.inr hC1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun m => ?_
    calc ∫⁻ x in K, ‖h m x - G x‖ₑ ^ 2 ≤ ∫⁻ x, ‖h m x - G x‖ₑ ^ 2 ∂(C • μ) :=
          lintegral_mono' hC2 le_rfl
      _ = C * ∫⁻ x, ‖h m x - G x‖ₑ ^ 2 ∂μ := by rw [lintegral_smul_measure, smul_eq_mul]
      _ = C * ‖(mh m).toLp - G‖ₑ ^ 2 := by
          rw [lp_enorm_sq]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [(mh m).coeFn_toLp, Lp.coeFn_sub (mh m).toLp G] with x h1 h2
          rw [h2, Pi.sub_apply, h1]

end NextOrder.Loc
