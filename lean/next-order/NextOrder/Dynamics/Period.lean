module

public import NextOrder.Dynamics.SigmaInvariant

/-!
# Closed orbits and their least periods

The least period is attained and positive on `𝒵 = closedPts W`; the periods of `z ∈ 𝒵` are the
integer multiples of it; `𝒵` and the period are invariant under the flow and under the lattice; the
period is lower semicontinuous.  So `𝒵`, the period, the action and the orbit means are Borel.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- Near a point that is not an equilibrium there are no short periods. -/
theorem no_short_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E}
    {Φ : ℝ → E → E} (h : IsGlobalFlow v Φ) (hv : Continuous v) {z : E} (hz : v z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z' in 𝓝 z, ∀ t : ℝ, t ≠ 0 → |t| < ε → Φ t z' ≠ z' := by
  obtain ⟨l₀, hl₀⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hz
  set l : E →L[ℝ] ℝ := l₀ (v z) • l₀ with hl
  have hlpos : 0 < l (v z) := by simpa [hl] using mul_self_pos.2 hl₀
  have hc : Continuous fun q : ℝ × E => l (v (Φ q.1 q.2)) := l.continuous.comp (hv.comp h.cont)
  have h1 : ∀ᶠ q : ℝ × E in 𝓝 (0, z), 0 < l (v (Φ q.1 q.2)) := by
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa [h.zero] using hlpos
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, ha, pb, hb, h2⟩ := h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ha
  refine ⟨ε, hε, hb.mono fun z' hz' t ht0 htε heq => ht0 ?_⟩
  have hd : ∀ s, HasDerivAt (fun s => l (Φ s z')) (l (v (Φ s z'))) s := fun s =>
    l.hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt s z')
  have hmono : StrictMonoOn (fun s => l (Φ s z')) (Ioo (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hd s).deriv]
    exact h2 (hball (by simpa [abs_lt] using hs)) hz'
  exact hmono.injOn (abs_lt.1 htε) ⟨neg_lt_zero.2 hε, hε⟩ (by simp only [heq, h.zero])

theorem snd_ne_zero_of_mem_shell (hp : ∀ x, 0 < W x) {z : Phase d} (hz : z ∈ shell W) :
    z.2 ≠ 0 := by
  intro h0
  have h1 : ‖z.2‖ ^ 2 = W z.1 := hz
  rw [h0, norm_zero] at h1
  have := hp z.1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  linarith

theorem hamField_ne_zero (hp : ∀ x, 0 < W x) {z : Phase d} (hz : z ∈ shell W) :
    hamField W z ≠ 0 := fun h =>
  snd_ne_zero_of_mem_shell hp hz (by simpa [hamField] using congrArg Prod.fst h)

theorem isClosed_shell (hW : Continuous W) : IsClosed (shell W) :=
  isClosed_eq (by fun_prop) (by fun_prop)

theorem flow_mem_shell (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    flow W t z ∈ shell W ↔ z ∈ shell W := by
  rw [mem_shell_iff, mem_shell_iff, ham_flow hW]

theorem continuous_flow_left (hW : IsPotential W) (z : Phase d) :
    Continuous fun t => flow W t z :=
  hW.isGlobalFlow.cont.comp (by fun_prop : Continuous fun t : ℝ => (t, z))

/-- The least period is positive and attained. -/
theorem period_spec (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) :
    0 < period W z ∧ flow W (period W z) z = z := by
  obtain ⟨ε, hε, hev⟩ := no_short_period hW.isGlobalFlow hW.contDiff_field_one.continuous
    (hamField_ne_zero hW.pos hz.1)
  have h1 := hev.self_of_nhds
  have e : {t : ℝ | 0 < t ∧ flow W t z = z} = {t : ℝ | ε ≤ t ∧ flow W t z = z} := by
    ext t
    refine and_congr_left fun ht => ⟨fun h0 => ?_, fun h0 => hε.trans_le h0⟩
    by_contra hcon
    exact h1 t h0.ne' (by rw [abs_of_pos h0]; exact not_le.1 hcon) ht
  have hcl : IsClosed {t : ℝ | 0 < t ∧ flow W t z = z} := by
    rw [e]
    exact isClosed_Ici.inter (isClosed_eq (continuous_flow_left hW z) continuous_const)
  exact hcl.csInf_mem hz.2 ⟨0, fun t ht => ht.1.le⟩

theorem period_le {z : Phase d} {t : ℝ} (ht : 0 < t) (h : flow W t z = z) : period W z ≤ t :=
  csInf_le ⟨0, fun _ hs => hs.1.le⟩ ⟨ht, h⟩

theorem flow_int_mul (hW : IsPotential W) {z : Phase d} {τ : ℝ} (h : flow W τ z = z) (k : ℤ) :
    flow W (k * τ) z = z := by
  have hnat : ∀ n : ℕ, flow W (n * τ) z = z := fun n => by
    induction n with
    | zero => simpa using hW.isGlobalFlow.zero z
    | succ n ih =>
      have : ((n + 1 : ℕ) : ℝ) * τ = n * τ + τ := by push_cast; ring
      rw [this, hW.isGlobalFlow.add, h, ih]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast hnat n
  · have h1 := flow_neg_flow hW (n * τ) z
    rw [hnat n] at h1
    push_cast
    rw [neg_mul]
    exact h1

/-- The periods of a closed orbit are the integer multiples of the least period. -/
theorem flow_eq_self_iff (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) (t : ℝ) :
    flow W t z = z ↔ ∃ k : ℤ, t = k * period W z := by
  obtain ⟨h0, h1⟩ := period_spec hW hz
  refine ⟨fun h => ?_, by rintro ⟨k, rfl⟩; exact flow_int_mul hW h1 k⟩
  refine ⟨⌊t / period W z⌋, ?_⟩
  set k := ⌊t / period W z⌋
  have h2 : flow W (t - k * period W z) z = z := by
    have h3 : t - k * period W z = ((-k : ℤ) : ℝ) * period W z + t := by push_cast; ring
    rw [h3, hW.isGlobalFlow.add, h, flow_int_mul hW h1]
  have h4 : 0 ≤ t - k * period W z := by
    have := Int.floor_le (t / period W z)
    rw [le_div_iff₀ h0] at this
    linarith
  have h5 : t - k * period W z < period W z := by
    have := Int.lt_floor_add_one (t / period W z)
    rw [div_lt_iff₀ h0] at this
    linarith
  rcases h4.eq_or_lt with h6 | h6
  · linarith
  · exact absurd (period_le h6 h2) (not_le.2 h5)

theorem flow_flow_eq_iff (hW : IsPotential W) (s t : ℝ) (z : Phase d) :
    flow W t (flow W s z) = flow W s z ↔ flow W t z = z := by
  rw [← hW.isGlobalFlow.add, add_comm, hW.isGlobalFlow.add]
  exact (flowHomeo hW s).injective.eq_iff

/-- The set of the closed orbits is invariant under the flow. -/
theorem flow_mem_closedPts (hW : IsPotential W) (s : ℝ) (z : Phase d) :
    flow W s z ∈ closedPts W ↔ z ∈ closedPts W := by
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [flow_mem_shell hW, flow_flow_eq_iff hW]

/-- The least period is constant along orbits. -/
theorem period_flow (hW : IsPotential W) (s : ℝ) (z : Phase d) :
    period W (flow W s z) = period W z := by
  simp only [period, flow_flow_eq_iff hW]

section translate
variable {a : Pos d}

theorem flow_translate_eq_iff (hW : IsPotential W) (h : ∀ x, W (x + a) = W x) (t : ℝ)
    (z : Phase d) : flow W t (z.1 + a, z.2) = (z.1 + a, z.2) ↔ flow W t z = z := by
  rw [flow_translate hW h, Prod.ext_iff, Prod.ext_iff]
  simp

theorem closedPts_translate (hW : IsPotential W) (h : ∀ x, W (x + a) = W x) (z : Phase d) :
    ((z.1 + a, z.2) : Phase d) ∈ closedPts W ↔ z ∈ closedPts W := by
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [flow_translate_eq_iff hW h, shell, mem_ofPred_eq, h]

theorem period_translate (hW : IsPotential W) (h : ∀ x, W (x + a) = W x) (z : Phase d) :
    period W (z.1 + a, z.2) = period W z := by
  simp only [period, flow_translate_eq_iff hW h]

end translate

/-- The least period is lower semicontinuous. -/
theorem isClosed_period_le (hW : IsPotential W) (M : ℝ) :
    IsClosed {z | z ∈ closedPts W ∧ period W z ≤ M} := by
  refine IsSeqClosed.isClosed fun u z hu hz => ?_
  have hsh : z ∈ shell W := (isClosed_shell hW.continuous).mem_of_tendsto hz
    (Eventually.of_forall fun n => (hu n).1.1)
  have h1 : ∀ n, period W (u n) ∈ Icc 0 M := fun n => ⟨(period_spec hW (hu n).1).1.le, (hu n).2⟩
  obtain ⟨t, ht, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq h1
  have hzφ := hz.comp hφ.tendsto_atTop
  have h2 : flow W t z = z := by
    have h3 := (hW.isGlobalFlow.cont.tendsto (t, z)).comp (hlim.prodMk_nhds hzφ)
    refine tendsto_nhds_unique h3 (hzφ.congr fun n => ?_)
    exact (period_spec hW (hu (φ n)).1).2.symm
  have h4 : t ≠ 0 := by
    rintro rfl
    obtain ⟨ε, hε, hev⟩ := no_short_period hW.isGlobalFlow hW.contDiff_field_one.continuous
      (hamField_ne_zero hW.pos hsh)
    obtain ⟨n, hn1, hn2⟩ := ((hzφ.eventually hev).and
      (hlim.eventually (gt_mem_nhds hε))).exists
    have h5 := period_spec hW (hu (φ n)).1
    refine hn1 _ h5.1.ne' ?_ h5.2
    rw [abs_of_pos h5.1]; exact hn2
  have h5 : 0 < t := ht.1.lt_of_ne' h4
  exact ⟨⟨hsh, t, h5, h2⟩, (period_le h5 h2).trans ht.2⟩

theorem measurableSet_closedPts (hW : IsPotential W) : MeasurableSet (closedPts W) := by
  have : closedPts W = ⋃ n : ℕ, {z | z ∈ closedPts W ∧ period W z ≤ n} := by
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, exists_and_left]
    exact ⟨fun h => ⟨h, exists_nat_ge _⟩, fun h => h.1⟩
  rw [this]
  exact .iUnion fun n => (isClosed_period_le hW n).measurableSet

theorem measurable_period (hW : IsPotential W) :
    Measurable ((closedPts W).indicator (period W)) := by
  refine measurable_of_Iic fun M => ?_
  rcases lt_or_ge M 0 with hM | hM
  · convert MeasurableSet.empty
    ext z
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    by_cases h : z ∈ closedPts W
    · rw [indicator_of_mem h]; exact hM.trans (period_spec hW h).1
    · rw [indicator_of_notMem h]; exact hM
  · have : (closedPts W).indicator (period W) ⁻¹' Iic M =
        (closedPts W)ᶜ ∪ {z | z ∈ closedPts W ∧ period W z ≤ M} := by
      ext z
      by_cases h : z ∈ closedPts W <;> simp [h, hM]
    rw [this]
    exact (measurableSet_closedPts hW).compl.union (isClosed_period_le hW M).measurableSet

theorem measurable_action (hW : IsPotential W) :
    Measurable ((closedPts W).indicator (action W)) := by
  have h1 : Continuous fun q : Phase d × ℝ =>
      ∫ t in (0 : ℝ)..q.2, 2 * W (flow W t q.1).1 := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : Phase d × ℝ) t => 2 * W (flow W t q.1).1) ?_ continuous_snd
    have h2 : Continuous fun q : (Phase d × ℝ) × ℝ => flow W q.2 q.1.1 :=
      hW.isGlobalFlow.cont.comp (by fun_prop : Continuous fun q : (Phase d × ℝ) × ℝ =>
        (q.2, q.1.1))
    exact continuous_const.mul (hW.continuous.comp (continuous_fst.comp h2))
  have h2 : (closedPts W).indicator (action W) = (closedPts W).indicator fun z =>
      ∫ t in (0 : ℝ)..(closedPts W).indicator (period W) z, 2 * W (flow W t z).1 := by
    ext z
    by_cases h : z ∈ closedPts W
    · simp only [indicator_of_mem h]; rfl
    · simp only [indicator_of_notMem h]
  rw [h2]
  exact (h1.measurable.comp (measurable_id.prodMk (measurable_period hW))).indicator
    (measurableSet_closedPts hW)

theorem measurable_orbitMean (hW : IsPotential W) {V : Pos d → ℝ} (hV : Measurable V) :
    Measurable ((closedPts W).indicator (orbitMean W V)) := by
  set τ := (closedPts W).indicator (period W) with hτ
  have hτm : Measurable τ := measurable_period hW
  have hτ0 : ∀ z, 0 ≤ τ z := indicator_nonneg fun z hz => (period_spec hW hz).1.le
  have h1 : Measurable fun q : Phase d × ℝ => V (flow W q.2 q.1).1 :=
    hV.comp (measurable_fst.comp (hW.isGlobalFlow.cont.measurable.comp measurable_swap))
  have h2 : MeasurableSet {q : Phase d × ℝ | q.2 ∈ Ioc 0 (τ q.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hτm.comp measurable_fst))
  have h3 : Measurable fun z => ∫ t in Ioc 0 (τ z), V (flow W t z).1 := by
    have h4 := (h1.indicator h2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))
    have e : (fun z => ∫ t in Ioc 0 (τ z), V (flow W t z).1) = fun z => ∫ t : ℝ,
        {q : Phase d × ℝ | q.2 ∈ Ioc 0 (τ q.1)}.indicator (fun q => V (flow W q.2 q.1).1)
          (z, t) := by
      ext z
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    rw [e]
    exact h4.measurable
  have h5 : (closedPts W).indicator (orbitMean W V) = (closedPts W).indicator fun z =>
      (τ z)⁻¹ * ∫ t in Ioc 0 (τ z), V (flow W t z).1 := by
    ext z
    by_cases h : z ∈ closedPts W
    · simp only [indicator_of_mem h, orbitMean, hτ]
      rw [intervalIntegral.integral_of_le (period_spec hW h).1.le]
    · simp only [indicator_of_notMem h]
  rw [h5]
  exact (hτm.inv.mul h3).indicator (measurableSet_closedPts hW)

end NextOrder.Dyn
