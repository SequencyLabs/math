module

public import NextOrder.Fourth.Stub.R12

/-!
# Away from the circles: the gap (first half of T7)

For `W = bumpW d` let `g(z,t) = |Φ^t z - z| + |H(z)| + |∫_0^t 2W - S|`.  This function is
continuous.  By `closed_action` it vanishes for `t > 0` only if `t = T` and `z` lies on one of the
circles, which are interior to every tube `circTube d r₀ ε`.  So it has a positive lower bound on
the compact set of the `(z,t)` with `z` in the cell and outside the tube, `|p| ≤ K`, `t` in a
compact set of positive times (`exists_gap_tube`), and also for all `z` if `t` stays away from `T`
(`exists_gap_time`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology
open Kinetic (Pos)

namespace NextOrder.Fourth.Rods.R9

variable {d : ℕ}

/-! ### The tube is a neighbourhood of the circles -/

theorem measurable_near : Measurable near := by
  have e : near = fun t : ℝ => t - 6 * ((⌊t / 6 + 1 / 2⌋ : ℤ) : ℝ) := by
    funext t; rw [near, round_eq]
  rw [e]
  have h1 : Measurable fun t : ℝ => ((⌊t / 6 + 1 / 2⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact measurable_id.sub (h1.const_mul 6)

/-- `near` is continuous away from the half-way points. -/
theorem continuousAt_near {t : ℝ} (ht : |near t| < 3) : ContinuousAt near t := by
  have hU : IsOpen {y : ℝ | |y - 6 * round (t / 6)| < 3} :=
    isOpen_lt (by fun_prop) continuous_const
  have h1 : near =ᶠ[𝓝 t] fun y => y - 6 * round (t / 6) := by
    filter_upwards [hU.mem_nhds ht] with y hy
    have h2 := abs_sub_round (y / 6)
    have h3 : |y / 6 - round (t / 6)| < 1 / 2 := by
      have e : y / 6 - round (t / 6) = (y - 6 * round (t / 6)) / 6 := by ring
      rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have : |y - 6 * round (t / 6)| < 3 := hy
      linarith
    have h4 : |((round (y / 6) - round (t / 6) : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt] at h3 ⊢
      rw [abs_le] at h2
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    have h5 : round (y / 6) = round (t / 6) := by
      have : |round (y / 6) - round (t / 6)| < 1 := by exact_mod_cast h4
      have := Int.abs_lt_one_iff.1 this
      omega
    rw [near, h5]
  exact ContinuousAt.congr (by fun_prop) h1.symm

/-- The squares of the coordinates are bounded by `planR`. -/
theorem near_sq_le (x : Pos d) {i : Fin d} (hi : (i : ℕ) < 2) : near (x i) ^ 2 ≤ planR d x := by
  have h := Finset.single_le_sum (f := fun i : Fin d => if (i : ℕ) < 2 then near (x i) ^ 2 else 0)
    (fun j _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ i)
  simp only [hi, ite_true] at h
  exact h

theorem continuousAt_near_coord {x : Pos d} (hx : planR d x < 1) {i : Fin d} (hi : (i : ℕ) < 2) :
    ContinuousAt (fun y : Pos d => near (y i)) x := by
  have h1 : |near (x i)| < 3 := by
    have := near_sq_le x hi
    exact abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  exact ContinuousAt.comp (f := fun y : Pos d => y i) (continuousAt_near h1) (by fun_prop)

theorem continuousAt_planR {x : Pos d} (hx : planR d x < 1) : ContinuousAt (planR d) x := by
  unfold planR
  refine tendsto_finsetSum _ fun i _ => ?_
  split_ifs with hi
  · exact (continuousAt_near_coord hx hi).pow 2
  · exact continuousAt_const

theorem continuousAt_planX {z : Phase d} (hz : planR d z.1 < 1) :
    ContinuousAt (planX (d := d)) z := by
  unfold planX
  refine tendsto_finsetSum _ fun i _ => ?_
  split_ifs with hi
  · have h1 : ContinuousAt (fun z : Phase d => near (z.1 i)) z :=
      ContinuousAt.comp (f := fun z : Phase d => z.1) (continuousAt_near_coord hz hi)
        continuousAt_fst
    exact h1.mul (by fun_prop)
  · exact continuousAt_const

theorem continuous_planP : Continuous (planP (d := d)) := by
  unfold planP
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs <;> fun_prop

/-- The tube is a measurable set. -/
theorem measurableSet_circTube (d : ℕ) (r₀ ε : ℝ) : MeasurableSet (circTube d r₀ ε) := by
  have hR : Measurable fun z : Phase d => planR d z.1 := by
    unfold planR
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_near.comp (by fun_prop)).pow_const 2
    · exact measurable_const
  have hX : Measurable (planX (d := d)) := by
    unfold planX
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_near.comp (by fun_prop : Measurable fun z : Phase d => z.1 i)).mul
        (by fun_prop)
    · exact measurable_const
  have hP : Measurable (planP (d := d)) := continuous_planP.measurable
  have h1 : Measurable fun z : Phase d => |√(planR d z.1) - √r₀| := (hR.sqrt.sub_const _).abs
  have h2 : Measurable fun z : Phase d => |planX z / √(planR d z.1)| := (hX.div hR.sqrt).abs
  have h3 : Measurable fun z : Phase d =>
      |√(planP z - planX z ^ 2 / planR d z.1) - √(FB r₀ / r₀)| :=
    (((hP.sub ((hX.pow_const 2).div hR)).sqrt).sub_const _).abs
  have h4 : MeasurableSet {z : Phase d | ∀ i : Fin d, 2 ≤ (i : ℕ) → |z.2 i| < ε} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (by fun_prop) measurable_const
  exact (measurableSet_lt h1 measurable_const).inter ((measurableSet_lt h2 measurable_const).inter
    ((measurableSet_lt h3 measurable_const).inter h4))

/-- If the momentum has only the first two components, `planP = |p|²`. -/
theorem planP_eq {z : Phase d} (h : ∀ i : Fin d, 2 ≤ (i : ℕ) → z.2 i = 0) :
    planP z = ‖z.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, planP]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · rw [h i (not_lt.1 hi)]; simp

/-- **The circles are interior to the tube.** -/
theorem circTube_mem_nhds {r₀ ε : ℝ} (h0 : 0 < r₀) (h1 : r₀ < 1) (hε : 0 < ε) {z : Phase d}
    (hz : z ∈ shell (bumpW d)) (hR : planR d z.1 = r₀) (hX : planX z = 0)
    (hp : ∀ i : Fin d, 2 ≤ (i : ℕ) → z.2 i = 0) : circTube d r₀ ε ∈ 𝓝 z := by
  have cR : ContinuousAt (fun z : Phase d => planR d z.1) z :=
    ContinuousAt.comp (f := fun z : Phase d => z.1) (continuousAt_planR (hR.trans_lt h1))
      continuousAt_fst
  have cX := continuousAt_planX (hR.trans_lt h1)
  have cP : ContinuousAt (planP (d := d)) z := continuous_planP.continuousAt
  have hs : √(planR d z.1) ≠ 0 := by rw [hR]; exact (Real.sqrt_pos.2 h0).ne'
  have hr : planR d z.1 ≠ 0 := by rw [hR]; exact h0.ne'
  have hP : planP z = FB r₀ / r₀ := by
    have h2 : ‖z.2‖ ^ 2 = bumpW d z.1 := hz
    rw [planP_eq hp, h2, bumpW, hR, FB, mul_div_cancel_left₀ _ h0.ne']
  have c1 : ContinuousAt (fun z : Phase d => |√(planR d z.1) - √r₀|) z :=
    (cR.sqrt.sub continuousAt_const).abs
  have c2 : ContinuousAt (fun z : Phase d => |planX z / √(planR d z.1)|) z :=
    (cX.div cR.sqrt hs).abs
  have c3 : ContinuousAt (fun z : Phase d =>
      |√(planP z - planX z ^ 2 / planR d z.1) - √(FB r₀ / r₀)|) z :=
    ((cP.sub ((cX.pow 2).div cR hr)).sqrt.sub continuousAt_const).abs
  have e1 := c1.eventually_lt_const (u := ε) (by
    dsimp only; rw [hR, sub_self, abs_zero]; exact hε)
  have e2 := c2.eventually_lt_const (u := ε) (by
    dsimp only; rw [hX, zero_div, abs_zero]; exact hε)
  have e3 := c3.eventually_lt_const (u := ε) (by
    dsimp only; rw [hX, hP]; simpa using hε)
  have e4 : ∀ᶠ y in 𝓝 z, ∀ i : Fin d, 2 ≤ (i : ℕ) → |y.2 i| < ε := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : 2 ≤ (i : ℕ)
    · have c4 : ContinuousAt (fun y : Phase d => |y.2 i|) z := by fun_prop
      filter_upwards [c4.eventually_lt_const (u := ε) (by
        dsimp only; rw [hp i hi, abs_zero]; exact hε)]
        with y hy _ using hy
    · exact Eventually.of_forall fun y h => absurd h hi
  filter_upwards [e1, e2, e3, e4] with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ### The gap -/

/-- `|Φ^t z - z| + |H(z)| + |∫_0^t 2W - S|`. -/
noncomputable def gapF (d : ℕ) (S : ℝ) (y : Phase d × ℝ) : ℝ :=
  ‖flow (bumpW d) y.2 y.1 - y.1‖ + |energyH (bumpW d) y.1| +
    |(∫ t in (0 : ℝ)..y.2, 2 * bumpW d (flow (bumpW d) t y.1).1) - S|

theorem continuous_gapF (d : ℕ) (S : ℝ) : Continuous (gapF d S) := by
  have hW := isPotential_bump d
  have hc := (Dyn.isGlobalFlow hW).cont
  have hWc := hW.smooth.continuous
  have h1 : Continuous fun y : Phase d × ℝ => flow (bumpW d) y.2 y.1 :=
    hc.comp (continuous_snd.prodMk continuous_fst)
  have h2 : Continuous fun y : Phase d × ℝ =>
      ∫ t in (0 : ℝ)..y.2, 2 * bumpW d (flow (bumpW d) t y.1).1 := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_snd
    have h3 : Continuous fun q : (Phase d × ℝ) × ℝ => flow (bumpW d) q.2 q.1.1 :=
      hc.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    exact continuous_const.mul (hWc.comp (continuous_fst.comp h3))
  have h4 : Continuous fun y : Phase d × ℝ => energyH (bumpW d) y.1 := by
    unfold energyH
    exact (continuous_snd.comp continuous_fst).norm.pow 2 |>.sub
      (hWc.comp (continuous_fst.comp continuous_fst))
  exact ((h1.sub continuous_fst).norm.add h4.abs).add (h2.sub continuous_const).abs

theorem gapF_nonneg (S : ℝ) (y : Phase d × ℝ) : 0 ≤ gapF d S y := by unfold gapF; positivity

/-- On the shell the action is `∫ 2W`. -/
theorem act_eq_of_shell {z : Phase d} (hz : z ∈ shell (bumpW d)) (t : ℝ) :
    act (bumpW d) t z = ∫ s in (0 : ℝ)..t, 2 * bumpW d (flow (bumpW d) s z).1 := by
  unfold act
  congr 1; funext s
  have h1 := Dyn.energyH_flow (isPotential_bump d) s z
  have h2 : ‖z.2‖ ^ 2 = bumpW d z.1 := hz
  unfold energyH at h1
  linarith

/-- The zeros of `gapF`. -/
theorem of_gapF_eq_zero (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) {z : Phase d} {t : ℝ}
    (ht : 0 < t) (h : gapF d (circS r₀) (z, t) = 0) : z ∈ shell (bumpW d) ∧ t = circT r₀ ∧
      planR d z.1 = r₀ ∧ planX z = 0 ∧ ∀ i : Fin d, 2 ≤ (i : ℕ) → z.2 i = 0 := by
  unfold gapF at h
  dsimp only at h
  have a1 := norm_nonneg (flow (bumpW d) t z - z)
  have a2 := abs_nonneg (energyH (bumpW d) z)
  have a3 := abs_nonneg ((∫ s in (0 : ℝ)..t, 2 * bumpW d (flow (bumpW d) s z).1) - circS r₀)
  have b1 : flow (bumpW d) t z = z :=
    sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  have b2 : energyH (bumpW d) z = 0 := abs_eq_zero.1 (by linarith)
  have b3 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) a3))
  have hz : z ∈ shell (bumpW d) := sub_eq_zero.1 b2
  exact ⟨hz, (closed_action hd hr hz ht b1).2 ((act_eq_of_shell hz t).trans b3)⟩

/-- The closure of a set of points with positions in the cell and `|p| ≤ K` is compact. -/
theorem isCompact_closure_cell (K : ℝ) {A : Set (Phase d)}
    (hA : A ⊆ {z | z.1 ∈ Geom.cell d (.periodic 6) ∧ ‖z.2‖ ≤ K}) : IsCompact (closure A) := by
  have h1 : A ⊆ Metric.closedBall 0 (√d * 6) ×ˢ Metric.closedBall 0 K := fun z hz => by
    obtain ⟨h2, h3⟩ := hA hz
    refine ⟨?_, by simpa using h3⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6),
      ← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖z.1 i‖ ^ 2 ≤ ∑ _i : Fin d, (6 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
          have h4 := h2 i
          rw [Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ h4.1 h4.2.le 2
      _ = d * 6 ^ 2 := by simp
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
    isClosed_closure
      (closure_minimal h1 (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall))

/-- **The gap outside the tube.** -/
theorem exists_gap_tube (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) {J : Set ℝ} (hJ : IsCompact J)
    (hJ0 : J ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∃ c, 0 < c ∧
      ∀ z ∈ (Geom.cell d (.periodic 6) ×ˢ univ) \ circTube d r₀ ε, ‖z.2‖ ≤ K → ∀ t ∈ J,
        c ≤ gapF d (circS r₀) (z, t) := by
  set A : Set (Phase d) :=
    {z | z ∈ (Geom.cell d (.periodic 6) ×ˢ univ) \ circTube d r₀ ε ∧ ‖z.2‖ ≤ K} with hAdef
  have hA : IsCompact (closure A) := isCompact_closure_cell K fun z hz => ⟨hz.1.1.1, hz.2⟩
  obtain ⟨c, h1, h2⟩ := (hA.prod hJ).exists_forall_le' (continuous_gapF d (circS r₀)).continuousOn
    (a := 0) fun y hy => by
      refine lt_of_le_of_ne (gapF_nonneg _ y) fun h0 => ?_
      obtain ⟨hz, -, h3, h4, h5⟩ := of_gapF_eq_zero hd hr (hJ0 hy.2) h0.symm
      have h6 := circTube_mem_nhds (hr.pos.trans hr.lt) hr.lt_one hε hz h3 h4 h5
      obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 hy.1 _ h6
      exact hx'.1.2 hx
  exact ⟨c, h1, fun z hz hK t ht => h2 (z, t) ⟨subset_closure ⟨hz, hK⟩, ht⟩⟩

/-- **The gap for times away from the period.** -/
theorem exists_gap_time (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) {J : Set ℝ} (hJ : IsCompact J)
    (hJ0 : J ⊆ Ioi 0) (hJT : circT r₀ ∉ J) (K : ℝ) : ∃ c, 0 < c ∧
      ∀ z ∈ Geom.cell d (.periodic 6) ×ˢ (univ : Set (Pos d)), ‖z.2‖ ≤ K → ∀ t ∈ J,
        c ≤ gapF d (circS r₀) (z, t) := by
  set A : Set (Phase d) := {z | z ∈ Geom.cell d (.periodic 6) ×ˢ (univ : Set (Pos d)) ∧ ‖z.2‖ ≤ K}
    with hAdef
  have hA : IsCompact (closure A) := isCompact_closure_cell K fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨c, h1, h2⟩ := (hA.prod hJ).exists_forall_le' (continuous_gapF d (circS r₀)).continuousOn
    (a := 0) fun y hy => by
      refine lt_of_le_of_ne (gapF_nonneg _ y) fun h0 => ?_
      obtain ⟨-, h3, -⟩ := of_gapF_eq_zero hd hr (hJ0 hy.2) h0.symm
      exact hJT (h3 ▸ hy.2)
  exact ⟨c, h1, fun z hz hK t ht => h2 (z, t) ⟨subset_closure ⟨hz, hK⟩, ht⟩⟩

end NextOrder.Fourth.Rods.R9
