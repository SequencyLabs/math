import Results.DiluteGas.Defs
import D69N.Route.ReadingAverage

/-! Background potential (package C1 of `notes/C/PLAN.md`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- `1/|y - z|` is integrable in `z` over every bounded set. -/
theorem integrableOn_inv_norm_sub {S : Set E3} (hb : Bornology.IsBounded S) (y : E3) :
    IntegrableOn (fun z => 1 / ‖y - z‖) S := by
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  exact (integrableOn_inv_dist r y).mono_set hr

/-- Cutting the singularity of the potential off at distance `ε` changes it by at most `2πε²`. -/
theorem abs_bg_sub_cut_le {S : Set E3} (hb : Bornology.IsBounded S)
    {ε : ℝ} (hε : 0 < ε) (y : E3) :
    |bg S y - ∫ z in S, 1 / max ‖y - z‖ ε| ≤ 2 * Real.pi * ε ^ 2 := by
  have hcut : IntegrableOn (fun z => 1 / max ‖y - z‖ ε) S := by
    refine Measure.integrableOn_of_bounded (M := 1 / ε) hb.measure_lt_top.ne
      (by fun_prop : Measurable fun z => 1 / max ‖y - z‖ ε).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hε (le_max_right _ _)
  have h1 := integrableOn_inv_norm_sub hb y
  obtain ⟨hn, hn2⟩ := D69N.S4b.integral_near hε
  have hn' := hn.comp_sub_left y
  have hval : ∫ z, (if ‖y - z‖ < ε then 1 / ‖y - z‖ else 0) = 2 * Real.pi * ε ^ 2 := by
    rw [← hn2]
    exact integral_sub_left_eq_self (fun z : E3 => if ‖z‖ < ε then 1 / ‖z‖ else 0) volume y
  have hne : ∀ᵐ z : E3, z ≠ y := by
    simp [ae_iff, measure_singleton]
  have hbd : ∀ᵐ z ∂volume.restrict S, ‖1 / ‖y - z‖ - 1 / max ‖y - z‖ ε‖
      ≤ (if ‖y - z‖ < ε then 1 / ‖y - z‖ else 0) := by
    refine ae_restrict_of_ae (hne.mono fun z hz => ?_)
    have hpos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.symm)
    split_ifs with h
    · rw [max_eq_right h.le, Real.norm_of_nonneg]
      · have : (0 : ℝ) ≤ 1 / ε := by positivity
        linarith
      · exact sub_nonneg.2 (one_div_le_one_div_of_le hpos h.le)
    · rw [max_eq_left (not_lt.1 h), sub_self, norm_zero]
  rw [bg, ← integral_sub h1 hcut, ← Real.norm_eq_abs, ← hval]
  refine (norm_integral_le_of_norm_le hn'.integrableOn hbd).trans ?_
  refine setIntegral_le_integral hn' (.of_forall fun z => ?_)
  dsimp only [Pi.zero_apply]
  split_ifs <;> positivity

/-- The potential of a bounded measurable background is continuous. -/
theorem continuous_bg {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S) :
    Continuous (bg S) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hcut : ∀ ε > (0 : ℝ), Continuous fun y => ∫ z in S, 1 / max ‖y - z‖ ε := by
    intro ε hε
    refine continuous_of_dominated (bound := fun _ => 1 / ε) (fun y => ?_) (fun y => ?_)
      (integrable_const _) (.of_forall fun z => ?_)
    · exact (by fun_prop : Measurable fun z => 1 / max ‖y - z‖ ε).aestronglyMeasurable
    · refine .of_forall fun z => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le hε (le_max_right _ _)
    · exact continuous_const.div ((continuous_id.sub continuous_const).norm.max continuous_const)
        fun y => (lt_max_of_lt_right hε).ne'
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.1 hu
  have htend : Tendsto (fun ε : ℝ => 2 * Real.pi * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 2 * Real.pi * ε ^ 2) (𝓝 0) (𝓝 (2 * Real.pi * 0 ^ 2)) :=
      (by fun_prop : Continuous fun ε : ℝ => 2 * Real.pi * ε ^ 2).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεδ, hε⟩ := ((htend.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  refine ⟨_, hcut ε hε, fun y => hδu ?_⟩
  rw [Real.dist_eq]
  exact (abs_bg_sub_cut_le hb hε y).trans_lt hεδ

/-- The potential of a bounded background vanishes at infinity. -/
theorem tendsto_bg {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S) :
    Tendsto (bg S) (Bornology.cobounded E3) (𝓝 0) := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have h1 : Tendsto (fun y : E3 => ‖y‖ - r) (Bornology.cobounded E3) atTop :=
    tendsto_atTop_add_const_right _ (-r) (tendsto_norm_cobounded_atTop (E := E3))
  have h2 : Tendsto (fun y : E3 => volume.real S / (‖y‖ - r)) (Bornology.cobounded E3) (𝓝 0) :=
    h1.const_div_atTop _
  refine squeeze_zero' (.of_forall fun y => ?_) ?_ h2
  · exact integral_nonneg fun z => by positivity
  · filter_upwards [h1.eventually_gt_atTop 0] with y hy
    have hbd : ∀ z ∈ S, ‖1 / ‖y - z‖‖ ≤ 1 / (‖y‖ - r) := by
      intro z hz
      have hz' : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 (hr hz)
      rw [Real.norm_of_nonneg (by positivity)]
      refine one_div_le_one_div_of_le hy ?_
      have := norm_sub_norm_le y z
      linarith
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) hb.measure_lt_top hbd
    rw [div_eq_mul_one_div, mul_comm]
    exact (le_abs_self _).trans this

/-- `potential N 1` is the Jellium energy `U_S` of the ball. -/
theorem potential_eq_jell (N : ℕ) (x : Pos N) : potential N 1 x = jell (droplet N 1) x := by
  simp only [potential, jell, coul, bg]
  ring

/-- Twice the sum over pairs `i < j` of a symmetric function is the sum over pairs `i ≠ j`. -/
theorem two_mul_sum_pairs {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j, if i = j then 0 else f i j := by
  have h : ∀ i j : Fin N, (if i = j then 0 else f i j)
      = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, hf i j]
  simp only [h, Finset.sum_add_distrib, Finset.sum_filter]
  rw [two_mul]
  congr 1
  exact Finset.sum_comm

/-- The repulsion does not depend on the numbering of the particles. -/
theorem coul_comp_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (x : Pos N) : coul (x ∘ π) = coul x := by
  have key : ∀ x : Pos N, 2 * coul x
      = ∑ i, ∑ j, if i = j then 0 else 1 / ‖x i - x j‖ := fun x =>
    two_mul_sum_pairs _ fun i j => by rw [norm_sub_rev]
  have h : 2 * coul (x ∘ π) = 2 * coul x := by
    rw [key, key, ← Equiv.sum_comp π fun i => ∑ j, if i = j then 0 else 1 / ‖x i - x j‖]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp π fun j => if π i = j then 0 else 1 / ‖x (π i) - x j‖]
    simp [π.injective.eq_iff]
  linarith

theorem jell_comp_perm (S : Set E3) {N : ℕ} (π : Equiv.Perm (Fin N)) (x : Pos N) :
    jell S (x ∘ π) = jell S x := by
  have h : ∑ i, bg S ((x ∘ π) i) = ∑ i, bg S (x i) := Equiv.sum_comp π fun i => bg S (x i)
  rw [jell, jell, coul_comp_perm, h]

/-- The Coulomb energy of a test function is an absolutely convergent integral. -/
theorem integrable_jell {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S) {N : ℕ}
    {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ) : Integrable fun x => jell S x * ‖ψ x‖ ^ 2 := by
  have hc : Continuous ψ := hψ.1.continuous
  have hpair : ∀ i j : Fin N, i ≠ j → Integrable fun x : Pos N => ‖ψ x‖ ^ 2 / ‖x i - x j‖ :=
    fun i j hij => by
      have hd : ∀ a, Continuous (partialDeriv ψ i a) := fun a =>
        (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdc : ∀ a, HasCompactSupport (partialDeriv ψ i a) := fun a =>
        hψ.2.fderiv_apply (𝕜 := ℝ) _
      exact (D69N.coulomb_pair_le_of_contDiff ψ (hψ.1.of_le (by simp)) i j hij
        (hc.memLp_of_hasCompactSupport hψ.2)
        (fun a => (hd a).memLp_of_hasCompactSupport (hdc a))).1
  have hbg := continuous_bg hm hb
  have hrest : Integrable fun x : Pos N =>
      (-∑ i, bg S (x i) + (∫ y in S, bg S y) / 2) * ‖ψ x‖ ^ 2 :=
    (by fun_prop : Continuous fun x : Pos N =>
        (-∑ i, bg S (x i) + (∫ y in S, bg S y) / 2) * ‖ψ x‖ ^ 2)
      |>.integrable_of_hasCompactSupport
      (hψ.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  have hsum : Integrable fun x : Pos N =>
      (∑ i : Fin N, ∑ j : Fin N with i < j, ‖ψ x‖ ^ 2 / ‖x i - x j‖)
        + (-∑ i, bg S (x i) + (∫ y in S, bg S y) / 2) * ‖ψ x‖ ^ 2 :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      hpair i j (Finset.mem_filter.1 hj).2.ne).add hrest
  refine hsum.congr (.of_forall fun x => ?_)
  have h2 : ∑ i : Fin N, ∑ j : Fin N with i < j, ‖ψ x‖ ^ 2 / ‖x i - x j‖
      = coul x * ‖ψ x‖ ^ 2 := by
    simp only [coul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h2, jell]
  ring

/-- `P - U` is a sum of one-particle terms. -/
theorem ext_sub_potential (N : ℕ) (x : Pos N) :
    ext N x - potential N 1 x = ∑ i, (2 * Real.pi / 3 * ‖x i‖ ^ 2
      - 2 * Real.pi * radius N 1 ^ 2 + bg (droplet N 1) (x i)) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, potential_eq_jell, ext, confined, jell, coul]
  ring

/-- On the closed ball `P` equals `U`. -/
theorem ext_eq {N : ℕ} {x : Pos N} (hx : ∀ i, ‖x i‖ ≤ radius N 1) :
    ext N x = potential N 1 x := by
  rw [← sub_eq_zero, ext_sub_potential]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [bg, droplet, integral_inv_dist (radius_pos (Fin.pos i) one_pos) (hx i)]
  ring

/-- Outside the ball the potential of the background is that of a point charge `N`. -/
theorem bg_droplet_of_lt {N : ℕ} (hN : 1 ≤ N) {y : E3} (hy : radius N 1 < ‖y‖) :
    bg (droplet N 1) y = 4 * Real.pi * radius N 1 ^ 3 / 3 / ‖y‖ := by
  have hR := radius_pos hN one_pos
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hR.trans hy)
  rw [← D69N.K8.integral_ballFun_of_le hy0 hR hy.le, bg, droplet,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [D69N.K8.ballFun, Set.indicator, Metric.mem_ball]

/-- (0.1) of the proof. -/
theorem le_ext {N : ℕ} (x : Pos N) :
    potential N 1 x + 2 * Real.pi / 3 * ∑ i, max (‖x i‖ - radius N 1) 0 ^ 2 ≤ ext N x := by
  rw [← le_sub_iff_add_le', ext_sub_potential, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hN : 1 ≤ N := Fin.pos i
  have hR := radius_pos hN one_pos
  rcases le_or_gt ‖x i‖ (radius N 1) with h | h
  · rw [max_eq_right (sub_nonpos.2 h), bg, droplet, integral_inv_dist hR h]
    exact le_of_eq (by ring)
  · rw [max_eq_left (sub_nonneg.2 h.le), bg_droplet_of_lt hN h]
    set R := radius N 1
    set r := ‖x i‖
    have hr : 0 < r := hR.trans h
    have e : 2 * Real.pi / 3 * r ^ 2 - 2 * Real.pi * R ^ 2 + 4 * Real.pi * R ^ 3 / 3 / r
        - 2 * Real.pi / 3 * (r - R) ^ 2 = 2 * Real.pi / 3 * (r - R) ^ 2 * (2 * R) / r := by
      field_simp
      ring
    have : 0 ≤ 2 * Real.pi / 3 * (r - R) ^ 2 * (2 * R) / r := by positivity
    linarith

/-- Mean over a ball, for one unit charge. -/
theorem ball_mean_one {r : ℝ} (hr : 0 < r) (y z : E3) (hyz : y ≠ z) :
    (∫ u in Metric.ball y r, 1 / ‖u - z‖) / (4 * Real.pi / 3 * r ^ 3)
      = 1 / ‖y - z‖ - (if ‖y - z‖ < r then
          1 / ‖y - z‖ - 3 / (2 * r) + ‖y - z‖ ^ 2 / (2 * r ^ 3) else 0) := by
  have h0 : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
  have e : ∫ u in Metric.ball y r, 1 / ‖u - z‖ = ∫ w, D69N.K8.ballFun r (z - y) w := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_add_right_eq_self ((Metric.ball y r).indicator fun u => 1 / ‖u - z‖) y]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hw : ‖w + y - z‖ = ‖z - y - w‖ := by
      rw [norm_sub_rev (z - y)]
      congr 1
      abel
    simp only [D69N.K8.ballFun, Set.indicator, Metric.mem_ball, dist_eq_norm,
      add_sub_cancel_right, hw]
  have hn : ‖y - z‖ = ‖z - y‖ := norm_sub_rev _ _
  have ht : 0 < ‖z - y‖ := norm_pos_iff.2 h0
  rw [e, hn]
  split_ifs with h
  · rw [D69N.K8.integral_ballFun_of_ge h0 h.le]
    field_simp
    ring
  · rw [D69N.K8.integral_ballFun_of_le h0 hr (not_lt.1 h), sub_zero]
    field_simp

end Results.DiluteGas
