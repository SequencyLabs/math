module

public import NextOrder.OneTheorem.DefsOrbit
public import NextOrder.Dynamics.Action

/-!
# Short orbits of energy `0` between two points (package C1)

* `exists_isLog`: for small `s` the maps `expR W r y`, `√W(y)/2 ≤ r ≤ 2√W(y)`, `|y| ≤ R`, are
  anti-Lipschitz on the ball `|w| < s`, and `Dyn.expMap W y` has there a measurable inverse
  `lg y`.  This is (T3) of Section 7: polar coordinates around `y`.
* `IsLog.spec`: what `lg y x ≠ 0` means.
* `IsLog.measurable`: the action `Th` and the integrals `Iv` are measurable, and `|Iv| ≤ sup |V|`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {W : Pos d → ℝ}

namespace C1

/-- `Φ^0 = 1`, without any assumption on `W`. -/
theorem flow_zero (W : Pos d → ℝ) (z : Phase d) : flow W 0 z = z := by
  unfold flow
  split_ifs with h
  · exact h.choose_spec.2
  · rfl

theorem expMap_zero (W : Pos d → ℝ) (y : Pos d) : Dyn.expMap W y 0 = y := by
  simp [Dyn.expMap, flow_zero]

theorem expMap_eq (W : Pos d → ℝ) (y w : Pos d) :
    Dyn.expMap W y w = (flow W ‖w‖ (dirz W y w)).1 := rfl

/-- **The anti-Lipschitz bound** `r |w-w'| ≤ |expR W r y w - expR W r y w'|` for short times,
uniformly for `|y| ≤ M'` and for all momenta `r` in an interval `[m, M]`, `m > 0`. -/
theorem exists_anti (hW : IsPotential W) (M' : ℝ) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∀ s ≤ s₀, ∀ y : Pos d, ‖y‖ ≤ M' → ∀ r, m ≤ r → r ≤ M →
      ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s,
        r * ‖w - w'‖ ≤ ‖expR W r y w - expR W r y w'‖ := by
  have hM0 : 0 ≤ M := hm.le.trans hmM
  obtain ⟨C, hC, h1, h2⟩ := Dyn.Seg.exists_second_order hW (max M' M)
  set s₀ : ℝ := min 1 (m / (2 * (C + 1) * (1 + 2 * m))) with hs
  have hs0 : 0 < s₀ := lt_min one_pos (by positivity)
  have hs1 : s₀ ≤ 1 := min_le_left _ _
  have key : ∀ s ≤ s₀, 0 < s → ∀ r, m ≤ r → 2 * C * s * (1 + 2 * r) ≤ r := by
    intro s hs' hsp r h3
    have h4 : s * (2 * (C + 1) * (1 + 2 * m)) ≤ m :=
      (le_div_iff₀ (by positivity)).1 (hs'.trans (min_le_right _ _))
    have h5 : 2 * C * s * (1 + 2 * m) ≤ m := by nlinarith [mul_pos hsp hm]
    have h6 : 4 * C * s ≤ 1 := by
      by_contra hcon
      nlinarith [mul_nonneg hC hsp.le]
    nlinarith
  refine ⟨s₀, ⟨hs0, hs1⟩, fun s hss y hy r hr hrM => ?_⟩
  -- the case `|w'| ≤ |w|`
  have main : ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s, ‖w'‖ ≤ ‖w‖ →
      r * ‖w - w'‖ ≤ ‖expR W r y w - expR W r y w'‖ := by
    intro w hw w' hw' hww
    rw [mem_ball_zero_iff] at hw hw'
    have hsp : 0 < s := (norm_nonneg w).trans_lt hw
    have hr0 : 0 < r := hm.trans_le hr
    have hz : ∀ w : Pos d, ((y, (r / ‖w‖) • w) : Phase d) ∈
        Metric.closedBall (0 : Phase d) (max M' M) := fun w => by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le_max hy ?_
      rw [norm_smul, norm_div, norm_norm, Real.norm_eq_abs, abs_of_pos hr0]
      rcases eq_or_ne w 0 with h0 | h0
      · subst h0; simpa using hM0
      · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]; exact hrM
    refine Dyn.Seg.expMap_aux hC hr0 (key s hss hsp r hr)
      (y := fun t p => (flow W t (y, p)).1 - y - (2 * t) • p) (x := y) (fun w => ?_) hw hww ?_ ?_
    · rcases eq_or_ne w 0 with h0 | h0
      · subst h0; simp [expR]
      · have e : (2 * ‖w‖) • ((r / ‖w‖) • w) = (2 * r) • w := by
          rw [smul_smul]
          congr 1
          have := norm_ne_zero_iff.2 h0
          field_simp
        simp only [expR, e]
        abel
    · exact h2 ‖w‖ ⟨norm_nonneg _, hw.le.trans (hss.trans hs1)⟩ ‖w'‖ ⟨norm_nonneg _, hww⟩ _ (hz w)
    · refine (h1 ‖w'‖ ⟨norm_nonneg _, hw'.le.trans (hss.trans hs1)⟩ _ (hz w) _ (hz w')).trans_eq ?_
      congr 1
      simp [Prod.norm_def]
  intro w hw w' hw'
  rcases le_total ‖w'‖ ‖w‖ with h | h
  · exact main w hw w' hw' h
  · rw [norm_sub_rev w, norm_sub_rev (expR W r y w)]
    exact main w' hw' w hw h

/-- `(y,w) ↦ (y, expMap W y w)` is Borel. -/
theorem measurable_expMap_uncurry (hW : IsPotential W) :
    Measurable fun q : Pos d × Pos d => Dyn.expMap W q.1 q.2 := by
  have h0 : Measurable W := (Dyn.IsPotential.continuous hW).measurable
  have h1 : Measurable fun q : Pos d × Pos d =>
      ((‖q.2‖, (q.1, (√(W q.1) / ‖q.2‖) • q.2)) : ℝ × Phase d) := by fun_prop
  exact ((Dyn.IsPotential.isGlobalFlow hW).cont.measurable.comp h1).fst

end C1

open C1

/-- Short orbits exist, for all sufficiently small times. -/
theorem exists_isLog (hW : IsPotential W) (R : ℝ) : ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) s₀,
    ∃ lg, IsLog W R s lg := by
  have hsq : Continuous fun x => √(W x) := (Dyn.IsPotential.continuous hW).sqrt
  have hK : IsCompact (Metric.closedBall (0 : Pos d) R) := isCompact_closedBall _ _
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' hsq.continuousOn
    (fun x _ => Real.sqrt_pos.2 (hW.pos x))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hsq.continuousOn
  obtain ⟨s₀, hs₀, h⟩ := exists_anti hW R (half_pos hm) (le_max_left (m / 2) (2 * M))
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  have anti : ∀ y, ‖y‖ ≤ R → ∀ r, √(W y) / 2 ≤ r → r ≤ 2 * √(W y) →
      ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s,
        r * ‖w - w'‖ ≤ ‖expR W r y w - expR W r y w'‖ := fun y hy r h1 h2 => by
    have hy' : y ∈ Metric.closedBall (0 : Pos d) R := mem_closedBall_zero_iff.2 hy
    have h3 := hmK y hy'
    have h4 := (le_abs_self _).trans (hM y hy')
    exact h s hs.2 y hy r (by linarith) (le_max_of_le_right (by linarith))
  -- the map `(y,w) ↦ (y, E_y(w))` on `{|y| ≤ R, |w| < s}`
  set S : Set (Pos d × Pos d) := {q | ‖q.1‖ ≤ R ∧ ‖q.2‖ < s} with hS
  have hSm : MeasurableSet S := (measurableSet_le measurable_fst.norm measurable_const).inter
    (measurableSet_lt measurable_snd.norm measurable_const)
  set Ψ : S → Pos d × Pos d := fun q => (q.1.1, Dyn.expMap W q.1.1 q.1.2) with hΨ
  have hΨm : Measurable Ψ := (measurable_fst.comp measurable_subtypeVal).prodMk
    ((measurable_expMap_uncurry hW).comp measurable_subtypeVal)
  have hinj : Function.Injective Ψ := by
    rintro ⟨⟨y, w⟩, hy, hw⟩ ⟨⟨y', w'⟩, hy', hw'⟩ he
    simp only [hΨ, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have h0 := Real.sqrt_pos.2 (hW.pos y)
    have h1 := anti y hy (√(W y)) (by linarith) (by linarith) w (mem_ball_zero_iff.2 hw) w'
      (mem_ball_zero_iff.2 hw')
    rw [expR_sqrt, expR_sqrt, he, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 h0) (norm_nonneg _)
    have h3 : w = w' := sub_eq_zero.1 (norm_eq_zero.1 h2)
    subst h3
    rfl
  have : StandardBorelSpace S := hSm.standardBorel
  have hemb : MeasurableEmbedding Ψ := hΨm.measurableEmbedding hinj
  refine ⟨fun y x => Function.extend Ψ (fun q => q.1.2) 0 (y, x), hs.1, hs.2.trans hs₀.2, anti,
    ?_, fun y hy w hw => ?_, fun y x hyx => ?_⟩
  · exact hemb.measurable_extend (measurable_snd.comp measurable_subtypeVal) measurable_zero
  · exact hinj.extend_apply (fun q : S => q.1.2) 0 ⟨(y, w), hy, mem_ball_zero_iff.1 hw⟩
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨⟨⟨y', w⟩, hy', hw⟩, he⟩
    simp only [hΨ, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    rcases hyx with h1 | h1
    · exact absurd hy' (not_le.2 h1)
    · exact h1 w (mem_ball_zero_iff.2 hw) he

/-- If `lg y x ≠ 0`, then the orbit from `y` with the direction `lg y x` is at `x` at the time
`|lg y x| < s`. -/
theorem IsLog.spec {R s : ℝ} {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) {y x : Pos d}
    (h : lg y x ≠ 0) : ‖y‖ ≤ R ∧ ‖lg y x‖ < s ∧ Dyn.expMap W y (lg y x) = x ∧ x ≠ y := by
  have h1 : ¬(R < ‖y‖ ∨ ∀ w ∈ Metric.ball (0 : Pos d) s, Dyn.expMap W y w ≠ x) :=
    fun h2 => h (hL.out y x h2)
  push Not at h1
  obtain ⟨hy, w, hw, he⟩ := h1
  have h3 : lg y x = w := by rw [← he]; exact hL.inv y hy w hw
  refine ⟨hy, ?_, ?_, ?_⟩
  · rw [h3]; exact mem_ball_zero_iff.1 hw
  · rw [h3, he]
  · rintro rfl
    refine h ?_
    have h4 := hL.inv x hy 0 (Metric.mem_ball_self hL.pos)
    rwa [expMap_zero] at h4

/-- `|lg y x| < s` in all cases. -/
theorem C1.norm_lg_lt {R s : ℝ} {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) (y x : Pos d) :
    ‖lg y x‖ < s := by
  by_cases h : lg y x = 0
  · rw [h, norm_zero]; exact hL.pos
  · exact (hL.spec h).2.1

/-- `∫_0^t V` along the orbit of `z` is continuous in `(z,t)`. -/
theorem C1.continuous_orbInt (hW : IsPotential W) {V : Pos d → ℝ} (hV : Continuous V) :
    Continuous fun q : Phase d × ℝ => orbInt W V q.1 q.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (q : Phase d × ℝ) s => V (flow W s q.1).1) ?_ continuous_snd
  have h2 : Continuous fun q : (Phase d × ℝ) × ℝ => flow W q.2 q.1.1 :=
    (Dyn.IsPotential.isGlobalFlow hW).cont.comp
      (by fun_prop : Continuous fun q : (Phase d × ℝ) × ℝ => (q.2, q.1.1))
  exact hV.comp (continuous_fst.comp h2)

theorem C1.continuous_act (hW : IsPotential W) :
    Continuous fun q : ℝ × Phase d => act W q.1 q.2 := by
  have h : ContDiff ℝ 1 fun q : ℝ × Phase d => act W q.1 q.2 :=
    Dyn.contDiff_act hW (by exact_mod_cast Dyn.IsPotential.contDiffNat hW 2)
  exact h.continuous

theorem C1.measurable_dirz (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) : Measurable fun q : Pos d × Pos d => dirz W q.1 (lg q.1 q.2) := by
  have h0 : Measurable W := (Dyn.IsPotential.continuous hW).measurable
  have hl : Measurable fun q : Pos d × Pos d => lg q.1 q.2 := hL.meas
  have h1 : Measurable fun q : Pos d × Pos d => √(W q.1) / ‖lg q.1 q.2‖ :=
    ((h0.comp measurable_fst).sqrt).div hl.norm
  exact measurable_fst.prodMk (h1.smul hl)

theorem C1.measurable_Th (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) : Measurable (Function.uncurry (Th W lg)) := by
  have hl : Measurable fun q : Pos d × Pos d => ‖lg q.1 q.2‖ := hL.meas.norm
  have h1 : Measurable fun q : Pos d × Pos d => (‖lg q.1 q.2‖, dirz W q.1 (lg q.1 q.2)) :=
    hl.prodMk (measurable_dirz hW hL)
  have h2 := (continuous_act hW).measurable.comp h1
  have h3 : Function.uncurry (Th W lg) = (fun q : ℝ × Phase d => act W q.1 q.2) ∘
      fun q : Pos d × Pos d => (‖lg q.1 q.2‖, dirz W q.1 (lg q.1 q.2)) := funext fun q => by
    simp only [Function.uncurry, Function.comp, Th]
  rw [h3]
  exact h2

theorem C1.measurable_Iv (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {V : Pos d → ℝ} (hV : Continuous V) :
    Measurable (Function.uncurry (Iv W V lg)) := by
  have hl : Measurable fun q : Pos d × Pos d => ‖lg q.1 q.2‖ := hL.meas.norm
  have h1 : Measurable fun q : Pos d × Pos d => (dirz W q.1 (lg q.1 q.2), ‖lg q.1 q.2‖) :=
    (measurable_dirz hW hL).prodMk hl
  exact Measurable.comp (g := fun q : Phase d × ℝ => orbInt W V q.1 q.2)
    (continuous_orbInt hW hV).measurable h1

theorem C1.abs_Iv_le {R s : ℝ} {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) {V : Pos d → ℝ}
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (y x : Pos d) : |Iv W V lg y x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h1 : ‖∫ s in (0 : ℝ)..‖lg y x‖, V (flow W s (dirz W y (lg y x))).1‖ ≤
      C * |‖lg y x‖ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hC _
  rw [sub_zero, abs_norm, Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_of_le_one_right hC0 ((norm_lg_lt hL y x).le.trans hL.le_one))

/-- Measurability and bounds of the action and of the integral of `V`. -/
theorem IsLog.measurable (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) : Measurable (Function.uncurry (Th W lg)) ∧
      ∀ V : Pos d → ℝ, Continuous V → Measurable (Function.uncurry (Iv W V lg)) ∧
        ∀ C : ℝ, (∀ x, |V x| ≤ C) → ∀ y x, |Iv W V lg y x| ≤ C :=
  ⟨measurable_Th hW hL, fun _ hV => ⟨measurable_Iv hW hL hV, fun _ hC => abs_Iv_le hL hC⟩⟩

end NextOrder.OneTheorem.Upper
