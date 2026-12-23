module

public import NextOrder.Locality.Smooth
public import NextOrder.Locality.Main

/-!
# Periodic approximations of a density on the whole space (Section 7, Step 1)

`ρ > 0` is smooth with `√ρ ∈ H¹(ℝ^d)`.  For `R ≥ 1` let `ϑ = 1` for `|x| ≤ 2R`, `ϑ = 0` for `|x| ≥
4R`, `|∇ϑ| ≤ 1/R`, and let `u = ϑ √ρ + (1 - ϑ) R^{-d}` on the cell `[-4R,4R)^d`, continued with
period `8R`. Then `u²` agrees with `ρ` for `|x| ≤ 2R`, its tail per cell tends to `0`, and its
gradient term tends to `P(ρ)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Loc

variable {d : ℕ}

theorem IsHole.pd_eq_on_cell {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    {φ : Pos d → ℝ} {r : ℝ} (hQ : IsTiling v Q) (h : IsHole v φ r) (hb : Metric.ball 0 r ⊆ Q)
    {x : Pos d} (hx : x ∈ Q) (j : Fin d) : pd (periodize v φ) j x = pd φ j x := by
  by_cases h1 : ‖x‖ < r
  · have h2 : ‖x + v 0‖ < r := by simpa using h1
    rw [h.pd_periodize_eq h2]; simp
  · have h2 : ∀ a, φ (x + v a) = 0 := fun a => by
      by_contra h3
      have h4 := hb (mem_ball_zero_iff.2 (h.norm_lt h3))
      have h5 : a = 0 := (hQ.existsUnique x).unique h4 (by simpa using hx)
      subst h5
      exact h1 (by simpa using h.norm_lt h3)
    have h3 : φ x = 0 := by simpa using h2 0
    rw [pd_eq_zero_of_min h.periodize_nonneg (periodize_eq_zero h2), pd_eq_zero_of_min h.nonneg h3]

theorem volume_cell {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    volume (cell d Λ) = ENNReal.ofReal (Λ ^ d) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (s := Set.pi univ fun _ : Fin d => Ico (-Λ / 2) (Λ / 2))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  have e : cell d Λ = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.pi univ fun _ : Fin d => Ico (-Λ / 2) (Λ / 2)) := by
    ext x; simp [cell, Set.mem_pi]
  rw [e]
  refine h.trans ?_
  rw [Real.volume_pi_Ico]
  have : Λ / 2 - -Λ / 2 = Λ := by ring
  simp [this, ENNReal.ofReal_pow hΛ]

/-- The integral of an integrable function over `|x| > r` tends to `0`. -/
theorem tendsto_lintegral_far {f : Pos d → ℝ≥0∞} (hf : Measurable f) (hi : ∫⁻ x, f x ≠ ⊤) :
    Tendsto (fun r : ℝ => ∫⁻ x in {x : Pos d | r < ‖x‖}, f x) atTop (𝓝 0) := by
  have hS : ∀ r : ℝ, MeasurableSet {x : Pos d | r < ‖x‖} := fun r =>
    measurableSet_lt measurable_const measurable_norm
  simp_rw [← lintegral_indicator (hS _)]
  rw [← lintegral_zero (α := Pos d) (μ := volume)]
  refine tendsto_lintegral_filter_of_dominated_convergence f (.of_forall fun r => ?_)
    (.of_forall fun r => .of_forall fun x => indicator_le_self _ _ _) hi (.of_forall fun x => ?_)
  · exact hf.indicator (hS r)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖x‖] with r hr
    rw [indicator_of_notMem]
    simpa using hr

section OneScale

variable {ρ : Pos d → ℝ} {R : ℝ}

/-- The approximation at one scale `R ≥ 1`. -/
theorem exists_approx_scale (hρs : ContDiff ℝ ∞ ρ) (hρ0 : ∀ x, 0 < ρ x) (hR : 1 ≤ R) :
    ∃ u : Pos d → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, 0 < u x) ∧
      (∀ (a : Fin d → ℤ) x, u (x + latt (8 * R) a) = u x) ∧
      (∀ x, ‖x‖ ≤ 2 * R → u x = √(ρ x)) ∧
      (∀ x ∈ cell d (8 * R), u x ^ 2 ≤ max (ρ x) ((R ^ d)⁻¹ ^ 2)) ∧
      ∀ x ∈ cell d (8 * R), gradSq u x ≤
        2 * gradSq (fun y => √(ρ y)) x + 2 / R ^ 2 * (ρ x + (R ^ d)⁻¹ ^ 2) := by
  have hR0 : 0 < R := by linarith
  have hΛ : 0 < 8 * R := by linarith
  have hQ := isTiling_latt (d := d) hΛ
  obtain ⟨θ, t1, t2, t3, t4, t5⟩ := exists_bump (d := d) (β := 1) (m := 1) (R := 2 * R) (ε := 1)
    one_pos one_pos (by linarith) one_pos
  set v := latt (d := d) (8 * R) with hv
  set w : Pos d → ℝ := fun x => √(ρ x) with hw
  have hws : ContDiff ℝ ∞ w := contDiff_sqrt hρs hρ0
  have hw0 : ∀ x, 0 < w x := fun x => Real.sqrt_pos.2 (hρ0 x)
  set c : ℝ := (R ^ d)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have sep : ∀ a, a ≠ 0 → 2 * (4 * R) ≤ ‖v a‖ := fun a ha => by
    have := le_norm_latt hΛ ha; linarith
  have h1 : IsHole v θ (4 * R) :=
    ⟨t1, fun x => (t2 x).1, fun x hx => t4 x (by linarith), sep⟩
  have h2 : IsHole v (fun x => θ x * w x) (4 * R) :=
    ⟨t1.mul hws, fun x => mul_nonneg (t2 x).1 (hw0 x).le,
      fun x hx => by rw [t4 x (by linarith), zero_mul], sep⟩
  have hb : Metric.ball (0 : Pos d) (4 * R) ⊆ cell d (8 * R) := by
    have := ball_subset_cell (d := d) (Λ := 8 * R) (R := 2 * R) (by linarith)
    rwa [show 2 * (2 * R) = 4 * R by ring] at this
  let u : Pos d → ℝ := fun x => periodize v (fun x => θ x * w x) x + c * (1 - periodize v θ x)
  have s1 := h1.contDiff_periodize hQ
  have s2 := h2.contDiff_periodize hQ
  have hus : ContDiff ℝ ∞ u := s2.add (contDiff_const.mul (contDiff_const.sub s1))
  have hper : ∀ (a : Fin d → ℤ) x, u (x + v a) = u x := fun a x => by
    simp only [u, periodize_add]
  have hcell : ∀ x ∈ cell d (8 * R), u x = θ x * w x + c * (1 - θ x) := fun x hx => by
    simp only [u]; rw [(h1.eq_on_cell hQ hb hx).1, (h2.eq_on_cell hQ hb hx).1]
  refine ⟨u, hus, fun x => ?_, hper, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, -⟩ := hQ.existsUnique x
    rw [← hper a x, hcell _ ha]
    have b1 := t2 (x + v a)
    have b2 := hw0 (x + v a)
    rcases b1.1.eq_or_lt with h | h
    · rw [← h]; simpa using hc0
    · have := mul_pos h b2
      have := mul_nonneg hc0.le (sub_nonneg.2 b1.2)
      linarith
  · rw [hcell x (hb (mem_ball_zero_iff.2 (by linarith))), t3 x (by linarith)]
    simp only [hw]; ring
  · rw [hcell x hx]
    have b1 := t2 x
    have b2 := (hw0 x).le
    have b3 : w x ^ 2 = ρ x := Real.sq_sqrt (hρ0 x).le
    have b4 : (θ x * w x + c * (1 - θ x)) ^ 2 ≤ θ x * w x ^ 2 + (1 - θ x) * c ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg b1.1 (sub_nonneg.2 b1.2)) (sq_nonneg (w x - c))]
    refine b4.trans ?_
    rw [b3]
    calc θ x * ρ x + (1 - θ x) * c ^ 2
        ≤ θ x * max (ρ x) (c ^ 2) + (1 - θ x) * max (ρ x) (c ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) b1.1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.2 b1.2))
      _ = _ := by ring
  · have b1 := t2 x
    have b3 : w x ^ 2 = ρ x := Real.sq_sqrt (hρ0 x).le
    have dif : ∀ {f : Pos d → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f x := fun hf =>
      hf.differentiable (by simp) x
    have e1 : ∀ j, pd u j x = θ x * pd w j x + (w x - c) * pd θ j x := fun j => by
      have e2 : pd u j x =
          pd (periodize v fun x => θ x * w x) j x - c * pd (periodize v θ) j x := by
        have h3 := ((dif s2).hasFDerivAt.add
          (((dif s1).hasFDerivAt.const_sub 1).const_mul c)).fderiv
        have h4 : pd u j x = (fderiv ℝ (periodize v fun x => θ x * w x) x +
            c • -fderiv ℝ (periodize v θ) x) (EuclideanSpace.single j 1) :=
          congrArg (fun L : Pos d →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h3
        rw [h4]
        simp [pd, sub_eq_add_neg]
      rw [e2, h1.pd_eq_on_cell hQ hb hx, h2.pd_eq_on_cell hQ hb hx]
      have h5 := ((dif t1).hasFDerivAt.mul (dif hws).hasFDerivAt).fderiv
      have h6 : pd (fun x => θ x * w x) j x = (θ x • fderiv ℝ w x + w x • fderiv ℝ θ x)
          (EuclideanSpace.single j 1) :=
        congrArg (fun L : Pos d →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h5
      rw [h6]
      simp only [pd, add_apply, smul_apply, smul_eq_mul]; ring
    have e3 : gradSq θ x ≤ 1 / R ^ 2 := by
      refine (gradSq_le_norm θ x).trans ((pow_le_pow_left₀ (norm_nonneg _) (t5 x) 2).trans
        (le_of_eq ?_))
      rw [div_pow]; field_simp; norm_num
    have e4 : gradSq u x ≤ 2 * gradSq w x + 2 * (w x - c) ^ 2 * gradSq θ x := by
      simp only [gradSq, e1]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have b5 : θ x ^ 2 * pd w j x ^ 2 ≤ pd w j x ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ b1.1 b1.2)
      nlinarith [sq_nonneg (θ x * pd w j x - (w x - c) * pd θ j x)]
    have e5 : (w x - c) ^ 2 ≤ ρ x + c ^ 2 := by
      rw [← b3]; nlinarith [mul_pos (hw0 x) hc0]
    refine e4.trans (add_le_add le_rfl ?_)
    have e6 : 0 ≤ ρ x + c ^ 2 := by have := hρ0 x; positivity
    calc 2 * (w x - c) ^ 2 * gradSq θ x ≤ 2 * (ρ x + c ^ 2) * (1 / R ^ 2) := by
          have := gradSq_nonneg θ x
          gcongr
      _ = _ := by ring

end OneScale

/-- **Step 1 of Section 7.**  Periodic, smooth, positive functions `u_R`, `R ≥ 1`, with the period
`8R`, such that `u_R² = ρ` for `|x| ≤ 2R`, with the bound (7.1) for the gradient, tails that tend to
`0`, and `P(u_R²) → P(ρ)`. -/
theorem exists_periodic_approx {ρ : Pos d → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρ0 : ∀ x, 0 < ρ x) {M : ℝ}
    (hM : ∀ x, ρ x ≤ M) (hρ : IsH1Density ρ) :
    ∃ u : ℝ → Pos d → ℝ, (∀ R ≥ 1, ContDiff ℝ ∞ (u R) ∧ (∀ x, 0 < u R x) ∧
        (∀ x, u R x ^ 2 ≤ max M 1) ∧ (∀ (a : Fin d → ℤ) x, u R (x + latt (8 * R) a) = u R x) ∧
        (∀ x, ‖x‖ ≤ 2 * R → u R x ^ 2 = ρ x)) ∧
      (∃ E : ℝ, ∀ R ≥ 1, ∀ r : ℝ,
        ∫⁻ x in cell d (8 * R) ∩ {x | r < ‖x‖}, ENNReal.ofReal (gradSq (u R) x) ≤
          2 * (∫⁻ x in {x | r < ‖x‖}, ENNReal.ofReal (gradSq (fun y => √(ρ y)) x)) +
            ENNReal.ofReal (E / R ^ 2)) ∧
      Tendsto (fun R => tailPer (8 * R) R (fun x => u R x ^ 2) + tail R ρ) atTop (𝓝 0) ∧
      Tendsto (fun R => (gradOn (cell d (8 * R)) fun x => u R x ^ 2).toReal) atTop
        (𝓝 (gradCost ρ).toReal) := by
  classical
  choose! u hu using fun (R : ℝ) (hR : 1 ≤ R) => exists_approx_scale (d := d) hρs hρ0 hR
  set w : Pos d → ℝ := fun x => √(ρ x) with hw
  have hws : ContDiff ℝ ∞ w := contDiff_sqrt hρs hρ0
  have ew : ρ = fun x => w x ^ 2 := funext fun x => (Real.sq_sqrt (hρ0 x).le).symm
  have hw0 : ∀ x, 0 ≤ w x := fun x => Real.sqrt_nonneg _
  have mg : Measurable fun x => ENNReal.ofReal (gradSq w x) :=
    (continuous_gradSq hws).measurable.ennreal_ofReal
  have hP : gradCost ρ = ∫⁻ x, ENNReal.ofReal (gradSq w x) := by
    rw [← (isLatDensity_triv hρ).2, ew, gradOn_sq hws hw0, Measure.restrict_univ]
  have hPf : ∫⁻ x, ENNReal.ofReal (gradSq w x) ≠ ⊤ := hP ▸ hρ.gradCost_lt_top.ne
  set m := ∫⁻ x, ENNReal.ofReal (ρ x) with hm
  have hmf : m ≠ ⊤ := hρ.mass_lt_top.ne
  set T : ℝ → ℝ≥0∞ := fun r => ∫⁻ x in {x : Pos d | r < ‖x‖}, ENNReal.ofReal (gradSq w x) with hT
  have hT0 : Tendsto T atTop (𝓝 0) := tendsto_lintegral_far mg hPf
  have hTf : ∀ r, T r ≠ ⊤ := fun r => ne_top_of_le_ne_top hPf (setLIntegral_le_lintegral _ _)
  -- the mass term and the volume of the cell
  have mass : ∀ R ≥ 1, ∀ S : Set (Pos d),
      ∫⁻ x in cell d (8 * R) ∩ S, ENNReal.ofReal (ρ x + (R ^ d)⁻¹ ^ 2) ≤
        ENNReal.ofReal (m.toReal + 8 ^ d) := fun R hR S => by
    have hR0 : (0 : ℝ) < R := by linarith
    simp_rw [fun x => ENNReal.ofReal_add (hρ0 x).le (show (0 : ℝ) ≤ (R ^ d)⁻¹ ^ 2 by positivity)]
    rw [lintegral_add_right _ measurable_const, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by positivity), ENNReal.ofReal_toReal hmf, setLIntegral_const]
    refine add_le_add (setLIntegral_le_lintegral _ _) ?_
    refine (mul_le_mul_right (measure_mono inter_subset_left) _).trans ?_
    rw [volume_cell (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (R ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR)
    have h2 : (R ^ d)⁻¹ ^ 2 * (8 * R) ^ d = 8 ^ d * (R ^ d)⁻¹ := by
      rw [mul_pow]; field_simp
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) h1
  set E : ℝ := 2 * (m.toReal + 8 ^ d) with hE
  have hE0 : 0 ≤ E := by positivity
  -- the bound (7.1)
  have h71 : ∀ R ≥ 1, ∀ r : ℝ,
      ∫⁻ x in cell d (8 * R) ∩ {x | r < ‖x‖}, ENNReal.ofReal (gradSq (u R) x) ≤
        2 * T r + ENNReal.ofReal (E / R ^ 2) := fun R hR r => by
    have hR0 : (0 : ℝ) < R := by linarith
    have hS : MeasurableSet (cell d (8 * R) ∩ {x : Pos d | r < ‖x‖}) :=
      (measurableSet_cell _).inter (measurableSet_lt measurable_const measurable_norm)
    calc ∫⁻ x in cell d (8 * R) ∩ {x | r < ‖x‖}, ENNReal.ofReal (gradSq (u R) x)
        ≤ ∫⁻ x in cell d (8 * R) ∩ {x | r < ‖x‖}, (2 * ENNReal.ofReal (gradSq w x) +
            ENNReal.ofReal (2 / R ^ 2) * ENNReal.ofReal (ρ x + (R ^ d)⁻¹ ^ 2)) := by
          refine setLIntegral_mono' hS fun x hx => ?_
          have h1 := (hu R hR).2.2.2.2.2 x hx.1
          have h2 := gradSq_nonneg w x
          have h3 : 0 ≤ ρ x + (R ^ d)⁻¹ ^ 2 := by have := hρ0 x; positivity
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal h1
      _ = 2 * (∫⁻ x in cell d (8 * R) ∩ {x | r < ‖x‖}, ENNReal.ofReal (gradSq w x)) +
            ENNReal.ofReal (2 / R ^ 2) *
              ∫⁻ x in cell d (8 * R) ∩ {x | r < ‖x‖}, ENNReal.ofReal (ρ x + (R ^ d)⁻¹ ^ 2) := by
          rw [lintegral_add_left (mg.const_mul _), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ 2 * T r + ENNReal.ofReal (2 / R ^ 2) * ENNReal.ofReal (m.toReal + 8 ^ d) :=
          add_le_add (mul_le_mul_right (lintegral_mono_set inter_subset_right) _)
            (mul_le_mul_right (mass R hR _) _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [hE]; ring
  have hER : Tendsto (fun R : ℝ => ENNReal.ofReal (E / R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => E / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using ENNReal.tendsto_ofReal h1
  have hhalf : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  refine ⟨u, fun R hR => ?_, ⟨E, h71⟩, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, -⟩ := hu R hR
    refine ⟨a1, a2, fun x => ?_, a3, fun x hx => by rw [a4 x hx, Real.sq_sqrt (hρ0 x).le]⟩
    obtain ⟨a, ha, -⟩ := (isTiling_latt (d := d) (Λ := 8 * R) (by linarith)).existsUnique x
    rw [← a3 a x]
    refine (a5 _ ha).trans (max_le_max (hM _) (pow_le_one₀ (by positivity) ?_))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  · -- the tails
    have b1 : ∀ R ≥ 1, tailOn (cell d (8 * R)) R (fun x => u R x ^ 2) ≤
        2 * T (R / 2) + ENNReal.ofReal (E / R ^ 2) + ENNReal.ofReal (E / R ^ 2) := fun R hR => by
      have hR0 : (0 : ℝ) < R := by linarith
      obtain ⟨a1, a2, -, -, a5, -⟩ := hu R hR
      rw [tailOn_sq a1 fun x => (a2 x).le]
      refine add_le_add (h71 R hR _) ?_
      have hS : MeasurableSet (cell d (8 * R) ∩ {x : Pos d | R / 2 < ‖x‖}) :=
        (measurableSet_cell _).inter (measurableSet_lt measurable_const measurable_norm)
      calc ∫⁻ x in cell d (8 * R) ∩ {x | R / 2 < ‖x‖}, ENNReal.ofReal (u R x ^ 2 / R ^ 2)
          ≤ ∫⁻ x in cell d (8 * R) ∩ {x | R / 2 < ‖x‖},
              ENNReal.ofReal (1 / R ^ 2) * ENNReal.ofReal (ρ x + (R ^ d)⁻¹ ^ 2) := by
            refine setLIntegral_mono' hS fun x hx => ?_
            rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_eq_div]
            refine ENNReal.ofReal_le_ofReal ?_
            have := (a5 x hx.1).trans (max_le_add_of_nonneg (hρ0 x).le (by positivity))
            gcongr
        _ ≤ ENNReal.ofReal (1 / R ^ 2) * ENNReal.ofReal (m.toReal + 8 ^ d) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right (mass R hR _) _
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [one_div, inv_mul_eq_div]
            have : (0 : ℝ) ≤ m.toReal + 8 ^ d := by positivity
            gcongr; linarith
    have b2 : ∀ R ≥ 1, tailOn univ R ρ ≤ T (R / 2) + ENNReal.ofReal (E / R ^ 2) := fun R hR => by
      have hR0 : (0 : ℝ) < R := by linarith
      conv_lhs => rw [ew]
      rw [tailOn_sq hws hw0, univ_inter]
      refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
      have h1 : ∀ x, ENNReal.ofReal (w x ^ 2 / R ^ 2) =
          ENNReal.ofReal (1 / R ^ 2) * ENNReal.ofReal (ρ x) := fun x => by
        rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_eq_div]
        congr 2; exact Real.sq_sqrt (hρ0 x).le
      simp_rw [h1]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hm, ← ENNReal.ofReal_toReal hmf,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_mul_eq_div]
      have : (0 : ℝ) ≤ 8 ^ d := by positivity
      have := ENNReal.toReal_nonneg (a := m)
      gcongr; rw [hE]; linarith
    have b3 : Tendsto (fun R : ℝ => (2 * T (R / 2) + ENNReal.ofReal (E / R ^ 2) +
        ENNReal.ofReal (E / R ^ 2)).toReal + (T (R / 2) + ENNReal.ofReal (E / R ^ 2)).toReal)
          atTop (𝓝 0) := by
      have c1 := hT0.comp hhalf
      have c2 : Tendsto (fun R : ℝ => 2 * T (R / 2)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul c1 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      have c3 := (ENNReal.tendsto_toReal (by simp : (0 + 0 + 0 : ℝ≥0∞) ≠ ⊤)).comp
        ((c2.add hER).add hER)
      have c4 := (ENNReal.tendsto_toReal (by simp : (0 + 0 : ℝ≥0∞) ≠ ⊤)).comp (c1.add hER)
      simpa [Function.comp_def] using c3.add c4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b3
      (.of_forall fun R => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have := hTf (R / 2)
    exact add_le_add (ENNReal.toReal_mono (by finiteness) (b1 R hR))
      (ENNReal.toReal_mono (by finiteness) (b2 R hR))
  · -- the gradient terms
    rw [hP]
    set P := ∫⁻ x, ENNReal.ofReal (gradSq w x) with hPd
    have b0 : ∀ R ≥ 1, (gradOn (cell d (8 * R)) fun x => u R x ^ 2) =
        ∫⁻ x in cell d (8 * R), ENNReal.ofReal (gradSq (u R) x) := fun R hR =>
      gradOn_sq (hu R hR).1 fun x => ((hu R hR).2.1 x).le
    have b1 : ∀ R ≥ 1, (∫⁻ x in cell d (8 * R), ENNReal.ofReal (gradSq (u R) x)) ≤
          P + (2 * T R + ENNReal.ofReal (E / R ^ 2)) ∧
        P ≤ (∫⁻ x in cell d (8 * R), ENNReal.ofReal (gradSq (u R) x)) +
          (2 * T R + ENNReal.ofReal (E / R ^ 2)) := fun R hR => by
      have hR0 : (0 : ℝ) < R := by linarith
      have hB : MeasurableSet (Metric.ball (0 : Pos d) (2 * R)) := Metric.isOpen_ball.measurableSet
      have hBc : Metric.ball (0 : Pos d) (2 * R) ⊆ cell d (8 * R) := ball_subset_cell (by linarith)
      have eB : ∫⁻ x in Metric.ball (0 : Pos d) (2 * R), ENNReal.ofReal (gradSq (u R) x) =
          ∫⁻ x in Metric.ball (0 : Pos d) (2 * R), ENNReal.ofReal (gradSq w x) := by
        refine setLIntegral_congr_fun hB fun x hx => ?_
        have h1 : u R =ᶠ[𝓝 x] w := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
          exact (hu R hR).2.2.2.1 y (mem_ball_zero_iff.1 hy).le
        simp only [gradSq, pd, h1.fderiv_eq]
      have h2 : ∫⁻ x in cell d (8 * R), ENNReal.ofReal (gradSq (u R) x) =
          (∫⁻ x in Metric.ball (0 : Pos d) (2 * R), ENNReal.ofReal (gradSq w x)) +
            ∫⁻ x in cell d (8 * R) \ Metric.ball 0 (2 * R), ENNReal.ofReal (gradSq (u R) x) := by
        rw [← lintegral_inter_add_sdiff _ (cell d (8 * R)) hB, inter_eq_right.2 hBc, eB]
      have h3 : P = (∫⁻ x in Metric.ball (0 : Pos d) (2 * R), ENNReal.ofReal (gradSq w x)) +
          ∫⁻ x in (Metric.ball (0 : Pos d) (2 * R))ᶜ, ENNReal.ofReal (gradSq w x) :=
        (lintegral_add_compl _ hB).symm
      have far : ∀ x ∉ Metric.ball (0 : Pos d) (2 * R), R < ‖x‖ := fun x hx => by
        have : 2 * R ≤ ‖x‖ := by simpa using hx
        linarith
      constructor
      · rw [h2]
        refine add_le_add (setLIntegral_le_lintegral _ _)
          ((lintegral_mono_set ?_).trans (h71 R hR R))
        exact fun x hx => ⟨hx.1, far x hx.2⟩
      · rw [h3, h2, add_assoc]
        refine add_le_add le_rfl (le_trans (lintegral_mono_set
          (t := {x : Pos d | R < ‖x‖}) fun x hx => far x hx) ?_)
        refine le_trans ?_ (le_add_left (le_add_right le_rfl))
        rw [two_mul]; exact le_add_right le_rfl
    have b2 : Tendsto (fun R : ℝ => (2 * T R + ENNReal.ofReal (E / R ^ 2)).toReal) atTop (𝓝 0) := by
      have c2 : Tendsto (fun R : ℝ => 2 * T R) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hT0 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      have c3 := (ENNReal.tendsto_toReal (by simp : (0 + 0 : ℝ≥0∞) ≠ ⊤)).comp (c2.add hER)
      simpa [Function.comp_def] using c3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b2
      (.of_forall fun R => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    obtain ⟨c1, c2⟩ := b1 R hR
    rw [b0 R hR, Real.norm_eq_abs, abs_le]
    set X := ∫⁻ x in cell d (8 * R), ENNReal.ofReal (gradSq (u R) x)
    have hTR := hTf R
    have hδ : 2 * T R + ENNReal.ofReal (E / R ^ 2) ≠ ⊤ := by finiteness
    have hX : X ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hPf, hδ⟩) c1
    have c3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hPf, hδ⟩) c1
    have c4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX, hδ⟩) c2
    rw [ENNReal.toReal_add hPf hδ] at c3
    rw [ENNReal.toReal_add hX hδ] at c4
    constructor <;> linarith

/-- (7.2) of the paper: the next-order energies of the approximations converge, uniformly in `N`. -/
theorem approx_exc (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) {u : ℝ → Pos d → ℝ}
    (h1 : ∀ R ≥ 1, IsLatDensity (latt (8 * R)) (cell d (8 * R)) fun x => u R x ^ 2)
    (h2 : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ 2 * R → u R x ^ 2 = ρ x)
    (h3 : Tendsto (fun R => tailPer (8 * R) R (fun x => u R x ^ 2) + tail R ρ) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ N : ℝ, 0 < N →
      1 / N * |excOn (latt (8 * R)) (cell d (8 * R)) (fun x => N * u R x ^ 2) -
        exc (fun x => N * ρ x)| ≤ ε := by
  obtain ⟨C, hC⟩ := exists_twoSidedWith hd
  intro ε hε
  have hK : (0 : ℝ) < 8 * C + 5 / 2 := by have := C.2; positivity
  have h4 := (h3.eventually (gt_mem_nhds (show 0 < ε / (8 * C + 5 / 2) by positivity))).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 h4
  refine ⟨R₀, fun R hR N hN => ?_⟩
  obtain ⟨h5, h6⟩ := hR₀ R hR
  refine (locality_periodic (by omega) hC (by linarith) (by linarith) hρ (h1 R h6)
    (.of_forall fun x hx => h2 R h6 x hx.le) hN).trans ?_
  rw [lt_div_iff₀ hK] at h5
  linarith

end NextOrder.Loc
