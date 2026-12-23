module

public import NextOrder.Dynamics.Comparison

/-!
# `m_h` of periodic approximations (Section 7, Step 2)

`mh_approx`: if `σ R` are periodic approximations of a density `ρ` on `ℝ^d` (`PeriodicApprox`), then
`m_h(σ R) → m_h(ρ)` as `R → ∞`, uniformly in `h > 0`.

Proof.  By `Dyn.mh_sub_le` with a radius `R₀` the difference is at most `1/12` times the sum of

* `(2π)^{-d} ∫ ω² dσ` over the closed orbits of `ρ` that leave `|x| < 2R`; these sets decrease to
  the empty set, because closed orbits are bounded (`tendsto_lintegral_leave`);
* `(8/d) ∫_{cell, |x| ≥ R₀} |∇√(σ R)|²`, which is at most `(8/d) (2 ∫_{|x| > R₀/2} |∇√ρ|² + E/R²)`;
* `C(R₀)/(2R - R₀)`.

Choose first `R₀` such that the second term is small for all large `R`, then `R`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder

variable {d : ℕ} {g : Geom} {W ρ : Pos d → ℝ}

namespace Dyn

/-- The integral over sets that decrease to the empty set tends to `0`. -/
theorem tendsto_setLIntegral_of_antitone {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : ∫⁻ x, f x ∂μ ≠ ⊤) {S : ℝ → Set X} (hS : ∀ r, MeasurableSet (S r))
    (hanti : Antitone S) (hempty : ∀ x, ∃ r, x ∉ S r) :
    Tendsto (fun r => ∫⁻ x in S r, f x ∂μ) atTop (𝓝 0) := by
  have h1 : ⋂ r, S r = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨r, hr⟩ := hempty x
    exact hr (mem_iInter.1 hx r)
  have h2 := tendsto_measure_iInter_atTop (μ := μ.withDensity f)
    (fun r => (hS r).nullMeasurableSet) hanti ⟨0, by
      rw [withDensity_apply _ (hS 0)]
      exact ne_top_of_le_ne_top hf (setLIntegral_le_lintegral _ _)⟩
  rw [h1, measure_empty] at h2
  exact h2.congr fun r => withDensity_apply _ (hS r)

/-- The weight of the closed orbits that leave the ball of radius `2R` tends to `0`. -/
theorem tendsto_lintegral_leave (hd : 2 ≤ d) (hW : Adm .whole W) :
    Tendsto (fun R : ℝ => ∫⁻ z in {z | z ∈ closedPts W ∧ ∃ t, 2 * R ≤ ‖(flow W t z).1‖},
      ENNReal.ofReal (frequency W z ^ 2) ∂liouvilleOn W univ) atTop (𝓝 0) := by
  have hP := hW.toIsPotential
  have hZ := measurableSet_closedPts hP
  have hfin : ∫⁻ z, (closedPts W).indicator (fun z => ENNReal.ofReal (frequency W z ^ 2)) z
      ∂liouvilleOn W univ ≠ ⊤ := by
    rw [lintegral_indicator hZ]
    exact (setting_of_adm hd hW).fin
  have h1 := tendsto_setLIntegral_of_antitone hfin
    (S := fun R => {z | z ∈ closedPts W ∧ ∃ t, 2 * R ≤ ‖(flow W t z).1‖}) (fun R => ?_)
    (fun R R' h z hz => ?_) (fun z => ?_)
  · refine h1.congr fun R => ?_
    have hm : MeasurableSet {z | z ∈ closedPts W ∧ ∃ t, 2 * R ≤ ‖(flow W t z).1‖} := by
      rw [← sdiff_closedPtsIn_ball]
      exact hZ.diff (measurableSet_closedPtsIn_isOpen hP Metric.isOpen_ball)
    exact setLIntegral_congr_fun hm fun z hz => indicator_of_mem hz.1 _
  · rw [← sdiff_closedPtsIn_ball]
    exact hZ.diff (measurableSet_closedPtsIn_isOpen hP Metric.isOpen_ball)
  · obtain ⟨h2, t, ht⟩ := hz
    exact ⟨h2, t, (by linarith : 2 * R ≤ 2 * R').trans ht⟩
  · -- closed orbits are bounded
    by_cases hz : z ∈ closedPts W
    · have hc : Continuous fun t => (flow W t z).1 :=
        continuous_fst.comp (continuous_flow_left hP z)
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc 0 (period W z)) hc.continuousOn
      refine ⟨B + 1, fun h => ?_⟩
      obtain ⟨-, t, ht⟩ := h
      obtain ⟨s, hs, e⟩ := (flow_periodic hP hz).exists_mem_Ico₀ (period_spec hP hz).1 t
      rw [e] at ht
      have h3 := hB s (Ico_subset_Icc_self hs)
      have h4 := (norm_nonneg _).trans h3
      linarith
    · exact ⟨0, fun h => hz h.1⟩

/-- `∫_A |∇√ρ|²` for a density of the class. -/
theorem dirichletOn_sqrt_eq (h : InClass g ρ) (A : Set (Pos d)) :
    dirichletOn A (fun x => √(ρ x)) =
      ∫⁻ x in A, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := by
  have hu := contDiff_sqrt_of_inClass h
  have hG : IsLocalWeakGradient (fun x => √(ρ x))
      (fun j x => fderiv ℝ (fun y => √(ρ y)) x (EuclideanSpace.single j 1)) :=
    Loc.isLocalWeakGradient_iff.2 (Loc.isLocWeakGradient_of_contDiff hu)
  rw [Loc.dirichletOn_eq hG, ← lintegral_finsetSum _ fun j _ =>
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.eNorm.pow_const 2]
  exact lintegral_congr fun x => sum_enorm_fderiv _ x

/-- `(2π)^{-d} ∫_{x ∈ D} |∇W|²/W dσ = (8/d) ∫_{D ∩ A} |∇√ρ|² dx`, for `σ` over the positions in an
arbitrary set `A` (`lintegral_gradient_eq` is the case where `A` is the cell). -/
theorem lintegral_gradient_eq_on (hd : 0 < d) (h : InClass g ρ) {D : Set (Pos d)}
    (hD : MeasurableSet D) (A : Set (Pos d)) :
    ENNReal.ofReal (cPi d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
        ENNReal.ofReal (‖gradient (potential ρ) z.1‖ ^ 2 / potential ρ z.1)
          ∂liouvilleOn (potential ρ) A =
      ENNReal.ofReal (8 / d) *
        ∫⁻ x in D ∩ A, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := by
  have hW := isPotential_of_inClass h
  have hWm := hW.continuous.measurable
  have hGm := (continuous_gradient hW).measurable
  have hL := L0_pos d
  have hm : Measurable fun x : Pos d =>
      ENNReal.ofReal (‖gradient (potential ρ) x‖ ^ 2 / potential ρ x) :=
    ((hGm.norm.pow_const 2).div hWm).ennreal_ofReal
  have hm2 : Measurable fun x : Pos d =>
      ENNReal.ofReal ((2 * Real.pi) ^ d * levelDensity (potential ρ) x) :=
    ((measurable_levelDensity hW).const_mul _).ennreal_ofReal
  have h1 : ∫⁻ z in {z : Phase d | z.1 ∈ D},
      ENNReal.ofReal (‖gradient (potential ρ) z.1‖ ^ 2 / potential ρ z.1)
        ∂liouvilleOn (potential ρ) A = ∫⁻ x in D,
      ENNReal.ofReal (‖gradient (potential ρ) x‖ ^ 2 / potential ρ x)
        ∂(liouvilleOn (potential ρ) A).map Prod.fst :=
    (setLIntegral_map hD hm measurable_fst).symm
  rw [h1, map_fst_liouvilleOn hWm hW.pos, restrict_withDensity hD,
    lintegral_withDensity_eq_lintegral_mul _ hm2 hm, Measure.restrict_restrict hD,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hWx := hW.pos x
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : (0 : ℝ) ≤ (2 * Real.pi) ^ d * levelDensity (potential ρ) x := by
    unfold levelDensity; positivity
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul (cPi_pos d).le,
    ← ENNReal.ofReal_mul (by positivity), norm_gradient_sqrt_sq hd h]
  congr 1
  have h3 : potential ρ x ^ ((d : ℝ) / 2 - 1) =
      potential ρ x ^ ((d : ℝ) / 2 - 2) * potential ρ x := by
    rw [← Real.rpow_add_one hWx.ne']; congr 1; ring
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  rw [cPi, levelDensity, h3]
  field_simp
  ring

/-- A common upper bound of the potentials of densities `≤ M`. -/
theorem exists_potential_le (d : ℕ) (M : ℝ) : ∃ b : ℝ, 0 < b ∧
    ∀ (ρ : Pos d → ℝ) (x : Pos d), 0 ≤ ρ x → ρ x ≤ M → potential ρ x ≤ b ^ 2 := by
  have hL := L0_pos d
  have h0 : 0 < (max M 1 / L0 d) ^ (2 / d : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (lt_max_of_lt_right one_pos) hL) _
  refine ⟨√((max M 1 / L0 d) ^ (2 / d : ℝ)), Real.sqrt_pos.2 h0, fun ρ x h1 h2 => ?_⟩
  rw [Real.sq_sqrt h0.le]
  exact Real.rpow_le_rpow (div_nonneg h1 hL.le)
    (div_le_div_of_nonneg_right (h2.trans (le_max_left _ _)) hL.le) (by positivity)

end Dyn

open Dyn

/-- **Section 7, Step 2**: `m_h(σ_R) → m_h(ρ)` as `R → ∞`, uniformly in `h > 0`, for periodic
approximations `σ_R` of `ρ`. -/
theorem mh_approx (hd : 2 ≤ d) (hρ : InClass .whole ρ) {σ : ℝ → Pos d → ℝ}
    (hσ : PeriodicApprox ρ σ) : ∀ ε > 0, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ h, 0 < h →
      |mh (.periodic (8 * R)) (potential (σ R)) h - mh .whole (potential ρ) h| ≤ ε := by
  intro ε hε
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hW := hρ.adm hd
  have hc := cPi_pos d
  -- the bound of the potentials
  obtain ⟨M, hM⟩ := hσ.bdd
  obtain ⟨b, hb, hbM⟩ := exists_potential_le d M
  have hb1 : ∀ R ≥ 1, ∀ x, potential (σ R) x ≤ b ^ 2 := fun R hR x =>
    hbM _ x ((hσ.inClass R hR).1.pos x).le (hM R hR x)
  have hb2 : ∀ x, potential ρ x ≤ b ^ 2 := fun x => by
    have hR : (max 1 ‖x‖) ≥ 1 := le_max_left _ _
    refine hbM _ x (hρ.pos x).le ?_
    rw [← (hσ.inClass _ hR).2 x (by linarith [le_max_right 1 ‖x‖, le_max_left 1 ‖x‖])]
    exact hM _ hR x
  -- the tails
  obtain ⟨E, hE⟩ := hσ.tail
  set T : ℝ → ℝ≥0∞ := fun r => dirichletOn {x : Pos d | r < ‖x‖} fun x => √(ρ x) with hT
  have hTt : Tendsto T atTop (𝓝 0) := by
    have h1 := gradE_ne_top hρ
    rw [Dyn.gradE_eq hρ, show Geom.cell d .whole = univ from rfl, Measure.restrict_univ] at h1
    refine (tendsto_setLIntegral_of_antitone h1 (S := fun r => {x : Pos d | r < ‖x‖})
      (fun r => (isOpen_lt continuous_const continuous_norm).measurableSet)
      (fun r r' h x hx => lt_of_le_of_lt h hx) fun x =>
        ⟨‖x‖, fun h => lt_irrefl ‖x‖ h⟩).congr fun r => ?_
    exact (dirichletOn_sqrt_eq hρ _).symm
  -- the choice of `R₀`
  have hε' : 0 < ε * d / 32 := by positivity
  obtain ⟨r₀, hr₀1, hr₀⟩ : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ T (r₀ / 2) ≤ ENNReal.ofReal (ε * d / 32) := by
    have h1 := (hTt.comp (tendsto_id.atTop_div_const (zero_lt_two' ℝ))).eventually_le_const
      (ENNReal.ofReal_pos.2 hε')
    obtain ⟨r₀, h2, h3⟩ := (h1.and (eventually_ge_atTop 1)).exists
    exact ⟨r₀, h3, h2⟩
  -- the limit `R → ∞`
  set S₀ := (liouvilleOn (potential ρ) univ {z | ‖z.1‖ < r₀ + 1}).toReal with hS₀
  have hl1 : Tendsto (fun R : ℝ => (∫⁻ z in {z | z ∈ closedPts (potential ρ) ∧
      ∃ t, 2 * R ≤ ‖(flow (potential ρ) t z).1‖},
        ENNReal.ofReal (frequency (potential ρ) z ^ 2) ∂liouvilleOn (potential ρ) univ).toReal)
      atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_lintegral_leave hd hW)
    rwa [ENNReal.toReal_zero] at h1
  have hl2 : Tendsto (fun R : ℝ => 16 * Real.pi ^ 2 * b ^ 2 / (2 * R - r₀) * S₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => 2 * R - r₀) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop zero_lt_two)
    simpa using (h1.const_div_atTop (16 * Real.pi ^ 2 * b ^ 2)).mul_const S₀
  have hl3 : Tendsto (fun R : ℝ => |E| / R ^ 2) atTop (𝓝 0) :=
    (tendsto_pow_atTop two_ne_zero).const_div_atTop _
  have hl : Tendsto (fun R : ℝ => cPi d * ((∫⁻ z in {z | z ∈ closedPts (potential ρ) ∧
      ∃ t, 2 * R ≤ ‖(flow (potential ρ) t z).1‖},
        ENNReal.ofReal (frequency (potential ρ) z ^ 2) ∂liouvilleOn (potential ρ) univ).toReal +
      16 * Real.pi ^ 2 * b ^ 2 / (2 * R - r₀) * S₀) + 8 / d * (|E| / R ^ 2)) atTop (𝓝 0) := by
    simpa using ((hl1.add hl2).const_mul (cPi d)).add (hl3.const_mul (8 / d : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually_le_const hε)
  refine ⟨max N r₀, hr₀1.trans (le_max_right _ _), fun R hR h hh => ?_⟩
  have hRN : N ≤ R := (le_max_left _ _).trans hR
  have hRr : r₀ ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := hr₀1.trans hRr
  have hR0 : 0 < R := by linarith
  obtain ⟨hcl, heq⟩ := hσ.inClass R hR1
  have h1 := mh_sub_le hd hW (hcl.adm hd) (Λ := 8 * R) (R := R) (R₀ := r₀) (b := b) (by linarith)
    (by linarith) (by linarith)
    (fun x hx => by simp only [potential, heq x hx.le]) hb hb2 (hb1 R hR1) hh
  -- the gradient term
  have h2 : cPi d * (∫⁻ z in {z : Phase d | r₀ ≤ ‖z.1‖},
      ENNReal.ofReal (‖gradient (potential (σ R)) z.1‖ ^ 2 / potential (σ R) z.1)
        ∂liouvilleOn (potential (σ R)) (centredCell d (8 * R))).toReal ≤
      8 / d * (2 * (ε * d / 32) + |E| / R ^ 2) := by
    have h3 := lintegral_gradient_eq_on hd0 hcl (D := {x : Pos d | r₀ ≤ ‖x‖})
      (isClosed_le continuous_const continuous_norm).measurableSet (centredCell d (8 * R))
    have h4 : ∫⁻ x in {x : Pos d | r₀ ≤ ‖x‖} ∩ centredCell d (8 * R),
        ENNReal.ofReal (‖gradient (fun y => √(σ R y)) x‖ ^ 2) ≤
        ENNReal.ofReal (2 * (ε * d / 32) + |E| / R ^ 2) := by
      calc _ ≤ ∫⁻ x in centredCell d (8 * R) ∩ {x : Pos d | r₀ / 2 < ‖x‖},
            ENNReal.ofReal (‖gradient (fun y => √(σ R y)) x‖ ^ 2) :=
            lintegral_mono_set (by
              rintro x ⟨h5, h6⟩
              have h5 : r₀ ≤ ‖x‖ := h5
              exact ⟨h6, show r₀ / 2 < ‖x‖ by linarith⟩)
        _ = dirichletOn (centredCell d (8 * R) ∩ {x | r₀ / 2 < ‖x‖}) (fun x => √(σ R x)) :=
            (dirichletOn_sqrt_eq hcl _).symm
        _ ≤ 2 * T (r₀ / 2) + ENNReal.ofReal (E / R ^ 2) := hE R hR1 _
        _ ≤ 2 * ENNReal.ofReal (ε * d / 32) + ENNReal.ofReal (|E| / R ^ 2) := by
            gcongr
            exact le_abs_self E
        _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have h5 := h3.trans_le (mul_le_mul_right h4 _)
    rw [← ENNReal.ofReal_mul (by positivity)] at h5
    have h6 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h5
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)]
      at h6
  have h3 := hN R hRN
  have h4 : (8 : ℝ) / d * (2 * (ε * d / 32) + |E| / R ^ 2) = ε / 2 + 8 / d * (|E| / R ^ 2) := by
    field_simp; ring
  rw [h4] at h2
  refine h1.trans ?_
  rw [← hS₀]
  linarith

end NextOrder
