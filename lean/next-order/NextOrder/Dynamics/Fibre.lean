module

public import NextOrder.Dynamics.Nodes

/-!
# Integrals over the fibres and over the orbits

`fibre W c x = (2π)^{-d} ∫ c(x,p) δ(H(x,p)) dp` is the integral over the fibre of the energy surface
over `x`.

* `integral_fibre`: `∫ fibre(c) F dx = (2π)^{-d} ∫ c F dσ`, whenever `c F` is integrable.
* `fibre_sq_le`: `fibre(c)² ≤ n₀ fibre(c²)`, hence `∫ fibre(c)² dx ≤ sup n₀ (2π)^{-d} ∫ c² dσ`.
* `integral_closed_orbitMean`: the mean over the orbit has the same integral over `𝒵`, for periodic
  integrable functions with values in `ℝ`.
* `orbitMean_flow`, `orbitMean_translate`, `signExp_translate`, `isGood_translate`: orbit means and
  the sign exponent do not change along the orbit and under translations by lattice vectors.
* `isFiniteMeasure_liouville`, `exists_levelDensity_bounds`: in the periodic case `σ` is finite per
  cell, and `n₀` lies between two positive constants.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ} {g : Geom} {V V' U : Pos d → ℝ}

/-! ### The norm of `L²` as an integral -/

/-- The norm of `L²` as an integral. -/
theorem eLpNorm_two_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : eLpNorm f 2 μ = ENNReal.ofReal √(∫ x, f x ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  simp [sq_abs]

theorem eLpNorm_two_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hm : AEStronglyMeasurable f μ) (hi : Integrable (fun x => f x ^ 2) μ) {C : ℝ}
    (hC : ∫ x, f x ^ 2 ∂μ ≤ C) : eLpNorm f 2 μ ≤ ENNReal.ofReal √C := by
  rw [eLpNorm_two_eq ((memLp_two_iff_integrable_sq hm).2 hi)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hC)

/-! ### `σ` in the coordinates `(x,ζ)` -/

theorem fibre_eq (W : Pos d → ℝ) (c : Phase d → ℝ) (x : Pos d) :
    fibre W c x = cPi d * shellDens W x * ∫ ζ : Sph d, c (shellPoint W (x, ζ)) ∂sphMeas d := rfl

theorem integrable_liouville_iff (hW : IsPotential W) (g : Geom) {G : Phase d → ℝ} :
    Integrable G (liouville g W) ↔ Integrable
      (fun y : Pos d × Sph d => shellDens W y.1 * G (shellPoint W y))
      ((volume.restrict (g.cell d)).prod (sphMeas d)) := by
  have hWm := hW.continuous.measurable
  have hD : Measurable fun y : Pos d × Sph d => ENNReal.ofReal (shellDens W y.1) :=
    ((measurable_shellDens hWm).comp measurable_fst).ennreal_ofReal
  rw [liouville, liouvilleOn_def, (measurableEmbedding_shellPoint hWm hW.pos).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' hD
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (shellDens_nonneg hW.pos y.1), smul_eq_mul, Function.comp]

theorem integral_liouville_eq (hW : IsPotential W) (g : Geom) (G : Phase d → ℝ) :
    ∫ z, G z ∂liouville g W = ∫ y : Pos d × Sph d, shellDens W y.1 * G (shellPoint W y)
      ∂(volume.restrict (g.cell d)).prod (sphMeas d) := by
  have hWm := hW.continuous.measurable
  have hD : Measurable fun y : Pos d × Sph d => ENNReal.ofReal (shellDens W y.1) :=
    ((measurable_shellDens hWm).comp measurable_fst).ennreal_ofReal
  rw [liouville, liouvilleOn_def, (measurableEmbedding_shellPoint hWm hW.pos).integral_map,
    integral_withDensity_eq_integral_toReal_smul hD
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (shellDens_nonneg hW.pos y.1), smul_eq_mul]

/-- **The integral over the fibres.**  Only the integrability of `c F` is needed. -/
theorem integral_fibre_of_integrable (hW : IsPotential W) {c : Phase d → ℝ} {F : Pos d → ℝ}
    (hi : Integrable (fun z => c z * F z.1) (liouville g W)) :
    IntegrableOn (fun x => fibre W c x * F x) (g.cell d) ∧
      ∫ x in g.cell d, fibre W c x * F x = cPi d * ∫ z, c z * F z.1 ∂liouville g W := by
  have h1 := (integrable_liouville_iff hW g).1 hi
  have e : ∀ x, cPi d * ∫ ζ : Sph d, shellDens W x *
      (c (shellPoint W (x, ζ)) * F (shellPoint W (x, ζ)).1) ∂sphMeas d = fibre W c x * F x :=
    fun x => by
      have e1 : ∀ ζ : Sph d, shellDens W x * (c (shellPoint W (x, ζ)) * F (shellPoint W (x, ζ)).1) =
          shellDens W x * F x * c (shellPoint W (x, ζ)) := fun ζ => by
        change shellDens W x * (c (shellPoint W (x, ζ)) * F x) = _
        ring
      simp only [e1]
      rw [integral_const_mul, fibre_eq]
      ring
  constructor
  · exact (h1.integral_prod_left.const_mul (cPi d)).congr (Eventually.of_forall e)
  · rw [integral_liouville_eq hW, integral_prod _ h1, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => (e x).symm)

set_option linter.unusedVariables false in
/-- E4.  The integral over the fibres; `c` is only almost everywhere measurable, because `signExp`
is. -/
theorem integral_fibre (hd : 1 ≤ d) (hW : Adm g W) {c : Phase d → ℝ} {F : Pos d → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (g.cell d)))
    (hi : Integrable (fun z => c z * F z.1) (liouville g W)) :
    IntegrableOn (fun x => fibre W c x * F x) (g.cell d) ∧
      ∫ x in g.cell d, fibre W c x * F x = cPi d * ∫ z, c z * F z.1 ∂liouville g W :=
  integral_fibre_of_integrable hW.toIsPotential hi

theorem integrableOn_fibre (hW : IsPotential W) {c : Phase d → ℝ}
    (hi : Integrable c (liouville g W)) : IntegrableOn (fibre W c) (g.cell d) := by
  simpa using (integral_fibre_of_integrable (F := fun _ => 1) hW (by simpa using hi)).1

/-! ### Sections -/

theorem ae_integrable_section (hW : IsPotential W) {c : Phase d → ℝ}
    (hi : Integrable c (liouville g W)) : ∀ᵐ x ∂volume.restrict (g.cell d),
      Integrable (fun ζ : Sph d => c (shellPoint W (x, ζ))) (sphMeas d) := by
  filter_upwards [((integrable_liouville_iff hW g).1 hi).prod_right_ae] with x hx
  refine (hx.const_mul (shellDens W x)⁻¹).congr (Eventually.of_forall fun ζ => ?_)
  exact inv_mul_cancel_left₀ (shellDens_pos hW.pos x).ne' _

theorem fibre_sub_ae (hW : IsPotential W) {c c' : Phase d → ℝ}
    (hi : Integrable c (liouville g W)) (hi' : Integrable c' (liouville g W)) :
    ∀ᵐ x ∂volume.restrict (g.cell d),
      fibre W c x - fibre W c' x = fibre W (fun z => c z - c' z) x := by
  filter_upwards [ae_integrable_section hW hi, ae_integrable_section hW hi'] with x h1 h2
  rw [fibre_eq, fibre_eq, fibre_eq, integral_sub h1 h2]
  ring

/-- `n₀ = (2π)^{-d} ½W^{d/2-1} |S^{d-1}|`. -/
theorem levelDensity_eq (W : Pos d → ℝ) (x : Pos d) :
    levelDensity W x = cPi d * shellDens W x * (sphMeas d).real univ := by
  have h : (sphMeas d).real univ = d * volume.real (Metric.ball (0 : Pos d) 1) := by
    rw [Measure.real, sphMeas_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  rw [h, levelDensity, L0, cPi, shellDens]
  field_simp

/-- Cauchy–Schwarz in the fibre: `fibre(c)² ≤ n₀ fibre(c²)`. -/
theorem fibre_sq_le (hW : IsPotential W) {c : Phase d → ℝ} (hi : Integrable c (liouville g W))
    (hi2 : Integrable (fun z => c z ^ 2) (liouville g W)) :
    ∀ᵐ x ∂volume.restrict (g.cell d),
      fibre W c x ^ 2 ≤ levelDensity W x * fibre W (fun z => c z ^ 2) x := by
  filter_upwards [ae_integrable_section hW hi, ae_integrable_section hW hi2] with x h1 h2
  have m1 : MemLp (fun ζ : Sph d => c (shellPoint W (x, ζ))) 2 (sphMeas d) :=
    (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 h2
  have m2 : MemLp (fun _ : Sph d => (1 : ℝ)) 2 (sphMeas d) := memLp_const 1
  have h3 := abs_integral_mul_le m1 m2
  have h4 : 0 ≤ ∫ ζ : Sph d, c (shellPoint W (x, ζ)) ^ 2 ∂sphMeas d :=
    integral_nonneg fun _ => sq_nonneg _
  have h5 : ∫ _ζ : Sph d, (1 : ℝ) ^ 2 ∂sphMeas d = (sphMeas d).real univ := by simp
  rw [h5] at h3
  simp only [mul_one] at h3
  have h6 : (∫ ζ : Sph d, c (shellPoint W (x, ζ)) ∂sphMeas d) ^ 2 ≤
      (∫ ζ : Sph d, c (shellPoint W (x, ζ)) ^ 2 ∂sphMeas d) * (sphMeas d).real univ := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt h4, Real.sq_sqrt measureReal_nonneg]
  rw [fibre_eq, fibre_eq, levelDensity_eq, mul_pow]
  refine (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)).trans_eq ?_
  ring

/-- `∫ fibre(c)² dx ≤ sup n₀ (2π)^{-d} ∫ c² dσ`. -/
theorem integral_fibre_sq_le (hW : IsPotential W) {c : Phase d → ℝ} {N : ℝ}
    (hN : ∀ x ∈ g.cell d, levelDensity W x ≤ N)
    (hi : Integrable c (liouville g W)) (hi2 : Integrable (fun z => c z ^ 2) (liouville g W)) :
    IntegrableOn (fun x => fibre W c x ^ 2) (g.cell d) ∧
      ∫ x in g.cell d, fibre W c x ^ 2 ≤ N * (cPi d * ∫ z, c z ^ 2 ∂liouville g W) := by
  have h1 := integrableOn_fibre hW hi
  have h2 := integrableOn_fibre hW hi2
  have h3 := (integral_fibre_of_integrable (g := g) (F := fun _ => 1) hW (by simpa using hi2)).2
  simp only [mul_one] at h3
  have h4 : ∀ᵐ x ∂volume.restrict (g.cell d),
      fibre W c x ^ 2 ≤ N * fibre W (fun z => c z ^ 2) x := by
    filter_upwards [fibre_sq_le hW hi hi2, ae_restrict_mem (measurableSet_cell g)] with x hx hx'
    refine hx.trans (mul_le_mul_of_nonneg_right (hN x hx') ?_)
    rw [fibre_eq]
    exact mul_nonneg (mul_nonneg (cPi_pos d).le (shellDens_nonneg hW.pos x))
      (integral_nonneg fun _ => sq_nonneg _)
  have h5 : IntegrableOn (fun x => fibre W c x ^ 2) (g.cell d) := by
    refine (h2.const_mul N).mono' (h1.aestronglyMeasurable.pow 2) ?_
    filter_upwards [h4] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨h5, (integral_mono_ae h5 (h2.const_mul N) h4).trans_eq ?_⟩
  rw [integral_const_mul, h3]

/-! ### Orbit means of functions with values in `ℝ` -/

/-- **Orbit means.**  The mean over the orbit has the same integral over `𝒵`, per cell, for every
Borel measurable periodic function that is integrable over `𝒵`. -/
theorem integral_closed_orbitMean (hd : 0 < d) (hS : Setting g W) {f : Phase d → ℝ}
    (hf : Measurable f) (hfg : ∀ p : Pos d, g.Invariant fun x => f (x, p))
    (hi : Integrable f (orbMeas g W)) :
    ∫ z, (period W z)⁻¹ * (∫ t in (0 : ℝ)..period W z, f (flow W t z)) ∂orbMeas g W =
      ∫ z, f z ∂orbMeas g W := by
  have hW := hS.pot
  have hZ := measurableSet_closedPts hW
  have hZg : ∀ p : Pos d, g.Invariant fun x => ((x, p) : Phase d) ∈ closedPts W := fun p => by
    have := hS.inv
    cases g with
    | whole => trivial
    | periodic Λ => exact fun k x => propext (closedPts_translate hW (this k) (x, p))
  set τ := (closedPts W).indicator (period W) with hτ
  have hτm := measurable_period hW
  -- the means of the positive and of the negative part
  let M : (Phase d → ℝ) → Phase d → ℝ≥0∞ := fun f z => (ENNReal.ofReal (τ z))⁻¹ *
    ∫⁻ t in Ioc 0 (τ z), ENNReal.ofReal (f (flow W t z))
  have hM : ∀ f : Phase d → ℝ, Measurable f → Measurable (M f) := fun f hf => by
    refine hτm.ennreal_ofReal.inv.mul ?_
    have hflow : Measurable fun q : Phase d × ℝ => ENNReal.ofReal (f (flow W q.2 q.1)) :=
      (hf.comp (hW.isGlobalFlow.cont.measurable.comp measurable_swap)).ennreal_ofReal
    have hs : MeasurableSet {q : Phase d × ℝ | q.2 ∈ Ioc 0 (τ q.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hτm.comp measurable_fst))
    have h2 := (hflow.indicator hs).lintegral_prod_right' (ν := (volume : Measure ℝ))
    have e : (fun z => ∫⁻ t in Ioc 0 (τ z), ENNReal.ofReal (f (flow W t z))) = fun z =>
        ∫⁻ t : ℝ, {q : Phase d × ℝ | q.2 ∈ Ioc 0 (τ q.1)}.indicator
          (fun q => ENNReal.ofReal (f (flow W q.2 q.1))) (z, t) := by
      ext z
      rw [← lintegral_indicator measurableSet_Ioc]; rfl
    rw [e]; exact h2
  have hMi : ∀ f : Phase d → ℝ, Measurable f → (∀ p : Pos d, g.Invariant fun x => f (x, p)) →
      ∫⁻ z, M f z ∂orbMeas g W = ∫⁻ z, ENNReal.ofReal (f z) ∂orbMeas g W := fun f hf hfg => by
    rw [← lintegral_closed_orbitMean hd hW hS.latt hS.inv hZ subset_rfl (flow_mem_closedPts hW) hZg
      (f := fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal (by
        intro p
        have := hfg p
        cases g with
        | whole => trivial
        | periodic Λ => intro k x; simp only [this k x])]
    refine setLIntegral_congr_fun hZ fun z hz => ?_
    simp only [M, hτ, indicator_of_mem hz]
  have hfg' : ∀ p : Pos d, g.Invariant fun x => -f (x, p) := fun p => by
    have := hfg p
    cases g with
    | whole => trivial
    | periodic Λ => intro k x; simp only [this k x]
  have hf' : Measurable fun z => -f z := hf.neg
  have i1 := hMi f hf hfg
  have i2 := hMi _ hf' hfg'
  have n1 : ∫⁻ z, M f z ∂orbMeas g W ≠ ⊤ := by rw [i1]; exact hi.lintegral_lt_top.ne
  have n2 : ∫⁻ z, M (fun z => -f z) z ∂orbMeas g W ≠ ⊤ := by
    rw [i2]; exact hi.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, ← i1, ← i2,
    ← integral_toReal (hM f hf).aemeasurable (ae_lt_top (hM f hf) n1),
    ← integral_toReal (hM _ hf').aemeasurable (ae_lt_top (hM _ hf') n2),
    ← integral_sub (integrable_toReal_of_lintegral_ne_top (hM f hf).aemeasurable n1)
      (integrable_toReal_of_lintegral_ne_top (hM _ hf').aemeasurable n2)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_closedPts hW, ae_lt_top (hM f hf) n1, ae_lt_top (hM _ hf') n2]
    with z hz h1 h2
  have hτ0 := (period_spec hW hz).1
  have hτ1 : ENNReal.ofReal (period W z) ≠ 0 := (ENNReal.ofReal_pos.2 hτ0).ne'
  simp only [M, hτ, indicator_of_mem hz] at h1 h2 ⊢
  have hlt : ∀ I : ℝ≥0∞, (ENNReal.ofReal (period W z))⁻¹ * I < ⊤ → I < ⊤ := fun I hI => by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)] at hI
    exact lt_irrefl _ hI
  have hfz : Measurable fun t => f (flow W t z) := hf.comp (continuous_flow_left hW z).measurable
  have hint : Integrable (fun t => f (flow W t z)) (volume.restrict (Ioc 0 (period W z))) := by
    refine ⟨hfz.aestronglyMeasurable, ?_⟩
    have e : ∀ t, ‖f (flow W t z)‖ₑ =
        ENNReal.ofReal (f (flow W t z)) + ENNReal.ofReal (-f (flow W t z)) := fun t => by
      rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total 0 (f (flow W t z)) with h | h
      · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
      · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
    rw [HasFiniteIntegral]
    simp only [e]
    rw [lintegral_add_left hfz.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨hlt _ h1, hlt _ h2⟩
  rw [intervalIntegral.integral_of_le hτ0.le,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hτ0.le, mul_sub]

/-! ### Trial functions -/

theorem ae_eq_of_ae_cell (hS : Setting g W) (hV : IsTrial g W V) (hV' : IsTrial g W V')
    (he : V =ᵐ[volume.restrict (g.cell d)] V') : V =ᵐ[volume] V' := by
  refine ae_of_ae_cell hS.latt ?_ he
  have e1 := hV.invariant
  have e2 := hV'.invariant
  cases g with
  | whole => trivial
  | periodic Λ =>
    intro k x
    simp only [e1 k x, e2 k x]

theorem aestronglyMeasurable_of_isTrial (hd : 0 < d) (hW : IsPotential W) (hV : IsTrial g W V) :
    AEStronglyMeasurable V (volume.restrict (g.cell d)) := by
  have m : MemLp V 2 (trialMeas g W) := hV.memLp
  refine m.aestronglyMeasurable.mono_ac ?_
  exact withDensity_absolutelyContinuous' (measurable_levelDensity hW).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 (levelDensity_pos hd hW x)).ne')

theorem orbitMean_sub_ae (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V)
    (hV' : IsTrial g W V') : ∀ᵐ z ∂orbMeas g W,
      orbitMean W (V - V') z = orbitMean W V z - orbitMean W V' z := by
  filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' 1 (-1))] with z hz
  have e : (V - V') = fun x => 1 * V x + (-1) * V' x := by ext x; simp [sub_eq_add_neg]
  rw [e, hz]; ring

/-! ### Functions of the position as functions on the energy surface -/

theorem ae_fst_of_ae (hW : IsPotential W) (g : Geom) {p : Pos d → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ z ∂liouville g W, p z.1 := by
  have h1 : ∀ᵐ x ∂(liouville g W).map Prod.fst, p x := by
    rw [map_fst_liouville hW]
    refine Measure.ae_smul_measure ?_ _
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae h)
  exact ae_of_ae_map measurable_fst.aemeasurable h1

theorem memLp_fst_orbMeas (hW : IsPotential W) (hU : IsTrial g W U) :
    MemLp (fun z : Phase d => U z.1) 2 (orbMeas g W) := by
  have h1 : MemLp U 2 (trialMeas g W) := hU.memLp
  have h2 : MemLp U 2 ((liouville g W).map Prod.fst) := by
    rw [map_fst_liouville hW]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  exact (h2.comp_of_map measurable_fst.aemeasurable).restrict _

/-! ### Invariance under the flow and under translations -/

theorem orbitMean_flow (hW : IsPotential W) (V : Pos d → ℝ) {z : Phase d} (hz : z ∈ closedPts W)
    (s : ℝ) : orbitMean W V (flow W s z) = orbitMean W V z := by
  have hτ := (period_spec hW hz).2
  have h1 : Function.Periodic (fun t => V (flow W t z).1) (period W z) := fun t => by
    simp only [hW.isGlobalFlow.add, hτ]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := period W z)
    (fun t => V (flow W t z).1) s
  simp only [hW.isGlobalFlow.add, zero_add] at h2
  rw [orbitMean, orbitMean, period_flow hW, h2, add_comm, h1.intervalIntegral_add_eq s 0, zero_add]

section translate

variable {a : Pos d}

theorem fderiv_flow_translate (hW : IsPotential W) (h : ∀ x, W (x + a) = W x) (t : ℝ)
    (z : Phase d) : fderiv ℝ (flow W t) (z.1 + a, z.2) = fderiv ℝ (flow W t) z := by
  have e : ∀ z : Phase d, z + (a, 0) = (z.1 + a, z.2) := fun z => by ext <;> simp
  have h1 : (fun z : Phase d => flow W t (z + (a, 0))) = fun z => flow W t z + (a, 0) := by
    funext z
    rw [e, flow_translate hW h, e]
  rw [← e, ← fderiv_comp_add_right, h1, fderiv_add_const]

theorem signExp_translate (hW : IsPotential W) (h : ∀ x, W (x + a) = W x) (z : Phase d) :
    signExp W (z.1 + a, z.2) = signExp W z := by
  classical
  unfold signExp
  refine if_congr ?_ rfl rfl
  simp only [returnPath, fderiv_flow_translate hW h, period_translate hW h]

theorem isGood_translate (hW : IsPotential W) (h : ∀ x, W (x + a) = W x) (z : Phase d) :
    IsGood W (z.1 + a, z.2) ↔ IsGood W z := by
  have e : monodromy W (z.1 + a, z.2) = monodromy W z := by
    rw [monodromy, monodromy, orbPath, orbPath, period_translate hW h, fderiv_flow_translate hW h]
  exact ⟨fun h1 => ⟨(closedPts_translate hW h z).1 h1.closed, e ▸ h1.unip⟩,
    fun h1 => ⟨(closedPts_translate hW h z).2 h1.closed, e.symm ▸ h1.unip⟩⟩

theorem orbitMean_translate (hW : IsPotential W) (h : ∀ x, W (x + a) = W x)
    (hV : ∀ x, V (x + a) = V x) (z : Phase d) :
    orbitMean W V (z.1 + a, z.2) = orbitMean W V z := by
  simp only [orbitMean, period_translate hW h, flow_translate hW h, hV]

end translate

theorem isGood_flow_iff (hW : IsPotential W) (s : ℝ) (z : Phase d) :
    IsGood W (flow W s z) ↔ IsGood W z := by
  refine ⟨fun h => ?_, fun h => isGood_flow hW h s⟩
  have := isGood_flow hW h (-s)
  rwa [flow_neg_flow hW] at this

/-! ### The periodic case: finite measures -/

theorem cell_subset_compact (d : ℕ) (Λ : ℝ) :
    ∃ K : Set (Pos d), IsCompact K ∧ Geom.cell d (.periodic Λ) ⊆ K := by
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' (Set.pi univ fun _ => Icc 0 Λ),
    ?_, fun x hx i _ => ⟨(hx i).1, (hx i).2.le⟩⟩
  exact (Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun _ => isCompact_Icc)

theorem isFiniteMeasure_liouville (hW : IsPotential W) (Λ : ℝ) :
    IsFiniteMeasure (liouville (.periodic Λ) W) := by
  obtain ⟨K, hK, hsub⟩ := cell_subset_compact d Λ
  refine ⟨?_⟩
  have h1 := liouvilleOn_lt_top hW.continuous hW.pos hK (Geom.cell d (.periodic Λ))
  refine lt_of_le_of_lt (measure_mono_ae ?_) h1
  filter_upwards [ae_fst_mem hW.continuous.measurable (measurableSet_cell (.periodic Λ))]
    with z hz _
  exact hsub hz

/-- In the periodic case `n₀` lies between two positive constants on the cell. -/
theorem exists_levelDensity_bounds (hd : 0 < d) (hW : IsPotential W) (Λ : ℝ) : ∃ a N : ℝ,
    0 < a ∧ 0 < N ∧ ∀ x ∈ Geom.cell d (.periodic Λ),
      a ≤ levelDensity W x ∧ levelDensity W x ≤ N := by
  obtain ⟨K, hK, hsub⟩ := cell_subset_compact d Λ
  have hc : Continuous (levelDensity W) := by
    unfold levelDensity
    exact continuous_const.mul (hW.continuous.rpow_const fun x => .inl (hW.pos x).ne')
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨a, ha, h1⟩ := hK.exists_forall_le' hc.continuousOn (a := 0)
    fun x _ => levelDensity_pos hd hW x
  refine ⟨a, max N 1, ha, lt_max_of_lt_right one_pos, fun x hx => ⟨h1 x (hsub hx), ?_⟩⟩
  exact (le_abs_self _).trans ((hN x (hsub hx)).trans (le_max_left _ _))

end NextOrder.Dyn
