module

public import NextOrder.Dynamics.SigmaFacts
public import NextOrder.Dynamics.OrbitInequality
public import NextOrder.Dynamics.GradientTerm

/-!
# Lemma 4.3: the weight of the closed orbits

`lintegral_frequency_le`: `∫_{𝒵_D} ω² dσ ≤ (1 - 1/d) ∫_{x ∈ D} |∇W|²/W dσ` per cell, for Borel sets
`D` that are periodic in the periodic case.  This is (4.8) of the paper.  The statement file has the
weaker constant `1`; the better one gives the strict inequality `𝒜 < (8/d) P` at once.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ} {g : Geom} {ρ : Pos d → ℝ}

/-- The closed orbits that are in `D` for almost all times.  This set contains `𝒵_D`, and it is
Borel. -/
def almostIn (W : Pos d → ℝ) (D : Set (Pos d)) : Set (Phase d) :=
  {z | z ∈ closedPts W ∧ ∀ᵐ t : ℝ, (flow W t z).1 ∈ D}

theorem closedPtsIn_subset (W : Pos d → ℝ) (D : Set (Pos d)) :
    closedPtsIn W D ⊆ almostIn W D := fun _ hz => ⟨hz.1, Eventually.of_forall hz.2⟩

theorem measurableSet_almostIn (hW : IsPotential W) {D : Set (Pos d)} (hD : MeasurableSet D) :
    MeasurableSet (almostIn W D) := by
  have hm : MeasurableSet {q : Phase d × ℝ | (flow W q.2 q.1).1 ∈ D} :=
    (measurable_fst.comp (hW.isGlobalFlow.cont.measurable.comp measurable_swap)) hD
  exact (measurableSet_closedPts hW).inter
    (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hm.compl)
      measurable_const)

theorem flow_mem_almostIn (hW : IsPotential W) (D : Set (Pos d)) (s : ℝ) (z : Phase d) :
    flow W s z ∈ almostIn W D ↔ z ∈ almostIn W D := by
  refine and_congr (flow_mem_closedPts hW s z) ?_
  simp only [← hW.isGlobalFlow.add]
  constructor
  · intro h
    have h1 := (measurePreserving_add_right volume (-s)).quasiMeasurePreserving.ae h
    filter_upwards [h1] with t ht
    simpa using ht
  · intro h
    exact (measurePreserving_add_right volume s).quasiMeasurePreserving.ae h

theorem invariant_almostIn (hW : IsPotential W) (hWg : g.Invariant W) {D : Set (Pos d)}
    (hDg : g.Invariant fun x => x ∈ D) (p : Pos d) :
    g.Invariant fun x => ((x, p) : Phase d) ∈ almostIn W D := by
  cases g with
  | whole => trivial
  | periodic Λ =>
    intro k x
    refine propext (and_congr (closedPts_translate hW (hWg k) (x, p)) ?_)
    refine eventually_congr (Eventually.of_forall fun t => ?_)
    have h1 := flow_translate hW (hWg k) t (x, p)
    simp only at h1
    rw [h1]
    exact iff_of_eq (hDg k _)

theorem ae_almostIn (hd : 0 < d) (hW : IsPotential W) (hg : ∀ Λ, g = .periodic Λ → 0 < Λ)
    (hWg : g.Invariant W) {D : Set (Pos d)} (hD : MeasurableSet D)
    (hDg : g.Invariant fun x => x ∈ D) :
    ∀ᵐ z ∂liouville g W, z ∈ almostIn W D → z.1 ∈ D := by
  have hA := measurableSet_almostIn hW hD
  have hDm : MeasurableSet {z : Phase d | z.1 ∈ Dᶜ} := measurable_fst hD.compl
  have h1 := lintegral_closed_orbitMean hd hW hg hWg hA (fun z hz => hz.1)
    (flow_mem_almostIn hW D) (invariant_almostIn hW hWg hDg)
    (f := {z : Phase d | z.1 ∈ Dᶜ}.indicator 1) (measurable_one.indicator hDm) (by
      intro p
      cases g with
      | whole => trivial
      | periodic Λ =>
        intro k x
        have h2 : (x + latticeVec Λ k ∈ D) = (x ∈ D) := hDg k x
        have h3 : ((x + latticeVec Λ k, p) ∈ {z : Phase d | z.1 ∈ Dᶜ}) =
            ((x, p) ∈ {z : Phase d | z.1 ∈ Dᶜ}) := congrArg Not h2
        by_cases h4 : (x, p) ∈ {z : Phase d | z.1 ∈ Dᶜ}
        · have h5 : (x + latticeVec Λ k, p) ∈ {z : Phase d | z.1 ∈ Dᶜ} := h3.symm ▸ h4
          simp only
          rw [indicator_of_mem h4, indicator_of_mem h5]; rfl
        · have h5 : (x + latticeVec Λ k, p) ∉ {z : Phase d | z.1 ∈ Dᶜ} := h3.symm ▸ h4
          simp only
          rw [indicator_of_notMem h4, indicator_of_notMem h5])
  have h2 : ∀ z ∈ almostIn W D, (ENNReal.ofReal (period W z))⁻¹ * (∫⁻ t in Ioc 0 (period W z),
      {z : Phase d | z.1 ∈ Dᶜ}.indicator (1 : Phase d → ℝ≥0∞) (flow W t z)) = 0 := fun z hz => by
    refine mul_eq_zero_of_right _ ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae hz.2] with t ht
    exact indicator_of_notMem (show flow W t z ∉ {z : Phase d | z.1 ∈ Dᶜ} from fun h => h ht) _
  rw [setLIntegral_congr_fun hA h2, lintegral_zero, eq_comm, lintegral_indicator_one₀
    hDm.nullMeasurableSet, Measure.restrict_apply' hA] at h1
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h1
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  exact ⟨hz.2, hz.1⟩

/-- The integral of `f - f₁` over the momenta. -/
theorem lintegral_turnSq_sphere (hd : 0 < d) (hW : IsPotential W) (x : Pos d) :
    ∫⁻ ζ : Sph d, ENNReal.ofReal (turnSq W (x, √(W x) • (ζ : Pos d))) ∂sphMeas d =
      ENNReal.ofReal (1 - 1 / d) *
        ∫⁻ _ζ : Sph d, ENNReal.ofReal (‖gradient W x‖ ^ 2 / W x) ∂sphMeas d := by
  have hp := hW.pos x
  have hs := Real.sq_sqrt hp.le
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set K := ∫⁻ _ζ : Sph d, ENNReal.ofReal (‖gradient W x‖ ^ 2 / W x) ∂sphMeas d with hK
  set T := ∫⁻ ζ : Sph d, ENNReal.ofReal (turnSq W (x, √(W x) • (ζ : Pos d))) ∂sphMeas d with hT
  set R := ∫⁻ ζ : Sph d, ENNReal.ofReal ((inner ℝ (ζ : Pos d) (gradient W x) : ℝ) ^ 2 / W x)
    ∂sphMeas d with hR
  have hKt : K ≠ ⊤ := by
    rw [hK, lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have e1 : ∀ ζ : Sph d, turnSq W (x, √(W x) • (ζ : Pos d)) =
      ‖gradient W x‖ ^ 2 / W x - (inner ℝ (ζ : Pos d) (gradient W x) : ℝ) ^ 2 / W x := fun ζ => by
    simp only [turnSq, inner_smul_left, conj_trivial]
    rw [div_pow, mul_pow, hs]
    field_simp
  -- `T + R = K`
  have h1 : T + R = K := by
    rw [hT, hR, hK, ← lintegral_add_right _ (by fun_prop)]
    refine lintegral_congr fun ζ => ?_
    have h2 : 0 ≤ turnSq W (x, √(W x) • (ζ : Pos d)) :=
      turnSq_nonneg hW (shellPoint_mem_shell hW.pos (x, ζ))
    rw [← ENNReal.ofReal_add h2 (by positivity), e1]
    congr 1; ring
  -- `d R = K`
  have h3 : (d : ℝ≥0∞) * R = K := by
    have h4 := lintegral_sphere_inner_sq hd (gradient W x)
    have h5 : R = ENNReal.ofReal (W x)⁻¹ *
        ∫⁻ ζ : Sph d, ENNReal.ofReal ((inner ℝ (ζ : Pos d) (gradient W x) : ℝ) ^ 2) ∂sphMeas d := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun ζ => ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm, div_eq_mul_inv]
    rw [h5, mul_left_comm, h4, hK, lintegral_const, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_comm (W x)⁻¹, div_eq_mul_inv]
  have hRt : R ≠ ⊤ := ne_top_of_le_ne_top hKt (h1 ▸ le_add_self)
  have h6 : T = ENNReal.ofReal (1 - 1 / d) * K := by
    refine (ENNReal.add_left_inj hRt).1 ?_
    have h7 : R = ENNReal.ofReal (1 / d) * K := by
      rw [← h3, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        one_div, inv_mul_cancel₀ hd'.ne', ENNReal.ofReal_one, one_mul]
    nth_rewrite 2 [h7]
    rw [h1, ← add_mul, ← ENNReal.ofReal_add (by
      rw [sub_nonneg, div_le_one hd']; exact hd1) (by positivity), sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  exact h6

theorem lintegral_turnSq (hd : 0 < d) (hW : IsPotential W) (g : Geom) {D : Set (Pos d)}
    (hD : MeasurableSet D) :
    ∫⁻ z in {z : Phase d | z.1 ∈ D}, ENNReal.ofReal (turnSq W z) ∂liouville g W =
      ENNReal.ofReal (1 - 1 / d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
        ENNReal.ofReal (‖gradient W z.1‖ ^ 2 / W z.1) ∂liouville g W := by
  have hWm := hW.continuous.measurable
  have hDm : MeasurableSet {z : Phase d | z.1 ∈ D} := measurable_fst hD
  have hm1 : Measurable fun z : Phase d => ENNReal.ofReal (turnSq W z) :=
    (continuous_turnSq hW).measurable.ennreal_ofReal
  have hGm := (continuous_gradient hW).measurable
  have hm2 : Measurable fun z : Phase d => ENNReal.ofReal (‖gradient W z.1‖ ^ 2 / W z.1) :=
    (((hGm.comp measurable_fst).norm.pow_const 2).div (hWm.comp measurable_fst)).ennreal_ofReal
  rw [← lintegral_indicator hDm, ← lintegral_indicator hDm, liouville,
    lintegral_liouvilleOn hWm _ (hm1.indicator hDm),
    lintegral_liouvilleOn hWm _ (hm2.indicator hDm),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ D
  · have e1 : ∀ (F : Phase d → ℝ≥0∞) (ζ : Sph d), {z : Phase d | z.1 ∈ D}.indicator F
        (x, √(W x) • (ζ : Pos d)) = F (x, √(W x) • (ζ : Pos d)) := fun F ζ =>
      indicator_of_mem (show ((x, √(W x) • (ζ : Pos d)) : Phase d) ∈ {z : Phase d | z.1 ∈ D}
        from hx) _
    simp only [e1]
    rw [lintegral_turnSq_sphere hd hW x, mul_left_comm]
  · have e1 : ∀ (F : Phase d → ℝ≥0∞) (ζ : Sph d), {z : Phase d | z.1 ∈ D}.indicator F
        (x, √(W x) • (ζ : Pos d)) = 0 := fun F ζ =>
      indicator_of_notMem (show ((x, √(W x) • (ζ : Pos d)) : Phase d) ∉ {z : Phase d | z.1 ∈ D}
        from hx) _
    simp only [e1, lintegral_zero, mul_zero]

/-- The inequality on one orbit with values in `[0,∞]`. -/
theorem ofReal_frequency_sq_le (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) :
    ENNReal.ofReal (frequency W z ^ 2) ≤ (ENNReal.ofReal (period W z))⁻¹ *
      ∫⁻ t in Ioc 0 (period W z), ENNReal.ofReal (turnSq W (flow W t z)) := by
  have hτ := (period_spec hW hz).1
  have hc : Continuous fun t => turnSq W (flow W t z) :=
    (continuous_turnSq hW).comp (continuous_flow_left hW z)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)
      (Eventually.of_forall fun t => turnSq_nonneg hW ((flow_mem_shell hW t z).2 hz.1)),
    ← ENNReal.ofReal_inv_of_pos hτ, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := frequency_sq_le_turnSq hW hz
  rwa [intervalIntegral.integral_of_le hτ.le] at this

/-- **Lemma 4.3**, with the constant `1 - 1/d`: `∫_{𝒵_D} ω² dσ ≤ (1-1/d) ∫_{x∈D} |∇W|²/W dσ`. -/
theorem lintegral_frequency_le (hd : 0 < d) (hW : IsPotential W)
    (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) (hWg : g.Invariant W) {D : Set (Pos d)}
    (hD : MeasurableSet D) (hDg : g.Invariant fun x => x ∈ D) :
    ∫⁻ z in closedPtsIn W D, ENNReal.ofReal (frequency W z ^ 2) ∂liouville g W ≤
      ENNReal.ofReal (1 - 1 / d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
        ENNReal.ofReal (‖gradient W z.1‖ ^ 2 / W z.1) ∂liouville g W := by
  have hA := measurableSet_almostIn hW hD
  have hm1 : Measurable fun z : Phase d => ENNReal.ofReal (turnSq W z) :=
    (continuous_turnSq hW).measurable.ennreal_ofReal
  have hDm : MeasurableSet {z : Phase d | z.1 ∈ D} := measurable_fst hD
  calc ∫⁻ z in closedPtsIn W D, ENNReal.ofReal (frequency W z ^ 2) ∂liouville g W
      ≤ ∫⁻ z in almostIn W D, ENNReal.ofReal (frequency W z ^ 2) ∂liouville g W :=
        lintegral_mono_set (closedPtsIn_subset W D)
    _ ≤ ∫⁻ z in almostIn W D, (ENNReal.ofReal (period W z))⁻¹ *
          (∫⁻ t in Ioc 0 (period W z), ENNReal.ofReal (turnSq W (flow W t z))) ∂liouville g W :=
        setLIntegral_mono' hA fun z hz => ofReal_frequency_sq_le hW hz.1
    _ = ∫⁻ z in almostIn W D, ENNReal.ofReal (turnSq W z) ∂liouville g W := by
        refine lintegral_closed_orbitMean hd hW hg hWg hA (fun z hz => hz.1)
          (flow_mem_almostIn hW D) (invariant_almostIn hW hWg hDg) hm1 fun p => ?_
        cases g with
        | whole => trivial
        | periodic Λ =>
          intro k x
          simp only [turnSq, gradient_add_of_periodic (hWg k)]
          rw [hWg k x]
    _ ≤ ∫⁻ z in {z : Phase d | z.1 ∈ D}, ENNReal.ofReal (turnSq W z) ∂liouville g W :=
        lintegral_mono_set' ((ae_almostIn hd hW hg hWg hD hDg).mono fun z hz => hz)
    _ = _ := lintegral_turnSq hd hW g hD

/-- `(2π)^{-d} ∫_{x∈D} |∇W|²/W dσ = (8/d) ∫_D |∇√ρ|² dx`. -/
theorem lintegral_gradient_eq (hd : 0 < d) (h : InClass g ρ) {D : Set (Pos d)}
    (hD : MeasurableSet D) :
    ENNReal.ofReal (cPi d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
        ENNReal.ofReal (‖gradient (potential ρ) z.1‖ ^ 2 / potential ρ z.1)
          ∂liouville g (potential ρ) =
      ENNReal.ofReal (8 / d) *
        ∫⁻ x in D ∩ g.cell d, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := by
  have hW := isPotential_of_inClass h
  have hWm := hW.continuous.measurable
  have hGm := (continuous_gradient hW).measurable
  have hL := L0_pos d
  have hm : Measurable fun x : Pos d =>
      ENNReal.ofReal (‖gradient (potential ρ) x‖ ^ 2 / potential ρ x) :=
    ((hGm.norm.pow_const 2).div hWm).ennreal_ofReal
  have hm2 : Measurable fun x : Pos d =>
      ENNReal.ofReal ((2 * Real.pi) ^ d * levelDensity (potential ρ) x) := by
    unfold levelDensity
    exact ((hWm.pow_const _).const_mul _ |>.const_mul _).ennreal_ofReal
  have h1 : ∫⁻ z in {z : Phase d | z.1 ∈ D},
      ENNReal.ofReal (‖gradient (potential ρ) z.1‖ ^ 2 / potential ρ z.1)
        ∂liouville g (potential ρ) = ∫⁻ x in D,
      ENNReal.ofReal (‖gradient (potential ρ) x‖ ^ 2 / potential ρ x)
        ∂(liouville g (potential ρ)).map Prod.fst :=
    (setLIntegral_map hD hm measurable_fst).symm
  rw [h1, liouville, map_fst_liouvilleOn hWm hW.pos,
    restrict_withDensity hD, lintegral_withDensity_eq_lintegral_mul _ hm2 hm,
    Measure.restrict_restrict hD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hWx := hW.pos x
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : (0 : ℝ) ≤ (2 * Real.pi) ^ d * levelDensity (potential ρ) x := by
    unfold levelDensity; positivity
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul (by unfold cPi; positivity),
    ← ENNReal.ofReal_mul (by positivity), norm_gradient_sqrt_sq hd h]
  congr 1
  have h3 : potential ρ x ^ ((d : ℝ) / 2 - 1) =
      potential ρ x ^ ((d : ℝ) / 2 - 2) * potential ρ x := by
    rw [← Real.rpow_add_one hWx.ne']; congr 1; ring
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  rw [cPi, levelDensity, h3]
  field_simp
  ring

/-- `𝒜 ≤ (1 - 1/d)(8/d) P`. -/
theorem orbitWeightE_le (hd : 0 < d) (h : InClass g ρ) :
    orbitWeightE g (potential ρ) ≤
      ENNReal.ofReal (1 - 1 / d) * (ENNReal.ofReal (8 / d) * gradE g ρ) := by
  have hW := isPotential_of_inClass h
  have hg : ∀ Λ, g = .periodic Λ → 0 < Λ := by rintro Λ rfl; exact h.geom.1
  have h1 := lintegral_frequency_le hd hW hg (invariant_potential h) (D := univ) .univ (by
    cases g <;> simp [Geom.Invariant])
  have h2 := lintegral_gradient_eq hd h (D := univ) .univ
  have h3 : closedPtsIn (potential ρ) univ = closedPts (potential ρ) := by
    ext z; simp [closedPtsIn]
  rw [h3] at h1
  rw [univ_inter, ← gradE_eq h] at h2
  rw [orbitWeightE, ← h2, mul_left_comm]
  gcongr

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- **Lemma 4.3**: the proposition `ClosedOrbitWeight` of the statement file. -/
theorem closedOrbitWeight : ClosedOrbitWeight := by
  intro d hd g ρ h
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hW := isPotential_of_inClass h
  have hg : ∀ Λ, g = .periodic Λ → 0 < Λ := by rintro Λ rfl; exact h.geom.1
  have hP := gradE_ne_top h
  have h1 := orbitWeightE_le hd0 h
  have hc : ENNReal.ofReal (1 - 1 / d) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ 1 / d by positivity])
  have h2 : orbitWeightE g (potential ρ) ≤ ENNReal.ofReal (8 / d) * gradE g ρ :=
    h1.trans (mul_le_of_le_one_left' hc)
  refine ⟨fun D hD hDg => ⟨?_, lintegral_gradient_eq hd0 h hD⟩, h2,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) h2, fun hne => ?_⟩
  · exact mul_le_mul' le_rfl ((lintegral_frequency_le hd0 hW hg (invariant_potential h) hD
      hDg).trans (mul_le_of_le_one_left' hc))
  · have hP0 : 0 < energyP g ρ := ENNReal.toReal_pos (gradE_pos h hne).ne' hP
    have h3 : orbitWeight g (potential ρ) ≤ (1 - 1 / d) * (8 / d * energyP g ρ) := by
      have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP)) h1
      have h5 : (0 : ℝ) ≤ 1 - 1 / d := by
        rw [sub_nonneg, div_le_one hd']; exact_mod_cast hd0
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h5,
        ENNReal.toReal_ofReal (by positivity)] at h4
    refine h3.trans_lt ?_
    have h5 : 0 < 8 / d * energyP g ρ := by positivity
    have h6 : (0 : ℝ) < 1 / d := by positivity
    nlinarith

end NextOrder
