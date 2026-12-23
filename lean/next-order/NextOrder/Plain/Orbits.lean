module

public import NextOrder.Plain.Energies

/-!
# The closed orbits and the functional of `NextOrder/Plain/Definitions.lean`

The statement file describes the energy surface as a set of points `(x,p)` with the measure
`liouville g W`.  The definitions with Mathlib only use the coordinates `y = (x,ζ)`, `p = √W(x) ζ`.
Here both descriptions are compared, for the potential `W` of a density of one of the two classes
and for both geometries `g`:

* `eq_flow`, `isFlow_flow`: a flow in the sense of `IsFlow` is the flow of the statement file;
* `ae_orbMeas_iff`, `integral_orbMeas`, `integrable_orbMeas_iff`: null sets and integrals over the
  closed orbits; `liouville_closedPts` the measure of `𝒵`;
* `actionGap_iff`, `isRajchman_iff_tendsto`: the condition on the actions, the measure `ν`;
* `isSignExponent_iff`: the sign exponent;
* `functionalJ_eq_J`: the functional `J_h`;
* `hasExpansion`, `isWellDefined`: Theorem 6.1 and the convergence of all integrals.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

namespace NextOrder.Plain

open Kinetic (Pos)

variable {d : ℕ} {g : Geom} {W ρ V : E d → ℝ}

/-! ## The flow -/

theorem eq_flow (hd : 2 ≤ d) (h : InClass g ρ) {Φ : ℝ → E d × E d → E d × E d}
    (hΦ : IsFlow (potential ρ) Φ) : Φ = flow (potential ρ) := by
  obtain ⟨-, h1, h2, -⟩ := flowWellPosed d hd g ρ h
  funext t z
  have h3 : IsTrajectory (NextOrder.potential ρ) fun t => Φ t z := fun t =>
    ((hΦ z).2 t).1.prodMk ((hΦ z).2 t).2
  exact congrFun ((h1 z).unique ⟨h3, (hΦ z).1⟩ (h2 z)) t

theorem isFlow_flow (hd : 2 ≤ d) (h : InClass g ρ) :
    IsFlow (potential ρ) (flow (potential ρ)) := fun z => by
  obtain ⟨-, -, h2, -⟩ := flowWellPosed d hd g ρ h
  exact ⟨(h2 z).2, fun t => ⟨((h2 z).1 t).fst, ((h2 z).1 t).snd⟩⟩

/-! ## The energy surface in the coordinates `(x,ζ)` -/

theorem measurable_point (hW : IsPotential W) : Measurable (point W) := by
  have : Continuous (point W) := by
    have := hW.smooth.continuous
    unfold point; fun_prop
  exact this.measurable

theorem liouville_eq_map (g : Geom) (W : E d → ℝ) :
    liouville g W = (σ (g.cell d) W).map (point W) := rfl

theorem closedPoints_eq (hW : IsPotential W) :
    closedPoints W (flow W) = point W ⁻¹' closedPts W := by
  ext y
  have h1 : point W y ∈ shell W := by
    change ‖√(W y.1) • (y.2 : E d)‖ ^ 2 = W y.1
    rw [norm_smul, norm_eq_of_mem_sphere y.2, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hW.pos _).le]
  exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩

theorem measurableSet_closedPoints (hW : IsPotential W) :
    MeasurableSet (closedPoints W (flow W)) := by
  rw [closedPoints_eq hW]
  exact measurable_point hW (Dyn.measurableSet_closedPts hW)

theorem orbMeas_eq_map (hW : IsPotential W) : Dyn.orbMeas g W =
    ((σ (g.cell d) W).restrict (closedPoints W (flow W))).map (point W) := by
  rw [closedPoints_eq hW, Dyn.orbMeas, liouville_eq_map,
    Measure.restrict_map (measurable_point hW) (Dyn.measurableSet_closedPts hW)]

/-- The measure of the closed orbits. -/
theorem liouville_closedPts (hW : IsPotential W) :
    liouville g W (closedPts W) = σ (g.cell d) W (closedPoints W (flow W)) := by
  rw [liouville_eq_map, Measure.map_apply (measurable_point hW) (Dyn.measurableSet_closedPts hW),
    closedPoints_eq hW]

/-- What is true for almost every closed orbit, in the two descriptions. -/
theorem ae_of_ae_orbMeas (hW : IsPotential W) {p : E d × E d → Prop}
    (h : ∀ᵐ z ∂liouville g W, z ∈ closedPts W → p z) :
    ∀ᵐ y ∂σ (g.cell d) W, y ∈ closedPoints W (flow W) → p (point W y) := by
  refine (ae_of_ae_map (measurable_point hW).aemeasurable h).mono fun y hy hc => hy ?_
  rwa [closedPoints_eq hW] at hc

theorem ae_orbMeas_iff (hW : IsPotential W) {p : E d × E d → Prop}
    (hp : MeasurableSet {z | z ∈ closedPts W → p z}) :
    (∀ᵐ z ∂liouville g W, z ∈ closedPts W → p z) ↔
      ∀ᵐ y ∂σ (g.cell d) W, y ∈ closedPoints W (flow W) → p (point W y) := by
  rw [liouville_eq_map, ae_map_iff (measurable_point hW).aemeasurable hp, closedPoints_eq hW]
  rfl

theorem integral_orbMeas {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hW : IsPotential W)
    {f : E d × E d → F} (hf : AEStronglyMeasurable f (Dyn.orbMeas g W)) :
    ∫ z, f z ∂Dyn.orbMeas g W =
      ∫ y in closedPoints W (flow W), f (point W y) ∂σ (g.cell d) W := by
  rw [orbMeas_eq_map hW] at hf ⊢
  exact integral_map (measurable_point hW).aemeasurable hf

theorem integrable_orbMeas_iff {F : Type*} [NormedAddCommGroup F] (hW : IsPotential W)
    {f : E d × E d → F} (hf : AEStronglyMeasurable f (Dyn.orbMeas g W)) :
    Integrable f (Dyn.orbMeas g W) ↔
      IntegrableOn (fun y => f (point W y)) (closedPoints W (flow W)) (σ (g.cell d) W) := by
  rw [orbMeas_eq_map hW] at hf ⊢
  exact integrable_map_measure hf (measurable_point hW).aemeasurable

/-! ## The weight of the closed orbits and the measure `ν` -/

theorem orbitWeight_eq_plain (hS : Dyn.Setting g W) :
    NextOrder.orbitWeight g W = orbitWeight (g.cell d) W (flow W) := by
  rw [Dyn.orbitWeight_eq hS, integral_orbMeas hS.pot (Dyn.memLp_frequency hS).integrable_sq.1]
  rfl

/-- The integrand of the Fourier transform of `ν`. -/
theorem integrable_transform (hS : Dyn.Setting g W) (ξ : ℝ) :
    Integrable (fun z => (frequency W z ^ 2 : ℂ) *
      Complex.exp (Complex.I * ξ * NextOrder.action W z)) (Dyn.orbMeas g W) := by
  have h1 := (Dyn.memLp_frequency hS).integrable_sq
  have h2 : AEMeasurable (fun z => Complex.exp (Complex.I * ξ * NextOrder.action W z))
      (Dyn.orbMeas g W) :=
    Complex.measurable_exp.comp_aemeasurable (aemeasurable_const.mul
      (Complex.measurable_ofReal.comp_aemeasurable (Dyn.aemeasurable_action hS.pot)))
  have h3 : AEStronglyMeasurable (fun z => (frequency W z ^ 2 : ℂ)) (Dyn.orbMeas g W) := by
    simpa using (Complex.continuous_ofReal.comp_aestronglyMeasurable h1.1)
  refine h1.mono' (h3.mul h2.aestronglyMeasurable) (.of_forall fun z => le_of_eq ?_)
  have h4 : Complex.I * ξ * NextOrder.action W z = ((ξ * NextOrder.action W z : ℝ) : ℂ) *
      Complex.I := by push_cast; ring
  rw [norm_mul, h4, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- `actionTransform` is the Fourier transform of `ν`. -/
theorem integral_actionMeasure_eq (hS : Dyn.Setting g W) (ξ : ℝ) :
    ∫ a, Complex.exp (Complex.I * ξ * a) ∂actionMeasure g W =
      actionTransform (g.cell d) W (flow W) ξ := by
  rw [Ex.integral_actionMeasure hS.pot, integral_orbMeas hS.pot (integrable_transform hS ξ).1,
    actionTransform]
  refine congrArg ((cPi d : ℂ) * ·) (setIntegral_congr_fun (measurableSet_closedPoints hS.pot)
    fun y _ => ?_)
  simp only [ωsq, Complex.ofReal_pow]
  rfl

theorem isRajchman_iff_tendsto (hd : 2 ≤ d) (h : InClass g ρ) :
    IsRajchman (actionMeasure g (potential ρ)) ↔
      Tendsto (actionTransform (g.cell d) (potential ρ) (flow (potential ρ))) atTop (𝓝 0) := by
  have hS : Dyn.Setting g (potential ρ) := Dyn.setting_of_inClass hd h
  refine (and_iff_right (Ex.isFiniteMeasure_actionMeasure hd (h.adm hd))).trans ?_
  exact tendsto_congr (integral_actionMeasure_eq hS)

theorem actionGap_iff (hW : IsPotential W) :
    ActionGap g W ↔ ActionsBoundedBelow (g.cell d) W (flow W) := by
  refine exists_congr fun S₀ => and_congr_right fun _ => ae_orbMeas_iff hW ?_
  have e : {z | z ∈ closedPts W → S₀ ≤ NextOrder.action W z} = (closedPts W)ᶜ ∪
      (closedPts W ∩ {z | S₀ ≤ (closedPts W).indicator (NextOrder.action W) z}) := by
    ext z
    by_cases hz : z ∈ closedPts W <;> simp [hz]
  rw [e]
  have hZ := Dyn.measurableSet_closedPts hW
  exact (MeasurableSet.compl hZ).union
    (MeasurableSet.inter hZ (measurableSet_le measurable_const (Dyn.measurable_action hW)))

/-! ## The sign exponent -/

/-- `IsSign` in terms of the end values of the square roots in the statement file. -/
theorem isSign_iff {z : E d × E d} {μ : ℕ} : IsSign (flow W) z μ ↔ μ ≤ 1 ∧
    ∃ w₁ w₂, IsSqrtEnd (fun t => NextOrder.gaussDet (fderiv ℝ (flow W t) z))
        (NextOrder.period W z) w₁ ∧
      IsSqrtEnd (fun s => NextOrder.gaussDet (returnPath W z s)) 1 w₂ ∧ w₁ = (-1) ^ μ * w₂ := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨r₁, r₂, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨_, _, ⟨r₁, h1, h3, h5, rfl⟩, ⟨r₂, h2, h4, h6, rfl⟩, h7⟩
  · rintro ⟨w₁, w₂, ⟨r₁, h1, h3, h5, rfl⟩, ⟨r₂, h2, h4, h6, rfl⟩, h7⟩
    exact ⟨r₁, r₂, h1, h2, h3, h4, h5, h6, h7⟩

/-- For almost every closed orbit there is exactly one sign exponent, and it is `signExp`. -/
theorem ae_isSign_iff (hd : 2 ≤ d) (h : InClass g ρ) :
    ∀ᵐ z ∂liouville g (potential ρ), z ∈ closedPts (potential ρ) →
      ∀ μ, IsSign (flow (potential ρ)) z μ ↔ μ = signExp (potential ρ) z := by
  filter_upwards [signExponentWellDefined d hd g ρ h] with z hz hzZ μ
  obtain ⟨-, h1, -⟩ := hz hzZ
  obtain ⟨w₁, w₂, h2, h3, h4⟩ := h1 1 le_rfl
  simp only [Nat.cast_one, one_mul] at h2 h3 h4
  change w₁ = (-1) ^ signExp (potential ρ) z * w₂ at h4
  have hle : signExp (potential ρ) z ≤ 1 := by unfold signExp; split_ifs <;> simp
  have hne : w₂ ≠ 0 := by
    obtain ⟨r, -, -, h5, h6⟩ := (h3 w₂).2 rfl
    have h7 := h5 1 ⟨zero_le_one, le_rfl⟩
    have h8 : NextOrder.gaussDet (returnPath (potential ρ) z 1) ≠ 0 := by
      have e : returnPath (potential ρ) z 1 =
          fderiv ℝ (flow (potential ρ) (NextOrder.period (potential ρ) z)) z := by
        simp [returnPath]
      rw [e]
      exact Dyn.gaussDet_ne_zero (Dyn.isSympl_monodromy (Dyn.isPotential_of_inClass h) z)
    rintro rfl
    rw [h6] at h7
    exact h8 (h7.symm.trans (zero_pow two_ne_zero))
  rw [isSign_iff]
  constructor
  · rintro ⟨hμ, w₁', w₂', h5, h6, h7⟩
    obtain rfl := (h2 _).1 h5
    obtain rfl := (h3 _).1 h6
    have h8 := mul_right_cancel₀ hne (h4.symm.trans h7)
    generalize signExp (potential ρ) z = n at hle h8 ⊢
    have h9 : n = 0 ∨ n = 1 := by omega
    have h10 : μ = 0 ∨ μ = 1 := by omega
    rcases h9 with rfl | rfl <;> rcases h10 with rfl | rfl <;> first | rfl | (norm_num at h8)
  · rintro rfl
    exact ⟨hle, w₁, w₂, (h2 _).2 rfl, (h3 _).2 rfl, h4⟩

theorem isSignExponent_iff (hd : 2 ≤ d) (h : InClass g ρ)
    {μ : E d × Metric.sphere (0 : E d) 1 → ℕ} :
    IsSignExponent (g.cell d) (potential ρ) (flow (potential ρ)) μ ↔
      ∀ᵐ y ∂σ (g.cell d) (potential ρ), y ∈ closedPoints (potential ρ) (flow (potential ρ)) →
        μ y = signExp (potential ρ) (point (potential ρ) y) := by
  refine eventually_congr ((ae_of_ae_orbMeas (Dyn.isPotential_of_inClass h)
    (ae_isSign_iff hd h)).mono fun y hy => ?_)
  exact forall_congr' fun hc => hy hc _

/-! ## The functional -/

theorem orbitTerm_eq {μ : E d × Metric.sphere (0 : E d) 1 → ℕ}
    {y : E d × Metric.sphere (0 : E d) 1} (hy : μ y = signExp W (point W y)) (h : ℝ) :
    orbitTerm W (flow W) μ h V y = Dyn.phaseTerm W h V (point W y) := by
  rw [orbitTerm, hy]; rfl

/-- The functional of the statement file is `J_h`. -/
theorem functionalJ_eq_J (hd : 2 ≤ d) (hρ : InClass g ρ)
    {μ : E d × Metric.sphere (0 : E d) 1 → ℕ}
    (hμ : IsSignExponent (g.cell d) (potential ρ) (flow (potential ρ)) μ)
    (hV : IsTrial g (potential ρ) V) (h : ℝ) :
    functionalJ g (potential ρ) h V = J (g.cell d) (potential ρ) (flow (potential ρ)) μ h V := by
  have hS : Dyn.Setting g (potential ρ) := Dyn.setting_of_inClass hd hρ
  have h1 := (Dyn.integrable_phaseTerm (by omega) hS hV h).1
  rw [Dyn.functionalJ_eq, integral_orbMeas hS.pot h1, J]
  have h2 : ∫ y in closedPoints (potential ρ) (flow (potential ρ)),
      Dyn.phaseTerm (potential ρ) h V (point (potential ρ) y) ∂σ (g.cell d) (potential ρ) =
      ∫ y in closedPoints (potential ρ) (flow (potential ρ)),
        orbitTerm (potential ρ) (flow (potential ρ)) μ h V y ∂σ (g.cell d) (potential ρ) := by
    refine setIntegral_congr_ae (measurableSet_closedPoints hS.pot) ?_
    filter_upwards [(isSignExponent_iff hd hρ).1 hμ] with y hy hc
    exact (orbitTerm_eq (hy hc) h).symm
  rw [h2]
  rfl

theorem trial_whole (W : E d → ℝ) : trial univ W = {V | IsTrial .whole W V} :=
  Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.memLp⟩

theorem trial_periodic (Λ : ℝ) (W : E d → ℝ) :
    trial (cell d Λ) W ∩ {V | IsPeriodic Λ V} = {V | IsTrial (.periodic Λ) W V} :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.memLp, h.invariant⟩⟩

/-- A maximiser of `J_h` has the value `m_h`. -/
theorem J_eq_mh (hd : 2 ≤ d) (hρ : InClass g ρ) {μ : E d × Metric.sphere (0 : E d) 1 → ℕ}
    (hμ : IsSignExponent (g.cell d) (potential ρ) (flow (potential ρ)) μ) {h : ℝ} (hh : 0 < h)
    (hV : IsTrial g (potential ρ) V) : J (g.cell d) (potential ρ) (flow (potential ρ)) μ h V =
      mh g (potential ρ) h ↔ IsMaxOn (J (g.cell d) (potential ρ) (flow (potential ρ)) μ h)
        {V | IsTrial g (potential ρ) V} V := by
  obtain ⟨⟨V₁, h1, h2⟩, h3⟩ := ((functionalJ_properties d hd g ρ hρ).1 h hh).2.1
  change functionalJ g (potential ρ) h V₁ = mh g (potential ρ) h at h2
  rw [← functionalJ_eq_J hd hρ hμ hV]
  constructor
  · intro h4 V' hV'
    change J _ _ _ _ _ _ ≤ J _ _ _ _ _ _
    rw [← functionalJ_eq_J hd hρ hμ hV, ← functionalJ_eq_J hd hρ hμ hV', h4]
    exact h3 ⟨V', hV', rfl⟩
  · intro h4
    refine le_antisymm (h3 ⟨V, hV, rfl⟩) ?_
    have h5 : J _ _ _ _ _ _ ≤ J _ _ _ _ _ _ := h4 h1
    rwa [← functionalJ_eq_J hd hρ hμ hV, ← functionalJ_eq_J hd hρ hμ h1, h2] at h5

/-- **Theorem 6.1**, for both geometries.  `energy` is the kinetic energy of the geometry. -/
theorem hasExpansion (hd : 2 ≤ d) (hρ : InClass g ρ) {μ : E d × Metric.sphere (0 : E d) 1 → ℕ}
    (hμ : IsSignExponent (g.cell d) (potential ρ) (flow (potential ρ)) μ)
    {energy : (E d → ℝ) → ℝ}
    (hT : ∀ c : ℝ, 0 < c → energyT g (mult c ρ) = energy fun x => c * ρ x) :
    HasExpansion energy (g.cell d) {V | IsTrial g (potential ρ) V} ρ (flow (potential ρ)) μ := by
  have hS : Dyn.Setting g (potential ρ) := Dyn.setting_of_inClass hd hρ
  obtain ⟨-, -, hE, hbd⟩ := expansion d hd g ρ hρ
  refine ⟨fun h hh => ?_, fun ε hε => ?_⟩
  · obtain ⟨⟨V₁, h1, h2⟩, -⟩ := ((functionalJ_properties d hd g ρ hρ).1 h hh).2.1
    have h3 : J (g.cell d) (potential ρ) (flow (potential ρ)) μ h V₁ = mh g (potential ρ) h :=
      (functionalJ_eq_J hd hρ hμ h1 h).symm.trans h2
    refine ⟨V₁, h1, (J_eq_mh hd hρ hμ hh h1).1 h3, ?_⟩
    rw [h3, ← orbitWeight_eq_plain hS]
    exact hbd h hh
  · obtain ⟨h₀, h1, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((Asymptotics.isLittleO_iff.1 hE) hε)
    refine ⟨h₀, h1, fun h hh hh' V₀ h3 h4 => ?_⟩
    have h5 := h2 ⟨hh, hh'⟩
    change ‖semiT g h ρ - (energyB g ρ + h ^ 2 * (expectedCoeff d * energyP g ρ +
      mh g (potential ρ) h))‖ ≤ ε * ‖h ^ 2‖ at h5
    rw [semiT, hT _ (by positivity), energyB_eq hρ, energyP_eq hρ,
      ← (J_eq_mh hd hρ hμ hh h3).2 h4, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h5
    exact h5

/-! ## All integrals converge -/

theorem integrableOn_bulk (h : InClass g ρ) :
    IntegrableOn (fun x => ρ x ^ (1 + 2 / d : ℝ)) (g.cell d) := by
  have hp : (0 : ℝ) ≤ 2 / d := by positivity
  have hc : Continuous fun x => ρ x ^ (1 + 2 / d : ℝ) :=
    h.smooth.continuous.rpow_const fun x => Or.inr (by linarith)
  cases g with
  | whole =>
    obtain ⟨-, h2, ⟨M, h3⟩, h4, -⟩ := regular_iff.2 h
    rw [Geom.cell, integrableOn_univ]
    refine (h4.const_mul (M ^ (2 / d : ℝ))).mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h2 x).le _), Real.rpow_add (h2 x), Real.rpow_one,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h2 x).le (h3 x) hp) (h2 x).le
  | periodic Λ =>
    have hb : Bornology.IsBounded (Geom.cell d (.periodic Λ)) := Loc.isBounded_geomCell Λ
    exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem integrableOn_grad (h : InClass g ρ) :
    IntegrableOn (fun x => ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x)) (g.cell d) := by
  cases g with
  | whole => exact (regular_iff.2 h).2.2.2.2.integrableOn
  | periodic Λ =>
    have hb : Bornology.IsBounded (Geom.cell d (.periodic Λ)) := Loc.isBounded_geomCell Λ
    have hc : Continuous fun x => ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) :=
      ((h.smooth.continuous_fderiv (by simp)).norm.pow 2).div
        (continuous_const.mul h.smooth.continuous) fun x => by have := h.pos x; positivity
    exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem isWellDefined (hd : 2 ≤ d) (hρ : InClass g ρ) :
    IsWellDefined (g.cell d) {V | IsTrial g (potential ρ) V} ρ := by
  have hS : Dyn.Setting g (potential ρ) := Dyn.setting_of_inClass hd hρ
  have hω := (Dyn.memLp_frequency hS).integrable_sq
  have hsign : IsSignExponent (g.cell d) (potential ρ) (flow (potential ρ))
      fun y => signExp (potential ρ) (point (potential ρ) y) :=
    (isSignExponent_iff hd hρ).2 (.of_forall fun _ _ => rfl)
  refine ⟨integrableOn_bulk hρ, integrableOn_grad hρ, hS.pot.smooth, flow (potential ρ),
    isFlow_flow hd hρ, fun Φ hΦ => eq_flow hd hρ hΦ, (flowWellPosed d hd g ρ hρ).2.2.2.1,
    measurableSet_closedPoints hS.pot, fun y hy => ?_,
    (integrable_orbMeas_iff hS.pot hω.1).1 hω, fun ξ => ?_, _, hsign, fun μ hμ => ?_,
    fun V hV => ⟨?_, fun h _ => ?_⟩⟩
  · rw [closedPoints_eq hS.pot] at hy
    exact Dyn.period_spec hS.pot hy
  · have h1 := integrable_transform hS ξ
    refine ((integrable_orbMeas_iff hS.pot h1.1).1 h1).congr (.of_forall fun y => ?_)
    simp only [ωsq, Complex.ofReal_pow]
    rfl
  · exact (isSignExponent_iff hd hρ).1 hμ
  · refine (ae_of_ae_orbMeas hS.pot (Dyn.ae_memLp_orbit (by omega) hS hV)).mono fun y hy hc => ?_
    rw [closedPoints_eq hS.pot] at hc
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (Dyn.period_spec hS.pot hc).1.le).2 ?_
    exact (hy (by rwa [closedPoints_eq hS.pot])).integrable one_le_two
  · have h1 := Dyn.integrable_phaseTerm (by omega) hS hV h
    exact (integrable_orbMeas_iff hS.pot h1.1).1 h1

end NextOrder.Plain
