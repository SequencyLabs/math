module

public import NextOrder.Dynamics.Action
public import NextOrder.Dynamics.AnalyticZeros
public import NextOrder.Dynamics.Compare
public import NextOrder.Dynamics.Functional

/-!
# What the other parts use from the folder `Dynamics`

In the shared definitions of `NextOrder/Defs.lean` and for admissible potentials (`Adm g W`):

* `InClass.adm`: the potential of a density of the class is admissible; `energyP_pos`;
* the flow, the measure `σ`, closed orbits, Lemmas 4.1 and 4.2 (`isGlobalFlow`, `energyH_flow`,
  `flow_congr`, `lintegral_liouville_flow`, `liouville_eq_zero_iff`, `loops`,
  `goodReturn_of_hasReturnTime`, ...);
* the weight of the closed orbits (`lintegral_orbitMean`, `weight_le`, `lintegral_gradient_sq`,
  `orbitWeight_pos_iff`);
* the functional `J_h` (`orbitMean_sq_le`, `integrableOn_bern`, `functionalJ_congr`,
  `concaveOn_functionalJ`, `functionalJ_lipschitz`, `exists_max_functionalJ`, `functionalJ_bounds`,
  `isGreatest_mh`, `mh_bounds`, `IsTrial.sub`, `quadTerm_le_two`);
* `GoodReturn.isReturnForm`, `IsReturnForm.quadFlow_eq_returnPath`, `IsRootAlong.isSqrtEnd_iff`: the
  definitions of the plans and those of the statement file.

Other statements have their final form in the folder already: `contDiff_flow'`, `flow_translate`,
`isSympl_linFlow`, `norm_pos_sub_le`, `no_return`, `liouvilleOn_eq_restrict`, `ae_mem_shell`,
`map_fst_liouvilleOn`, `ae_liouvilleOn_iff`, `liouvilleOn_pos`, `period_spec`, `flow_eq_self_iff`,
`flow_mem_closedPts`, `period_flow`, `measurableSet_closedPts`, `measurable_period`,
`measurable_action`, `measurable_orbitMean`, `exists_return_functions`,
`gaussDet_ne_zero`, `action_eq_act`, `contDiff_act`, `fderiv_act`, `exists_atom_of_open`,
`ae_liouvilleOn_iff_ae`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

/-! ### The potential of a density of the class -/

/-- C1.  The potential of a density of the class is admissible. -/
theorem InClass.adm (hd : 2 ≤ d) (h : InClass g ρ) : Adm g (potential ρ) where
  toIsPotential := Dyn.isPotential_of_inClass h
  proper := by
    cases g with
    | whole => trivial
    | periodic Λ => exact h.geom.1
  invariant := Dyn.invariant_potential h
  fin := by
    have hd0 : 0 < d := by omega
    have hc : 0 < (d : ℝ) ^ 2 / 16 * L0 d := by have := Dyn.L0_pos d; positivity
    have h1 := Dyn.gradE_ne_top h
    rw [Dyn.gradE_eq h] at h1
    have e : ∀ x, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) =
        ENNReal.ofReal ((d : ℝ) ^ 2 / 16 * L0 d) *
          ENNReal.ofReal (‖gradient (potential ρ) x‖ ^ 2 * potential ρ x ^ ((d : ℝ) / 2 - 2)) := by
      intro x
      rw [Dyn.norm_gradient_sqrt_sq hd0 h x, ← ENNReal.ofReal_mul hc.le]
      congr 1; ring
    simp only [e] at h1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    intro h2
    rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at h1
    exact h1 rfl

/-- C6.  `P(ρ) > 0` unless `ρ` is constant. -/
theorem energyP_pos (h : InClass g ρ) (hne : ∃ x y, ρ x ≠ ρ y) : 0 < energyP g ρ :=
  ENNReal.toReal_pos (Dyn.gradE_pos h hne).ne' (Dyn.gradE_ne_top h)

namespace Dyn

/-! ### The flow -/

/-- B1.  The first auxiliary fact of the statement file. -/
theorem flowWellPosed : FlowWellPosed := NextOrder.flowWellPosed

/-- B1.  `flow W` is the global flow of `(2p, ∇W)`. -/
theorem isGlobalFlow (hW : NextOrder.IsPotential W) :
    NextOrder.IsGlobalFlow (hamField W) (flow W) := IsPotential.isGlobalFlow hW

/-- B1.  Conservation of the energy. -/
theorem energyH_flow (hW : NextOrder.IsPotential W) (t : ℝ) (z : Phase d) :
    energyH W (flow W t z) = energyH W z := ham_flow hW t z

/-- A6.  Two potentials that agree on an open set of positions which contains the orbit. -/
theorem flow_congr {W' : Pos d → ℝ} (hW : NextOrder.IsPotential W) (hW' : NextOrder.IsPotential W')
    {S : Set (Pos d)} (hS : IsOpen S) (h : EqOn W W' S) {T : ℝ} (_hT : 0 ≤ T) {z : Phase d}
    (hz : ∀ t ∈ Icc 0 T, (flow W t z).1 ∈ S) :
    ∀ᶠ z' in 𝓝 z, ∀ t ∈ Icc 0 T, flow W' t z' = flow W t z' := by
  have hS' : IsOpen {z : Phase d | z.1 ∈ S} := hS.preimage continuous_fst
  have hW1 : ContDiff ℝ (1 + 1) W' := hW'.smooth.of_le (by norm_cast)
  refine globalFlow_congr (isGlobalFlow hW) (isGlobalFlow hW') (contDiff_hamField hW1) hS'
    (fun y hy => ?_) hz
  have h1 : W =ᶠ[𝓝 y.1] W' := h.eventuallyEq_of_mem (hS.mem_nhds hy)
  simp only [hamField, h1.gradient_eq]

/-! ### The measure `σ` -/

/-- The lattice of an admissible potential is not degenerate. -/
theorem lattice_pos (hW : Adm g W) : ∀ Λ, g = .periodic Λ → 0 < Λ := by
  rintro Λ rfl; exact hW.proper

/-- B4, B5.  `σ` per cell is invariant, for periodic functions. -/
theorem lintegral_liouville_flow (hd : 1 ≤ d) (hW : Adm g W) {F : Phase d → ℝ≥0∞}
    (hF : Measurable F) (hp : ∀ p : Pos d, g.Invariant fun x => F (x, p)) (t : ℝ) :
    ∫⁻ z, F (flow W t z) ∂liouville g W = ∫⁻ z, F z ∂liouville g W :=
  lintegral_flow_liouville hd hW.toIsPotential (lattice_pos hW) hW.invariant hF hp t

/-- B5.  An invariant set is null per cell if and only if it is null. -/
theorem liouville_eq_zero_iff (hW : Adm g W) {E : Set (Phase d)}
    (hE : ∀ p : Pos d, g.Invariant fun x => (x, p) ∈ E) :
    liouville g W E = 0 ↔ liouvilleOn W univ E = 0 :=
  liouville_null_iff hW.toIsPotential (lattice_pos hW) hW.invariant hE

/-- `σ` as a limit of two-sided thin shells. -/
theorem liouvilleIsDelta : LiouvilleIsDelta := NextOrder.liouvilleIsDelta

/-! ### Closed orbits -/

/-- C1. -/
theorem closedPts_invariant (hW : Adm g W) (p : Pos d) :
    g.Invariant fun x => (x, p) ∈ closedPts W := by
  cases g with
  | whole => trivial
  | periodic Λ =>
    intro k x
    exact propext (closedPts_translate hW.toIsPotential (fun x => hW.invariant k x) (x, p))

/-- C2. -/
theorem hasFDerivAt_shellMap (hW : NextOrder.IsPotential W) {y : Phase d} (hy : y.2 ≠ 0) :
    ∃ P : Phase d →L[ℝ] Phase d, HasFDerivAt (shellMap W) P y ∧ (∀ w, (P w).1 = w.1) ∧
      ∀ a : Phase d, omega (hamField W (shellMap W y)) a = 0 ↔ ∃ w, P w = a := by
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_hasFDerivAt_shellMap hW hy
  exact ⟨P, h1, h2, fun a => ⟨h4 a, by rintro ⟨w, rfl⟩; exact h3 w⟩⟩

/-- C3, Lemma 4.1. -/
theorem loops (hd : 2 ≤ d) (hW : NextOrder.IsPotential W) : ∀ᵐ z ∂liouvilleOn W univ, ∀ t : ℝ,
    (flow W t z).1 = z.1 → flow W t z = z := ae_loops (by omega) hW univ

/-- The first claim of Lemma 4.2: a smooth return time on a set of density one. -/
theorem hasReturnTime_ae (_hd : 2 ≤ d) (hW : NextOrder.IsPotential W) :
    ∀ᵐ z ∂liouvilleOn W univ, z ∈ closedPts W → HasReturnTime W z := ae_hasReturnTime hW

/-- The third claim of Lemma 4.2. -/
theorem returnForm_unique (_hd : 2 ≤ d) (_hW : NextOrder.IsPotential W) {z : Phase d}
    (_hz : z ∈ closedPts W) {m m' : Phase d} {c c' : ℝ} (h : IsReturnForm W z m c)
    (h' : IsReturnForm W z m' c') (v : Phase d) :
    pair (dH W z) v * pair m v + c / 2 * pair (dH W z) v ^ 2 =
      pair (dH W z) v * pair m' v + c' / 2 * pair (dH W z) v ^ 2 :=
  returnForm_unique_of_isReturnForm h h' v

/-- The second claim of Lemma 4.2, for every point with a return time. -/
theorem goodReturn_of_hasReturnTime (hd : 2 ≤ d) (hW : NextOrder.IsPotential W) {z : Phase d}
    (hz : z ∈ closedPts W) (h : HasReturnTime W z) : GoodReturn W z :=
  ⟨hz, exists_normalForm (by omega) hW hz h⟩

/-! ### The normal form of the return map and the sign exponent -/

/-- The potential of an admissible pair satisfies the assumptions for the flow. -/
theorem _root_.NextOrder.Pots.isPotential {v₀ B : ℝ} (hW : Pots W V v₀ B) :
    NextOrder.IsPotential W :=
  ⟨hW.W_smooth, fun x => hW.v₀_pos.trans_le (hW.lower x), B, hW.upper⟩

theorem _root_.NextOrder.IsPotential.measurable (hW : NextOrder.IsPotential W) : Measurable W :=
  hW.smooth.continuous.measurable

/-- The normal form of the plans (`GoodReturn`) is the one of the statement file, with `c = 0`. -/
theorem _root_.NextOrder.GoodReturn.isReturnForm {z : Phase d} (h : GoodReturn W z) :
    ∃ (m : Phase d) (c : ℝ), IsReturnForm W z m c := by
  obtain ⟨Y, hY, hf⟩ := h.form
  have e' (v : Phase d) : pair (-Y.2, Y.1) v = omega Y v := by
    simp only [pair, omega, inner_neg_left]; ring
  have hm : hamVec (-Y.2, Y.1) = Y := by simp [hamVec]
  have hc : pair (dH W z) (hamVec (-Y.2, Y.1)) = 0 := by rw [hm, ← omega_hamField, hY]
  refine ⟨(-Y.2, Y.1), 0, hc, ?_⟩
  rw [quadFlow_eq hc, one_smul]
  refine ContinuousLinearMap.ext fun v => ?_
  change linFlow W (period W z) z v = v + quadField (dH W z) (-Y.2, Y.1) 0 v
  rw [hf, quadField_apply, ← omega_hamField, e', hm, hamVec_dH, zero_smul, add_zero, add_assoc]

/-- `returnPath` is the flow of `Q`. -/
theorem _root_.NextOrder.IsReturnForm.quadFlow_eq_returnPath {z m : Phase d} {c : ℝ}
    (h : IsReturnForm W z m c) (s : ℝ) : quadFlow (dH W z) m c s = returnPath W z s := by
  rw [quadFlow_eq h.commute, returnPath, h.monodromy, quadFlow_eq h.commute, one_smul,
    add_sub_cancel_left]

/-- Almost every closed orbit is good. -/
theorem goodReturn_ae (hd : 2 ≤ d) (hW : NextOrder.IsPotential W) :
    ∀ᵐ z ∂liouvilleOn W univ, z ∈ closedPts W → GoodReturn W z :=
  (hasReturnTime_ae hd hW).mono fun _ hz h => goodReturn_of_hasReturnTime hd hW h (hz h)

/-- The end value on `[0,b]` in the statement file and the root on `ℝ` in the plans. -/
theorem _root_.NextOrder.IsRootAlong.isSqrtEnd_iff {M : ℝ → Phase d →L[ℝ] Phase d} {r : ℝ → ℂ}
    (hr : IsRootAlong M r) (h0 : ∀ t, gaussDet (M t) ≠ 0) {b : ℝ} (hb : 0 ≤ b) (w : ℂ) :
    IsSqrtEnd (fun t => gaussDet (M t)) b w ↔ w = r b := by
  constructor
  · rintro ⟨r', hc, h1, h2, rfl⟩
    refine isPreconnected_Icc.eq_of_sq_eq hc hr.continuous.continuousOn (fun t ht => ?_)
      (fun {t} ht h => h0 t (by rw [← hr.sq, h, zero_pow two_ne_zero]))
      (left_mem_Icc.2 hb) (by rw [h1, hr.start]) (right_mem_Icc.2 hb)
    rw [Pi.pow_apply, Pi.pow_apply, h2 t ht, hr.sq]
  · rintro rfl
    exact ⟨r, hr.continuous.continuousOn, hr.start, fun t _ => hr.sq t, rfl⟩

/-! ### The action -/

/-- C6. -/
theorem action_invariant (hW : Adm g W) (a : ℝ) (p : Pos d) :
    g.Invariant fun x => (x, p) ∈ {z | z ∈ closedPts W ∧ action W z = a} :=
  invariant_action hW.toIsPotential hW.invariant a p

/-- C7. -/
theorem analytic_eq_zero {G : Set (Phase d)} (hG : IsOpen G) (hG' : IsPreconnected G)
    {f : Phase d → ℝ} (hf : AnalyticOnNhd ℝ f G) (h : 0 < volume {z | z ∈ G ∧ f z = 0}) :
    ∀ z ∈ G, f z = 0 := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact analytic_eq_zero_of_measure volume hG hG' hf h

/-! ### The weight of the closed orbits -/

/-- D0.  The mean over the orbit has the same integral, for periodic `f ≥ 0`. -/
theorem lintegral_orbitMean (hd : 1 ≤ d) (hW : Adm g W) {A : Set (Phase d)} (hA : MeasurableSet A)
    (hAZ : A ⊆ closedPts W) (hAf : ∀ t z, flow W t z ∈ A ↔ z ∈ A)
    (hAi : ∀ p : Pos d, g.Invariant fun x => (x, p) ∈ A) {f : Phase d → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∀ p : Pos d, g.Invariant fun x => f (x, p)) :
    ∫⁻ z in A, (ENNReal.ofReal (period W z))⁻¹ *
        (∫⁻ t in Ioc 0 (period W z), f (flow W t z)) ∂liouville g W =
      ∫⁻ z in A, f z ∂liouville g W :=
  lintegral_closed_orbitMean hd hW.toIsPotential (lattice_pos hW) hW.invariant hA hAZ hAf hAi hf hfi

/-- D2 (with D1). -/
theorem frequency_sq_le (hW : NextOrder.IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) :
    frequency W z ^ 2 ≤ (period W z)⁻¹ * ∫ t in (0 : ℝ)..period W z,
      (‖gradient W (flow W t z).1‖ ^ 2 / W (flow W t z).1 -
        (⟪(flow W t z).2, gradient W (flow W t z).1⟫_ℝ / W (flow W t z).1) ^ 2) :=
  frequency_sq_le_turnSq hW hz

/-- D3, Lemma 4.3 with the better constant `1 - 1/d`. -/
theorem weight_le (hd : 2 ≤ d) (hW : Adm g W) {D : Set (Pos d)} (hD : MeasurableSet D)
    (hDi : g.Invariant fun x => x ∈ D) :
    ∫⁻ z in closedPtsIn W D, ENNReal.ofReal (frequency W z ^ 2) ∂liouville g W ≤
      ENNReal.ofReal (1 - 1 / d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
        ENNReal.ofReal (‖gradient W z.1‖ ^ 2 / W z.1) ∂liouville g W :=
  lintegral_frequency_le (by omega) hW.toIsPotential (lattice_pos hW) hW.invariant hD hDi

/-- D3, the constant `8/d`; `W = potential ρ`. -/
theorem lintegral_gradient_sq (hd : 2 ≤ d) (hρ : InClass g ρ) {D : Set (Pos d)}
    (hD : MeasurableSet D) : ENNReal.ofReal (cPi d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
        ENNReal.ofReal (‖gradient (potential ρ) z.1‖ ^ 2 / potential ρ z.1)
          ∂liouville g (potential ρ) =
      ENNReal.ofReal (8 / d) *
        ∫⁻ x in D ∩ g.cell d, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) :=
  lintegral_gradient_eq (by omega) hρ hD

/-- The gradient term of an admissible potential is finite. -/
theorem lintegral_gradient_ne_top (hd : 2 ≤ d) (hW : Adm g W) :
    ∫⁻ z, ENNReal.ofReal (‖gradient W z.1‖ ^ 2 / W z.1) ∂liouville g W ≠ ⊤ := by
  have hP := hW.toIsPotential
  have hm : Measurable fun x => ENNReal.ofReal (‖gradient W x‖ ^ 2 / W x) :=
    (((continuous_gradient hP).measurable.norm.pow_const 2).div
      hP.smooth.continuous.measurable).ennreal_ofReal
  rw [lintegral_fst_liouville hP g hm, trialMeas, lintegral_withDensity_eq_lintegral_mul _
    (measurable_levelDensity hP).ennreal_ofReal hm]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have e : ∀ x, ((fun x => ENNReal.ofReal (levelDensity W x)) *
      fun x => ENNReal.ofReal (‖gradient W x‖ ^ 2 / W x)) x = ENNReal.ofReal (d / 2 * L0 d) *
        ENNReal.ofReal (‖gradient W x‖ ^ 2 * W x ^ ((d : ℝ) / 2 - 2)) := fun x => by
    have h0 := hP.pos x
    have h1 := L0_pos d
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (levelDensity_pos (by omega) hP x).le,
      ← ENNReal.ofReal_mul (by positivity), levelDensity]
    congr 1
    have h2 : W x ^ ((d : ℝ) / 2 - 1) = W x ^ ((d : ℝ) / 2 - 2) * W x := by
      rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    rw [h2]; field_simp
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.fin

/-- An admissible potential satisfies the assumptions of the files on the functional. -/
theorem setting_of_adm (hd : 2 ≤ d) (hW : Adm g W) : Setting g W where
  pot := hW.toIsPotential
  latt := lattice_pos hW
  inv := hW.invariant
  fin := by
    have h := weight_le hd hW MeasurableSet.univ (by cases g <;> simp [Geom.Invariant])
    have e : closedPtsIn W univ = closedPts W := by simp [closedPtsIn]
    have e' : {z : Phase d | z.1 ∈ (univ : Set (Pos d))} = univ := by simp
    rw [e, e', Measure.restrict_univ] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_gradient_ne_top hd hW)) h

/-- D3.  `ω > 0` on `𝒵`. -/
theorem orbitWeight_pos_iff (hd : 2 ≤ d) (hW : Adm g W) :
    0 < orbitWeight g W ↔ 0 < liouville g W (closedPts W) := by
  have hP := hW.toIsPotential
  have hZ := measurableSet_closedPts hP
  have hm : AEMeasurable (fun z => ENNReal.ofReal (frequency W z ^ 2))
      ((liouville g W).restrict (closedPts W)) :=
    ((aemeasurable_frequency hP).pow_const 2).ennreal_ofReal
  have hfin := (setting_of_adm hd hW).fin
  rw [orbitWeight, orbitWeightE, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (cPi_pos d).le, mul_pos_iff_of_pos_left (cPi_pos d),
    ENNReal.toReal_pos_iff, and_iff_left hfin.lt_top, pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not,
    lintegral_eq_zero_iff' hm, ← Measure.restrict_eq_zero, ← ae_eq_bot,
    ← eventually_false_iff_eq_bot]
  refine ⟨fun h => ?_, fun h => h.mono fun _ h => h.elim⟩
  filter_upwards [h, ae_restrict_mem hZ] with z h1 h2
  exact (ENNReal.ofReal_pos.2 (pow_pos (frequency_pos hP h2) 2)).ne' h1

/-! ### The functional -/

/-- E2.  `V ↦ V̄` is bounded. -/
theorem orbitMean_sq_le (hd : 2 ≤ d) (hW : Adm g W) (hV : IsTrial g W V) :
    IntegrableOn (fun x => levelDensity W x * V x ^ 2) (g.cell d) ∧
    IntegrableOn (fun z => orbitMean W V z ^ 2) (closedPts W) (liouville g W) ∧
    cPi d * ∫ z in closedPts W, orbitMean W V z ^ 2 ∂liouville g W ≤ quadTerm g W V := by
  have hS := setting_of_adm hd hW
  have hd0 : 0 < d := by omega
  have m : MemLp V 2 (trialMeas g W) := hV.memLp
  exact ⟨(integrable_trialMeas_iff hd0 hS.pot).1 (integrable_sq m),
    integrable_sq (memLp_orbitMean hd0 hS hV), integral_orbitMean_sq_le hd0 hS hV⟩

/-- E1, E2. -/
theorem integrableOn_bern (hd : 2 ≤ d) (hW : Adm g W) (hV : IsTrial g W V) (h : ℝ) :
    IntegrableOn
      (fun z => frequency W z ^ 2 * bern2 (phase W h z - orbitMean W V z / frequency W z))
      (closedPts W) (liouville g W) :=
  integrable_phaseTerm (by omega) (setting_of_adm hd hW) hV h

/-- E2.  The functional depends only on the class of `V`. -/
theorem functionalJ_congr (hd : 2 ≤ d) (hW : Adm g W) {V' : Pos d → ℝ} (hV : IsTrial g W V)
    (hV' : IsTrial g W V') (he : V =ᵐ[volume.restrict (g.cell d)] V') (h : ℝ) :
    functionalJ g W h V = functionalJ g W h V' :=
  functionalJ_congr_ae (by omega) (setting_of_adm hd hW) h hV hV' he

/-- E3. -/
theorem concaveOn_functionalJ (hd : 2 ≤ d) (hW : Adm g W) (h : ℝ) :
    ConcaveOn ℝ {V : Pos d → ℝ | IsTrial g W V} (functionalJ g W h) :=
  ⟨fun _ hV _ hV' a b _ _ _ => isTrial_lin hV hV' a b, fun _ hV _ hV' _ _ ha hb hab =>
    functionalJ_concave (by omega) (setting_of_adm hd hW) h hV hV' ha hb hab⟩

/-- E3.  `‖V‖² = ∫ n₀V²`; the constant does not depend on `h`. -/
theorem functionalJ_lipschitz (hd : 2 ≤ d) (hW : Adm g W) {V' : Pos d → ℝ} (hV : IsTrial g W V)
    (hV' : IsTrial g W V') (h : ℝ) : |functionalJ g W h V - functionalJ g W h V'| ≤
      1 / 2 * (√(quadTerm g W V) + √(quadTerm g W V') + √(orbitWeight g W)) *
        √(quadTerm g W (V - V')) :=
  abs_functionalJ_sub_le_add (by omega) (setting_of_adm hd hW) h hV hV'

/-- E3. -/
theorem exists_max_functionalJ (hd : 2 ≤ d) (hW : Adm g W) (h : ℝ) : ∃ V, IsTrial g W V ∧
    ∀ V', IsTrial g W V' → functionalJ g W h V' ≤ functionalJ g W h V :=
  exists_max_functionalJ_of_setting (by omega) (setting_of_adm hd hW) h

/-- E3 (needs only `-1/12 ≤ 𝖡₂ ≤ 1/6`). -/
theorem functionalJ_bounds (hd : 2 ≤ d) (hW : Adm g W) (hV : IsTrial g W V) (h : ℝ) :
    -(orbitWeight g W) / 24 ≤ functionalJ g W h 0 ∧
    functionalJ g W h V ≤ orbitWeight g W / 12 - quadTerm g W V / 2 := by
  have hS := setting_of_adm hd hW
  refine ⟨le_functionalJ_zero (by omega) hS h,
    (functionalJ_le (by omega) hS h hV).trans_eq (by ring)⟩

/-- The quadratic term is nonnegative. -/
theorem quadTerm_nonneg_of_adm (hd : 2 ≤ d) (hW : Adm g W) (V : Pos d → ℝ) : 0 ≤ quadTerm g W V :=
  quadTerm_nonneg (by omega) hW.toIsPotential V

/-- `m_h` is attained. -/
theorem isGreatest_mh (hd : 2 ≤ d) (hW : Adm g W) (h : ℝ) :
    IsGreatest (functionalJ g W h '' {V | IsTrial g W V}) (mh g W h) := by
  obtain ⟨V, hV, hmax⟩ := exists_max_functionalJ hd hW h
  have h1 : IsGreatest (functionalJ g W h '' {V | IsTrial g W V}) (functionalJ g W h V) :=
    ⟨⟨V, hV, rfl⟩, by rintro _ ⟨V', hV', rfl⟩; exact hmax V' hV'⟩
  have h2 : mh g W h = functionalJ g W h V := h1.csSup_eq
  rw [h2]; exact h1

/-- (4.12). -/
theorem mh_bounds (hd : 2 ≤ d) (hW : Adm g W) (h : ℝ) :
    -(orbitWeight g W) / 24 ≤ mh g W h ∧ mh g W h ≤ orbitWeight g W / 12 := by
  have hg := isGreatest_mh hd hW h
  refine ⟨(functionalJ_bounds hd hW (isTrial_zero g W) h).1.trans
    (hg.2 ⟨0, isTrial_zero g W, rfl⟩), ?_⟩
  obtain ⟨V, hV, e⟩ := hg.1
  rw [← e]
  have := (functionalJ_bounds hd hW hV h).2
  linarith [quadTerm_nonneg_of_adm hd hW V]

/-- Differences of trial functions are trial functions. -/
theorem _root_.NextOrder.IsTrial.sub {V V' : Pos d → ℝ} (h : IsTrial g W V) (h' : IsTrial g W V') :
    IsTrial g W (V - V') := by
  refine ⟨?_, h.memLp.sub h'.memLp⟩
  have h1 := h.invariant
  have h2 := h'.invariant
  cases g with
  | whole => trivial
  | periodic Λ => intro k x; simp only [Pi.sub_apply, h1 k x, h2 k x]

/-- `‖V'‖² ≤ 2‖V‖² + 2‖V' - V‖²`. -/
theorem quadTerm_le_two (hd : 2 ≤ d) (hW : Adm g W) {V V' : Pos d → ℝ} (hV : IsTrial g W V)
    (hV' : IsTrial g W V') : quadTerm g W V' ≤ 2 * quadTerm g W V + 2 * quadTerm g W (V' - V) := by
  have h1 := (orbitMean_sq_le hd hW hV).1
  have h2 := (orbitMean_sq_le hd hW hV').1
  have h3 := (orbitMean_sq_le hd hW (hV'.sub hV)).1
  rw [quadTerm, quadTerm, quadTerm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul 2) (h3.const_mul 2)]
  refine integral_mono h2 ((h1.const_mul 2).add (h3.const_mul 2)) fun x => ?_
  have h4 : 0 ≤ levelDensity W x := (levelDensity_pos (by omega) hW.toIsPotential x).le
  have h5 : V' x ^ 2 ≤ 2 * V x ^ 2 + 2 * (V' x - V x) ^ 2 := by
    nlinarith [sq_nonneg (V' x - 2 * V x)]
  simp only [Pi.sub_apply]
  nlinarith [mul_le_mul_of_nonneg_left h5 h4]

end Dyn

end NextOrder
