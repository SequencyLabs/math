module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Locality.Nodes
public import NextOrder.Stub.D4

/-!
# Comparison of `m_h` for a periodic potential and a potential on `ℝ^d` (Section 7, Step 2)

Let `W` be admissible on `ℝ^d` and `W'` admissible with period `Λ`, and `W = W'` for `|x| < 2R`,
`4R ≤ Λ`.  The closed orbits that stay in `U = {|x| < 2R}` are the same for both potentials, with
the same period, action, sign exponent and orbit means (`closed_orbit_congr`).

* `setIntegral_centred`, `setLIntegral_centred`: the integrals over the cell `[0,Λ)^d` of the
  statement file and over the centred cell, for the measure `σ`.
* `abs_mh_sub_le_defect`: `|m_h(W') - m_h(W)| ≤ (2π)^{-d}/12 (δ + δ')`, where `δ`, `δ'` are the
  integrals of `ω²` over the closed orbits that do not stay in `U` (`defect`).  A maximiser for one
  potential is cut off outside `U`, and continued periodically where this is necessary.
* `lintegral_defect_le`: the bound for `δ'`.  Orbits that never enter `|x+a| < R₀` for a lattice
  vector `a` are treated with Lemma 4.3 (`weight_le`); orbits that enter such a ball and leave
  `|x+a| < 2R` have a period `≥ (2R-R₀)/(2b)` (`frequency_sq_le_mean`).
* `mh_sub_le`: the result.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W W' V V' : Pos d → ℝ} {Λ : ℝ}

/-! ### Integrals over the centred cell -/

/-- The lattice `Λℤ^d` as a group of translations of phase space. -/
noncomputable def phaseLattice (d : ℕ) (Λ : ℝ) : AddSubgroup (Phase d) :=
  ((AddMonoidHom.inl (Pos d) (Pos d)).comp (latt Λ)).range

theorem mem_phaseLattice {a : Phase d} :
    a ∈ phaseLattice d Λ ↔ ∃ k : Fin d → ℤ, ((latticeVec Λ k, 0) : Phase d) = a := Iff.rfl

theorem countable_phaseLattice (d : ℕ) (Λ : ℝ) : Countable (phaseLattice d Λ) :=
  (Set.countable_range ((AddMonoidHom.inl (Pos d) (Pos d)).comp (latt Λ))).to_subtype

theorem phaseLattice_vadd (c : phaseLattice d Λ) :
    ∃ k : Fin d → ℤ, ∀ z : Phase d, c +ᵥ z = (z.1 + latticeVec Λ k, z.2) := by
  obtain ⟨k, hk⟩ := mem_phaseLattice.1 c.2
  refine ⟨k, fun z => ?_⟩
  change (c : Phase d) + z = _
  rw [← hk]
  ext1
  · exact add_comm _ _
  · exact zero_add _

theorem vaddInvariant_phaseLattice (hW : Measurable W)
    (hWg : Geom.Invariant W (.periodic Λ)) :
    VAddInvariantMeasure (phaseLattice d Λ) (Phase d) (liouvilleOn W univ) := by
  refine ⟨fun c s hs => ?_⟩
  obtain ⟨k, hk⟩ := phaseLattice_vadd c
  have h1 := (measurePreserving_translate hW (hWg k)).measure_preimage hs.nullMeasurableSet
  rw [funext hk]; exact h1

theorem isAddFundamentalDomain_phase {μ : Measure (Phase d)} {Q : Set (Pos d)}
    (hQ : IsTiling (latt Λ) Q) :
    IsAddFundamentalDomain (phaseLattice d Λ) {z : Phase d | z.1 ∈ Q} μ := by
  refine .mk' (measurable_fst hQ.measurableSet).nullMeasurableSet fun z => ?_
  have e : ∀ k : Fin d → ℤ, (((latticeVec Λ k, 0) : Phase d) + z).1 = z.1 + latt Λ k :=
    fun k => add_comm _ _
  obtain ⟨k, hk, hu⟩ := hQ.existsUnique z.1
  refine ⟨⟨(latticeVec Λ k, 0), k, rfl⟩, ?_, ?_⟩
  · change (((latticeVec Λ k, 0) : Phase d) + z).1 ∈ Q
    rw [e]; exact hk
  · rintro ⟨_, k', rfl⟩ hc
    have h1 : (((latticeVec Λ k', 0) : Phase d) + z).1 ∈ Q := hc
    rw [e] at h1
    have := hu k' h1
    subst this
    rfl

theorem indicator_phaseLattice {M : Type*} [Zero M] {S : Set (Phase d)}
    (hSg : ∀ k (z : Phase d), ((z.1 + latticeVec Λ k, z.2) : Phase d) ∈ S ↔ z ∈ S)
    {F : Phase d → M} (hF : ∀ k (z : Phase d), F (z.1 + latticeVec Λ k, z.2) = F z)
    (c : phaseLattice d Λ) (z : Phase d) : S.indicator F (c +ᵥ z) = S.indicator F z := by
  obtain ⟨k, hk⟩ := phaseLattice_vadd c
  rw [hk]
  by_cases h : z ∈ S
  · rw [indicator_of_mem h, indicator_of_mem ((hSg k z).2 h), hF]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hSg k z).1 h')]

/-- Two cells give the same integrals of periodic functions, for the measure `σ`. -/
theorem setIntegral_centred (hΛ : 0 < Λ) (hW : Measurable W)
    (hWg : Geom.Invariant W (.periodic Λ)) {S : Set (Phase d)} (hS : MeasurableSet S)
    (hSg : ∀ k (z : Phase d), ((z.1 + latticeVec Λ k, z.2) : Phase d) ∈ S ↔ z ∈ S)
    {F : Phase d → ℝ} (hF : ∀ k (z : Phase d), F (z.1 + latticeVec Λ k, z.2) = F z) :
    ∫ z in S, F z ∂liouville (.periodic Λ) W =
      ∫ z in S, F z ∂liouvilleOn W (centredCell d Λ) := by
  have h1 := countable_phaseLattice d Λ
  have h2 := vaddInvariant_phaseLattice hW hWg
  have hC := isTiling_centredCell (d := d) hΛ
  rw [← integral_indicator hS, ← integral_indicator hS, liouville,
    liouvilleOn_eq_restrict hW (measurableSet_cell _),
    liouvilleOn_eq_restrict hW hC.measurableSet]
  refine (isAddFundamentalDomain_phase (isTiling_cell hΛ)).setIntegral_eq
    (isAddFundamentalDomain_phase hC) fun c z => ?_
  exact indicator_phaseLattice hSg hF c z

/-- Two cells give the same integrals of periodic functions `≥ 0`, for the measure `σ`. -/
theorem setLIntegral_centred (hΛ : 0 < Λ) (hW : Measurable W)
    (hWg : Geom.Invariant W (.periodic Λ)) {S : Set (Phase d)} (hS : MeasurableSet S)
    (hSg : ∀ k (z : Phase d), ((z.1 + latticeVec Λ k, z.2) : Phase d) ∈ S ↔ z ∈ S)
    {F : Phase d → ℝ≥0∞} (hF : ∀ k (z : Phase d), F (z.1 + latticeVec Λ k, z.2) = F z) :
    ∫⁻ z in S, F z ∂liouville (.periodic Λ) W =
      ∫⁻ z in S, F z ∂liouvilleOn W (centredCell d Λ) := by
  have h1 := countable_phaseLattice d Λ
  have h2 := vaddInvariant_phaseLattice hW hWg
  have hC := isTiling_centredCell (d := d) hΛ
  rw [← lintegral_indicator hS, ← lintegral_indicator hS, liouville,
    liouvilleOn_eq_restrict hW (measurableSet_cell _),
    liouvilleOn_eq_restrict hW hC.measurableSet]
  refine (isAddFundamentalDomain_phase (isTiling_cell hΛ)).setLIntegral_eq
    (isAddFundamentalDomain_phase hC) _ fun c z => ?_
  exact indicator_phaseLattice hSg hF c z

theorem integrableOn_centred (hΛ : 0 < Λ) (hW : Measurable W)
    (hWg : Geom.Invariant W (.periodic Λ)) {S : Set (Phase d)} (hS : MeasurableSet S)
    (hSg : ∀ k (z : Phase d), ((z.1 + latticeVec Λ k, z.2) : Phase d) ∈ S ↔ z ∈ S)
    {F : Phase d → ℝ} (hF : ∀ k (z : Phase d), F (z.1 + latticeVec Λ k, z.2) = F z)
    (hi : IntegrableOn F S (liouville (.periodic Λ) W)) :
    IntegrableOn F S (liouvilleOn W (centredCell d Λ)) := by
  have h1 := countable_phaseLattice d Λ
  have h2 := vaddInvariant_phaseLattice hW hWg
  have hC := isTiling_centredCell (d := d) hΛ
  rw [← integrable_indicator_iff hS] at hi ⊢
  rw [liouville, liouvilleOn_eq_restrict hW (measurableSet_cell _)] at hi
  rw [liouvilleOn_eq_restrict hW hC.measurableSet]
  refine ((isAddFundamentalDomain_phase (isTiling_cell hΛ)).integrableOn_iff
    (isAddFundamentalDomain_phase hC) fun c z => ?_).1 hi
  exact indicator_phaseLattice hSg hF c z

/-! ### Closed orbits that stay in an open set -/

theorem flow_periodic (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) :
    Function.Periodic (fun t => flow W t z) (period W z) := fun t => by
  simp only [hW.isGlobalFlow.add, (period_spec hW hz).2]

theorem measurableSet_closedPtsIn_isOpen (hW : IsPotential W) {D : Set (Pos d)} (hD : IsOpen D) :
    MeasurableSet (closedPtsIn W D) := by
  have e : closedPtsIn W D = ⋃ n : ℕ, {z | z ∈ closedPts W ∧ period W z ≤ n} ∩
      {z | ∀ t ∈ Icc 0 (n : ℝ), (flow W t z).1 ∈ D} := by
    ext z
    simp only [closedPtsIn, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (period W z)
      exact ⟨n, ⟨h1, hn⟩, fun t _ => h2 t⟩
    · rintro ⟨n, ⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun t => ?_⟩
      obtain ⟨s, hs, e⟩ := (flow_periodic hW h1).exists_mem_Ico₀ (period_spec hW h1).1 t
      rw [e]
      exact h3 s ⟨hs.1, hs.2.le.trans h2⟩
  rw [e]
  refine .iUnion fun n => (isClosed_period_le hW n).measurableSet.inter ?_
  refine IsOpen.measurableSet (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have h2 : Continuous fun q : Phase d × ℝ => (flow W q.2 q.1).1 :=
    continuous_fst.comp (hW.isGlobalFlow.cont.comp continuous_swap)
  exact h2.continuousAt.eventually (hD.mem_nhds (hz t ht))

theorem measurableSet_closedPtsIn_isClosed (hW : IsPotential W) {D : Set (Pos d)}
    (hD : IsClosed D) : MeasurableSet (closedPtsIn W D) := by
  have e : closedPtsIn W D = closedPts W ∩ ⋂ t : ℝ, {z | (flow W t z).1 ∈ D} := by
    ext z; simp [closedPtsIn]
  rw [e]
  exact (measurableSet_closedPts hW).inter (isClosed_iInter fun t =>
    hD.preimage (continuous_fst.comp (continuous_flow hW t))).measurableSet

theorem fst_mem_of_mem_closedPtsIn (hW : IsPotential W) {D : Set (Pos d)} {z : Phase d}
    (hz : z ∈ closedPtsIn W D) : z.1 ∈ D := by
  simpa [hW.isGlobalFlow.zero] using hz.2 0

/-- The closed orbits in an open set where two potentials agree. -/
theorem closedPtsIn_congr (hW : IsPotential W) (hW' : IsPotential W') {U : Set (Pos d)}
    (hU : IsOpen U) (h : EqOn W W' U) : closedPtsIn W U = closedPtsIn W' U := by
  have key : ∀ {W W' : Pos d → ℝ}, IsPotential W → IsPotential W' → EqOn W W' U →
      closedPtsIn W U ⊆ closedPtsIn W' U := fun hW hW' h z hz => by
    obtain ⟨h1, -, h3, -⟩ := closed_orbit_congr hW hW' hU h hz.2
    exact ⟨h3.2 hz.1, fun t => by rw [h1]; exact hz.2 t⟩
  exact Subset.antisymm (key hW hW' h) (key hW' hW h.symm)

/-- `σ` on the closed orbits that stay in `U` does not depend on the cell. -/
theorem restrict_closedPtsIn (hW : IsPotential W) {U C : Set (Pos d)} (hUm : MeasurableSet U)
    (hCm : MeasurableSet C) (hUC : U ⊆ C) :
    (liouvilleOn W C).restrict (closedPtsIn W U) =
      (liouvilleOn W U).restrict (closedPtsIn W U) := by
  have hWm := hW.continuous.measurable
  have h1 : ∀ A : Set (Pos d), MeasurableSet A → U ⊆ A →
      (liouvilleOn W A).restrict (closedPtsIn W U) =
        (liouvilleOn W univ).restrict (closedPtsIn W U) := fun A hA hUA => by
    rw [liouvilleOn_eq_restrict hWm hA, Measure.restrict_restrict_of_subset]
    exact fun z hz => hUA (fst_mem_of_mem_closedPtsIn hW hz)
  rw [h1 C hCm hUC, h1 U hUm subset_rfl]

/-! ### The functional over a cell, and the part in a ball -/

/-- `J_h` with an arbitrary set `C` of positions in place of the cell. -/
noncomputable def functionalOn (W : Pos d → ℝ) (C : Set (Pos d)) (h : ℝ) (V : Pos d → ℝ) : ℝ :=
  1 / 2 * (-(∫ x in C, levelDensity W x * V x ^ 2) +
    cPi d * ∫ z in closedPts W, phaseTerm W h V z ∂liouvilleOn W C)

/-- The part of `J_h` that belongs to an open set `U` of positions: only the closed orbits that stay
in `U` are used. -/
noncomputable def functionalIn (W : Pos d → ℝ) (U : Set (Pos d)) (h : ℝ) (V : Pos d → ℝ) : ℝ :=
  1 / 2 * (-(∫ x in U, levelDensity W x * V x ^ 2) +
    cPi d * ∫ z in closedPtsIn W U, phaseTerm W h V z ∂liouvilleOn W U)

theorem functionalJ_whole (W : Pos d → ℝ) (h : ℝ) (V : Pos d → ℝ) :
    functionalJ .whole W h V = functionalOn W univ h V := rfl

theorem phaseTerm_translate (hW : IsPotential W) (hWg : Geom.Invariant W (.periodic Λ))
    (hV : Geom.Invariant V (.periodic Λ)) (h : ℝ) (k : Fin d → ℤ) (z : Phase d) :
    phaseTerm W h V (z.1 + latticeVec Λ k, z.2) = phaseTerm W h V z := by
  simp only [phaseTerm, frequency, phase, period_translate hW (hWg k),
    action_translate hW (hWg k), signExp_translate hW (hWg k),
    orbitMean_translate hW (hWg k) (hV k)]

/-- `∫_cell n₀ V² = ∫_{centred cell} n₀ V²`, with integrability. -/
theorem quadTerm_centred (hd : 0 < d) (hΛ : 0 < Λ) (hW : IsPotential W)
    (hWg : Geom.Invariant W (.periodic Λ)) (hVm : Measurable V)
    (hV : Geom.Invariant V (.periodic Λ)) :
    (IntegrableOn (fun x => levelDensity W x * V x ^ 2) (Geom.cell d (.periodic Λ)) ↔
      IntegrableOn (fun x => levelDensity W x * V x ^ 2) (centredCell d Λ)) ∧
    quadTerm (.periodic Λ) W V = ∫ x in centredCell d Λ, levelDensity W x * V x ^ 2 := by
  have hm : Measurable fun x => levelDensity W x * V x ^ 2 :=
    (measurable_levelDensity hW).mul (hVm.pow_const 2)
  have h0 : ∀ x, 0 ≤ levelDensity W x * V x ^ 2 := fun x =>
    mul_nonneg (levelDensity_pos hd hW x).le (sq_nonneg _)
  have h1 := (isTiling_cell (d := d) hΛ).setLIntegral_eq (isTiling_centredCell hΛ)
    (F := fun x => ENNReal.ofReal (levelDensity W x * V x ^ 2)) fun k x => by
      change ENNReal.ofReal (levelDensity W (x + latticeVec Λ k) * V (x + latticeVec Λ k) ^ 2) = _
      rw [hV k x, levelDensity, levelDensity, hWg k x]
  constructor
  · rw [IntegrableOn, IntegrableOn, Integrable, Integrable,
      hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0),
      hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), h1]
    simp only [hm.aestronglyMeasurable, true_and]
  · rw [quadTerm, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
      hm.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
      hm.aestronglyMeasurable, h1]

theorem closedPts_latt (hW : IsPotential W) (hWg : Geom.Invariant W (.periodic Λ))
    (k : Fin d → ℤ) (z : Phase d) :
    ((z.1 + latticeVec Λ k, z.2) : Phase d) ∈ closedPts W ↔ z ∈ closedPts W :=
  closedPts_translate hW (hWg k) z

theorem functionalJ_periodic (hd : 0 < d) (hΛ : 0 < Λ) (hW : IsPotential W)
    (hWg : Geom.Invariant W (.periodic Λ)) (hVm : Measurable V)
    (hV : Geom.Invariant V (.periodic Λ)) (h : ℝ) :
    functionalJ (.periodic Λ) W h V = functionalOn W (centredCell d Λ) h V := by
  rw [functionalJ_eq, functionalOn, (quadTerm_centred hd hΛ hW hWg hVm hV).2,
    setIntegral_centred hΛ hW.continuous.measurable hWg (measurableSet_closedPts hW)
      (closedPts_latt hW hWg) (phaseTerm_translate hW hWg hV h)]

/-- What the comparison needs of `V` on the set `C`. -/
structure GoodOn (W : Pos d → ℝ) (C : Set (Pos d)) (h : ℝ) (V : Pos d → ℝ) : Prop where
  quad : IntegrableOn (fun x => levelDensity W x * V x ^ 2) C
  phase : IntegrableOn (phaseTerm W h V) (closedPts W) (liouvilleOn W C)

/-- `ω²` is integrable over the closed orbits with positions in `C`. -/
def FinOn (W : Pos d → ℝ) (C : Set (Pos d)) : Prop :=
  IntegrableOn (fun z => frequency W z ^ 2) (closedPts W) (liouvilleOn W C)

/-- `∫ ω² dσ` over the closed orbits that do not stay in `U`. -/
noncomputable def defect (W : Pos d → ℝ) (C U : Set (Pos d)) : ℝ :=
  ∫ z in closedPts W \ closedPtsIn W U, frequency W z ^ 2 ∂liouvilleOn W C

/-- The splitting of the oscillating term. -/
theorem integral_phaseTerm_split (hW : IsPotential W) {U C : Set (Pos d)} (hU : IsOpen U)
    (hCm : MeasurableSet C) (hUC : U ⊆ C) {h : ℝ} (hV : GoodOn W C h V) :
    ∫ z in closedPts W, phaseTerm W h V z ∂liouvilleOn W C =
      ∫ z in closedPtsIn W U, phaseTerm W h V z ∂liouvilleOn W U +
        ∫ z in closedPts W \ closedPtsIn W U, phaseTerm W h V z ∂liouvilleOn W C := by
  have hm := measurableSet_closedPtsIn_isOpen hW hU
  rw [← restrict_closedPtsIn hW hU.measurableSet hCm hUC,
    ← setIntegral_union disjoint_sdiff_right ((measurableSet_closedPts hW).diff hm)
      (hV.phase.mono_set fun z hz => hz.1) (hV.phase.mono_set sdiff_subset),
    union_sdiff_cancel (show closedPtsIn W U ⊆ closedPts W from fun z hz => hz.1)]

theorem functionalOn_le (hd : 0 < d) (hW : IsPotential W) {U C : Set (Pos d)} (hU : IsOpen U)
    (hCm : MeasurableSet C) (hUC : U ⊆ C) {h : ℝ} (hF : FinOn W C) (hV : GoodOn W C h V) :
    functionalOn W C h V ≤ functionalIn W U h V + cPi d / 12 * defect W C U := by
  have h1 : ∫ x in U, levelDensity W x * V x ^ 2 ≤ ∫ x in C, levelDensity W x * V x ^ 2 :=
    setIntegral_mono_set hV.quad (Eventually.of_forall fun x =>
      mul_nonneg (levelDensity_pos hd hW x).le (sq_nonneg _)) (Eventually.of_forall hUC)
  have h2 : ∫ z in closedPts W \ closedPtsIn W U, phaseTerm W h V z ∂liouvilleOn W C ≤
      defect W C U * (1 / 6) := by
    rw [defect, ← integral_mul_const]
    refine setIntegral_mono (hV.phase.mono_set sdiff_subset)
      ((hF.mono_set sdiff_subset).mul_const _) fun z => ?_
    exact mul_le_mul_of_nonneg_left (bern2_le _) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (cPi_pos d).le
  rw [functionalOn, functionalIn, integral_phaseTerm_split hW hU hCm hUC hV]
  linarith

theorem le_functionalOn (hW : IsPotential W) {U C : Set (Pos d)} (hU : IsOpen U)
    (hCm : MeasurableSet C) (hUC : U ⊆ C) {h : ℝ} (hF : FinOn W C) (hV : GoodOn W C h V)
    (hV0 : ∀ x ∈ C, x ∉ U → V x = 0) :
    functionalIn W U h V ≤ functionalOn W C h V + cPi d / 24 * defect W C U := by
  have h1 : ∫ x in U, levelDensity W x * V x ^ 2 = ∫ x in C, levelDensity W x * V x ^ 2 := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hCm hUC fun x hx => ?_).symm
    rw [hV0 x hx.1 hx.2]; ring
  have h2 : defect W C U * (-(1 / 12)) ≤
      ∫ z in closedPts W \ closedPtsIn W U, phaseTerm W h V z ∂liouvilleOn W C := by
    rw [defect, ← integral_mul_const]
    refine setIntegral_mono ((hF.mono_set sdiff_subset).mul_const _)
      (hV.phase.mono_set sdiff_subset) fun z => ?_
    exact mul_le_mul_of_nonneg_left (le_bern2 _) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (cPi_pos d).le
  rw [functionalOn, functionalIn, integral_phaseTerm_split hW hU hCm hUC hV, h1]
  linarith

theorem defect_nonneg (W : Pos d → ℝ) (C U : Set (Pos d)) : 0 ≤ defect W C U :=
  integral_nonneg fun _ => sq_nonneg _

/-- The part in `U` depends on `W` and `V` in `U` only. -/
theorem functionalIn_congr (hW : IsPotential W) (hW' : IsPotential W') {U : Set (Pos d)}
    (hU : IsOpen U) (h : EqOn W W' U) (hV : EqOn V V' U) (h' : ℝ) :
    functionalIn W U h' V = functionalIn W' U h' V' := by
  have h1 : ∫ x in U, levelDensity W x * V x ^ 2 = ∫ x in U, levelDensity W' x * V' x ^ 2 :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by
      simp only [levelDensity, h hx, hV hx]
  have h2 : ∫ z in closedPtsIn W U, phaseTerm W h' V z ∂liouvilleOn W U =
      ∫ z in closedPtsIn W' U, phaseTerm W' h' V' z ∂liouvilleOn W' U := by
    rw [← closedPtsIn_congr hW hW' hU h, liouvilleOn_congr hW.continuous.measurable
      hW'.continuous.measurable hU.measurableSet h]
    refine setIntegral_congr_fun (measurableSet_closedPtsIn_isOpen hW hU) fun z hz => ?_
    obtain ⟨-, -, -, e1, e2, e3, e4⟩ := closed_orbit_congr hW hW' hU h hz.2
    have e5 : orbitMean W V z = orbitMean W V' z := by
      simp only [orbitMean]
      congr 1
      exact intervalIntegral.integral_congr fun t _ => hV (hz.2 t)
    simp only [phaseTerm, frequency, phase, e1, e2, e3, e4, e5]
  rw [functionalIn, functionalIn, h1, h2]

/-! ### Trial functions -/

theorem isTrial_of_integrableOn {g : Geom} (hd : 0 < d) (hW : IsPotential W) (hVm : Measurable V)
    (hVg : g.Invariant V) (hi : IntegrableOn (fun x => levelDensity W x * V x ^ 2) (g.cell d)) :
    IsTrial g W V :=
  ⟨hVg, (memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).2
    ((integrable_trialMeas_iff hd hW).2 hi)⟩

/-- There is a Borel measurable maximiser. -/
theorem exists_measurable_max {g : Geom} (hd : 2 ≤ d) (hW : Adm g W) (h : ℝ) :
    ∃ V, Measurable V ∧ IsTrial g W V ∧ mh g W h = functionalJ g W h V := by
  obtain ⟨V, hV, e⟩ := (isGreatest_mh hd hW h).1
  obtain ⟨V₀, h1, h2, h3⟩ := exists_measurable_rep (by omega) (setting_of_adm hd hW) hV
  exact ⟨V₀, h1, h2, e.symm.trans (functionalJ_congr hd hW hV h2 (ae_restrict_of_ae h3.symm) h)⟩

theorem functionalJ_le_mh {g : Geom} (hd : 2 ≤ d) (hW : Adm g W) (hV : IsTrial g W V) (h : ℝ) :
    functionalJ g W h V ≤ mh g W h := (isGreatest_mh hd hW h).2 ⟨V, hV, rfl⟩

theorem finOn_whole (hd : 2 ≤ d) (hW : Adm .whole W) : FinOn W univ := by
  have h1 := integrable_sq (memLp_frequency (setting_of_adm hd hW))
  exact h1

theorem finOn_centred (hd : 2 ≤ d) (hW : Adm (.periodic Λ) W) : FinOn W (centredCell d Λ) := by
  have h1 := integrable_sq (memLp_frequency (setting_of_adm hd hW))
  refine integrableOn_centred hW.proper hW.toIsPotential.measurable hW.invariant
    (measurableSet_closedPts hW.toIsPotential) (closedPts_latt hW.toIsPotential hW.invariant)
    (fun k z => ?_) h1
  simp only [frequency, period_translate hW.toIsPotential (hW.invariant k)]

theorem goodOn_whole (hd : 2 ≤ d) (hW : Adm .whole W) (hV : IsTrial .whole W V) (h : ℝ) :
    GoodOn W univ h V :=
  ⟨(orbitMean_sq_le hd hW hV).1, integrableOn_bern hd hW hV h⟩

theorem goodOn_centred (hd : 2 ≤ d) (hW : Adm (.periodic Λ) W) (hVm : Measurable V)
    (hV : IsTrial (.periodic Λ) W V) (h : ℝ) : GoodOn W (centredCell d Λ) h V :=
  ⟨(quadTerm_centred (by omega) hW.proper hW.toIsPotential hW.invariant hVm hV.invariant).1.1
      (orbitMean_sq_le hd hW hV).1,
    integrableOn_centred hW.proper hW.toIsPotential.measurable hW.invariant
      (measurableSet_closedPts hW.toIsPotential) (closedPts_latt hW.toIsPotential hW.invariant)
      (phaseTerm_translate hW.toIsPotential hW.invariant hV.invariant h)
      (integrableOn_bern hd hW hV h)⟩

/-- The point of the centred cell that is equivalent to `x`. -/
noncomputable def centre (Λ : ℝ) (x : Pos d) : Pos d :=
  red (.periodic Λ) (x + WithLp.toLp 2 fun _ => Λ / 2) - WithLp.toLp 2 fun _ => Λ / 2

theorem measurable_centre (Λ : ℝ) : Measurable (centre Λ : Pos d → Pos d) :=
  ((measurable_red _).comp (measurable_add_const _)).sub_const _

theorem centre_of_mem (hΛ : 0 < Λ) {x : Pos d} (hx : x ∈ centredCell d Λ) : centre Λ x = x := by
  have h1 : x + (WithLp.toLp 2 fun _ => Λ / 2) ∈ Geom.cell d (.periodic Λ) := fun i => by
    have h2 := hx i
    have e : (x + (WithLp.toLp 2 fun _ => Λ / 2) : Pos d) i = x i + Λ / 2 := rfl
    rw [e]
    constructor <;> linarith [h2.1, h2.2]
  rw [centre, red_of_mem (by rintro Λ' h; cases h; exact hΛ) h1, add_sub_cancel_right]

theorem centre_invariant (hΛ : 0 < Λ) (v : Pos d → ℝ) :
    Geom.Invariant (fun x => v (centre Λ x)) (.periodic Λ) := by
  intro k x
  have h1 := red_invariant (d := d) (g := .periodic Λ) (by rintro Λ' h; cases h; exact hΛ)
    (fun y => v (y - WithLp.toLp 2 fun _ => Λ / 2)) k (x + WithLp.toLp 2 fun _ => Λ / 2)
  simp only [centre]
  rw [add_right_comm]
  exact h1

/-- The half of the comparison that both directions share: `J_h(V) ≤ m'_h` up to the defects, if
there is a trial function `V'` for `W'` that agrees with `V` in `U` and vanishes in `C' \ U`. -/
theorem functionalOn_le_of_eqOn (hd : 0 < d) (hW : IsPotential W) (hW' : IsPotential W')
    {U C C' : Set (Pos d)} (hU : IsOpen U) (hCm : MeasurableSet C) (hCm' : MeasurableSet C')
    (hUC : U ⊆ C) (hUC' : U ⊆ C') (he : EqOn W W' U) {h : ℝ} (hF : FinOn W C) (hF' : FinOn W' C')
    (hV : GoodOn W C h V) (hV' : GoodOn W' C' h V') (hVV : EqOn V V' U)
    (hV0 : ∀ x ∈ C', x ∉ U → V' x = 0) :
    functionalOn W C h V ≤ functionalOn W' C' h V' +
      cPi d / 12 * (defect W C U + defect W' C' U) := by
  have h1 := functionalOn_le hd hW hU hCm hUC hF hV
  have h2 := le_functionalOn hW' hU hCm' hUC' hF' hV' hV0
  rw [functionalIn_congr hW hW' hU he hVV h] at h1
  have h3 := mul_nonneg (cPi_pos d).le (defect_nonneg W' C' U)
  linarith

/-- **The comparison of the maxima**, with the defects. -/
theorem abs_mh_sub_le_defect (hd : 2 ≤ d) (hW : Adm .whole W) (hW' : Adm (.periodic Λ) W')
    {U : Set (Pos d)} (hU : IsOpen U) (hUC : U ⊆ centredCell d Λ) (he : EqOn W W' U) (h : ℝ) :
    |mh (.periodic Λ) W' h - mh .whole W h| ≤
      cPi d / 12 * (defect W univ U + defect W' (centredCell d Λ) U) := by
  have hd0 : 0 < d := by omega
  have hP := hW.toIsPotential
  have hP' := hW'.toIsPotential
  have hΛ : 0 < Λ := hW'.proper
  have hC := (isTiling_centredCell (d := d) hΛ).measurableSet
  have hF := finOn_whole hd hW
  have hF' := finOn_centred hd hW'
  have hq : ∀ x ∈ U, levelDensity W x = levelDensity W' x := fun x hx => by
    simp only [levelDensity, he hx]
  rw [abs_le]
  constructor
  · -- a maximiser for `W`, cut off and continued periodically
    obtain ⟨V, hVm, hV, e⟩ := exists_measurable_max hd hW h
    set V' : Pos d → ℝ := fun x => U.indicator V (centre Λ x) with hV'
    have hVm' : Measurable V' := (hVm.indicator hU.measurableSet).comp (measurable_centre Λ)
    have hVC : ∀ x ∈ centredCell d Λ, V' x = U.indicator V x := fun x hx => by
      simp only [hV', centre_of_mem hΛ hx]
    have hVg : Geom.Invariant V' (.periodic Λ) := centre_invariant hΛ _
    have hG := goodOn_whole hd hW hV h
    have hT : IsTrial (.periodic Λ) W' V' := by
      refine isTrial_of_integrableOn hd0 hP' hVm' hVg
        ((quadTerm_centred hd0 hΛ hP' hW'.invariant hVm' hVg).1.2 ?_)
      have h1 : IntegrableOn (U.indicator fun x => levelDensity W x * V x ^ 2)
          (centredCell d Λ) :=
        (integrable_indicator_iff hU.measurableSet).2 (hG.quad.mono_set (subset_univ _))
          |>.integrableOn
      refine h1.congr_fun (fun x hx => ?_) hC
      simp only [hVC x hx]
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, indicator_of_mem hxU, hq x hxU]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]; ring
    have h1 := functionalOn_le_of_eqOn hd0 hP hP' hU .univ hC (subset_univ _) hUC he hF hF' hG
      (goodOn_centred hd hW' hVm' hT h)
      (fun x hx => by rw [hVC x (hUC hx), indicator_of_mem hx])
      (fun x hx hxU => by rw [hVC x hx, indicator_of_notMem hxU])
    rw [← functionalJ_whole, ← e, ← functionalJ_periodic hd0 hΛ hP' hW'.invariant hVm' hVg] at h1
    linarith [functionalJ_le_mh hd hW' hT h]
  · -- a maximiser for `W'`, cut off
    obtain ⟨V, hVm, hV, e⟩ := exists_measurable_max hd hW' h
    have hG := goodOn_centred hd hW' hVm hV h
    have hT : IsTrial .whole W (U.indicator V) := by
      refine isTrial_of_integrableOn hd0 hP (hVm.indicator hU.measurableSet) trivial ?_
      have h1 : IntegrableOn (U.indicator fun x => levelDensity W' x * V x ^ 2) univ :=
        ((integrable_indicator_iff hU.measurableSet).2 (hG.quad.mono_set hUC)).integrableOn
      refine h1.congr_fun (fun x _ => ?_) .univ
      by_cases hxU : x ∈ U
      · simp only [indicator_of_mem hxU, hq x hxU]
      · simp only [indicator_of_notMem hxU]; ring
    have h1 := functionalOn_le_of_eqOn hd0 hP' hP hU hC .univ hUC (subset_univ _) he.symm hF' hF hG
      (goodOn_whole hd hW hT h) (fun x hx => by rw [indicator_of_mem hx])
      (fun x _ hxU => indicator_of_notMem hxU _)
    rw [← functionalJ_whole, ← functionalJ_periodic hd0 hΛ hP' hW'.invariant hVm hV.invariant,
      ← e] at h1
    linarith [functionalJ_le_mh hd hW hT h]

/-! ### Orbits that leave the ball -/

/-- The integral of a periodic function `≥ 0` over a period does not depend on the start. -/
theorem lintegral_Ioc_periodic {f : ℝ → ℝ≥0∞} {T : ℝ} (hf : Function.Periodic f T) (hT : 0 < T)
    (s : ℝ) : ∫⁻ t in Ioc 0 T, f t = ∫⁻ t in Ioc s (s + T), f t := by
  have h1 := (isAddFundamentalDomain_Ioc hT 0).setLIntegral_eq (isAddFundamentalDomain_Ioc hT s) f
    hf.map_vadd_zmultiples
  rwa [zero_add] at h1

/-- **An orbit that goes from `|x+a| < R₀` to `|x+a| ≥ r` has a large period**, and spends the time
`1/(2b)` in `|x+a| < R₀+1`.  So `ω² ≤ 16π²b²/(r-R₀)` times the mean of `1_{|x+a| < R₀+1}` over the
orbit. -/
theorem frequency_sq_le_mean (hW : IsPotential W) {b : ℝ} (hb : 0 < b) (hB : ∀ x, W x ≤ b ^ 2)
    {R₀ r : ℝ} (hr : R₀ + 1 ≤ r) (a : Pos d) {z : Phase d} (hz : z ∈ closedPts W) {t₁ t₂ : ℝ}
    (h1 : ‖(flow W t₁ z).1 + a‖ < R₀) (h2 : r ≤ ‖(flow W t₂ z).1 + a‖) {S : Set (Phase d)}
    (hS : ∀ z : Phase d, ‖z.1 + a‖ < R₀ + 1 → z ∈ S) :
    ENNReal.ofReal (frequency W z ^ 2) ≤ ENNReal.ofReal (16 * Real.pi ^ 2 * b ^ 2 / (r - R₀)) *
      ((ENNReal.ofReal (period W z))⁻¹ *
        ∫⁻ t in Ioc 0 (period W z), S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z)) := by
  have hτ := (period_spec hW hz).1
  have hper := flow_periodic hW hz
  set τ := period W z with hτ'
  have hsh : flow W t₁ z ∈ shell W := (flow_mem_shell hW t₁ z).2 hz.1
  have hspeed : ∀ t, ‖(flow W t z).1 - (flow W t₁ z).1‖ ≤ 2 * b * |t - t₁| := fun t => by
    have h3 := norm_pos_sub_le hW hb.le hB hsh (t - t₁)
    rwa [← hW.isGlobalFlow.add, sub_add_cancel] at h3
  have hrR : 1 ≤ r - R₀ := by linarith
  -- the period is large
  have h3 : r - R₀ ≤ 2 * b * τ := by
    obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico hτ t₂ t₁
    rw [e] at h2
    have h4 := hspeed s
    have h5 : ‖(flow W s z).1 + a‖ ≤
        ‖(flow W s z).1 - (flow W t₁ z).1‖ + ‖(flow W t₁ z).1 + a‖ := by
      have := norm_add_le ((flow W s z).1 - (flow W t₁ z).1) ((flow W t₁ z).1 + a)
      rwa [show (flow W s z).1 - (flow W t₁ z).1 + ((flow W t₁ z).1 + a) =
        (flow W s z).1 + a by abel] at this
    rw [abs_of_nonneg (by linarith [hs.1])] at h4
    have h6 : 2 * b * (s - t₁) ≤ 2 * b * τ := by
      have := hs.2
      gcongr; linarith
    linarith
  have hb2 : 1 / (2 * b) ≤ τ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  -- the time in the larger ball
  have h4 : ENNReal.ofReal (1 / (2 * b)) ≤
      ∫⁻ t in Ioc 0 τ, S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z) := by
    have hp : Function.Periodic (fun t => S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z)) τ :=
      fun t => congrArg _ (hper t)
    rw [lintegral_Ioc_periodic hp hτ t₁]
    have hsub : Ioo t₁ (t₁ + 1 / (2 * b)) ⊆ Ioc t₁ (t₁ + τ) := fun t ht =>
      ⟨ht.1, ht.2.le.trans (by linarith)⟩
    refine le_trans ?_ (lintegral_mono_set hsub)
    have h5 : ∀ t ∈ Ioo t₁ (t₁ + 1 / (2 * b)),
        S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z) = 1 := fun t ht => by
      refine indicator_of_mem (hS _ ?_) _
      have h6 := hspeed t
      rw [abs_of_pos (by linarith [ht.1])] at h6
      have h7 : 2 * b * (t - t₁) ≤ 1 := by
        have h8 : t - t₁ ≤ 1 / (2 * b) := by linarith [ht.2]
        rw [le_div_iff₀ (by positivity)] at h8
        linarith
      have h9 := norm_add_le ((flow W t z).1 - (flow W t₁ z).1) ((flow W t₁ z).1 + a)
      rw [show (flow W t z).1 - (flow W t₁ z).1 + ((flow W t₁ z).1 + a) =
        (flow W t z).1 + a by abel] at h9
      linarith
    rw [setLIntegral_congr_fun measurableSet_Ioo h5, setLIntegral_one, Real.volume_Ioo,
      add_sub_cancel_left]
  calc ENNReal.ofReal (frequency W z ^ 2)
      ≤ ENNReal.ofReal (16 * Real.pi ^ 2 * b ^ 2 / (r - R₀) * (τ⁻¹ * (1 / (2 * b)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : 0 < r - R₀ := by linarith
        have e1 : frequency W z ^ 2 = 4 * Real.pi ^ 2 / τ ^ 2 := by
          rw [frequency, div_pow]; ring
        have e2 : 16 * Real.pi ^ 2 * b ^ 2 / (r - R₀) * (τ⁻¹ * (1 / (2 * b))) =
            4 * Real.pi ^ 2 * (2 * b * τ) / ((r - R₀) * τ ^ 2) := by
          field_simp; norm_num
        rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : 0 ≤ 4 * Real.pi ^ 2 * τ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 h5]
    _ = ENNReal.ofReal (16 * Real.pi ^ 2 * b ^ 2 / (r - R₀)) *
          ((ENNReal.ofReal τ)⁻¹ * ENNReal.ofReal (1 / (2 * b))) := by
        have h0 : 0 < r - R₀ := by linarith
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos hτ]
    _ ≤ _ := by gcongr

theorem latticeVec_add (Λ : ℝ) (k l : Fin d → ℤ) :
    (latticeVec Λ (k + l) : Pos d) = latticeVec Λ k + latticeVec Λ l :=
  (latt (d := d) Λ).map_add k l

theorem latticeVec_zero (Λ : ℝ) : (latticeVec Λ 0 : Pos d) = 0 := (latt (d := d) Λ).map_zero

/-- A condition on all translates of `x` is periodic. -/
theorem forall_translate_iff (p : Pos d → Prop) (x : Pos d) (l : Fin d → ℤ) :
    (∀ k, p (x + latticeVec Λ l + latticeVec Λ k)) ↔ ∀ k, p (x + latticeVec Λ k) := by
  constructor
  · intro h k
    have h1 := h (k - l)
    rwa [add_assoc, ← latticeVec_add, add_sub_cancel] at h1
  · intro h k
    rw [add_assoc, ← latticeVec_add]
    exact h _

/-- `σ` of a set of positions in `B` does not depend on the cell that contains `B`. -/
theorem liouvilleOn_apply_fst (hW : Measurable W) {B C : Set (Pos d)} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBC : B ⊆ C) :
    liouvilleOn W C {z | z.1 ∈ B} = liouvilleOn W B univ := by
  have hm : MeasurableSet {z : Phase d | z.1 ∈ B} := measurable_fst hB
  rw [liouvilleOn_eq_restrict hW hC, liouvilleOn_eq_restrict hW hB, Measure.restrict_apply hm,
    Measure.restrict_apply .univ, univ_inter]
  congr 1
  exact inter_eq_left.2 fun z hz => hBC hz

/-- **The defect of the periodic potential.** -/
theorem lintegral_defect_le (hd : 2 ≤ d) (hW : Adm (.periodic Λ) W) {R R₀ b : ℝ} (hΛ : 4 * R ≤ Λ)
    (hR : R₀ + 1 ≤ 2 * R) (hb : 0 < b) (hB : ∀ x, W x ≤ b ^ 2) :
    ∫⁻ z in closedPts W \ closedPtsIn W (Metric.ball 0 (2 * R)),
        ENNReal.ofReal (frequency W z ^ 2) ∂liouvilleOn W (centredCell d Λ) ≤
      ∫⁻ z in {z : Phase d | R₀ ≤ ‖z.1‖}, ENNReal.ofReal (‖gradient W z.1‖ ^ 2 / W z.1)
        ∂liouvilleOn W (centredCell d Λ) +
      ENNReal.ofReal (16 * Real.pi ^ 2 * b ^ 2 / (2 * R - R₀)) *
        liouvilleOn W (centredCell d Λ) {z | ‖z.1‖ < R₀ + 1} := by
  have hP := hW.toIsPotential
  have hWm := hP.measurable
  have hWg := hW.invariant
  have hΛ0 : 0 < Λ := hW.proper
  have hT := isTiling_centredCell (d := d) hΛ0
  have hC := hT.measurableSet
  have hsub : Metric.ball (0 : Pos d) (2 * R) ⊆ centredCell d Λ := Loc.ball_subset_cell hΛ
  set Y := closedPts W \ closedPtsIn W (Metric.ball 0 (2 * R)) with hY
  have hYm : MeasurableSet Y :=
    (measurableSet_closedPts hP).diff (measurableSet_closedPtsIn_isOpen hP Metric.isOpen_ball)
  -- a point of the cell whose translate is in the ball is in the ball
  have huniq : ∀ x ∈ centredCell d Λ, ∀ k : Fin d → ℤ,
      x + latticeVec Λ k ∈ Metric.ball (0 : Pos d) (2 * R) → k = 0 := fun x hx k hk => by
    refine (hT.existsUnique x).unique (hsub hk) ?_
    change x + latticeVec Λ 0 ∈ _
    rwa [latticeVec_zero, add_zero]
  set D : Set (Pos d) := {x | ∀ k : Fin d → ℤ, R₀ ≤ ‖x + latticeVec Λ k‖} with hD
  have hDc : IsClosed D := by
    have e : D = ⋂ k : Fin d → ℤ, {x | R₀ ≤ ‖x + latticeVec Λ k‖} := by ext x; simp [hD]
    rw [e]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  have hDg : ∀ (k : Fin d → ℤ) (x : Pos d), x + latticeVec Λ k ∈ D ↔ x ∈ D := fun k x =>
    forall_translate_iff (fun y => R₀ ≤ ‖y‖) x k
  have hEm := measurableSet_closedPtsIn_isClosed hP hDc
  -- the set of the positions near a lattice point
  set S : Set (Phase d) := {z | ¬ ∀ k : Fin d → ℤ, R₀ + 1 ≤ ‖z.1 + latticeVec Λ k‖} with hS
  have hSg : ∀ (k : Fin d → ℤ) (z : Phase d),
      ((z.1 + latticeVec Λ k, z.2) : Phase d) ∈ S ↔ z ∈ S := fun k z =>
    not_congr (forall_translate_iff (fun y => R₀ + 1 ≤ ‖y‖) z.1 k)
  have hSm : MeasurableSet S := by
    refine MeasurableSet.compl (s := {z : Phase d | ∀ k : Fin d → ℤ,
      R₀ + 1 ≤ ‖z.1 + latticeVec Λ k‖}) ?_
    have e : {z : Phase d | ∀ k : Fin d → ℤ, R₀ + 1 ≤ ‖z.1 + latticeVec Λ k‖} =
        ⋂ k : Fin d → ℤ, {z : Phase d | R₀ + 1 ≤ ‖z.1 + latticeVec Λ k‖} := by ext x; simp
    rw [e]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hSi : ∀ (k : Fin d → ℤ) (z : Phase d), S.indicator (1 : Phase d → ℝ≥0∞)
      (z.1 + latticeVec Λ k, z.2) = S.indicator 1 z := fun k z => by
    by_cases h : z ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hSg k z).2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hSg k z).1 h')]
  -- orbits that stay away from the small balls
  have h1 : ∫⁻ z in closedPtsIn W D, ENNReal.ofReal (frequency W z ^ 2)
      ∂liouvilleOn W (centredCell d Λ) ≤
      ∫⁻ z in {z : Phase d | R₀ ≤ ‖z.1‖}, ENNReal.ofReal (‖gradient W z.1‖ ^ 2 / W z.1)
        ∂liouvilleOn W (centredCell d Λ) := by
    have h2 := weight_le hd hW hDc.measurableSet fun k x => propext (hDg k x)
    rw [setLIntegral_centred hΛ0 hWm hWg hEm (fun k z => ?_) (fun k z => ?_),
      setLIntegral_centred (S := {z : Phase d | z.1 ∈ D}) hΛ0 hWm hWg
        (measurable_fst hDc.measurableSet) (fun k z => hDg k z.1) (fun k z => ?_)] at h2
    · refine h2.trans ((mul_le_of_le_one_left' ?_).trans (lintegral_mono_set fun z hz => ?_))
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ 1 / d by positivity])
      · have h3 := (show ∀ k : Fin d → ℤ, R₀ ≤ ‖z.1 + latticeVec Λ k‖ from hz) 0
        rwa [latticeVec_zero, add_zero] at h3
    · simp only [gradient_add_of_periodic (hWg k), hWg k z.1]
    · refine and_congr (closedPts_latt hP hWg k z) (forall_congr' fun t => ?_)
      rw [flow_translate hP (hWg k)]
      exact hDg k _
    · simp only [frequency, period_translate hP (hWg k)]
  -- orbits that enter a small ball and leave the larger one
  have h2 : ∫⁻ z in Y \ closedPtsIn W D, ENNReal.ofReal (frequency W z ^ 2)
      ∂liouvilleOn W (centredCell d Λ) ≤
      ENNReal.ofReal (16 * Real.pi ^ 2 * b ^ 2 / (2 * R - R₀)) *
        liouvilleOn W (centredCell d Λ) {z | ‖z.1‖ < R₀ + 1} := by
    set K := ENNReal.ofReal (16 * Real.pi ^ 2 * b ^ 2 / (2 * R - R₀)) with hK
    have h3 : ∀ᵐ z ∂liouvilleOn W (centredCell d Λ), z ∈ Y \ closedPtsIn W D →
        ENNReal.ofReal (frequency W z ^ 2) ≤ K * ((ENNReal.ofReal (period W z))⁻¹ *
          ∫⁻ t in Ioc 0 (period W z), S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z)) := by
      filter_upwards [ae_fst_mem hWm hC] with z hzC hz
      obtain ⟨⟨hzc, hzU⟩, hzD⟩ := hz
      obtain ⟨t₁, ht₁⟩ : ∃ t, (flow W t z).1 ∉ D := by
        by_contra hcon
        push Not at hcon
        exact hzD ⟨hzc, hcon⟩
      obtain ⟨k, hk⟩ := not_forall.1 ht₁
      obtain ⟨t₂, ht₂⟩ : ∃ t, 2 * R ≤ ‖(flow W t z).1 + latticeVec Λ k‖ := by
        by_contra hcon
        push Not at hcon
        have h4 : k = 0 := huniq z.1 hzC k (by
          have := hcon 0
          rwa [(isGlobalFlow hP).zero, ← mem_ball_zero_iff] at this)
        subst h4
        refine hzU ⟨hzc, fun t => ?_⟩
        have := hcon t
        rwa [latticeVec_zero, add_zero, ← mem_ball_zero_iff] at this
      exact frequency_sq_le_mean hP hb hB hR _ hzc (not_le.1 hk) ht₂
        fun z hz h => absurd (h k) (not_le.2 hz)
    have h4 : Measurable (S.indicator (1 : Phase d → ℝ≥0∞)) := measurable_one.indicator hSm
    calc _ ≤ ∫⁻ z in Y \ closedPtsIn W D, K * ((ENNReal.ofReal (period W z))⁻¹ *
          ∫⁻ t in Ioc 0 (period W z), S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z))
            ∂liouvilleOn W (centredCell d Λ) := setLIntegral_mono_ae' (hYm.diff hEm) h3
      _ ≤ ∫⁻ z in closedPts W, K * ((ENNReal.ofReal (period W z))⁻¹ *
          ∫⁻ t in Ioc 0 (period W z), S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z))
            ∂liouvilleOn W (centredCell d Λ) := lintegral_mono_set fun z hz => hz.1.1
      _ = K * ∫⁻ z in closedPts W, (ENNReal.ofReal (period W z))⁻¹ *
          (∫⁻ t in Ioc 0 (period W z), S.indicator (1 : Phase d → ℝ≥0∞) (flow W t z))
            ∂liouville (.periodic Λ) W := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_centred hΛ0 hWm hWg
            (measurableSet_closedPts hP) (closedPts_latt hP hWg) fun k z => ?_]
          simp only [period_translate hP (hWg k), flow_translate hP (hWg k), hSi]
      _ = K * ∫⁻ z in closedPts W, S.indicator (1 : Phase d → ℝ≥0∞) z
            ∂liouvilleOn W (centredCell d Λ) := by
          rw [lintegral_orbitMean (by omega) hW (measurableSet_closedPts hP) subset_rfl
            (flow_mem_closedPts hP) (closedPts_invariant hW) h4 fun p k x => hSi k (x, p),
            setLIntegral_centred hΛ0 hWm hWg (measurableSet_closedPts hP)
              (closedPts_latt hP hWg) hSi]
      _ ≤ K * liouvilleOn W (centredCell d Λ) {z | ‖z.1‖ < R₀ + 1} := by
          gcongr
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator_one hSm]
          refine measure_mono_ae ?_
          filter_upwards [ae_fst_mem hWm hC] with z hzC hz
          obtain ⟨k, hk⟩ := not_forall.1 (show ¬ ∀ _, _ from hz)
          rw [not_le] at hk
          have h5 : k = 0 := huniq z.1 hzC k (mem_ball_zero_iff.2 (hk.trans_le hR))
          subst h5
          rwa [latticeVec_zero, add_zero] at hk
  calc _ ≤ ∫⁻ z in closedPtsIn W D ∪ Y \ closedPtsIn W D, ENNReal.ofReal (frequency W z ^ 2)
          ∂liouvilleOn W (centredCell d Λ) :=
        lintegral_mono_set fun z hz => by
          by_cases h : z ∈ closedPtsIn W D
          · exact .inl h
          · exact .inr ⟨hz, h⟩
    _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add h1 h2)

/-- The defect as an integral with values in `[0,∞]`. -/
theorem defect_eq {C U : Set (Pos d)} (hF : FinOn W C) :
    defect W C U = (∫⁻ z in closedPts W \ closedPtsIn W U,
      ENNReal.ofReal (frequency W z ^ 2) ∂liouvilleOn W C).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (hF.mono_set sdiff_subset).aestronglyMeasurable

/-- The closed orbits that do not stay in the ball. -/
theorem sdiff_closedPtsIn_ball (W : Pos d → ℝ) (r : ℝ) :
    closedPts W \ closedPtsIn W (Metric.ball 0 r) =
      {z | z ∈ closedPts W ∧ ∃ t, r ≤ ‖(flow W t z).1‖} := by
  ext z
  simp only [closedPtsIn, Set.mem_sdiff, mem_ofPred_eq, mem_ball_zero_iff, not_and, not_forall,
    not_lt]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

set_option linter.unusedVariables false in
/-- E7, Section 7, Step 2.  `R₀ + 1 ≤ 2R` and `4R ≤ Λ`. -/
theorem mh_sub_le (hd : 2 ≤ d) (hW : Adm .whole W) {Λ : ℝ} {W' : Pos d → ℝ}
    (hW' : Adm (.periodic Λ) W') {R R₀ b : ℝ} (hΛ : 4 * R ≤ Λ) (hR₀ : 0 < R₀) (hR : R₀ + 1 ≤ 2 * R)
    (heq : ∀ x, ‖x‖ < 2 * R → W' x = W x) (hb : 0 < b) (h1 : ∀ x, W x ≤ b ^ 2)
    (h2 : ∀ x, W' x ≤ b ^ 2) {h : ℝ} (hh : 0 < h) :
    |mh (.periodic Λ) W' h - mh .whole W h| ≤ cPi d / 12 * (
      (∫⁻ z in {z | z ∈ closedPts W ∧ ∃ t, 2 * R ≤ ‖(flow W t z).1‖},
        ENNReal.ofReal (frequency W z ^ 2) ∂liouvilleOn W univ).toReal +
      (∫⁻ z in {z : Phase d | R₀ ≤ ‖z.1‖}, ENNReal.ofReal (‖gradient W' z.1‖ ^ 2 / W' z.1)
        ∂liouvilleOn W' (centredCell d Λ)).toReal +
      16 * Real.pi ^ 2 * b ^ 2 / (2 * R - R₀) *
        (liouvilleOn W univ {z | ‖z.1‖ < R₀ + 1}).toReal) := by
  have hP := hW.toIsPotential
  have hP' := hW'.toIsPotential
  have hΛ0 : 0 < Λ := hW'.proper
  have hC := (isTiling_centredCell (d := d) hΛ0).measurableSet
  have hsub : Metric.ball (0 : Pos d) (2 * R) ⊆ centredCell d Λ := Loc.ball_subset_cell hΛ
  have he : EqOn W W' (Metric.ball 0 (2 * R)) := fun x hx =>
    (heq x (mem_ball_zero_iff.1 hx)).symm
  refine (abs_mh_sub_le_defect hd hW hW' Metric.isOpen_ball hsub he h).trans ?_
  have hc := cPi_pos d
  rw [defect_eq (finOn_whole hd hW), defect_eq (finOn_centred hd hW'), add_assoc]
  -- the measure of the small ball is the same
  have hb' : Metric.ball (0 : Pos d) (R₀ + 1) ⊆ Metric.ball 0 (2 * R) := Metric.ball_subset_ball hR
  have e0 : ∀ (W : Pos d → ℝ) (A : Set (Pos d)), liouvilleOn W A {z | ‖z.1‖ < R₀ + 1} =
      liouvilleOn W A {z | z.1 ∈ Metric.ball (0 : Pos d) (R₀ + 1)} := fun W A => by
    simp only [mem_ball_zero_iff]
  have e2 : liouvilleOn W' (centredCell d Λ) {z | ‖z.1‖ < R₀ + 1} =
      liouvilleOn W univ {z | ‖z.1‖ < R₀ + 1} := by
    rw [e0, e0, liouvilleOn_apply_fst hP'.measurable measurableSet_ball hC (hb'.trans hsub),
      liouvilleOn_apply_fst hP.measurable measurableSet_ball .univ (subset_univ _),
      liouvilleOn_congr hP.measurable hP'.measurable measurableSet_ball (he.mono hb')]
  have h3 := lintegral_defect_le hd hW' hΛ hR hb h2
  rw [e2] at h3
  have hfin1 : ∫⁻ z in {z : Phase d | R₀ ≤ ‖z.1‖},
      ENNReal.ofReal (‖gradient W' z.1‖ ^ 2 / W' z.1) ∂liouvilleOn W' (centredCell d Λ) ≠ ⊤ := by
    have h4 := lintegral_gradient_ne_top hd hW'
    have h5 := setLIntegral_centred hΛ0 hP'.measurable hW'.invariant (S := univ) .univ
      (by simp) (F := fun z => ENNReal.ofReal (‖gradient W' z.1‖ ^ 2 / W' z.1)) fun k z => by
        simp only [gradient_add_of_periodic (hW'.invariant k), hW'.invariant k z.1]
    rw [Measure.restrict_univ, Measure.restrict_univ] at h5
    rw [h5] at h4
    exact ne_top_of_le_ne_top h4 (setLIntegral_le_lintegral _ _)
  have hfin2 : liouvilleOn W univ {z | ‖z.1‖ < R₀ + 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (liouvilleOn_lt_top hP.smooth.continuous hP.pos
      (isCompact_closedBall (0 : Pos d) (R₀ + 1)) univ).ne (measure_mono fun z hz => ?_)
    exact mem_closedBall_zero_iff.2 (le_of_lt hz)
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hfin1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2⟩) h3
  rw [ENNReal.toReal_add hfin1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith))] at h4
  rw [sdiff_closedPtsIn_ball]
  gcongr

end NextOrder.Dyn
