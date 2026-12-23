module

public import NextOrder.Results.Ratio
public import NextOrder.Stub.D2
public import NextOrder.Stub.X7
public import NextOrder.Stub.X10
public import NextOrder.Stub.X12
public import NextOrder.Stub.X13

/-!
# Corollaries 8.1 and 8.3, Theorem 9.1, Corollaries 9.3 and 9.4
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

/-- Limit points of a function that is close to a bounded one. -/
theorem mem_Icc_of_mapClusterPt {q r : ℝ → ℝ} {a b x : ℝ}
    (h : Tendsto (fun N => q N - r N) atTop (𝓝 0)) (hr : ∀ᶠ N in atTop, r N ∈ Icc a b)
    (hx : MapClusterPt x atTop q) : x ∈ Icc a b := by
  have key (ε : ℝ) (hε : 0 < ε) : a - 2 * ε ≤ x ∧ x ≤ b + 2 * ε := by
    obtain ⟨N, h1, h2, h3⟩ := ((hx.frequently (Metric.ball_mem_nhds x hε)).and_eventually
      (((Metric.tendsto_nhds.1 h) ε hε).and hr)).exists
    rw [Real.dist_eq, sub_zero, abs_lt] at h2
    rw [Real.dist_eq, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    linarith [(key (ε / 2) (by positivity)).1]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    linarith [(key (ε / 2) (by positivity)).2]

theorem limitPoints_subset (hd : 2 ≤ d) (hρ : InClass g ρ) (hP : 0 < energyP g ρ) :
    LimitPoints g ρ ⊆ Icc (expectedCoeff d - orbitWeight g (potential ρ) / (24 * energyP g ρ))
      (expectedCoeff d + orbitWeight g (potential ρ) / (12 * energyP g ρ)) := fun x hx => by
  refine mem_Icc_of_mapClusterPt (tendsto_ratio_sub' hd hρ hP) (.of_forall fun N => ?_) hx
  obtain ⟨h1, h2⟩ := Dyn.mh_bounds hd (hρ.adm hd) (N ^ (-(1 / d) : ℝ))
  have e1 : -(orbitWeight g (potential ρ) / (24 * energyP g ρ)) =
      -(orbitWeight g (potential ρ)) / 24 / energyP g ρ := by field_simp
  have e2 : orbitWeight g (potential ρ) / (12 * energyP g ρ) =
      orbitWeight g (potential ρ) / 12 / energyP g ρ := by field_simp
  constructor
  · rw [sub_eq_add_neg, e1]; gcongr
  · rw [e2]; gcongr

/-- `σ(𝒵) = 0` gives the expected term. -/
theorem expectedTerm_of_null (hd : 2 ≤ d) (hρ : InClass g ρ)
    (h : liouville g (potential ρ) (closedPts (potential ρ)) = 0) : ExpectedTerm g ρ := by
  have hA := hρ.adm hd
  have h0 : orbitWeight g (potential ρ) = 0 :=
    le_antisymm (not_lt.1 fun h' => ((Dyn.orbitWeight_pos_iff hd hA).1 h').ne' h)
      ENNReal.toReal_nonneg
  refine expectedTerm_of_mh hd hρ ?_
  rw [funext (mh_eq_zero hd hA h0)]; exact tendsto_const_nhds

/-- **Corollary 8.1.** -/
theorem limitPointsBounds : LimitPointsBounds := fun d hd g ρ hρ => by
  refine ⟨fun hne => ⟨limitPoints_subset hd hρ (energyP_pos hρ hne), fun x hx => ?_⟩,
    expectedTerm_of_null hd hρ⟩
  have hP := energyP_pos hρ hne
  have hA := (closedOrbitWeight d hd g ρ hρ).2.2.2 hne
  have hd0 : (0 : ℝ) < d := by positivity
  have h1 : orbitWeight g (potential ρ) / (24 * energyP g ρ) < 1 / (3 * d) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc _ < 8 / d * energyP g ρ * (3 * d) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : orbitWeight g (potential ρ) / (12 * energyP g ρ) < 2 / (3 * d) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc _ < 8 / d * energyP g ρ * (3 * d) := by gcongr
      _ = _ := by field_simp; ring
  have e1 : ((d : ℝ) - 3) / (3 * d) = expectedCoeff d - 1 / (3 * d) := by
    unfold expectedCoeff; field_simp; ring
  have e2 : (1 / 3 : ℝ) = expectedCoeff d + 2 / (3 * d) := by
    unfold expectedCoeff; field_simp; ring
  constructor
  · rw [e1]; linarith [hx.1]
  · rw [e2]; linarith [hx.2]

/-- **Corollary 8.3.** -/
theorem onePhase : OnePhase := fun d hd g ρ hρ h0 ⟨S₀, μ₀, hS⟩ => by
  have hA := hρ.adm hd
  have hne : ∃ x y, ρ x ≠ ρ y := by
    by_contra! h
    exact ((Dyn.orbitWeight_pos_iff hd hA).2 h0).ne' (orbitWeight_eq_zero_of_const hd hρ h)
  have hP := energyP_pos hρ hne
  refine (limitPoints_subset hd hρ hP).antisymm fun x hx => ?_
  obtain ⟨h, hh, ht, hm⟩ := Ex.mh_onePhase hd hA h0 hS
      (y := (x - expectedCoeff d) * energyP g ρ) (by
    constructor
    · have := hx.1
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← neg_le_neg_iff, neg_sub] at this
      have e : orbitWeight g (potential ρ) / (24 * energyP g ρ) * energyP g ρ =
        orbitWeight g (potential ρ) / 24 := by field_simp
      nlinarith [hx.1]
    · have e : orbitWeight g (potential ρ) / (12 * energyP g ρ) * energyP g ρ =
        orbitWeight g (potential ρ) / 12 := by field_simp
      nlinarith [hx.2])
  have ht' : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, .of_forall hh⟩
  refine MapClusterPt.of_comp ((tendsto_inv_pow (by omega : 1 ≤ d)).comp ht')
    (Tendsto.mapClusterPt ?_)
  have h1 := ((tendsto_ratio_sub hd hρ hP).comp ht').add_const x
  rw [zero_add] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp, hm n]
  field_simp; ring

/-- **Theorem 9.1.** -/
theorem criterion : Criterion := fun d hd g ρ hρ => by
  have hA := hρ.adm hd
  have ha : IsRajchman (actionMeasure g (potential ρ)) → ExpectedTerm g ρ := fun h =>
    expectedTerm_of_mh hd hρ (Ex.mh_tendsto_of_actRaj hd hA ((Ex.isRajchman_iff hd hA).1 h))
  have hb : ActionGap g (potential ρ) → limsupRatio g ρ ≤ ((expectedCoeff d : ℝ) : EReal) →
      IsRajchman (actionMeasure g (potential ρ)) := fun hS h =>
    (Ex.isRajchman_iff hd hA).2 (Ex.actRaj_of_mh_le hd hA hS fun η hη => mh_le_of_limsup hd hρ h hη)
  refine ⟨ha, hb, ?_, fun hS => ⟨⟨fun h => hb hS (limsup_le_of_expectedTerm hd hρ h), ha⟩,
    fun h => not_le.1 fun h' => h (ha (hb hS h'))⟩⟩
  rintro ⟨Λ, rfl⟩
  exact Ex.actionGap_periodic hA

/-- **Corollary 9.3.** -/
theorem criterionConsequences : CriterionConsequences := fun d hd g ρ hρ => by
  have hA := hρ.adm hd
  have hW := hA.toIsPotential
  have hatom : ActionGap g (potential ρ) → (∃ a : ℝ, 0 < liouville g (potential ρ)
      {z | z ∈ closedPts (potential ρ) ∧ action (potential ρ) z = a}) → ¬ ExpectedTerm g ρ :=
    fun hS ⟨a, ha⟩ h => Ex.not_actRaj_of_atom hd hA ha ((Ex.isRajchman_iff hd hA).1
      (((criterion d hd g ρ hρ).2.2.2 hS).1.1 h))
  have hopen : ContainsOpen (potential ρ) → ∃ a : ℝ, 0 < liouville g (potential ρ)
      {z | z ∈ closedPts (potential ρ) ∧ action (potential ρ) z = a} := fun h => by
    obtain ⟨a, ha⟩ := Dyn.exists_atom_of_open (by omega) hW h
    exact ⟨a, pos_iff_ne_zero.2 fun h0 => ha.ne'
      ((Dyn.liouville_eq_zero_iff hA (Dyn.action_invariant hA a)).1 h0)⟩
  refine ⟨fun hS => ⟨hatom hS, hopen, fun han => ⟨fun h => ?_, expectedTerm_of_null hd hρ⟩⟩, ?_⟩
  · by_contra h0
    have h1 : 0 < liouvilleOn (potential ρ) univ (closedPts (potential ρ)) :=
      pos_iff_ne_zero.2 fun h2 =>
        h0 ((Dyn.liouville_eq_zero_iff hA (Dyn.closedPts_invariant hA)).2 h2)
    exact hatom hS (hopen (Ex.containsOpen_of_analytic hd hW (han.potential hρ.pos) h1)) h
  · rintro han ⟨Λ, rfl⟩
    have h0 := Ex.null_of_analytic_periodic hd hA (han.potential hρ.pos)
    exact ⟨h0, expectedTerm_of_null hd hρ h0⟩

/-- **Corollary 9.4.** -/
theorem genericPeriodic : GenericPeriodic := fun d hd Λ hΛ => by
  refine ⟨⋂ M : ℕ, ⋂ j : ℕ, {ρ | volume (shortSet Λ M (potential ρ.1)) < (j + 1 : ℝ≥0∞)⁻¹},
    ?_, ?_, fun ρ hρ => ?_⟩
  · exact IsGδ.iInter fun M => IsGδ.iInter fun j => (Ex.isOpen_short hd hΛ M _).isGδ
  · refine (Ex.dense_analytic (by omega) hΛ).mono fun ρ hρ => ?_
    simp only [mem_iInter]
    intro M j
    have h0 := Ex.null_of_analytic_periodic hd (ρ.2.adm hd) (RealAnalytic.potential hρ ρ.2.pos)
    change volume (shortSet Λ M (potential ρ.1)) < _
    rw [(Ex.null_iff_short hd (ρ.2.adm hd)).1 h0 M]
    exact ENNReal.inv_pos.2 (by finiteness)
  · have h0 : liouville (.periodic Λ) (potential ρ.1) (closedPts (potential ρ.1)) = 0 := by
      refine (Ex.null_iff_short hd (ρ.2.adm hd)).2 fun M => ?_
      simp only [mem_iInter] at hρ
      by_contra hne
      obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hne
      refine absurd (hρ M j) (not_lt.2 ((ENNReal.inv_le_inv.2 ?_).trans hj.le))
      exact le_self_add
    exact ⟨h0, expectedTerm_of_null hd ρ.2 h0⟩

end NextOrder
