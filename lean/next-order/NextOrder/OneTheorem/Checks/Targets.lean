module

public import NextOrder.OneTheorem.Checks.Atomic
public import NextOrder.OneTheorem.Checks.ConverseClass
public import NextOrder.OneTheorem.Checks.Slater

/-!
# The lists of `NextOrder/OneTheorem/Statement.lean`

* `oneAuxiliary : OneAuxiliary`: the facts about the definitions.  They are proved.
* `oneTargets_of_main : MainUpperBound → OneTargets`: the theorem and its corollaries follow from
  the main proposition.  `MainUpperBound` is a hypothesis everywhere in the folder `Checks`; it is
  proved in `NextOrder/OneTheorem/Results/Main.lean`, where the theorems without hypothesis are.
* `oneTargets_iff_main`: the two are equivalent.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos)
open scoped ENNReal

namespace NextOrder.OneTheorem

/-- **Corollary 1**, from the main proposition and `T ≤ T_pure ≤ T_S`. -/
theorem pureStates_of_main (H : MainUpperBound) : PureStates := fun d hd ρ h => by
  have hρ := h.inClass
  have hfin : ∀ N : ℝ, 0 < N → Geom.whole.IntegerMass (slow ρ N) →
      kineticDetE .whole (slow ρ N) ≠ ⊤ := ((finiteDet d (by omega) ρ).2 hρ).1
  have h1 : (fun N : ℝ => energyTPure (slow ρ N) - energyT .whole (slow ρ N))
      =o[detAtTop .whole ρ] fun N : ℝ => N ^ (1 - 2 / d : ℝ) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
      (energyTDet_sub_isLittleO hd hρ (H d hd ρ h))
    rw [detAtTop, eventually_inf_principal]
    filter_upwards [eventually_gt_atTop 0] with N hN hi
    obtain ⟨h2, h3⟩ := pureBetween d (slow ρ N)
    have h4 := hfin N hN hi
    have h5 : energyT .whole (slow ρ N) ≤ energyTPure (slow ρ N) :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top h4 h3) h2
    have h6 : energyTPure (slow ρ N) ≤ energyTDet .whole (slow ρ N) := ENNReal.toReal_mono h4 h3
    rw [one_mul, Real.norm_of_nonneg (sub_nonneg.2 h5),
      Real.norm_of_nonneg (sub_nonneg.2 (h5.trans h6))]
    exact sub_le_sub_right h6 _
  have h2 : (fun N : ℝ => energyTPure (slow ρ N) - (energyB .whole (slow ρ N) +
        N ^ (1 - 2 / d : ℝ) * (expectedCoeff d * energyP .whole ρ +
          mh .whole (potential ρ) (N ^ (-(1 / d) : ℝ)))))
      =o[detAtTop .whole ρ] fun N : ℝ => N ^ (1 - 2 / d : ℝ) :=
    (h1.add ((expansionInN d hd .whole ρ hρ).2.2.1.mono (detAtTop_le .whole ρ))).congr
      (fun N => sub_add_sub_cancel _ _ _) fun _ => rfl
  exact ⟨fun N hN hi => ne_top_of_le_ne_top (hfin N hN hi) (pureBetween d _).2, h2,
    bounds_of_expansion hd hρ (hρ.exists_ne (by omega)) h2⟩

/-- `T_pure(ρ_N) > B(ρ_N)` for `d ≥ 3` and large `N`: it follows from the lower bound in
`PureStates`.  Without hypothesis: `energyB_lt_energyTPure` in `Results/Main.lean`. -/
theorem energyB_lt_energyTPure_of_pureStates (H : PureStates) {d : ℕ} (hd : 3 ≤ d) {ρ : Pos d → ℝ}
    (h : ClassD ρ) : ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → Geom.whole.IntegerMass (slow ρ N) →
      energyB .whole (slow ρ N) < energyTPure (slow ρ N) := by
  obtain ⟨-, -, N₀, h0, h1⟩ := H d (by omega) ρ h
  refine ⟨N₀, h0, fun N hN hi => lt_of_le_of_lt ?_ (h1 N hN hi).1⟩
  have h2 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 0 ≤ energyP .whole (slow ρ N) := ENNReal.toReal_nonneg
  have h4 : 0 ≤ ((d : ℝ) - 3) / (3 * d) := div_nonneg (by linarith) (by positivity)
  linarith [mul_nonneg h4 h3]

/-- **The facts about the definitions.** -/
theorem oneAuxiliary : OneAuxiliary :=
  ⟨classDForms, classDInClass, classDDecay, classDClosed, classDExamples, converseInClassD,
    finiteWhole, limitsMean, upperBoundMeans, pureBetween⟩

/-- **The theorem and its corollaries follow from the main proposition.** -/
theorem oneTargets_of_main (H : MainUpperBound) : OneTargets :=
  ⟨theoremOne_of_main H, orbitalsExist_of_main H, pureStates_of_main H,
    limitPointsWholeDet_of_main H, criterionWholeDet_of_main H, gaussianAndPowerDet_of_main H,
    fishEyeDet_of_main H, converseDet_of_main H converseInClassD, gaussianTwoOrders_of_main H,
    Atomic.expansionAtomicDet_of_main H, Atomic.gaussianAtomicNat_of_main H,
    Atomic.powerAtomicNat_of_main H, uniformBoundsDet_of_main H⟩

/-- The main proposition is a part of the list. -/
theorem oneTargets_iff_main : OneTargets ↔ MainUpperBound :=
  ⟨fun h => main_iff_orbitalsExist.2 h.2.1, oneTargets_of_main⟩

end NextOrder.OneTheorem
