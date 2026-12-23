module

public import NextOrder.Results.FishEye
public import NextOrder.Sphere.Link
public import NextOrder.Stub.R8

/-!
# All results

* `targets : Targets`: all results of the paper that `NextOrder/Statement.lean` states;
* `auxiliary : Auxiliary`: the facts that give the definitions their meaning;
* `exists_twoSidedWith`: Theorem 3.1 of the paper, so that `Locality`, `LocalityPeriodic` and
  `PerCellBound`, which hold for every constant `C` with `TwoSidedWith d C`, are not empty.

The modules `NextOrder/Stub/*.lean` were interfaces while the proof was being written.  Now each of
them only imports the modules that contain the proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace NextOrder

/-- **All results of the paper.** -/
theorem targets : Targets :=
  ⟨expectedTermFails, elementaryCounterexample, locality, cutDensityDecay, cutDensityTails,
    gaussianCounterexample, loopsAreClosedOrbits, returnMap, signExponentWellDefined,
    Dyn.signExponentMetaplectic, closedOrbitWeight, functionalJ_properties, expansion, expansionInN,
    localityPeriodic, limitPointsBounds, onePhase, gaussianAndPower, fishEyeLimitPoints,
    fishEyeFamilies, criterion, criterionConsequences, genericPeriodic, converseFails,
    criterionIntro⟩

/-- **The facts about the definitions.** -/
theorem auxiliary : Auxiliary :=
  ⟨flowWellPosed, orbitMeasurable, liouvilleMeasure, liouvilleIsDelta, finiteEnergies, perCellBound,
    constantDensity, scalingRelations, functionalWellDefined⟩

/-- **Theorem 3.1** (two-sided bound), from the first project. -/
theorem exists_twoSidedWith {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, TwoSidedWith d C := by
  obtain ⟨C, hC⟩ := Kinetic.twoSidedHeadline d hd
  exact ⟨C, fun ρ hρ => (hC 1 le_rfl ρ hρ).2.2.2⟩

end NextOrder
