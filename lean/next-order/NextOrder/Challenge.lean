/-
Challenge file: the main theorems of this project, stated without proofs.

The term after the Thomas-Fermi value of the kinetic energy at fixed density, for mixed states and for
Slater determinants, and the fourth-order term.  The main results are for `d ≥ 2`; for determinants in
the whole space the second term is proved for the class `ClassD` of densities.  Several theorems
say that an expected term is wrong for some densities.

The main results are stated in short form in the namespaces `Plain`, and all results in `Targets`,
`OneTargets`, `FourthTargets` and so on.  The two forms are not word for word the same: for example
`MainPeriodic` uses orbitals of determinants, and the complete form uses projections.
Some complete statements assume the two-sided bound `TwoSidedWith d C`; that such a `C` exists is
`Kinetic.twoSidedHeadline` of the project `../kinetic`.

The proofs are elsewhere in the project.  `lake comparator --paranoid` reads `comparator.json`, builds
the project, and accepts only if every theorem below is proved with exactly this statement and these
definitions, uses no axiom except `propext`, `Classical.choice` and `Quot.sound`, and passes Lean's
kernel and the other proof checkers that come with Lean.  The last section of `README.md` says how to
run it; it does not work in every folder.

Whether the definitions mean what the papers say has to be judged by a reader.  For this the files to
read are this one and the files it imports:

* `NextOrder/Plain/Definitions.lean`: second term, short form
* `NextOrder/OneTheorem/Plain/Definitions.lean`: second term for Slater determinants, short form
* `NextOrder/Fourth/Plain/Definitions.lean`: fourth order, short form
* `NextOrder/Det/Plain/Definitions.lean`: determinants for special densities, short form
* `../kinetic/Kinetic/Statement.lean`: energies in the whole space, for the complete form
* `NextOrder/Statement.lean`: second term, complete form
* `NextOrder/Fourth/Statement.lean`: fourth order, complete form
* `NextOrder/Det/Definitions.lean`: determinants
* `NextOrder/Det/FourthStatement.lean`: fourth order for determinants
* `NextOrder/OneTheorem/Statement.lean`: second term for Slater determinants, complete form

They contain definitions and propositions, no proofs, and import nothing else except Mathlib.
Do not import this file: `NextOrder.lean` does not.
-/
module

public import NextOrder.Plain.Definitions
public import NextOrder.OneTheorem.Plain.Definitions
public import NextOrder.Fourth.Plain.Definitions
public import NextOrder.Det.Plain.Definitions
public import Kinetic.Statement
public import NextOrder.Statement
public import NextOrder.Fourth.Statement
public import NextOrder.Det.Definitions
public import NextOrder.Det.FourthStatement
public import NextOrder.OneTheorem.Statement

set_option autoImplicit false

public section

/-! ### Second term, mixed states (short form) -/

theorem NextOrder.Plain.expectedTermFails : NextOrder.Plain.ExpectedTermFails := sorry

theorem NextOrder.Plain.fishEyeLimitPoints : NextOrder.Plain.FishEyeLimitPoints := sorry

theorem NextOrder.Plain.expansion : NextOrder.Plain.Expansion := sorry

theorem NextOrder.Plain.criterion : NextOrder.Plain.Criterion := sorry

theorem NextOrder.Plain.converseFails : NextOrder.Plain.ConverseFails := sorry

theorem NextOrder.Plain.genericPeriodic : NextOrder.Plain.GenericPeriodic := sorry

theorem NextOrder.Plain.wellDefined : NextOrder.Plain.WellDefined := sorry

/-! ### Second term, Slater determinants (short form) -/

theorem NextOrder.OneTheorem.Plain.mainWhole : NextOrder.OneTheorem.Plain.MainWhole := sorry

theorem NextOrder.OneTheorem.Plain.better : NextOrder.OneTheorem.Plain.Better := sorry

theorem NextOrder.OneTheorem.Plain.alwaysOrbitals : NextOrder.OneTheorem.Plain.AlwaysOrbitals := sorry

theorem NextOrder.OneTheorem.Plain.members : NextOrder.OneTheorem.Plain.Members := sorry

theorem NextOrder.OneTheorem.Plain.gaussians : NextOrder.OneTheorem.Plain.Gaussians := sorry

theorem NextOrder.OneTheorem.Plain.fishEye3 : NextOrder.OneTheorem.Plain.FishEye3 := sorry

theorem NextOrder.OneTheorem.Plain.expansionWhole : NextOrder.OneTheorem.Plain.ExpansionWhole := sorry

theorem NextOrder.OneTheorem.Plain.mainPeriodic : NextOrder.OneTheorem.Plain.MainPeriodic := sorry

theorem NextOrder.OneTheorem.Plain.electrons : NextOrder.OneTheorem.Plain.Electrons := sorry

theorem NextOrder.OneTheorem.Plain.fishElectrons : NextOrder.OneTheorem.Plain.FishElectrons := sorry

/-! ### Fourth order (short form) -/

theorem NextOrder.Fourth.Plain.gaussianDensities : NextOrder.Fourth.Plain.GaussianDensities := sorry

theorem NextOrder.Fourth.Plain.gaussianElectrons : NextOrder.Fourth.Plain.GaussianElectrons := sorry

theorem NextOrder.Fourth.Plain.parallelRods : NextOrder.Fourth.Plain.ParallelRods := sorry

theorem NextOrder.Fourth.Plain.discs : NextOrder.Fourth.Plain.Discs := sorry

theorem NextOrder.Fourth.Plain.oneCoordinate : NextOrder.Fourth.Plain.OneCoordinate := sorry

/-! ### Determinants: finite energy, and special densities (short form) -/

theorem NextOrder.Det.Plain.detFinite : NextOrder.Det.Plain.DetFinite := sorry

theorem NextOrder.Det.Plain.detPowerFails : NextOrder.Det.Plain.DetPowerFails := sorry

theorem NextOrder.Det.Plain.detGaussian : NextOrder.Det.Plain.DetGaussian := sorry

theorem NextOrder.Det.Plain.detElectrons : NextOrder.Det.Plain.DetElectrons := sorry

/-! ### Second term, mixed states: all results, and facts about the definitions -/

theorem NextOrder.targets : NextOrder.Targets := sorry

theorem NextOrder.auxiliary : NextOrder.Auxiliary := sorry

/-! ### Fourth order: all results, and facts about the definitions -/

theorem NextOrder.Fourth.fourthTargets : NextOrder.Fourth.FourthTargets := sorry

theorem NextOrder.Fourth.fourthAuxiliary : NextOrder.Fourth.FourthAuxiliary := sorry

theorem NextOrder.Fourth.fourthDetTargets : NextOrder.Fourth.FourthDetTargets := sorry

theorem NextOrder.Fourth.fourthDetAuxiliary : NextOrder.Fourth.FourthDetAuxiliary := sorry

/-! ### Slater determinants: all results, and facts about the definitions -/

theorem NextOrder.detWholeTargets : NextOrder.DetWholeTargets := sorry

theorem NextOrder.detPeriodicTargets : NextOrder.DetPeriodicTargets := sorry

theorem NextOrder.detAuxiliary : NextOrder.DetAuxiliary := sorry

theorem NextOrder.OneTheorem.oneTargets : NextOrder.OneTheorem.OneTargets := sorry

theorem NextOrder.OneTheorem.oneAuxiliary : NextOrder.OneTheorem.OneAuxiliary := sorry

end
