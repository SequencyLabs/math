module

public import D69N.Foundations.Dilation

/-!
# The reduction to one statement in hartree units

The headline (the negation of the conjecture in the units of both papers, in all the readings of
`D69N/Statement.lean`) follows from `WitnessHartree`, a statement in hartree units only: two
nonempty systems of protons for which moving one electron from the first to the second strictly
lowers the sum of the two ground energies. The bridge between the units is the dilation law
`S6_holds`, so no hypothesis other than the witness is left. `WitnessHartree` is not proved in this
file; its proof is `D69N.witnessHartree` in `D69N/Route/Final.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

/-- The hartree witness implies the negation of the conjecture in both papers' units. -/
theorem headline_of_witnessHartree (h : WitnessHartree) : Headline :=
  h.headline S6_holds

/-- The hartree witness implies the headline in all the readings of `D69N/Statement.lean`. -/
theorem headlineAllReadings_of_witnessHartree (h : WitnessHartree) : HeadlineAllReadings :=
  (h.strongHeadline S6_holds).headlineAllReadings

/-- The hartree witness yields strict violations by systems of protons in both papers' units. -/
theorem strongHeadline_of_witnessHartree (h : WitnessHartree) : StrongHeadline :=
  h.strongHeadline S6_holds

end D69N
