/-
D69N formalization, the route to `WitnessHartree`: the assembly.  The two fragments and the polar
unit imply the witness, and with the reduction of `D69N/Reduction.lean` the headline.
-/
module

public import D69N.Reduction
public import D69N.Route.Statements

/-!
# Assembly (node S8)

`WitnessHartree` follows from `C11_PolarUnit`, `S5_FragmentA` and `S7_FragmentB`, which are visible
hypotheses here. They are proved elsewhere (`D69N/Route/Link.lean`); `D69N/Route/Final.lean` puts
everything together.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

/-- **S8, assembly.**  Fragment A loses an electron at a cost of at most `1/2 - 3/10 + 1/100`,
fragment B gains at least `3/10 - 1/100` by an additional electron; the sum is at most `-8/100 < 0`.
The three hypotheses are nodes of the route. -/
theorem witnessHartree_of_nodes (hP : C11_PolarUnit) (hA : S5_FragmentA) (hB : S7_FragmentB) :
    WitnessHartree := by
  obtain ⟨S, hS, N, hN, h1⟩ := hA hP (1 / 100) (by norm_num)
  obtain ⟨T, hT, h2⟩ := hB hP (1 / 100) (by norm_num)
  refine ⟨ofFinset S, ofFinset T, ofFinset_valid S, ofFinset_valid T, Finset.card_pos.2 hS,
    Finset.card_pos.2 hT, fun _ => rfl, fun _ => rfl, N, T.card + 1,
    by rw [ofFinset_totalCharge, hN], by rw [ofFinset_totalCharge], ?_⟩
  rw [ofFinset_totalCharge, ofFinset_totalCharge]
  simp only [gsE] at h1 h2
  linarith

/-- The headline in all readings of `D69N/Statement.lean`, from the same three nodes. -/
theorem headline_of_nodes (hP : C11_PolarUnit) (hA : S5_FragmentA) (hB : S7_FragmentB) :
    HeadlineAllReadings :=
  headlineAllReadings_of_witnessHartree (witnessHartree_of_nodes hP hA hB)

end D69N
