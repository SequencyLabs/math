import Results.Exchange.Definitions

/-!
Challenge file: the theorem on the exchange splitting of hydrogen atoms, stated without a proof.

The proof is in `Results/Exchange/Main.lean`.  `lake comparator --paranoid` accepts only if the theorem
is proved with exactly this statement and these definitions, uses no axiom except `propext`,
`Classical.choice` and `Quot.sound`, and passes Lean's kernel and the other proof checkers that come
with Lean.

Whether the definitions mean what the text says has to be judged by a reader.  The files to read are
`Results/Exchange/Definitions.lean` and `D69N/Statement.lean` (both without proofs of the claims), besides
the definitions of Mathlib.  The comparator itself trusts the imported files of this list and the Lake
configuration; run it on a clean copy and not as a privileged user.
Do not import this file.
-/

theorem Results.Exchange.target : Results.Exchange.Target := sorry
