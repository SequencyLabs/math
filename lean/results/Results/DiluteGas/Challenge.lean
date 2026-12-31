import Results.DiluteGas.Definitions

/-!
Challenge file: the two theorems on the dilute electron gas, stated without proofs.

The proofs are in `Results/DiluteGas/Main.lean`.  `lake comparator --paranoid` accepts only if both
theorems are proved with exactly these statements and definitions, use no axiom except `propext`,
`Classical.choice` and `Quot.sound`, and pass Lean's kernel and the other proof checkers that come
with Lean.

Whether the definitions mean what the text says has to be judged by a reader.  The files to read are
`Results/DiluteGas/Definitions.lean` (no proofs) and, for four short definitions, `D69N/Statement.lean`.
Do not import this file.
-/

theorem Results.DiluteGas.target : Results.DiluteGas.Target := sorry

theorem Results.DiluteGas.finiteTarget : Results.DiluteGas.FiniteTarget := sorry
