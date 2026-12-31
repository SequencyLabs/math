import Results.Wall.Definitions

/-!
Challenge file: the theorem that few Slater determinants cannot describe a low-energy state of a large
molecule, stated without a proof.

The proof is in `Results/Wall/Main.lean`.  `lake comparator --paranoid` accepts only if the theorem
is proved with exactly this statement and these definitions, uses no axiom except `propext`,
`Classical.choice` and `Quot.sound`, and passes Lean's kernel and the other proof checkers that come
with Lean.

Whether the definitions mean what the text says has to be judged by a reader.  The files to read are
`Results/Wall/Definitions.lean` and, for the molecules, the wavefunctions and the operator,
`D69N/Statement.lean` and `D69N/Spectrum/PaperOperator.lean`, besides the definitions of Mathlib.  The
comparator itself trusts the imported files of this list and the Lake configuration; run it on a clean
copy and not as a privileged user.
Do not import this file.
-/

theorem Results.Wall.target : Results.Wall.Target := sorry
