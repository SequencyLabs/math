/-
Challenge file: the main theorems of this project, stated without proofs.

Upper bounds for the kinetic energy of Slater determinants with a prescribed density, with constants
that do not depend on the number of particles, for `d ≥ 2`; the leading order for slowly varying
densities; and for `d ≥ 3` a two-sided bound and a rate.

`slaterInf` is an infimum in `[0,∞]`, and `toReal` sends `∞` to `0`.  Nothing is hidden by this: for
the densities below (in `leadingOrder_dilate` as soon as `λ_j > 0`), `Determinant.sharpHeadline` gives
a determinant with finite kinetic energy.

The proofs are elsewhere in the project.  `lake comparator --paranoid` reads `comparator.json`, builds
the project, and accepts only if every theorem below is proved with exactly this statement and these
definitions, uses no axiom except `propext`, `Classical.choice` and `Quot.sound`, and passes Lean's
kernel and the other proof checkers that come with Lean.  The last section of `README.md` says how to
run it; it does not work in every folder.

Whether the definitions mean what the papers say has to be judged by a reader.  For this the files to
read are this one and the files it imports:

* `../kinetic/Kinetic/Textbook/Statement.lean`: weak gradients, admissible densities, the Thomas-Fermi energy `B`
* `Determinant/Statement.lean`: Slater determinants and the two bounds
* `Determinant/SecondStatement.lean`: the two bounds stated again with Mathlib only, kinetic energy `-½Δ`

They contain definitions and propositions, no proofs, and import nothing else except Mathlib.
Do not import this file: `Determinant.lean` does not.
-/
module

public import Kinetic.Textbook.Statement
public import Determinant.Statement
public import Determinant.SecondStatement

set_option autoImplicit false

public section

/-! ### The bound with a tolerance and the sharp bound -/

theorem Determinant.toleranceHeadline : Determinant.ToleranceHeadline := sorry

theorem Determinant.sharpHeadline : Determinant.SharpHeadline := sorry

/-! ### The same bounds, stated with Mathlib only.  In the first one the constant may depend on `q`. -/

theorem Determinant.PC5584.statement_holds : Determinant.PC5584.Statement := sorry

theorem Determinant.PC5584.sharpStatement_holds : Determinant.PC5584.SharpStatement := sorry

/-! ### Slowly varying densities -/

open MeasureTheory Filter Kinetic.Textbook Determinant
open scoped ENNReal Topology

variable {d q : ℕ}

/-- **Leading order.**  Let `d ≥ 2` and let `ρ_j` be admissible densities of integer mass
`N_j ≥ 1` with gradients `G_j = ∇√ρ_j`.  If the gradient term divided by `B q ρ_j` tends to `0`,
then the least kinetic energy of Slater determinants with density `ρ_j`, divided by `B q ρ_j`, tends
to `1`.  For every `j` the least energy is finite and `B q ρ_j` is positive. -/
theorem Determinant.leadingOrder (hd : 2 ≤ d) (hq : 1 ≤ q) {N : ℕ → ℕ} {ρ : ℕ → Rd d → ℝ}
    {G : ℕ → Fin d → Rd d → ℝ} (hN : ∀ j, 1 ≤ N j) (h : ∀ j, Admissible (ρ j) (G j))
    (hm : ∀ j, ∫ x, ρ j x = N j)
    (h0 : Tendsto (fun j => (∑ i, ∫ x, G j i x ^ 2) / B q (ρ j)) atTop (𝓝 0)) :
    Tendsto (fun j => (slaterInf q (N j) (ρ j)).toReal / B q (ρ j)) atTop (𝓝 1) ∧
      (∀ j, slaterInf q (N j) (ρ j) ≠ ⊤) ∧ ∀ j, 0 < B q (ρ j) := sorry

/-- **Leading order for a dilated density.**  Let `d ≥ 2`, let `ρ` be an admissible density with
`∫ ρ > 0`, and let `λ_j → ∞` be real numbers for which `λ_j ∫ ρ = N_j` is an integer.  Then the
least kinetic energy of Slater determinants with density `x ↦ ρ(λ_j^(-1/d) x)`, divided by `λ_j`,
tends to `B q ρ`. -/
theorem Determinant.leadingOrder_dilate (hd : 2 ≤ d) (hq : 1 ≤ q)
    {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) (hρ : 0 < ∫ x, ρ x) {lam : ℕ → ℝ} {N : ℕ → ℕ}
    (hlam : Tendsto lam atTop atTop) (hN : ∀ j, lam j * ∫ x, ρ x = N j) :
    Tendsto (fun j => (slaterInf q (N j) (fun x => ρ (lam j ^ (-(1 : ℝ) / d) • x))).toReal / lam j)
      atTop (𝓝 (B q ρ)) := sorry

/-- **Two-sided bound** for `d ≥ 3`: the least kinetic energy of Slater determinants with density
`ρ` differs from `B q ρ` by at most `C ∫ |∇√ρ|²`, with `C` depending on `d` only. -/
theorem Determinant.abs_slaterInf_sub_le (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
      ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
        |(slaterInf q N ρ).toReal - B q ρ| ≤ C * ∑ j, ∫ x, G j x ^ 2 := sorry

/-- **Leading order with a rate.**  Let `d ≥ 3`.  There is `C`, depending on `d` only, such that for
all `q ≥ 1`, all admissible densities `ρ` with `∫ ρ > 0` and all real `λ > 0` with `λ ∫ ρ = N` an
integer the least kinetic energy of Slater determinants with density `x ↦ ρ(λ^(-1/d) x)` is finite
and, divided by `λ`, differs from `B q ρ` by at most `C λ^(-2/d) ∫ |∇√ρ|²`. -/
theorem Determinant.leadingOrder_rate (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G →
      0 < ∫ x, ρ x → ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, lam * ∫ x, ρ x = N →
        slaterInf q N (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x)) ≠ ⊤ ∧
        |(slaterInf q N (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x))).toReal / lam - B q ρ| ≤
          C * (lam ^ (-(2 : ℝ) / d) * ∑ j, ∫ x, G j x ^ 2) := sorry

end
