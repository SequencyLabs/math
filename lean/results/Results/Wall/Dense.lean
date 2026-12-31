import Results.Wall.Dense.Exists
import Results.Wall.Dense.Filter

/-! Package A49 "Dense": countably many tests are dense, and what a filter sees.

* `Dense/Abstract.lean`: Bessel's identity for a Hilbert-space valued field, forms of sandwiches.
* `Dense/Residual.lean`: the field with the modes removed; its behaviour under `Γ` and `a(u)`.
* `Dense/Filter.lean`: the lower bound for `⟨φ, 𝖬 φ⟩`.
* `Dense/Smooth.lean`: smooth orbitals are dense; Gram-Schmidt is continuous.
* `Dense/Exists.lean`: the dense sequence of tests. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- There is a sequence of tests that is dense. -/
theorem exists_dense {ρ : ℝ} (hρ : 0 < ρ) : ∃ T : ℕ → Test ρ, DenseTests T :=
  DenseAux.exists_dense hρ

/-- The lower bound for the expectation of `𝖬` in terms of what is seen outside the window. -/
theorem filter_ge {ρ : ℝ} (T : Test ρ) {n : ℕ} (φ : Sec (n + 2)) :
    Real.log 2 / 8 * ‖out (win ρ 0) n (∑ i, two (T.f i) (T.g i) φ)‖ ^ 2
        - Real.log (3 / 2) * ((∑ i, ∑ l, ‖out (win ρ 0) n (two (T.f i) (T.g l) φ)‖ ^ 2)
          + 64 * (avg (cnt (win ρ 0)) (wf φ) - ((T.modes 0).map fun w => ‖ann w φ‖ ^ 2).sum))
      ≤ (inner ℂ φ (T.op 0 (n + 2) φ) : ℂ).re :=
  DenseAux.filter_ge T φ

end Results.Wall
