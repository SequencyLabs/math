import Results.Wall.PairDeriv.Main12
import Results.Wall.PairDeriv.Dell2

/-! Package A41 "PairDeriv": Lemma 9.1, the derivatives of the potential of the pair. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- The derivative in `x` of the potential is bounded by the form (Lemma 9.1 (i)). -/
theorem pair_dx {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u) (v : E3 → E3),
      Measurable v → (∀ x, ‖v x‖ ≤ 1) → ∀ w : ZState r n,
        (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
          |∑ l, ∫ z, deriv (fun t : ℝ => wpot A.mol (z 0 + t • v (z 0)) (z 1) (spec z)) 0
            * ‖w.w l z‖ ^ 2| ≤ C * A.q id w :=
  PD.dx_bound hρ hK

/-- `W(x) - W(0)` is of second order, relative to the form at `0` (Lemma 9.1 (iii)). -/
theorem pair_even {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u) (r₀ : ℝ),
      0 < r₀ → r₀ ≤ ρ → ∀ w w' : ZState r n,
        (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ r₀ ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
        (∀ l z, w'.w l z ≠ 0 → ‖z 0‖ ≤ r₀ ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
          ‖∑ l, ∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
              * (starRingEnd ℂ (w.w l z) * w'.w l z)‖
            ≤ C * r₀ ^ 2 * Real.sqrt (A.q (fun _ => 0) w) * Real.sqrt (A.q (fun _ => 0) w') :=
  PD.even_bound hρ hK

/-- The vector field `A∇ℓ` in the variables `(c, y)`; the component `x` is 0. -/
def ellField (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : Pos (n + 2) :=
  Fin.cons 0 fun j => WithLp.toLp 2 fun a => wt j.succ * pd (ell ρ) j.succ a z

/-- The derivative of the potential along `A∇ℓ` is bounded by the form (Lemma 9.1 (ii)). -/
theorem pair_dell {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) (hR : 6 * ρ ≤ R) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u)
      (w : ZState r n), (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ ρ ∧ 0 < ell ρ z) →
        |∑ l, ∫ z, deriv (fun t : ℝ => zpot A.mol A.E ((z + t • ellField ρ z) 0)
            ((z + t • ellField ρ z) 1) (spec (z + t • ellField ρ z))) 0 * ‖w.w l z‖ ^ 2|
          ≤ C * A.q id w :=
  PD.dell_bound hρ hK hR

end Results.Wall
