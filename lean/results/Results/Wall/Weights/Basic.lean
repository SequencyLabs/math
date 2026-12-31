import Results.Wall.Defs

/-! The definitions of package A43 (copied from the agreed statements). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- `Σ |ξ|²` over `c` and the spectators in `B(0,6ρ)`. -/
def nearSq (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) (ξ : Fin (n + 2) → Fin 3 → ℂ) : ℝ :=
  (∑ a, ‖ξ 1 a‖ ^ 2) + ∑ j : Fin n,
    (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (spec z j)
      * ∑ a, ‖ξ j.succ.succ a‖ ^ 2

/-- `|∇F|²` in `(c, y)` with the weights ¼, ½. -/
def gradZ {n : ℕ} (F : Pos (n + 2) → ℝ) (z : Pos (n + 2)) : ℝ :=
  ∑ j : Fin (n + 1), wt j.succ * ∑ a, pd F j.succ a z ^ 2

/-- The coefficients `|x|² ω_j`. -/
def carG {n : ℕ} (j : Fin (n + 2)) (z : Pos (n + 2)) : ℝ := ‖z 0‖ ^ 2 * wt j

/-- The field `𝖷 = G ∇φ`. -/
def carX (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : Pos (n + 2) :=
  Fin.cons (-(1 - qq ρ z) • z 0) fun j => WithLp.toLp 2 fun a =>
    ‖z 0‖ ^ 2 * ((1 - qq ρ z) / ell ρ z) * (wt j.succ * pd (ell ρ) j.succ a z)

/-- `𝖾 = G ∇φ · ∇φ`. -/
def carE (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ := ∑ j, carG j z * ∑ a, pd (phi ρ) j a z ^ 2

end Results.Wall
