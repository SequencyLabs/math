/-
The interface between the rounds of the proof of the sharp bound: definitions only.
-/
module

public import Determinant.State

/-!
# Rounds

The proof of the sharp bound alternates between states (`IsState`, fractional occupation numbers,
exact density `ρ`) and `N` exactly orthonormal functions `S` whose density `ρ (1 + e)` is almost
right (`IsRound`).  All constants depend on the dimension only.

* `errJ N ρ G = ∫ |∇√ρ|² + N^(-2/3) B 1 ρ` is the allowed error.
* `frac lam = ∑ lam i (1 - lam i)` counts the fractional occupation numbers.
* `slackMoment` is a high moment of the relative slack density, scaled with `frac lam`.
* `mixAngle` is the angle by which `S` is mixed with an auxiliary field where `S` is not exact.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

/-- `ρ` is a measurable density of mass `N` with `√ρ ∈ H¹`, and `G = ∇√ρ`. -/
structure IsData (N : ℕ) (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : Prop where
  measurable : Measurable ρ
  admissible : Admissible ρ G
  mass : ∫ x, ρ x = N

/-- The allowed error `∫ |∇√ρ|² + N^(-2/3) B 1 ρ`. -/
def errJ (N : ℕ) (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : ℝ :=
  (∑ j, ∫ x, G j x ^ 2) + (N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ

/-- `∑ lam i (1 - lam i)`. -/
def frac {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∑ i, lam i * (1 - lam i)

/-- `(frac lam)^(-6) ∫ ρ (|slack|² / ρ)^12`. -/
def slackMoment {n : ℕ} (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) : ℝ :=
  (frac lam)⁻¹ ^ 6 * ∫ x, ρ x * (‖slack lam W x‖ ^ 2 / ρ x) ^ 12

/-- The angle `min (π/2) (4 √(|e| + f))`. -/
def ang (e f : ℝ) : ℝ := min (Real.pi / 2) (4 * √(|e| + f))

/-- The angle at the point `x`, for the relative error `e` and the relative slack `k`. -/
def mixAngle (N : ℕ) (e k : Rd d → ℝ) (x : Rd d) : ℝ :=
  ang (e x) (k x + (N : ℝ) ^ (-(2 : ℝ) / 3))

/-- `N` orthonormal functions `S` with density `ρ (1 + e)`, energy `B 1 ρ + A errJ`, and control of
the error `e` and of the relative slack `k` of the state from which `S` was made. -/
structure IsRound (A : ℝ) (N : ℕ) (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ) (X : ℝ)
    (S : Rd d → Vec N) (e k : Rd d → ℝ) : Prop where
  measurable : Measurable S
  measurable_e : Measurable e
  measurable_k : Measurable k
  memLp : MemLp S 2 volume
  gram : ∀ a b : Vec N, ∫ x, ⟪a, S x⟫_ℝ * ⟪b, S x⟫_ℝ = ⟪a, b⟫_ℝ
  k_nonneg : ∀ x, 0 ≤ k x
  k_le_one : ∀ x, k x ≤ 1
  e_ge : ∀ x, -1 ≤ e x
  e_zero : ∀ x, ρ x = 0 → e x = 0
  norm_sq : ∀ x, ‖S x‖ ^ 2 = ρ x * (1 + e x)
  energy_le : energy S ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G)
  /-- the potential energy of the error -/
  pot_int : Integrable fun x => ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + k x))
  pot_le : ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + k x)) ≤ A * errJ N ρ G
  /-- a high moment of the error -/
  moment_int : Integrable fun x => ρ x * (|e x| + k x) ^ 12
  moment_le : ∫ x, ρ x * (|e x| + k x) ^ 12 ≤ A * X
  /-- the price of mixing two fields with the angle `mixAngle` -/
  cost : ∀ (m : ℕ) (f : Rd d → Vec m), MemLp f 2 volume → (∀ x, ‖f x‖ ≤ √(ρ x)) →
    energy (fun x => Real.cos (mixAngle N e k x) • f x) +
      energy (fun x => Real.sin (mixAngle N e k x) • f x) ≤
        energy f + ENNReal.ofReal (A * errJ N ρ G)

end Determinant
