module

public import NextOrder.Defs

/-!
# Definitions for the variational argument per cell

* `Asm.LatComm`, `Asm.Represents`: operators that commute with the lattice translations, and
  operators `P` with `(Pw)(x) = ⟨e_x, w⟩` (node A01 of ASSEMBLY);
* `Asm.orbitTerm`: the contribution of the closed orbits to the energy (A16).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open Kinetic (Pos)
open scoped InnerProductSpace

namespace NextOrder

variable {d : ℕ}

namespace Asm

/-- `B` commutes with the lattice translations. -/
def LatComm {A : Type} [AddCommGroup A] (v : A →+ Pos d) (B : L2 d →L[ℂ] L2 d) : Prop :=
  ∀ a f, B (Kinetic.shift (v a) f) = Kinetic.shift (v a) (B f)

/-- `(Pw)(x) = ⟨e_x, w⟩` with a continuous family of vectors that is compatible with the lattice. -/
structure Represents {A : Type} [AddCommGroup A] (v : A →+ Pos d) (P : L2 d →L[ℂ] L2 d)
    (e : Pos d → L2 d) : Prop where
  ae_eq : ∀ w, P w =ᵐ[volume] fun x => ⟪e x, w⟫_ℂ
  covariant : ∀ a x, e (x + v a) = Kinetic.shift (v a) (e x)
  continuous : Continuous e

/-- `X_η(h) = ½ (2π)^{-d} ∫_𝒵 ω² 𝖡₂^η(α_h - V̄/ω) dσ`, so that `J_h^η(V) = X_η - ½ ∫ n₀V²`. -/
def orbitTerm (Λ : ℝ) (W : Pos d → ℝ) (κ : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) : ℝ :=
  1 / 2 * (cPi d * ∫ z in closedPts W, frequency W z ^ 2 * bernS bern2 κ (frequency W z)
    (phase W h z - orbitMean W V z / frequency W z) ∂liouville (.periodic Λ) W)

end Asm

end NextOrder
