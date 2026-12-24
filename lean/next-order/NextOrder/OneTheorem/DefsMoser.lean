module

public import NextOrder.OneTheorem.Defs

/-!
# Definitions for Sections 9 and 10

* `TMap ℓ w φ'`: `ψ = id - w` is a diffeomorphism of `ℝ^d` that commutes with the lattice `ℓℤ^d`,
  and `φ'` is its inverse. (`φ'` is the map `phi` of `PROOF.md`.)
* `kinD h u`: the kinetic energy density `h^{d+2} ∑_i |∇u_i|²`.
* `vT f g φ' u`: the orbitals after the map, `v_i = f^{1/2} (u_i/g^{1/2}) ∘ φ'`, where `g` is `h^d`
  times the density of the `u_i`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- `ψ = id - w` is a diffeomorphism of the torus of side `ℓ` with the inverse `φ'`. -/
structure TMap (ℓ : ℝ) (w φ' : Pos d → Pos d) : Prop where
  smooth : ContDiff ℝ ∞ w
  per : Geom.Invariant w (.periodic ℓ)
  smooth' : ContDiff ℝ ∞ φ'
  left : ∀ y, φ' (y - w y) = y
  right : ∀ x, φ' x - w (φ' x) = x

/-- The kinetic energy density `h^{d+2} ∑_i |∇u_i|²`. -/
def kinD (h : ℝ) {n : ℕ} (u : Fin n → Pos d → ℂ) (x : Pos d) : ℝ :=
  h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (u i) x (eb a)‖ ^ 2

/-- The orbitals after the map: `v_i(x) = (f(x)/g(φ'x))^{1/2} u_i(φ'x)`. -/
def vT (f g : Pos d → ℝ) (φ' : Pos d → Pos d) {n : ℕ} (u : Fin n → Pos d → ℂ) (i : Fin n)
    (x : Pos d) : ℂ :=
  ((√(f x / g (φ' x)) : ℝ) : ℂ) * u i (φ' x)

end NextOrder.OneTheorem.Upper
