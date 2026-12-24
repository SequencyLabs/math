module

public import NextOrder.OneTheorem.Defs

/-!
# The explicit functions of Lemma 1 (Section 5.1)

All functions depend on `ρ`, `h` and the side `ℓ` of the torus.

* `tauC = τ₀(M_ρ/M₀)`: `1` on `Ω = {M_ρ ≥ M₀}`, `0` where `M_ρ ≤ M₀/2`;
* `zetC = ∏ η(x_i/ℓ)`: `1` for `|x_i| ≤ 9ℓ/16`, `0` if some `|x_i| ≥ 5ℓ/8`.  A product of cut-off
  functions of the coordinates replaces the function of a smooth norm in `PROOF.md`; what is used is
  that `zetC` decreases along rays and `|x||∇ζ| ≤ C |x·∇ζ|`;
* `rayInt g x = ∫_0^∞ g(sx) s^{d-1} ds`, homogeneous of degree `-d`;
* `vpi`, (5.1): the mass that a ray carries outside `Ω`, spread out evenly in `log|x|`;
* `f1 = τρ + ϖ(1-τ)ζ⟨x⟩^{-d}` and `ftor = ∑_a f1(x + ℓa)`: the density on the torus;
* `thF`, `Fmap x = thF x • x`: the map of (5.5), which takes `ρ dx` to `f1 dy` along each ray.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- `τ₀(M_ρ/M₀)`, with `τ₀ = 0` on `(-∞,1/2]` and `τ₀ = 1` on `[1,∞)`. -/
def tauC (ρ : Pos d → ℝ) (h : ℝ) (x : Pos d) : ℝ :=
  Real.smoothTransition (2 * (Mr ρ x / M0 d h) - 1)

/-- The cut-off function of the cell: `1` if all `|x_i| ≤ 9ℓ/16`, `0` if some `|x_i| ≥ 10ℓ/16`. -/
def zetC (ℓ : ℝ) (x : Pos d) : ℝ := ∏ i, Real.smoothTransition (10 - 16 * |x i| / ℓ)

/-- `∫_0^∞ g(sx) s^{d-1} ds`. -/
def rayInt (g : Pos d → ℝ) (x : Pos d) : ℝ := ∫ s in Ioi (0 : ℝ), g (s • x) * s ^ (d - 1)

/-- The function `ϖ` of (5.1).  It depends on the direction of `x ≠ 0` only. -/
def vpi (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) : ℝ :=
  rayInt (fun y => (1 - tauC ρ h y) * ρ y) x /
    rayInt (fun y => (1 - tauC ρ h y) * zetC ℓ y * (jb y ^ d)⁻¹) x

/-- `f₁ = τρ + ϖ(1-τ)ζ⟨x⟩^{-d}`. -/
def f1 (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) : ℝ :=
  tauC ρ h x * ρ x + vpi ρ h ℓ x * (1 - tauC ρ h x) * zetC ℓ x * (jb x ^ d)⁻¹

/-- The density on the torus, `f(x) = ∑_a f₁(x + ℓa)`.  The sum is finite. -/
def ftor (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) : ℝ :=
  ∑' a : Fin d → ℤ, f1 ρ h ℓ (x + latticeVec ℓ a)

/-- `θ(x)` of (5.5): `∫_1^∞ ρ(sx) s^{d-1} ds = ∫_{θ(x)}^∞ f₁(sx) s^{d-1} ds`; the smallest such
number `≥ 0`, and `1` for `x = 0`. -/
def thF (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) : ℝ :=
  if x = 0 then 1 else sInf {θ : ℝ | 0 ≤ θ ∧ ∫ s in Ioi θ, f1 ρ h ℓ (s • x) * s ^ (d - 1) ≤
    ∫ s in Ioi (1 : ℝ), ρ (s • x) * s ^ (d - 1)}

/-- `F₁(x) = θ(x) x`. -/
def Fmap (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) : Pos d := thF ρ h ℓ x • x

end NextOrder.OneTheorem.Upper
