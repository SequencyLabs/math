module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.Dynamics.ExpMap

/-!
# Definitions for the compactness at the Fermi level (Section 7)

For a potential `W` on `ℝ^d` all orbits here are orbits of `|p|² - W(x)`, and "energy 0" is the
shell `|p|² = W(x)`.

* `expR W r y w`: the position at the time `|w|` of the orbit that starts at `y` with the momentum
  `r w/|w|`.  For `r = √W(y)` it is `Dyn.expMap W y w`.
* `IsLog W R s lg`: `s` is so small that `expR W r y` is anti-Lipschitz on the ball `|w| < s` for
  `|y| ≤ R` and `√W(y)/2 ≤ r ≤ 2√W(y)`, and `lg y x` is the inverse of `Dyn.expMap W y` there: the
  orbit of energy `0` from `y` to `x` starts in the direction `lg y x` and arrives at the time
  `|lg y x| < s`.  If there is no such orbit, or `x = y`, then `lg y x = 0`.
* `Th W lg y x`: its action `∫ 2|p|² dt`; `Iv W V lg y x`: the integral of `V` over it.
* `Dk`: the kernel of `(2π)⁻¹ ∫ w(t) e^{itH/h} dt`, times `h^{(d-1)/2}`; `Fk`: the part of it that
  belongs to the momentum `ξ` at `y`, with the normalisation of `Fh`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- The position at the time `|w|` of the orbit of `|p|² - W(x)` that starts at `y` with the
momentum `r w/|w|` (and `y` for `w = 0`). -/
def expR (W : Pos d → ℝ) (r : ℝ) (y w : Pos d) : Pos d := (flow W ‖w‖ (y, (r / ‖w‖) • w)).1

theorem expR_sqrt (W : Pos d → ℝ) (y w : Pos d) : expR W √(W y) y w = Dyn.expMap W y w := rfl

/-- The point `(y, √W(y) w/|w|)` of the energy shell. -/
def dirz (W : Pos d → ℝ) (y w : Pos d) : Phase d := (y, (√(W y) / ‖w‖) • w)

/-- **Short orbits.**  See the header. -/
structure IsLog (W : Pos d → ℝ) (R s : ℝ) (lg : Pos d → Pos d → Pos d) : Prop where
  pos : 0 < s
  le_one : s ≤ 1
  anti : ∀ y, ‖y‖ ≤ R → ∀ r, √(W y) / 2 ≤ r → r ≤ 2 * √(W y) →
    ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s,
      r * ‖w - w'‖ ≤ ‖expR W r y w - expR W r y w'‖
  meas : Measurable (Function.uncurry lg)
  inv : ∀ y, ‖y‖ ≤ R → ∀ w ∈ Metric.ball (0 : Pos d) s, lg y (Dyn.expMap W y w) = w
  out : ∀ y x, (R < ‖y‖ ∨ ∀ w ∈ Metric.ball (0 : Pos d) s, Dyn.expMap W y w ≠ x) → lg y x = 0

/-- The action of the short orbit of energy `0` from `y` to `x`. -/
def Th (W : Pos d → ℝ) (lg : Pos d → Pos d → Pos d) (y x : Pos d) : ℝ :=
  act W ‖lg y x‖ (dirz W y (lg y x))

/-- The integral of `V` over the short orbit of energy `0` from `y` to `x`, with respect to time. -/
def Iv (W V : Pos d → ℝ) (lg : Pos d → Pos d → Pos d) (y x : Pos d) : ℝ :=
  orbInt W V (dirz W y (lg y x)) ‖lg y x‖

/-- `h^{(d-1)/2} ⟨f₁(hD)δ_x, (2π)⁻¹ ∫ w(t) e^{itH/h} dt f₂(hD)δ_y⟩`, `H = m(hD) - U`.  For `w = F^`
this is `h^{(d-1)/2} wker h m U χ F x y` (if `f₁ = f₂ = χ`). -/
def Dk (h : ℝ) (m U : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) (w : ℝ → ℂ) (x y : Pos d) : ℂ :=
  ((h ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, w t * ⟪pt h x f₁, Ug h m U t (pt h y f₂)⟫_ℂ)

/-- The part of `Dk` that belongs to the packet at `(y,ξ)`:
`h^{-1/2+d/4} ∫ w(t) ⟨f₁(hD)δ_x, e^{itH/h} f₂(hD)U_{(y,ξ)}g₀⟩ dt`, `g₀` the Gaussian.  One has
`∫ Fk dξ = (2π)^{d+1} h^{d/2} Dk` (package C3). -/
def Fk (h : ℝ) (m U : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) (w : ℝ → ℂ) (x y ξ : Pos d) : ℂ :=
  ((h ^ (-(1 / 2 : ℝ) + d / 4) : ℝ) : ℂ) *
    ∫ t : ℝ, w t * ⟪pt h x f₁, Ug h m U t (pkf h (y, ξ) f₂ (gau0 0))⟫_ℂ

end NextOrder.OneTheorem.Upper
