module

public import NextOrder.Statement

/-!
# Definitions for Theorem G (Gaussian densities)

Plan: `notes/plan4/GAUSS-A.md`; repairs: `notes/plan4/REPAIRS.md` and `reviews/PLAN4-gauss.md`.

`s = 1/ħ`, `ν = l + (d-2)/2`, `L = ν/s`, `λ = L²`, `κ` = minus the energy, `τ = r²`.  The radial
equation in `y = log r` is `ħ² v'' = p v` with `p = λ + κ τ - τ e^{-τ}`; the regular solution is
`v = τ^{ν/2} φ(τ)` with an entire function `φ`.

The periods are integrals over the path `C_X`: from `X` up to `X + π i`, left to `-2 + π i`, down to
`-2`.  On this path `√p := τ √(p/τ²)` with the principal root.

Two short names occur twice in the project.  `Gauss.act` is the radial action `I(κ,λ)`, and
`NextOrder.act` is the action of a closed orbit.  `Gauss.mult d l` is the number of spherical
harmonics of degree `l`, and `NextOrder.mult c ρ` is the density `c ρ`.  The statements in
`NextOrder/Fourth/Statement.lean` use only `NextOrder.mult`, and neither of the two actions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

/-! ### The path and the periods -/

/-- `p = λ + κ τ - τ e^{-τ}`, `λ = L²`; the radial equation is `ħ² (2τ ∂_τ)² v = p v`. -/
noncomputable def pp (κ lam : ℝ) (τ : ℂ) : ℂ := lam + κ * τ - τ * Complex.exp (-τ)

/-- `2τ ∂_τ p`. -/
noncomputable def dpp (κ : ℝ) (τ : ℂ) : ℂ := 2 * τ * (κ - Complex.exp (-τ) * (1 - τ))

/-- `√p` on the path: `τ √(p/τ²)` with the principal root. -/
noncomputable def rp (κ lam : ℝ) (τ : ℂ) : ℂ := τ * (pp κ lam τ / τ ^ 2) ^ (1 / 2 : ℂ)

/-- The right end of the path: for `X ≥ xc` all periods are independent of `X`. -/
noncomputable def xc (κ lam : ℝ) : ℝ := 2 * Real.log (1 / (κ + lam)) + 12

/-- The points of the path `C_X`. -/
def pathSet (X : ℝ) : Set ℂ :=
  {τ | (τ.re = X ∧ τ.im ∈ Icc 0 Real.pi) ∨ (τ.im = Real.pi ∧ τ.re ∈ Icc (-2) X) ∨
    (τ.re = -2 ∧ τ.im ∈ Icc 0 Real.pi)}

/-- Integral of `f dτ` along `X → X + πi → -2 + πi → -2`. -/
noncomputable def side (f : ℂ → ℂ) (X : ℝ) : ℂ :=
  Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, f (X + y * Complex.I))
    - (∫ x : ℝ in (-2 : ℝ)..X, f (x + Real.pi * Complex.I))
    - Complex.I * ∫ y : ℝ in (0 : ℝ)..Real.pi, f (((-2 : ℝ) : ℂ) + y * Complex.I)

/-- `(1/π) Im ∫ f dy` over the path `C_X`, `dy = dτ/(2τ)`. -/
noncomputable def perAt (f : ℂ → ℂ) (X : ℝ) : ℝ := (side (fun τ => f τ / (2 * τ)) X).im / Real.pi

/-- `(1/π) Im ∫ f dy`, `dy = dτ/(2τ)`, over `C_X` with `X = xc κ λ`. -/
noncomputable def per (κ lam : ℝ) (f : ℂ → ℂ) : ℝ := perAt f (xc κ lam)

/-- `e^{-bτ} τ^a p^{m/2}`. -/
noncomputable def mono (a b : ℕ) (m : ℤ) (κ lam : ℝ) (τ : ℂ) : ℂ :=
  Complex.exp (-(b : ℂ) * τ) * τ ^ a * rp κ lam τ ^ m

/-- The radial action `I(κ,λ) = (1/π) ∫ √(-p)₊ dy`. -/
noncomputable def act (κ lam : ℝ) : ℝ := per κ lam (fun τ => -rp κ lam τ) - √lam / 2

/-- `J = - ∂_κ I`. -/
noncomputable def jac (κ lam : ℝ) : ℝ := per κ lam fun τ => τ / (2 * rp κ lam τ)

/-- `Ξ`, with `I₂ = ∂_κ Ξ`. -/
noncomputable def xi (κ lam : ℝ) : ℝ :=
  per κ lam fun τ => -(Complex.exp (-τ) * τ * (τ - 2)) / (6 * rp κ lam τ)

/-- `I₂`, the second term of the quantisation rule. -/
noncomputable def act2 (κ lam : ℝ) : ℝ :=
  per κ lam fun τ => -(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5)

/-- The density of the action along an orbit at energy `0`, `𝒜(L) = I - L ∂_L I`. -/
noncomputable def adens (L : ℝ) : ℝ := per 0 (L ^ 2) (mono 1 1 (-1) 0 (L ^ 2))

/-- `κ_max(λ) = sup_τ (e^{-τ} - λ/τ)`, the largest classical energy. -/
noncomputable def kmax (lam : ℝ) : ℝ := ⨆ τ : Ioi (0 : ℝ), (Real.exp (-τ) - lam / τ)

/-- `A_δ(λ) = ∫_δ^{κ_max} I dκ`. -/
noncomputable def aa (δ lam : ℝ) : ℝ := ∫ κ in δ..max δ (kmax lam), act κ lam

/-! ### The regular solution -/

/-- Coefficients of the power series of `φ`. -/
noncomputable def cof (m ħ κ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    (κ * cof m ħ κ j -
        ∑ i : Fin (j + 1), (-1) ^ (i : ℕ) / (i : ℕ).factorial * cof m ħ κ (j - i)) /
      (4 * ħ ^ 2 * (j + 1) * (j + 1 + m))

/-- The entire function `φ` with `φ(0) = 1` and `4ħ²(τφ'' + (m+1)φ') = (κ - e^{-τ})φ`. -/
noncomputable def phi (m ħ κ : ℝ) (τ : ℂ) : ℂ := ∑' j, (cof m ħ κ j : ℂ) * τ ^ j

/-- `φ` has at least `n` zeros on `(0,∞)`. -/
def Zeros (m ħ κ : ℝ) (n : ℕ) : Prop :=
  ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, 0 < z i ∧ phi m ħ κ (z i) = 0

/-! ### Angular momenta and counting -/

/-- `ν_l = l + (d-2)/2`. -/
noncomputable def nuu (d l : ℕ) : ℝ := l + ((d : ℝ) - 2) / 2

/-- Dimension of the spherical harmonics of degree `l` in `ℝ^d`. -/
noncomputable def mult (d l : ℕ) : ℝ :=
  ((l + d - 1).choose (d - 1) : ℝ) - if 2 ≤ l then ((l + d - 3).choose (d - 1) : ℝ) else 0

/-- The shift of the potential, `δ = s^{-8/5}`. -/
noncomputable def del (s : ℝ) : ℝ := s ^ (-(8 / 5) : ℝ)

/-- Error of the quantisation rule, in units of the phase: the square of `∫ ħ|Q|/|√p| |dy|`. -/
noncomputable def err (K : ℕ) (s κ lam : ℝ) : ℝ := s ^ (-2 : ℝ) * Real.log s ^ K * (κ + lam)⁻¹

/-- The explicit upper bound for the number of states below `-κ` in one channel. -/
noncomputable def cnt (K : ℕ) (s κ ν : ℝ) : ℝ :=
  if κ < kmax ((ν / s) ^ 2) then
    ⌊1 / 2 + s * act κ ((ν / s) ^ 2) + act2 κ ((ν / s) ^ 2) / s + err K s κ ((ν / s) ^ 2)⌋₊
  else 0

/-- Upper bound for the Riesz mean `ħ^d Tr (-ħ²Δ - e^{-|x|²} + δ)₋`. -/
noncomputable def ries (d K : ℕ) (s : ℝ) : ℝ :=
  s ^ (-(d : ℝ)) * ∑ l ∈ Finset.range ⌈s⌉₊, mult d l * ∫ κ in del s..1, cnt K s κ (nuu d l)

/-- The oscillating term `(1/2) s^{-d-1} ∑ m_l J(0,L²)⁻¹ B₂(1/2 + s I(0,L²))`. -/
noncomputable def osc (d : ℕ) (s : ℝ) : ℝ :=
  s ^ (-(d : ℝ) - 1) / 2 *
    ∑ l ∈ (Finset.range ⌈s⌉₊).filter (fun l => nuu d l / s < Real.exp (-(1 / 2))),
      mult d l / jac 0 ((nuu d l / s) ^ 2) * bern2 (1 / 2 + s * act 0 ((nuu d l / s) ^ 2))

/-- Classical value of the Riesz mean. -/
noncomputable def cl (d : ℕ) : ℝ :=
  2 / (d + 2) * (1 / (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d / 2 + 1))) *
    (2 * Real.pi / (d + 2)) ^ ((d : ℝ) / 2)

/-- `L₀ ∫ W₁^{d/2}`: the mass, in the units of the normalised problem. -/
noncomputable def mas (d : ℕ) : ℝ :=
  1 / (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d / 2 + 1)) *
    (2 * Real.pi / d) ^ ((d : ℝ) / 2)

/-- Coefficient of `s^{-2}`, the expected term `β_d P` in the units of the normalised problem. -/
noncomputable def se (d : ℕ) : ℝ :=
  1 / (6 * 2 ^ d * Real.Gamma (d / 2) ^ 2) * ((d : ℝ) - 2) * Real.Gamma (d / 2 + 1) *
    (2 / d) ^ ((d : ℝ) / 2 + 1)

/-- The coefficient `c_d` in `mult d l = 2/(d-2)! (ν^{d-2} - c_d ν^{d-4} + ...)`. -/
noncomputable def mc (d : ℕ) : ℝ := ((d : ℝ) - 2) * (d - 3) * (d - 4) / 24

/-! ### Forms -/

/-- The space of test functions. -/
def TestFun (d : ℕ) : Submodule ℝ (Pos d → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u}
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.smul_left (f := fun _ => c)⟩

/-- `∫ |∇u|²`. -/
noncomputable def gradSq {d : ℕ} (u : Pos d → ℝ) : ℝ :=
  ∑ j, ∫ x, (fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2

/-- The radial form `∫ h²(G'² + ν²G²) - q(r) r² G²`, `r = e^y`, is nonnegative on the functions of
`y = log r` that vanish at `log z`, `z ∈ S`.  At `-∞` either `G → 0`, or `ν = 0` and `G` is
bounded. -/
def RadPos (ν h : ℝ) (q : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  ∀ G G' : ℝ → ℝ, (∀ y, HasDerivAt G (G' y) y) → Continuous G' → (∃ Y, ∀ y ≥ Y, G y = 0) →
    (Tendsto G atBot (𝓝 0) ∨ (ν = 0 ∧ ∃ C, ∀ y, |G y| ≤ C)) →
    (∀ z ∈ S, G (Real.log z) = 0) →
    Integrable (fun y => h ^ 2 * (G' y ^ 2 + ν ^ 2 * G y ^ 2) -
      q (Real.exp y) * Real.exp (2 * y) * G y ^ 2) →
    0 ≤ ∫ y, (h ^ 2 * (G' y ^ 2 + ν ^ 2 * G y ^ 2) -
      q (Real.exp y) * Real.exp (2 * y) * G y ^ 2)

/-! ### Spherical harmonics -/

/-- Integral over the unit sphere of `ℝ^d` with the surface measure. -/
noncomputable def sph {d : ℕ} (f : Pos d → ℝ) : ℝ :=
  ∫ e : Metric.sphere (0 : Pos d) 1, f e ∂(volume : Measure (Pos d)).toSphere

/-- The value of a polynomial. -/
noncomputable def ev {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : Pos d) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

/-- An orthonormal basis of `L²(S^{d-1})` of homogeneous harmonic polynomials. -/
structure Harmonics (d : ℕ) where
  /-- The number of basis elements of degree `l`. -/
  D : ℕ → ℕ
  /-- The basis elements of degree `l`. -/
  P : (l : ℕ) → Fin (D l) → MvPolynomial (Fin d) ℝ
  homog : ∀ l i, (P l i).IsHomogeneous l
  harm : ∀ l i, ∑ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (P l i)) = 0
  orth : ∀ (a b : Σ l, Fin (D l)),
    sph (fun x => ev (P a.1 a.2) x * ev (P b.1 b.2) x) = if a = b then 1 else 0
  parseval : ∀ f : Pos d → ℝ, Continuous f →
    HasSum (fun a : Σ l, Fin (D l) => sph (fun x => ev (P a.1 a.2) x * f x) ^ 2)
      (sph fun x => f x ^ 2)

end NextOrder.Fourth.Gauss
