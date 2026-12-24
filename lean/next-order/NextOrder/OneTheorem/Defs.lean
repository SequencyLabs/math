module

public import NextOrder.OneTheorem.Statement
public import NextOrder.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Shared definitions of the proof of `MainUpperBound`

Source: `notes/onetheorem/PROOF.md`, version 4, Sections 4 to 10; the plan of the formal proof is
`notes/onetheorem/LEAN-ROUTE.md`.  Everything here is auxiliary: no result mentions these
definitions. The definitions with proofs are in the packages; this file and the files `DefsLocal`,
`DefsOrbit`, `DefsTorus`, `Nodes` are written by the architect and are not changed by the packages.

## Conventions

* The torus `ℝ^d/(ℓℤ)^d` is never a type.  Functions on it are `ℓℤ^d`-periodic functions on `ℝ^d`
  (`Geom.Invariant _ (.periodic ℓ)`), integrals over it are integrals over the cell `tcell d ℓ =
  [0,ℓ)^d` or over the centred cell `centredCell d ℓ = [-ℓ/2,ℓ/2)^d`; for periodic functions the two
  are equal.
* No operator on the torus is built. `-k²Δ - u` is given by a complete orthonormal sequence of
  smooth periodic eigenfunctions (`Eig`), and functions of it are sums over the eigenfunctions
  (`tker`).
* `h`: the Planck constant; `k`: the local Planck constant.  `δ` is the number `del` of `PROOF.md`.
* `W = (f/L₀)^{2/d}`, `M = j^d f` (`Mt`), `M_ρ = ⟨x⟩^d ρ` (`Mr`), `M₀ = h^{2d/(d+1)}` (`M0`).
* The namespace is `NextOrder.OneTheorem.Upper` (upper bound).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-! ## 1. Balls, cells, spaces -/

/-- The ball `B_R` around `0`. -/
abbrev BR (d : ℕ) (R : ℝ) : Set (Pos d) := Metric.ball 0 R

/-- `L²(B_R; ℝ)`. -/
abbrev LR (d : ℕ) (R : ℝ) := Lp ℝ 2 (volume.restrict (BR d R))

/-- The cell `[0,ℓ)^d` of the torus. -/
abbrev tcell (d : ℕ) (ℓ : ℝ) : Set (Pos d) := Geom.cell d (.periodic ℓ)

instance instIsFiniteMeasureBR (R : ℝ) : IsFiniteMeasure (volume.restrict (BR d R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

/-- `⟨x⟩ = (1+|x|²)^{1/2}`. -/
def jb (x : Pos d) : ℝ := √(1 + ‖x‖ ^ 2)

/-- Rapidly decreasing functions on the line (beginning of Section 6).  They need not be
continuous. -/
def Rapid (lam : ℝ → ℝ) : Prop := ∀ n : ℕ, ∃ C, ∀ s, (1 + |s|) ^ n * |lam s| ≤ C

/-- The space `VV`: finitely many functions in `C_c^∞(B_R)`. -/
def Test (R : ℝ) {m : ℕ} (ψ : Fin m → Pos d → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ ∀ i, tsupport (ψ i) ⊆ Metric.ball 0 R

/-! ## 2. Eigenfunctions on the torus -/

/-- **An eigenbasis of `K = -k²Δ - u` on the torus of side `ℓ`**: smooth `ℓℤ^d`-periodic functions
`φ_i`, orthonormal and complete in `L²` of the cell, with `Kφ_i = e_i φ_i` and `e_i → ∞`.  The
eigenvalues are not ordered; multiplicities are counted. -/
structure Eig (ℓ k : ℝ) (u : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (φ i)
  per : ∀ i, Geom.Invariant (φ i) (.periodic ℓ)
  orth : ∀ i j, ∫ x in tcell d ℓ, conj (φ i x) * φ j x = if i = j then 1 else 0
  eig : ∀ i x, -(k ^ 2 : ℂ) * Δ (φ i) x - u x * φ i x = e i * φ i x
  complete : ∀ f : Pos d → ℂ, MemLp f 2 (volume.restrict (tcell d ℓ)) →
    HasSum (fun i => ‖∫ x in tcell d ℓ, conj (φ i x) * f x‖ ^ 2) (∫ x in tcell d ℓ, ‖f x‖ ^ 2)
  tendsto : Tendsto e atTop atTop

/-- The coefficients `⟨φ_i, f⟩` on the torus. -/
def ec (ℓ : ℝ) (φ : ℕ → Pos d → ℂ) (f : Pos d → ℂ) (i : ℕ) : ℂ :=
  ∫ x in tcell d ℓ, conj (φ i x) * f x

/-- `Kw = -k²Δw - uw` for a smooth function `w`. -/
def Kop (k : ℝ) (u : Pos d → ℝ) (w : Pos d → ℂ) (x : Pos d) : ℂ :=
  -(k ^ 2 : ℂ) * Δ w x - u x * w x

/-- The kernel of `F(K/k)` on the torus: `∑_i F(e_i/k) φ_i(x) conj φ_i(y)`. -/
def tker (k : ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (F : ℝ → ℝ) (x y : Pos d) : ℂ :=
  ∑' i, (F (e i / k) : ℂ) * φ i x * conj (φ i y)

/-- Occupation numbers of a ground state: `1(H<0) ≤ γ ≤ 1(H≤0)`, `γ = ∑ θ_i |φ_i⟩⟨φ_i|`. -/
def Occ (e θ : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧ (∀ i, e i < 0 → θ i = 1) ∧ ∀ i, 0 < e i → θ i = 0

/-! ## 3. The torus of Section 5 -/

/-- The cut `M₀ = h^{2d/(d+1)}`. -/
def M0 (d : ℕ) (h : ℝ) : ℝ := h ^ (2 * d / (d + 1) : ℝ)

/-- `M_ρ = ⟨x⟩^d ρ` on `ℝ^d`. -/
def Mr (ρ : Pos d → ℝ) (x : Pos d) : ℝ := jb x ^ d * ρ x

/-- `M = j^d f` on the torus. -/
def Mt (f j : Pos d → ℝ) (x : Pos d) : ℝ := j x ^ d * f x

/-- **Lemma 1.1 to 1.4 as an interface**: the density `f` on the torus of side `ℓ` and the distance
function `j`.  All constants are in the sequence `A`. -/
structure TorusD (ρ : Pos d → ℝ) (ε r₀ δ : ℝ) (A : ℕ → ℝ) (h ℓ : ℝ) (f j : Pos d → ℝ) : Prop where
  side : 1 ≤ ℓ
  /-- `ℓ = h^{-C₃}`. -/
  side_le : ℓ ≤ h ^ (-(A 0))
  f_smooth : ContDiff ℝ ∞ f
  j_smooth : ContDiff ℝ ∞ j
  f_per : Geom.Invariant f (.periodic ℓ)
  j_per : Geom.Invariant j (.periodic ℓ)
  pos : ∀ x, 0 < f x ∧ 0 < j x
  /-- `Ω = {M_ρ ≥ M₀}` lies in the middle of the cell. -/
  inside : ∀ x, M0 d h / 4 ≤ Mr ρ x → ‖x‖ ≤ ℓ / 8
  /-- Item 1. -/
  eq : ∀ x, M0 d h ≤ Mr ρ x → f x = ρ x ∧ j x = jb x
  mass : ∫ x in tcell d ℓ, f x = ∫ x, ρ x
  j_comp : ∀ x ∈ centredCell d ℓ, jb x ≤ A 0 * j x ∧ j x ≤ A 0 * jb x
  j_deriv : ∀ n x, ‖iteratedFDeriv ℝ n j x‖ ≤ A n * j x * (j x)⁻¹ ^ n
  /-- Item 2. -/
  lower : ∀ x, h ^ δ * M0 d h ≤ A 0 * Mt f j x
  upper : ∀ x, Mt f j x ≤ A 0
  outside : ∀ x ∈ centredCell d ℓ, Mr ρ x < M0 d h → Mt f j x ≤ A 0 * M0 d h
  /-- Item 3, (5.4). -/
  deriv : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A n * (j x * Mt f j x ^ δ)⁻¹ ^ n * f x
  /-- Item 4. -/
  ray : ∀ (x : Pos d) (t : ℝ), r₀ ≤ ‖x‖ → 1 ≤ t → t • x ∈ centredCell d ℓ →
    Mt f j (t • x) ≤ A 0 * (t ^ (-ε) * Mt f j x + M0 d h)

/-- **Lemma 1 as an interface**, with the map `F : ℝ^d → torus`, given by representatives. -/
structure Torus (ρ : Pos d → ℝ) (ε r₀ δ : ℝ) (A : ℕ → ℝ) (h ℓ : ℝ) (f j : Pos d → ℝ)
    (F : Pos d → Pos d) : Prop extends TorusD ρ ε r₀ δ A h ℓ f j where
  F_in : ∀ x, M0 d h ≤ Mr ρ x → F x = x
  /-- Item 5: `F` takes `ρ dx` to `f dy`. -/
  map : ∀ G : Pos d → ℂ, Continuous G → Geom.Invariant G (.periodic ℓ) →
    ∫ x, G (F x) * ρ x = ∫ y in tcell d ℓ, G y * f y
  F_diff : ContDiff ℝ 1 F
  F_out : ∀ x, Mr ρ x < M0 d h → Mt f j (F x) ≤ A 0 * M0 d h
  F_deriv : ∀ x, Mr ρ x < M0 d h → ‖fderiv ℝ F x‖ * jb x ≤ A 0 * Mr ρ x ^ (-δ) * j (F x)

/-- The potential `W + hV` on the torus. -/
def pot (d : ℕ) (f : Pos d → ℝ) (h : ℝ) (V : Pos d → ℝ) (x : Pos d) : ℝ :=
  (f x / L0 d) ^ (2 / d : ℝ) + h * V x

/-- `n₀ = (d/2) L₀ W^{d/2-1}`. -/
def nz (d : ℕ) (f : Pos d → ℝ) (x : Pos d) : ℝ :=
  d / 2 * L0 d * ((f x / L0 d) ^ (2 / d : ℝ)) ^ (d / 2 - 1 : ℝ)

/-- The local length `l = c₀ j M^δ`. -/
def len (c₀ δ : ℝ) (f j : Pos d → ℝ) (x : Pos d) : ℝ := c₀ * j x * Mt f j x ^ δ

/-! ## 4. Potentials, ground states, density errors -/

/-- **Ground states of `H_V`** for the potential `V = ∑ c_i ψ_i`: the periodic extension `V'`, an
eigenbasis of `-h²Δ - W - hV'`, and occupation numbers. -/
structure Gd (h ℓ : ℝ) (f : Pos d → ℝ) {m : ℕ} (ψ : Fin m → Pos d → ℝ) (c : Fin m → ℝ)
    (V' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V'
  per : Geom.Invariant V' (.periodic ℓ)
  eq : ∀ x ∈ centredCell d ℓ, V' x = ∑ i, c i * ψ i x
  eig : Eig ℓ h (pot d f h V') e φ
  occ : Occ e θ

/-- The same with a bound for the coefficients. -/
structure Mix (h ℓ : ℝ) (f : Pos d → ℝ) {m : ℕ} (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ)
    (c : Fin m → ℝ) (V' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ) : Prop
    extends Gd h ℓ f ψ c V' e φ θ where
  bd : ∀ i, |c i| ≤ A₁

/-- A ground state that is a projection `P = ∑_{i ∈ S} |φ_i⟩⟨φ_i|`. -/
structure Ground (h ℓ : ℝ) (f : Pos d → ℝ) {m : ℕ} (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ)
    (c : Fin m → ℝ) (V' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (S : Finset ℕ) : Prop where
  bd : ∀ i, |c i| ≤ A₁
  smooth : ContDiff ℝ ∞ V'
  per : Geom.Invariant V' (.periodic ℓ)
  eq : ∀ x ∈ centredCell d ℓ, V' x = ∑ i, c i * ψ i x
  eig : Eig ℓ h (pot d f h V') e φ
  neg : ∀ i, e i < 0 → i ∈ S
  nonpos : ∀ i ∈ S, e i ≤ 0

/-- `∑_i θ_i |φ_i(x)|²`, the density of `∑ θ_i |φ_i⟩⟨φ_i|`. -/
def rhoT (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ) (x : Pos d) : ℝ := ∑' i, θ i * ‖φ i x‖ ^ 2

/-- `r_γ = h^d dens γ - f`. -/
def rT (h : ℝ) (f : Pos d → ℝ) (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ) (x : Pos d) : ℝ :=
  h ^ d * ∑' i, θ i * ‖φ i x‖ ^ 2 - f x

/-- `r_P = h^d dens P - f`. -/
def rP (h : ℝ) (f : Pos d → ℝ) (φ : ℕ → Pos d → ℂ) (S : Finset ℕ) (x : Pos d) : ℝ :=
  h ^ d * ∑ i ∈ S, ‖φ i x‖ ^ 2 - f x

/-- **A solution of (8.3)** for the Lagrange parameter `μ`. -/
structure Sol (h ℓ R A₁ : ℝ) (f χ₀ : Pos d → ℝ) {m : ℕ} (ψ : Fin m → Pos d → ℝ) (μ : ℝ)
    (c : Fin m → ℝ) (V' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ) : Prop
    extends Gd h ℓ f ψ c V' e φ θ where
  norm : ∫ x in BR d R, V' x ^ 2 < A₁ ^ 2
  stat : ∀ i, ∫ x in BR d R, ψ i x * (rT h f φ θ x / h - μ * χ₀ x) = 0

/-! ## 5. Orbitals on the torus, norms -/

/-- **The hypotheses of Lemma 2**: `n` orthonormal `C¹` functions on the torus with the exact
density `h^{-d}f`, and the bound `t_v ≤ A₁ f W` of the energy density. -/
structure Orb (h ℓ : ℝ) (f : Pos d → ℝ) (A₁ : ℝ) (n : ℕ) (v : Fin n → Pos d → ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (v i)
  per : ∀ i, Geom.Invariant (v i) (.periodic ℓ)
  orth : ∀ i i', ∫ x in tcell d ℓ, conj (v i x) * v i' x = if i = i' then 1 else 0
  dens : ∀ x, h ^ d * ∑ i, ‖v i x‖ ^ 2 = f x
  kin : ∀ x, h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (v i) x (eb a)‖ ^ 2 ≤
    A₁ * f x * (f x / L0 d) ^ (2 / d : ℝ)

/-- `E_TT = h^{d+2} ∑ ∫_TT |∇v_i|²`. -/
def ETT (h ℓ : ℝ) (n : ℕ) (v : Fin n → Pos d → ℂ) : ℝ :=
  h ^ (d + 2) * ∑ i, ∫ x in tcell d ℓ, ∑ a, ‖fderiv ℝ (v i) x (eb a)‖ ^ 2

/-- `m_r(x)`: the mass of `|r|` on the ray beyond `x`, up to the boundary of the centred cell. -/
def rayMass (ℓ : ℝ) (r : Pos d → ℝ) (x : Pos d) : ℝ :=
  ‖x‖ ^ d * ∫ t in {t : ℝ | 1 ≤ t ∧ t • x ∈ centredCell d ℓ}, |r (t • x)| * t ^ (d - 1)

/-- `NN(r)²`, (9.1), with values in `[0,∞]`; the exponent is `ups = 7/4 - 2/d`. -/
def NN2 (r₀ δ ℓ : ℝ) (f j r : Pos d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in centredCell d ℓ ∩ {x | r₀ < ‖x‖}, ENNReal.ofReal
    (rayMass ℓ r x ^ 2 * Mt f j x ^ (-(7 / 4 - 2 / d) : ℝ) * (‖x‖ ^ d)⁻¹)) +
  ∫⁻ x in centredCell d ℓ, ENNReal.ofReal
    (r x ^ 2 * Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d)

/-- `|Z|₂²`, (9.1), for a vector field `Z`. -/
def Z2 (c₀ δ ℓ : ℝ) (f j : Pos d → ℝ) (Z : Pos d → Pos d) : ℝ≥0∞ :=
  ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (Mt f j x ^ (2 - (7 / 4 - 2 / d) + 2 * δ : ℝ) *
    (j x ^ d)⁻¹ * (‖fderiv ℝ Z x‖ ^ 2 + (len c₀ δ f j x)⁻¹ ^ 2 * ‖Z x‖ ^ 2))

/-- The coefficient `a = f^{2-2/d} j^d M^{-1/4}` of the equation in Lemma 14. -/
def aC (d : ℕ) (f j : Pos d → ℝ) (x : Pos d) : ℝ :=
  f x ^ (2 - 2 / d : ℝ) * j x ^ d * Mt f j x ^ (-(1 / 4) : ℝ)

/-! ## 6. Slowly varying functions -/

/-- **`g > 0` varies slowly on the scale `s`**: `|D^n g| ≤ C_n s^{-n} g` for all `n`.  All weights
of Sections 5, 6, 9 and 10 (`f`, `j`, `W`, `M`, `a`, the length `l`) are of this kind with `s = j
M^δ`. -/
structure SV (s : Pos d → ℝ) (C : ℕ → ℝ) (g : Pos d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  pos : ∀ x, 0 < g x
  deriv : ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤ C n * (s x)⁻¹ ^ n * g x

end NextOrder.OneTheorem.Upper
