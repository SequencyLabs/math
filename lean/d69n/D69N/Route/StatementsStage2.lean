/-
D69N formalization, the route to `WitnessHartree`: Lean statements of the nodes A13, M2a, M8 and
C1–C10, with the definitions they need.  No node is proved here; the only theorems are sanity checks
of the definitions and joins (one node from others, taken as hypotheses).
-/
module

public import D69N.Route.StatementsStage1

/-!
# Statements of the nodes A13, M2a, M8, C1–C10

These nodes lead to `C11_PolarUnit` (a neutral cluster of three protons with a permanent dipole) and
connect good units with the array theorems `M6_ArrayLower`, `M7_ProductUpper`.

## Notation

* `ax R = R e₃`.  `pairY Y₁ Y₂ R = Y₁ ∪ (Y₂ + R e₃)`: two units at distance `R` on the third axis.
* `dimer L = {0, L e₃}` is `D`, `trimer L R = {0, L e₃, R e₃}` is `P`.
* `b` is a **natural number**, the cut-off radius; distances are `b⁸`.  In C1–C4 the distance of the
  two units is `R = b⁸`; in C5–C7 `L = b⁸`; in C8–C10 `L` is fixed and `R = b⁸`.
* `ε_b` in a docstring is a quantity `≤ C e^{-b/C}`.
* `lab : Fin n → Option (Fin 2)` labels the electrons: `some 0` is the unit at `0`, `some 1` the
  unit at `R e₃`, `none` the exterior.
* Relative coordinates: the position of an electron is measured from the centre of its unit.
  Dimer: `(X, Y)`, electrons at `X` and `L e₃ + Y`.  Trimer: `(x₁, x₂, X)`, electrons at `x₁`, `x₂`
  and `R e₃ + X`.

## Order of the constants

Constants of C1–C4 depend on the two units (with their windows), on `ε` and on `A₀`.  Constants of
C5–C6 are absolute, apart from `A₀`: the units are two hydrogen atoms.  Constants of C8–C10
depend on the dimer (on `L`, its ground state, its gap and margin) and on `A₀`.  None depends on
`b`, on the partition of unity or on the choice of a ground state.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {n k r N : ℕ}

/-! # Definitions -/

/-! ## Two units, dimer, trimer -/

/-- `Y + R e₃`. -/
noncomputable def shiftY (R : ℝ) (Y : Finset E3) : Finset E3 := Y.image fun a => ax R + a

/-- The protons `Y₁ ∪ (Y₂ + R e₃)` of two units with centres `0` and `R e₃`. -/
noncomputable def pairY (Y₁ Y₂ : Finset E3) (R : ℝ) : Finset E3 := Y₁ ∪ shiftY R Y₂

/-- Two protons at distance `L`: `D = {0, L e₃}`. -/
noncomputable def dimer (L : ℝ) : Finset E3 := {0, ax L}

/-- The three collinear protons `P = {0, L e₃, R e₃}`. -/
noncomputable def trimer (L R : ℝ) : Finset E3 := {0, ax L, ax R}

/-- The two centres `0`, `R e₃`. -/
noncomputable def sites2 (R : ℝ) : Fin 2 → E3 := ![0, ax R]

/-- `Φ` is a normalised ground state of `n` electrons in the field of the protons `Y`. -/
def IsGround (Y : Finset E3) (Φ : H1State n) : Prop :=
  Φ.normSq = 1 ∧ energy (1 / 2) 1 (ofFinset Y) Φ = gsE n Y

/-- The labelling `lab` is neutral: `Z₁` electrons at the first unit, `Z₂` at the second.  If the
number of electrons is `Z₁ + Z₂`, there is no exterior electron. -/
def NeutralLab (Z₁ Z₂ : ℕ) (lab : Fin n → Option (Fin 2)) : Prop :=
  (grp lab (some 0)).card = Z₁ ∧ (grp lab (some 1)).card = Z₂

instance (Z₁ Z₂ : ℕ) : DecidablePred (NeutralLab (n := n) Z₁ Z₂) := fun lab =>
  inferInstanceAs (Decidable ((grp lab (some 0)).card = Z₁ ∧ (grp lab (some 1)).card = Z₂))

/-- The labelling of the dimer: electron `0` at the proton `0`, electron `1` at the proton `L
e₃`. -/
def labD : Fin 2 → Option (Fin 2) := ![some 0, some 1]

/-- The labelling of the trimer: electrons `0`, `1` at the dimer, electron `2` at the atom. -/
def labP : Fin 3 → Option (Fin 2) := ![some 0, some 0, some 1]

/-- A partition of unity for the two centres `0`, `R e₃` at radius `b` with one radial profile,
`χ_i(x) = ζ(|x - y_i|/b)`; so it is invariant under the reflection that exchanges the centres.  For
`4b ≤ R` it exists by A4 (`exists_isTwoCut`). -/
structure IsTwoCut (A₀ b R : ℝ) (ζ : ℝ → ℝ) (χ : Option (Fin 2) → E3 → ℝ) : Prop where
  /-- It is a partition of unity. -/
  part : IsPartition A₀ b (sites2 R) χ
  /-- Both sites have the same radial profile `ζ`. -/
  radial : ∀ i x, χ (some i) x = ζ (‖x - sites2 R i‖ / b)

/-! ## Interaction of two units -/

/-- Coulomb interaction of the protons `Y₁` and electrons `S₁` with the protons `Y₂` and electrons
`S₂`.  Then `coulOn (Y₁ ∪ Y₂) (S₁ ∪ S₂) = coulOn Y₁ S₁ + coulOn Y₂ S₂ + inter` for disjoint sets
(`coulOn_union`). -/
noncomputable def inter (Y₁ Y₂ : Finset E3) (S₁ S₂ : Finset (Fin n)) (x : Pos n) : ℝ :=
  ∑ a ∈ Y₁, ∑ c ∈ Y₂, 1 / ‖a - c‖ - ∑ j ∈ S₁, ∑ c ∈ Y₂, 1 / ‖x j - c‖
    - ∑ j ∈ S₂, ∑ a ∈ Y₁, 1 / ‖x j - a‖ + ∑ j ∈ S₁, ∑ l ∈ S₂, 1 / ‖x j - x l‖

/-- The interaction `𝒱` of the units `Y₁`, `Y₂ + R e₃` with the electrons distributed by `lab`, cut
off to the configurations in which every electron is within `b` of the centre of its unit. -/
noncomputable def cutInt (Y₁ Y₂ : Finset E3) (b R : ℝ) (lab : Fin n → Option (Fin 2))
    (x : Pos n) : ℝ :=
  if (∀ j ∈ grp lab (some 0), ‖x j‖ ≤ b) ∧ ∀ j ∈ grp lab (some 1), ‖x j - ax R‖ ≤ b then
    inter Y₁ (shiftY R Y₂) (grp lab (some 0)) (grp lab (some 1)) x else 0

/-- `𝒱` for the dimer in relative coordinates `(X, Y)`: the four terms of K5, cut off to
`|X|, |Y| ≤ b` (`cutInt_dimer`). -/
noncomputable def dimInt (b L : ℝ) (x : Pos 2) : ℝ :=
  if ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b then
    1 / L - 1 / ‖ax L - x 0‖ - 1 / ‖ax L + x 1‖ + 1 / ‖ax L + x 1 - x 0‖ else 0

/-- `𝒱` for the trimer in relative coordinates `(x₁, x₂, X)`, cut off to `|x₁|, |x₂|, |X| ≤ b`:
`∑_{a ∈ D} (1/|Re₃ - a| - 1/|Re₃ + X - a|) - ∑_{i=1,2} (1/|Re₃ - x_i| - 1/|Re₃ + X - x_i|)`
(`cutInt_trimer`). -/
noncomputable def polInt (b L R : ℝ) (x : Pos 3) : ℝ :=
  if ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b then
    ∑ a ∈ dimer L, (1 / ‖ax R - a‖ - 1 / ‖ax R + x 2 - a‖)
      - (1 / ‖ax R - x 0‖ - 1 / ‖ax R + x 2 - x 0‖)
      - (1 / ‖ax R - x 1‖ - 1 / ‖ax R + x 2 - x 1‖) else 0

/-! ## Scalar functions: norm, form -/

/-- The norm of `H¹`: `(‖f‖² + ‖∇f‖²)^{1/2}`. -/
noncomputable def H1Fun.h1N (f : H1Fun N) : ℝ :=
  Real.sqrt (f.nSq + ∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2)

/-- The sesquilinear energy form `½ ⟨∇h, ∇f⟩ + ∫ V conj(h) f`; `bform V f f = sform V f`
(`bform_self`).  For labelled Coulomb potentials it is the form of F3. -/
noncomputable def bform (V : Pos N → ℝ) (h f : H1Fun N) : ℂ :=
  1 / 2 * (∑ j, ∑ a, ∫ x, conj (h.grad j a x) * f.grad j a x)
    + ∫ x, (V x : ℂ) * (conj (h.ψ x) * f.ψ x)

/-! ## The neutral cell -/

/-- All fields of `IsCell` that concern the neutral unit, that is all but `charged` and `card_le`,
with gap `g` and constant `A₀` of the partition.  Together with `charged` they give `IsCell`
(`IsNeutralCell.isCell`). -/
structure IsNeutralCell (g A₀ b η : ℝ) (y : E3) (Y : Finset E3) (Z : ℕ)
    (u : Fin (r + 1) → Wavefn Z) (e : ℝ) : Prop where
  /-- The cell is neutral with `Z` electrons. -/
  card_eq : Y.card = Z
  /-- There is at least one proton. -/
  pos : 0 < Z
  /-- The protons are close to the centre. -/
  near : ∀ a ∈ Y, ‖a - y‖ ≤ b / 8
  /-- The reference states are orthonormal. -/
  frame : Frame u
  /-- Symmetric functions of the positions are scalars on their span. -/
  scalar : ScalarOn u
  /-- The reference states live in the closed ball of radius `b/2`. -/
  supp : ∀ i, SuppIn (Metric.closedBall y (b / 2)) Finset.univ (u i)
  /-- Lower bound with the gap `g`, after subtraction of a debit `D`. -/
  neutral : ∀ D : E3 → ℝ, Measurable D → (∀ x, 0 ≤ D x ∧ D x ≤ A₀ / b ^ 2) →
    (∀ x, ‖x - y‖ ≤ b / 2 → D x = 0) → ∀ f : Wavefn Z, Smooth f → Antisymm f →
    SuppIn (Metric.closedBall y b) Finset.univ f →
    (e - η) * nSq f + g * defect u f
      ≤ formOn Y Finset.univ f - mean f fun x => ∑ j, D (x j)
  /-- Smooth trial states with energy at most `e + η + ε` and density `ε`-close to that of `u 0`. -/
  upper : ∀ ε : ℝ, 0 < ε → ∃ f : Wavefn Z, Smooth f ∧ Antisymm f ∧ nSq f = 1 ∧
    SuppIn (Metric.closedBall y b) Finset.univ f ∧ formOn Y Finset.univ f ≤ e + η + ε ∧
    ∀ F : E3 → ℝ, Measurable F → (∀ x, |F x| ≤ 1) →
      |(mean f fun x => ∑ j, F (x j)) - mean (u 0) fun x => ∑ j, F (x j)| ≤ ε

/-! ## The dimer: ground state, quadrupole moment, localised piece -/

/-- The data of a stretched dimer `D = {0, L e₃}` as a good unit with one ground state `u 0`.  The
scalar function `f = √2 (u 0)(·, ↑↓)` is normalised and positive almost everywhere; it is the unique
minimiser of the two-electron form without spin and symmetry.  (The component of a normalised state
has norm `1/√2`, hence the factor `√2`.)  By the margin at one electron
`E_D(1) - E_D(2) ≥ .465 + c`. -/
structure IsDimerUnit (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2) : Prop where
  /-- The distance is positive. -/
  pos : 0 < L
  /-- `D` is a good unit on `[.135, .465]` with a frame of one element. -/
  good : GoodUnit (r := 0) (dimer L) 2 u g c (135 / 1000) (465 / 1000)
  /-- `f = √2` times the component `(↑, ↓)`. -/
  comp : ∀ x, f.ψ x = ((Real.sqrt 2 : ℝ) : ℂ) * (u 0).ψ ![1, 0] x
  /-- The components with parallel spins vanish. -/
  parallel : ∀ s : Spin 2, s 0 = s 1 → ∀ᵐ x, (u 0).ψ s x = 0
  /-- `‖f‖ = 1`. -/
  norm : f.nSq = 1
  /-- `f > 0` almost everywhere. -/
  positive : ∀ᵐ x, 0 < (f.ψ x).re ∧ (f.ψ x).im = 0
  /-- `f(x₂, x₁) = f(x₁, x₂)`. -/
  symm : ∀ᵐ x : Pos 2, f.ψ (x ∘ Equiv.swap 0 1) = f.ψ x
  /-- `f(Tx₁, Tx₂) = f(x₁, x₂)` for every isometry `T x = v + O x` that maps `D` onto itself. -/
  invariant : ∀ (O : Isom3) (v : E3), ((dimer L).image fun a => v + O a) = dimer L →
    ∀ᵐ x : Pos 2, f.ψ (fun j => v + O (x j)) = f.ψ x
  /-- `H_D f = E_D(2) f` weakly, against all test functions. -/
  eqn : WeakEq (coulOn (dimer L) Finset.univ) f fun x => (gsE 2 (dimer L) : ℂ) * f.ψ x
  /-- The gap for functions without spin and symmetry: `H_D ≥ E_D(2) + g (1 - |f⟩⟨f|)`. -/
  gap : ∀ h : H1Fun 2, gsE 2 (dimer L) * h.nSq + g * (h.nSq - ‖f.ovl h‖ ^ 2)
    ≤ sform (coulOn (dimer L) Finset.univ) h

/-- Axial quadrupole moment `∑_{a ∈ Y} 𝒯(a - z) - ⟨∑_j 𝒯(x_j - z)⟩_v`, protons minus electrons,
about the point `z`; `𝒯(X) = X₃² - (X₁² + X₂²)/2`.  It converges for ground states by T1. -/
noncomputable def quadMoment (Y : Finset E3) (z : E3) (v : Wavefn k) : ℝ :=
  ∑ a ∈ Y, quad (a - z) - mean v fun x => ∑ j, quad (x j - z)

/-- `q(L)`: the quadrupole moment of the dimer in the state `v`, about its midpoint `(L/2) e₃`.  For
all ground states it is the same number, since the ground state is unique up to a phase. -/
noncomputable def qDim (L : ℝ) (v : Wavefn 2) : ℝ := quadMoment (dimer L) (ax (L / 2)) v

/-- The localised piece `ψ(X, Y) = √2 χ₀(X) χ₁(L e₃ + Y) f(X, L e₃ + Y)` of the dimer, in relative
coordinates.  Its norm is `1 + ε_b` (C5). -/
noncomputable def dimPiece (χ : Option (Fin 2) → E3 → ℝ) (L : ℝ) (f : H1Fun 2) (x : Pos 2) : ℂ :=
  ((Real.sqrt 2 * (χ (some 0) (x 0) * χ (some 1) (ax L + x 1)) : ℝ) : ℂ)
    * f.ψ ![x 0, ax L + x 1]

/-! ## The trimer: localised pieces, unperturbed problem, response -/

/-- The localised piece `ψ_s(x₁, x₂, X)` of the state `Φ` of the trimer, with electrons `1, 2` at
the dimer and electron `3` at `R e₃ + X`, for the spins `s`. -/
noncomputable def polPiece (χ : Option (Fin 2) → E3 → ℝ) (R : ℝ) (Φ : Wavefn 3) (s : Spin 3)
    (x : Pos 3) : ℂ := branch χ labP Φ s ![x 0, x 1, ax R + x 2]

/-- `u₀(x₁, x₂, X) = f(x₁, x₂) φ(X)`: dimer and hydrogen atom without interaction. -/
noncomputable def polGs (f : H1Fun 2) (x : Pos 3) : ℂ := f.ψ ![x 0, x 1] * (hyd (x 2) : ℂ)

/-- The potential of `T = (H_D - E_D(2)) + (h + ½)`, for which `T u₀ = 0`. -/
noncomputable def polPot (L : ℝ) (x : Pos 3) : ℝ :=
  coulOn (dimer L) Finset.univ (![x 0, x 1] : Pos 2) - gsE 2 (dimer L) + (1 / 2 - 1 / ‖x 2‖)

/-- `k_X = f(x₁, x₂) (1 + |X|/2) X₃ φ(X)`, the solution of `T k_X = X₃ u₀` (by H6 and F7). -/
noncomputable def polResp (f : H1Fun 2) (x : Pos 3) : ℂ :=
  f.ψ ![x 0, x 1] * (((1 + ‖x 2‖ / 2) * x 2 2 * hyd (x 2) : ℝ) : ℂ)

/-! # Part M: slices, cells, branches of `H¹` states -/

/-- **A13, energy of a group of electrons in `H¹`** (inputs A1, A3, A10).  Let `J_s ∈ H¹` (one for
every spin configuration of `n` electrons) be antisymmetric in the electrons of `S`.  Then
`E_Y(|S|) ∑_s ‖J_s‖² ≤ ½ ∑_s ∑_{j ∈ S} ‖∇_j J_s‖² + ∑_s ∫ coulOn Y S |J_s|²`.

Used by T1, with `S` all electrons but one.  For `S = ∅` both sides are `nucRep Y ∑_s ‖J_s‖²`.  No
symmetry in the other electrons is assumed. -/
def A13_SliceBoundH1 : Prop := ∀ (n : ℕ) (Y : Finset E3) (S : Finset (Fin n))
  (J : Spin n → H1Fun n), AntisymmOn S (fun s => (J s).ψ) →
    gsE S.card Y * ∑ s, (J s).nSq ≤
      1 / 2 * (∑ s, ∑ j ∈ S, ∑ a, ∫ x, ‖(J s).grad j a x‖ ^ 2)
        + ∑ s, ∫ x, coulOn Y S x * ‖(J s).ψ x‖ ^ 2

/-- **M2a, the neutral cell of a good unit** (inputs A1, A7, A8, A10, T1).  Let `Y` be a good
unit on `[lo, hi]`, `0 < lo ≤ hi`, with gap `g`.  For every `A₀ > 0` there is `C`, depending on
the unit and on `A₀`, such that for all real `b ≥ C` there are cut-off reference states `û_i`
that satisfy all fields of `IsCell` at `0` except `charged` and `card_le`, with gap `¾ g`, energy
`E_Y(Z)` and cut-off error `η = C e^{-b/C}`; and every component of the dipole of `û_0` differs
from that of `u_0` by at most `η`.

Used by M2 (`M2_of`).  In the proof `û_i = χ u_i/‖χ u_i‖`, `χ(x) = ∏_e θ(|x_e|/b)`; this form is not
part of the statement. -/
def M2a_NeutralCell : Prop := ∀ (Y : Finset E3) (Z r : ℕ) (u : Fin (r + 1) → H1State Z)
  (g c lo hi A₀ : ℝ), GoodUnit Y Z u g c lo hi → 0 < lo → lo ≤ hi → 0 < A₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ b, C ≤ b → ∃ û : Fin (r + 1) → Wavefn Z,
    IsNeutralCell (3 / 4 * g) A₀ b (C * Real.exp (-b / C)) 0 Y Z û (gsE Z Y) ∧
    ∀ a, |dip Y (û 0) a - dip Y (u 0).ψ a| ≤ C * Real.exp (-b / C)

/-- **M8, the branch inequality for pieces of `H¹` states** (inputs A4, M5).  The inequality of M5
for the piece `Φ_lab = ∏_j χ_{lab j}(x_j) Φ` of a state `Φ ∈ H¹` (antisymmetric, any electron number
`n`): under `ArrayHyp`, with `C`, `c₁ > 0` depending on the `Quality` only,
`form_{tot}(Φ_lab) - ⟨∑_j debit⟩ + μ (n - Z) ‖Φ_lab‖²
  ≥ (W - C m (b⁴ row² + η)) ‖Φ_lab‖² + c₁ (∑ exc_i + M_lab ‖Φ_lab‖²)`.
The energy is the form of the scalar functions `J_s = Φ_lab(·, s) ∈ H¹`; it does not depend on the
representative of the weak gradient.

Used by C4.  That `J_s ∈ H¹` exists is not claimed (`HasWeakPartial.smooth_mul`, or A7).  Only
pieces of antisymmetric states are treated, not general `H¹` functions with the supports of a
branch. -/
def M8_BranchH1 : Prop := ∀ q : Quality, q.Ok → ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ ∀ (A : Arr)
  (b η d row μ : ℝ) (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), ArrayHyp q C A b η d row μ w χ →
  ∀ (n : ℕ) (lab : Fin n → Option (Fin A.m)) (Φ : H1State n) (J : Spin n → H1Fun n),
    (∀ s x, (J s).ψ x = branch χ lab Φ.ψ s x) →
    (A.W w - C * A.m * (b ^ 4 * row ^ 2 + η)) * nSq (branch χ lab Φ.ψ)
      + c₁ * (A.excBr lab (branch χ lab Φ.ψ) + A.misplaced lab * nSq (branch χ lab Φ.ψ))
    ≤ ∑ s, sform (coulOn A.tot Finset.univ) (J s)
      - mean (branch χ lab Φ.ψ) (fun x => ∑ j, debit χ (x j))
      + μ * ((n : ℝ) - A.Ztot) * nSq (branch χ lab Φ.ψ)

/-! # Part C: two units, dimer, polar unit -/

/-- **C1, two units: energy and charge margins** (inputs A1, A4, A11, K1, M0, M2, M6, M7).  Let
`Y₁`, `Y₂` be good units with `Z₁`, `Z₂` electrons on a common window `[lo, hi]`, `0 < lo < hi`, and
`ε > 0`.  There are `γ > 0` and `b₁`, depending on the units and `ε`, such that for all natural
`b ≥ b₁` the union `Y = Y₁ ∪ (Y₂ + b⁸ e₃)` has `Z = Z₁ + Z₂` protons,
`|E_Y(Z) - E_{Y₁}(Z₁) - E_{Y₂}(Z₂)| ≤ ε`, and
`γ |k - Z| ≤ E_Y(k) - E_Y(Z) + t (k - Z)` for all `k` and all `t ∈ [lo + ε, hi - ε]`.

Used by C2, C3, C4, C6a, C8, C9.  The margin has the form of `GoodUnit.margin`, and `γ` does not
depend on `b`.  For `k = Z - 1` it gives `E_Y(Z-1) - E_Y(Z) ≥ t + γ`, which T1 needs.  No rate is
claimed for the energy. -/
def C1_UnionMargins : Prop := ∀ (Y₁ Y₂ : Finset E3) (Z₁ Z₂ r₁ r₂ : ℕ)
  (u₁ : Fin (r₁ + 1) → H1State Z₁) (u₂ : Fin (r₂ + 1) → H1State Z₂) (g₁ g₂ c₁ c₂ lo hi ε : ℝ),
  GoodUnit Y₁ Z₁ u₁ g₁ c₁ lo hi → GoodUnit Y₂ Z₂ u₂ g₂ c₂ lo hi → 0 < lo → lo < hi → 0 < ε →
  ∃ γ : ℝ, 0 < γ ∧ ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b →
    (pairY Y₁ Y₂ ((b : ℝ) ^ 8)).card = Z₁ + Z₂ ∧
    |gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) - gsE Z₁ Y₁ - gsE Z₂ Y₂| ≤ ε ∧
    ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (lo + ε) (hi - ε) →
      γ * |(k : ℝ) - (Z₁ + Z₂ : ℕ)| ≤ gsE k (pairY Y₁ Y₂ ((b : ℝ) ^ 8))
        - gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) + t * ((k : ℝ) - (Z₁ + Z₂ : ℕ))

/-- **C2, two units: comparison of finite rank** (inputs A1, A2, A4, A11, K1, M0, M2, M6, M7).  In
the setting of C1 there are `γ > 0` and `b₁`, depending on the units, such that for all natural
`b ≥ b₁` there are `K` and `r = (r₁ + 1)(r₂ + 1)` functions `ξ_j ∈ L²` with
`form_Y(Φ) ≥ (E_Y(Z) + γ) ‖Φ‖² - K ∑_j |⟨ξ_j, Φ⟩|²` for all states `Φ` of `Z = Z₁ + Z₂` electrons.

Used by C3 and C8, as the hypothesis of F1: the ground space of `Y` has dimension at most `r`, the
product of the dimensions of the ground spaces of the two units.  The `ξ_j` are not antisymmetric
in general (project them to the antisymmetric subspace); `K` and `ξ_j` may depend on `b`, `γ`
does not. -/
def C2_UnionGround : Prop := ∀ (Y₁ Y₂ : Finset E3) (Z₁ Z₂ r₁ r₂ : ℕ)
  (u₁ : Fin (r₁ + 1) → H1State Z₁) (u₂ : Fin (r₂ + 1) → H1State Z₂) (g₁ g₂ c₁ c₂ lo hi : ℝ),
  GoodUnit Y₁ Z₁ u₁ g₁ c₁ lo hi → GoodUnit Y₂ Z₂ u₂ g₂ c₂ lo hi → 0 < lo → lo < hi →
  ∃ γ : ℝ, 0 < γ ∧ ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b →
    ∃ (K : ℝ) (ξ : Fin ((r₁ + 1) * (r₂ + 1)) → Wavefn (Z₁ + Z₂)), (∀ i, L2 (ξ i)) ∧
      ∀ Φ : H1State (Z₁ + Z₂),
        (gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) + γ) * Φ.normSq
          - K * ∑ i, ‖ovl (ξ i) Φ.ψ‖ ^ 2
        ≤ energy (1 / 2) 1 (ofFinset (pairY Y₁ Y₂ ((b : ℝ) ^ 8))) Φ

/-- **C3, the stretched dimer is a good unit** (inputs A6, A8, C1, C2, F1, F3, F5, H9).  There are
`c > 0` and `b₂` such that for every natural `b ≥ b₂` the dimer `D = {0, L e₃}`, `L = b⁸`, is a good
unit on `[.135, .465]` with one ground state and margin `c`, and `f = √2 (u 0)(·, ↑↓)` has the
properties listed in `IsDimerUnit`: normalised, positive, symmetric, invariant under the isometries
of `D`, unique minimiser without spin and symmetry with the gap `g`.

Used by C7, where one `L` is fixed; C5–C10 take `IsDimerUnit` as a hypothesis.  The margin `c` does
not depend on `b`; the gap `g` does, and no lower bound for it is claimed. -/
def C3_DimerUnit : Prop := ∃ c : ℝ, 0 < c ∧ ∃ b₂ : ℕ, ∀ b : ℕ, b₂ ≤ b →
  ∃ (g : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2), IsDimerUnit ((b : ℝ) ^ 8) g c u f

/-- **C4, the local equation** (inputs A4, A7, A8, A11, C1, F3, K1, K3, M0, M2, M7, M8, T1).  In the
setting of C1 let `A₀ > 0`.  There is `C`, depending on the units and `A₀`, such that for all
natural `b ≥ C`, with `R = b⁸`, `Y = Y₁ ∪ (Y₂ + R e₃)`, `Z = Z₁ + Z₂`:

1. for every neutral labelling the cut-off interaction satisfies
   `|𝒱(x)| ≤ C (1 + S(x))² R⁻³`, `S(x)` the sum of the distances of the electrons to the centres of
   their units; in particular `|𝒱| ≤ C' b² R⁻³`;

and for *every* partition of unity `χ` with constant `A₀` at radius `b` for the centres `0`, `R e₃`
and every normalised ground state `Φ` of `Y` with `Z` electrons:

2. `∑_{lab not neutral} ‖Φ_lab‖² ≤ C e^{-b/C}`;
3. `| binom(Z, Z₁) ‖Φ_lab‖² - 1 | ≤ C e^{-b/C}` for every neutral `lab`;
4. for every neutral `lab` and all spins `s` the scalar function `ψ = Φ_lab(·, s)` is in `H¹`, and
   `|½ ⟨∇h, ∇ψ⟩ + ⟨h, (V₁ + V₂ + 𝒱 - E_Y(Z)) ψ⟩| ≤ C e^{-b/C} ‖h‖_{H¹}` for all scalar `h ∈ H¹`,
   `V_i` the Coulomb potential of the electrons of unit `i` with its own protons.

Used by C5, C6a, C9.  The test functions `h` have no symmetry.  Pieces for different neutral
labellings are permutations of each other: this is algebra (`branch_comp_perm`).  Existence of a
ground state is not claimed. -/
def C4_LocalEquation : Prop := ∀ (Y₁ Y₂ : Finset E3) (Z₁ Z₂ r₁ r₂ : ℕ)
  (u₁ : Fin (r₁ + 1) → H1State Z₁) (u₂ : Fin (r₂ + 1) → H1State Z₂) (g₁ g₂ c₁ c₂ lo hi A₀ : ℝ),
  GoodUnit Y₁ Z₁ u₁ g₁ c₁ lo hi → GoodUnit Y₂ Z₂ u₂ g₂ c₂ lo hi → 0 < lo → lo < hi → 0 < A₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
    (∀ lab : Fin (Z₁ + Z₂) → Option (Fin 2), NeutralLab Z₁ Z₂ lab → ∀ x,
      |cutInt Y₁ Y₂ b ((b : ℝ) ^ 8) lab x| ≤ C * (1 + ∑ j ∈ grp lab (some 0), ‖x j‖
        + ∑ j ∈ grp lab (some 1), ‖x j - ax ((b : ℝ) ^ 8)‖) ^ 2 / ((b : ℝ) ^ 8) ^ 3) ∧
    ∀ χ, IsPartition A₀ b (sites2 ((b : ℝ) ^ 8)) χ → ∀ Φ : H1State (Z₁ + Z₂),
      IsGround (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) Φ →
      ∑ lab with ¬NeutralLab Z₁ Z₂ lab, nSq (branch χ lab Φ.ψ) ≤ C * Real.exp (-(b : ℝ) / C) ∧
      ∀ lab, NeutralLab Z₁ Z₂ lab →
        |((Z₁ + Z₂).choose Z₁ : ℝ) * nSq (branch χ lab Φ.ψ) - 1| ≤ C * Real.exp (-(b : ℝ) / C) ∧
        ∀ s, ∃ ψ : H1Fun (Z₁ + Z₂), (∀ x, ψ.ψ x = branch χ lab Φ.ψ s x) ∧
          ∀ h : H1Fun (Z₁ + Z₂), ‖bform (fun x => coulOn Y₁ (grp lab (some 0)) x
              + coulOn (shiftY ((b : ℝ) ^ 8) Y₂) (grp lab (some 1)) x
              + cutInt Y₁ Y₂ b ((b : ℝ) ^ 8) lab x
              - gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8))) h ψ‖
            ≤ C * Real.exp (-(b : ℝ) / C) * h.h1N

/-! ## The quadrupole moment of the dimer -/

/-- **C5, reduction of the quadrupole moment to one atom** (inputs A6, C4, H9, T1).  Let `A₀ > 0`.
There is `C`, depending on `A₀` only, such that for all natural `b ≥ C`, `L = b⁸`, every dimer unit
at distance `L` and every radial partition of unity, the piece `ψ = dimPiece χ L f` satisfies
`|‖ψ‖² - 1| ≤ C e^{-b/C}` and
`|q(L) - 2 L ∫ X₃ |ψ|² + 2 ∫ 𝒯(X) |ψ|²| ≤ C e^{-b/C}`.

Used by C6b.  The moment of `X₃` is multiplied by `L`: it has to be known to order `L⁻⁷`.  The one
radial profile of the partition makes `ψ(X, Y) = ψ(Y', X')`, `'` the reversal of the third
component; this replaces the moments in `Y` by moments in `X`. -/
def C5_MomentReduction : Prop := ∀ A₀ : ℝ, 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
  ∀ (g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2) (ζ : ℝ → ℝ) (χ : Option (Fin 2) → E3 → ℝ),
  IsDimerUnit ((b : ℝ) ^ 8) g c u f → IsTwoCut A₀ b ((b : ℝ) ^ 8) ζ χ →
    |(∫ x, ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2) - 1| ≤ C * Real.exp (-(b : ℝ) / C) ∧
    |qDim ((b : ℝ) ^ 8) (u 0).ψ
        - 2 * (b : ℝ) ^ 8 * (∫ x, x 0 2 * ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2)
        + 2 * ∫ x, quad (x 0) * ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2|
      ≤ C * Real.exp (-(b : ℝ) / C)

/-- **C6a, expansion of the localised piece** (inputs A6, C1, C4, F2, F3, F7, H9, K5, K8, Q1).  Let
`A₀ > 0`.  There is `C`, depending on `A₀` only, such that for all natural `b ≥ C`, `L = b⁸`, every
dimer unit at distance `L` and every partition of unity, the piece `ψ = dimPiece χ L f` is in `H¹`,
`ψ = κ p + ξ` with `ξ ⟂ p`, and, with `δ = E_D(2) + 1`, `T = h_X + h_Y + 1`:

1. (local equation) `|T(h, ψ) + ⟨h, (𝒱 - δ) ψ⟩| ≤ C e^{-b/C} ‖h‖_{H¹}` for all scalar `h ∈ H¹`,
   `𝒱 = dimInt b L`;
2. `||κ|² - 1| ≤ C L⁻⁶`, `|δ| ≤ C L⁻⁶`, `‖ξ‖_{H¹} ≤ C L⁻³`;
3. `‖ξ + κ (L⁻³ w_W + L⁻⁴ (w_U - w_U^*))‖_{H¹} ≤ C L⁻⁵`, `w_U^*(X, Y) = w_U(Y, X)`.

Used by C6b, which applies F2 (d) to the equation in 1.  The norm of `H¹` is equivalent to the form
norm `tNorm` of F2 with absolute constants (F3 and `T ≥ 0`).  Only the partition property is needed
here, not the radial profile. -/
def C6a_MomentExpansion : Prop := ∀ A₀ : ℝ, 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
  ∀ (g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2) (χ : Option (Fin 2) → E3 → ℝ),
  IsDimerUnit ((b : ℝ) ^ 8) g c u f → IsPartition A₀ b (sites2 ((b : ℝ) ^ 8)) χ →
  ∃ (ψ ξ ρ : H1Fun 2) (κ : ℂ), (∀ x, ψ.ψ x = dimPiece χ ((b : ℝ) ^ 8) f x) ∧
    (∀ x, ψ.ψ x = κ * (pairGs x : ℂ) + ξ.ψ x) ∧ ovlGs ξ.ψ = 0 ∧
    (∀ h : H1Fun 2, ‖bform (fun x => pairPot x + dimInt b ((b : ℝ) ^ 8) x
        - (gsE 2 (dimer ((b : ℝ) ^ 8)) + 1)) h ψ‖ ≤ C * Real.exp (-(b : ℝ) / C) * h.h1N) ∧
    |‖κ‖ ^ 2 - 1| ≤ C / ((b : ℝ) ^ 8) ^ 6 ∧
    |gsE 2 (dimer ((b : ℝ) ^ 8)) + 1| ≤ C / ((b : ℝ) ^ 8) ^ 6 ∧
    ξ.h1N ≤ C / ((b : ℝ) ^ 8) ^ 3 ∧
    (∀ x, ρ.ψ x = ξ.ψ x + κ * (((1 / ((b : ℝ) ^ 8) ^ 3 : ℝ) : ℂ) * w_W.ψ x
      + ((1 / ((b : ℝ) ^ 8) ^ 4 : ℝ) : ℂ) * (w_U.ψ x - w_U.ψ (x ∘ Equiv.swap 0 1)))) ∧
    ρ.h1N ≤ C / ((b : ℝ) ^ 8) ^ 5

/-- **C6b, the moment law** (inputs A4, C5, C6a, F2, F7, H6, H7, K5, K8, Q1).  `L⁶ q(L) → C_Q` along
`L = b⁸`: for every `ε > 0` there is `b₀` such that `|L⁶ q(L) - C_Q| ≤ ε` for all natural `b ≥ b₀`
and every dimer unit at distance `L = b⁸`.

Used by C7.  The number `b₀` depends on `ε` only, not on the gap of the dimer.  A rate (`C b²/L`
follows from the second moments in Q1c) is not claimed; C7 needs only the limit. -/
def C6b_MomentLaw : Prop := ∀ ε : ℝ, 0 < ε → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
  ∀ (g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2), IsDimerUnit ((b : ℝ) ^ 8) g c u f →
    |((b : ℝ) ^ 8) ^ 6 * qDim ((b : ℝ) ^ 8) (u 0).ψ - C_Q| ≤ ε

/-- **C7, a dimer with positive quadrupole moment** (inputs C3, C6b, Q3).  There is a distance `L`
for which `D = {0, L e₃}` is a dimer unit in the sense of C3 and `q(L) > 0`.

Used by C11.  Proved from its inputs below (`C7_of`). -/
def C7_QuadrupolePositive : Prop := ∃ (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2),
  IsDimerUnit L g c u f ∧ 0 < qDim L (u 0).ψ

/-! ## The polar unit -/

/-- **C8, dimer plus hydrogen atom is a good unit** (inputs C1, C2, F1, H9, M0).  For *every* dimer
unit `D` (any `L`, no condition on its quadrupole moment) there are `c' > 0` and `b₄` such that for
all natural `b ≥ b₄` the three protons `P = D ∪ {R e₃}`, `R = b⁸`, are a good unit on `[.14, .46]`
with a frame of two ground states and margin `c'`.

Used by C11.  The two ground states are a spin doublet; the scalar property comes from the spin
flip.  `c'` does not depend on `b`; the gap `g'` does.  By the margin at two electrons
`E_P(2) - E_P(3) ≥ .46 + c'`. -/
def C8_PolarUnitGood : Prop := ∀ (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2),
  IsDimerUnit L g c u f → ∃ c' : ℝ, 0 < c' ∧ ∃ b₄ : ℕ, ∀ b : ℕ, b₄ ≤ b →
    ∃ (g' : ℝ) (v : Fin 2 → H1State 3),
      GoodUnit (r := 1) (trimer L ((b : ℝ) ^ 8)) 3 v g' c' (14 / 100) (46 / 100)

/-- **C9, part (a): the pieces of a ground state of the trimer** (inputs A6, C1, C4, F2, F3, F6, F7,
H4, H6, H9, T1).  Fix a dimer unit and `A₀ > 0`.  There is `C`, depending on both, such that for all
natural `b ≥ C`, `R = b⁸`, every partition of unity and every normalised ground state `Φ` of
`P = trimer L R`, the pieces `ψ_s = polPiece χ R Φ s` (`s` the spins) are in `H¹`,
`ψ_s = κ_s u₀ + ξ_s` with `ξ_s ⟂ u₀ = f ⊗ φ`, and, with `δ = E_P(3) - E_D(2) + ½` and `T` the
form of `(H_D - E_D(2)) + (h + ½)`:

1. (local equation) `|T(h, ψ_s) + ⟨h, (𝒱 - δ) ψ_s⟩| ≤ C e^{-b/C} ‖h‖_{H¹}` for all scalar `h ∈ H¹`,
   `𝒱 = polInt b L R`;
2. `|δ| ≤ C R⁻³` and `‖ξ_s‖_{H¹} ≤ C (|κ_s| R⁻³ + e^{-b/C})`;
3. `|3 ∑_s |κ_s|² - 1| ≤ C R⁻⁶`.

Used by part (b).  No spin sector is distinguished: pieces with small `κ_s` are small. -/
def C9a_PolarPieces : Prop := ∀ (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2) (A₀ : ℝ),
  IsDimerUnit L g c u f → 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
  ∀ χ, IsPartition A₀ b (sites2 ((b : ℝ) ^ 8)) χ → ∀ Φ : H1State 3,
  IsGround (trimer L ((b : ℝ) ^ 8)) Φ →
    |gsE 3 (trimer L ((b : ℝ) ^ 8)) - gsE 2 (dimer L) + 1 / 2| ≤ C / ((b : ℝ) ^ 8) ^ 3 ∧
    ∃ (κ : Spin 3 → ℂ) (ψ ξ : Spin 3 → H1Fun 3),
      (∀ s x, (ψ s).ψ x = polPiece χ ((b : ℝ) ^ 8) Φ.ψ s x) ∧
      (∀ s x, (ψ s).ψ x = κ s * polGs f x + (ξ s).ψ x) ∧
      (∀ s, ∫ x, conj (polGs f x) * (ξ s).ψ x = 0) ∧
      (∀ s, ∀ h : H1Fun 3, ‖bform (fun x => polPot L x + polInt b L ((b : ℝ) ^ 8) x
          - (gsE 3 (trimer L ((b : ℝ) ^ 8)) - gsE 2 (dimer L) + 1 / 2)) h (ψ s)‖
        ≤ C * Real.exp (-(b : ℝ) / C) * h.h1N) ∧
      (∀ s, (ξ s).h1N ≤ C * (‖κ s‖ / ((b : ℝ) ^ 8) ^ 3 + Real.exp (-(b : ℝ) / C))) ∧
      |3 * ∑ s, ‖κ s‖ ^ 2 - 1| ≤ C / ((b : ℝ) ^ 8) ^ 6

/-- **C9, part (b): the dipole of the trimer to second order** (inputs A4, C4, F2, F3, F7, H4, H6,
H9, T1, part (a)).  Fix a dimer unit.  There are a scalar `k_D ∈ H¹((ℝ³)²)`, `k_D ⟂ f`, the response
of the dimer to `O = (x₁)₃ + (x₂)₃ - L`, that is `(H_D - E_D(2)) k_D = O f` weakly, and a constant
`C`, both depending on the dimer unit only, such that for all natural `b ≥ C`, `R = b⁸`, and every
normalised ground state `Φ` of `P = trimer L R` the third component `p₃` of the dipole moment
satisfies
`|p₃ - 2 Re ⟨k_X + k_D ⊗ φ, 𝒱 u₀⟩| ≤ C b² R⁻⁶`,
`k_X = f (1 + |X|/2) X₃ φ` (`polResp`), `u₀ = f ⊗ φ`, `𝒱 = polInt b L R`.

Used by C10.  The statement contains neither the partition of unity nor the pieces.  In the proof
`p₃ = -3 ∑_s ⟨X₃ + O⟩_{ψ_s} + ε_b`, `⟨X₃⟩_{ψ_s} = -2 |κ_s|² Re ⟨k_X, 𝒱 u₀⟩ + O(b² R⁻⁶)`, the same
for `O` with `k_D ⊗ φ`, and `3 ∑_s |κ_s|² = 1 + O(R⁻⁶)`. -/
def C9b_PolarDipole : Prop := ∀ (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2),
  IsDimerUnit L g c u f → ∃ k_D : H1Fun 2, f.ovl k_D = 0 ∧
    WeakEq (fun x => coulOn (dimer L) Finset.univ x - gsE 2 (dimer L)) k_D
      (fun x => ((x 0 2 + x 1 2 - L : ℝ) : ℂ) * f.ψ x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b → ∀ Φ : H1State 3, IsGround (trimer L ((b : ℝ) ^ 8)) Φ →
      |dip (trimer L ((b : ℝ) ^ 8)) Φ.ψ 2
          - 2 * (∫ x, conj (polResp f x + k_D.ψ ![x 0, x 1] * (hyd (x 2) : ℂ))
            * ((polInt b L ((b : ℝ) ^ 8) x : ℂ) * polGs f x)).re|
        ≤ C * (b : ℝ) ^ 2 / ((b : ℝ) ^ 8) ^ 6

/-- **C9, reduction of the dipole of the trimer to scalar functions**: the parts (a) pieces and (b)
dipole.  Both hold for *every* dimer unit; the quadrupole moment does not occur.

Used by C10 (part (b)). -/
def C9_PolarReduction : Prop := C9a_PolarPieces ∧ C9b_PolarDipole

/-- **C10, the dipole law** (inputs C9, H7, K5, K8, T1).  For every dimer unit
`R⁴ p₃(P) → (27/2) q(L)` along `R = b⁸`: for every `ε > 0` there is `b₅`, depending on the dimer
unit and `ε`, such that `|R⁴ p₃ - (27/2) q(L)| ≤ ε` for all natural `b ≥ b₅` and every normalised
ground state of `P = trimer L R`, `p₃` the third component of its dipole moment.

Used by C11, together with C7: if `q(L) > 0` then `p₃ > 0` for large `b`.  The factor is
`27/2 = 3 α`, `α = 9/2` the polarisability of hydrogen, `3 q/R⁴` the field of the quadrupole on its
axis.  A rate (`C/R`) and the vanishing of the other two components are not claimed. -/
def C10_DipoleLaw : Prop := ∀ (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2),
  IsDimerUnit L g c u f → ∀ ε : ℝ, 0 < ε → ∃ b₅ : ℕ, ∀ b : ℕ, b₅ ≤ b → ∀ Φ : H1State 3,
    IsGround (trimer L ((b : ℝ) ^ 8)) Φ →
      |((b : ℝ) ^ 8) ^ 4 * dip (trimer L ((b : ℝ) ^ 8)) Φ.ψ 2 - 27 / 2 * qDim L (u 0).ψ| ≤ ε

/-! # Sanity checks of the definitions -/

/-- On the diagonal `bform` is the energy form `sform`. -/
theorem bform_self (V : Pos N → ℝ) (f : H1Fun N) : bform V f f = (sform V f : ℂ) := by
  simp only [bform, sform, Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sum, ← integral_complex_ofReal]
  push_cast
  rfl

/-- `⟨Ψ, Ψ⟩ = ‖Ψ‖²`. -/
theorem ovl_self (Ψ : Wavefn n) : ovl Ψ Ψ = (nSq Ψ : ℂ) := by
  simp only [ovl, nSq, Complex.conj_mul', Complex.ofReal_sum, ← integral_complex_ofReal]
  push_cast
  rfl

/-- Two single protons at distance `L` are the dimer. -/
theorem pairY_dimer (L : ℝ) : pairY {0} {0} L = dimer L := by
  ext a
  simp [pairY, shiftY, dimer]

/-- A dimer and a single proton at distance `R` are the trimer. -/
theorem pairY_trimer (L R : ℝ) : pairY (dimer L) {0} R = trimer L R := by
  ext a
  simp [pairY, shiftY, dimer, trimer]

/-- The repulsion of the protons of two disjoint sets. -/
theorem nucRep_union {Y₁ Y₂ : Finset E3} (h : Disjoint Y₁ Y₂) :
    nucRep (Y₁ ∪ Y₂) = nucRep Y₁ + nucRep Y₂ + ∑ a ∈ Y₁, ∑ c ∈ Y₂, 1 / ‖a - c‖ := by
  have h1 : ∑ a ∈ Y₁, ∑ c ∈ Y₂, (if a ≠ c then 1 / ‖a - c‖ else 0)
      = ∑ a ∈ Y₁, ∑ c ∈ Y₂, 1 / ‖a - c‖ :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc =>
      ite_eq_left fun hac : a = c => Finset.disjoint_left.1 h ha (hac ▸ hc)
  have h2 : ∑ a ∈ Y₂, ∑ c ∈ Y₁, (if a ≠ c then 1 / ‖a - c‖ else 0)
      = ∑ a ∈ Y₁, ∑ c ∈ Y₂, 1 / ‖a - c‖ := by
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [ne_comm, norm_sub_rev]
  simp only [nucRep, Finset.sum_filter, Finset.sum_union h, Finset.sum_add_distrib, h1, h2]
  ring

/-- The repulsion of two disjoint groups of electrons. -/
theorem sum_lt_union {S₁ S₂ : Finset (Fin n)} (h : Disjoint S₁ S₂) (x : Pos n) :
    ∑ j ∈ S₁ ∪ S₂, ∑ l ∈ S₁ ∪ S₂ with j < l, 1 / ‖x j - x l‖
      = ∑ j ∈ S₁, ∑ l ∈ S₁ with j < l, 1 / ‖x j - x l‖
        + ∑ j ∈ S₂, ∑ l ∈ S₂ with j < l, 1 / ‖x j - x l‖
        + ∑ j ∈ S₁, ∑ l ∈ S₂, 1 / ‖x j - x l‖ := by
  have h1 : ∑ j ∈ S₂, ∑ l ∈ S₁, (if j < l then 1 / ‖x j - x l‖ else 0)
      + ∑ j ∈ S₁, ∑ l ∈ S₂, (if j < l then 1 / ‖x j - x l‖ else 0)
      = ∑ j ∈ S₁, ∑ l ∈ S₂, 1 / ‖x j - x l‖ := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hjl : j ≠ l := fun e => Finset.disjoint_left.1 h hj (e ▸ hl)
    rw [norm_sub_rev (x l) (x j)]
    rcases lt_or_gt_of_ne hjl with e | e
    · simp [e, e.not_gt]
    · simp [e, e.not_gt]
  simp only [Finset.sum_filter, Finset.sum_union h, Finset.sum_add_distrib, ← h1]
  ring

/-- The potential of two units is the sum of the potentials of the units and of `inter`. -/
theorem coulOn_union {Y₁ Y₂ : Finset E3} (hY : Disjoint Y₁ Y₂) {S₁ S₂ : Finset (Fin n)}
    (hS : Disjoint S₁ S₂) (x : Pos n) :
    coulOn (Y₁ ∪ Y₂) (S₁ ∪ S₂) x
      = coulOn Y₁ S₁ x + coulOn Y₂ S₂ x + inter Y₁ Y₂ S₁ S₂ x := by
  simp only [coulOn, sum_lt_union hS, nucRep_union hY, inter]
  simp only [Finset.sum_union hS, Finset.sum_union hY, Finset.sum_add_distrib]
  ring

/-- `|L e₃| = |L|`. -/
theorem norm_ax (L : ℝ) : ‖ax L‖ = |L| := by simp [ax]

/-! ## The general and the explicit potentials agree -/

/-- `cutInt` for the dimer in relative coordinates is `dimInt`. -/
theorem cutInt_dimer {b L : ℝ} (hL : 0 < L) (x : Pos 2) :
    cutInt {0} {0} b L labD ![x 0, ax L + x 1] = dimInt b L x := by
  have h0 : grp labD (some 0) = {0} := by decide
  have h1 : grp labD (some 1) = {1} := by decide
  simp only [cutInt, dimInt, inter, shiftY, h0, h1, Finset.image_singleton, Finset.sum_singleton,
    Finset.mem_singleton, forall_eq, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left,
    add_zero, zero_sub, sub_zero, norm_neg, norm_ax, abs_of_pos hL]
  rw [norm_sub_rev (x 0) (ax L), norm_sub_rev (x 0) (ax L + x 1)]

/-- `cutInt` for the trimer in relative coordinates is `polInt`. -/
theorem cutInt_trimer {b L R : ℝ} (x : Pos 3) :
    cutInt (dimer L) {0} b R labP ![x 0, x 1, ax R + x 2] = polInt b L R x := by
  have h0 : grp labP (some 0) = {0, 1} := by decide
  have h1 : grp labP (some 1) = {2} := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [cutInt, polInt, inter, shiftY, h0, h1, Finset.image_singleton, Finset.sum_singleton,
    Finset.mem_insert, forall_eq_or_imp, Finset.sum_pair h01, Finset.sum_sub_distrib, add_zero,
    Finset.mem_singleton, forall_eq, Matrix.cons_val, add_sub_cancel_left, and_assoc,
    norm_sub_rev _ (ax R), norm_sub_rev _ (ax R + x 2)]
  split_ifs
  · ring
  · rfl

/-- The potentials of the two atoms of the dimer, in relative coordinates, are those of `T - 1`. -/
theorem coulOn_labD {L : ℝ} (x : Pos 2) :
    coulOn {0} (grp labD (some 0)) ![x 0, ax L + x 1]
      + coulOn (shiftY L {0}) (grp labD (some 1)) ![x 0, ax L + x 1] = pairPot x - 1 := by
  have h0 : grp labD (some 0) = {0} := by decide
  have h1 : grp labD (some 1) = {1} := by decide
  simp [coulOn, h0, h1, shiftY, nucRep, pairPot, Finset.sum_filter]
  ring

/-- The potentials of dimer and atom, in relative coordinates, are those of `T + E_D(2) - ½`. -/
theorem coulOn_labP {L R : ℝ} (x : Pos 3) :
    coulOn (dimer L) (grp labP (some 0)) ![x 0, x 1, ax R + x 2]
      + coulOn (shiftY R {0}) (grp labP (some 1)) ![x 0, x 1, ax R + x 2]
      = polPot L x + gsE 2 (dimer L) - 1 / 2 := by
  have h0 : grp labP (some 0) = {0, 1} := by decide
  have h1 : grp labP (some 1) = {2} := by decide
  simp [coulOn, h0, h1, shiftY, nucRep, polPot, Finset.sum_filter, Fin.sum_univ_two]
  ring

/-! ## Labellings and pieces -/

/-- A neutral labelling of `Z₁ + Z₂` electrons has no exterior electron. -/
theorem NeutralLab.grp_none {Z₁ Z₂ : ℕ} {lab : Fin (Z₁ + Z₂) → Option (Fin 2)}
    (h : NeutralLab Z₁ Z₂ lab) : grp lab none = ∅ := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := lab) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option, Fin.sum_univ_two] at h1
  have h2 : Z₁ + Z₂ = (grp lab none).card
    + ((grp lab (some 0)).card + (grp lab (some 1)).card) := h1
  have h3 := h.1
  have h4 := h.2
  exact Finset.card_eq_zero.1 (by omega)

/-- Any two neutral labellings differ by a permutation of the electrons. -/
theorem NeutralLab.exists_perm {Z₁ Z₂ : ℕ} {lab lab' : Fin (Z₁ + Z₂) → Option (Fin 2)}
    (h : NeutralLab Z₁ Z₂ lab) (h' : NeutralLab Z₁ Z₂ lab') :
    ∃ π : Equiv.Perm (Fin (Z₁ + Z₂)), lab' = lab ∘ π := by
  have hc : ∀ o, Fintype.card {j // lab' j = o} = Fintype.card {j // lab j = o} := fun o => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change (grp lab' o).card = (grp lab o).card
    match o with
    | none => rw [h.grp_none, h'.grp_none]
    | some 0 => rw [h.1, h'.1]
    | some 1 => rw [h.2, h'.2]
  refine ⟨Equiv.ofFiberEquiv fun o => Fintype.equivOfCardEq (hc o), funext fun j => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ j).symm

/-- The piece of an antisymmetric state for the labelling `lab ∘ π` is the piece for `lab` with the
electrons permuted: `Φ_{lab ∘ π}(x ∘ π, s ∘ π) = (-1)^π Φ_lab(x, s)`. -/
theorem branch_comp_perm {m : ℕ} (χ : Option (Fin m) → E3 → ℝ) (lab : Fin n → Option (Fin m))
    {Φ : Wavefn n} (hΦ : Antisymm Φ) (π : Equiv.Perm (Fin n)) (s : Spin n) (x : Pos n) :
    branch χ (lab ∘ π) Φ (s ∘ π) (x ∘ π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * branch χ lab Φ s x := by
  have h := hΦ π (fun j hj => absurd (Finset.mem_univ j) hj) s x
  have h1 : ∏ j, χ ((lab ∘ π) j) ((x ∘ π) j) = ∏ j, χ (lab j) (x j) :=
    Equiv.prod_comp π fun j => χ (lab j) (x j)
  rw [branch, branch, h, h1]
  ring

/-- Radial partitions of unity for two centres exist, by A4. -/
theorem exists_isTwoCut (h : A4_Localisation) : ∃ (A₀ : ℝ) (ζ : ℝ → ℝ), 0 < A₀ ∧
    ∀ b R : ℝ, 0 < b → 4 * b ≤ R → ∃ χ, IsTwoCut A₀ b R ζ χ := by
  obtain ⟨A₀, ζ, hA, h⟩ := h.1
  refine ⟨A₀, ζ, hA, fun b R hb hR => ?_⟩
  obtain ⟨χ, h1, h2, -⟩ := h 2 (sites2 R) b hb (by
    have h0 : 4 * b ≤ ‖ax R‖ := by rw [norm_ax]; exact hR.trans (le_abs_self R)
    intro i l hil
    fin_cases i <;> fin_cases l <;> simp_all [sites2])
  exact ⟨χ, h1, h2⟩

/-- The exact identity behind C5: with electrons at `X` and `L e₃ + Y`, about the midpoint of the
dimer, `∑_{a ∈ D} 𝒯(a) - 𝒯(electrons) = L (X₃ - Y₃) - 𝒯(X) - 𝒯(Y)`; the constant `L²/2` cancels. -/
theorem quad_dimer_eq {L : ℝ} (hL : L ≠ 0) (X Y : E3) :
    ∑ a ∈ dimer L, quad (a - ax (L / 2)) - (quad (X - ax (L / 2)) + quad (ax L + Y - ax (L / 2)))
      = L * (X 2 - Y 2) - quad X - quad Y := by
  have h : (0 : E3) ≠ ax L := fun h => hL (by simpa [ax] using congrArg (fun v : E3 => v 2) h.symm)
  rw [dimer, Finset.sum_pair h]
  simp [quad, ax]
  ring

/-- Means in the ground state of the dimer are means in the scalar function `f`. -/
theorem IsDimerUnit.mean_eq {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}
    (h : IsDimerUnit L g c u f) (F : Pos 2 → ℝ) :
    mean (u 0).ψ F = ∫ x, F x * ‖f.ψ x‖ ^ 2 := by
  have e10 : ∀ x, ‖(u 0).ψ ![1, 0] x‖ ^ 2 = 1 / 2 * ‖f.ψ x‖ ^ 2 := fun x => by
    rw [h.comp x, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt two_pos.le]
    ring
  have e01 : ∀ᵐ x, ‖(u 0).ψ ![0, 1] x‖ ^ 2 = 1 / 2 * ‖f.ψ x‖ ^ 2 := by
    filter_upwards [h.symm] with x hx
    have h1 := (u 0).antisymm (Equiv.swap 0 1) ![1, 0] (x ∘ Equiv.swap 0 1)
    have h2 : (![1, 0] : Spin 2) ∘ Equiv.swap 0 1 = ![0, 1] := by decide
    have h3 : (x ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = x := by
      funext j
      simp
    rw [h2, h3] at h1
    rw [h1, norm_mul, mul_pow, e10, hx]
    simp
  have key : mean (u 0).ψ F = ∑ s : Spin 2, if s 0 = s 1 then 0 else
      1 / 2 * ∫ x, F x * ‖f.ψ x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [h.parallel s hs] with x hx
      simp [hx]
    · rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have h4 : s = ![1, 0] ∨ s = ![0, 1] := by revert s; decide
      rcases h4 with rfl | rfl
      · filter_upwards with x
        rw [e10]; ring
      · filter_upwards [e01] with x hx
        rw [hx]; ring
  rw [key, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    show (Finset.univ.filter fun s : Spin 2 => ¬s 0 = s 1).card = 2 by decide]
  rw [nsmul_eq_mul]
  push_cast
  ring

/-! # Joins: nodes from others, with all inputs as hypotheses -/

/-- The error of a neutral cell may be increased. -/
theorem IsNeutralCell.mono {g A₀ b η η' e : ℝ} {y : E3} {Y : Finset E3} {Z : ℕ}
    {u : Fin (r + 1) → Wavefn Z} (h : IsNeutralCell g A₀ b η y Y Z u e) (hη : η ≤ η') :
    IsNeutralCell g A₀ b η' y Y Z u e :=
  { h with
    neutral := fun D hD h1 h2 f hf ha hs => by
      have h3 := h.neutral D hD h1 h2 f hf ha hs
      have h4 : 0 ≤ nSq f :=
        Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _
      nlinarith [mul_nonneg (sub_nonneg.2 hη) h4]
    upper := fun ε hε => by
      obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := h.upper ε hε
      exact ⟨f, h1, h2, h3, h4, by linarith, h6⟩ }

/-- A neutral cell with the estimate for charged cells is a cell. -/
theorem IsNeutralCell.isCell {q : Quality} {b η e : ℝ} {y : E3} {Y : Finset E3} {Z : ℕ}
    {u : Fin (r + 1) → Wavefn Z} (h : IsNeutralCell q.g q.A₀ b η y Y Z u e) (hZ : Z ≤ q.Z₀)
    (hc : ∀ k : ℕ, k ≠ Z → ∀ t ∈ Set.Icc q.lo q.hi, ∀ f : Wavefn k, Smooth f →
      Antisymm f → SuppIn (Metric.closedBall y b) Finset.univ f →
      (e + q.c * |(k : ℝ) - Z| + q.τ * ((1 + k) ^ 2 / b + (1 + k))) * nSq f
        ≤ formOn Y Finset.univ f + t * ((k : ℝ) - Z) * nSq f) :
    IsCell q b η y Y Z u e :=
  { h with card_le := hZ, charged := hc }

/-- **M2 from M1 and M2a.** -/
theorem M2_of (h1 : M1_ChargedCell) (h2 : M2a_NeutralCell) : M2_CellOfUnit := by
  intro Y Z r u g c lo hi c₀ A₀ hU hlo hle hc₀ hA₀
  obtain ⟨C, hC, h2⟩ := h2 Y Z r u g c lo hi A₀ hU hlo hle hA₀
  obtain ⟨τ, hτ, b₀, h1⟩ := h1 Y Z c lo hi hU.card_eq hU.margin_pos hU.margin
  have hg := hU.gap_pos
  have hc := hU.margin_pos
  refine ⟨⟨Z, 3 / 4 * g, c / 2, τ, c₀, A₀, lo, hi⟩,
    ⟨by positivity, by positivity, hτ, hc₀, hA₀, hlo, hle⟩, rfl, rfl, rfl, rfl,
    max C b₀, lt_max_of_lt_left hC, fun b hb => ?_⟩
  obtain ⟨û, hcell, hdip⟩ := h2 b ((le_max_left _ _).trans hb)
  have hb0 : 0 ≤ b := hC.le.trans ((le_max_left _ _).trans hb)
  have hη : C * Real.exp (-b / C) ≤ max C b₀ * Real.exp (-b / max C b₀) := by
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hC.le.trans (le_max_left _ _))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hb0 hC (le_max_left _ _)
  exact ⟨û, (hcell.mono hη).isCell le_rfl (h1 b ((le_max_right _ _).trans hb)),
    fun a => (hdip a).trans hη⟩

/-- **C7 from C3, C6b, Q3.** -/
theorem C7_of (h3 : C3_DimerUnit) (h6 : C6b_MomentLaw) (hQ : Q3_CertPositive) :
    C7_QuadrupolePositive := by
  obtain ⟨c, -, b₂, h3⟩ := h3
  obtain ⟨b₀, h6⟩ := h6 1 one_pos
  obtain ⟨g, u, f, hD⟩ := h3 (max b₂ b₀) (le_max_left _ _)
  have h := abs_le.1 (h6 _ (le_max_right b₂ b₀) g c u f hD)
  have hQ' : 300 ≤ C_Q := hQ
  refine ⟨_, g, c, u, f, hD, pos_of_mul_pos_right (a := (((max b₂ b₀ : ℕ) : ℝ) ^ 8) ^ 6) ?_ ?_⟩
  · linarith [h.1]
  · positivity

/-- **C11 from C7, C8, C10.** -/
theorem C11_of (h7 : C7_QuadrupolePositive) (h8 : C8_PolarUnitGood) (h10 : C10_DipoleLaw) :
    C11_PolarUnit := by
  obtain ⟨L, g, c, u, f, hD, hq⟩ := h7
  obtain ⟨c', -, b₄, h8⟩ := h8 L g c u f hD
  obtain ⟨b₅, h10⟩ := h10 L g c u f hD (qDim L (u 0).ψ) hq
  obtain ⟨g', v, hv⟩ := h8 (max b₄ b₅) (le_max_left _ _)
  refine ⟨_, 3, 1, v, g', c', hv, 2, fun h0 => ?_⟩
  have h1 : (v 0).normSq = 1 := by
    have h2 := hv.frame.2 0 0
    rw [ovl_self, ite_eq_left rfl] at h2
    exact_mod_cast h2
  have h := abs_le.1 (h10 _ (le_max_right b₄ b₅) (v 0) ⟨h1, hv.ground 0⟩)
  rw [h0] at h
  linarith [h.1]

end D69N
