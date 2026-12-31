/-
D69N formalization, the route to `WitnessHartree`: definitions.
The mathematics is in `BLUEPRINT.md` (§3.1, §3.2); no node of the route is proved here.
-/
module

public import D69N.Foundations.HydrogenTrial
public import D69N.Foundations.SmoothState
public import D69N.Foundations.StateOps
public import Mathlib.Data.Finsupp.Basic

/-!
# Definitions of the route to `WitnessHartree`

This file fixes the objects that the nodes of `BLUEPRINT.md` speak about.  The statements of the
nodes are in `D69N/Route/Statements.lean` and `D69N/Route/StatementsStage1.lean`.  The only theorems
here are sanity checks of the definitions.

Units are hartree units: `κ = 1/2`, `g = 1`.  All nuclei are protons.

## Conventions

* `mean Ψ F` is `⟨Ψ, F Ψ⟩`.  It is not divided by `‖Ψ‖²`.
* A group of electrons is a finset `S` of `Fin n`.  `formOn Y S Ψ` is the energy of the electrons in
  `S`; it contains the whole repulsion of the protons `Y`, for every `S` (`coulOn_empty`).
* `glue S h y z` is the configuration equal to `y` on `S` (in increasing order) and to `z` outside.
* `Fin (r + 1)` as index set makes an orthonormal frame nonempty; `u 0` is the reference state.
* Integrals are Bochner integrals: `∫ f = 0` if `f` is not integrable.  In `ℝ`, `a / 0 = 0`.
  Every definition below is meant for functions for which the integrals converge; the nodes supply
  the hypotheses.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {n k r N : ℕ}

/-! ## Proton sets, wavefunctions, forms on a group of electrons -/

/-- Linear isometries of `ℝ³`, reflections included (written without the arrow notation, which the
gate rejects). -/
abbrev Isom3 : Type := LinearIsometryEquiv (RingHom.id ℝ) E3 E3

/-- A finite set `Y` of points of `ℝ³` as a system of protons. -/
noncomputable def ofFinset (Y : Finset E3) : Molecule :=
  ⟨Y.card, fun i => (Y.equivFin.symm i : E3), fun _ => 1⟩

/-- `E_Y(k)`: the ground state energy of `k` electrons in the field of the protons `Y`, in hartree
units, repulsion of the protons included. -/
noncomputable abbrev gsE (k : ℕ) (Y : Finset E3) : ℝ := groundEnergy (1 / 2) 1 k (ofFinset Y)

/-- `‖Ψ‖² = ∑_s ∫ |Ψ_s|²`. -/
noncomputable def nSq (Ψ : Wavefn n) : ℝ := ∑ s, ∫ x, ‖Ψ s x‖ ^ 2

/-- `⟨Φ, Ψ⟩ = ∑_s ∫ conj(Φ_s) Ψ_s`. -/
noncomputable def ovl (Φ Ψ : Wavefn n) : ℂ := ∑ s, ∫ x, conj (Φ s x) * Ψ s x

/-- `⟨Ψ, F Ψ⟩ = ∑_s ∫ F |Ψ_s|²` for a real function `F` of the positions (not normalised). -/
noncomputable def mean (Ψ : Wavefn n) (F : Pos n → ℝ) : ℝ := ∑ s, ∫ x, F x * ‖Ψ s x‖ ^ 2

/-- Kinetic form `∑_{j ∈ S} ‖∇_j Ψ‖²`, without the factor `1/2`, with classical derivatives. -/
noncomputable def kinOn (S : Finset (Fin n)) (Ψ : Wavefn n) : ℝ :=
  ∑ s, ∑ j ∈ S, ∑ a, ∫ x, ‖partialDeriv (Ψ s) j a x‖ ^ 2

/-- Repulsion of the protons of `Y`: `∑_{ {a, c} ⊂ Y } 1/|a - c|`, written as half the sum over the
ordered pairs `a ≠ c`. -/
noncomputable def nucRep (Y : Finset E3) : ℝ :=
  (∑ a ∈ Y, ∑ c ∈ Y with a ≠ c, 1 / ‖a - c‖) / 2

/-- Coulomb energy of the electrons in `S` with the protons `Y` and among themselves, plus the
repulsion of the protons. -/
noncomputable def coulOn (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) : ℝ :=
  -(∑ j ∈ S, ∑ a ∈ Y, 1 / ‖x j - a‖)
    + (∑ j ∈ S, ∑ l ∈ S with j < l, 1 / ‖x j - x l‖) + nucRep Y

/-- Energy form `form_Y(S; Ψ) = ½ ∑_{j ∈ S} ‖∇_j Ψ‖² + ⟨Ψ, coulOn Y S Ψ⟩` of the electrons in `S`
in the field of `Y`.  It is used for smooth functions. -/
noncomputable def formOn (Y : Finset E3) (S : Finset (Fin n)) (Ψ : Wavefn n) : ℝ :=
  1 / 2 * kinOn S Ψ + mean Ψ (coulOn Y S)

/-- All spin components are in `C_c^∞`. -/
def Smooth (Ψ : Wavefn n) : Prop := ∀ s, IsTestFunction (Ψ s)

/-- All spin components are in `L²`. -/
def L2 (Ψ : Wavefn n) : Prop := ∀ s, MemLp (Ψ s) 2 volume

/-- Antisymmetry under the permutations that move only electrons of `S`. -/
def AntisymmOn (S : Finset (Fin n)) (Ψ : Wavefn n) : Prop :=
  ∀ π : Equiv.Perm (Fin n), (∀ j ∉ S, π j = j) → ∀ s x,
    Ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ s x

/-- Antisymmetry in all electrons. -/
abbrev Antisymm (Ψ : Wavefn n) : Prop := AntisymmOn Finset.univ Ψ

/-- `Ψ` vanishes unless all electrons of `S` are in `U` (pointwise, not almost everywhere). -/
def SuppIn (U : Set E3) (S : Finset (Fin n)) (Ψ : Wavefn n) : Prop :=
  ∀ s x, Ψ s x ≠ 0 → ∀ j ∈ S, x j ∈ U

/-! ## Fibres over the electrons outside a group, excited mass -/

/-- The configuration equal to `y` on the group `S`, in increasing order, and to `z` outside `S`. -/
noncomputable def glue {α : Type} (S : Finset (Fin n)) (h : S.card = k) (y : Fin k → α)
    (z : {j // j ∉ S} → α) : Fin n → α :=
  fun j => if hj : j ∈ S then y ((S.orderIsoOfFin h).symm ⟨j, hj⟩) else z ⟨j, hj⟩

/-- The fibre of `J` at the spins `t'` and the positions `z` of the electrons outside `S`: a
function of the `k = |S|` electrons in `S`. -/
noncomputable def fibre (S : Finset (Fin n)) (h : S.card = k) (J : Wavefn n)
    (t' : {j // j ∉ S} → Fin 2) (z : {j // j ∉ S} → E3) : Wavefn k :=
  fun t y => J (glue S h t t') (glue S h y z)

/-- `‖f‖² - ‖P f‖²`, `P` the projection onto the span of the orthonormal frame `u`. -/
noncomputable def defect (u : Fin r → Wavefn k) (f : Wavefn k) : ℝ :=
  nSq f - ∑ i, ‖ovl (u i) f‖ ^ 2

/-- `‖Q_S J‖²`: the mass of `J` outside the span of the frame `u` in the electrons of `S`, that is
the integral of `defect u` over the fibres of `J`. -/
noncomputable def excOn (u : Fin r → Wavefn k) (S : Finset (Fin n)) (h : S.card = k)
    (J : Wavefn n) : ℝ :=
  ∑ t', ∫ z, defect u (fibre S h J t' z)

/-- Mean of `X` over the electrons of `S` in the state `v`, the other electrons kept fixed. -/
noncomputable def meanOver (v : Wavefn k) (S : Finset (Fin n)) (h : S.card = k)
    (X : Pos n → ℝ) (x : Pos n) : ℝ :=
  mean v fun y => X (glue S h y fun j => x j)

/-- `u` is an orthonormal family in `L²` (spins included). -/
def Frame (u : Fin r → Wavefn k) : Prop :=
  (∀ i, L2 (u i)) ∧ ∀ i j, ovl (u i) (u j) = if i = j then 1 else 0

/-- Bounded measurable symmetric functions of the positions act as scalars on the span of `u`:
`⟨u_i, F u_j⟩ = a δ_{ij}` with a real number `a` depending on `F`.  For a frame of one element this
is automatic (`scalarOn_fin_one`). -/
def ScalarOn (u : Fin r → Wavefn k) : Prop :=
  ∀ F : Pos k → ℝ, Measurable F → (∃ M, ∀ x, |F x| ≤ M) →
    (∀ (π : Equiv.Perm (Fin k)) x, F (x ∘ π) = F x) → ∃ a : ℝ, ∀ i j,
      ∑ s, ∫ x, conj (u i s x) * (F x : ℂ) * u j s x = if i = j then (a : ℂ) else 0

/-! ## Units (free space) -/

/-- A good unit: `Z` protons `Y` whose neutral ground space has the orthonormal frame `u`, a gap
`g`, scalar position functions, and charge margins `c` for all tilts in `[lo, hi]`:
`E_Y(k) - E_Y(Z) + t (k - Z) ≥ c |k - Z|` for all `k` and all `t ∈ [lo, hi]`.  That hydrogen is a
good unit is node H9; no instance is given in this file. -/
structure GoodUnit (Y : Finset E3) (Z : ℕ) (u : Fin (r + 1) → H1State Z) (g c lo hi : ℝ) :
    Prop where
  /-- The unit is neutral with `Z` electrons. -/
  card_eq : Y.card = Z
  /-- There is at least one proton. -/
  pos : 0 < Z
  /-- The gap is positive. -/
  gap_pos : 0 < g
  /-- The margin is positive. -/
  margin_pos : 0 < c
  /-- The ground states `u i` are orthonormal. -/
  frame : Frame fun i => (u i).ψ
  /-- The `u i` are ground states. -/
  ground : ∀ i, energy (1 / 2) 1 (ofFinset Y) (u i) = gsE Z Y
  /-- Gap: `form(Φ) ≥ E_Y(Z) ‖Φ‖² + g ‖Φ - P Φ‖²`; so the `u i` span the ground space. -/
  gap : ∀ Φ : H1State Z, gsE Z Y * Φ.normSq + g * defect (fun i => (u i).ψ) Φ.ψ
    ≤ energy (1 / 2) 1 (ofFinset Y) Φ
  /-- Symmetric functions of the positions are scalars on the ground space. -/
  scalar : ScalarOn fun i => (u i).ψ
  /-- Charge margins on the window `[lo, hi]`. -/
  margin : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc lo hi →
    c * |(k : ℝ) - Z| ≤ gsE k Y - gsE Z Y + t * ((k : ℝ) - Z)

/-- Component `a` of the dipole moment (protons minus electrons) of the state `v`. -/
noncomputable def dip (Y : Finset E3) (v : Wavefn k) (a : Fin 3) : ℝ :=
  ∑ y ∈ Y, y a - mean v fun x => ∑ j, x j a

/-! ## The smearing kernel, point charges, the partition of unity -/

/-- `w` is a positive definite kernel equal to `1/|x|` for `|x| ≥ s`, at most `1/|x|` everywhere and
bounded by `c₀/s`.  Existence with an absolute `c₀` is node K1. -/
structure IsKernel (c₀ s : ℝ) (w : E3 → ℝ) : Prop where
  /-- `w` is measurable. -/
  meas : Measurable w
  /-- `w ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ w x
  /-- `w` is even. -/
  even : ∀ x, w (-x) = w x
  /-- `w` is the Coulomb kernel at distances at least `s`. -/
  eq_coulomb : ∀ x, s ≤ ‖x‖ → w x = 1 / ‖x‖
  /-- `w` is at most the Coulomb kernel. -/
  le_coulomb : ∀ x, x ≠ 0 → w x ≤ 1 / ‖x‖
  /-- `w ≤ c₀/s`, also at `0`. -/
  le_const : ∀ x, w x ≤ c₀ / s
  /-- `∑_{i,j} q_i q_j w(x_i - x_j) ≥ 0` for all finite families, coinciding points allowed. -/
  posDef : ∀ (n : ℕ) (q : Fin n → ℝ) (x : Fin n → E3), 0 ≤ ∑ i, ∑ j, q i * q j * w (x i - x j)

/-- Finite signed point charges. -/
abbrev Charge : Type := E3 →₀ ℝ

/-- The potential `∑_a ρ(a) w(z - a)` of `ρ` at `z`. -/
noncomputable def pot (w : E3 → ℝ) (ρ : Charge) (z : E3) : ℝ := ρ.sum fun a q => q * w (z - a)

/-- The interaction `D_w(σ, ρ) = ∑_{a,c} σ(a) ρ(c) w(a - c)`. -/
noncomputable def Dw (w : E3 → ℝ) (σ ρ : Charge) : ℝ := σ.sum fun a q => q * pot w ρ a

/-- The total variation `|ρ| = ∑_a |ρ(a)|`. -/
noncomputable def absCharge (ρ : Charge) : ℝ := ρ.sum fun _ q => |q|

/-- `ρ` has total charge `0` and lives in the closed ball of radius `b` about `y`. -/
def NeutralIn (y : E3) (b : ℝ) (ρ : Charge) : Prop :=
  (ρ.sum fun _ q => q) = 0 ∧ ∀ a ∈ ρ.support, ‖a - y‖ ≤ b

/-- Charge of the protons `Y` and the electrons of `S` at the configuration `x`. -/
noncomputable def chg (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) : Charge :=
  ∑ a ∈ Y, Finsupp.single a 1 - ∑ j ∈ S, Finsupp.single (x j) 1

/-- Smooth partition of unity `∑_o χ_o² = 1` subordinate to the balls `B(y_i, b)`; the index `none`
is the exterior.  Existence with an absolute `A₀` is node A4. -/
structure IsPartition {m : ℕ} (A₀ b : ℝ) (y : Fin m → E3) (χ : Option (Fin m) → E3 → ℝ) :
    Prop where
  /-- All functions are smooth. -/
  smooth : ∀ o, ContDiff ℝ ∞ (χ o)
  /-- The squares add up to `1`. -/
  sum_sq : ∀ x, ∑ o, χ o x ^ 2 = 1
  /-- `χ_i` vanishes at distance at least `b` from `y_i`. -/
  supp : ∀ i x, b ≤ ‖x - y i‖ → χ (some i) x = 0
  /-- `χ_i = 1` on the ball of radius `b/2` about `y_i`. -/
  one : ∀ i x, ‖x - y i‖ ≤ b / 2 → χ (some i) x = 1
  /-- `∑_o |∇χ_o|² ≤ A₀/b²`. -/
  grad_le : ∀ x, ∑ o, ‖fderiv ℝ (χ o) x‖ ^ 2 ≤ A₀ / b ^ 2
  /-- The gradients vanish on the balls of radius `b/2` about the centres. -/
  grad_zero : ∀ i x, ‖x - y i‖ ≤ b / 2 → ∀ o, fderiv ℝ (χ o) x = 0

/-- The localisation debit `½ ∑_o |∇χ_o|²`. -/
noncomputable def debit {m : ℕ} (χ : Option (Fin m) → E3 → ℝ) (x : E3) : ℝ :=
  1 / 2 * ∑ o, ‖fderiv ℝ (χ o) x‖ ^ 2

/-- The branch `Ψ_lab = ∏_j χ_{lab j}(x_j) Ψ` of `Ψ` for the labelling `lab` of the electrons. -/
noncomputable def branch {m : ℕ} (χ : Option (Fin m) → E3 → ℝ) (lab : Fin n → Option (Fin m))
    (Ψ : Wavefn n) : Wavefn n := fun s x => ((∏ j, χ (lab j) (x j) : ℝ) : ℂ) * Ψ s x

/-- The electrons with label `o`. -/
def grp {m : ℕ} (lab : Fin n → Option (Fin m)) (o : Option (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun j => lab j = o

/-! ## Cells (units cut off at radius `b`) and arrays of cells -/

/-- The fixed constants of a finite list of units: largest proton number `Z₀`, gap `g`, margin `c`,
reserve `τ` of a charged cell, window `[lo, hi]`; `c₀`, `A₀` are the absolute constants of the
kernel and of the partition. -/
structure Quality where
  /-- Bound for the number of protons of a cell. -/
  Z₀ : ℕ
  /-- Gap of a neutral cell. -/
  g : ℝ
  /-- Charge margin. -/
  c : ℝ
  /-- Reserve of a charged cell. -/
  τ : ℝ
  /-- Constant of the kernel. -/
  c₀ : ℝ
  /-- Constant of the partition of unity. -/
  A₀ : ℝ
  /-- Lower end of the window of tilts. -/
  lo : ℝ
  /-- Upper end of the window of tilts. -/
  hi : ℝ

/-- The constants are admissible: all positive, and the window is not empty. -/
structure Quality.Ok (q : Quality) : Prop where
  /-- Positive gap. -/
  g : 0 < q.g
  /-- Positive margin. -/
  c : 0 < q.c
  /-- Positive reserve. -/
  τ : 0 < q.τ
  /-- Positive constant of the kernel. -/
  c₀ : 0 < q.c₀
  /-- Positive constant of the partition. -/
  A₀ : 0 < q.A₀
  /-- The window lies in the positive half line. -/
  lo : 0 < q.lo
  /-- The window is not empty. -/
  le : q.lo ≤ q.hi

/-- A cell of radius `b` with centre `y`: a unit of `Z` protons and `Z` electrons, cut off, with
all its one-site estimates.  `e` is its energy, `η` the exponentially small cut-off error.  All
estimates are for functions in `C_c^∞`.  That good units give cells for all large `b` is node M2. -/
structure IsCell (q : Quality) (b η : ℝ) (y : E3) (Y : Finset E3) (Z : ℕ)
    (u : Fin (r + 1) → Wavefn Z) (e : ℝ) : Prop where
  /-- The cell is neutral with `Z` electrons. -/
  card_eq : Y.card = Z
  /-- There is at least one proton. -/
  pos : 0 < Z
  /-- The number of protons is bounded by `Z₀`. -/
  card_le : Z ≤ q.Z₀
  /-- The protons are close to the centre. -/
  near : ∀ a ∈ Y, ‖a - y‖ ≤ b / 8
  /-- The reference states are orthonormal. -/
  frame : Frame u
  /-- Symmetric functions of the positions are scalars on their span. -/
  scalar : ScalarOn u
  /-- The reference states live in the closed ball of radius `b/2`. -/
  supp : ∀ i, SuppIn (Metric.closedBall y (b / 2)) Finset.univ (u i)
  /-- Neutral cell: lower bound with the gap `q.g`, after subtraction of any debit `D` with
  `0 ≤ D ≤ A₀/b²` that vanishes on the ball of radius `b/2`. -/
  neutral : ∀ D : E3 → ℝ, Measurable D → (∀ x, 0 ≤ D x ∧ D x ≤ q.A₀ / b ^ 2) →
    (∀ x, ‖x - y‖ ≤ b / 2 → D x = 0) → ∀ f : Wavefn Z, Smooth f → Antisymm f →
    SuppIn (Metric.closedBall y b) Finset.univ f →
    (e - η) * nSq f + q.g * defect u f
      ≤ formOn Y Finset.univ f - mean f fun x => ∑ j, D (x j)
  /-- Charged cell: for `k ≠ Z` electrons and a tilt `t` in the window the energy exceeds `e` by the
  margin and by a reserve that grows like `(1 + k)²/b + (1 + k)`. -/
  charged : ∀ k : ℕ, k ≠ Z → ∀ t ∈ Set.Icc q.lo q.hi, ∀ f : Wavefn k, Smooth f →
    Antisymm f → SuppIn (Metric.closedBall y b) Finset.univ f →
    (e + q.c * |(k : ℝ) - Z| + q.τ * ((1 + k) ^ 2 / b + (1 + k))) * nSq f
      ≤ formOn Y Finset.univ f + t * ((k : ℝ) - Z) * nSq f
  /-- Trial states: smooth normalised states in the ball with energy at most `e + η + ε` whose
  density is `ε`-close to that of the reference state `u 0`. -/
  upper : ∀ ε : ℝ, 0 < ε → ∃ f : Wavefn Z, Smooth f ∧ Antisymm f ∧ nSq f = 1 ∧
    SuppIn (Metric.closedBall y b) Finset.univ f ∧ formOn Y Finset.univ f ≤ e + η + ε ∧
    ∀ F : E3 → ℝ, Measurable F → (∀ x, |F x| ≤ 1) →
      |(mean f fun x => ∑ j, F (x j)) - mean (u 0) fun x => ∑ j, F (x j)| ≤ ε

/-- The data of a finite array of cells: `m` sites with centres `y i`, protons `Y i`, electron
numbers `Z i`, frames `u i` and energies `e i`.  The conditions are in `Arr.Ok`. -/
structure Arr where
  /-- Number of sites. -/
  m : ℕ
  /-- Centres. -/
  y : Fin m → E3
  /-- Protons of the sites (absolute positions). -/
  Y : Fin m → Finset E3
  /-- Neutral electron numbers of the sites. -/
  Z : Fin m → ℕ
  /-- The frame of site `i` has `r i + 1` elements. -/
  r : Fin m → ℕ
  /-- Reference states of the sites. -/
  u : ∀ i, Fin (r i + 1) → Wavefn (Z i)
  /-- Energies of the sites. -/
  e : Fin m → ℝ

namespace Arr
variable (A : Arr) (w : E3 → ℝ)

/-- All protons of the array. -/
noncomputable def tot : Finset E3 := Finset.univ.biUnion A.Y

/-- The neutral electron number. -/
def Ztot : ℕ := ∑ i, A.Z i

/-- Potential at `z` of the mean charge of site `i` in its reference state, for the kernel `w`. -/
noncomputable def refPot (i : Fin A.m) (z : E3) : ℝ :=
  ∑ a ∈ A.Y i, w (z - a) - mean (A.u i 0) fun x => ∑ j, w (z - x j)

/-- The mean potential `B_w(z) = ∑_i refPot_i(z)`. -/
noncomputable def B (z : E3) : ℝ := ∑ i, A.refPot w i z

/-- Interaction `v_{il}` of the mean charges of two sites. -/
noncomputable def v (i l : Fin A.m) : ℝ :=
  ∑ a ∈ A.Y i, A.refPot w l a - mean (A.u i 0) fun x => ∑ j, A.refPot w l (x j)

/-- Energy `W = ∑_i e_i + ∑_{i<l} v_{il}` of the product of the reference states. -/
noncomputable def W : ℝ := ∑ i, A.e i + ∑ i, ∑ l with i < l, A.v w i l

/-- `𝒩(Ψ)`: expected number of excited neutral sites. -/
noncomputable def exc (χ : Option (Fin A.m) → E3 → ℝ) (Ψ : Wavefn n) : ℝ :=
  ∑ lab : Fin n → Option (Fin A.m), ∑ i,
    if h : (grp lab (some i)).card = A.Z i
    then excOn (A.u i) (grp lab (some i)) h (branch χ lab Ψ) else 0

/-- `M_lab`: misplaced charge of a labelling, that is the number of exterior electrons plus
`∑_i |k_i - Z_i|`, `k_i` the number of electrons with label `i`. -/
noncomputable def misplaced (lab : Fin n → Option (Fin A.m)) : ℝ :=
  (grp lab none).card + ∑ i, |((grp lab (some i)).card : ℝ) - A.Z i|

/-- `𝓜(Ψ)`: expected misplaced charge. -/
noncomputable def mis (χ : Option (Fin A.m) → E3 → ℝ) (Ψ : Wavefn n) : ℝ :=
  ∑ lab : Fin n → Option (Fin A.m), A.misplaced lab * nSq (branch χ lab Ψ)

/-- An array of cells of quality `q` at radius `b`, mutual distance at least `d` of the centres, and
`∑_{l ≠ i} |y_i - y_l|⁻³ ≤ row`.  (`0 ≤ row` is required separately because of `m = 0`.) -/
structure Ok (q : Quality) (b η d row : ℝ) : Prop where
  /-- Every site is a cell. -/
  cell : ∀ i, IsCell q b η (A.y i) (A.Y i) (A.Z i) (A.u i) (A.e i)
  /-- The centres have distance at least `d`. -/
  sep : ∀ i l, i ≠ l → d ≤ ‖A.y i - A.y l‖
  /-- `row` is nonnegative. -/
  row_nonneg : 0 ≤ row
  /-- `row` bounds the lattice sums. -/
  row_le : ∀ i, ∑ l with l ≠ i, 1 / ‖A.y i - A.y l‖ ^ 3 ≤ row
end Arr

/-! ## Scalar functions without symmetry, labelled Coulomb potentials -/

/-- A scalar function on `(ℝ³)^N` in `H¹`, bundled with its weak gradient: no spin, no symmetry. -/
structure H1Fun (N : ℕ) where
  /-- The function. -/
  ψ : Pos N → ℂ
  /-- `grad j a` is the weak derivative in the coordinate `a` of electron `j`. -/
  grad : Fin N → Fin 3 → Pos N → ℂ
  /-- The function is in `L²`. -/
  ψ_memLp : MemLp ψ 2 volume
  /-- The weak derivatives are in `L²`. -/
  grad_memLp : ∀ j a, MemLp (grad j a) 2 volume
  /-- `grad` is the weak gradient of `ψ`. -/
  weak : ∀ j a, HasWeakPartial ψ (grad j a) j a

/-- A test function as an element of `H¹`, with its classical gradient. -/
noncomputable def H1Fun.ofTest (φ : Pos N → ℂ) (hφ : IsTestFunction φ) : H1Fun N where
  ψ := φ
  grad := partialDeriv φ
  ψ_memLp := hφ.memLp_two
  grad_memLp := fun j a => (hφ.partialDeriv j a).memLp_two
  weak := fun j a => hasWeakPartial_of_contDiff (hφ.1.of_le (by norm_cast)) j a

instance : Nonempty (H1Fun N) :=
  ⟨.ofTest (fun _ => 0) ⟨contDiff_const, HasCompactSupport.zero⟩⟩

/-- Labelled Coulomb potential: electron `j` is attracted by the unit charges at the points of
`C j`, the pairs of electrons in `R` repel each other, and the constant `c` is added. -/
noncomputable def labPot (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (x : Pos N) : ℝ :=
  -(∑ j, ∑ a ∈ C j, 1 / ‖x j - a‖) + (∑ p ∈ R, 1 / ‖x p.1 - x p.2‖) + c

/-- All pairs `j < l` of electrons. -/
def allPairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2

/-- `‖f‖²` for a scalar function. -/
noncomputable def H1Fun.nSq (f : H1Fun N) : ℝ := ∫ x, ‖f.ψ x‖ ^ 2

/-- `⟨f, g⟩ = ∫ conj(f) g` for scalar functions. -/
noncomputable def H1Fun.ovl (f g : H1Fun N) : ℂ := ∫ x, conj (f.ψ x) * g.ψ x

/-- Scalar energy form `½ ‖∇f‖² + ∫ V |f|²` with potential `V`. -/
noncomputable def sform (V : Pos N → ℝ) (f : H1Fun N) : ℝ :=
  1 / 2 * (∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2) + ∫ x, V x * ‖f.ψ x‖ ^ 2

/-- `(-½Δ + V) f = G` weakly: `½ ∫ conj(∇φ)·∇f + ∫ V conj(φ) f = ∫ conj(φ) G` for every test
function `φ` (no symmetry of `φ` is required). -/
def WeakEq (V : Pos N → ℝ) (f : H1Fun N) (G : Pos N → ℂ) : Prop :=
  ∀ φ, IsTestFunction φ →
    1 / 2 * (∑ j, ∑ a, ∫ x, conj (partialDeriv φ j a x) * f.grad j a x)
      + ∫ x, (V x : ℂ) * (conj (φ x) * f.ψ x) = ∫ x, conj (φ x) * G x

/-- The normalised 1s function `φ(z) = π^{-1/2} e^{-|z|}` (`integral_hyd_sq`). -/
noncomputable def hyd (z : E3) : ℝ := Real.exp (-‖z‖) / Real.sqrt Real.pi

/-- The reflection `x_a ↦ -x_a` of the coordinate `a` of all electrons. -/
noncomputable def refl (a : Fin 3) (x : Pos N) : Pos N :=
  fun j => x j - (2 * x j a) • EuclideanSpace.single a (1 : ℝ)

/-! ## The Hilbert space of scalar `H¹` functions -/

/-- Pairs (function, gradient) of `L²` functions, with the Hilbert space structure
`‖(f, g)‖² = ‖f‖² + ∑_{j,a} ‖g_{ja}‖²`. -/
abbrev ScalarGraph (N : ℕ) : Type :=
  WithLp 2 (Lp ℂ 2 (volume : Measure (Pos N)) ×
    PiLp 2 fun _ : Fin N × Fin 3 => Lp ℂ 2 (volume : Measure (Pos N)))

/-- `H¹((ℝ³)^N; ℂ)` without symmetry, as the graph of the weak gradient. -/
def ScalarSpace (N : ℕ) : Submodule ℂ (ScalarGraph N) where
  carrier := {u | ∀ (j : Fin N) (a : Fin 3), HasWeakPartial u.fst (u.snd (j, a)) j a}
  zero_mem' := fun j a =>
    HasWeakPartial.congr_ae (f := fun _ => 0) (g := fun _ => 0) (fun φ _ => by simp)
      (Lp.coeFn_zero ℂ 2 volume).symm (Lp.coeFn_zero ℂ 2 volume).symm
  add_mem' := fun {u v} hu hv j a =>
    (StateOps.hasWeakPartial_add (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
      (hu j a) (hv j a)).congr_ae (Lp.coeFn_add _ _).symm (Lp.coeFn_add _ _).symm
  smul_mem' := fun c u hu j a =>
    (StateOps.hasWeakPartial_const_mul c (hu j a)).congr_ae
      (Lp.coeFn_smul c _).symm (Lp.coeFn_smul c _).symm

/-- The inclusion `H¹ → L²`. -/
noncomputable def scalarIncl (N : ℕ) : ScalarSpace N →L[ℂ] Lp ℂ 2 (volume : Measure (Pos N)) :=
  (WithLp.fstL 2 ℂ (Lp ℂ 2 (volume : Measure (Pos N)))
    (PiLp 2 fun _ : Fin N × Fin 3 => Lp ℂ 2 (volume : Measure (Pos N)))).comp
    (ScalarSpace N).subtypeL

/-- The element of the Hilbert space given by a function in `H¹`. -/
noncomputable def H1Fun.toS (f : H1Fun N) : ScalarSpace N :=
  ⟨WithLp.toLp 2 (f.ψ_memLp.toLp f.ψ,
      WithLp.toLp 2 fun p => (f.grad_memLp p.1 p.2).toLp (f.grad p.1 p.2)),
    fun j a => (f.weak j a).congr_ae f.ψ_memLp.coeFn_toLp.symm
      (f.grad_memLp j a).coeFn_toLp.symm⟩

/-! ## The cubic shell in lattice units -/

/-- Centre `n + (½, ½, ½)` of the lattice cell `n`. -/
noncomputable def ctr (n : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => (n i : ℝ) + 1 / 2

/-- `2 |n + ½|_∞`, an odd integer. -/
def amax (n : Fin 3 → ℤ) : ℤ := max |2 * n 0 + 1| (max |2 * n 1 + 1| |2 * n 2 + 1|)

/-- Cells with `|n + ½|_∞ < 2K`. -/
def box (K : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (-(2 * (K : ℤ))) (2 * K)

/-- Cells with `K < |n + ½|_∞ < 2K`. -/
def shell (K : ℕ) : Finset (Fin 3 → ℤ) := (box K).filter fun n => 2 * (K : ℤ) < amax n

/-- Cells with `|n + ½|_∞ < K/2`. -/
def cavity (K : ℕ) : Finset (Fin 3 → ℤ) := (box K).filter fun n => amax n < K

/-- The first coordinate of maximal modulus. -/
def face (n : Fin 3 → ℤ) : Fin 3 :=
  if |2 * n 0 + 1| = amax n then 0 else if |2 * n 1 + 1| = amax n then 1 else 2

/-- The outward normal of the face sector of the cell `n`. -/
noncomputable def nrm (n : Fin 3 → ℤ) : E3 :=
  EuclideanSpace.single (face n) (if 0 < 2 * n (face n) + 1 then 1 else -1)

/-- The maximal modulus is attained by two coordinates: the cell meets a diagonal plane. -/
def Tie (n : Fin 3 → ℤ) : Prop :=
  ∃ i l : Fin 3, i ≠ l ∧ |2 * n i + 1| = amax n ∧ |2 * n l + 1| = amax n
instance : DecidablePred Tie := fun n =>
  inferInstanceAs (Decidable (∃ i l : Fin 3, i ≠ l ∧ |2 * n i + 1| = amax n ∧
    |2 * n l + 1| = amax n))

/-- `1` in the cavity `|ξ|_∞ ≤ K`, `0` for `|ξ|_∞ ≥ 2K`, linear in `|ξ|_∞` between. -/
noncomputable def profile (K : ℕ) (ξ : E3) : ℝ :=
  min 1 (max 0 (2 - max |ξ 0| (max |ξ 1| |ξ 2|) / K))

/-! ## Sanity checks -/

/-- `nSq` is the squared norm of `D69N/Statement.lean`. -/
theorem nSq_state (Φ : H1State N) : nSq Φ.ψ = Φ.normSq := rfl

/-- For an empty group of electrons `coulOn` is the repulsion of the protons, not `0`. -/
theorem coulOn_empty (Y : Finset E3) (x : Pos n) : coulOn Y ∅ x = nucRep Y := by simp [coulOn]

/-- `ofFinset Y` is an admissible molecule: the points are distinct, the charges are `1`. -/
theorem ofFinset_valid (Y : Finset E3) : (ofFinset Y).Valid :=
  ⟨fun _ _ hab => Y.equivFin.symm.injective (Subtype.ext hab), fun _ => le_rfl⟩

/-- The total charge of `ofFinset Y` is `|Y|`. -/
theorem ofFinset_totalCharge (Y : Finset E3) : (ofFinset Y).totalCharge = Y.card := by
  change ∑ _m : Fin Y.card, 1 = Y.card
  simp

/-- `glue` on the group. -/
theorem glue_of_mem {α : Type} {S : Finset (Fin n)} (h : S.card = k) (y : Fin k → α)
    (z : {j // j ∉ S} → α) {j : Fin n} (hj : j ∈ S) :
    glue S h y z j = y ((S.orderIsoOfFin h).symm ⟨j, hj⟩) := dite_eq_left hj

/-- `glue` outside the group. -/
theorem glue_of_notMem {α : Type} {S : Finset (Fin n)} (h : S.card = k) (y : Fin k → α)
    (z : {j // j ∉ S} → α) {j : Fin n} (hj : j ∉ S) : glue S h y z j = z ⟨j, hj⟩ := dite_eq_right hj

/-- Gluing the two restrictions of a configuration gives it back. -/
theorem glue_restrict {α : Type} (S : Finset (Fin n)) (h : S.card = k) (x : Fin n → α) :
    glue S h (fun i => x (S.orderIsoOfFin h i)) (fun j => x j) = x := by
  funext j
  by_cases hj : j ∈ S
  · rw [glue_of_mem h _ _ hj, OrderIso.apply_symm_apply]
  · rw [glue_of_notMem h _ _ hj]

/-- For a single state every bounded symmetric function is a scalar: `ScalarOn` is a condition only
if the frame has at least two elements. -/
theorem scalarOn_fin_one (u : Fin 1 → Wavefn k) : ScalarOn u := by
  intro F _ _ _
  refine ⟨mean (u 0) F, fun i j => ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ite_eq_left rfl, mean, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h := Complex.conj_mul' (u 0 s x)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← h]
  ring

/-- The class `H1Fun N` contains functions of positive norm, for every `N`. -/
theorem exists_h1Fun_nSq_pos (N : ℕ) : ∃ f : H1Fun N, 0 < f.nSq := by
  obtain ⟨φ, hφ, h0⟩ := exists_isTestFunction_eq_one N
  refine ⟨.ofTest φ hφ, ?_⟩
  change 0 < ∫ x, ‖φ x‖ ^ 2
  refine (hφ.1.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ?_ (fun x => by positivity) (x := 0) (by simp [h0])
  exact hφ.2.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)

/-- For an array without sites the constant function `1` is a partition of unity. -/
theorem isPartition_of_no_sites (b : ℝ) (y : Fin 0 → E3) : IsPartition 0 b y fun _ _ => 1 where
  smooth := fun _ => contDiff_const
  sum_sq := fun _ => by simp
  supp := fun i => i.elim0
  one := fun i => i.elim0
  grad_le := fun _ => by simp
  grad_zero := fun i => i.elim0

/-- Admissible constants exist. -/
theorem exists_quality_ok : ∃ q : Quality, q.Ok :=
  ⟨⟨1, 1, 1, 1, 1, 1, 1, 1⟩, by constructor <;> norm_num⟩

/-- The array without sites is admissible for all parameters with `0 ≤ row`; its energy is `0`. -/
theorem Arr.ok_of_no_sites (A : Arr) (hA : A.m = 0) (q : Quality) (b η d : ℝ) {row : ℝ}
    (hrow : 0 ≤ row) (w : E3 → ℝ) : A.Ok q b η d row ∧ A.W w = 0 ∧ A.tot = ∅ ∧ A.Ztot = 0 := by
  have : IsEmpty (Fin A.m) := by rw [hA]; infer_instance
  exact ⟨⟨isEmptyElim, isEmptyElim, hrow, isEmptyElim⟩, by simp [Arr.W], by simp [Arr.tot],
    by simp [Arr.Ztot]⟩

/-- `φ` is normalised in `L²(ℝ³)`. -/
theorem integral_hyd_sq : ∫ z, hyd z ^ 2 = 1 := by
  have h : ∀ z : E3, hyd z ^ 2 = Real.pi⁻¹ * Real.exp (-(2 * ‖z - 0‖)) := fun z => by
    rw [hyd, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_natCast_mul, sub_zero]
    push_cast
    rw [mul_neg, div_eq_inv_mul]
  simp only [h]
  rw [integral_const_mul, integral_exp_neg_mul_norm_sub two_pos]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- `profile` is `1` at the centre of the cavity. -/
theorem profile_zero (K : ℕ) : profile K 0 = 1 := by simp [profile]

/-- `profile` vanishes outside the shell. -/
theorem profile_eq_zero {K : ℕ} (hK : 1 ≤ K) {ξ : E3} {a : Fin 3} (h : 2 * (K : ℝ) ≤ |ξ a|) :
    profile K ξ = 0 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : |ξ a| ≤ max |ξ 0| (max |ξ 1| |ξ 2|) := by fin_cases a <;> simp
  have h2 : 2 - max |ξ 0| (max |ξ 1| |ξ 2|) / K ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hK']
    exact h.trans h1
  rw [profile, max_eq_left h2]
  simp

/-- The box, the shell and the cavity for small `K`: `64 = 4³` cells, `56 = 64 - 8` cells, and the
cavity is empty for `K = 1` and has `8` cells for `K = 2`. -/
theorem card_shell_small : (box 1).card = 64 ∧ (shell 1).card = 56 ∧ (cavity 1).card = 0 ∧
    (cavity 2).card = 8 := by
  decide +kernel

end D69N
