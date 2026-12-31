/-
D69N formalization, Phase 0: the statement file.
Definitions and conjecture `Prop`s only.  The headline is stated here, not proved.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Neutrality of the dissociation limit: definitions, the published conjecture, its negation

This file only *states* things.  It contains definitions and `Prop`s and no theorem: nothing is
proved here and nothing is assumed.  In particular `D69N.Headline` and `D69N.HeadlineAllReadings`
are propositions, not proofs of them.  The definitions are checked against their intended meaning
in `D69N/StatementSanity0.lean` and in the files of `D69N/Foundations/` named below.

## Sources

Page and equation numbers are those of arXiv:1809.06110v2 and arXiv:2212.11938v2.

* **[AL]** I. Anapolitanos and M. Lewin, *Compactness of molecular reaction paths in quantum
  mechanics*, Arch. Ration. Mech. Anal. (2020), arXiv:1809.06110, §1.1, pp. 4–5: the Hamiltonian
  (1), the total charge `|Z|`, the antisymmetry condition (2), the definition
  `E_N(Y,Z) := min σ(H_N(Y,Z))` (boxed display after (2)), the dissociation limit (5), and the
  sentence after (5): "It is a famous conjecture that the minimum on the right side of (5) is
  attained only in the neutral case N₁ = |Z₁| and N₂ = |Z₂|".  Also §1.2, p. 9, on the two
  fragments: "After an appropriate translation, we may assume that 0 belongs to both Y₁ and Y₂"
  (see `NeutralityConjecture`), and p. 10, after (15), where the conjecture is repeated without
  the word "only" (see `NeutralityConjectureWeak`).
* **[AOZ]** I. Anapolitanos, M. Olivieri and S. Zalczer, *On boundedness of isomerization paths
  for non- and semirelativistic molecules*, J. Funct. Anal. (2025), arXiv:2212.11938, §1.1–1.2,
  pp. 4–8, and p. 13: the total charge (1.1), the inner product (display on p. 5), the kinetic
  energy (1.2), the Hamiltonian (1.5), the electric potential (1.6), the units (1.9), the
  antisymmetry condition (1.10), the fermionic Hamiltonian (1.12), its form domain (1.14), the
  energy (1.15), and Condition (Neutr), eq. (1.51), followed by "It is a famous conjecture that
  (1.51) holds".  Also the standing assumption of p. 6 with (1.7), p. 5 (see
  `AOZNeutrConjectureStd`).  Only the non-relativistic case **(NR)** of AOZ is formalized.

## Units

Every Hamiltonian below is `κ · Σ_j (−Δ_{x_j}) + g · I_N(Y,Z)` for two real parameters:

* AL (1), units `ħ = 1`, `mₑ = 1/2`, `e = 1`:  `κ = 1`, `g = 1`  (`E_AL`);
* AOZ (1.5) with (1.2) **(NR)** and (1.9), units `ħ = c = m = 1`:  `κ = 1/2`, `g = α`  (`E_AOZ α`);
* hartree atomic units, used by the D69N argument:  `κ = 1/2`, `g = 1`  (`E_hartree`).

Nothing is rescaled silently: the dilation relating these conventions is not used in this file.

## Lean conventions a reader must know

* **Division by zero.**  In `ℝ`, `a / 0 = 0`.  See `nuclearRepulsion` and `coulomb`.
* **Integrals.**  `∫ x, f x` is the Bochner integral with respect to `volume`; it is `0` by
  definition when `f` is not integrable.  See `HasWeakPartial` and `H1State`.
* **Infimum.**  In `ℝ`, `sInf ∅ = 0` and `sInf S = 0` when `S` is not bounded below
  (`Real.sInf_empty`, `Real.sInf_of_not_bddBelow`).  See `groundEnergy`.
* **Smoothness.**  `ContDiff ℝ ∞` means `C^n` for every `n : ℕ`.  See `IsTestFunction`.
* **Measures.**  `volume` on `E3` is the Lebesgue measure and `volume` on `Pos N` is the product
  measure `dx₁ ⋯ dx_N`.  See `E3` and `Pos`.
* **Indices.**  Electrons and nuclei are indexed by `Fin N` and `Fin M` (from `0`), the papers
  count from `1`.  Electron numbers and charges are natural numbers; no subtraction of natural
  numbers occurs in this file.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-! ## Configuration spaces -/

/-- One-electron position space `ℝ³` (AL §1.1.1: `y₁,…,y_M ∈ ℝ³`; AOZ (1.2): `x_j ∈ ℝ³`).

`EuclideanSpace ℝ (Fin 3)` is `Fin 3 → ℝ` with the Euclidean norm, so `‖x - y‖` below is the
papers' `|x − y|`.  Its `volume` (instance `measureSpaceOfInnerProductSpace`) is the Lebesgue
measure `dx`: the coordinate map `WithLp.ofLp : E3 → (Fin 3 → ℝ)` is measure preserving onto the
product of three copies of the Lebesgue measure of `ℝ` (Mathlib, `PiLp.volume_preserving_ofLp`). -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Positions `x = (x₁,…,x_N) ∈ (ℝ³)^N` of `N` electrons (AOZ §1.1: `x := (x₁,…,x_N) ∈ ℝ^{3N}`);
electron `j : Fin N` is at `x j`.

Its `volume` (instance `MeasureSpace.pi`) is the product measure `dx₁ ⋯ dx_N` of `N` copies of the
`volume` of `E3`.  Its norm (the largest of the Euclidean norms `‖x j‖`) enters only through the
topology and the differentiable structure, never as a distance in a formula.  For `N = 0` this is
a one-point space of volume `1`. -/
abbrev Pos (N : ℕ) : Type := Fin N → E3

/-- Spin configurations `s = (s₁,…,s_N) ∈ {±1/2}^N` (AL (2): `X = (x,s) ∈ ℝ³ × {±1/2}`; AOZ p. 5:
`L²(ℝ³ × {−1/2, 1/2})`).  The two spin values are labelled by `Fin 2` (`0 ↦ −1/2`, `1 ↦ +1/2`);
only the fact that there are exactly two of them is used. -/
abbrev Spin (N : ℕ) : Type := Fin N → Fin 2

/-- An `N`-electron wavefunction `Ψ(x₁,s₁,…,x_N,s_N) ∈ ℂ` (AL (2), AOZ (1.10)), written `Ψ s x`
with `s : Spin N` and `x : Pos N`.  No regularity or symmetry is imposed at this stage. -/
abbrev Wavefn (N : ℕ) : Type := Spin N → Pos N → ℂ

/-! ## Nuclei and the Coulomb potential -/

/-- A finite system of point nuclei: positions `Y = (y₁,…,y_M)`, `y_m ∈ ℝ³`, and charges
`Z = (z₁,…,z_M)`, `z_m ∈ ℕ` (AL §1.1.1; AOZ §1.1, where the charges are the atomic numbers
`𝒵 = (Z₁,…,Z_M) ∈ ℕ^M`).  The papers' side conditions are in `Molecule.Valid`. -/
structure Molecule where
  /-- The number `M` of nuclei. -/
  M : ℕ
  /-- The positions `y_m ∈ ℝ³` of the nuclei. -/
  pos : Fin M → E3
  /-- The charges `z_m ∈ ℕ` of the nuclei, in units of the elementary charge. -/
  charge : Fin M → ℕ

/-- The papers' assumptions on the nuclei: pairwise distinct positions (`y_j ≠ y_k` for `j ≠ k`,
AL §1.1.1 and AOZ §1.1) and charges that are positive integers (the papers write `z_m ∈ ℕ`; a
nucleus of charge `0` would contribute to no term of the Hamiltonian).  AL p. 5 puts
`E_N(Y,Z) = +∞` when two nuclei coincide; here such configurations are excluded instead.
`M = 0` is not excluded. -/
def Molecule.Valid (mol : Molecule) : Prop :=
  Function.Injective mol.pos ∧ ∀ m, 1 ≤ mol.charge m

/-- The total nuclear charge `|Z| := Σ_{m=1}^M z_m` (AL, display after (1); AOZ (1.1)), as a
natural number. -/
def Molecule.totalCharge (mol : Molecule) : ℕ := ∑ m, mol.charge m

/-- The nuclear repulsion `Σ_{1 ≤ l < m ≤ M} z_l z_m / |y_l − y_m|`: the last term of AL (1) and
of AOZ (1.6).  The sum is over the pairs `l < m` in `Fin M`; the charges are cast to `ℝ` and `/`
is real division.  For a `Valid` molecule no denominator vanishes; in general Lean's `a / 0 = 0`
applies. -/
noncomputable def nuclearRepulsion (mol : Molecule) : ℝ :=
  ∑ l : Fin mol.M, ∑ m : Fin mol.M with l < m,
    ((mol.charge l : ℝ) * (mol.charge m : ℝ)) / ‖mol.pos l - mol.pos m‖

/-- The Coulomb potential energy of the electron configuration `x`,

`I_N(Y,Z)(x) = − Σ_{j=1}^N Σ_{m=1}^M z_m / |x_j − y_m| + Σ_{1 ≤ j < k ≤ N} 1 / |x_j − x_k|
  + Σ_{1 ≤ l < m ≤ M} z_l z_m / |y_l − y_m|`,

which is AOZ (1.6) and the sum of the last three terms of AL (1).

Lean's `a / 0 = 0` gives the value `0` to a term whose denominator vanishes (`x_j = y_m`, or
`x_j = x_k` with `j < k`), where the true value is infinite.  This concerns only a set of `x` of
Lebesgue measure zero (`ae_coulomb_denominators_ne_zero` in `D69N/StatementSanity0.lean`), so it
does not change any of the integrals below. -/
noncomputable def coulomb (mol : Molecule) (N : ℕ) (x : Pos N) : ℝ :=
  -(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - mol.pos m‖)
    + (∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖x j - x k‖)
    + nuclearRepulsion mol

/-! ## Weak derivatives and the form domain -/

/-- Test functions on `(ℝ³)^N`: complex-valued, infinitely differentiable, compactly supported.

`ContDiff ℝ ∞ φ` says that `φ` is `C^n` for every `n : ℕ` (Mathlib, `contDiff_infty`), as a map
between real normed spaces.  The symbol `∞` is the notation of the scope `ContDiff` for
`((⊤ : ℕ∞) : WithTop ℕ∞)`.  It is not the top element `ω` of `WithTop ℕ∞`, which in Mathlib means
analytic. -/
def IsTestFunction {N : ℕ} (φ : Pos N → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- The classical partial derivative `∂φ/∂x_{j,a}` at `x`, with respect to the `a`-th Cartesian
coordinate of electron `j`: the Fréchet derivative of `φ` at `x`, applied to the vector of
`(ℝ³)^N` whose `j`-th component is the `a`-th standard basis vector of `ℝ³` and whose other
components are zero.  (Mathlib's `fderiv` is `0` where `φ` is not differentiable; below it is
applied to test functions only.) -/
noncomputable def partialDeriv {N : ℕ} (φ : Pos N → ℂ) (j : Fin N) (a : Fin 3) (x : Pos N) : ℂ :=
  fderiv ℝ φ x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))

/-- `g` is the weak (distributional) partial derivative `∂f/∂x_{j,a}` of `f`:
`∫ f · ∂φ/∂x_{j,a} dx = − ∫ g · φ dx` for every test function `φ`.

There is no complex conjugation.  The Bochner integral of a non-integrable function is `0`, so
this definition is meaningful only when `f` and `g` are locally integrable; in `H1State` they are
in `L²`, hence both integrands are integrable.  In that case the condition is equivalent to the
same identity for all real-valued test functions, i.e. to the usual weak derivative
(`hasWeakPartial_iff_real` in `D69N/StatementSanity0.lean`; see also
`hasWeakPartial_of_contDiff` there: a classical derivative is a weak derivative). -/
def HasWeakPartial {N : ℕ} (f g : Pos N → ℂ) (j : Fin N) (a : Fin 3) : Prop :=
  ∀ φ : Pos N → ℂ, IsTestFunction φ →
    ∫ x, f x * partialDeriv φ j a x = -∫ x, g x * φ x

/-- A (not necessarily normalized) element of the form domain of the fermionic non-relativistic
Hamiltonian,

`Q(Ĥ_N(Y,𝒵)) = H¹((ℝ³ × {±1/2})^N) ∩ Q_N ℋ`  (AOZ (1.14), case **(NR)**),

where `Q_N ℋ = ⋀^N L²(ℝ³ × {−1/2, 1/2})` (AOZ (1.13)) is the antisymmetric space, AL's
`L²_a((ℝ³ × {±1/2})^N, ℂ)`.  The state is bundled with its weak gradient.  `H¹` is rendered as:
every spin component `Ψ(·,s)` is in `L²(ℝ^{3N})` and has all `3N` first-order weak partial
derivatives in `L²(ℝ^{3N})`.  Here `MemLp f 2 volume` is Mathlib's "`f` is almost everywhere
strongly measurable and `∫ ‖f‖² < ∞`" (`memLp_two_iff` in `D69N/StatementSanity0.lean`).  The
weak gradient is determined almost everywhere by the wavefunction, so bundling it adds no freedom
(`H1State.kinetic_congr`, same file). -/
structure H1State (N : ℕ) where
  /-- The wavefunction `Ψ(x₁,s₁,…,x_N,s_N)`, written `ψ s x`. -/
  ψ : Wavefn N
  /-- `grad j a s` is the weak partial derivative `∂Ψ(·,s)/∂x_{j,a}` (see the field `weak`). -/
  grad : Fin N → Fin 3 → Wavefn N
  /-- `Ψ` is square integrable: every spin component is in `L²(ℝ^{3N})`. -/
  ψ_memLp : ∀ s, MemLp (ψ s) 2 volume
  /-- The weak first-order partial derivatives are square integrable. -/
  grad_memLp : ∀ j a s, MemLp (grad j a s) 2 volume
  /-- `grad` is the weak gradient of `ψ`. -/
  weak : ∀ j a s, HasWeakPartial (ψ s) (grad j a s) j a
  /-- Fermionic antisymmetry, AL (2) and AOZ (1.10):
  `Ψ(X_{π(1)},…,X_{π(N)}) = (−1)^π Ψ(X₁,…,X_N)` for every permutation `π` of the electrons, where
  `X_j = (x_j, s_j)`.  Positions and spins are permuted together: `x ∘ π` is `j ↦ x_{π(j)}` and
  `s ∘ π` is `j ↦ s_{π(j)}`.  The sign `(−1)^π` is `Equiv.Perm.sign π : ℤˣ`, cast to `ℤ` and then
  to `ℂ`.  The identity is required at every `x`, not almost everywhere.  This loses no state:
  an almost everywhere antisymmetric function agrees almost everywhere with its
  antisymmetrization `(1/N!) Σ_π (−1)^π π·Ψ` of AOZ (1.11), which is antisymmetric everywhere
  (`exists_h1State_of_ae_antisymm` in `D69N/StatementSanity0.lean`). -/
  antisymm : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
    ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x
  /-- Finiteness of the Coulomb integrals: for every spin configuration, `|Ψ|² / |x_j − y|` is
  integrable for every electron `j` and every centre `y ∈ ℝ³`, and `|Ψ|² / |x_j − x_k|` is
  integrable for all `j ≠ k`.  This follows from the other fields, so it does not restrict the
  class `H¹ ∩` antisymmetric (`S5_holds` in `D69N/Foundations/CoulombWeak.lean`; not proved in
  this file).  The field is included so that `H1State.potential` is a finite Bochner integral for
  every molecule independently of that theorem. -/
  coulomb_integrable : ∀ s,
    (∀ (j : Fin N) (y : E3), Integrable (fun x : Pos N => ‖ψ s x‖ ^ 2 / ‖x j - y‖)) ∧
    (∀ j k : Fin N, j ≠ k → Integrable (fun x : Pos N => ‖ψ s x‖ ^ 2 / ‖x j - x k‖))

/-! ## Quadratic forms and the ground state energy -/

/-- The squared norm `⟨Ψ,Ψ⟩ = Σ_{s₁,…,s_N ∈ {±1/2}} ∫ |Ψ(x₁,s₁,…,x_N,s_N)|² dx₁ ⋯ dx_N` (AOZ,
display on p. 5; the norm of AL's `L²_a`).  The integrands are integrable by `ψ_memLp`
(`H1State.integrable_norm_sq` in `D69N/StatementSanity0.lean`). -/
noncomputable def H1State.normSq {N : ℕ} (Φ : H1State N) : ℝ :=
  ∑ s : Spin N, ∫ x, ‖Φ.ψ s x‖ ^ 2

/-- The kinetic quadratic form
`⟨Ψ, Σ_{j=1}^N (−Δ_{x_j}) Ψ⟩ = Σ_s Σ_{j=1}^N Σ_{a=1}^3 ∫ |∂Ψ(·,s)/∂x_{j,a}|² dx`
(the first term of AL (1); twice the form of `Σ_j T_j` of AOZ (1.2), case **(NR)**, in the units
(1.9)).  The integrands are integrable by `grad_memLp` (`H1State.integrable_grad_norm_sq` in
`D69N/StatementSanity0.lean`). -/
noncomputable def H1State.kinetic {N : ℕ} (Φ : H1State N) : ℝ :=
  ∑ s : Spin N, ∑ j : Fin N, ∑ a : Fin 3, ∫ x, ‖Φ.grad j a s x‖ ^ 2

/-- The potential quadratic form `⟨Ψ, I_N(Y,Z) Ψ⟩ = Σ_s ∫ I_N(Y,Z)(x) |Ψ(x,s)|² dx` of the
multiplication operator AOZ (1.6) (the last three terms of AL (1)); it includes the constant
nuclear repulsion.  The integrands are integrable by `coulomb_integrable` and `ψ_memLp`
(`H1State.integrable_coulomb_mul` in `D69N/StatementSanity0.lean`). -/
noncomputable def H1State.potential {N : ℕ} (mol : Molecule) (Φ : H1State N) : ℝ :=
  ∑ s : Spin N, ∫ x, coulomb mol N x * ‖Φ.ψ s x‖ ^ 2

/-- The energy quadratic form `⟨Ψ, (κ · Σ_j (−Δ_{x_j}) + g · I_N(Y,Z)) Ψ⟩`.
With `κ = 1`, `g = 1` this is the form of `H_N(Y,Z)` of AL (1); with `κ = 1/2`, `g = α` that of
`H_N(Y,𝒵)` of AOZ (1.5), case **(NR)**, in the units (1.9); with `κ = 1/2`, `g = 1` the
Hamiltonian in hartree atomic units. -/
noncomputable def energy {N : ℕ} (κ g : ℝ) (mol : Molecule) (Φ : H1State N) : ℝ :=
  κ * Φ.kinetic + g * Φ.potential mol

/-- The set of energies of the normalized states of the form domain. -/
def energySet (κ g : ℝ) (N : ℕ) (mol : Molecule) : Set ℝ :=
  {e | ∃ Φ : H1State N, Φ.normSq = 1 ∧ energy κ g mol Φ = e}

/-- The ground state energy `E_N(Y,Z)` of `N` electrons in the field of the nuclei `mol`.

The papers define `E_N(Y,Z) := min σ(H_N(Y,Z))`, "the bottom of the spectrum" (AL, boxed display
after (2); AOZ (1.15) for the fermionic operator `Ĥ_N(Y,𝒵)` of (1.12)).  For a self-adjoint
operator bounded from below, the bottom of the spectrum is the infimum of its quadratic form over
the normalized elements of its form domain (variational principle), and the form domain is
`H¹ ∩` antisymmetric (AOZ (1.14)).  This file takes that infimum as the *definition* of `E_N`: no
operator and no spectrum are constructed in this file.  The infimum is not assumed to be attained.
`D69N/Spectrum/Hamiltonian.lean` constructs the operator and proves that `groundEnergy` is the
least element of its spectrum (`IsPaperHamiltonian.isLeast_spectrum`).

Lean convention: `sInf ∅ = 0`, and `sInf S = 0` when `S ⊆ ℝ` is not bounded below.  So
`groundEnergy κ g N mol` is the infimum described above only if `energySet κ g N mol` is nonempty
and bounded below.  Neither fact is proved in this file.  Both are proved elsewhere: nonemptiness
for every `N` (`S1_holds` in `D69N/Foundations/Slater.lean`), boundedness below for every molecule
when `0 < κ`, `0 ≤ g` (`S2_holds` in `D69N/Foundations/BoundedBelow.lean`).

For `N = 0` there are no electrons, `energySet κ g 0 mol = {g · nuclearRepulsion mol}` and
`E_0(Y,Z)` is `g` times the nuclear repulsion (proved in `D69N/StatementSanity0.lean`). -/
noncomputable def groundEnergy (κ g : ℝ) (N : ℕ) (mol : Molecule) : ℝ :=
  sInf (energySet κ g N mol)

/-- `E_N(Y,Z)` in the convention of AL (1): `H_N = Σ_j (−Δ_{x_j}) + I_N` (`ħ = 1`, `mₑ = 1/2`,
`e = 1`). -/
noncomputable def E_AL (N : ℕ) (mol : Molecule) : ℝ := groundEnergy 1 1 N mol

/-- `E_N(Y,𝒵)` in the convention of AOZ (1.5), case **(NR)**, with (1.9):
`H_N = Σ_j (−Δ_j / 2) + α I_N` (`ħ = c = m = 1`), where `α` is the fine structure constant. -/
noncomputable def E_AOZ (α : ℝ) (N : ℕ) (mol : Molecule) : ℝ := groundEnergy (1 / 2) α N mol

/-- `E_N(Y,Z)` in hartree atomic units: `H_N = Σ_j (−Δ_j / 2) + I_N`. -/
noncomputable def E_hartree (N : ℕ) (mol : Molecule) : ℝ := groundEnergy (1 / 2) 1 N mol

/-! ## The conjecture -/

/-- The neutrality conjecture for the Hamiltonians `κ · Σ_j (−Δ_{x_j}) + g · I_N`: for all valid
systems of nuclei `A = (Y₁,Z₁)` and `B = (Y₂,Z₂)` with at least one nucleus each and all electron
numbers `N₁, N₂ ∈ ℕ` with `N₁ + N₂ = |Z₁| + |Z₂|` and `N₁ ≠ |Z₁|`,

`E_{|Z₁|}(Y₁,Z₁) + E_{|Z₂|}(Y₂,Z₂) < E_{N₁}(Y₁,Z₁) + E_{N₂}(Y₂,Z₂)`.

* AOZ, Condition (Neutr), eq. (1.51):
  `E_{|𝒵₁|}(Y₁,𝒵₁) + E_{|𝒵₂|}(Y₂,𝒵₂) < min (E_{N₁'}(Y₁,𝒵₁) + E_{N₂'}(Y₂,𝒵₂))`,
  the minimum being over `N₁' ≠ |𝒵₁|`, `N₁' + N₂' = N`, with `N = |𝒵| = |𝒵₁| + |𝒵₂|` (AOZ §1.2).
  The minimum is over finitely many pairs `(N₁',N₂')` of natural numbers, so the strict
  inequality against the minimum is the strict inequality against each of them.  The conjecture
  ("It is a famous conjecture that (1.51) holds") asserts this for every pair of submolecules.
* AL, after (5): "the minimum on the right side of (5)", namely
  `min_{N₁ + N₂ = N} {E_{N₁}(Y₁,Z₁) + E_{N₂}(Y₂,Z₂)}`, "is attained only in the neutral case
  `N₁ = |Z₁|` and `N₂ = |Z₂|`": every other pair `(N₁,N₂)` gives a strictly larger sum.  (AL (5)
  prints the second term as `E_{N₁}(Y₂,Z₂)`, an evident misprint for `E_{N₂}(Y₂,Z₂)`.)

The electron numbers are natural numbers, `0` included.  The quantification is over all pairs of
`Valid` systems of nuclei in which each system has at least one nucleus (`0 < A.M`, `0 < B.M`);
no bound on the charges is imposed.

**Nonempty fragments.**  AL p. 5 and AOZ p. 13 state the conjecture without a condition on the
numbers of nuclei `M₁`, `M₂` of the two fragments.  AL §1.2, p. 9, where the conjecture is
repeated (p. 10, after (15)), consider "two rigid molecules" with nuclear positions `Y₁`, `Y₂`
and write: "After an appropriate translation, we may assume that 0 belongs to both Y₁ and Y₂".
The origin can be a nuclear position of both fragments only if each of them has a nucleus, so a
fragment without nuclei is not contemplated there.  AOZ §1.2, pp. 7–8, speak of "two rigid
submolecules" with `M₁ + M₂ = M` nuclei.  With the hypotheses `0 < A.M` and `0 < B.M` the
conjecture is weaker than the same statement without them (`NeutralityConjectureAllowEmpty` in
`D69N/StatementTargets.lean`, which implies this one).  Its negation is therefore the stronger
claim: it refutes the conjecture whether or not fragments without nuclei are admitted.

**Common nuclear positions.**  In AOZ §1.1–1.2 the fragments are the two parts of one molecule with
pairwise distinct positions, so `Y₁` and `Y₂` have no point in common.  AL §1.2, p. 9, on the
contrary place `0` in both.  Neither condition is imposed here.  This makes no difference: the
fragments enter only through their separate energies, and `E_N(Y,Z)` is "a translation-invariant
function of the nuclear positions" (AL p. 4; `groundEnergy_translate` in
`D69N/Foundations/Translation.lean`).  Each conjecture of this file is equivalent to its
restriction to fragments without common positions (`neutralityConjecture_iff_disjoint` and the
theorems after it, same file). -/
def NeutralityConjecture (κ g : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → 0 < A.M → 0 < B.M → ∀ N₁ N₂ : ℕ,
    N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge →
      groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B
        < groundEnergy κ g N₁ A + groundEnergy κ g N₂ B

/-- The conjecture as formulated by AL (after (5), p. 5), in the units of AL (1). -/
def ALConjecture : Prop := NeutralityConjecture 1 1

/-- The conjecture as formulated by AOZ (Condition (Neutr), eq. (1.51), p. 13) in the
non-relativistic case, for the value `α` of the fine structure constant, without a bound on the
charges.  See `AOZNeutrConjectureStd` for the reading that includes AOZ's standing assumption. -/
def AOZNeutrConjecture (α : ℝ) : Prop := NeutralityConjecture (1 / 2) α

/-! ## Two weaker readings of the published sentences -/

/-- The conjecture as repeated in AL p. 10, after (15): "it is a famous conjecture that the
minimum on the right side is attained in the neutral case", without the word "only".  (AL (15)
prints the first term as `E_{N₁}(Y₁,Z₂)`, an evident misprint for `E_{N₁}(Y₁,Z₁)`; compare AL
(16).)  The neutral allocation is a minimizer, possibly not the only one.  `NeutralityConjecture`
implies this form.  The negation of `NeutralityConjecture` allows a tie and does not refute this
form. -/
def NeutralityConjectureWeak (κ g : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → 0 < A.M → 0 < B.M → ∀ N₁ N₂ : ℕ,
    N₁ + N₂ = A.totalCharge + B.totalCharge →
      groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B
        ≤ groundEnergy κ g N₁ A + groundEnergy κ g N₂ B

/-- Condition (Neutr) of AOZ for the submolecules satisfying AOZ's standing assumption (1.7),
`Z_k < 2/(πα)`.

AOZ p. 6, after (1.9): "Moreover, we assume that α is small enough and that (1.7) holds, so that
`H_N(Y,𝒵)` is bounded from below and we are not going to mention these assumptions explicitly."
Condition (1.7), p. 5, is `Z_k < 2/(πα)` "for all `k ∈ {1,…,M}`".  AOZ introduce it in the
semirelativistic case (their non-relativistic Hamiltonian "is always self-adjoint with operator
domain `H²(ℝ^{3N})` and bounded from below", p. 5), but the sentence of p. 6 is not restricted to
that case.  Here (1.7) is imposed on every nucleus of both fragments; `Real.pi` is the number π.
The other part of the assumption, "α is small enough", comes without a threshold and is not
encoded.  `AOZNeutrConjecture α` implies this form.

For `α ≥ 2/π` no nucleus of charge `≥ 1` satisfies (1.7), and this form is vacuously true. -/
def AOZNeutrConjectureStd (α : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → 0 < A.M → 0 < B.M →
    (∀ m, (A.charge m : ℝ) < 2 / (Real.pi * α)) → (∀ m, (B.charge m : ℝ) < 2 / (Real.pi * α)) →
    ∀ N₁ N₂ : ℕ, N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge →
      groundEnergy (1 / 2) α A.totalCharge A + groundEnergy (1 / 2) α B.totalCharge B
        < groundEnergy (1 / 2) α N₁ A + groundEnergy (1 / 2) α N₂ B

/-! ## The headline: the negation of the conjecture (statements only) -/

/-- Headline, AL formulation: the conjecture of AL is false. -/
def Headline_AL : Prop := ¬ ALConjecture

/-- Headline, AOZ formulation: for every value `α > 0` of the coupling constant, Condition
(Neutr) of AOZ fails for some pair of submolecules. -/
def Headline_AOZ : Prop := ∀ α : ℝ, 0 < α → ¬ AOZNeutrConjecture α

/-- The headline: the conjecture is false as formulated in AL p. 5 ("attained only") and in AOZ
(1.51), case **(NR)**, without a bound on the charges.  It does not by itself refute the two
weaker readings above; see `HeadlineAllReadings`. -/
def Headline : Prop := Headline_AL ∧ Headline_AOZ

/-- The headline in all the readings stated in this file: AL p. 5, AL p. 10, and AOZ (1.51), case
**(NR)**, with and without (1.7).  In addition to `Headline`:

* the weak wording of AL p. 10 (`NeutralityConjectureWeak`) is false, in the units of AL and, for
  every `α > 0`, in the units of AOZ;
* Condition (Neutr) of AOZ is false under their standing assumption (1.7) on the charges
  (`AOZNeutrConjectureStd α`), for every `α` with `0 < α < 2/π`, a range that contains the
  physical value `α ≈ 1/137`.  For `α ≥ 2/π` that reading is vacuously true.

Like `Headline`, this is a negation of published statements only.  It says nothing about the sizes
or the electron numbers of a counterexample.  About its charges it says that they can be chosen to
satisfy (1.7); for `1/π ≤ α < 2/π` this means that all of them are `1`.

Not covered: AOZ's semirelativistic case **(SR)**; the restriction to pairs of fragments with two
locally stable configurations (AL p. 10, before (14); AOZ p. 8, Condition (Min)), which neither
paper names as a hypothesis of the conjecture; the restriction to two atoms. -/
def HeadlineAllReadings : Prop :=
  Headline ∧ ¬ NeutralityConjectureWeak 1 1 ∧
    ∀ α : ℝ, 0 < α →
      ¬ NeutralityConjectureWeak (1 / 2) α ∧ (α < 2 / Real.pi → ¬ AOZNeutrConjectureStd α)

/-! ## The witness in hartree atomic units (statement only) -/

/-- The D69N claim in hartree atomic units: there are two nonempty systems `A`, `B` of protons
(all charges equal to `1`, pairwise distinct positions) such that moving one electron from `A` to
`B` strictly lowers the sum of the ground state energies of the fragments,

`E_{|A|−1}(A) + E_{|B|+1}(B) < E_{|A|}(A) + E_{|B|}(B)`.

`N₁ = |A| − 1` is written `N₁ + 1 = |A|`, avoiding subtraction in `ℕ`.  The passage from this
statement to `Headline` and `HeadlineAllReadings` (a dilation of the positions) is not part of
this file; it is proved in `D69N/Reduction.lean`. -/
def WitnessHartree : Prop :=
  ∃ A B : Molecule, A.Valid ∧ B.Valid ∧ 0 < A.M ∧ 0 < B.M ∧
    (∀ m, A.charge m = 1) ∧ (∀ m, B.charge m = 1) ∧
    ∃ N₁ N₂ : ℕ, N₁ + 1 = A.totalCharge ∧ N₂ = B.totalCharge + 1 ∧
      groundEnergy (1 / 2) 1 N₁ A + groundEnergy (1 / 2) 1 N₂ B
        < groundEnergy (1 / 2) 1 A.totalCharge A + groundEnergy (1 / 2) 1 B.totalCharge B

end D69N
