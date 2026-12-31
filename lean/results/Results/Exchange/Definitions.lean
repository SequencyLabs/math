/-
Exchange splitting of hydrogen atoms at large distance: the definitions and the claims, without proofs.
-/
module

public import D69N.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The singlet-triplet splitting of the hydrogen molecule at large distance

`N` electrons of spin 1/2 move in the field of fixed protons.  In atomic units the Hamiltonian is

`H = Σ_j (-Δ_j / 2) - Σ_{j,m} 1/|x_j - y_m| + Σ_{j<k} 1/|x_j - x_k| + Σ_{l<m} 1/|y_l - y_m|`,

on the antisymmetric space, with quadratic form `D69N.energy (1/2) 1` on the form domain
`D69N.H1State N`.  It commutes with the total spin.  `spinEnergy S N mol` is defined as the infimum
of the form over the normalized states of total spin `S`.  By the variational principle this is the
bottom of the spectrum of `H` in that spin sector; that sentence explains the definition and is not
part of the claims.  The claims are, as the distance `a` tends to infinity,

* `(E(triplet) - E(singlet)) / (a^(5/2) e^(-2a)) → γ` for two protons at distance `a`,
* `(E(quartet) - E(doublet)) / (a^(5/2) e^(-2a)) → (3/2) γ` for an equilateral triangle of side `a`,

with `γ = 4 √π ∫₀¹ e^(-x) x^(3/2) √(2-x) dx = 1.63657…`.

The splittings are the full energy differences, higher spin minus lower spin; part of the literature
uses `J`, half of the difference with the opposite sign, and then the constant is `γ/2`.  The protons
are at the points given in `protonPair` and `protonTriangle`; other positions of the same shape follow
by a rigid motion, which is not part of the claims.

The protons are fixed points, the motion of the nuclei and relativistic effects are not included, and
no rate of convergence is claimed.  The decimal value of `γ` is not part of the claims.

This file contains definitions only; `H1State`, `energy`, `Molecule` and the types under them are in
`D69N/Statement.lean`.  `Statement.lean` proves checks of the definitions, `Main.lean` the claims.

Lean conventions: `sInf ∅ = 0`, and `sInf S = 0` if `S ⊆ ℝ` is not bounded below.  Neither case
occurs here (`bddBelow_spinEnergySet`, `singlet_nonempty`, `triplet_nonempty`, `doublet_nonempty`,
`quartet_nonempty` in `Statement.lean`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

/-! ## Total spin -/

/-- The square of the total spin of `N` spin-1/2 particles (`ħ = 1`) on spin functions
`χ(s₁,…,s_N)`, in Dirac's form `S² = N(4-N)/4 + Σ_{j<k} P_{jk}`, where `P_{jk}` exchanges the spin
variables `s_j` and `s_k`.  `sum_spinComp_sq` in `Statement.lean` proves that this is `S_x² + S_y² + S_z²` with
`S_α = ½ Σ_j σ_α^{(j)}` and the Pauli matrices `σ_α`. -/
noncomputable def spinSq {N : ℕ} (χ : Spin N → ℂ) (s : Spin N) : ℂ :=
  (N : ℂ) * (4 - N) / 4 * χ s + ∑ j : Fin N, ∑ k : Fin N with j < k, χ (s ∘ Equiv.swap j k)

/-- The state `Φ` has total spin `S`: `S² Φ = S(S+1) Φ`, at every point; a state that satisfies this
almost everywhere can be changed on a null set so that it holds everywhere, with the same energy.  The spin variables are acted on, the
positions are fixed.  For two electrons `S = 0` is the singlet and `S = 1` the triplet; for three
electrons `S = 1/2` is the doublet and `S = 3/2` the quartet. -/
def HasSpin {N : ℕ} (S : ℝ) (Φ : H1State N) : Prop :=
  ∀ (s : Spin N) (x : Pos N), spinSq (fun t => Φ.ψ t x) s = ((S * (S + 1) : ℝ) : ℂ) * Φ.ψ s x

/-! ## Lowest energies in a spin sector -/

/-- The energies `⟨Φ, H Φ⟩`, in hartree, of the normalized states of total spin `S`. -/
def spinEnergySet (S : ℝ) (N : ℕ) (mol : Molecule) : Set ℝ :=
  {e | ∃ Φ : H1State N, HasSpin S Φ ∧ Φ.normSq = 1 ∧ energy (1 / 2) 1 mol Φ = e}

/-- The lowest energy of `N` electrons of total spin `S` in the field of `mol`, in hartree. -/
noncomputable def spinEnergy (S : ℝ) (N : ℕ) (mol : Molecule) : ℝ :=
  sInf (spinEnergySet S N mol)

/-! ## The nuclei -/

/-- Two protons at the points `0` and `(a, 0, 0)`. -/
noncomputable def protonPair (a : ℝ) : Molecule :=
  ⟨2, ![0, EuclideanSpace.single 0 a], fun _ => 1⟩

/-- Three protons at the points `(c,0,0)`, `(0,c,0)`, `(0,0,c)` with `c = a/√2`, the corners of an
equilateral triangle of side `a` (`norm_protonTriangle`). -/
noncomputable def protonTriangle (a : ℝ) : Molecule :=
  ⟨3, fun m => EuclideanSpace.single m (a / √2), fun _ => 1⟩

/-! ## The splittings, the constant and the target -/

/-- `J₂(a)`: lowest triplet energy minus lowest singlet energy of two electrons and two protons at
distance `a`. -/
noncomputable def splittingPair (a : ℝ) : ℝ :=
  spinEnergy 1 2 (protonPair a) - spinEnergy 0 2 (protonPair a)

/-- `J₃(a)`: lowest quartet energy minus lowest doublet energy of three electrons and three protons
in an equilateral triangle of side `a`. -/
noncomputable def splittingTriangle (a : ℝ) : ℝ :=
  spinEnergy (3 / 2) 3 (protonTriangle a) - spinEnergy (1 / 2) 3 (protonTriangle a)

/-- The constant `γ = 4 √π ∫₀¹ e^(-x) x^(3/2) √(2-x) dx = 1.63657…`. -/
noncomputable def exchangeConst : ℝ :=
  4 * √Real.pi * ∫ x in (0 : ℝ)..1, Real.exp (-x) * x ^ (3 / 2 : ℝ) * √(2 - x)

/-- The scale `a^(5/2) e^(-2a)`. -/
noncomputable def exchangeScale (a : ℝ) : ℝ := a ^ (5 / 2 : ℝ) * Real.exp (-2 * a)

/-- The splitting of two hydrogen atoms: `J₂(a) / (a^(5/2) e^(-2a)) → γ` as `a → ∞`. -/
def TargetPair : Prop :=
  Tendsto (fun a => splittingPair a / exchangeScale a) atTop (𝓝 exchangeConst)

/-- The splitting of an equilateral triangle of hydrogen atoms:
`J₃(a) / (a^(5/2) e^(-2a)) → (3/2) γ` as `a → ∞`. -/
def TargetTriangle : Prop :=
  Tendsto (fun a => splittingTriangle a / exchangeScale a) atTop (𝓝 (3 / 2 * exchangeConst))

/-- The theorem proved in `Results/Exchange/Main.lean`: both limits. -/
def Target : Prop := TargetPair ∧ TargetTriangle

end Results.Exchange
