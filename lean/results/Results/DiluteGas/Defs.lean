import Results.DiluteGas.Statement

/-! Common definitions (package C0 of `notes/C/PLAN.md`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- Potential of the uniform charge on `S`. -/
def bg (S : Set E3) (y : E3) : ℝ := ∫ z in S, 1 / ‖y - z‖

/-- The repulsion `∑_{i<j} 1/|x_i - x_j|`. -/
def coul {N : ℕ} (x : Pos N) : ℝ := ∑ i : Fin N, ∑ j : Fin N with i < j, 1 / ‖x i - x j‖

/-- `U_S`: electrons at `x` and the background `1_S`. -/
def jell (S : Set E3) {N : ℕ} (x : Pos N) : ℝ :=
  coul x - ∑ i, bg S (x i) + (∫ y in S, bg S y) / 2

/-- `P`: `confined N` with the constant that makes it equal to `potential N 1` on the ball. -/
def ext (N : ℕ) (x : Pos N) : ℝ :=
  confined N x - N * (2 * Real.pi * radius N 1 ^ 2)
    + (∫ y in droplet N 1, bg (droplet N 1) y) / 2

/-- Kinetic energy of the particles in `B`. -/
def kinS {N : ℕ} (B : Finset (Fin N)) (ψ : Pos N → ℂ) : ℝ :=
  ∑ j ∈ B, ∑ a : Fin 3, ∫ x, ‖partialDeriv ψ j a x‖ ^ 2

/-- `h² T_B(ψ) + ∫ W |ψ|²`. -/
def en {N : ℕ} (h : ℝ) (W : Pos N → ℝ) (B : Finset (Fin N)) (ψ : Pos N → ℂ) : ℝ :=
  h ^ 2 * kinS B ψ + ∫ x, W x * ‖ψ x‖ ^ 2

/-- A normalised test function. -/
structure Unit1 {N : ℕ} (ψ : Pos N → ℂ) : Prop where
  test : IsTestFunction ψ
  mass : ∫ x, ‖ψ x‖ ^ 2 = 1

/-- A normalised antisymmetric test function with `q` spin states. -/
structure QState {q N : ℕ} (Ψ : (Fin N → Fin q) → Pos N → ℂ) : Prop where
  smooth : ∀ s, IsTestFunction (Ψ s)
  antisymm : ∀ (π : Equiv.Perm (Fin N)) (s : Fin N → Fin q) (x : Pos N),
    Ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ s x
  mass : ∑ s, ∫ x, ‖Ψ s x‖ ^ 2 = 1

/-- All particles are in `T`. -/
def InSet {q N : ℕ} (T : Set E3) (Ψ : (Fin N → Fin q) → Pos N → ℂ) : Prop :=
  ∀ s x, Ψ s x ≠ 0 → ∀ j, x j ∈ T

/-- Energy with spins. -/
def enS {q N : ℕ} (h : ℝ) (W : Pos N → ℝ) (Ψ : (Fin N → Fin q) → Pos N → ℂ) : ℝ :=
  ∑ s, en h W Finset.univ (Ψ s)

/-- `E_{N,q}(h)`: ground state energy at density one with kinetic operator `-h²Δ`. -/
def gse (q N : ℕ) (h : ℝ) : ℝ :=
  sInf (Set.range fun Ψ : Trial q N 1 => enS h (potential N 1) Ψ.ψ)

/-- Every point of the closure has a ball of radius `s` inside, at distance at most `2s`. -/
def Roomy (S : Set E3) : Prop :=
  ∀ y ∈ closure S, ∀ s, 0 < s → s ≤ 1 / 2000 →
    ∃ c, ‖c - y‖ ≤ 2 * s ∧ Metric.closedBall c s ⊆ interior S

/-- A background region with integer volume `M`. -/
structure Region (S : Set E3) (M : ℕ) : Prop where
  meas : MeasurableSet S
  bdd : Bornology.IsBounded S
  vol : volume S = M

/-- Separated configurations in the closed ball. -/
def sepConf (a : ℝ) (N : ℕ) : Set (Pos N) :=
  {x ∈ configurations N | ∀ i j, i ≠ j → a ≤ ‖x i - x j‖}

/-- Repulsion of a family of laws, with values in `[0,∞]`; here `0⁻¹ = ∞`. -/
def rep {ι : Type} [Fintype ι] (μ : ι → Measure E3) (y : E3) : ENNReal :=
  ∑ j, ∫⁻ z, ‖y - z‖ₑ⁻¹ ∂μ j

/-- `y` is a global minimum of the one-particle potential `rep μ - bg S`. -/
def IsMinPt {ι : Type} [Fintype ι] (S : Set E3) (μ : ι → Measure E3) (y : E3) : Prop :=
  rep μ y ≠ ⊤ ∧ ∀ z, rep μ z ≠ ⊤ → (rep μ y).toReal - bg S y ≤ (rep μ z).toReal - bg S z

/-- `U_S` plus one-body terms of the particles outside `B`. -/
def extW (S : Set E3) {M : ℕ} (w : Fin M → E3 → ℝ) (B : Finset (Fin M)) (x : Pos M) : ℝ :=
  jell S x + ∑ i ∈ Bᶜ, w i (x i)

/-- Taylor remainder of order two of `1/|v+z|` in `z`. -/
def pairRem (v z : E3) : ℝ :=
  1 / ‖v + z‖ - (1 / ‖v‖ - inner ℝ v z / ‖v‖ ^ 3
    + (3 * inner ℝ v z ^ 2 / ‖v‖ ^ 5 - ‖z‖ ^ 2 / ‖v‖ ^ 3) / 2)

end Results.DiluteGas
