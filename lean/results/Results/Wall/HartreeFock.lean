import Results.Wall.Definitions

/-! What the theorem on Slater determinants says about energies and overlaps: the Hartree-Fock energy and
four statements.  Definitions only, no proofs; the proofs are in `Results/Wall/Consequences.lean` and
`Results/Wall/Final.lean`.  Units are hartree; the constants and `N₀` depend only on the class of molecules
(in `CiFixed`, `N₀` also depends on the number of excitations) and are not computed. -/

set_option autoImplicit false

open D69N

noncomputable section

namespace Results.Wall

/-- The energies of determinants of orthonormal orbitals (general spinors), `H¹` part. -/
def hfSet (N : ℕ) (mol : Molecule) : Set ℝ :=
  {e | ∃ (φ : Fin N → Orbital) (Φ : H1State N), Orthonormal ℂ φ ∧
    Φ.toL2 = Results.Wall.slater φ ∧ energy (1 / 2) 1 mol Φ = e}

/-- The (generalized, i.e. least constrained) Hartree–Fock energy. -/
def hfEnergy (N : ℕ) (mol : Molecule) : ℝ := sInf (hfSet N mol)

/-- The Hartree-Fock energy of a large molecule is too high by at least a constant times `N`. -/
def CorrelationEnergy : Prop :=
  ∀ (zmax : ℕ) (Q δ L : ℝ), 0 < δ →
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        κ * N ≤ hfEnergy N mol - E_hartree N mol

/-- The same for every normalized state in the span of at most `exp(cN)` determinants. -/
def SpanOfDeterminants : Prop :=
  ∀ (zmax : ℕ) (Q δ L : ℝ), 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (φ : Fin K → Fin N → Orbital), (K : ℝ) ≤ Real.exp (c * N) →
          ∀ Φ : H1State N, Φ.normSq = 1 →
            Φ.toL2 ∈ Submodule.span ℂ (Set.range fun k => Results.Wall.slater (φ k)) →
              E_hartree N mol + c * N ≤ energy (1 / 2) 1 mol Φ

/-- A ground state, if there is one, has overlap at most `exp(-dN)` with every determinant. -/
def GroundStateOverlap : Prop :=
  ∀ (zmax : ℕ) (Q δ L : ℝ), 0 < δ →
    ∃ d : ℝ, 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (f : AntisymL2 N) (hf : f ∈ (hamiltonian N mol).domain),
          hamiltonian N mol ⟨f, hf⟩ = (E_hartree N mol : ℂ) • f → ‖f‖ = 1 →
            ∀ φ : Fin N → Orbital, Orthonormal ℂ φ →
              ‖(inner ℂ f (Results.Wall.slater φ) : ℂ)‖ ≤ Real.exp (-(d * N))

/-- Configuration interaction with a fixed number `r₀` of excitations over at most `exp(κN)`
references misses at least `κN`; `κ` does not depend on `r₀`, but `N₀` does. -/
def CiFixed : Prop :=
  ∀ (zmax : ℕ) (Q δ L : ℝ), 0 < δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ r₀ : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (u : Fin K → Fin N → Orbital), (K : ℝ) ≤ Real.exp (κ * N) →
          (∀ i, Orthonormal ℂ (u i)) → ∀ Φ : H1State N, Φ.normSq = 1 →
            Φ.toL2 ∈ listSpace u (fun _ => r₀) →
              E_hartree N mol + κ * N ≤ energy (1 / 2) 1 mol Φ

end Results.Wall
