/-
D69N formalization, foundations: the exact ground state energy of the one-electron atom (sanity
target `S4`).  Everything in this file is proved.
-/
module

public import D69N.Foundations.BoundedBelow
public import D69N.Foundations.HydrogenTrial

/-!
# The hydrogen atom

One electron and one nucleus of charge `z ≥ 1` at `y`, with the Hamiltonian
`−κ Δ − g z / |x − y|` (`κ, g > 0`), have the ground state energy `− (z g)² / (4κ)`
(`S4_holds : S4`), and the minimum is attained (`exists_hydrogen_ground`).  In the three
conventions of `D69N/Statement.lean` the energy of the hydrogen atom is `−1/4` (AL), `−α²/2`
(AOZ) and `−1/2` (hartree).

## Method

* Upper bound: `hydrogenState a y` has the wavefunction `exp(−a|x − y|)` in both spin components.
  By the integrals of `D69N/Foundations/HydrogenTrial.lean` its norm is `2π/a³`, its kinetic
  energy `2π/a` and its potential energy `−2πz/a²`, so its Rayleigh quotient is `κa² − gza`,
  which is `−(zg)²/(4κ)` for `a = zg/(2κ)`.
* Lower bound: `energy_lower_bound` with `N = 1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## The trial state -/

/-- The (unnormalized) one-electron state with wavefunction `exp(−a|x − y|)` in both spin
components, `a > 0`. -/
noncomputable def hydrogenState {a : ℝ} (ha : 0 < a) (y : E3) : H1State 1 where
  ψ := fun _ => hydrogenTrial a y
  grad := fun _ b _ => hydrogenTrialGrad a y b
  ψ_memLp := fun _ => hydrogenTrial_memLp ha y
  grad_memLp := fun _ b _ => hydrogenTrialGrad_memLp ha y b
  weak := fun j b _ => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hydrogenTrial_hasWeakPartial ha y b
  antisymm := fun π s x => by simp [Subsingleton.elim π 1]
  coulomb_integrable := fun _ => ⟨fun j y' => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact integrable_hydrogenTrial_sq_div ha y y', fun j k h => absurd (Subsingleton.elim j k) h⟩

/-- The norm of the trial state: `⟨Φ, Φ⟩ = 2π/a³` (two spin components). -/
theorem hydrogenState_normSq {a : ℝ} (ha : 0 < a) (y : E3) :
    (hydrogenState ha y).normSq = 2 * (Real.pi / a ^ 3) := by
  simp [H1State.normSq, hydrogenState, integral_hydrogenTrial_sq ha y]

/-- The kinetic energy of the trial state: `⟨Φ, −Δ Φ⟩ = 2π/a`. -/
theorem hydrogenState_kinetic {a : ℝ} (ha : 0 < a) (y : E3) :
    (hydrogenState ha y).kinetic = 2 * (Real.pi / a) := by
  simp [H1State.kinetic, hydrogenState, integral_hydrogenTrialGrad_sq ha y]

/-- The potential energy of the trial state: `⟨Φ, −z/|x − y| Φ⟩ = −2πz/a²`. -/
theorem hydrogenState_potential {a : ℝ} (ha : 0 < a) (y : E3) (z : ℕ) :
    (hydrogenState ha y).potential (Molecule.atom y z) = -(z * (2 * (Real.pi / a ^ 2))) := by
  have h : ∀ x : Pos 1, coulomb (Molecule.atom y z) 1 x * ‖hydrogenTrial a y x‖ ^ 2
      = -(z * (‖hydrogenTrial a y x‖ ^ 2 / ‖x 0 - y‖)) := fun x => by
    rw [coulomb_atom_one]; ring
  simp only [H1State.potential, hydrogenState, h, integral_neg, integral_const_mul,
    integral_hydrogenTrial_sq_div ha y]
  simp
  ring

/-- The energy of the trial state: `⟨Φ, H Φ⟩ = (κa² − gza) ⟨Φ, Φ⟩`. -/
theorem hydrogenState_energy {a : ℝ} (ha : 0 < a) (y : E3) (z : ℕ) (κ g : ℝ) :
    energy κ g (Molecule.atom y z) (hydrogenState ha y)
      = (κ * a ^ 2 - g * z * a) * (hydrogenState ha y).normSq := by
  rw [energy, hydrogenState_normSq, hydrogenState_kinetic, hydrogenState_potential]
  field_simp
  ring

/-! ## The ground state energy -/

/-- A normalised one-electron state attaining the hydrogenic ground energy. -/
theorem exists_hydrogen_ground {κ g : ℝ} (hκ : 0 < κ) (hg : 0 < g) (y : E3) (z : ℕ)
    (hz : 1 ≤ z) : ∃ Φ : H1State 1, Φ.normSq = 1 ∧
      energy κ g (Molecule.atom y z) Φ = -(((z : ℝ) * g) ^ 2 / (4 * κ)) := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have ha : 0 < (z : ℝ) * g / (2 * κ) := by positivity
  have hn : 0 < (hydrogenState ha y).normSq := by
    rw [hydrogenState_normSq]
    exact mul_pos two_pos (div_pos Real.pi_pos (pow_pos ha 3))
  obtain ⟨c, h1, he⟩ := (hydrogenState ha y).exists_smul_normSq_eq_one hn
  refine ⟨(hydrogenState ha y).smul c, h1, ?_⟩
  rw [he, hydrogenState_energy, mul_div_cancel_right₀ _ hn.ne']
  field_simp
  ring

/-- **Sanity target S4**: the hydrogen-like atom.  For `κ, g > 0`, one electron and one nucleus of
charge `z ≥ 1` have the ground state energy `−(zg)² / (4κ)`. -/
theorem S4_holds : S4 := by
  intro κ g hκ hg y z hz
  obtain ⟨Φ, hΦ, hE⟩ := exists_hydrogen_ground hκ hg y z hz
  refine le_antisymm ((groundEnergy_le_energy (S2_holds κ g hκ hg.le 1 _) Φ hΦ).trans_eq hE) ?_
  refine le_trans (le_of_eq ?_) (groundEnergy_lower_bound hκ hg.le _ ⟨_, Φ, hΦ, rfl⟩)
  rw [Molecule.totalCharge_atom, Nat.cast_one, one_mul, mul_comm (z : ℝ) g]

/-- The ground state energy of the hydrogen-like atom belongs to the energy set: the infimum that
defines `groundEnergy` is a minimum. -/
theorem groundEnergy_atom_one_mem_energySet {κ g : ℝ} (hκ : 0 < κ) (hg : 0 < g) (y : E3)
    {z : ℕ} (hz : 1 ≤ z) :
    groundEnergy κ g 1 (Molecule.atom y z) ∈ energySet κ g 1 (Molecule.atom y z) := by
  rw [S4_holds κ g hκ hg y z hz]
  exact exists_hydrogen_ground hκ hg y z hz

/-! ## The hydrogen atom in the three conventions -/

/-- Hydrogen in the convention of AL, `H = −Δ − 1/|x − y|`: the energy is `−1/4`. -/
theorem E_AL_hydrogen (y : E3) : E_AL 1 (Molecule.atom y 1) = -(1 / 4) := by
  rw [E_AL, S4_holds 1 1 one_pos one_pos y 1 le_rfl]
  norm_num

/-- Hydrogen in the convention of AOZ, `H = −Δ/2 − α/|x − y|`: the energy is `−α²/2`. -/
theorem E_AOZ_hydrogen {α : ℝ} (hα : 0 < α) (y : E3) :
    E_AOZ α 1 (Molecule.atom y 1) = -(α ^ 2 / 2) := by
  rw [E_AOZ, S4_holds (1 / 2) α one_half_pos hα y 1 le_rfl, Nat.cast_one, one_mul]
  norm_num

/-- Hydrogen in hartree atomic units, `H = −Δ/2 − 1/|x − y|`: the energy is `−1/2`. -/
theorem E_hartree_hydrogen (y : E3) : E_hartree 1 (Molecule.atom y 1) = -(1 / 2) := by
  rw [E_hartree, S4_holds (1 / 2) 1 one_half_pos one_pos y 1 le_rfl]
  norm_num

end D69N
