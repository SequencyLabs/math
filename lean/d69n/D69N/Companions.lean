/-
D69N formalization: four companions of the headline, in forms that are easier to read.
They do not replace the headline, `D69N.headlineAllReadings` in `D69N/Route/Final.lean`.
-/
module

public import D69N.Foundations.Translation
public import D69N.Route.Final
public import D69N.Spectrum.PaperOperator

/-!
# Companions of the headline

The headline is the negation of a published conjecture, written with infima of real numbers. This
file states what the proof gives in four other forms.

1. `exists_gap`: for every `ε > 0` there are two finite sets of protons for which moving one
   electron from the first to the second lowers the sum of the two ground state energies by at
   least `1/10 - ε` hartree.
2. `elementary`: the same with the number `7/100` and without any infimum, operator, spectrum or
   weak derivative. It compares the energies of individual wavefunctions (which exist; they are
   not given by formulas). The statement is elementary, not the proof. Its definitions
   (`Elementary.R3`, `Elementary.Wave`, `Elementary.IsState`, `Elementary.coulomb`,
   `Elementary.energy`) are written directly from Mathlib. That the infimum of these energies
   is the ground state energy of the headline is `Elementary.isGLB_energy`.
3. `headline_spectral`: the conjecture is also false if `E_N` is, as in the papers, the least point
   of the spectrum of the Hamiltonian of arXiv:1809.06110, (1). For the non-relativistic
   Hamiltonian of arXiv:2212.11938 this is `headline_spectral_AOZ`.
4. `hydrogen_pair`: for two single protons the conjecture is true with the definitions of this
   project. So no slip in the definitions makes it false for every pair of fragments.

**Scope.** As in the headline: two rigid fragments, that is, the nuclei are fixed points of `ℝ³`;
non-relativistic kinetic energy; electrons with spin 1/2. The fragments of the proof are very large
sets of protons whose positions were chosen by hand and are far from equilibrium. Nothing is said
about

* two atoms, that is, fragments with one nucleus each (except for two hydrogen atoms, item 4);
* relaxed molecules, that is, nuclei at a minimum of the energy with respect to their positions;
* the semirelativistic case (SR) of arXiv:2212.11938.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-! ## 1. Definitions for the elementary form

Hartree units: lengths in bohr, energies in hartree. The electrons are numbered by `Fin N`, the
coordinates of `ℝ³` by `Fin 3`, the two spin values by `Fin 2`. -/

/-- The space `ℝ³` with the Euclidean norm `‖x‖ = √(x₁² + x₂² + x₃²)` and the Lebesgue measure. -/
abbrev Elementary.R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Functions `Ψ(s, x)` of the spins `s = (s₁, …, s_N)` and the positions `x = (x₁, …, x_N)` of `N`
electrons, `s_j ∈ {0, 1}` and `x_j ∈ ℝ³`, with values in `ℂ`. -/
abbrev Elementary.Wave (N : ℕ) : Type := (Fin N → Fin 2) → (Fin N → Elementary.R3) → ℂ

/-- `Ψ` is a normalised state of `N` electrons: for each choice of the spins it is a smooth function
of the positions that vanishes outside a bounded set; it changes its sign when two electrons are
exchanged, positions and spins together (Pauli principle); and `∑_s ∫ |Ψ(s, x)|² dx = 1`. -/
structure Elementary.IsState {N : ℕ} (Ψ : Elementary.Wave N) : Prop where
  /-- `x ↦ Ψ(s, x)` has derivatives of every order. -/
  smooth : ∀ s, ContDiff ℝ ∞ (Ψ s)
  /-- `x ↦ Ψ(s, x)` vanishes outside a compact set. -/
  compact : ∀ s, HasCompactSupport (Ψ s)
  /-- Exchanging the electrons `i ≠ j` changes the sign. -/
  pauli : ∀ i j : Fin N, i ≠ j → ∀ s x,
    Ψ (s ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = -Ψ s x
  /-- `∑_s ∫ |Ψ(s, x)|² dx = 1`. -/
  normalised : ∑ s, ∫ x, ‖Ψ s x‖ ^ 2 = 1

/-- The Coulomb energy of electrons at the points `x₁, …, x_N` and protons at the points of `A`:
`-∑_j ∑_{a ∈ A} 1/|x_j - a| + ∑_{ {j, k} } 1/|x_j - x_k| + ∑_{ {a, b} ⊂ A } 1/|a - b|`. A sum over
unordered pairs is written as half the sum over the ordered pairs of different elements. (In Lean
`1/0 = 0`; this concerns a set of `x` of measure zero.) -/
noncomputable def Elementary.coulomb (A : Finset Elementary.R3) {N : ℕ}
    (x : Fin N → Elementary.R3) : ℝ :=
  -(∑ j, ∑ a ∈ A, 1 / ‖x j - a‖)
    + (∑ j, ∑ k with j ≠ k, 1 / ‖x j - x k‖) / 2
    + (∑ a ∈ A, ∑ b ∈ A with a ≠ b, 1 / ‖a - b‖) / 2

/-- The energy of the state `Ψ` in the field of protons at the points of `A`:
`½ ∑_s ∑_j ∫ |∇_j Ψ(s, x)|² dx + ∑_s ∫ V(x) |Ψ(s, x)|² dx`, `V = Elementary.coulomb A`. Here
`|∇_j Ψ|²` is the sum over `a = 1, 2, 3` of the squared modulus of the derivative at `t = 0` of `Ψ`
when the electron `j` is moved by `t` in the direction of the coordinate `a`. For a state all these
integrals converge (`Elementary.IsState.integrable`). -/
noncomputable def Elementary.energy (A : Finset Elementary.R3) {N : ℕ}
    (Ψ : Elementary.Wave N) : ℝ :=
  1 / 2 * (∑ s, ∑ j : Fin N, ∑ a : Fin 3, ∫ x : Fin N → R3,
      ‖deriv (fun t : ℝ => Ψ s (x + Pi.single j (EuclideanSpace.single a t))) 0‖ ^ 2)
    + ∑ s, ∫ x, Elementary.coulomb A x * ‖Ψ s x‖ ^ 2

/-! ## 2. The bridge from the elementary definitions to the project -/

namespace Elementary

variable {N : ℕ}

/-- The Coulomb energy is the potential of `D69N/Statement.lean` for the protons `A`. -/
theorem coulomb_eq (A : Finset R3) (x : Fin N → R3) :
    Elementary.coulomb A x = D69N.coulomb (ofFinset A) N x := by
  rw [coulomb_ofFinset, coulOn,
    sum_lt_eq_sum_ne_div_two _ fun i j => by rw [norm_sub_rev], nucRep, Elementary.coulomb]

/-- The derivative in the definition of `Elementary.energy` is the partial derivative
`∂Ψ(s, ·)/∂x_{j,a}` of `D69N/Statement.lean`. -/
theorem deriv_eq {f : (Fin N → R3) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin N) (a : Fin 3)
    (x : Fin N → R3) :
    deriv (fun t : ℝ => f (x + Pi.single j (EuclideanSpace.single a t))) 0
      = partialDeriv f j a x := by
  have h : ∀ t : ℝ, x + Pi.single j (EuclideanSpace.single a t)
      = x + t • (Pi.single j (EuclideanSpace.single a (1 : ℝ)) : Fin N → R3) := fun t => by
    have h1 : EuclideanSpace.single a t = t • EuclideanSpace.single a (1 : ℝ) := by
      ext i
      by_cases hi : i = a <;> simp [hi]
    rw [h1, Pi.single_smul']
  simp only [h]
  exact ((hf.differentiable (by simp)) x).lineDeriv_eq_fderiv

/-- A sign change under every exchange of two electrons means `Ψ(π·) = sign(π) Ψ` for every
permutation `π`. -/
theorem IsState.antisymm {Ψ : Wave N} (h : IsState Ψ) (π : Equiv.Perm (Fin N)) :
    ∀ (s : Spin N) (x : Pos N),
      Ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ s x := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => intro s x; simp
  | swap_mul f i j hij ih =>
    intro s x
    have h1 := ih (s ∘ Equiv.swap i j) (x ∘ Equiv.swap i j)
    rw [h.pauli i j hij] at h1
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    refine Eq.trans h1 ?_
    simp

/-- The spin components of a state are test functions. -/
theorem IsState.isTestFunction {Ψ : Wave N} (h : IsState Ψ) (s : Spin N) :
    IsTestFunction (Ψ s) := ⟨h.smooth s, h.compact s⟩

/-- A state as an element of the form domain of `D69N/Statement.lean`. -/
noncomputable def IsState.toH1State {Ψ : Wave N} (h : IsState Ψ) : H1State N :=
  H1State.ofTestFunction Ψ h.isTestFunction h.antisymm

/-- It is normalised. -/
theorem IsState.normSq_toH1State {Ψ : Wave N} (h : IsState Ψ) : h.toH1State.normSq = 1 :=
  h.normalised

/-- Its energy in the sense of `D69N/Statement.lean`, in hartree units, is `Elementary.energy`. -/
theorem IsState.energy_toH1State {Ψ : Wave N} (h : IsState Ψ) (A : Finset R3) :
    D69N.energy (1 / 2) 1 (ofFinset A) h.toH1State = Elementary.energy A Ψ := by
  simp only [Elementary.energy, coulomb_eq, fun s => deriv_eq (h.smooth s), D69N.energy, one_mul]
  rfl

/-- All integrals in the definition of the energy of a state converge absolutely. -/
theorem IsState.integrable {Ψ : Wave N} (h : IsState Ψ) (A : Finset R3) (s : Fin N → Fin 2) :
    Integrable (fun x => ‖Ψ s x‖ ^ 2) ∧
    (∀ (j : Fin N) (a : Fin 3), Integrable fun x : Fin N → R3 =>
      ‖deriv (fun t : ℝ => Ψ s (x + Pi.single j (EuclideanSpace.single a t))) 0‖ ^ 2) ∧
    Integrable fun x => Elementary.coulomb A x * ‖Ψ s x‖ ^ 2 := by
  simp only [coulomb_eq, deriv_eq (h.smooth s)]
  exact ⟨h.toH1State.integrable_norm_sq s, fun j a => h.toH1State.integrable_grad_norm_sq j a s,
    h.toH1State.integrable_coulomb_mul (ofFinset A) s⟩

/-- **The bridge.** For every finite set `A` of protons and every `N`, the ground state energy of
`D69N/Statement.lean` in hartree units is the greatest lower bound of the energies
`Elementary.energy A Ψ` of the normalised states `Ψ` of `N` electrons. In particular there are such
states for every `N`, and their energies are bounded from below. -/
theorem isGLB_energy (A : Finset R3) (N : ℕ) :
    IsGLB {e : ℝ | ∃ Ψ : Wave N, IsState Ψ ∧ Elementary.energy A Ψ = e}
      (E_hartree N (ofFinset A)) := by
  have hset : {e : ℝ | ∃ Ψ : Wave N, IsState Ψ ∧ Elementary.energy A Ψ = e}
      = coreEnergySet (1 / 2) 1 N (ofFinset A) := by
    ext e
    constructor
    · rintro ⟨Ψ, h, rfl⟩
      exact ⟨Ψ, h.isTestFunction, h.antisymm, h.normSq_toH1State, h.energy_toH1State A⟩
    · rintro ⟨Ψ, hΨ, ha, h1, rfl⟩
      have h : IsState Ψ := ⟨fun s => (hΨ s).1, fun s => (hΨ s).2, fun i j hij s x => by
        rw [ha, Equiv.Perm.sign_swap hij]; simp, h1⟩
      exact ⟨Ψ, h, (h.energy_toH1State A).symm⟩
  rw [hset, E_hartree, groundEnergy_eq_sInf_core one_half_pos zero_le_one]
  exact isGLB_csInf (coreEnergySet_nonempty _ _ _ _)
    (bddBelow_coreEnergySet one_half_pos zero_le_one _ _)

/-- A check of the units: for one proton and one electron the greatest lower bound of the energies
is `-1/2` hartree, the ground state energy of the hydrogen atom. -/
theorem isGLB_energy_hydrogen (y : R3) :
    IsGLB {e : ℝ | ∃ Ψ : Wave 1, IsState Ψ ∧ Elementary.energy {y} Ψ = e} (-(1 / 2)) :=
  gsE_one_singleton y ▸ isGLB_energy {y} 1

end Elementary

/-! ## 3. The size of the violation -/

/-- The ground state energy does not change when the set of protons is translated. -/
theorem gsE_map_add (N : ℕ) (T : Finset E3) (v : E3) :
    gsE N (T.map (addRightEmbedding v)) = gsE N T := by
  have h : ∀ x : Pos N, coulomb (ofFinset (T.map (addRightEmbedding v))) N x
      = coulomb ((ofFinset T).translate v) N x := fun x => by
    have h1 : ∀ (j : Fin N) (a : E3), x j - (a + v) = x j - v - a := fun j a => by abel
    rw [coulomb_translate, coulomb_ofFinset, coulomb_ofFinset]
    simp only [coulOn, nucRep, Finset.sum_map, Finset.sum_filter, addRightEmbedding_apply, h1,
      add_sub_add_right_eq_sub, Pi.sub_apply, sub_sub_sub_cancel_right, ne_eq, add_left_inj]
  rw [gsE, gsE, ← groundEnergy_translate _ _ _ (ofFinset T) v]
  simp only [groundEnergy, energySet, energy, H1State.potential, h]

/-- The size of the violation for sets of protons: `A` and `B` are disjoint, `A` has at least two
points, and `E_A(|A| - 1) + E_B(|B| + 1) ≤ E_A(|A|) + E_B(|B|) - (1/10 - ε)`. -/
theorem exists_gap_finset {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Finset E3, Disjoint A B ∧ 2 ≤ A.card ∧ 1 ≤ B.card ∧
      gsE (A.card - 1) A + gsE (B.card + 1) B + (1 / 10 - ε)
        ≤ gsE A.card A + gsE B.card B := by
  have hδ : 0 < min ε (1 / 10) / 2 := by positivity
  have h1 : min ε (1 / 10) ≤ ε := min_le_left _ _
  have h2 : min ε (1 / 10) ≤ 1 / 10 := min_le_right _ _
  obtain ⟨S, hS, N, hN, hA⟩ := S5_FragmentA_holds C11_PolarUnit_holds _ hδ
  obtain ⟨T, hT, hB⟩ := S7_FragmentB_holds C11_PolarUnit_holds _ hδ
  -- a single proton would have the ionisation energy `1/2`, which is too large
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    obtain rfl : N = 0 := by omega
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hN.symm
    rw [Finset.card_singleton, gsE_one_singleton, gsE_zero_singleton] at hA
    linarith
  -- translate `T` away from `S`
  have : Infinite E3 := Module.Free.infinite ℝ E3
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ((S ×ˢ T).image fun p => p.1 - p.2)
  refine ⟨S, T.map (addRightEmbedding v), ?_, hS2, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy'
    exact hv (Finset.mem_image.2 ⟨(_, z), Finset.mem_product.2 ⟨hy, hz⟩, by simp⟩)
  · rw [Finset.card_map]
    exact Finset.card_pos.2 hT
  · rw [Finset.card_map, gsE_map_add, gsE_map_add, show S.card - 1 = N by omega]
    linarith

/-- **The size of the violation.** For every `ε > 0` there are two finite sets of protons `A`, `B`
(all charges are `1`, all positions are different, also between `A` and `B`; `A` has at least two
protons and `B` at least one) such that moving one electron from the neutral fragment `A` to the
neutral fragment `B` lowers the sum of the two ground state energies by at least `1/10 - ε`
hartree:

`E_{|A|-1}(A) + E_{|B|+1}(B) ≤ E_{|A|}(A) + E_{|B|}(B) - (1/10 - ε)`.

The energies are those of `D69N/Statement.lean` in hartree units, `H_N = -½ ∑_j Δ_j + I_N`.

Scope: rigid fragments with fixed nuclei, non-relativistic. The sets are large and their geometry is
chosen by hand. The theorem says nothing about two atoms and nothing about relaxed molecules. -/
theorem exists_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ A B : Molecule, A.Valid ∧ B.Valid ∧ (∀ a b, A.pos a ≠ B.pos b) ∧
      (∀ m, A.charge m = 1) ∧ (∀ m, B.charge m = 1) ∧ 2 ≤ A.M ∧ 1 ≤ B.M ∧
      ∃ N₁ N₂ : ℕ, N₁ + 1 = A.totalCharge ∧ N₂ = B.totalCharge + 1 ∧
        E_hartree N₁ A + E_hartree N₂ B
          ≤ E_hartree A.totalCharge A + E_hartree B.totalCharge B - (1 / 10 - ε) := by
  obtain ⟨A, B, hd, hA, hB, h⟩ := exists_gap_finset hε
  refine ⟨ofFinset A, ofFinset B, ofFinset_valid A, ofFinset_valid B, fun a b hab => ?_,
    fun _ => rfl, fun _ => rfl, hA, hB, A.card - 1, B.card + 1, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.1 hd (A.equivFin.symm a).2 ?_
    have hab' : (A.equivFin.symm a : E3) = B.equivFin.symm b := hab
    rw [hab']
    exact (B.equivFin.symm b).2
  · rw [ofFinset_totalCharge]
    omega
  · rw [ofFinset_totalCharge]
  · rw [ofFinset_totalCharge, ofFinset_totalCharge]
    simp only [E_hartree]
    linarith

/-! ## 4. The elementary form -/

/-- For every `ε > 0` there are disjoint finite sets of protons `A`, `B` and one normalised state of
each ion whose energies add up to at least `1/10 - ε` hartree less than the sum of the two ground
state energies of the neutral fragments. -/
theorem exists_states_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Finset Elementary.R3, Disjoint A B ∧ 2 ≤ A.card ∧ 1 ≤ B.card ∧
      ∃ (Φ₁ : Elementary.Wave (A.card - 1)) (Φ₂ : Elementary.Wave (B.card + 1)),
        Elementary.IsState Φ₁ ∧ Elementary.IsState Φ₂ ∧
        Elementary.energy A Φ₁ + Elementary.energy B Φ₂ + (1 / 10 - ε)
          ≤ E_hartree A.card (ofFinset A) + E_hartree B.card (ofFinset B) := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨A, B, hd, hA, hB, h⟩ := exists_gap_finset hε3
  obtain ⟨_, ⟨Φ₁, h₁, rfl⟩, -, l₁⟩ :=
    (Elementary.isGLB_energy A (A.card - 1)).exists_between (lt_add_of_pos_right _ hε3)
  obtain ⟨_, ⟨Φ₂, h₂, rfl⟩, -, l₂⟩ :=
    (Elementary.isGLB_energy B (B.card + 1)).exists_between (lt_add_of_pos_right _ hε3)
  refine ⟨A, B, hd, hA, hB, Φ₁, Φ₂, h₁, h₂, ?_⟩
  simp only [E_hartree] at l₁ l₂ ⊢
  linarith

/-- **The counterexample without infimum, operator or spectrum.** There are two disjoint finite sets
of protons `A`, `B ⊂ ℝ³`, `|A| ≥ 2`, `|B| ≥ 1`, and two normalised states, `Φ₁` of `|A| - 1`
electrons in the field of `A` and `Φ₂` of `|B| + 1` electrons in the field of `B`, such that for all
normalised states `Ψ₁` of `|A|` electrons in the field of `A` and `Ψ₂` of `|B|` electrons in the
field of `B`

`energy_A(Φ₁) + energy_B(Φ₂) + 0.07 ≤ energy_A(Ψ₁) + energy_B(Ψ₂)`.

In words: the two ions, in these two states, are together at least 0.07 hartree (about 1.9 eV) lower
than the two neutral fragments in any states. The energies are in hartree units and include the
repulsion of the protons within each fragment. The definitions (`Elementary.IsState`,
`Elementary.coulomb`, `Elementary.energy`) are at the beginning of this file. States are smooth
functions with compact support; for `Ψ₁`, `Ψ₂` in the form domain `H¹` see `elementary_H1`.

Scope: rigid fragments with fixed nuclei (the protons do not move and have no kinetic energy),
non-relativistic. The theorem says nothing about two atoms and nothing about relaxed molecules. -/
theorem elementary :
    ∃ A B : Finset Elementary.R3, Disjoint A B ∧ 2 ≤ A.card ∧ 1 ≤ B.card ∧
      ∃ (Φ₁ : Elementary.Wave (A.card - 1)) (Φ₂ : Elementary.Wave (B.card + 1)),
        Elementary.IsState Φ₁ ∧ Elementary.IsState Φ₂ ∧
        ∀ (Ψ₁ : Elementary.Wave A.card) (Ψ₂ : Elementary.Wave B.card),
          Elementary.IsState Ψ₁ → Elementary.IsState Ψ₂ →
            Elementary.energy A Φ₁ + Elementary.energy B Φ₂ + 7 / 100
              ≤ Elementary.energy A Ψ₁ + Elementary.energy B Ψ₂ := by
  obtain ⟨A, B, hd, hA, hB, Φ₁, Φ₂, h₁, h₂, h⟩ :=
    exists_states_gap (show (0 : ℝ) < 3 / 100 by norm_num)
  refine ⟨A, B, hd, hA, hB, Φ₁, Φ₂, h₁, h₂, fun Ψ₁ Ψ₂ g₁ g₂ => ?_⟩
  have l₁ := (Elementary.isGLB_energy A A.card).1 ⟨Ψ₁, g₁, rfl⟩
  have l₂ := (Elementary.isGLB_energy B B.card).1 ⟨Ψ₂, g₂, rfl⟩
  linarith

/-- `elementary` with the largest class of states for the neutral fragments: `Ψ₁` and `Ψ₂` are any
normalised elements of the form domain, that is, antisymmetric functions in `H¹` with weak
derivatives, as in `D69N/Statement.lean`. The two states of the ions are again smooth functions with
compact support. The scope is that of `elementary`. -/
theorem elementary_H1 :
    ∃ A B : Finset Elementary.R3, Disjoint A B ∧ 2 ≤ A.card ∧ 1 ≤ B.card ∧
      ∃ (Φ₁ : Elementary.Wave (A.card - 1)) (Φ₂ : Elementary.Wave (B.card + 1)),
        Elementary.IsState Φ₁ ∧ Elementary.IsState Φ₂ ∧
        ∀ (Ψ₁ : H1State A.card) (Ψ₂ : H1State B.card), Ψ₁.normSq = 1 → Ψ₂.normSq = 1 →
          Elementary.energy A Φ₁ + Elementary.energy B Φ₂ + 7 / 100
            ≤ energy (1 / 2) 1 (ofFinset A) Ψ₁ + energy (1 / 2) 1 (ofFinset B) Ψ₂ := by
  obtain ⟨A, B, hd, hA, hB, Φ₁, Φ₂, h₁, h₂, h⟩ :=
    exists_states_gap (show (0 : ℝ) < 3 / 100 by norm_num)
  refine ⟨A, B, hd, hA, hB, Φ₁, Φ₂, h₁, h₂, fun Ψ₁ Ψ₂ g₁ g₂ => ?_⟩
  have l₁ := groundEnergy_le_energy (S2_holds _ 1 one_half_pos zero_le_one _ (ofFinset A)) Ψ₁ g₁
  have l₂ := groundEnergy_le_energy (S2_holds _ 1 one_half_pos zero_le_one _ (ofFinset B)) Ψ₂ g₂
  simp only [E_hartree] at h
  linarith

/-! ## 5. The spectral form -/

/-- `e = min σ(H_N(Y, Z))`: the number `e` is the least real number that does not belong to the
resolvent set of the Hamiltonian `H_N(Y, Z) = κ ∑_j (-Δ_j) + g I_N(Y, Z)` of `N` electrons.

The Hamiltonian is characterised by `IsPaperHamiltonian`: it is self-adjoint on the space `L²_a` of
antisymmetric functions, acts on antisymmetric `C_c^∞` functions by the differential expression, and
has its domain in `H¹`. For `κ > 0` and `g ≥ 0` exactly one operator has these properties
(`existsUnique_paperHamiltonian`), and its spectrum is real (`compl_resolventSet_eq`). For
`κ = g = 1` and nuclei at different points it is the Hamiltonian (1) of arXiv:1809.06110
(`StatedByPapers.isMinSpectrum_iff` makes this precise), and `e` is the energy `E_N(Y, Z)` defined
there (boxed display after (2)). -/
def IsMinSpectrum (κ g : ℝ) (N : ℕ) (mol : Molecule) (e : ℝ) : Prop :=
  ∃ H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N, IsPaperHamiltonian κ g N mol H ∧
    IsLeast {t : ℝ | (t : ℂ) ∉ H.resolventSet} e

/-- The spectrum has a least point, and it is the ground state energy of `D69N/Statement.lean`. -/
theorem isMinSpectrum_iff {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (N : ℕ) (mol : Molecule) (e : ℝ) :
    IsMinSpectrum κ g N mol e ↔ e = groundEnergy κ g N mol := by
  constructor
  · rintro ⟨H, hH, he⟩
    exact he.unique (hH.isLeast_spectrum hκ hg)
  · rintro rfl
    obtain ⟨H, hH⟩ := exists_paperHamiltonian hκ hg N mol
    exact ⟨H, hH, hH.isLeast_spectrum hκ hg⟩

/-- If an operator `H` has all the properties that the papers state, the domain `H²_a` included,
then `IsMinSpectrum` refers to the spectrum of `H`. (That such an operator exists is asserted in
the papers and not proved in this project; the theorems below do not need it.) -/
theorem StatedByPapers.isMinSpectrum_iff {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {N : ℕ}
    {mol : Molecule} {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : StatedByPapers κ g N mol H)
    (e : ℝ) : IsMinSpectrum κ g N mol e ↔ IsLeast {t : ℝ | (t : ℂ) ∉ H.resolventSet} e := by
  refine ⟨?_, fun he => ⟨H, h.isPaperHamiltonian, he⟩⟩
  rintro ⟨H', hH', he⟩
  rwa [hH'.unique hκ hg h.isPaperHamiltonian] at he

/-- The conjecture with `E_N = min σ(H_N)`: for all admissible systems of nuclei `A`, `B` with at
least one nucleus each and all `N₁ + N₂ = |Z_A| + |Z_B|` with `N₁ ≠ |Z_A|`, the least points `a`,
`b`, `e₁`, `e₂` of the spectra of `H_{|Z_A|}(A)`, `H_{|Z_B|}(B)`, `H_{N₁}(A)`, `H_{N₂}(B)` satisfy
`a + b < e₁ + e₂`. This is the wording of arXiv:1809.06110, p. 5 ("attained only in the neutral
case"). -/
def SpectralConjecture (κ g : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → 0 < A.M → 0 < B.M → ∀ N₁ N₂ : ℕ,
    N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge → ∀ a b e₁ e₂ : ℝ,
      IsMinSpectrum κ g A.totalCharge A a → IsMinSpectrum κ g B.totalCharge B b →
      IsMinSpectrum κ g N₁ A e₁ → IsMinSpectrum κ g N₂ B e₂ → a + b < e₁ + e₂

/-- The same for the wording of arXiv:1809.06110, p. 10 ("attained in the neutral case", without
"only"): `a + b ≤ e₁ + e₂` for all `N₁ + N₂ = |Z_A| + |Z_B|`. -/
def SpectralConjectureWeak (κ g : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → 0 < A.M → 0 < B.M → ∀ N₁ N₂ : ℕ,
    N₁ + N₂ = A.totalCharge + B.totalCharge → ∀ a b e₁ e₂ : ℝ,
      IsMinSpectrum κ g A.totalCharge A a → IsMinSpectrum κ g B.totalCharge B b →
      IsMinSpectrum κ g N₁ A e₁ → IsMinSpectrum κ g N₂ B e₂ → a + b ≤ e₁ + e₂

/-- The spectral form of the conjecture is equivalent to the form in `D69N/Statement.lean`. -/
theorem spectralConjecture_iff {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) :
    SpectralConjecture κ g ↔ NeutralityConjecture κ g := by
  simp only [SpectralConjecture, NeutralityConjecture, isMinSpectrum_iff hκ hg]
  refine ⟨fun h A B hA hB hA0 hB0 N₁ N₂ hN hne =>
    h A B hA hB hA0 hB0 N₁ N₂ hN hne _ _ _ _ rfl rfl rfl rfl, ?_⟩
  rintro h A B hA hB hA0 hB0 N₁ N₂ hN hne _ _ _ _ rfl rfl rfl rfl
  exact h A B hA hB hA0 hB0 N₁ N₂ hN hne

/-- The same for the weak wording. -/
theorem spectralConjectureWeak_iff {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) :
    SpectralConjectureWeak κ g ↔ NeutralityConjectureWeak κ g := by
  simp only [SpectralConjectureWeak, NeutralityConjectureWeak, isMinSpectrum_iff hκ hg]
  refine ⟨fun h A B hA hB hA0 hB0 N₁ N₂ hN =>
    h A B hA hB hA0 hB0 N₁ N₂ hN _ _ _ _ rfl rfl rfl rfl, ?_⟩
  rintro h A B hA hB hA0 hB0 N₁ N₂ hN _ _ _ _ rfl rfl rfl rfl
  exact h A B hA hB hA0 hB0 N₁ N₂ hN

/-- **The spectral form of the headline.** The conjecture recalled in arXiv:1809.06110 is false, in
the wording of p. 5 and in the weaker wording of p. 10, when `E_N(Y, Z)` is, as defined there, the
least point of the spectrum of the Hamiltonian
`H_N(Y, Z) = ∑_j (-Δ_j) - ∑_{j,m} z_m/|x_j - y_m| + ∑_{j<k} 1/|x_j - x_k|
  + ∑_{l<m} z_l z_m/|y_l - y_m|`

on antisymmetric functions of positions and spins.

Scope: rigid fragments with fixed nuclei, non-relativistic. The theorem says nothing about two atoms
and nothing about relaxed molecules. -/
theorem headline_spectral : ¬ SpectralConjecture 1 1 ∧ ¬ SpectralConjectureWeak 1 1 := by
  rw [spectralConjecture_iff one_pos zero_le_one, spectralConjectureWeak_iff one_pos zero_le_one]
  exact ⟨headlineAllReadings.1.1, headlineAllReadings.2.1⟩

/-- The same for the non-relativistic Hamiltonian `-½ ∑_j Δ_j + α I_N` of arXiv:2212.11938 (case
(NR)), for every value `α > 0` of the coupling constant. The scope is that of
`headline_spectral`. -/
theorem headline_spectral_AOZ (α : ℝ) (hα : 0 < α) :
    ¬ SpectralConjecture (1 / 2) α ∧ ¬ SpectralConjectureWeak (1 / 2) α := by
  rw [spectralConjecture_iff one_half_pos hα.le, spectralConjectureWeak_iff one_half_pos hα.le]
  exact ⟨headlineAllReadings.1.2 α hα, (headlineAllReadings.2.2 α hα).1⟩

/-! ## 6. Two hydrogen atoms -/

/-- A system of nuclei with exactly one nucleus, of charge `1`, is a single proton. -/
theorem Molecule.eq_atom_one {A : Molecule} (hM : A.M = 1) (hc : ∀ m, A.charge m = 1) :
    ∃ y : E3, A = Molecule.atom y 1 := by
  obtain ⟨M, p, c⟩ := A
  obtain rfl : M = 1 := hM
  refine ⟨p 0, ?_⟩
  simp only [Molecule.atom, Molecule.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun i => by rw [Subsingleton.elim i 0], funext hc⟩

/-- The energies of a single proton do not depend on its position. -/
theorem groundEnergy_proton (N : ℕ) (y : E3) :
    groundEnergy (1 / 2) 1 N (Molecule.atom y 1) = gsE N {0} := by
  have h : (Molecule.atom 0 1).translate y = Molecule.atom y 1 := by
    simp [Molecule.translate, Molecule.atom]
  rw [gsE, ofFinset_singleton, ← h, groundEnergy_translate]

/-- **For two hydrogen atoms the conjecture is true in this formalisation.** This is
`NeutralityConjecture κ g` of `D69N/Statement.lean`, restricted to fragments `A` and `B` that are
single protons, for all `κ, g > 0`, in particular in the units of both papers: every distribution of
the two electrons other than one on each proton has a strictly larger energy,

`E_1(A) + E_1(B) < E_{N₁}(A) + E_{N₂}(B)`  for `N₁ + N₂ = 2`, `N₁ ≠ 1`.

So the headline is not the consequence of a slip in the definitions that would make the conjecture
false for every pair of fragments. In hartree units the proof is `E_0 = 0`, `E_1 = -1/2`,
`E_2 ≥ -5/8`, hence `E_1 + E_1 = -1 < -5/8 ≤ E_0 + E_2`.

That two hydrogen atoms satisfy the conjecture is known. The theorem says nothing about atoms with
other nuclear charges. -/
theorem hydrogen_pair {κ g : ℝ} (hκ : 0 < κ) (hg : 0 < g) (A B : Molecule)
    (hA : A.M = 1) (hB : B.M = 1) (hA' : ∀ m, A.charge m = 1) (hB' : ∀ m, B.charge m = 1)
    (N₁ N₂ : ℕ) (hN : N₁ + N₂ = A.totalCharge + B.totalCharge) (hne : N₁ ≠ A.totalCharge) :
    groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B
      < groundEnergy κ g N₁ A + groundEnergy κ g N₂ B := by
  obtain ⟨y, rfl⟩ := Molecule.eq_atom_one hA hA'
  obtain ⟨z, rfl⟩ := Molecule.eq_atom_one hB hB'
  rw [Molecule.totalCharge_atom, Molecule.totalCharge_atom] at hN
  rw [Molecule.totalCharge_atom] at hne
  have hs : ∀ (c : ℝ) (y : E3), (Molecule.atom y 1).scale c = Molecule.atom (c • y) 1 :=
    fun _ _ => rfl
  have h2 := H8_AllCounts_holds 2 one_le_two
  simp only [Molecule.totalCharge_atom, S6_holds κ g hκ hg, hs, groundEnergy_proton,
    ← mul_add]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hc : (N₁ = 0 ∧ N₂ = 2) ∨ (N₁ = 2 ∧ N₂ = 0) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [gsE_one_singleton, gsE_zero_singleton] <;>
    norm_num at h2 ⊢ <;> linarith

end D69N
