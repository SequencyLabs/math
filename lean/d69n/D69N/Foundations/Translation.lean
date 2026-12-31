/-
D69N formalization: translation invariance of the ground state energy, and the equivalence of the
conjecture with its restriction to fragments without common nuclear positions.
Everything in this file is proved; nothing here is used by `D69N/Statement.lean`.
-/
module

public import D69N.StatementTargets
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Translation invariance, and fragments without common points

AOZ take the two fragments `(Y₁,Z₁)`, `(Y₂,Z₂)` from one molecule, so all nuclei of both are
pairwise distinct; AL §1.2, p. 9, place `0` in both.  The conjecture `Prop`s of
`D69N/Statement.lean` quantify over all pairs of valid systems of nuclei and impose neither.  This
file proves that the first condition makes no difference.

## The translated state

For `v ∈ ℝ³` and a state `Φ` of the form domain, `H1State.translate v Φ` is the state

`(τ_v Φ)(s, x) = Φ(s, x − v)`,  `(x − v)_j = x_j − v`,

with weak gradient `(∂_{j,a} Φ)(s, x − v)`.  In Lean the vector `(v,…,v)` of `(ℝ³)^N` is written
`fun _ => v`.  Then

* `H1State.normSq_translate`, `H1State.kinetic_translate` : `‖τ_v Φ‖² = ‖Φ‖²`,
  `T(τ_v Φ) = T(Φ)`;
* `H1State.potential_translate` : `V_{Y+v,Z}(τ_v Φ) = V_{Y,Z}(Φ)`, where `Y + v` is
  `mol.translate v` (`coulomb_translate`: `I_N(Y+v,Z)(x) = I_N(Y,Z)(x − v)`);
* `energySet_translate`, `groundEnergy_translate` : `E_N(Y+v,Z) = E_N(Y,Z)`.

## Disjoint fragments

* `exists_translate_disjoint` : two systems of nuclei have no common position after a suitable
  translation of the second one.
* `forall_valid_iff_forall_valid_disjoint` : a property of pairs of systems of nuclei that is
  invariant under translations of the second one holds for all pairs of valid systems if and only
  if it holds for those without a common position.
* `neutralityConjecture_iff_disjoint`, `neutralityConjectureWeak_iff_disjoint`,
  `aozNeutrConjectureStd_iff_disjoint` : each conjecture of `D69N/Statement.lean` is equivalent to
  its restriction to pairs of fragments without a common nuclear position.

No hypothesis on `κ`, `g`, the molecule or `N` is needed, and no integrability has to be checked:
`integral_sub_right_eq_self` holds for every function, and the two energy sets are equal, so the
junk values of `sInf` occur on both sides or on neither.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## Translation of systems of nuclei -/

/-- The system of nuclei translated by `v`. -/
def Molecule.translate (v : E3) (mol : Molecule) : Molecule :=
  ⟨mol.M, fun m => mol.pos m + v, mol.charge⟩

/-- Translation preserves validity. -/
theorem Molecule.translate_valid (v : E3) {mol : Molecule} (h : mol.Valid) :
    (mol.translate v).Valid :=
  ⟨fun _ _ hab => h.1 (add_left_injective v hab), h.2⟩

/-- Translation does not change the total charge. -/
theorem Molecule.totalCharge_translate (v : E3) (mol : Molecule) :
    (mol.translate v).totalCharge = mol.totalCharge := rfl

/-- Translating twice. -/
theorem Molecule.translate_translate (v w : E3) (mol : Molecule) :
    (mol.translate v).translate w = mol.translate (v + w) := by
  simp [Molecule.translate, add_assoc]

/-- Translation by `0`. -/
theorem Molecule.translate_zero (mol : Molecule) : mol.translate 0 = mol := by
  simp [Molecule.translate]

/-! ## The Coulomb potential under translation -/

/-- The nuclear repulsion is translation invariant:
`Σ_{l<m} z_l z_m / |(y_l + v) − (y_m + v)| = Σ_{l<m} z_l z_m / |y_l − y_m|`. -/
theorem nuclearRepulsion_translate (v : E3) (mol : Molecule) :
    nuclearRepulsion (mol.translate v) = nuclearRepulsion mol := by
  change ∑ l : Fin mol.M, ∑ m : Fin mol.M with l < m,
      ((mol.charge l : ℝ) * (mol.charge m : ℝ)) / ‖mol.pos l + v - (mol.pos m + v)‖ = _
  simp only [add_sub_add_right_eq_sub, nuclearRepulsion]

/-- The Coulomb potential under a simultaneous translation of the electrons and of the nuclei:
`I_N(Y + v, Z)(x) = I_N(Y, Z)(x − v)`.  This holds at every `x`, including the configurations
where a denominator vanishes, and for every system of nuclei. -/
theorem coulomb_translate (v : E3) (mol : Molecule) (N : ℕ) (x : Pos N) :
    coulomb (mol.translate v) N x = coulomb mol N (x - fun _ => v) := by
  change -(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - (mol.pos m + v)‖)
      + (∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖x j - x k‖)
      + nuclearRepulsion (mol.translate v)
    = -(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - v - mol.pos m‖)
      + (∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖x j - v - (x k - v)‖)
      + nuclearRepulsion mol
  simp only [nuclearRepulsion_translate, sub_sub_sub_cancel_right, sub_add_eq_sub_sub_swap]

/-! ## Test functions and weak derivatives under translation -/

/-- Test functions are stable under translation: if `φ` is a test function, then so is
`x ↦ φ(x + w)`. -/
theorem IsTestFunction.comp_add_right {N : ℕ} {φ : Pos N → ℂ} (hφ : IsTestFunction φ)
    (w : Pos N) : IsTestFunction (fun x => φ (x + w)) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.comp_homeomorph (Homeomorph.addRight w)⟩

/-- Partial derivatives commute with translations: `∂_{j,a} (φ(· + w)) (x) = (∂_{j,a} φ)(x + w)`.
No differentiability is assumed. -/
theorem partialDeriv_comp_add_right {N : ℕ} (φ : Pos N → ℂ) (w : Pos N) (j : Fin N) (a : Fin 3)
    (x : Pos N) :
    partialDeriv (fun x => φ (x + w)) j a x = partialDeriv φ j a (x + w) := by
  simp only [partialDeriv, fderiv_comp_add_right]

/-- Weak derivatives commute with translations: if `g = ∂f/∂x_{j,a}` weakly, then
`g(· − w) = ∂(f(· − w))/∂x_{j,a}` weakly, for every `w ∈ (ℝ³)^N`.  The proof changes variables
`y = x − w` in both integrals of the definition, applied to the test function `φ(· + w)`. -/
theorem HasWeakPartial.comp_sub_right {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h : HasWeakPartial f g j a) (w : Pos N) :
    HasWeakPartial (fun x => f (x - w)) (fun x => g (x - w)) j a := by
  intro φ hφ
  have key := h _ (hφ.comp_add_right w)
  simp only [partialDeriv_comp_add_right] at key
  have e1 := integral_sub_right_eq_self (μ := (volume : Measure (Pos N)))
    (fun y => f y * partialDeriv φ j a (y + w)) w
  have e2 := integral_sub_right_eq_self (μ := (volume : Measure (Pos N)))
    (fun y => g y * φ (y + w)) w
  simp only [sub_add_cancel] at e1 e2
  rw [e1, e2, key]

/-! ## The translated state -/

/-- The translated state `(τ_v Φ)(s, x) = Φ(s, x − v)`, `(x − v)_j = x_j − v`.

Its weak gradient is `(∂_{j,a} Φ)(s, x − v)`.  Antisymmetry is preserved because the same `v` is
subtracted from every electron.  The field `coulomb_integrable` at the centre `y` follows from
that of `Φ` at the centre `y − v`. -/
def H1State.translate {N : ℕ} (v : E3) (Φ : H1State N) : H1State N where
  ψ := fun s x => Φ.ψ s (x - fun _ => v)
  grad := fun j a s x => Φ.grad j a s (x - fun _ => v)
  ψ_memLp := fun s =>
    (Φ.ψ_memLp s).comp_measurePreserving (measurePreserving_sub_right volume fun _ => v)
  grad_memLp := fun j a s =>
    (Φ.grad_memLp j a s).comp_measurePreserving (measurePreserving_sub_right volume fun _ => v)
  weak := fun j a s => (Φ.weak j a s).comp_sub_right fun _ => v
  antisymm := fun π s x => by
    have e : (x ∘ π - fun _ => v) = (x - fun _ => v) ∘ π := funext fun _ => rfl
    rw [e, Φ.antisymm]
  coulomb_integrable := fun s => by
    refine ⟨fun j y => ?_, fun j k hjk => ?_⟩
    · have h := ((Φ.coulomb_integrable s).1 j (y - v)).comp_sub_right fun _ => v
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h
    · have h := ((Φ.coulomb_integrable s).2 j k hjk).comp_sub_right fun _ => v
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h

/-- The wavefunction of the translated state: `(τ_v Φ)(s, x) = Φ(s, x − v)`. -/
theorem H1State.translate_ψ {N : ℕ} (v : E3) (Φ : H1State N) (s : Spin N) (x : Pos N) :
    (Φ.translate v).ψ s x = Φ.ψ s (x - fun _ => v) :=
  rfl

/-- The weak gradient of the translated state: `(∂_{j,a} τ_v Φ)(s, x) = (∂_{j,a} Φ)(s, x − v)`. -/
theorem H1State.translate_grad {N : ℕ} (v : E3) (Φ : H1State N) (j : Fin N) (a : Fin 3)
    (s : Spin N) (x : Pos N) :
    (Φ.translate v).grad j a s x = Φ.grad j a s (x - fun _ => v) :=
  rfl

/-- Translation is unitary: `‖τ_v Φ‖² = ‖Φ‖²`. -/
theorem H1State.normSq_translate {N : ℕ} (v : E3) (Φ : H1State N) :
    (Φ.translate v).normSq = Φ.normSq :=
  Finset.sum_congr rfl fun s _ =>
    integral_sub_right_eq_self (fun y => ‖Φ.ψ s y‖ ^ 2) fun _ => v

/-- The kinetic energy is translation invariant: `T(τ_v Φ) = T(Φ)`. -/
theorem H1State.kinetic_translate {N : ℕ} (v : E3) (Φ : H1State N) :
    (Φ.translate v).kinetic = Φ.kinetic :=
  Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    integral_sub_right_eq_self (fun y => ‖Φ.grad j a s y‖ ^ 2) fun _ => v

/-- The potential energy under a simultaneous translation of the state and of the nuclei:
`⟨τ_v Φ, I_N(Y + v, Z) τ_v Φ⟩ = ⟨Φ, I_N(Y, Z) Φ⟩`. -/
theorem H1State.potential_translate {N : ℕ} (v : E3) (mol : Molecule) (Φ : H1State N) :
    (Φ.translate v).potential (mol.translate v) = Φ.potential mol := by
  simp only [H1State.potential, H1State.translate_ψ, coulomb_translate]
  exact Finset.sum_congr rfl fun s _ =>
    integral_sub_right_eq_self (fun y => coulomb mol N y * ‖Φ.ψ s y‖ ^ 2) fun _ => v

/-- The energy under a simultaneous translation of the state and of the nuclei, for all real
`κ`, `g`: `⟨τ_v Φ, H_N(Y + v, Z) τ_v Φ⟩ = ⟨Φ, H_N(Y, Z) Φ⟩`. -/
theorem energy_translate {N : ℕ} (κ g : ℝ) (v : E3) (mol : Molecule) (Φ : H1State N) :
    energy κ g (mol.translate v) (Φ.translate v) = energy κ g mol Φ := by
  rw [energy, H1State.kinetic_translate, H1State.potential_translate, energy]

/-! ## Translation invariance of the ground state energy -/

/-- The energies of the normalized states do not change when the nuclei are translated. -/
theorem energySet_translate (κ g : ℝ) (N : ℕ) (mol : Molecule) (v : E3) :
    energySet κ g N (mol.translate v) = energySet κ g N mol := by
  have hsub : ∀ (mol : Molecule) (v : E3),
      energySet κ g N mol ⊆ energySet κ g N (mol.translate v) := by
    rintro mol v _ ⟨Φ, hΦ, rfl⟩
    exact ⟨Φ.translate v, by rw [H1State.normSq_translate, hΦ], energy_translate κ g v mol Φ⟩
  refine Set.Subset.antisymm ?_ (hsub mol v)
  have h := hsub (mol.translate v) (-v)
  rwa [Molecule.translate_translate, add_neg_cancel, Molecule.translate_zero] at h

/-- **Translation invariance.**  For all real `κ`, `g`, every electron number `N`, every system of
nuclei `(Y, Z)` and every `v ∈ ℝ³`,  `E_N(Y + v, Z) = E_N(Y, Z)`. -/
theorem groundEnergy_translate (κ g : ℝ) (N : ℕ) (mol : Molecule) (v : E3) :
    groundEnergy κ g N (mol.translate v) = groundEnergy κ g N mol := by
  rw [groundEnergy, energySet_translate, groundEnergy]

/-! ## Systems without common nuclear positions -/

/-- The two systems have no nuclear position in common. -/
def Molecule.Disjoint (A B : Molecule) : Prop := ∀ a b, A.pos a ≠ B.pos b

/-- Two systems of nuclei have no position in common after a suitable translation of the second
one: `y_a = y'_b + v` holds for some `a`, `b` only if `v` is one of the finitely many vectors
`y_a − y'_b`. -/
theorem exists_translate_disjoint (A B : Molecule) : ∃ v : E3, A.Disjoint (B.translate v) := by
  have : Infinite E3 := Module.Free.infinite ℝ E3
  obtain ⟨v, hv⟩ := (Set.finite_range
    fun p : Fin A.M × Fin B.M => A.pos p.1 - B.pos p.2).infinite_compl.nonempty
  exact ⟨v, fun a b h => hv ⟨(a, b), sub_eq_of_eq_add' h⟩⟩

/-- Let `P(A, B)` be a property of pairs of systems of nuclei which holds for `(A, B)` whenever it
holds for `(A, B + v)` for some `v ∈ ℝ³`.  Then `P` holds for all pairs of valid systems if and
only if it holds for all pairs of valid systems without a common nuclear position. -/
theorem forall_valid_iff_forall_valid_disjoint {P : Molecule → Molecule → Prop}
    (hP : ∀ (A B : Molecule) (v : E3), P A (B.translate v) → P A B) :
    (∀ A B : Molecule, A.Valid → B.Valid → P A B) ↔
      ∀ A B : Molecule, A.Valid → B.Valid → A.Disjoint B → P A B := by
  refine ⟨fun h A B hA hB _ => h A B hA hB, fun h A B hA hB => ?_⟩
  obtain ⟨v, hv⟩ := exists_translate_disjoint A B
  exact hP A B v (h A (B.translate v) hA (B.translate_valid v hB) hv)

/-! ## The conjectures for fragments of one molecule -/

/-- `NeutralityConjecture` for fragments of one molecule: all nuclei pairwise distinct. -/
def NeutralityConjectureDisjoint (κ g : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → A.Disjoint B → 0 < A.M → 0 < B.M → ∀ N₁ N₂ : ℕ,
    N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge →
      groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B
        < groundEnergy κ g N₁ A + groundEnergy κ g N₂ B

/-- `NeutralityConjectureWeak` for fragments of one molecule: all nuclei pairwise distinct. -/
def NeutralityConjectureWeakDisjoint (κ g : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → A.Disjoint B → 0 < A.M → 0 < B.M → ∀ N₁ N₂ : ℕ,
    N₁ + N₂ = A.totalCharge + B.totalCharge →
      groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B
        ≤ groundEnergy κ g N₁ A + groundEnergy κ g N₂ B

/-- `AOZNeutrConjectureStd` for fragments of one molecule: all nuclei pairwise distinct. -/
def AOZNeutrConjectureStdDisjoint (α : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → A.Disjoint B → 0 < A.M → 0 < B.M →
    (∀ m, (A.charge m : ℝ) < 2 / (Real.pi * α)) → (∀ m, (B.charge m : ℝ) < 2 / (Real.pi * α)) →
    ∀ N₁ N₂ : ℕ, N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge →
      groundEnergy (1 / 2) α A.totalCharge A + groundEnergy (1 / 2) α B.totalCharge B
        < groundEnergy (1 / 2) α N₁ A + groundEnergy (1 / 2) α N₂ B

/-- The neutrality conjecture for all pairs of valid systems of nuclei is equivalent to the
conjecture for the pairs of fragments of one molecule, i.e. without a common nuclear position. -/
theorem neutralityConjecture_iff_disjoint (κ g : ℝ) :
    NeutralityConjecture κ g ↔ NeutralityConjectureDisjoint κ g :=
  forall_valid_iff_forall_valid_disjoint fun A B v h hA hB N₁ N₂ => by
    simpa only [Molecule.totalCharge_translate, groundEnergy_translate] using h hA hB N₁ N₂

/-- The weak form of the neutrality conjecture (AL p. 10) for all pairs of valid systems of nuclei
is equivalent to the same for the pairs of fragments of one molecule, i.e. without a common
nuclear position. -/
theorem neutralityConjectureWeak_iff_disjoint (κ g : ℝ) :
    NeutralityConjectureWeak κ g ↔ NeutralityConjectureWeakDisjoint κ g :=
  forall_valid_iff_forall_valid_disjoint fun A B v h hA hB N₁ N₂ => by
    simpa only [Molecule.totalCharge_translate, groundEnergy_translate] using h hA hB N₁ N₂

/-- Condition (Neutr) of AOZ under their standing assumption (1.7), for all pairs of valid systems
of nuclei, is equivalent to the same for the pairs of fragments of one molecule, i.e. without a
common nuclear position. -/
theorem aozNeutrConjectureStd_iff_disjoint (α : ℝ) :
    AOZNeutrConjectureStd α ↔ AOZNeutrConjectureStdDisjoint α :=
  forall_valid_iff_forall_valid_disjoint fun A B v h hA hB hAc hBc N₁ N₂ => by
    simpa only [Molecule.totalCharge_translate, groundEnergy_translate] using
      h hA hB hAc hBc N₁ N₂

end D69N
