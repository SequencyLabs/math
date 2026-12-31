/-
D69N formalization, Phase 0: exact statements of the sanity targets, and the reduction of the
headline to the hartree witness.  NOT part of the frozen statement.
-/
module

public import D69N.StatementSanity0

/-!
# Sanity targets and the logical route to the headline

This file is not part of the statement to be frozen.

* `S1`, `S2`, `S4`, `S5`, `S6` are the *statements* (as `Prop`s) of sanity theorems about
  `D69N/Statement.lean`.  They are proved in `D69N/Foundations/` as `S1_holds` (`Slater`),
  `S2_holds` (`BoundedBelow`), `S4_holds` (`Hydrogen`), `S5_holds` (`CoulombWeak`) and `S6_holds`
  (`Dilation`).  (`S3`, the zero-electron energy, is `groundEnergy_zero` in
  `D69N/StatementSanity0.lean`.)
* `ProtonViolation κ g` and `StrongHeadline` are a more robust form of the headline: an explicit
  strict violation by two nonempty systems of protons.  It implies `Headline`
  (`StrongHeadline.headline`), and it does not depend on how the papers' quantification over
  molecules is read: fragments without nuclei admitted (`NeutralityConjectureAllowEmpty`) or not
  (`NeutralityConjecture`), AOZ's bound (1.7) on the charges imposed (`AOZNeutrConjectureStd`,
  for `0 < α < 2/π`) or not, "attained only" versus "attained" (`NeutralityConjectureWeak`).  See
  `StrongHeadline.refutes`.
* `WitnessHartree.strongHeadline` and `WitnessHartree.headline` show that the dilation law `S6`
  is the only thing needed to pass from `WitnessHartree` to the headline.  `S6` appears there as
  an explicit hypothesis of a lemma; `D69N/Reduction.lean` discharges it with `S6_holds`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## Sanity targets (statements only) -/

/-- (S1) Non-vacuity: there is a normalized state for every electron number.  Equivalently,
`energySet κ g N mol` is nonempty for all `κ`, `g`, `N`, `mol`. -/
def S1 : Prop := ∀ N : ℕ, ∃ Φ : H1State N, Φ.normSq = 1

/-- (S2) Stability of the first kind: for `κ > 0` and `g ≥ 0` the energies of the normalized
states are bounded below, for every electron number and every system of nuclei.  Together with
`S1` this makes `groundEnergy` a genuine infimum. -/
def S2 : Prop := ∀ (κ g : ℝ), 0 < κ → 0 ≤ g → ∀ (N : ℕ) (mol : Molecule),
  BddBelow (energySet κ g N mol)

/-- (S4) The hydrogen-like atom: one electron and one nucleus of charge `z ≥ 1` have ground state
energy `−(z g)² / (4 κ)`; for `z = 1` this is `−1/4` for AL, `−α²/2` for AOZ and `−1/2` hartree. -/
def S4 : Prop := ∀ (κ g : ℝ), 0 < κ → 0 < g → ∀ (y : E3) (z : ℕ), 1 ≤ z →
  groundEnergy κ g 1 (Molecule.atom y z) = -((z * g) ^ 2 / (4 * κ))

/-- (S5) Hardy: the field `coulomb_integrable` of `H1State` follows from the square integrability
of the function and of its weak gradient (antisymmetry is not needed).  Without this theorem
`H1State` would a priori be a subclass of `H¹ ∩` antisymmetric. -/
def S5 : Prop := ∀ (N : ℕ) (ψ : Pos N → ℂ) (grad : Fin N → Fin 3 → Pos N → ℂ),
  MemLp ψ 2 volume → (∀ j a, MemLp (grad j a) 2 volume) →
  (∀ j a, HasWeakPartial ψ (grad j a) j a) →
    (∀ (j : Fin N) (y : E3), Integrable (fun x : Pos N => ‖ψ x‖ ^ 2 / ‖x j - y‖)) ∧
    (∀ j k : Fin N, j ≠ k → Integrable (fun x : Pos N => ‖ψ x‖ ^ 2 / ‖x j - x k‖))

/-- The system of nuclei with all positions multiplied by `c`. -/
def Molecule.scale (c : ℝ) (mol : Molecule) : Molecule :=
  ⟨mol.M, fun m => c • mol.pos m, mol.charge⟩

/-- (S6) Dilation: the conventions `(κ, g)` and hartree `(1/2, 1)` are related by scaling the
nuclear positions by `g / (2κ)` and the energy by `g² / (2κ)`. -/
def S6 : Prop := ∀ (κ g : ℝ), 0 < κ → 0 < g → ∀ (N : ℕ) (mol : Molecule),
  groundEnergy κ g N mol
    = g ^ 2 / (2 * κ) * groundEnergy (1 / 2) 1 N (mol.scale (g / (2 * κ)))

/-! ## Scaling of systems of nuclei -/

/-- Scaling by a nonzero factor preserves validity. -/
theorem Molecule.scale_valid {c : ℝ} (hc : c ≠ 0) {mol : Molecule} (h : mol.Valid) :
    (mol.scale c).Valid :=
  ⟨fun _ _ hab => h.1 (smul_right_injective E3 hc hab), h.2⟩

/-- Scaling does not change the total charge. -/
theorem Molecule.totalCharge_scale (c : ℝ) (mol : Molecule) :
    (mol.scale c).totalCharge = mol.totalCharge := rfl

/-- Scaling twice. -/
theorem Molecule.scale_scale (c d : ℝ) (mol : Molecule) :
    (mol.scale d).scale c = mol.scale (c * d) := by
  simp [Molecule.scale, mul_smul]

/-- Scaling by `1`. -/
theorem Molecule.scale_one (mol : Molecule) : mol.scale 1 = mol := by
  simp [Molecule.scale]

/-! ## A robust form of the headline -/

/-- A strict violation of neutrality by two nonempty systems of protons, in the convention
`(κ, g)`: some allocation `N₁ + N₂ = |A| + |B|` of the electrons has a strictly smaller sum of
fragment ground state energies than the neutral allocation. -/
def ProtonViolation (κ g : ℝ) : Prop :=
  ∃ A B : Molecule, A.Valid ∧ B.Valid ∧ 0 < A.M ∧ 0 < B.M ∧
    (∀ m, A.charge m = 1) ∧ (∀ m, B.charge m = 1) ∧
    ∃ N₁ N₂ : ℕ, N₁ + N₂ = A.totalCharge + B.totalCharge ∧
      groundEnergy κ g N₁ A + groundEnergy κ g N₂ B
        < groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B

/-- A strict violation refutes the neutrality conjecture. -/
theorem ProtonViolation.not_neutralityConjecture {κ g : ℝ} (h : ProtonViolation κ g) :
    ¬ NeutralityConjecture κ g := by
  obtain ⟨A, B, hA, hB, hAM, hBM, -, -, N₁, N₂, hN, hlt⟩ := h
  refine not_neutralityConjecture_of_le hA hB hAM hBM hN ?_ hlt.le
  rintro rfl
  have : N₂ = B.totalCharge := by omega
  subst this
  exact lt_irrefl _ hlt

/-- `WitnessHartree` is a strict violation in hartree atomic units. -/
theorem WitnessHartree.protonViolation (h : WitnessHartree) : ProtonViolation (1 / 2) 1 := by
  obtain ⟨A, B, hA, hB, hAM, hBM, hAc, hBc, N₁, N₂, h₁, h₂, hlt⟩ := h
  exact ⟨A, B, hA, hB, hAM, hBM, hAc, hBc, N₁, N₂, by omega, hlt⟩

/-- A robust form of the headline: strict violations by nonempty systems of protons, in the
convention of AL and, for every `α > 0`, in the convention of AOZ.

It refutes the following readings of the published conjecture (`StrongHeadline.refutes` below;
the first item is `StrongHeadline.headline`).

* The conjecture of `D69N/Statement.lean` (strict inequality, fragments with at least one nucleus
  each, no bound on the charges): `ALConjecture`, and `AOZNeutrConjecture α` for every `α > 0`.
* The same with fragments without nuclei admitted: `NeutralityConjectureAllowEmpty 1 1`, and
  `NeutralityConjectureAllowEmpty (1 / 2) α` for every `α > 0`.
* The weak wording of AL p. 10 (non-strict inequality, "attained in the neutral case"):
  `NeutralityConjectureWeak 1 1`, and `NeutralityConjectureWeak (1 / 2) α` for every `α > 0`.
* Condition (Neutr) of AOZ restricted by their standing assumption (1.7) on the charges:
  `AOZNeutrConjectureStd α` for every `α` with `0 < α < 2/π`; this range contains the physical
  value `α ≈ 1/137`.  The restriction `α < 2/π` cannot be removed: for `α ≥ 2/π` no nucleus of
  charge `≥ 1` satisfies (1.7) and `AOZNeutrConjectureStd α` is vacuously true
  (`aozNeutrConjectureStd_of_two_div_pi_le`).

Only the non-relativistic case of AOZ is concerned. -/
def StrongHeadline : Prop := ProtonViolation 1 1 ∧ ∀ α : ℝ, 0 < α → ProtonViolation (1 / 2) α

/-- The robust form implies the headline of `D69N/Statement.lean`. -/
theorem StrongHeadline.headline (h : StrongHeadline) : Headline :=
  ⟨h.1.not_neutralityConjecture, fun α hα => (h.2 α hα).not_neutralityConjecture⟩

/-! ## Other readings of the conjecture, all refuted by a strict violation -/

/-- The neutrality conjecture with fragments without nuclei admitted: the statement of
`NeutralityConjecture` without its two hypotheses `0 < A.M` and `0 < B.M`.  The reason for these
hypotheses is given in the docstring of `NeutralityConjecture` (AL §1.2, p. 9: "we may assume
that 0 belongs to both Y₁ and Y₂").  This is the form that `NeutralityConjecture` had before
they were added.  It quantifies over more pairs of fragments, hence it is the stronger conjecture
and has the weaker negation. -/
def NeutralityConjectureAllowEmpty (κ g : ℝ) : Prop :=
  ∀ A B : Molecule, A.Valid → B.Valid → ∀ N₁ N₂ : ℕ,
    N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge →
      groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B
        < groundEnergy κ g N₁ A + groundEnergy κ g N₂ B

/-- The conjecture with fragments without nuclei admitted implies `NeutralityConjecture`, its
restriction to fragments with at least one nucleus each. -/
theorem NeutralityConjectureAllowEmpty.neutralityConjecture {κ g : ℝ}
    (h : NeutralityConjectureAllowEmpty κ g) : NeutralityConjecture κ g :=
  fun A B hA hB _ _ => h A B hA hB

/-- The strict reading implies the weak reading. -/
theorem NeutralityConjecture.weak {κ g : ℝ} (h : NeutralityConjecture κ g) :
    NeutralityConjectureWeak κ g := by
  intro A B hA hB hAM hBM N₁ N₂ hN
  by_cases h1 : N₁ = A.totalCharge
  · subst h1
    have h2 : N₂ = B.totalCharge := by omega
    subst h2
    exact le_rfl
  · exact (h A B hA hB hAM hBM N₁ N₂ hN h1).le

/-- A strict violation by nonempty systems of protons refutes the weak reading, hence every
reading above. -/
theorem ProtonViolation.not_neutralityConjectureWeak {κ g : ℝ} (h : ProtonViolation κ g) :
    ¬ NeutralityConjectureWeak κ g := by
  intro hc
  obtain ⟨A, B, hA, hB, hAM, hBM, -, -, N₁, N₂, hN, hlt⟩ := h
  exact not_le_of_gt hlt (hc A B hA hB hAM hBM N₁ N₂ hN)

/-- A strict violation by nonempty systems of protons refutes the conjecture with fragments
without nuclei admitted. -/
theorem ProtonViolation.not_neutralityConjectureAllowEmpty {κ g : ℝ} (h : ProtonViolation κ g) :
    ¬ NeutralityConjectureAllowEmpty κ g :=
  fun hc => h.not_neutralityConjecture hc.neutralityConjecture

/-! ## AOZ's standing assumption (1.7) on the charges -/

/-- Condition (Neutr) of AOZ for all pairs of nonempty submolecules implies it for the pairs
satisfying (1.7). -/
theorem AOZNeutrConjecture.std {α : ℝ} (h : AOZNeutrConjecture α) : AOZNeutrConjectureStd α :=
  fun A B hA hB hAM hBM _ _ => h A B hA hB hAM hBM

/-- For `0 < α < 2/π` protons satisfy AOZ's assumption (1.7), `1 < 2/(πα)`.  Hence a strict
violation by nonempty systems of protons refutes Condition (Neutr) of AOZ also when it is
restricted to the submolecules satisfying (1.7). -/
theorem ProtonViolation.not_aozNeutrConjectureStd {α : ℝ} (hα : 0 < α) (hα' : α < 2 / Real.pi)
    (h : ProtonViolation (1 / 2) α) : ¬ AOZNeutrConjectureStd α := by
  intro hc
  obtain ⟨A, B, hA, hB, hAM, hBM, hAc, hBc, N₁, N₂, hN, hlt⟩ := h
  have h1 : (1 : ℝ) < 2 / (Real.pi * α) := by
    rw [lt_div_iff₀ (mul_pos Real.pi_pos hα), one_mul, mul_comm]
    exact (lt_div_iff₀ Real.pi_pos).1 hα'
  have hne : N₁ ≠ A.totalCharge := by
    rintro rfl
    have : N₂ = B.totalCharge := by omega
    subst this
    exact lt_irrefl _ hlt
  refine lt_asymm hlt (hc A B hA hB hAM hBM (fun m => ?_) (fun m => ?_) N₁ N₂ hN hne)
  · rw [hAc m, Nat.cast_one]
    exact h1
  · rw [hBc m, Nat.cast_one]
    exact h1

/-- For `α ≤ 0` no nucleus satisfies (1.7), so `AOZNeutrConjectureStd α` is vacuously true. -/
theorem aozNeutrConjectureStd_of_nonpos {α : ℝ} (hα : α ≤ 0) : AOZNeutrConjectureStd α := by
  intro A _ _ _ hAM _ hAc
  have h0 : 2 / (Real.pi * α) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos zero_le_two (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hα)
  exact absurd ((hAc ⟨0, hAM⟩).trans_le h0) (not_lt.2 (Nat.cast_nonneg _))

/-- For `α ≥ 2/π` no nucleus of charge `≥ 1` satisfies (1.7), so `AOZNeutrConjectureStd α` is
vacuously true: the hypothesis `α < 2/π` of `ProtonViolation.not_aozNeutrConjectureStd` cannot be
removed. -/
theorem aozNeutrConjectureStd_of_two_div_pi_le {α : ℝ} (hα : 2 / Real.pi ≤ α) :
    AOZNeutrConjectureStd α := by
  intro A _ hA _ hAM _ hAc
  have h1 : (1 : ℝ) ≤ A.charge ⟨0, hAM⟩ := by exact_mod_cast hA.2 ⟨0, hAM⟩
  have h2 : 2 ≤ Real.pi * α := by
    rw [mul_comm]
    exact (div_le_iff₀ Real.pi_pos).1 hα
  have h3 : 2 / (Real.pi * α) ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_two h2)).2 h2
  exact absurd (hAc ⟨0, hAM⟩) (not_lt.2 (h3.trans h1))

/-! ## What the robust form refutes -/

/-- The readings of the published conjecture refuted by the robust form of the headline: in the
convention of AL and, for every `α > 0`, in the convention of AOZ, the conjecture of
`D69N/Statement.lean`, the conjecture with fragments without nuclei admitted, and the weak
reading of AL p. 10; and, for `0 < α < 2/π`, Condition (Neutr) of AOZ restricted by their
standing assumption (1.7). -/
theorem StrongHeadline.refutes (h : StrongHeadline) :
    (¬ ALConjecture ∧ ¬ NeutralityConjectureAllowEmpty 1 1 ∧ ¬ NeutralityConjectureWeak 1 1) ∧
      ∀ α : ℝ, 0 < α →
        ¬ AOZNeutrConjecture α ∧ ¬ NeutralityConjectureAllowEmpty (1 / 2) α ∧
          ¬ NeutralityConjectureWeak (1 / 2) α ∧ (α < 2 / Real.pi → ¬ AOZNeutrConjectureStd α) :=
  ⟨⟨h.1.not_neutralityConjecture, h.1.not_neutralityConjectureAllowEmpty,
      h.1.not_neutralityConjectureWeak⟩,
    fun α hα => ⟨(h.2 α hα).not_neutralityConjecture,
      (h.2 α hα).not_neutralityConjectureAllowEmpty, (h.2 α hα).not_neutralityConjectureWeak,
      (h.2 α hα).not_aozNeutrConjectureStd hα⟩⟩

/-- The robust form implies the headline in all the readings of `D69N/Statement.lean`. -/
theorem StrongHeadline.headlineAllReadings (h : StrongHeadline) : HeadlineAllReadings :=
  ⟨h.headline, h.1.not_neutralityConjectureWeak, fun α hα =>
    ⟨(h.2 α hα).not_neutralityConjectureWeak, (h.2 α hα).not_aozNeutrConjectureStd hα⟩⟩

/-! ## From the hartree witness to the headline, given the dilation law -/

/-- Given the dilation law `S6`, a strict violation in hartree units gives one in every
convention `κ > 0`, `g > 0`: divide the nuclear positions by `g / (2κ)`. -/
theorem ProtonViolation.of_hartree (h6 : S6) {κ g : ℝ} (hκ : 0 < κ) (hg : 0 < g)
    (h : ProtonViolation (1 / 2) 1) : ProtonViolation κ g := by
  obtain ⟨A, B, hA, hB, hAM, hBM, hAc, hBc, N₁, N₂, hN, hlt⟩ := h
  have hc : (g / (2 * κ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hcc : g / (2 * κ) * (g / (2 * κ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have key : ∀ (N : ℕ) (mol : Molecule), groundEnergy κ g N (mol.scale (g / (2 * κ))⁻¹)
      = g ^ 2 / (2 * κ) * groundEnergy (1 / 2) 1 N mol := fun N mol => by
    rw [h6 κ g hκ hg, Molecule.scale_scale, hcc, Molecule.scale_one]
  refine ⟨A.scale (g / (2 * κ))⁻¹, B.scale (g / (2 * κ))⁻¹, Molecule.scale_valid hc hA,
    Molecule.scale_valid hc hB, hAM, hBM, hAc, hBc, N₁, N₂, hN, ?_⟩
  simp only [Molecule.totalCharge_scale, key]
  have hpos : 0 < g ^ 2 / (2 * κ) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hlt hpos]

/-- Given the dilation law `S6`, `WitnessHartree` implies the robust form of the headline. -/
theorem WitnessHartree.strongHeadline (h6 : S6) (h : WitnessHartree) : StrongHeadline :=
  ⟨ProtonViolation.of_hartree h6 one_pos one_pos h.protonViolation,
    fun _ hα => ProtonViolation.of_hartree h6 (by norm_num) hα h.protonViolation⟩

/-- Given the dilation law `S6`, `WitnessHartree` implies the headline. -/
theorem WitnessHartree.headline (h6 : S6) (h : WitnessHartree) : Headline :=
  (h.strongHeadline h6).headline

end D69N
