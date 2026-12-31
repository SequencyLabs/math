module

public import D69N.Foundations.Translation
public import D69N.Route.AllCounts

/-!
# Neutrality for hydrogen atoms

For any number of hydrogen atoms far apart, the neutral distribution of the electrons has strictly
less energy than every other distribution of the same number of electrons. This is Condition (E) of
Anapolitanos and Sigal (arXiv:1205.4652) for nuclei of charge one, where it was proved first. Here
it follows from `H8_AllCounts_holds`: `k` electrons and one proton have energy at least
`-1/2 - (k - 1)/8`. It is not used for the counterexample.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

/-- The energy of one atom does not depend on its position. -/
theorem E_hartree_atom_eq (N : ℕ) (y : E3) (z : ℕ) :
    E_hartree N (Molecule.atom y z) = E_hartree N (Molecule.atom 0 z) := by
  have h := groundEnergy_translate (1 / 2) 1 N (Molecule.atom 0 z) y
  have e : (Molecule.atom 0 z).translate y = Molecule.atom y z := by
    simp [Molecule.translate, Molecule.atom]
  rw [e] at h
  exact h

/-- A lower bound for all electron numbers, exact for `0` and `1` electrons. -/
theorem E_hartree_hydrogen_ge (k : ℕ) (y : E3) :
    -(1 / 2) - ((k : ℝ) - 1) / 8 + (if k = 0 then 3 / 8 else 0)
      ≤ E_hartree k (Molecule.atom y 1) := by
  rw [E_hartree_atom_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := gsE_zero_singleton 0
    rw [gsE, ofFinset_singleton] at h
    rw [E_hartree, h]
    norm_num
  · have h := H8_AllCounts_holds k hk
    rw [gsE, ofFinset_singleton] at h
    rw [ite_eq_right (by omega), add_zero]
    exact h

/-- **Neutrality for hydrogen atoms.** `M` hydrogen atoms at arbitrary places, treated separately,
and `M` electrons: every distribution `k` of the electrons other than one electron for each atom has
strictly larger total energy. -/
theorem hydrogen_atoms_neutral {M : ℕ} (y : Fin M → E3) (k : Fin M → ℕ) (hk : ∑ i, k i = M)
    (hne : ∃ i, k i ≠ 1) :
    ∑ i, E_hartree 1 (Molecule.atom (y i) 1) < ∑ i, E_hartree (k i) (Molecule.atom (y i) 1) := by
  have h0 : ∃ i, k i = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hne
    have hlt : ∑ _i : Fin M, 1 < ∑ i, k i :=
      Finset.sum_lt_sum (fun j _ => Nat.one_le_iff_ne_zero.2 (hc j))
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 (hc i)) (Ne.symm hi)⟩
    simp [hk] at hlt
  obtain ⟨i₀, hi₀⟩ := h0
  have hkR : ∑ i, (k i : ℝ) = M := by exact_mod_cast hk
  have hz : (3 / 8 : ℝ) ≤ ∑ i, if k i = 0 then (3 / 8 : ℝ) else 0 := by
    have := Finset.single_le_sum (f := fun i => if k i = 0 then (3 / 8 : ℝ) else 0)
      (fun i _ => by positivity) (Finset.mem_univ i₀)
    simpa [hi₀] using this
  have hsum : ∑ i, (-(1 / 2) - ((k i : ℝ) - 1) / 8 + (if k i = 0 then (3 / 8 : ℝ) else 0))
      ≤ ∑ i, E_hartree (k i) (Molecule.atom (y i) 1) :=
    Finset.sum_le_sum fun i _ => E_hartree_hydrogen_ge (k i) (y i)
  have hl : ∑ i, (-(1 / 2) - ((k i : ℝ) - 1) / 8 + (if k i = 0 then (3 / 8 : ℝ) else 0))
      = -(M / 2 : ℝ) + ∑ i, (if k i = 0 then (3 / 8 : ℝ) else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      hkR]
    simp
    ring
  have hr : ∑ i, E_hartree 1 (Molecule.atom (y i) 1) = -(M / 2 : ℝ) := by
    simp only [E_hartree_hydrogen]
    simp
    ring
  rw [hr]
  linarith

end D69N
