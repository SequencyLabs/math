/-
D69N formalization, the route to `WitnessHartree`: node A1, core energies.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.Core
public import D69N.Route.Statements

/-!
# Node A1: core energies

`gsE k Y` is the ground state energy of `k` electrons in the field of the protons `Y`, defined by
weak derivatives and by the molecule `ofFinset Y`.  The route works with `formOn Y univ f` for
antisymmetric `f ∈ C_c^∞`.  This file connects the two (`A1_CoreEnergy_holds`):

* the potential of the molecule `ofFinset Y` is `coulOn Y univ` (`coulomb_ofFinset`).  The nuclear
  repulsion is a sum over the pairs `l < m` of indices on one side and half the sum over the ordered
  pairs `a ≠ c` of points on the other (`nuclearRepulsion_ofFinset`);
* `form_Y(f) = ⟨f, H f⟩` for the state given by `f` (`energy_ofTestFunction`), so `E_Y(k)` is a
  lower bound for the form (`gsE_mul_nSq_le_formOn`);
* the infimum over the form domain is the infimum over `C_c^∞` (`groundEnergy_eq_sInf_core`), so
  there are normalised near-minimisers in `C_c^∞` (`exists_formOn_le_gsE_add`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {k : ℕ}

/-! ## The potential of `ofFinset Y` -/

/-- For symmetric `f` the sum over the pairs `i < j` is half the sum over the ordered pairs
`i ≠ j`. -/
theorem sum_lt_eq_sum_ne_div_two {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j with i < j, f i j = (∑ i, ∑ j with i ≠ j, f i j) / 2 := by
  have h1 : ∑ i, ∑ j with i ≠ j, f i j
      = (∑ i, ∑ j with i < j, f i j) + ∑ i, ∑ j with j < i, f i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h2 : ∑ i, ∑ j with j < i, f i j = ∑ i, ∑ j with i < j, f i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [hf]
  rw [h1, h2]
  ring

/-- A sum over the nuclei of `ofFinset Y` is a sum over the points of `Y`. -/
theorem sum_ofFinset_pos (Y : Finset E3) (g : E3 → ℝ) :
    ∑ m, g ((ofFinset Y).pos m) = ∑ a ∈ Y, g a :=
  (Y.equivFin.symm.sum_comp fun a : Y => g a).trans (Finset.sum_coe_sort Y g)

/-- The repulsion of the nuclei of `ofFinset Y` is `nucRep Y`. -/
theorem nuclearRepulsion_ofFinset (Y : Finset E3) : nuclearRepulsion (ofFinset Y) = nucRep Y := by
  have hinj : Function.Injective (ofFinset Y).pos := (ofFinset_valid Y).1
  have h1 : nuclearRepulsion (ofFinset Y) = ∑ l, ∑ m with l < m,
      1 / ‖(ofFinset Y).pos l - (ofFinset Y).pos m‖ := by
    simp [nuclearRepulsion, ofFinset]
  rw [h1, sum_lt_eq_sum_ne_div_two _ fun i j => by rw [norm_sub_rev], nucRep]
  congr 1
  rw [← sum_ofFinset_pos Y]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← sum_ofFinset_pos Y]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [ne_eq, hinj.eq_iff]

/-- The Coulomb potential of the molecule `ofFinset Y` is `coulOn Y univ`. -/
theorem coulomb_ofFinset (Y : Finset E3) (x : Pos k) :
    coulomb (ofFinset Y) k x = coulOn Y Finset.univ x := by
  have h : ∀ j : Fin k, ∑ m, ((ofFinset Y).charge m : ℝ) / ‖x j - (ofFinset Y).pos m‖
      = ∑ a ∈ Y, 1 / ‖x j - a‖ := fun j => by
    rw [← sum_ofFinset_pos Y]
    simp [ofFinset]
  rw [coulomb, coulOn, nuclearRepulsion_ofFinset]
  simp only [h]

/-! ## The form and the energy of states -/

/-- `Antisymm` is the antisymmetry condition in the structure `H1State`. -/
theorem antisymm_iff_forall_perm {f : Wavefn k} : Antisymm f ↔
    ∀ (π : Equiv.Perm (Fin k)) (s : Spin k) (x : Pos k),
      f (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f s x :=
  ⟨fun h π => h π fun j hj => absurd (Finset.mem_univ j) hj, fun h π _ => h π⟩

/-- `⟨Φ, H Φ⟩ = ½ ∑ ‖∇_j Φ‖² + ⟨Φ, coulOn Y univ Φ⟩` for the molecule `ofFinset Y`. -/
theorem energy_ofFinset (Y : Finset E3) (Φ : H1State k) :
    energy (1 / 2) 1 (ofFinset Y) Φ
      = 1 / 2 * Φ.kinetic + mean Φ.ψ (coulOn Y Finset.univ) := by
  simp only [energy, H1State.potential, mean, coulomb_ofFinset, one_mul]

/-- The energy of the state given by an antisymmetric `f ∈ C_c^∞` is `form_Y(f)`. -/
theorem energy_ofTestFunction (Y : Finset E3) (f : Wavefn k) (hf : ∀ s, IsTestFunction (f s))
    (ha : ∀ (π : Equiv.Perm (Fin k)) (s : Spin k) (x : Pos k),
      f (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f s x) :
    energy (1 / 2) 1 (ofFinset Y) (H1State.ofTestFunction f hf ha) = formOn Y Finset.univ f :=
  energy_ofFinset Y _

/-- `E_N(Y,Z) ⟨Φ, Φ⟩ ≤ ⟨Φ, H Φ⟩` for every state, normalised or not, the zero state included. -/
theorem groundEnergy_mul_normSq_le_energy {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (mol : Molecule)
    (Φ : H1State k) : groundEnergy κ g k mol * Φ.normSq ≤ energy κ g mol Φ := by
  rcases Φ.normSq_nonneg.eq_or_lt with h | h
  · have := energy_lower_bound hκ hg mol Φ
    rw [← h, mul_zero] at this ⊢
    exact this
  · exact (le_div_iff₀ h).1 (groundEnergy_le_energy_div_normSq (S2_holds κ g hκ hg k mol) Φ h)

/-- `E_Y(k) ‖f‖² ≤ form_Y(f)` for antisymmetric `f ∈ C_c^∞`. -/
theorem gsE_mul_nSq_le_formOn (Y : Finset E3) {f : Wavefn k} (hf : Smooth f) (ha : Antisymm f) :
    gsE k Y * nSq f ≤ formOn Y Finset.univ f := by
  rw [← energy_ofTestFunction Y f hf (antisymm_iff_forall_perm.1 ha)]
  exact groundEnergy_mul_normSq_le_energy one_half_pos zero_le_one (ofFinset Y)
    (H1State.ofTestFunction f hf (antisymm_iff_forall_perm.1 ha))

/-- For `ε > 0` there is an antisymmetric `f ∈ C_c^∞` with `‖f‖ = 1` and
`form_Y(f) ≤ E_Y(k) + ε`. -/
theorem exists_formOn_le_gsE_add (k : ℕ) (Y : Finset E3) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Wavefn k, Smooth f ∧ Antisymm f ∧ nSq f = 1 ∧ formOn Y Finset.univ f ≤ gsE k Y + ε := by
  have h : sInf (coreEnergySet (1 / 2) 1 k (ofFinset Y)) < gsE k Y + ε := by
    rw [← groundEnergy_eq_sInf_core one_half_pos zero_le_one]
    exact lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨f, hf, ha, h1, rfl⟩, he⟩ := exists_lt_of_csInf_lt (coreEnergySet_nonempty _ _ _ _) h
  exact ⟨f, hf, antisymm_iff_forall_perm.2 ha, h1,
    (energy_ofTestFunction Y f hf ha).symm.trans_le he.le⟩

/-- **Node A1, core energies.**  For every finite set `Y ⊂ ℝ³` of protons and every `k`:
the potential of the molecule `ofFinset Y` is `coulOn Y univ`; `E_Y(k) ‖f‖² ≤ form_Y(f)` for
antisymmetric `f ∈ C_c^∞`; and for `ε > 0` there is such an `f` with `‖f‖ = 1` and
`form_Y(f) ≤ E_Y(k) + ε`. -/
theorem A1_CoreEnergy_holds : A1_CoreEnergy :=
  ⟨fun _ Y x => coulomb_ofFinset Y x, fun _ Y _ hf ha => gsE_mul_nSq_le_formOn Y hf ha,
    fun k Y _ hε => exists_formOn_le_gsE_add k Y hε⟩

end D69N
