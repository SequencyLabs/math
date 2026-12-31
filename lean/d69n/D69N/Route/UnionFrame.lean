/-
D69N formalization, the route to `WitnessHartree`: from the comparison of finite rank C2
(visible hypothesis) to the ground space of a system of protons.  Used by the nodes C3 and C8 of
`BLUEPRINT.md`.
-/
module

public import D69N.Route.GroundSpace
public import D69N.Route.UnionMarginsAux
public import D69N.Spectrum.EnergyForm

/-!
# Frame, ground states and gap of two distant units

* `ground_of`: let `Y` be a finite set of protons with
  `form_Y(Φ) ≥ (E_Y(Z) + γ) ‖Φ‖² - K ∑_{i<r} |⟨ξ_i, Φ⟩|²` for all states `Φ` of `Z` electrons,
  `γ > 0`.  Then there are between `1` and `r` orthonormal ground states `u_i` and a gap `g > 0`.
  These are the fields `frame`, `ground`, `gap` of `GoodUnit`.
* `unionFrame_of`: the hypothesis is the conclusion of C2, so this holds for two good units at every
  large distance `b⁸`.

## Proof

F1 is applied to the energy form on the Hilbert space `FormSpace Z` of antisymmetric `H¹` functions
(`D69N/Spectrum/EnergyForm.lean`) with its inclusion in the antisymmetric `L²` functions.  The `ξ_i`
are not antisymmetric; their projections to the antisymmetric subspace have the same inner products
with states.  An element of `FormSpace Z` is a state (`FormSpace.exists_state`), and the inner
product of states is `ovl` (`C1.inner_toL2`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {r : ℕ}

namespace UnionFrame

/-- The energy form on `FormSpace Z` at a state is its energy. -/
theorem re_energyForm_toForm {Z : ℕ} (Y : Finset E3) (Φ : H1State Z) :
    (energyForm (1 / 2) 1 Z (ofFinset Y) Φ.toForm Φ.toForm).re
      = energy (1 / 2) 1 (ofFinset Y) Φ := by
  rw [energyForm_self, Complex.ofReal_re]

/-- The `L²` norm on `FormSpace Z` at a state. -/
theorem norm_formIncl_toForm_sq {Z : ℕ} (Φ : H1State Z) :
    ‖formIncl Z Φ.toForm‖ ^ 2 = Φ.normSq := Φ.norm_toL2_sq

/-- There are normalised elements of `FormSpace Z` with energy arbitrarily close to `E_Y(Z)`. -/
theorem exists_form_le (Y : Finset E3) (Z : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ v : FormSpace Z,
    ‖formIncl Z v‖ = 1 ∧ (energyForm (1 / 2) 1 Z (ofFinset Y) v v).re ≤ gsE Z Y + ε := by
  obtain ⟨Φ₀, h₀⟩ := S1_holds Z
  obtain ⟨e, ⟨Φ, h1, rfl⟩, h2⟩ := exists_lt_of_csInf_lt
    (s := energySet (1 / 2) 1 Z (ofFinset Y)) ⟨_, Φ₀, h₀, rfl⟩ (lt_add_of_pos_right (gsE Z Y) hε)
  refine ⟨Φ.toForm, ?_, by rw [re_energyForm_toForm]; exact h2.le⟩
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((norm_formIncl_toForm_sq Φ).trans h1)

end UnionFrame

open UnionFrame in
/-- **The ground space of a system of protons.**  Let `γ > 0` and `ξ_i ∈ L²`, `i < r`, with
`form_Y(Φ) ≥ (E_Y(Z) + γ) ‖Φ‖² - K ∑_i |⟨ξ_i, Φ⟩|²` for all states `Φ` of `Z` electrons.  Then there
are between `1` and `r` orthonormal ground states `u_i` and `g > 0` with
`form_Y(Φ) ≥ E_Y(Z) ‖Φ‖² + g (‖Φ‖² - ∑_i |⟨u_i, Φ⟩|²)` for all states `Φ`.

The hypothesis is the conclusion of C2; the conclusions are the fields `frame`, `ground`, `gap` of
`GoodUnit`. -/
theorem ground_of {Y : Finset E3} {Z : ℕ} {γ K : ℝ} (hγ : 0 < γ)
    (ξ : Fin r → Wavefn Z) (hξ : ∀ i, L2 (ξ i))
    (h : ∀ Φ : H1State Z, (gsE Z Y + γ) * Φ.normSq - K * ∑ i, ‖ovl (ξ i) Φ.ψ‖ ^ 2
      ≤ energy (1 / 2) 1 (ofFinset Y) Φ) :
    ∃ q : ℕ, q + 1 ≤ r ∧ ∃ u : Fin (q + 1) → H1State Z, Frame (fun i => (u i).ψ) ∧
      (∀ i, energy (1 / 2) 1 (ofFinset Y) (u i) = gsE Z Y) ∧ ∃ g : ℝ, 0 < g ∧
        ∀ Φ : H1State Z, gsE Z Y * Φ.normSq + g * defect (fun i => (u i).ψ) Φ.ψ
          ≤ energy (1 / 2) 1 (ofFinset Y) Φ := by
  have F := F1_GroundSpace_holds (FormSpace Z) (AntisymL2 Z) (formIncl Z)
    (energyForm (1 / 2) 1 Z (ofFinset Y)) (gsE Z Y) γ K r
    (fun i => (AntisymL2 Z).orthogonalProjectionOnto (C1.toHilb (ξ i) (hξ i)))
    (formIncl_injective Z) (fun u v => energyForm_hermitian _ _ _ u v)
    (energyForm_garding one_half_pos zero_le_one Z (ofFinset Y)) hγ
  have H1 : ∀ v : FormSpace Z, gsE Z Y * ‖formIncl Z v‖ ^ 2
      ≤ (energyForm (1 / 2) 1 Z (ofFinset Y) v v).re := fun v => by
    obtain ⟨Φ, rfl⟩ := FormSpace.exists_state v
    rw [re_energyForm_toForm, norm_formIncl_toForm_sq]
    exact groundEnergy_mul_normSq_le_energy one_half_pos zero_le_one _ Φ
  have H2 : ∀ v : FormSpace Z, (gsE Z Y + γ) * ‖formIncl Z v‖ ^ 2 - K * ∑ i,
      ‖(inner ℂ ((AntisymL2 Z).orthogonalProjectionOnto (C1.toHilb (ξ i) (hξ i)))
        (formIncl Z v) : ℂ)‖ ^ 2 ≤ (energyForm (1 / 2) 1 Z (ofFinset Y) v v).re := fun v => by
    obtain ⟨Φ, rfl⟩ := FormSpace.exists_state v
    rw [re_energyForm_toForm, norm_formIncl_toForm_sq]
    refine le_of_eq_of_le ?_ (h Φ)
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (C1.inner_toHilb (hξ i) Φ.ψ_memLp)
  obtain ⟨q, hq, v, ho, hv, g, hg, hgap⟩ := F H1 (fun _ hε => exists_form_le Y Z hε) H2
  choose U hU using fun i => FormSpace.exists_state (v i)
  have hF' : Frame fun i => (U i).ψ := ⟨fun i => (U i).ψ_memLp, fun i j => by
    rw [← C1.inner_toL2]
    have h1 := orthonormal_iff_ite.1 ho i j
    rw [← hU i, ← hU j] at h1
    exact h1⟩
  refine ⟨q, hq, U, hF', fun i => ?_, g, hg, fun Φ => ?_⟩
  · have h1 := hv i (v i)
    have h2 : (inner ℂ (formIncl Z (U i).toForm) (formIncl Z (U i).toForm) : ℂ) = 1 := by
      have h3 := hF'.2 i i
      rw [← C1.inner_toL2, ite_eq_left rfl] at h3
      exact h3
    rw [← hU i, energyForm_self, h2, mul_one] at h1
    exact_mod_cast h1
  · have h1 := hgap Φ.toForm
    have h2 : ∀ i, ‖(inner ℂ (formIncl Z (v i)) (formIncl Z Φ.toForm) : ℂ)‖ ^ 2
        = ‖ovl (U i).ψ Φ.ψ‖ ^ 2 := fun i => by
      rw [← C1.inner_toL2, ← hU i]
      rfl
    rw [re_energyForm_toForm, norm_formIncl_toForm_sq, Finset.sum_congr rfl fun i _ => h2 i] at h1
    exact h1

/-- **Frame, ground states and gap of two distant units**, from C2.  Let `Y₁`, `Y₂` be good
units on a common window.  There is `b₁` such that for all natural `b ≥ b₁` the union
`Y₁ ∪ (Y₂ + b⁸ e₃)` with `Z₁ + Z₂` electrons has between `1` and `(r₁ + 1)(r₂ + 1)` orthonormal
ground states and a gap `g > 0`: the fields `frame`, `ground`, `gap` of `GoodUnit`.  The gap may
depend on `b`. -/
theorem unionFrame_of (h2 : C2_UnionGround) {Y₁ Y₂ : Finset E3}
    {Z₁ Z₂ r₁ r₂ : ℕ} {u₁ : Fin (r₁ + 1) → H1State Z₁} {u₂ : Fin (r₂ + 1) → H1State Z₂}
    {g₁ g₂ c₁ c₂ lo hi : ℝ} (hU₁ : GoodUnit Y₁ Z₁ u₁ g₁ c₁ lo hi)
    (hU₂ : GoodUnit Y₂ Z₂ u₂ g₂ c₂ lo hi) (hlo : 0 < lo) (hlt : lo < hi) :
    ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b → ∃ q : ℕ, q + 1 ≤ (r₁ + 1) * (r₂ + 1) ∧
      ∃ u : Fin (q + 1) → H1State (Z₁ + Z₂), Frame (fun i => (u i).ψ) ∧
        (∀ i, energy (1 / 2) 1 (ofFinset (pairY Y₁ Y₂ ((b : ℝ) ^ 8))) (u i)
          = gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8))) ∧
        ∃ g : ℝ, 0 < g ∧ ∀ Φ : H1State (Z₁ + Z₂),
          gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) * Φ.normSq
              + g * defect (fun i => (u i).ψ) Φ.ψ
            ≤ energy (1 / 2) 1 (ofFinset (pairY Y₁ Y₂ ((b : ℝ) ^ 8))) Φ := by
  obtain ⟨γ, hγ, b₁, h⟩ := h2 Y₁ Y₂ Z₁ Z₂ r₁ r₂ u₁ u₂ g₁ g₂ c₁ c₂ lo hi hU₁ hU₂ hlo hlt
  refine ⟨b₁, fun b hb => ?_⟩
  obtain ⟨K, ξ, hξ, h⟩ := h b hb
  exact ground_of hγ ξ hξ h

end D69N
