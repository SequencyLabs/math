/-
Slater determinants in orthogonal spin components.
-/
module

public import Determinant.Statement
public import Kinetic.Core.Difference
public import Kinetic.Textbook.Main

/-!
# Putting orbitals into spin components

A linear isometry `V : ℂ^r → ℂ^q` acts on orbitals by `(V ψ)(x) = V (ψ(x))`.

* `spinLift V`: this action on `L²`; it keeps norms, inner products, `|ψ(x)|` and the Dirichlet
  integral (`inner_spinLift`, `norm_spinLift_apply`, `dirichlet_spinLift`).
* `exists_slater_sum`: Slater determinants with densities `ρ_j`, put into spin spaces with
  mutually orthogonal ranges, form one Slater determinant with density `∑ ρ_j`.  Its energy is
  **equal** to the sum of the energies.
* `exists_slater_components`: the same for the `q` coordinates of `ℂ^q`.
* `slaterInf_sum_le`: the resulting inequality between the infima.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d q r r' : ℕ}

/-- The orbital `x ↦ V (ψ(x))`. -/
def spinLift (V : Cq r →ₗᵢ[ℂ] Cq q) (ψ : Lp (Cq r) 2 (volume : Measure (Rd d))) :
    Lp (Cq q) 2 (volume : Measure (Rd d)) := V.toContinuousLinearMap.compLp ψ

/-- `spinLift V ψ` is given by `x ↦ V (ψ(x))`. -/
theorem coeFn_spinLift (V : Cq r →ₗᵢ[ℂ] Cq q) (ψ : Lp (Cq r) 2 (volume : Measure (Rd d))) :
    spinLift V ψ =ᵐ[volume] fun x => V (ψ x) := V.toContinuousLinearMap.coeFn_compLp' ψ

/-- The density of an orbital does not change. -/
theorem norm_spinLift_apply (V : Cq r →ₗᵢ[ℂ] Cq q)
    (ψ : Lp (Cq r) 2 (volume : Measure (Rd d))) : ∀ᵐ x, ‖spinLift V ψ x‖ = ‖ψ x‖ := by
  filter_upwards [coeFn_spinLift V ψ] with x hx
  rw [hx, V.norm_map]

/-- Inner products do not change. -/
theorem inner_spinLift (V : Cq r →ₗᵢ[ℂ] Cq q) (ψ φ : Lp (Cq r) 2 (volume : Measure (Rd d))) :
    ⟪spinLift V ψ, spinLift V φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spinLift V ψ, coeFn_spinLift V φ] with x h1 h2
  rw [h1, h2, V.inner_map_map]

/-- Orbitals in orthogonal spin spaces are orthogonal. -/
theorem inner_spinLift_of_orthogonal {V : Cq r →ₗᵢ[ℂ] Cq q} {W : Cq r' →ₗᵢ[ℂ] Cq q}
    (h : ∀ v w, ⟪V v, W w⟫_ℂ = 0) (ψ : Lp (Cq r) 2 (volume : Measure (Rd d)))
    (φ : Lp (Cq r') 2 (volume : Measure (Rd d))) : ⟪spinLift V ψ, spinLift W φ⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_spinLift V ψ, coeFn_spinLift W φ] with x h1 h2
  rw [h1, h2, h]
  rfl

/-- The Dirichlet integral does not change. -/
theorem dirichlet_spinLift (V : Cq r →ₗᵢ[ℂ] Cq q) (ψ : Lp (Cq r) 2 (volume : Measure (Rd d))) :
    dirichlet (spinLift V ψ) = dirichlet ψ := by
  rw [dirichlet_eq (Lp.memLp _), dirichlet_eq (Lp.memLp _)]
  have h1 (z : Rd d) : Kinetic.diffSq (spinLift V ψ) z = Kinetic.diffSq ψ z := by
    rw [Kinetic.diffSq_congr (coeFn_spinLift V ψ), Kinetic.diffSq_isometry V.isometry]
  refine le_antisymm ?_ ?_
  · refine (Kinetic.dirichlet_le_iff (Lp.memLp _)).2 fun t => ?_
    simp_rw [h1]
    exact Kinetic.sum_diffSq_le_dirichlet _ t
  · refine (Kinetic.dirichlet_le_iff (Lp.memLp _)).2 fun t => ?_
    simp_rw [← h1]
    exact Kinetic.sum_diffSq_le_dirichlet _ t

/-- The kinetic energy of a family does not change. -/
theorem slaterKinetic_spinLift {n : ℕ} (V : Cq r →ₗᵢ[ℂ] Cq q)
    (ψ : Fin n → Lp (Cq r) 2 (volume : Measure (Rd d))) :
    slaterKinetic (fun i => spinLift V (ψ i)) = slaterKinetic ψ :=
  Finset.sum_congr rfl fun i _ => dirichlet_spinLift V (ψ i)

/-- **Slater determinants in orthogonal spin spaces.**  If `ψ_j` are Slater determinants of `n_j`
particles with densities `ρ_j` and the isometries `V_j : ℂ^(r_j) → ℂ^q` have mutually orthogonal
ranges, then all orbitals `V_j ψ_(j,i)` together form a Slater determinant of `∑ n_j` particles with
density `∑ ρ_j`, and its energy is exactly the sum of the energies. -/
theorem exists_slater_sum {κ : Type*} [Fintype κ] {s n : κ → ℕ} {N : ℕ}
    (V : ∀ j, Cq (s j) →ₗᵢ[ℂ] Cq q) (hV : ∀ i j, i ≠ j → ∀ v w, ⟪V i v, V j w⟫_ℂ = 0)
    {ρ : κ → Rd d → ℝ} (ψ : ∀ j, Fin (n j) → Lp (Cq (s j)) 2 (volume : Measure (Rd d)))
    (h : ∀ j, IsSlater (ψ j) (ρ j)) (hN : ∑ j, n j = N) :
    ∃ Ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)),
      IsSlater Ψ (fun x => ∑ j, ρ j x) ∧ slaterKinetic Ψ = ∑ j, slaterKinetic (ψ j) := by
  classical
  have hcard : Fintype.card (Fin N) = Fintype.card (Σ j, Fin (n j)) := by
    simp [Fintype.card_sigma, hN]
  let e : Fin N ≃ Σ j, Fin (n j) := Fintype.equivOfCardEq hcard
  let Φ : (Σ j, Fin (n j)) → Lp (Cq q) 2 (volume : Measure (Rd d)) :=
    fun p => spinLift (V p.1) (ψ p.1 p.2)
  have hΦ : Orthonormal ℂ Φ := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, k⟩ ⟨j, l⟩
    rcases eq_or_ne i j with rfl | hij
    · have h1 := orthonormal_iff_ite.1 (h i).orthonormal k l
      simp only [Φ, inner_spinLift, h1, Sigma.mk.injEq, heq_eq_eq, true_and]
    · rw [ite_eq_right fun h1 => hij (congrArg Sigma.fst h1)]
      exact inner_spinLift_of_orthogonal (hV i j hij) _ _
  refine ⟨fun i => Φ (e i), ⟨hΦ.comp e e.injective, ?_⟩, ?_⟩
  · have h1 : ∀ᵐ x, ∀ p : Σ j, Fin (n j), ‖Φ p x‖ = ‖ψ p.1 p.2 x‖ :=
      ae_all_iff.2 fun p => norm_spinLift_apply _ _
    filter_upwards [h1, ae_all_iff.2 fun j => (h j).density] with x h2 h3
    rw [e.sum_comp fun p => ‖Φ p x‖ ^ 2, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h3 j]
    exact Finset.sum_congr rfl fun i _ => by rw [h2]
  · rw [slaterKinetic, e.sum_comp fun p => dirichlet (Φ p), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => slaterKinetic_spinLift (V j) (ψ j)

/-- The `j`-th spin component: `ℂ¹ → ℂ^q`, `v ↦ v_0 e_j`. -/
def spinComponent (j : Fin q) : Cq 1 →ₗᵢ[ℂ] Cq q where
  toFun v := EuclideanSpace.single j (v 0)
  map_add' v w := by ext k; by_cases hk : k = j <;> simp [hk]
  map_smul' c v := by ext k; by_cases hk : k = j <;> simp [hk]
  norm_map' v := by simp [EuclideanSpace.norm_eq]

/-- Different spin components are orthogonal. -/
theorem inner_spinComponent {i j : Fin q} (hij : i ≠ j) (v w : Cq 1) :
    ⟪spinComponent i v, spinComponent j w⟫_ℂ = 0 := by
  change ⟪EuclideanSpace.single i (v 0), EuclideanSpace.single j (w 0)⟫_ℂ = 0
  simp [EuclideanSpace.inner_single_left, hij]

/-- **One determinant in each spin component**, with the exact sum of the energies. -/
theorem exists_slater_components {n : Fin q → ℕ} {N : ℕ} {ρ : Fin q → Rd d → ℝ}
    (ψ : ∀ j, Fin (n j) → Lp (Cq 1) 2 (volume : Measure (Rd d)))
    (h : ∀ j, IsSlater (ψ j) (ρ j)) (hN : ∑ j, n j = N) :
    ∃ Ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)),
      IsSlater Ψ (fun x => ∑ j, ρ j x) ∧ slaterKinetic Ψ = ∑ j, slaterKinetic (ψ j) :=
  exists_slater_sum (fun j => spinComponent j) (fun _ _ hij => inner_spinComponent hij) ψ h hN

/-- A Slater determinant without particles: density `0` and energy `0`. -/
theorem isSlater_zero (ψ : Fin 0 → Lp (Cq q) 2 (volume : Measure (Rd d))) :
    IsSlater ψ (fun _ => 0) ∧ slaterKinetic ψ = 0 :=
  ⟨⟨⟨fun i => i.elim0, fun i => i.elim0⟩, .of_forall fun x => by simp⟩, by simp [slaterKinetic]⟩

/-- The infimum of the energy is at most the sum of the infima for one spin state. -/
theorem slaterInf_sum_le {n : Fin q → ℕ} {N : ℕ} (ρ : Fin q → Rd d → ℝ) (hN : ∑ j, n j = N) :
    slaterInf q N (fun x => ∑ j, ρ j x) ≤ ∑ j, slaterInf 1 (n j) (ρ j) := by
  by_cases ht : ∑ j, slaterInf 1 (n j) (ρ j) = ⊤
  · rw [ht]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hfin (j : Fin q) : slaterInf 1 (n j) (ρ j) ≠ ⊤ :=
    ENNReal.sum_ne_top.1 ht j (Finset.mem_univ j)
  have hq : (0 : ℝ≥0∞) < ε / (q + 1) :=
    ENNReal.div_pos (by simpa using hε.ne') (by finiteness)
  have h1 (j : Fin q) : ∃ ψ : Fin (n j) → Lp (Cq 1) 2 (volume : Measure (Rd d)),
      IsSlater ψ (ρ j) ∧ slaterKinetic ψ < slaterInf 1 (n j) (ρ j) + ε / (q + 1) := by
    have h2 := ENNReal.lt_add_right (hfin j) hq.ne'
    conv_lhs at h2 => rw [slaterInf]
    obtain ⟨ψ, h3⟩ := iInf_lt_iff.1 h2
    obtain ⟨h4, h5⟩ := iInf_lt_iff.1 h3
    exact ⟨ψ, h4, h5⟩
  choose ψ h2 h3 using h1
  obtain ⟨Ψ, h4, h5⟩ := exists_slater_components ψ h2 hN
  refine (iInf₂_le Ψ h4).trans ?_
  rw [h5]
  refine (Finset.sum_le_sum fun j _ => (h3 j).le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  gcongr
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  gcongr
  exact le_self_add

end Determinant
