/-
Diagonalization of the Gram matrix of a vector field, and correction on a null set.
-/
module

public import Determinant.Energy.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonal Gram matrix

For `W : ℝ^d → E` in `L²`, `E` a finite dimensional Euclidean space, the operator
`cov W v = ∫ ⟪W x, v⟫ W x dx` is symmetric.  In an orthonormal basis of eigenvectors the Gram matrix
of the components of `W` is diagonal; lengths and energy do not change (`exists_diagonal`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `x ↦ ⟪W x, v⟫ W x` is integrable. -/
theorem integrable_inner_smul {W : Rd d → E} (hW : MemLp W 2 volume) (v : E) :
    Integrable fun x => ⟪W x, v⟫_ℝ • W x :=
  memLp_one_iff_integrable.1
    (MemLp.smul (p := 2) (q := 2) (r := 1) (hW.inner_const (𝕜 := ℝ) v) hW)

/-- The operator `v ↦ ∫ ⟪W x, v⟫ W x dx`. -/
def cov {W : Rd d → E} (hW : MemLp W 2 volume) : E →ₗ[ℝ] E where
  toFun v := ∫ x, ⟪W x, v⟫_ℝ • W x
  map_add' u v := by
    simp_rw [inner_add_right, add_smul]
    exact integral_add (integrable_inner_smul hW u) (integrable_inner_smul hW v)
  map_smul' c v := by
    simp_rw [inner_smul_right, mul_smul]
    exact integral_smul c _

variable [CompleteSpace E]

/-- `⟪cov W u, v⟫ = ∫ ⟪W x, u⟫ ⟪W x, v⟫ dx`. -/
theorem inner_cov {W : Rd d → E} (hW : MemLp W 2 volume) (u v : E) :
    ⟪cov hW u, v⟫_ℝ = ∫ x, ⟪W x, u⟫_ℝ * ⟪W x, v⟫_ℝ := by
  rw [real_inner_comm]
  refine (integral_inner (integrable_inner_smul hW u) v).symm.trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_smul_right, real_inner_comm v (W x)]

/-- `cov W` is symmetric. -/
theorem cov_isSymmetric {W : Rd d → E} (hW : MemLp W 2 volume) : (cov hW).IsSymmetric :=
  fun u v => by
    refine (inner_cov hW u v).trans (Eq.trans ?_
      ((inner_cov hW v u).symm.trans (real_inner_comm _ _)))
    exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

/-- Change on a null set: a vector field with `|V| = r` almost everywhere, `r ≥ 0` measurable, is
almost everywhere equal to a measurable field with `|Y| = r` everywhere. -/
theorem exists_measurable_norm_eq {n : ℕ} (hn : 0 < n) {V : Rd d → Vec n}
    (hV : AEStronglyMeasurable V) {r : Rd d → ℝ} (hr : Measurable r) (h0 : ∀ x, 0 ≤ r x)
    (h : ∀ᵐ x, ‖V x‖ = r x) :
    ∃ Y : Rd d → Vec n, Measurable Y ∧ (∀ x, ‖Y x‖ = r x) ∧ V =ᵐ[volume] Y := by
  classical
  have hae := hV.ae_eq_mk
  set V₀ := hV.mk V
  have hm : Measurable V₀ := hV.stronglyMeasurable_mk.measurable
  have hs : MeasurableSet {x | ‖V₀ x‖ = r x} :=
    measurableSet_eq_fun (measurable_norm.comp hm) hr
  let e : Vec n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨fun x => if ‖V₀ x‖ = r x then V₀ x else r x • e,
    Measurable.ite hs hm (hr.smul_const e), fun x => ?_, ?_⟩
  · by_cases hx : ‖V₀ x‖ = r x
    · simp only [hx, ite_true]
    · simp only [hx, ite_false, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  · filter_upwards [hae, h] with x h1 h2
    rw [h1] at h2 ⊢
    simp only [h2, ite_true]

/-- **Diagonalization.**  A field `W` in `L²` with `|W| = √ρ`, Gram form at most `κ` and energy at
most `a` (in the form of difference quotients) can be replaced by a measurable field `Y` with values
in some `ℝⁿ`, `|Y| = √ρ` everywhere, diagonal Gram matrix, entries in `[0, κ]`, and energy at most
`a`. -/
theorem exists_diagonal [FiniteDimensional ℝ E] [Nontrivial E] {W : Rd d → E}
    (hW : MemLp W 2 volume) {ρ : Rd d → ℝ} (hρm : Measurable ρ) (hρ : ∀ᵐ x, ‖W x‖ = √(ρ x))
    {κ : ℝ} (hκ : ∀ u : E, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ κ * ‖u‖ ^ 2) {a : ℝ≥0∞}
    (ha : ∀ t : ℝ, ∑ j, Kinetic.diffSq W (t • ev j) ≤ ‖t‖ₑ ^ 2 * a) :
    ∃ (n : ℕ) (Y : Rd d → Vec n) (lam : Fin n → ℝ), Measurable Y ∧ (∀ x, ‖Y x‖ = √(ρ x)) ∧
      (∀ i j, ∫ x, Y x i * Y x j = if i = j then lam i else 0) ∧
      (∀ i, 0 ≤ lam i ∧ lam i ≤ κ) ∧ energy Y ≤ a := by
  have hT := cov_isSymmetric hW
  set b := hT.eigenvectorBasis rfl
  set lam := hT.eigenvalues rfl
  set V : Rd d → Vec (Module.finrank ℝ E) := fun x => b.repr (W x) with hVdef
  have hVi (x : Rd d) (i : Fin (Module.finrank ℝ E)) : V x i = ⟪W x, b i⟫_ℝ := by
    rw [hVdef, real_inner_comm]; exact b.repr_apply_apply (W x) i
  have hVn (x : Rd d) : ‖V x‖ = ‖W x‖ := b.repr.norm_map (W x)
  have hV : MemLp V 2 volume :=
    MemLp.mono hW (b.repr.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable)
      (.of_forall fun x => (hVn x).le)
  have hgram (i j : Fin (Module.finrank ℝ E)) :
      ∫ x, V x i * V x j = if i = j then lam i else 0 := by
    simp_rw [hVi]
    rw [← inner_cov hW]
    have h1 : cov hW (b i) = lam i • b i := hT.apply_eigenvectorBasis rfl i
    rw [h1, real_inner_smul_left, orthonormal_iff_ite.1 b.orthonormal i j]
    split_ifs <;> simp
  have hlam (i : Fin (Module.finrank ℝ E)) : lam i = ∫ x, ⟪W x, b i⟫_ℝ ^ 2 := by
    have h1 := hgram i i
    simp only [ite_true] at h1
    rw [← h1]
    exact integral_congr_ae (.of_forall fun x => by simp only [hVi, sq])
  obtain ⟨Y, hYm, hYn, hVY⟩ := exists_measurable_norm_eq (Module.finrank_pos (R := ℝ) (M := E))
    hV.aestronglyMeasurable hρm.sqrt (fun x => Real.sqrt_nonneg _)
    (hρ.mono fun x hx => (hVn x).trans hx)
  refine ⟨_, Y, lam, hYm, hYn, fun i j => ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [← hgram i j]
    exact integral_congr_ae (hVY.mono fun x hx => by simp only [hx])
  · rw [hlam]
    exact integral_nonneg fun x => sq_nonneg _
  · rw [hlam]
    simpa [b.orthonormal.norm_eq_one i] using hκ (b i)
  · rw [← energy_congr hV hVY]
    refine (energy_le_iff hV).2 fun t => (le_of_eq ?_).trans (ha t)
    exact Finset.sum_congr rfl fun j _ => Kinetic.diffSq_isometry b.repr.isometry W _

end Determinant
