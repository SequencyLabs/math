/-
Energies of vector valued functions through difference quotients.
-/
module

public import Determinant.Defs
public import Kinetic.Core.Difference
public import Kinetic.Textbook.Main

/-!
# Energies and difference quotients

For `V : ℝ^d → ℝⁿ` in `L²` the energy `∑_k ∫ |∇V_k|²` is the best constant `a` in
`∑_j ∫ |V(x + t e_j) - V(x)|² dx ≤ t² a` (`energy_le_iff`).  It is enough to have the inequality for
a sequence of `t ≠ 0` with limit `0` (`energy_le_of_frequently`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

/-- The coordinate vector `e_j` of `ℝ^d`. -/
abbrev ev {d : ℕ} (j : Fin d) : Rd d := EuclideanSpace.single j (1 : ℝ)

/-- The components of an `L²` function are in `L²`. -/
theorem memLp_component {d : ℕ} {ι : Type*} [Fintype ι] {V : Rd d → EuclideanSpace ℝ ι}
    (hV : MemLp V 2 volume) (k : ι) : MemLp (fun x => V x k) 2 volume :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hV

/-- `|v|² = ∑ v_k²` in `[0, ∞]`. -/
theorem enorm_sq_eq_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ₑ ^ 2 = ∑ k, ‖v k‖ₑ ^ 2 := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, EuclideanSpace.norm_sq_eq]

/-- `∫ |V(x+z) - V(x)|² dx` is the sum of the same integrals of the components. -/
theorem sum_diffSq_component {d : ℕ} {ι : Type*} [Fintype ι] {V : Rd d → EuclideanSpace ℝ ι}
    (hV : AEStronglyMeasurable V) (z : Rd d) :
    ∑ k, Kinetic.diffSq (fun x => V x k) z = Kinetic.diffSq V z := by
  have hm (k : ι) : AEStronglyMeasurable fun x => V x k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hV
  unfold Kinetic.diffSq
  rw [← lintegral_finsetSum' _ fun k _ => Kinetic.aemeasurable_diff (hm k) z]
  refine lintegral_congr fun x => ?_
  rw [enorm_sq_eq_sum]
  rfl

/-- `∑_j ∫ |V(x + t e_j) - V(x)|² dx ≤ t² ∑_k ∫ |∇V_k|²`. -/
theorem sum_diffSq_le_energy {d n : ℕ} {V : Rd d → Vec n} (hV : MemLp V 2 volume) (t : ℝ) :
    ∑ j, Kinetic.diffSq V (t • ev j) ≤ ‖t‖ₑ ^ 2 * energy V := by
  simp_rw [← sum_diffSq_component hV.aestronglyMeasurable]
  rw [Finset.sum_comm, energy, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [dirichlet_eq (memLp_component hV k)]
  exact Kinetic.sum_diffSq_le_dirichlet_real _ t

/-- If `∑_j ∫ |V(x + t e_j) - V(x)|² dx ≤ t² a` for a sequence of `t ≠ 0` with limit `0`, then the
energy of `V` is at most `a`. -/
theorem energy_le_of_frequently {d n : ℕ} {V : Rd d → Vec n} (hV : MemLp V 2 volume) {a : ℝ≥0∞}
    (h : ∃ᶠ t : ℝ in 𝓝[≠] 0, ∑ j, Kinetic.diffSq V (t • ev j) ≤ ‖t‖ₑ ^ 2 * a) :
    energy V ≤ a := by
  have h1 := Kinetic.tsum_dirichlet_le_of_frequently_real (f := fun k x => V x k)
    (fun k => memLp_component hV k) (a := a) (h.mono fun t ht => by
      rw [tsum_fintype, Finset.sum_comm]
      simpa only [sum_diffSq_component hV.aestronglyMeasurable] using ht)
  rw [tsum_fintype] at h1
  refine le_trans (le_of_eq ?_) h1
  exact Finset.sum_congr rfl fun k _ => dirichlet_eq (memLp_component hV k)

/-- The energy is the best constant for the difference quotients in the coordinate directions. -/
theorem energy_le_iff {d n : ℕ} {V : Rd d → Vec n} (hV : MemLp V 2 volume) {a : ℝ≥0∞} :
    energy V ≤ a ↔ ∀ t : ℝ, ∑ j, Kinetic.diffSq V (t • ev j) ≤ ‖t‖ₑ ^ 2 * a :=
  ⟨fun h t => (sum_diffSq_le_energy hV t).trans (by gcongr),
    fun h => energy_le_of_frequently hV (Eventually.of_forall h).frequently⟩

/-- The energy depends on the class of `V` only. -/
theorem energy_congr {d n : ℕ} {V W : Rd d → Vec n} (hV : MemLp V 2 volume)
    (h : V =ᵐ[volume] W) : energy V = energy W := by
  have hW : MemLp W 2 volume := (memLp_congr_ae h).1 hV
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dirichlet_eq (memLp_component hV k), dirichlet_eq (memLp_component hW k)]
  exact Kinetic.dirichlet_congr (h.mono fun x hx => congrArg (fun v : Vec n => v k) hx)

/-- `∑_j ∫ |f(x + t e_j) - f(x)|² dx ≤ t² ∫ |∇f|²` for real `f`. -/
theorem sum_diffSq_le_dirichlet {d : ℕ} {f : Rd d → ℝ} (hf : MemLp f 2 volume) (t : ℝ) :
    ∑ j, Kinetic.diffSq f (t • ev j) ≤ ‖t‖ₑ ^ 2 * dirichlet f := by
  rw [dirichlet_eq hf]
  exact Kinetic.sum_diffSq_le_dirichlet_real f t

/-- Integration of a pointwise bound of squared differences. -/
theorem diffSq_le_of_sq_le {d : ℕ} {F F₁ F₂ : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] {W : Rd d → F} {U : Rd d → F₁} {V : Rd d → F₂}
    (hU : AEStronglyMeasurable U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x y, ‖W x - W y‖ ^ 2 ≤ a * ‖U x - U y‖ ^ 2 + b * ‖V x - V y‖ ^ 2) (z : Rd d) :
    Kinetic.diffSq W z ≤
      ENNReal.ofReal a * Kinetic.diffSq U z + ENNReal.ofReal b * Kinetic.diffSq V z := by
  unfold Kinetic.diffSq
  rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_add_left' ((Kinetic.aemeasurable_diff hU z).const_mul _)]
  refine lintegral_mono fun x => ?_
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h _ _)

end Determinant
