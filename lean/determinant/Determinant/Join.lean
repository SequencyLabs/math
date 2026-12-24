/-
Real vector fields: pairs, Bessel's inequality, slack, and rotation to a state.
-/
module

public import Determinant.Join.Bessel
public import Determinant.Join.Pair
public import Determinant.Join.SlackForm

/-!
# Fields and states

* `Determinant/Join/Pair.lean`: the pair field `joinF U V`.
* `Determinant/Join/Bessel.lean`: Bessel's inequality `sum_integral_mul_sq_le`.
* `Determinant/Join/SlackForm.lean`: `slackForm`, `slackMass` and their properties.
* `exists_rotation_isState`: a field of length `√ρ` with Gram form at most one is a state after a
  rotation of the target space; the energy, the slack density, the total slack and all inner
  products `⟪W x, W y⟫` do not change.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n : ℕ}

/-- A field of length `√ρ` is in `L²` if `√ρ` is. -/
theorem memLp_of_norm_eq_sqrt {ρ : Rd d → ℝ} (hs : MemLp (fun x => √(ρ x)) 2 volume)
    {W : Rd d → Vec n} (hWm : Measurable W) (hn : ∀ x, ‖W x‖ = √(ρ x)) : MemLp W 2 volume :=
  MemLp.mono hs hWm.aestronglyMeasurable
    (.of_forall fun x => by rw [hn x]; exact le_abs_self _)

/-- The length of the slack field of a field with a diagonal Gram matrix. -/
theorem norm_slack_sq_of_diagonal {W : Rd d → Vec n} (hW : MemLp W 2 volume) {lam : Fin n → ℝ}
    (hg : ∀ i j, ∫ x, W x i * W x j = if i = j then lam i else 0) (h1 : ∀ i, lam i ≤ 1)
    (x : Rd d) : ‖slack lam W x‖ ^ 2 = slackDens W x := by
  rw [slackDens_eq_sum hg hW, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slack_apply, mul_pow, Real.sq_sqrt (sub_nonneg.2 (h1 i))]

/-- **Rotation to a state.** -/
theorem exists_rotation_isState {ρ : Rd d → ℝ} {W : Rd d → Vec n} (hWm : Measurable W)
    (hW : MemLp W 2 volume) (hn : ∀ x, ‖W x‖ = √(ρ x))
    (hG : ∀ a : Vec n, ∫ x, ⟪a, W x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2) :
    ∃ (O : Vec n ≃ₗᵢ[ℝ] Vec n) (lam : Fin n → ℝ), IsState ρ (fun x => O (W x)) lam ∧
      energy (fun x => O (W x)) = energy W ∧
      (∀ x, slackDens W x = ‖slack lam (fun y => O (W y)) x‖ ^ 2) ∧
      slackMass W = ∑ i, lam i * (1 - lam i) ∧
      ∀ x y, ⟪O (W x), O (W y)⟫_ℝ = ⟪W x, W y⟫_ℝ := by
  obtain ⟨O, lam, h1, h2⟩ := exists_rotation hW fun u => by
    simpa only [real_inner_comm u] using hG u
  have hO : MemLp (fun x => O (W x)) 2 volume :=
    MemLp.mono hW (O.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable)
      (.of_forall fun x => (O.norm_map _).le)
  refine ⟨O, lam, ⟨O.continuous.measurable.comp hWm, fun x => (O.norm_map _).trans (hn x), h1,
    fun i => (h2 i).1, fun i => (h2 i).2⟩, energy_isometry hW O.toLinearIsometry, fun x => ?_, ?_,
    fun x y => O.inner_map_map _ _⟩
  · rw [norm_slack_sq_of_diagonal hO h1 (fun i => (h2 i).2)]
    exact (slackDens_isometry O.toLinearIsometry W x).symm
  · rw [← slackMass_of_diagonal hO h1]
    exact (slackMass_isometry hW O.toLinearIsometry).symm

end Determinant
