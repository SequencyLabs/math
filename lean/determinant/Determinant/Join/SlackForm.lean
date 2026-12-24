/-
The slack of a field with Gram matrix at most one: quadratic form, density and total mass.
-/
module

public import Determinant.Join.Bessel
public import Determinant.Join.Pair
public import Determinant.Slack.States

/-!
# The slack form

For a field `V` in `L²` with `∫ ⟪a, V y⟫² dy ≤ |a|²` the form
`slackForm V w = |w|² - ∫ ⟪w, V y⟫² dy` is not negative.  The slack density of
`Determinant/Slack/States.lean` is `slackDens V x = slackForm V (V x)`, and its integral is
`slackMass V = ∫ |V|² - ∑_{k,l} (∫ V_k V_l)²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n m : ℕ} {V : Rd d → Vec n}

/-! ## The form -/

/-- `|w|² - ∫ ⟪w, V y⟫² dy`. -/
def slackForm (V : Rd d → Vec n) (w : Vec n) : ℝ := ‖w‖ ^ 2 - ∫ y, ⟪w, V y⟫_ℝ ^ 2

/-- The slack density is the slack form at `V x`. -/
theorem slackDens_eq_slackForm (V : Rd d → Vec n) (x : Rd d) :
    slackDens V x = slackForm V (V x) := rfl

/-- The slack form is not negative if the Gram form is at most one. -/
theorem slackForm_nonneg (hG : ∀ a : Vec n, ∫ x, ⟪a, V x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2) (w : Vec n) :
    0 ≤ slackForm V w := sub_nonneg.2 (hG w)

/-- The slack form is at most `|w|²`. -/
theorem slackForm_le (V : Rd d → Vec n) (w : Vec n) : slackForm V w ≤ ‖w‖ ^ 2 :=
  sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

/-- The parallelogram identity for the slack form. -/
theorem slackForm_add_add_slackForm_sub (hV : MemLp V 2 volume) (w₁ w₂ : Vec n) :
    slackForm V (w₁ + w₂) + slackForm V (w₁ - w₂) = 2 * slackForm V w₁ + 2 * slackForm V w₂ := by
  have h1 : (∫ y, ⟪w₁ + w₂, V y⟫_ℝ ^ 2) + ∫ y, ⟪w₁ - w₂, V y⟫_ℝ ^ 2 =
      2 * (∫ y, ⟪w₁, V y⟫_ℝ ^ 2) + 2 * ∫ y, ⟪w₂, V y⟫_ℝ ^ 2 := by
    rw [← integral_add (integrable_inner_field_sq hV _) (integrable_inner_field_sq hV _),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_inner_field_sq hV _).const_mul 2)
        ((integrable_inner_field_sq hV _).const_mul 2)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [inner_add_left, inner_sub_left]
    ring
  have h2 := parallelogram_law_with_norm ℝ w₁ w₂
  unfold slackForm
  linear_combination h2 - h1

/-- The slack form of a sum. -/
theorem slackForm_add_le (hV : MemLp V 2 volume)
    (hG : ∀ a : Vec n, ∫ x, ⟪a, V x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2) (w₁ w₂ : Vec n) :
    slackForm V (w₁ + w₂) ≤ 2 * slackForm V w₁ + 2 * slackForm V w₂ := by
  linarith [slackForm_add_add_slackForm_sub hV w₁ w₂, slackForm_nonneg hG (w₁ - w₂)]

/-- The slack density of a pair field is at most twice the sum of the values of the slack form at
the two parts. -/
theorem slackDens_joinF_le {U : Rd d → Vec n} {Z : Rd d → Vec m} (hU : MemLp U 2 volume)
    (hZ : MemLp Z 2 volume)
    (hG : ∀ w : Vec (n + m), ∫ x, ⟪w, joinF U Z x⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2) (x : Rd d) :
    slackDens (joinF U Z) x ≤ 2 * slackForm (joinF U Z) (joinV (U x) 0) +
      2 * slackForm (joinF U Z) (joinV 0 (Z x)) := by
  have h := slackForm_add_le (memLp_joinF hU hZ) hG (joinV (U x) 0) (joinV 0 (Z x))
  rw [← joinV_eq_add] at h
  exact h

/-! ## The total mass -/

/-- `∫ |V|² - ∑_{k,l} (∫ V_k V_l)²`, the trace of `G - G²` for the Gram matrix `G` of `V`. -/
def slackMass (V : Rd d → Vec n) : ℝ :=
  (∫ x, ‖V x‖ ^ 2) - ∑ k, ∑ l, (∫ x, V x k * V x l) ^ 2

/-- The slack density in coordinates. -/
theorem slackDens_eq_sub_sum (hV : MemLp V 2 volume) (x : Rd d) :
    slackDens V x = ‖V x‖ ^ 2 - ∑ k, ∑ l, V x k * V x l * ∫ y, V y k * V y l := by
  rw [slackDens, integral_sq_inner_eq_sum hV]

/-- The sum in `slackDens_eq_sub_sum` is integrable. -/
theorem integrable_sum_gram (hV : MemLp V 2 volume) :
    Integrable fun x => ∑ k, ∑ l, V x k * V x l * ∫ y, V y k * V y l :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_component_mul hV k l).mul_const _

/-- The slack density is integrable. -/
theorem integrable_slackDens (hV : MemLp V 2 volume) : Integrable (slackDens V) := by
  have h1 : slackDens V =
      fun x => ‖V x‖ ^ 2 - ∑ k, ∑ l, V x k * V x l * ∫ y, V y k * V y l :=
    funext fun x => slackDens_eq_sub_sum hV x
  rw [h1]
  exact hV.norm.integrable_sq.sub (integrable_sum_gram hV)

/-- **The integral of the slack density.** -/
theorem integral_slackDens (hV : MemLp V 2 volume) : ∫ x, slackDens V x = slackMass V := by
  simp_rw [slackDens_eq_sub_sum hV]
  rw [integral_sub hV.norm.integrable_sq (integrable_sum_gram hV), slackMass]
  congr 1
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_component_mul hV k l).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_component_mul hV k l).mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, sq]

/-- A row of the Gram matrix: `∑_l (∫ V_k V_l)² ≤ ∫ V_k²`. -/
theorem sum_gram_sq_le (hV : MemLp V 2 volume)
    (hG : ∀ a : Vec n, ∫ x, ⟪a, V x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2) (k : Fin n) :
    ∑ l, (∫ x, V x k * V x l) ^ 2 ≤ ∫ x, V x k ^ 2 := by
  have h := sum_integral_mul_sq_le hV zero_le_one (fun a => by simpa using hG a)
    (memLp_component hV k)
  rwa [one_mul] at h

/-- The total mass is the sum of the diagonal entries of `G - G²`. -/
theorem slackMass_eq_sum_sub (hV : MemLp V 2 volume) :
    slackMass V = ∑ k, ((∫ x, V x k ^ 2) - ∑ l, (∫ x, V x k * V x l) ^ 2) := by
  rw [slackMass, integral_norm_sq_eq_sum hV, Finset.sum_sub_distrib]

/-- The total mass is not negative. -/
theorem slackMass_nonneg (hV : MemLp V 2 volume)
    (hG : ∀ a : Vec n, ∫ x, ⟪a, V x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2) : 0 ≤ slackMass V := by
  rw [slackMass_eq_sum_sub hV]
  exact Finset.sum_nonneg fun k _ => sub_nonneg.2 (sum_gram_sq_le hV hG k)

/-- For a pair field the second block alone gives a lower bound of the total mass. -/
theorem le_slackMass_joinF {U : Rd d → Vec n} {Z : Rd d → Vec m} (hU : MemLp U 2 volume)
    (hZ : MemLp Z 2 volume)
    (hG : ∀ w : Vec (n + m), ∫ x, ⟪w, joinF U Z x⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2) :
    (∫ x, ‖Z x‖ ^ 2) - ∑ j, ∑ l, (∫ x, Z x j * joinF U Z x l) ^ 2 ≤ slackMass (joinF U Z) := by
  have hW := memLp_joinF hU hZ
  rw [slackMass_eq_sum_sub hW, Fin.sum_univ_add, integral_norm_sq_eq_sum hZ,
    ← Finset.sum_sub_distrib]
  simp only [joinF_natAdd]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sub_nonneg.2 (sum_gram_sq_le hW hG _))

/-- The total mass for a diagonal Gram matrix. -/
theorem slackMass_of_diagonal (hV : MemLp V 2 volume) {lam : Fin n → ℝ}
    (hg : ∀ i j, ∫ x, V x i * V x j = if i = j then lam i else 0) :
    slackMass V = ∑ i, lam i * (1 - lam i) := by
  rw [slackMass_eq_sum_sub hV]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∫ x, V x i ^ 2 = lam i := by
    have h2 := hg i i
    simp only [ite_true] at h2
    rw [← h2]
    exact integral_congr_ae (.of_forall fun x => sq _)
  simp_rw [h1, hg, ite_pow, zero_pow two_ne_zero]
  rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  ring

/-- A rotation does not change the total mass. -/
theorem slackMass_isometry (hV : MemLp V 2 volume) (O : Vec n →ₗᵢ[ℝ] Vec m) :
    slackMass (fun x => O (V x)) = slackMass V := by
  have hO : MemLp (fun x => O (V x)) 2 volume :=
    MemLp.mono hV (O.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable)
      (.of_forall fun x => (O.norm_map _).le)
  rw [← integral_slackDens hO, ← integral_slackDens hV]
  exact integral_congr_ae (.of_forall fun x => slackDens_isometry O V x)

end Determinant
