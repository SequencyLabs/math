/-
Energies of fields with rescaled components, and of a field cut off at a given length.
-/
module

public import Determinant.State
public import Determinant.Tolerance
public import Kinetic.Sanity.WeakGradient

/-!
# Auxiliary fields

* `energy_le_of_sq_le_add`: a bound of squared differences gives a bound of energies.
* `scale a W` has the components `a_i W_i`; `toReal_energy_scale` is its energy.
* `retr R v` is the vector `v`, shortened to the length `R` if it is longer; `norm_retr_sub_sq_le`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n m : ℕ}

/-! ## Two constants -/

/-- `|W x - W y|² ≤ a |U x - U y|² + c |v x - v y|²` for all `x, y` implies
`T(W) ≤ a T(U) + c ∫ |∇v|²`. -/
theorem energy_le_of_sq_le_add {W : Rd d → Vec n} {U : Rd d → Vec m} {v : Rd d → ℝ}
    (hW : MemLp W 2 volume) (hU : MemLp U 2 volume) (hv : MemLp v 2 volume) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ x y, ‖W x - W y‖ ^ 2 ≤ a * ‖U x - U y‖ ^ 2 + c * (v x - v y) ^ 2) :
    energy W ≤ ENNReal.ofReal a * energy U + ENNReal.ofReal c * dirichlet v := by
  refine (energy_le_iff hW).2 fun t => ?_
  calc _ ≤ ∑ j, (ENNReal.ofReal a * Kinetic.diffSq U (t • ev j) +
        ENNReal.ofReal c * Kinetic.diffSq v (t • ev j)) :=
        Finset.sum_le_sum fun j _ => diffSq_le_of_sq_le hU.aestronglyMeasurable ha hc
          (fun x y => by rw [Real.norm_eq_abs, sq_abs]; exact h x y) _
    _ = ENNReal.ofReal a * ∑ j, Kinetic.diffSq U (t • ev j) +
        ENNReal.ofReal c * ∑ j, Kinetic.diffSq v (t • ev j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal a * (‖t‖ₑ ^ 2 * energy U) +
        ENNReal.ofReal c * (‖t‖ₑ ^ 2 * dirichlet v) := by
        gcongr
        exacts [sum_diffSq_le_energy hU t, sum_diffSq_le_dirichlet hv t]
    _ = _ := by ring

/-- The same for the energies as real numbers, with `v = √ρ` for an admissible density `ρ`. -/
theorem toReal_energy_le_of_sq_le_add {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (hρ : Admissible ρ G)
    {W : Rd d → Vec n} {U : Rd d → Vec m} (hW : MemLp W 2 volume) (hU : MemLp U 2 volume)
    (hE : energy U ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, ‖W x - W y‖ ^ 2 ≤ ‖U x - U y‖ ^ 2 + c * (√(ρ x) - √(ρ y)) ^ 2) :
    energy W ≠ ⊤ ∧ (energy W).toReal ≤ (energy U).toReal + c * ∑ j, ∫ x, G j x ^ 2 := by
  have hp : 0 ≤ ∑ j, ∫ x, G j x ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  have h1 : energy W ≤ energy U + ENNReal.ofReal (c * ∑ j, ∫ x, G j x ^ 2) := by
    have h2 := energy_le_of_sq_le_add hW hU hρ.sqrt_memLp zero_le_one hc (by simpa using h)
    rw [ENNReal.ofReal_one, one_mul] at h2
    refine h2.trans ?_
    rw [ENNReal.ofReal_mul hc]
    gcongr
    exact admissible_dirichlet_sqrt_le hρ
  have h3 : energy U + ENNReal.ofReal (c * ∑ j, ∫ x, G j x ^ 2) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hE, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top h3 h1, ?_⟩
  have h4 := ENNReal.toReal_mono h3 h1
  rwa [ENNReal.toReal_add hE ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h4

/-- A linear isometry does not change the energy. -/
theorem energy_isometry {W : Rd d → Vec n} (hW : MemLp W 2 volume) (O : Vec n →ₗᵢ[ℝ] Vec m) :
    energy (fun x => O (W x)) = energy W := by
  have hO : MemLp (fun x => O (W x)) 2 volume :=
    MemLp.mono hW (O.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable)
      (.of_forall fun x => (O.norm_map _).le)
  have h (z : Rd d) : Kinetic.diffSq (fun x => O (W x)) z = Kinetic.diffSq W z :=
    Kinetic.diffSq_isometry O.isometry W z
  refine le_antisymm ((energy_le_iff hO).2 fun t => ?_) ((energy_le_iff hW).2 fun t => ?_)
  · simp_rw [h]
    exact sum_diffSq_le_energy hW t
  · simp_rw [← h]
    exact sum_diffSq_le_energy hO t

/-! ## Rescaled components -/

/-- The field with the components `a_i W_i`. -/
def scale (a : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) : Vec n :=
  WithLp.toLp 2 fun i => a i * W x i

theorem scale_apply (a : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) (i : Fin n) :
    scale a W x i = a i * W x i := rfl

theorem slack_eq_scale (lam : Fin n → ℝ) (W : Rd d → Vec n) :
    slack lam W = scale (fun i => √(1 - lam i)) W := rfl

theorem norm_scale_sq (a : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) :
    ‖scale a W x‖ ^ 2 = ∑ i, a i ^ 2 * W x i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [scale_apply]; ring

theorem measurable_scale (a : Fin n → ℝ) {W : Rd d → Vec n} (hW : Measurable W) :
    Measurable (scale a W) := by
  have h (i : Fin n) : Measurable fun x => W x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hW
  exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
    (Measurable.of_eval fun i => (h i).const_mul (a i))

/-- `∫ |∇(c f)|² = c² ∫ |∇f|²` for a real function `f` in `L²`. -/
theorem dirichlet_const_mul {f : Rd d → ℝ} (hf : MemLp f 2 volume) (c : ℝ) :
    dirichlet (fun x => c * f x) = ENNReal.ofReal (c ^ 2) * dirichlet f := by
  rw [dirichlet_eq hf, dirichlet_eq (hf.const_mul c)]
  have h := Kinetic.dirichlet_const_smul f c
  simp only [smul_eq_mul] at h
  rw [h, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The energy of rescaled components. -/
theorem energy_scale {W : Rd d → Vec n} (hW : MemLp W 2 volume) (a : Fin n → ℝ) :
    energy (scale a W) = ∑ i, ENNReal.ofReal (a i ^ 2) * dirichlet fun x => W x i :=
  Finset.sum_congr rfl fun i _ => dirichlet_const_mul (memLp_component hW i) (a i)

theorem dirichlet_component_ne_top {W : Rd d → Vec n} (hE : energy W ≠ ⊤) (i : Fin n) :
    dirichlet (fun x => W x i) ≠ ⊤ :=
  ENNReal.sum_ne_top.1 hE i (Finset.mem_univ i)

theorem energy_scale_ne_top {W : Rd d → Vec n} (hW : MemLp W 2 volume) (hE : energy W ≠ ⊤)
    (a : Fin n → ℝ) : energy (scale a W) ≠ ⊤ := by
  rw [energy_scale hW]
  exact ENNReal.sum_ne_top.2 fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (dirichlet_component_ne_top hE i)

/-- The energy of rescaled components, as a real number. -/
theorem toReal_energy_scale {W : Rd d → Vec n} (hW : MemLp W 2 volume) (hE : energy W ≠ ⊤)
    (a : Fin n → ℝ) : (energy (scale a W)).toReal =
      ∑ i, a i ^ 2 * (dirichlet fun x => W x i).toReal := by
  rw [energy_scale hW, ENNReal.toReal_sum fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (dirichlet_component_ne_top hE i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem toReal_energy_eq_sum {W : Rd d → Vec n} (hE : energy W ≠ ⊤) :
    (energy W).toReal = ∑ i, (dirichlet fun x => W x i).toReal :=
  ENNReal.toReal_sum fun i _ => dirichlet_component_ne_top hE i

/-! ## Cut-off of the length -/

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector `v`, shortened to the length `R` if it is longer. -/
def retr (R : ℝ) (v : E) : E := (min ‖v‖ R / ‖v‖) • v

theorem norm_retr {R : ℝ} (hR : 0 ≤ R) (v : E) : ‖retr R v‖ = min ‖v‖ R := by
  have h0 : 0 ≤ min ‖v‖ R := le_min (norm_nonneg _) hR
  rw [retr, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne ‖v‖ 0 with h | h
  · rw [h, mul_zero, min_eq_left hR]
  · rw [div_mul_cancel₀ _ h]

theorem abs_inner_retr_le {R : ℝ} (hR : 0 ≤ R) (v u : E) : |⟪retr R v, u⟫_ℝ| ≤ |⟪v, u⟫_ℝ| := by
  have h0 : 0 ≤ min ‖v‖ R := le_min (norm_nonneg _) hR
  rw [retr, real_inner_smul_left, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (min_le_left _ _) (norm_nonneg _))

/-- **The cut-off is Lipschitz** in the vector and in the length:
`|P_R v - P_{R'} v'|² ≤ |v - v'|² + (R - R')²`. -/
theorem norm_retr_sub_sq_le {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R') (v v' : E) :
    ‖retr R v - retr R' v'‖ ^ 2 ≤ ‖v - v'‖ ^ 2 + (R - R') ^ 2 := by
  have hm : |min ‖v‖ R - min ‖v'‖ R'| ≤ max |‖v‖ - ‖v'‖| |R - R'| := abs_min_sub_min_le_max _ _ _ _
  have hm2 : (min ‖v‖ R - min ‖v'‖ R') ^ 2 ≤ (‖v‖ - ‖v'‖) ^ 2 + (R - R') ^ 2 := by
    rw [← sq_abs (min ‖v‖ R - min ‖v'‖ R'), ← sq_abs (‖v‖ - ‖v'‖), ← sq_abs (R - R')]
    rcases le_total |‖v‖ - ‖v'‖| |R - R'| with h | h
    · rw [max_eq_right h] at hm
      nlinarith [abs_nonneg (min ‖v‖ R - min ‖v'‖ R'), sq_nonneg |‖v‖ - ‖v'‖|]
    · rw [max_eq_left h] at hm
      nlinarith [abs_nonneg (min ‖v‖ R - min ‖v'‖ R'), sq_nonneg |R - R'|]
  have h0 : 0 ≤ min ‖v‖ R := le_min (norm_nonneg _) hR
  have h0' : 0 ≤ min ‖v'‖ R' := le_min (norm_nonneg _) hR'
  rw [@norm_sub_sq_real E _ _ (retr R v), @norm_sub_sq_real E _ _ v, norm_retr hR, norm_retr hR']
  rcases eq_or_ne ‖v‖ 0 with hv | hv
  · have : v = 0 := norm_eq_zero.1 hv
    subst this
    have h1 : min ‖(0 : E)‖ R = 0 := by rw [norm_zero, min_eq_left hR]
    simp only [retr, smul_zero, inner_zero_left]
    rw [h1, norm_zero] at hm2 ⊢
    linarith
  rcases eq_or_ne ‖v'‖ 0 with hv' | hv'
  · have : v' = 0 := norm_eq_zero.1 hv'
    subst this
    have h1 : min ‖(0 : E)‖ R' = 0 := by rw [norm_zero, min_eq_left hR']
    simp only [retr, smul_zero, inner_zero_right]
    rw [h1, norm_zero] at hm2 ⊢
    linarith
  -- `⟪v, v'⟫ = |v| |v'| - r`, `r ≥ 0`
  have hvp : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' hv
  have hvp' : 0 < ‖v'‖ := (norm_nonneg v').lt_of_ne' hv'
  set q : ℝ := min ‖v‖ R / ‖v‖ * (min ‖v'‖ R' / ‖v'‖) with hq
  have hq1 : q ≤ 1 := by
    have h1 : min ‖v‖ R / ‖v‖ ≤ 1 := div_le_one_of_le₀ (min_le_left _ _) hvp.le
    have h2 : min ‖v'‖ R' / ‖v'‖ ≤ 1 := div_le_one_of_le₀ (min_le_left _ _) hvp'.le
    have h3 : 0 ≤ min ‖v'‖ R' / ‖v'‖ := by positivity
    calc q ≤ 1 * (min ‖v'‖ R' / ‖v'‖) := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ 1 := by rwa [one_mul]
  have hin : ⟪retr R v, retr R' v'⟫_ℝ = q * ⟪v, v'⟫_ℝ := by
    rw [retr, retr, real_inner_smul_left, real_inner_smul_right, hq]; ring
  have hqm : q * (‖v‖ * ‖v'‖) = min ‖v‖ R * min ‖v'‖ R' := by
    rw [hq]; field_simp
  have hcs := real_inner_le_norm v v'
  rw [hin]
  nlinarith [mul_le_mul_of_nonneg_right hq1 (sub_nonneg.2 hcs)]

end Retraction

end Determinant
