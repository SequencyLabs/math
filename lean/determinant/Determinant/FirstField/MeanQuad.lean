/-
The mean of `|L z|²` is close to one for each unit vector `z`.
-/
module

public import Determinant.FirstField.Field
public import Determinant.Gaussian.Concentration

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

namespace Determinant.First

variable {N n : ℕ} {c : Fin n → ℝ} {b : ℝ}

/-- `q_β` as a double sum over the columns. -/
theorem quad_eq_sum (β : Vec n) (G : Mat N n) : quad c b β G =
    ∑ i, ∑ j, β i * β j * ⟪col i G, res c b G (col j G)⟫_ℝ := by
  rw [quad, app_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right]
  ring

/-- `|g_i| ≤ |G|`. -/
theorem norm_col_le (i : Fin n) (G : Mat N n) : ‖col i G‖ ≤ ‖G‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← sum_norm_col_sq G]
  exact Finset.single_le_sum (f := fun j => ‖col j G‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

variable (hc : ∀ i, 0 ≤ c i) (hb : 0 < b)
include hc hb

/-- `|Ω x| ≤ |x|/b`. -/
theorem norm_res_le (G : Mat N n) (x : Vec N) : ‖res c b G x‖ ≤ ‖x‖ / b := by
  have h1 := norm_res_sq_le hc hb G x
  have h2 := real_inner_le_norm x (res c b G x)
  rw [le_div_iff₀ hb]
  rcases (norm_nonneg (res c b G x)).eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    linarith [h1.trans h2, (by ring : ‖res c b G x‖ * b * ‖res c b G x‖ =
      b * ‖res c b G x‖ ^ 2)]

/-- `⟪g_i, Ω g_j⟫` is integrable. -/
theorem integrable_entry (i j : Fin n) :
    Integrable (fun G : Mat N n => ⟪col i G, res c b G (col j G)⟫_ℝ) (stdGaussian (Mat N n)) := by
  have h1 : Integrable (fun G : Mat N n => ‖G‖ ^ 2) (stdGaussian (Mat N n)) :=
    (integrable_sq_of_lipschitz (E := Mat N n) lipschitzWith_one_norm).integrable_sq
  have h2 := continuous_res (N := N) hc hb
  refine (h1.div_const b).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine ae_of_all _ fun G => ?_
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖col i G‖ * ‖res c b G (col j G)‖ ≤ ‖G‖ * (‖G‖ / b) := by
        gcongr
        · exact norm_col_le i G
        · refine (norm_res_le hc hb G _).trans ?_
          gcongr
          exact norm_col_le j G
    _ = _ := by ring

/-- Different columns are uncorrelated. -/
theorem integral_entry_eq_zero {i j : Fin n} (hij : i ≠ j) :
    ∫ G : Mat N n, ⟪col i G, res c b G (col j G)⟫_ℝ ∂stdGaussian (Mat N n) = 0 := by
  have h2 := continuous_res (N := N) hc hb
  have h := integral_map (μ := stdGaussian (Mat N n)) (flip (N := N) i).continuous.aemeasurable
    (f := fun G : Mat N n => ⟪col i G, res c b G (col j G)⟫_ℝ)
    (Continuous.aestronglyMeasurable (by fun_prop))
  rw [map_flip] at h
  simp only [res_flip, col_flip_self, col_flip_ne hij.symm, inner_neg_left, integral_neg] at h
  linarith

/-- The mean of `q_β`: only the diagonal terms remain. -/
theorem integral_quad (β : Vec n) :
    ∫ G : Mat N n, quad c b β G ∂stdGaussian (Mat N n) =
      ∑ i, β i ^ 2 * ∫ G : Mat N n, ⟪col i G, res c b G (col i G)⟫_ℝ ∂stdGaussian (Mat N n) := by
  simp only [quad_eq_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_entry hc hb i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_entry hc hb i j).const_mul _,
    Finset.sum_eq_single i]
  · rw [integral_const_mul, pow_two]
  · intro j _ hj
    rw [integral_const_mul, integral_entry_eq_zero hc hb hj.symm, mul_zero]
  · simp

/-- `q_β` is integrable. -/
theorem integrable_quad (β : Vec n) :
    Integrable (fun G : Mat N n => quad c b β G) (stdGaussian (Mat N n)) := by
  simp only [quad_eq_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_entry hc hb i j).const_mul _

/-- **The mean of `|L w|²`** for a unit vector `w`. -/
theorem abs_mean_quad_sub_one_le {d : Fin n → ℝ} (hd : ∀ i, d i ^ 2 = 1 + c i) {z : ℝ}
    (hz : 0 ≤ z) (h : ∀ i, ∫⁻ G : Mat N n, ENNReal.ofReal
      |(1 + c i) * ⟪col i G, res c b G (col i G)⟫_ℝ - 1| ∂stdGaussian (Mat N n) ≤
        ENNReal.ofReal z) {w : Vec n} (hw : ‖w‖ = 1) :
    |∫ G : Mat N n, quad c b (dil d w) G ∂stdGaussian (Mat N n) - 1| ≤ z := by
  have hw2 : ∑ i, w i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
  have h1 : ∀ i, |(1 + c i) * ∫ G : Mat N n, ⟪col i G, res c b G (col i G)⟫_ℝ
      ∂stdGaussian (Mat N n) - 1| ≤ z := by
    intro i
    have hI : Integrable (fun G : Mat N n => (1 + c i) * ⟪col i G, res c b G (col i G)⟫_ℝ - 1)
        (stdGaussian (Mat N n)) :=
      ((integrable_entry hc hb i i).const_mul _).sub (integrable_const _)
    have h2 : (1 + c i) * ∫ G : Mat N n, ⟪col i G, res c b G (col i G)⟫_ℝ
        ∂stdGaussian (Mat N n) - 1 =
        ∫ G : Mat N n, ((1 + c i) * ⟪col i G, res c b G (col i G)⟫_ℝ - 1)
          ∂stdGaussian (Mat N n) := by
      rw [integral_sub ((integrable_entry hc hb i i).const_mul _) (integrable_const _),
        integral_const_mul]
      simp
    rw [h2]
    refine (abs_integral_le_integral_abs).trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
      hI.abs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hz (h i)
  rw [integral_quad hc hb]
  have h3 : ∑ i, dil d w i ^ 2 * ∫ G : Mat N n, ⟪col i G, res c b G (col i G)⟫_ℝ
      ∂stdGaussian (Mat N n) - 1 = ∑ i, w i ^ 2 * ((1 + c i) *
        ∫ G : Mat N n, ⟪col i G, res c b G (col i G)⟫_ℝ ∂stdGaussian (Mat N n) - 1) := by
    conv_lhs => rw [← hw2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dil_apply, mul_pow, hd]; ring
  rw [h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i, w i ^ 2 * z := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (w i))]
        exact mul_le_mul_of_nonneg_left (h1 i) (sq_nonneg _)
    _ = z := by rw [← Finset.sum_mul, hw2, one_mul]

end Determinant.First
