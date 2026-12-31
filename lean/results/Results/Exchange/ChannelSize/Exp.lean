import Results.Exchange.ChannelSize.Good
import D69N.Foundations.HydrogenTrial

/-! Finite sums of products of exponentials of one-electron functions (part of package B15). -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Results.Exchange
namespace ChanSize

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- `|e^u - e^v| ≤ e^v e^M |u - v|` if `|u - v| ≤ M`. -/
theorem abs_exp_sub_le {u v M : ℝ} (h : |u - v| ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp v * Real.exp M * |u - v| := by
  have e : Real.exp u - Real.exp v = Real.exp v * (Real.exp (u - v) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have key : ∀ t : ℝ, |Real.exp t - 1| ≤ Real.exp |t| * |t| := by
    intro t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp ht))]
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      linarith
    · rw [abs_of_nonpos ht, abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 ht)), neg_sub]
      have h1 := Real.add_one_le_exp t
      have h2 : -t ≤ Real.exp (-t) * -t :=
        le_mul_of_one_le_left (by linarith) (Real.one_le_exp (by linarith))
      linarith
  rw [e, abs_mul, abs_of_pos (Real.exp_pos v), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((key _).trans ?_) (Real.exp_pos v).le
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (abs_nonneg _)

/-- The sum `∑_α K_α ∏_i e^(L_α i (x_i))`. -/
def esum (K : ι → ℝ) (L : ι → Fin n → E3 → ℝ) (x : Pos n) : ℝ :=
  ∑ α, K α * Real.exp (∑ i, L α i (x i))

variable {K : ι → ℝ} {L : ι → Fin n → E3 → ℝ} {C : Fin n → E3}

/-- A common Lipschitz constant of the exponents. -/
theorem esum_lip (hL : ∀ α i, Good C (L α i)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ α (x y : Pos n), |(∑ i, L α i (x i)) - ∑ i, L α i (y i)| ≤ M * dist x y := by
  choose M M0 hM using fun α i => (hL α i).lip
  refine ⟨∑ α, ∑ i, M α i, Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun i _ => M0 α i,
    fun α x y => ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : (∑ i, |L α i (x i) - L α i (y i)|) ≤ (∑ i, M α i) * dist x y := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hM α i _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (M0 α i))
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact Finset.single_le_sum (f := fun β => ∑ i, M β i)
    (fun β _ => Finset.sum_nonneg fun i _ => M0 β i) (Finset.mem_univ α)

/-- The sum changes by at most a multiple of its value over a distance `≤ 1`. -/
theorem esum_step (K0 : ∀ α, 0 ≤ K α) (hL : ∀ α i, Good C (L α i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : Pos n, dist y x ≤ 1 →
      |esum K L y - esum K L x| ≤ D * esum K L x * dist y x := by
  obtain ⟨M, M0, hM⟩ := esum_lip hL
  refine ⟨M * Real.exp M, mul_nonneg M0 (Real.exp_pos _).le, fun x y hxy => ?_⟩
  unfold esum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  have h1 := hM α y x
  have h2 := abs_exp_sub_le (M := M) (h1.trans (mul_le_of_le_one_right M0 hxy))
  rw [← mul_sub, abs_mul, abs_of_nonneg (K0 α)]
  have h3 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (Real.exp_pos (∑ i, L α i (x i))).le (Real.exp_pos M).le)
  refine (mul_le_mul_of_nonneg_left (h2.trans h3) (K0 α)).trans (le_of_eq ?_)
  ring

/-- The sum is nonnegative. -/
theorem esum_nonneg (K0 : ∀ α, 0 ≤ K α) (x : Pos n) : 0 ≤ esum K L x :=
  Finset.sum_nonneg fun α _ => mul_nonneg (K0 α) (Real.exp_pos _).le

/-- The sum is locally Lipschitz. -/
theorem esum_locallyLipschitz (K0 : ∀ α, 0 ≤ K α) (hL : ∀ α i, Good C (L α i)) :
    LocallyLipschitz (esum K L) := by
  obtain ⟨D, D0, hD⟩ := esum_step K0 hL
  intro x
  have S0 := esum_nonneg (L := L) K0 x
  set B : ℝ := D * (esum K L x + D * esum K L x) with hB
  have B0 : 0 ≤ B := mul_nonneg D0 (add_nonneg S0 (mul_nonneg D0 S0))
  refine ⟨B.toNNReal, Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [Metric.mem_ball] at hy hz
  have yz : dist y z ≤ 1 := by
    have := dist_triangle_right y z x
    linarith
  have h1 := hD z y yz
  have h2 := hD x z (by linarith)
  have h3 : esum K L z ≤ esum K L x + D * esum K L x := by
    have h4 := (le_abs_self _).trans h2
    have h5 : D * esum K L x * dist z x ≤ D * esum K L x :=
      mul_le_of_le_one_right (mul_nonneg D0 S0) (by linarith)
    linarith
  rw [Real.coe_toNNReal _ B0, Real.dist_eq]
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 D0) dist_nonneg)

/-- The derivative is bounded by a multiple of the sum. -/
theorem esum_fderiv (K0 : ∀ α, 0 ≤ K α) (hL : ∀ α i, Good C (L α i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Pos n, ‖fderiv ℝ (esum K L) x‖ ≤ D * esum K L x := by
  obtain ⟨D, D0, hD⟩ := esum_step K0 hL
  refine ⟨D, D0, fun x => ?_⟩
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg D0 (esum_nonneg K0 x)) ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [Metric.mem_ball] at hy
  rw [Real.norm_eq_abs, ← dist_eq_norm]
  exact hD x y hy.le

/-- The sum is `C²` where no electron is at a nucleus. -/
theorem esum_contDiffAt (hL : ∀ α i, Good C (L α i)) {x : Pos n} (hx : ∀ i l, x i ≠ C l) :
    ContDiffAt ℝ 2 (esum K L) x := by
  unfold esum
  refine ContDiffAt.sum fun α _ => contDiffAt_const.mul (ContDiffAt.exp ?_)
  refine ContDiffAt.sum fun i _ => ?_
  exact ((hL α i).smooth (x i) (hx i)).comp x (contDiff_apply ℝ (fun _ : Fin n => E3) i).contDiffAt

/-- The sum and its derivative are square integrable if all exponents decay. -/
theorem esum_memLp (K0 : ∀ α, 0 ≤ K α) (hL : ∀ α i, Good C (L α i)) {B : ℝ}
    (hB : ∀ α i y, L α i y ≤ B - ‖y‖ / 2) :
    MemLp (esum K L) 2 volume ∧ MemLp (fun x => ‖fderiv ℝ (esum K L) x‖) 2 volume := by
  set P : Pos n → ℝ := fun x => ∏ i, Real.exp (-‖x i‖) with hP
  have iP : Integrable P := by
    refine Integrable.fintype_prod (f := fun _ (y : E3) => Real.exp (-‖y‖)) fun _ => ?_
    simpa using integrable_exp_neg_mul_norm_sub one_pos (0 : E3)
  set A : ℝ := ∑ α : ι, K α * Real.exp (∑ _i : Fin n, B) with hA
  have bound : ∀ x, esum K L x ^ 2 ≤ A ^ 2 * P x := by
    intro x
    have h1 : esum K L x ≤ A * Real.exp (∑ i, -(‖x i‖ / 2)) := by
      rw [hA, Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ => ?_
      rw [mul_assoc, ← Real.exp_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => ?_)) (K0 α)
      have := hB α i (x i)
      linarith
    have h2 := pow_le_pow_left₀ (esum_nonneg K0 x) h1 2
    have e : Real.exp (∑ i, -(‖x i‖ / 2)) ^ 2 = P x := by
      rw [hP, ← Real.exp_natCast_mul]
      simp only
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rwa [mul_pow, e] at h2
  have cont : Continuous (esum K L) := (esum_locallyLipschitz K0 hL).continuous
  have M1 : MemLp (esum K L) 2 volume := by
    rw [memLp_two_iff_integrable_sq cont.aestronglyMeasurable]
    refine (iP.const_mul (A ^ 2)).mono' (cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bound x
  obtain ⟨D, D0, hD⟩ := esum_fderiv K0 hL
  refine ⟨M1, M1.of_le_mul (c := D) (measurable_fderiv ℝ _).norm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)⟩
  rw [norm_norm, Real.norm_of_nonneg (esum_nonneg K0 x)]
  exact hD x

end ChanSize
end Results.Exchange
