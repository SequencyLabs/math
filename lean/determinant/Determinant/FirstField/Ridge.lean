/-
Ridge regression: `|L z|` cut at height 2 is a Lipschitz function of the matrix.
-/
module

public import Determinant.FirstField.Field

set_option autoImplicit false

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace Determinant.First

variable {N n : ℕ} {c : Fin n → ℝ} {b : ℝ}

/-- `√c ξ`. -/
abbrev sq (c : Fin n → ℝ) : Vec n →L[ℝ] Vec n := dil fun i => √(c i)

/-- Cauchy-Schwarz for the term `√c ξ`. -/
theorem two_inner_app_sq_le (hc : ∀ i, 0 ≤ c i) (ξ : Vec n) (u : Vec N) (G : Mat N n) :
    2 * ⟪u, app (sq c ξ) G⟫_ℝ ≤ ‖ξ‖ ^ 2 + ∑ i, c i * ⟪col i G, u⟫_ℝ ^ 2 := by
  rw [inner_app, Finset.mul_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dil_apply, real_inner_comm u]
  have h : (√(c i) * ⟪u, col i G⟫_ℝ) ^ 2 = c i * ⟪u, col i G⟫_ℝ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  rw [← h]
  linarith [sq_nonneg (ξ i - √(c i) * ⟪u, col i G⟫_ℝ), two_mul_le_add_sq (ξ i)
    (√(c i) * ⟪u, col i G⟫_ℝ)]

variable (hc : ∀ i, 0 ≤ c i) (hb : 0 < b)
include hc hb

/-- Ridge regression, the inequality. -/
theorem quad_le_ridge (β ξ : Vec n) (G : Mat N n) :
    quad c b β G ≤ ‖ξ‖ ^ 2 + ‖app (β - sq c ξ) G‖ ^ 2 / b := by
  set u := res c b G (app β G) with hu
  have h1 : quad c b β G = ⟪u, app β G⟫_ℝ := real_inner_comm _ _
  have h2 : quad c b β G = ∑ i, c i * ⟪col i G, u⟫_ℝ ^ 2 + b * ‖u‖ ^ 2 :=
    inner_res_eq hc hb G _
  have h3 := two_inner_app_sq_le hc ξ u G
  have h4 : ⟪u, app β G⟫_ℝ = ⟪u, app (β - sq c ξ) G⟫_ℝ + ⟪u, app (sq c ξ) G⟫_ℝ := by
    rw [app_sub, inner_sub_right]; ring
  have h5 : 2 * ⟪u, app (β - sq c ξ) G⟫_ℝ ≤ b * ‖u‖ ^ 2 + ‖app (β - sq c ξ) G‖ ^ 2 / b := by
    have h6 := real_inner_le_norm u (app (β - sq c ξ) G)
    have h7 : b * ‖u‖ ^ 2 + ‖app (β - sq c ξ) G‖ ^ 2 / b =
        2 * (‖u‖ * ‖app (β - sq c ξ) G‖) + (b * ‖u‖ - ‖app (β - sq c ξ) G‖) ^ 2 / b := by
      field_simp; ring
    have : 0 ≤ (b * ‖u‖ - ‖app (β - sq c ξ) G‖) ^ 2 / b := by positivity
    linarith
  linarith

/-- Ridge regression: the value is attained. -/
theorem exists_quad_eq_ridge (β : Vec n) (G : Mat N n) : ∃ ξ : Vec n,
    quad c b β G = ‖ξ‖ ^ 2 + ‖app (β - sq c ξ) G‖ ^ 2 / b := by
  set u := res c b G (app β G) with hu
  set ξ : Vec n := WithLp.toLp 2 fun i => √(c i) * ⟪col i G, u⟫_ℝ with hξ
  have hξi : ∀ i, ξ i = √(c i) * ⟪col i G, u⟫_ℝ := fun _ => rfl
  refine ⟨ξ, ?_⟩
  have h2 : quad c b β G = ∑ i, c i * ⟪col i G, u⟫_ℝ ^ 2 + b * ‖u‖ ^ 2 :=
    inner_res_eq hc hb G _
  have h3 : app (sq c ξ) G = opA c G u := by
    rw [app_apply, opA_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dil_apply, hξi, ← mul_assoc, Real.mul_self_sqrt (hc i)]
  have h4 : opA c G u + b • u = app β G := by rw [← opT_apply]; exact opT_res hc hb G _
  have h5 : app (β - sq c ξ) G = b • u := by rw [app_sub, h3, ← h4, add_sub_cancel_left]
  have h6 : ‖ξ‖ ^ 2 = ∑ i, c i * ⟪col i G, u⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hξi, mul_pow, Real.sq_sqrt (hc i)]
  rw [h5, h2, h6, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  congr 1
  field_simp

/-- `min(|L z|, 2)` as a function of the matrix. -/
def psi (c : Fin n → ℝ) (b : ℝ) (β : Vec n) (G : Mat N n) : ℝ := min √(quad c b β G) 2

/-- One half of the Lipschitz bound. -/
theorem psi_le_add {K : ℝ} (hK : 0 ≤ K) (hcK : ∀ i, c i ≤ K ^ 2) (β : Vec n) (G G' : Mat N n) :
    psi c b β G' ≤ psi c b β G + (‖β‖ + 2 * K) / √b * ‖G - G'‖ := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hl : 0 ≤ (‖β‖ + 2 * K) / √b * ‖G - G'‖ := by positivity
  rcases le_or_gt 2 (√(quad c b β G)) with h | h
  · have : psi c b β G = 2 := min_eq_right h
    rw [this]
    exact (min_le_right _ _).trans (by linarith)
  have hpsi : psi c b β G = √(quad c b β G) := min_eq_left h.le
  rw [hpsi]
  refine (min_le_left _ _).trans ?_
  obtain ⟨ξ, hξ⟩ := exists_quad_eq_ridge hc hb β G
  set v := β - sq c ξ with hv
  have hξ2 : ‖ξ‖ ≤ 2 := by
    have h1 : √(quad c b β G) ^ 2 = quad c b β G := Real.sq_sqrt (quad_nonneg' hc hb β G)
    have h2 : 0 ≤ ‖app v G‖ ^ 2 / b := by positivity
    have h3 := Real.sqrt_nonneg (quad c b β G)
    have h4 := norm_nonneg ξ
    nlinarith
  have hvn : ‖v‖ ≤ ‖β‖ + 2 * K := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    have h1 : ‖sq c ξ‖ ^ 2 ≤ K ^ 2 * ‖ξ‖ ^ 2 :=
      norm_dil_sq_le (fun i => by rw [Real.sq_sqrt (hc i)]; exact hcK i) ξ
    have h2 : ‖sq c ξ‖ ≤ K * ‖ξ‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rwa [mul_pow]
    nlinarith
  set A := √(quad c b β G) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ‖ξ‖ ^ 2 + ‖app v G‖ ^ 2 / b := by
    rw [hA, Real.sq_sqrt (quad_nonneg' hc hb β G), hξ]
  have hb2 : √b ^ 2 = b := Real.sq_sqrt hb.le
  set t := ‖app v G' - app v G‖ / √b with ht
  have ht0 : 0 ≤ t := by positivity
  have htn : t ≤ (‖β‖ + 2 * K) / √b * ‖G - G'‖ := by
    rw [ht, ← map_sub, div_mul_eq_mul_div]
    gcongr
    refine (norm_app_le _ _).trans ?_
    rw [norm_sub_rev, mul_comm]
    gcongr
  refine le_trans ?_ (add_le_add le_rfl htn)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  refine (quad_le_ridge hc hb β ξ G').trans ?_
  set y := ‖app v G‖ / √b with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = ‖app v G‖ ^ 2 / b := by rw [hy, div_pow, hb2]
  have hyA : y ≤ A := by
    refine le_of_sq_le_sq ?_ hA0
    rw [hA2, hy2]
    linarith [sq_nonneg ‖ξ‖]
  have h1 : ‖app v G'‖ / √b ≤ y + t := by
    rw [hy, ht, ← add_div]
    gcongr
    have := norm_add_le (app v G) (app v G' - app v G)
    rwa [add_sub_cancel] at this
  have h2 : ‖app v G'‖ ^ 2 / b ≤ (y + t) ^ 2 := by
    rw [← hb2, ← div_pow]
    gcongr
  have h3 : y * t ≤ A * t := by gcongr
  rw [hy2.symm] at hA2
  change ‖ξ‖ ^ 2 + ‖app v G'‖ ^ 2 / b ≤ _
  nlinarith

/-- **`min(|L z|, 2)` is Lipschitz.** -/
theorem lipschitz_psi {K : ℝ} (hK : 0 ≤ K) (hcK : ∀ i, c i ≤ K ^ 2) (β : Vec n) :
    LipschitzWith (Real.toNNReal ((‖β‖ + 2 * K) / √b)) (psi (N := N) c b β) := by
  refine LipschitzWith.of_le_add_mul _ fun G G' => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_comm, dist_eq_norm]
  exact psi_le_add hc hb hK hcK β G' G

end Determinant.First
