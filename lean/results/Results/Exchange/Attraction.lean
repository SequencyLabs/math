import Results.Exchange.Calculus

/-! Package B10: the attraction coordinate `xij` and the excess `exc`, formulas (4.4) to (4.6). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

namespace Attraction

/-- The unit vector from `c` to `y`. -/
def unit (c y : E3) : E3 := ‖y - c‖⁻¹ • (y - c)

/-- The unit vector has norm one away from `c`. -/
theorem norm_unit {c y : E3} (hy : y ≠ c) : ‖unit c y‖ = 1 := by
  unfold unit
  rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))]

/-- The law of cosines for the two unit vectors. -/
theorem inner_unit {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (hi : y ≠ ci) (hj : y ≠ cj) :
    inner ℝ (unit ci y) (unit cj y)
      = (‖y - ci‖ ^ 2 + ‖y - cj‖ ^ 2 - a ^ 2) / (2 * ‖y - ci‖ * ‖y - cj‖) := by
  have hr : ‖y - ci‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hi)
  have hs : ‖y - cj‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hj)
  have h := norm_sub_sq_real (y - ci) (y - cj)
  rw [sub_sub_sub_cancel_left, norm_sub_rev, hc] at h
  have h' : inner ℝ (y - ci) (y - cj) = (‖y - ci‖ ^ 2 + ‖y - cj‖ ^ 2 - a ^ 2) / 2 := by
    linarith
  unfold unit
  rw [real_inner_smul_left, real_inner_smul_right, h']
  field_simp

/-- The excess is nonnegative. -/
theorem exc_nonneg {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) : 0 ≤ exc ci cj a y := by
  have h := norm_sub_le_norm_sub_add_norm_sub ci y cj
  rw [norm_sub_rev ci y, hc] at h
  unfold exc
  linarith

/-- The excess is at most twice the smaller distance. -/
theorem exc_le {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) :
    exc ci cj a y ≤ 2 * min ‖y - ci‖ ‖y - cj‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub y ci cj
  have h2 := norm_sub_le_norm_sub_add_norm_sub y cj ci
  rw [hc] at h1
  rw [norm_sub_rev cj ci, hc] at h2
  unfold exc
  rcases min_cases ‖y - ci‖ ‖y - cj‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- The attraction coordinate is nonnegative. -/
theorem xij_nonneg {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) : 0 ≤ xij ci cj a y := by
  have h := norm_sub_le_norm_sub_add_norm_sub y cj ci
  rw [norm_sub_rev cj ci, hc] at h
  unfold xij
  linarith

/-- The attraction coordinate is at most `2a`. -/
theorem xij_le {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) : xij ci cj a y ≤ 2 * a := by
  have h := norm_sub_le_norm_sub_add_norm_sub y ci cj
  rw [hc] at h
  unfold xij
  linarith

/-- The attraction coordinate is `C²` away from the two nuclei. -/
theorem contDiffAt_xij {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    ContDiffAt ℝ 2 (xij ci cj a) y :=
  ((Calculus.contDiffAt_dist hj).sub (Calculus.contDiffAt_dist hi)).add contDiffAt_const

/-- The excess is `C²` away from the two nuclei. -/
theorem contDiffAt_exc {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    ContDiffAt ℝ 2 (exc ci cj a) y :=
  ((Calculus.contDiffAt_dist hi).add (Calculus.contDiffAt_dist hj)).sub contDiffAt_const

/-- The gradient of the attraction coordinate. -/
theorem gradient_xij {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    gradient (xij ci cj a) y = unit cj y - unit ci y := by
  have di := (Calculus.contDiffAt_dist hi).differentiableAt (by simp)
  have dj := (Calculus.contDiffAt_dist hj).differentiableAt (by simp)
  unfold unit
  rw [← (Calculus.dist_E3 hi).1, ← (Calculus.dist_E3 hj).1]
  unfold gradient xij
  rw [fderiv_add_const, fderiv_fun_sub dj di, map_sub]

/-- The gradient of the excess. -/
theorem gradient_exc {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    gradient (exc ci cj a) y = unit ci y + unit cj y := by
  have di := (Calculus.contDiffAt_dist hi).differentiableAt (by simp)
  have dj := (Calculus.contDiffAt_dist hj).differentiableAt (by simp)
  unfold unit
  rw [← (Calculus.dist_E3 hi).1, ← (Calculus.dist_E3 hj).1]
  unfold gradient exc
  rw [fderiv_sub_const, fderiv_fun_add di dj, map_add]

/-- The Laplacian of the attraction coordinate. -/
theorem laplacian_xij {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    Laplacian.laplacian (xij ci cj a) y = 2 / ‖y - cj‖ - 2 / ‖y - ci‖ := by
  have di := Calculus.contDiffAt_dist hi
  have dj := Calculus.contDiffAt_dist hj
  have h : xij ci cj a
      = ((fun z : E3 => ‖z - cj‖) - fun z => ‖z - ci‖) + fun _ => a := rfl
  have hsub : ContDiffAt ℝ 2 ((fun z : E3 => ‖z - cj‖) - fun z => ‖z - ci‖) y := dj.sub di
  rw [h, hsub.laplacian_add contDiffAt_const, dj.laplacian_sub di, (Calculus.dist_E3 hi).2,
    (Calculus.dist_E3 hj).2]
  simp

/-- The Laplacian of the excess. -/
theorem laplacian_exc {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    Laplacian.laplacian (exc ci cj a) y = 2 / ‖y - ci‖ + 2 / ‖y - cj‖ := by
  have di := Calculus.contDiffAt_dist hi
  have dj := Calculus.contDiffAt_dist hj
  have h : exc ci cj a
      = ((fun z : E3 => ‖z - ci‖) + fun z => ‖z - cj‖) - fun _ => a := rfl
  have hadd : ContDiffAt ℝ 2 ((fun z : E3 => ‖z - ci‖) + fun z => ‖z - cj‖) y := di.add dj
  rw [h, hadd.laplacian_sub contDiffAt_const, di.laplacian_add dj, (Calculus.dist_E3 hi).2,
    (Calculus.dist_E3 hj).2]
  simp

/-- The square of the gradient of the attraction coordinate. -/
theorem sq_grad_xij {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (hi : y ≠ ci) (hj : y ≠ cj) :
    ‖gradient (xij ci cj a) y‖ ^ 2
      = xij ci cj a y * (2 * a - xij ci cj a y) / (‖y - ci‖ * ‖y - cj‖) := by
  have hr : ‖y - ci‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hi)
  have hs : ‖y - cj‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hj)
  rw [gradient_xij a hi hj, norm_sub_sq_real, norm_unit hi, norm_unit hj, real_inner_comm,
    inner_unit hc hi hj]
  unfold xij
  field_simp
  ring

/-- The square of the gradient of the excess. -/
theorem sq_grad_exc {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (hi : y ≠ ci) (hj : y ≠ cj) :
    ‖gradient (exc ci cj a) y‖ ^ 2
      = exc ci cj a y * (2 * a + exc ci cj a y) / (‖y - ci‖ * ‖y - cj‖) := by
  have hr : ‖y - ci‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hi)
  have hs : ‖y - cj‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hj)
  rw [gradient_exc a hi hj, norm_add_sq_real, norm_unit hi, norm_unit hj, inner_unit hc hi hj]
  unfold exc
  field_simp
  ring

/-- The gradient of the attraction coordinate has norm at most two. -/
theorem norm_grad_xij_le {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    ‖gradient (xij ci cj a) y‖ ≤ 2 := by
  rw [gradient_xij a hi hj]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_unit hi, norm_unit hj]
  norm_num

/-- Seen from two corners of an equilateral triangle, one coordinate `xij` is at least `a/8`. -/
theorem far_two {ci cj ck y : E3} {a : ℝ} (ha : 0 < a) (hij : ‖ci - cj‖ = a)
    (hik : ‖ci - ck‖ = a) (hjk : ‖cj - ck‖ = a) :
    a / 8 ≤ max (xij ci cj a y) (xij ci ck a y) := by
  set m : E3 := (1 / 2 : ℝ) • (cj + ck) with hm
  have h1 : ‖m - ci‖ ≤ 7 / 8 * a := by
    have hp := parallelogram_law_with_norm ℝ (ci - cj) (ci - ck)
    have hd : ci - cj - (ci - ck) = -(cj - ck) := by abel
    have hs : ci - cj + (ci - ck) = -((2 : ℝ) • (m - ci)) := by
      rw [hm]; module
    rw [hd, hs, norm_neg, norm_neg, norm_smul, hij, hik, hjk, Real.norm_ofNat] at hp
    have h0 := norm_nonneg (m - ci)
    nlinarith
  have h2 : ‖y - m‖ ≤ (‖y - cj‖ + ‖y - ck‖) / 2 := by
    have he : y - m = (1 / 2 : ℝ) • ((y - cj) + (y - ck)) := by
      rw [hm]; module
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have := norm_add_le (y - cj) (y - ck)
    linarith
  have h3 := norm_sub_le_norm_sub_add_norm_sub y m ci
  have h4 := le_max_left (xij ci cj a y) (xij ci ck a y)
  have h5 := le_max_right (xij ci cj a y) (xij ci ck a y)
  unfold xij at h4 h5 ⊢
  linarith

end Attraction

open Attraction

/-- (4.4), the attraction logarithm: an exact identity. -/
theorem attr_exact {ci cj y : E3} {a : ℝ} (ha : 0 < a) (hc : ‖ci - cj‖ = a) (hi : y ≠ ci)
    (hj : y ≠ cj) :
    L3 ci (fun z => -Real.log (1 + xij ci cj a z)) y - 1 / ‖y - cj‖
      = -(1 / ‖y - cj‖ * (1 - 1 / (1 + xij ci cj a y))
          * (2 / (1 + xij ci cj a y)
            + exc ci cj a y / (2 * ‖y - ci‖) * (1 - 2 / (1 + xij ci cj a y)))
        + 1 / (1 + xij ci cj a y) / ‖y - ci‖) := by
  have _ := ha
  have hr : ‖y - ci‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hi)
  have hs : ‖y - cj‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hj)
  have hpos : 0 < 1 + xij ci cj a y := by
    have := xij_nonneg (y := y) hc
    linarith
  set k : ℝ → ℝ := fun t => -Real.log (1 + t) with hk
  have hkd : ContDiffAt ℝ 2 k (xij ci cj a y) :=
    ((contDiffAt_const.add contDiffAt_id).log hpos.ne').neg
  have h1 : ∀ t : ℝ, 0 < 1 + t → HasDerivAt k (-(1 + t)⁻¹) t := by
    intro t ht
    have h := (((hasDerivAt_id t).const_add 1).log ht.ne').neg
    simp only [id, one_div] at h
    exact h
  have hd1 : deriv k (xij ci cj a y) = -(1 + xij ci cj a y)⁻¹ := (h1 _ hpos).deriv
  have hd2 : deriv (deriv k) (xij ci cj a y) = ((1 + xij ci cj a y) ^ 2)⁻¹ := by
    have he : deriv k =ᶠ[𝓝 (xij ci cj a y)] fun t => -(1 + t)⁻¹ := by
      have : ∀ᶠ t in 𝓝 (xij ci cj a y), 0 < 1 + t :=
        (continuousAt_const.add continuousAt_id).eventually (eventually_gt_nhds hpos)
      filter_upwards [this] with t ht
      exact (h1 t ht).deriv
    have h := (((hasDerivAt_id (xij ci cj a y)).const_add 1).inv hpos.ne').neg
    rw [he.deriv_eq, show (fun t : ℝ => -(1 + t)⁻¹) = -(fun x => 1 + id x)⁻¹ from rfl, h.deriv]
    simp only [id]
    ring
  obtain ⟨hg, hl⟩ := comp_E3 (k := k) (g := xij ci cj a) hkd (contDiffAt_xij a hi hj)
  have hfun : (fun z => -Real.log (1 + xij ci cj a z)) = fun z => k (xij ci cj a z) := rfl
  have hin : inner ℝ (unit ci y) (gradient (xij ci cj a) y)
      = (‖y - ci‖ ^ 2 + ‖y - cj‖ ^ 2 - a ^ 2) / (2 * ‖y - ci‖ * ‖y - cj‖) - 1 := by
    rw [gradient_xij a hi hj, inner_sub_right, inner_unit hc hi hj,
      real_inner_self_eq_norm_sq, norm_unit hi, one_pow]
  have hsq : ‖(-(1 + xij ci cj a y)⁻¹) • gradient (xij ci cj a) y‖ ^ 2
      = ((1 + xij ci cj a y)⁻¹) ^ 2 * ‖gradient (xij ci cj a) y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  unfold L3
  rw [show ‖y - ci‖⁻¹ • (y - ci) = unit ci y from rfl, hfun, hg, hl, hd1, hd2, hsq,
    real_inner_smul_right, hin, laplacian_xij a hi hj, sq_grad_xij hc hi hj]
  have hxi : xij ci cj a y = ‖y - cj‖ - ‖y - ci‖ + a := rfl
  have hexc : exc ci cj a y = ‖y - ci‖ + ‖y - cj‖ - a := rfl
  rw [hexc]
  rw [hxi] at hpos ⊢
  have hne := hpos.ne'
  field_simp
  ring

/-- The gradients of the attraction coordinate and of the excess. -/
theorem attr_grad {ci cj y : E3} {a : ℝ} (ha : 0 < a) (hc : ‖ci - cj‖ = a) (hi : y ≠ ci)
    (hj : y ≠ cj) :
    ‖gradient (xij ci cj a) y‖ ^ 2
      = 2 * (xij ci cj a y / ‖y - cj‖ * (1 - exc ci cj a y / (2 * ‖y - ci‖))) ∧
    ‖gradient (exc ci cj a) y‖ ^ 2
      = exc ci cj a y * (2 * a + exc ci cj a y) / (‖y - ci‖ * ‖y - cj‖) ∧
    inner ℝ (gradient (exc ci cj a) y) (gradient (xij ci cj a) y) = 0 ∧
    0 ≤ exc ci cj a y ∧ exc ci cj a y ≤ 2 * min ‖y - ci‖ ‖y - cj‖ ∧
    0 ≤ xij ci cj a y ∧ xij ci cj a y ≤ 2 * a ∧
    xij ci cj a y = 2 * ‖y - cj‖ - exc ci cj a y := by
  have _ := ha
  have hr : ‖y - ci‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hi)
  have hs : ‖y - cj‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hj)
  refine ⟨?_, sq_grad_exc hc hi hj, ?_, exc_nonneg hc, exc_le hc, xij_nonneg hc, xij_le hc, ?_⟩
  · rw [sq_grad_xij hc hi hj]
    unfold xij exc
    field_simp
    ring
  · rw [gradient_exc a hi hj, gradient_xij a hi hj, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_unit hi, norm_unit hj, real_inner_comm (unit ci y) (unit cj y)]
    ring
  · unfold xij exc
    ring

/-- (4.6), the lateral function. -/
theorem lateral_exact {ci cj y : E3} {a c : ℝ} (ha : 0 < a) (hc : ‖ci - cj‖ = a) (hi : y ≠ ci)
    (hj : y ≠ cj) :
    L3 ci (fun z => c * exc ci cj a z) y
      = c * (1 - c) * (exc ci cj a y * (2 * a + exc ci cj a y) / (2 * ‖y - ci‖ * ‖y - cj‖))
        - c * (1 / ‖y - ci‖ + 1 / ‖y - cj‖) := by
  have _ := ha
  have hr : ‖y - ci‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hi)
  have hs : ‖y - cj‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hj)
  set k : ℝ → ℝ := fun t => c * t with hk
  have hkd : ContDiffAt ℝ 2 k (exc ci cj a y) := contDiffAt_const.mul contDiffAt_id
  have hd : deriv k = fun _ => c := by
    funext t
    have h := (hasDerivAt_id t).const_mul c
    rw [mul_one] at h
    exact h.deriv
  obtain ⟨hg, hl⟩ := comp_E3 (k := k) (g := exc ci cj a) hkd (contDiffAt_exc a hi hj)
  have hfun : (fun z => c * exc ci cj a z) = fun z => k (exc ci cj a z) := rfl
  have hin : inner ℝ (unit ci y) (gradient (exc ci cj a) y)
      = 1 + (‖y - ci‖ ^ 2 + ‖y - cj‖ ^ 2 - a ^ 2) / (2 * ‖y - ci‖ * ‖y - cj‖) := by
    rw [gradient_exc a hi hj, inner_add_right, inner_unit hc hi hj,
      real_inner_self_eq_norm_sq, norm_unit hi, one_pow]
  have hsq : ‖c • gradient (exc ci cj a) y‖ ^ 2
      = c ^ 2 * ‖gradient (exc ci cj a) y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold L3
  rw [show ‖y - ci‖⁻¹ • (y - ci) = unit ci y from rfl, hfun, hg, hl, hd, deriv_const, hsq,
    real_inner_smul_right, hin, laplacian_exc a hi hj, sq_grad_exc hc hi hj]
  unfold exc
  field_simp
  ring

/-- (4.5), two other nuclei. -/
theorem attr_two {ci cj ck y : E3} {a : ℝ} (ha : 0 < a) (hij : ‖ci - cj‖ = a)
    (hik : ‖ci - ck‖ = a) (hjk : ‖cj - ck‖ = a) (hi : y ≠ ci) (hj : y ≠ cj) (hk : y ≠ ck) :
    a / 8 ≤ max (xij ci cj a y) (xij ci ck a y) ∧
    |inner ℝ (gradient (xij ci cj a) y) (gradient (xij ci ck a) y)|
      / ((1 + xij ci cj a y) * (1 + xij ci ck a y)) ≤ 32 / a := by
  have hfar := far_two (y := y) ha hij hik hjk
  refine ⟨hfar, ?_⟩
  have h1 := xij_nonneg (y := y) hij
  have h2 := xij_nonneg (y := y) hik
  have hN : |inner ℝ (gradient (xij ci cj a) y) (gradient (xij ci ck a) y)| ≤ 4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := mul_le_mul (norm_grad_xij_le a hi hj) (norm_grad_xij_le a hi hk)
      (norm_nonneg _) zero_le_two
    linarith
  have hden : 1 + a / 8 ≤ (1 + xij ci cj a y) * (1 + xij ci ck a y) := by
    have h3 := mul_nonneg h1 h2
    rcases le_max_iff.1 hfar with h | h <;> nlinarith
  have hpos : (0 : ℝ) < 1 + a / 8 := by linarith
  calc _ ≤ 4 / (1 + a / 8) := div_le_div₀ (by norm_num) hN hpos hden
    _ ≤ 32 / a := by
      rw [div_le_div_iff₀ hpos ha]
      linarith

end Results.Exchange
