import Results.Exchange.Residence
import Results.Exchange.Repulsion

/-! Shared facts for package B22: the explicit form of `h` far from the nuclei, the function `F`,
and elementary geometry. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Integral

variable {n : ℕ}

/-- `h` as a function of the four distances and of `ξ`, when no star is active. -/
def hex (a rp rq Rp Rq ξ : ℝ) : ℝ :=
  Real.log (frep ξ / frep (2 * a))
    - Real.log ((1 + (Rp - rp + a)) / (1 + 2 * a))
    - Real.log ((1 + (Rq - rq + a)) / (1 + 2 * a))
    + Fpq a (tau (R0 a) rp) (tau (R0 a) rq)

/-- Far from the nuclei the smoothed position is the position itself. -/
theorem star_eq {a : ℝ} (ha : 0 < R0 a) {c y : E3} (h : 2 * R0 a ≤ ‖y - c‖) :
    star a c y = y := by
  have h1 : 1 ≤ ‖y - c‖ / R0 a - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith
  have h2 : sig (‖y - c‖ / R0 a - 1) = 1 := by
    rw [sig, ite_eq_right (by linarith), ite_eq_left h1]
  rw [star, h2, one_smul, add_sub_cancel]

/-- The explicit form of `h` when both moving electrons are far from their nuclei. -/
theorem hfun_eq {C : Fin n → E3} {a : ℝ} {p q : Fin n} {x : Pos n} (ha : 0 < R0 a)
    (hp : 2 * R0 a ≤ ‖x p - C p‖) (hq : 2 * R0 a ≤ ‖x q - C q‖) :
    hfun C a p q x = hex a ‖x p - C p‖ ‖x q - C q‖ ‖x p - C q‖ ‖x q - C p‖
      (‖x q - x p‖ + inner ℝ (x q - x p) (ax C a p q)) := by
  have e1 : stars C a x p = x p := star_eq ha hp
  have e2 : stars C a x q = x q := star_eq ha hq
  simp only [hfun, hex, xiS, slab, e1, e2, xij, ti]

/-! ### The function `F` -/

/-- The part of `F` that depends on `q = τ₁ - τ₂`. -/
def Gf (a q : ℝ) : ℝ := |q| / (2 * a) + 1 / 2 * Real.log (1 - |q| / a)

/-- `F` is the linear part plus `G`. -/
theorem Fpq_eq (a t₁ t₂ : ℝ) : Fpq a t₁ t₂ = -(t₁ + t₂) / (2 * a) + Gf a (t₁ - t₂) := by
  rw [Fpq, Gf, add_assoc]

/-- `G ≤ 0`. -/
theorem Gf_nonpos {a q : ℝ} (ha : 0 < a) (hq : |q| < a) : Gf a q ≤ 0 := by
  have h1 : 0 < 1 - |q| / a := by
    rw [sub_pos, div_lt_one ha]; exact hq
  have h2 := Real.log_le_sub_one_of_pos h1
  have h3 : |q| / (2 * a) = |q| / a / 2 := by ring
  rw [Gf, h3]; linarith

/-- `G(q) = O(q²)`. -/
theorem abs_Gf_le {a q : ℝ} (ha : 0 < a) (hq : |q| ≤ a / 2) : |Gf a q| ≤ q ^ 2 / a ^ 2 := by
  have hq' : |q| < a := lt_of_le_of_lt hq (by linarith)
  set u := |q| / a with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ ha]; linarith
  have h1 : 0 < 1 - u := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith [mul_nonneg (mul_nonneg hu0 hu0) (show (0 : ℝ) ≤ 1 - 2 * u by linarith)]
  have h4 : q ^ 2 / a ^ 2 = u ^ 2 := by rw [hu, div_pow, sq_abs]
  have h5 : |q| / (2 * a) = u / 2 := by rw [hu]; ring
  rw [abs_of_nonpos (Gf_nonpos ha hq'), h4, Gf, h5, ← hu]
  linarith

/-- The derivative of `G`. -/
theorem hasDerivAt_Gf {a q : ℝ} (ha : 0 < a) (hq : |q| < a) :
    HasDerivAt (Gf a) (-q / (2 * a * (a - |q|))) q := by
  have ha' : a ≠ 0 := ha.ne'
  rcases lt_trichotomy q 0 with h | h | h
  · have hq2 : -q < a := by rwa [abs_of_neg h] at hq
    have h1 : 0 < 1 - -q / a := by
      rw [sub_pos, div_lt_one ha]; exact hq2
    have hd : HasDerivAt (fun x => -x / (2 * a) + 1 / 2 * Real.log (1 - -x / a))
        (-1 / (2 * a) + 1 / 2 * (-(-1 / a) / (1 - -q / a))) q :=
      ((hasDerivAt_id q).neg.div_const (2 * a)).add
        (((((hasDerivAt_id q).neg.div_const a).const_sub 1).log h1.ne').const_mul (1 / 2))
    have he : Gf a =ᶠ[𝓝 q] fun x => -x / (2 * a) + 1 / 2 * Real.log (1 - -x / a) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [Gf, abs_of_neg hx]
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    have h3 : a + q ≠ 0 := by
      have : 0 < a + q := by linarith
      exact this.ne'
    have h4 : 1 - -q / a = (a + q) / a := by field_simp; ring
    have h5 : a - |q| = a + q := by rw [abs_of_neg h]; ring
    rw [h4, h5]; field_simp; ring
  · subst h
    have hO : Gf a =O[𝓝 (0 : ℝ)] fun x => ‖x - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (a ^ 2)⁻¹ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos ha)] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      have := abs_Gf_le ha hx.le
      rw [Real.norm_eq_abs, sub_zero, norm_pow, norm_norm, Real.norm_eq_abs, sq_abs,
        inv_mul_eq_div]
      exact this
    have := (hO.hasFDerivAt (𝕜 := ℝ) one_lt_two).hasDerivAt
    simpa using this
  · have hq2 : q < a := by rwa [abs_of_pos h] at hq
    have h1 : 0 < 1 - q / a := by
      rw [sub_pos, div_lt_one ha]; exact hq2
    have hd : HasDerivAt (fun x => x / (2 * a) + 1 / 2 * Real.log (1 - x / a))
        (1 / (2 * a) + 1 / 2 * (-(1 / a) / (1 - q / a))) q :=
      ((hasDerivAt_id q).div_const (2 * a)).add
        (((((hasDerivAt_id q).div_const a).const_sub 1).log h1.ne').const_mul (1 / 2))
    have he : Gf a =ᶠ[𝓝 q] fun x => x / (2 * a) + 1 / 2 * Real.log (1 - x / a) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [Gf, abs_of_pos hx]
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    have h3 : a - q ≠ 0 := (sub_pos.2 hq2).ne'
    have h4 : 1 - q / a = (a - q) / a := by field_simp
    rw [h4, abs_of_pos h]; field_simp; ring

/-! ### Geometry -/

/-- The derivative of the distance along a line. -/
theorem hasDerivAt_norm_line {w : E3} (hw : w ≠ 0) (u : E3) :
    HasDerivAt (fun t : ℝ => ‖w + t • u‖) (inner ℝ w u / ‖w‖) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => w + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
  have h2 := h1.norm_sq.sqrt (by simpa using hw)
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- A point at distance `O(√a)` from the axis, far along it, has `r - |l| = O(1)`. -/
theorem norm_sub_inner_le {e y : E3} (he : ‖e‖ = 1) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hl : d * a / 2 ≤ |inner ℝ y e|) (hp : ‖y - inner ℝ y e • e‖ ≤ √a / d) :
    |inner ℝ y e| ≤ ‖y‖ ∧ ‖y‖ - |inner ℝ y e| ≤ 1 / d ^ 3 := by
  set l := inner ℝ y e with hl'
  have h1 : |l| ≤ ‖y‖ := by
    have := abs_real_inner_le_norm y e
    rwa [he, mul_one] at this
  have h2 : ‖y - l • e‖ ^ 2 = ‖y‖ ^ 2 - |l| ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, ← hl', norm_smul, he, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have h3 : ‖y - l • e‖ ^ 2 ≤ a / d ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rwa [div_pow, Real.sq_sqrt ha.le] at this
  refine ⟨h1, ?_⟩
  have h4 : (‖y‖ - |l|) * (d * a) ≤ a / d ^ 2 := by
    calc (‖y‖ - |l|) * (d * a) ≤ (‖y‖ - |l|) * (‖y‖ + |l|) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = ‖y‖ ^ 2 - |l| ^ 2 := by ring
      _ ≤ a / d ^ 2 := h2 ▸ h3
  have h5 : a / d ^ 2 = 1 / d ^ 3 * (d * a) := by field_simp
  rw [h5] at h4
  exact le_of_mul_le_mul_right h4 (by positivity)

end Results.Exchange.Integral
