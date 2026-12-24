module

public import NextOrder.Fourth.Gauss.LargestEnergy
public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Gauss.ToolsWinding

/-!
# The periods as real integrals

The path of the periods is moved to the real axis.  The point is that in the strip `0 < Im τ ≤ π`
the function `-p` stays in the slit plane (`neg_pp_mem`), so that `S = i √(-p)` with the principal
root is an analytic root of `p` there.  It is continuous up to the real axis if on the part to the
right of the well its boundary value `√p` is taken.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.G3

open NextOrder.Fourth.Gauss

/-! ### `-p` stays in the slit plane -/

theorem pp_re (κ lam : ℝ) (τ : ℂ) : (pp κ lam τ).re =
    lam + κ * τ.re - Real.exp (-τ.re) * (τ.re * Real.cos τ.im + τ.im * Real.sin τ.im) := by
  simp [pp, Complex.exp_re, Complex.exp_im]; ring

theorem pp_im (κ lam : ℝ) (τ : ℂ) : (pp κ lam τ).im =
    κ * τ.im - Real.exp (-τ.re) * (τ.im * Real.cos τ.im - τ.re * Real.sin τ.im) := by
  simp [pp, Complex.exp_re, Complex.exp_im]; ring

theorem pp_ofReal (κ lam x : ℝ) :
    pp κ lam x = ((lam + κ * x - x * Real.exp (-x) : ℝ) : ℂ) := by
  simp [pp]

theorem mul_cos_le_sin {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ Real.pi / 2) :
    t * Real.cos t ≤ Real.sin t := by
  rcases h.lt_or_eq with h1 | h1
  · have h2 := Real.le_tan h0 h1
    have h3 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ h3] at h2
  · rw [h1]; simp

/-- The inequality behind `neg_pp_mem`. -/
theorem core {x t m : ℝ} (ht : 0 < t) (ht' : t < Real.pi) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (h : x * Real.sin t ≤ t * Real.cos t) :
    t * (m * Real.exp (x - m)) <
      m * (t * Real.cos t - x * Real.sin t) + (x ^ 2 + t ^ 2) * Real.sin t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have hs1 := Real.sin_le_one t
  have hpi := Real.pi_lt_d4
  have hpi' := Real.pi_gt_three
  rcases le_total t (Real.pi / 2) with h1 | h1
  · have t2 : t ^ 2 < 5 / 2 := by nlinarith
    have c1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have s1 := (Real.sin_gt_sub_cube ht).le
    have s2 := Real.sin_le ht.le
    have x1 : x ≤ 1 := by
      have := h.trans (mul_cos_le_sin ht.le h1)
      by_contra h2; push Not at h2; nlinarith
    have a1 : t ^ 2 * (t - t ^ 3 / 6) ≤ t ^ 2 * Real.sin t :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg t)
    have a2 : m * t * (1 - t ^ 2 / 2) ≤ m * t * Real.cos t :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    have t3 : 0 < t ^ 3 := by positivity
    -- it is enough to bound the exponential
    suffices H : t * (m * Real.exp (x - m)) < m * t * (1 - t ^ 2 / 2) + t ^ 2 * (t - t ^ 3 / 6) +
        x * (x - m) * Real.sin t by nlinarith
    rcases le_total x 0 with hx | hx
    · have e1 : Real.exp (x - m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e2 : t * (m * Real.exp (x - m)) ≤ t * m := by
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg ht.le hm); linarith
      have e3 : 0 ≤ x * (x - m) * Real.sin t :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hx (by linarith)) hs.le
      nlinarith
    · have e1 : Real.exp (x - m) ≤ 1 + (x - m) + (x - m) ^ 2 := by
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x - m)
          (abs_le.2 ⟨by linarith, by linarith⟩))).2
        linarith
      have e2 : t * (m * Real.exp (x - m)) ≤ t * (m + x * (x - m)) := by
        refine mul_le_mul_of_nonneg_left ?_ ht.le
        nlinarith [mul_le_mul_of_nonneg_left e1 hm, mul_nonneg (sub_nonneg.2 hm1)
          (sq_nonneg (x - m))]
      rcases le_total x m with h2 | h2
      · have e3 : x * (x - m) * t ≤ x * (x - m) * Real.sin t :=
          mul_le_mul_of_nonpos_left s2 (mul_nonpos_of_nonneg_of_nonpos hx (by linarith))
        nlinarith
      · have e3 : x * (x - m) * (t - t ^ 3 / 6) ≤ x * (x - m) * Real.sin t :=
          mul_le_mul_of_nonneg_left s1 (mul_nonneg hx (by linarith))
        have e4 : x * (x - m) ≤ 1 - m := by nlinarith
        have e5 : 0 < 1 - m / 2 - t ^ 2 / 6 - x * (x - m) / 6 := by linarith
        nlinarith [mul_pos t3 e5]
  · have c1 : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    have h2 : x * Real.sin t ≤ 0 := h.trans (mul_nonpos_of_nonneg_of_nonpos ht.le c1)
    have hx : x ≤ 0 := by by_contra h3; push Not at h3; nlinarith [mul_pos h3 hs]
    have e1 : Real.exp (x - m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 : m * Real.exp (x - m) ≤ 1 := by nlinarith [Real.exp_pos (x - m)]
    have e3 : (t * Real.cos t) ^ 2 ≤ (x * Real.sin t) ^ 2 := by
      have := mul_nonpos_of_nonneg_of_nonpos ht.le c1
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (by linarith : x * Real.sin t + t * Real.cos t ≤ 0)]
    have e4 : t ^ 2 ≤ (x ^ 2 + t ^ 2) * Real.sin t * Real.sin t := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    have e5 : (x ^ 2 + t ^ 2) * Real.sin t * Real.sin t ≤ (x ^ 2 + t ^ 2) * Real.sin t :=
      mul_le_of_le_one_right (by positivity) hs1
    have e6 : 0 ≤ m * (t * Real.cos t - x * Real.sin t) := mul_nonneg hm (by linarith)
    nlinarith

/-- `p(m) ≤ 0` for some `m ∈ [0,1]`; the point `m` is in the well. -/
structure Well (κ lam m : ℝ) : Prop where
  hκ : 0 ≤ κ
  hκ1 : κ ≤ 1
  hl : 0 ≤ lam
  hl1 : lam ≤ 1
  hs : 0 < κ + lam
  hm : 0 ≤ m
  hm1 : m ≤ 1
  hp : lam + κ * m - m * Real.exp (-m) ≤ 0

/-- **In the strip `0 < Im τ ≤ π` the function `p` has no value in `[0,∞)`.** -/
theorem neg_pp_mem {κ lam m : ℝ} (H : Well κ lam m) {τ : ℂ} (h0 : 0 < τ.im)
    (h1 : τ.im ≤ Real.pi) : -pp κ lam τ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : (pp κ lam τ).im = 0
  swap
  · right; simpa using hi
  left
  rw [Complex.neg_re, neg_pos]
  have ei := pp_im κ lam τ
  have er := pp_re κ lam τ
  rw [hi] at ei
  have hκ := H.hκ
  generalize τ.re = x at *
  generalize τ.im = t at *
  rcases h1.lt_or_eq with h2 | h2
  swap
  · subst h2
    simp only [Real.sin_pi, Real.cos_pi] at ei
    nlinarith [mul_pos (Real.exp_pos (-x)) h0, mul_nonneg hκ h0.le]
  have h3 : 0 ≤ t * Real.cos t - x * Real.sin t := by
    by_contra h4; push Not at h4
    nlinarith [mul_neg_of_pos_of_neg (Real.exp_pos (-x)) h4, mul_nonneg hκ h0.le]
  have h4 := core h0 h2 H.hm H.hm1 (sub_nonneg.1 h3)
  have h5 := mul_lt_mul_of_pos_left h4 (Real.exp_pos (-x))
  have h6 : Real.exp (-m) = Real.exp (-x) * Real.exp (x - m) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 := mul_le_mul_of_nonneg_left H.hp h0.le
  rw [h6] at h7
  have h8 : t * (pp κ lam τ).re < 0 := by
    rw [er]
    generalize Real.exp (-x) = E at *
    have : t * (κ * m) = m * (E * (t * Real.cos t - x * Real.sin t)) := by
      linear_combination -m * ei
    have h9 : t * (κ * x) = x * (E * (t * Real.cos t - x * Real.sin t)) := by
      linear_combination -x * ei
    nlinarith
  by_contra h9; push Not at h9
  nlinarith [mul_nonneg h0.le h9]

/-- The tangent of the concave function `x e^{-x}`. -/
theorem tangent {x m : ℝ} (hx : x ≤ 1) (hm : 0 ≤ m) :
    m * Real.exp (-m) ≤ Real.exp (-x) * (x + (m - x) * (1 - x)) := by
  have h2 : Real.exp (-m) = Real.exp (-x) * Real.exp (-(m - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(m - x)) * (1 + (m - x)) ≤ 1 := by
    have h4 := Real.add_one_le_exp (m - x)
    have h5 : Real.exp (-(m - x)) * Real.exp (m - x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(m - x))]
  suffices H : m * Real.exp (-(m - x)) ≤ x + (m - x) * (1 - x) by
    rw [h2]; nlinarith [mul_le_mul_of_nonneg_left H (Real.exp_pos (-x)).le]
  have h7 := Real.exp_pos (-(m - x))
  rcases le_total x 0 with h | h
  · have h6 : Real.exp (-(m - x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 (h.trans hm))]
  · have h8 : 0 ≤ x + (m - x) * (1 - x) := by nlinarith [mul_nonneg hm (sub_nonneg.2 hx)]
    have h9 : m ≤ (1 + (m - x)) * (x + (m - x) * (1 - x)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (m - x))]
    calc _ ≤ (1 + (m - x)) * (x + (m - x) * (1 - x)) * Real.exp (-(m - x)) :=
          mul_le_mul_of_nonneg_right h9 h7.le
      _ = Real.exp (-(m - x)) * (1 + (m - x)) * (x + (m - x) * (1 - x)) := by ring
      _ ≤ 1 * (x + (m - x) * (1 - x)) := mul_le_mul_of_nonneg_right h3 h8
      _ = _ := one_mul _

/-- Left of the well `p' < 0` as long as `p > 0`. -/
theorem deriv_neg {κ lam m x : ℝ} (H : Well κ lam m) (hx : x < m)
    (h : 0 < lam + κ * x - x * Real.exp (-x)) : κ - Real.exp (-x) * (1 - x) < 0 := by
  have h1 := tangent (hx.le.trans H.hm1) H.hm
  have h2 := H.hp
  by_contra h3; push Not at h3
  nlinarith [mul_nonneg (sub_nonneg.2 hx.le) h3]

/-- Right of the well `p' > 0` as long as `p > 0`. -/
theorem deriv_pos {κ lam m x : ℝ} (H : Well κ lam m) (hx : m < x)
    (h : 0 < lam + κ * x - x * Real.exp (-x)) : 0 < κ - Real.exp (-x) * (1 - x) := by
  by_contra h3; push Not at h3
  have hx1 : x ≤ 1 := by
    by_contra h4; push Not at h4
    nlinarith [H.hκ, mul_pos (Real.exp_pos (-x)) (sub_pos.2 h4)]
  have h1 := tangent hx1 H.hm
  have h2 := H.hp
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hx.le) h3]

/-- Near the real axis the sign of `Im p` is that of `p'`. -/
theorem im_pp_eq (κ lam : ℝ) (τ : ℂ) : (pp κ lam τ).im =
    τ.im * (κ - Real.exp (-τ.re) * (Real.cos τ.im - τ.re * Real.sinc τ.im)) := by
  rw [pp_im]
  by_cases h : τ.im = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h]; field_simp

theorem eventually_im_pos (κ lam : ℝ) {x : ℝ} (h : 0 < κ - Real.exp (-x) * (1 - x)) :
    ∀ᶠ τ : ℂ in 𝓝 (x : ℂ), 0 < τ.im → 0 < (pp κ lam τ).im := by
  have hc : Continuous fun τ : ℂ =>
      κ - Real.exp (-τ.re) * (Real.cos τ.im - τ.re * Real.sinc τ.im) := by
    have := Real.continuous_sinc; fun_prop
  have := (hc.continuousAt (x := (x : ℂ))).eventually (lt_mem_nhds (a := 0) (by simpa using h))
  filter_upwards [this] with τ h1 h2
  rw [im_pp_eq]; exact mul_pos h2 h1

theorem eventually_im_neg (κ lam : ℝ) {x : ℝ} (h : κ - Real.exp (-x) * (1 - x) < 0) :
    ∀ᶠ τ : ℂ in 𝓝 (x : ℂ), 0 < τ.im → (pp κ lam τ).im < 0 := by
  have hc : Continuous fun τ : ℂ =>
      κ - Real.exp (-τ.re) * (Real.cos τ.im - τ.re * Real.sinc τ.im) := by
    have := Real.continuous_sinc; fun_prop
  have := (hc.continuousAt (x := (x : ℂ))).eventually
    (gt_mem_nhds (show _ < (0 : ℝ) by simpa using h))
  filter_upwards [this] with τ h1 h2
  rw [im_pp_eq]; exact mul_neg_of_pos_of_neg h2 h1

/-! ### Principal roots -/

theorem half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← Complex.cpow_nat_mul]; norm_num

theorem half_ofReal {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = (√x : ℝ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; norm_num

theorem half_neg {x : ℝ} (hx : x ≤ 0) :
    (x : ℂ) ^ (1 / 2 : ℂ) = Complex.I * (-(x : ℂ)) ^ (1 / 2 : ℂ) := by
  rw [Complex.ofReal_cpow_of_nonpos hx, mul_comm]
  congr 1
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
  congr 1; ring

theorem half_re_nonneg (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  by_cases h : z = 0
  · simp [h]
  rw [Complex.cpow_def_of_ne_zero h, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have h1 := Complex.arg_le_pi z
  have h2 := Complex.neg_pi_lt_arg z
  have : (Complex.log z * (1 / 2)).im = z.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [this]; constructor <;> linarith

theorem half_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := (Complex.arg_le_pi z).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hz).1
  have h2 := Complex.neg_pi_lt_arg z
  have : (Complex.log z * (1 / 2)).im = z.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [this]; constructor <;> linarith

theorem half_two_mul (z : ℂ) :
    2 * ((z ^ (1 / 2 : ℂ)).re * (z ^ (1 / 2 : ℂ)).im) = z.im := by
  have := congrArg Complex.im (half_sq z)
  rw [sq, Complex.mul_im] at this; linarith

theorem half_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.I * (-z) ^ (1 / 2 : ℂ) = z ^ (1 / 2 : ℂ) := by
  have h1 : (Complex.I * (-z) ^ (1 / 2 : ℂ)) ^ 2 = (z ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [mul_pow, half_sq, half_sq, Complex.I_sq]; ring
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_right fun h2 => ?_
  have h3 := congrArg Complex.re h2
  have h4 : 0 < (z ^ (1 / 2 : ℂ)).re := half_re_pos (Complex.mem_slitPlane_iff.2 (.inr hz.ne'))
  have h5 : 0 < ((-z) ^ (1 / 2 : ℂ)).re :=
    half_re_pos (Complex.mem_slitPlane_iff.2 (.inr (by simpa using hz.ne')))
  have h6 := half_two_mul (-z)
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h3 h6
  nlinarith

theorem half_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.I * (-z) ^ (1 / 2 : ℂ) = -z ^ (1 / 2 : ℂ) := by
  have h := half_of_im_pos (z := -z) (by simpa using hz)
  rw [neg_neg] at h
  rw [← h, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-! ### The root of `p` on the closed strip -/

/-- The root of `p` on the closed strip `0 ≤ Im τ ≤ π`. -/
noncomputable def SS (κ lam m : ℝ) (τ : ℂ) : ℂ :=
  if τ.im = 0 ∧ m < τ.re then pp κ lam τ ^ (1 / 2 : ℂ) else
    Complex.I * (-pp κ lam τ) ^ (1 / 2 : ℂ)

/-- The closed strip. -/
def strip : Set ℂ := {τ | 0 ≤ τ.im ∧ τ.im ≤ Real.pi}

theorem SS_sq (κ lam m : ℝ) (τ : ℂ) : SS κ lam m τ ^ 2 = pp κ lam τ := by
  unfold SS
  split_ifs
  · exact half_sq _
  · rw [mul_pow, half_sq, Complex.I_sq]; ring

theorem SS_of_im_ne (κ lam m : ℝ) {τ : ℂ} (h : τ.im ≠ 0) :
    SS κ lam m τ = Complex.I * (-pp κ lam τ) ^ (1 / 2 : ℂ) := by simp [SS, h]

theorem SS_right (κ lam : ℝ) {m x : ℝ} (h : m < x) (hp : 0 ≤ lam + κ * x - x * Real.exp (-x)) :
    SS κ lam m x = (√(lam + κ * x - x * Real.exp (-x)) : ℝ) := by
  rw [SS, ite_eq_left (by simpa using h), pp_ofReal, half_ofReal hp]

theorem SS_left (κ lam : ℝ) {m x : ℝ} (h : x ≤ m) (hp : 0 ≤ lam + κ * x - x * Real.exp (-x)) :
    SS κ lam m x = -(√(lam + κ * x - x * Real.exp (-x)) : ℝ) := by
  have h2 := half_neg (neg_nonpos.2 hp)
  rw [Complex.ofReal_neg, neg_neg, half_ofReal hp] at h2
  rw [SS, ite_eq_right (by simpa using h), pp_ofReal, h2, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem SS_well (κ lam m : ℝ) {x : ℝ} (hp : lam + κ * x - x * Real.exp (-x) ≤ 0) :
    SS κ lam m x = Complex.I * (√(-(lam + κ * x - x * Real.exp (-x))) : ℝ) := by
  have h3 : (-pp κ lam x) ^ (1 / 2 : ℂ) =
      (√(-(lam + κ * x - x * Real.exp (-x))) : ℝ) := by
    rw [pp_ofReal, ← Complex.ofReal_neg, half_ofReal (by linarith)]
  unfold SS
  split_ifs with h
  · rw [← h3, pp_ofReal, half_neg hp]
  · rw [h3]

/-- On the axis the imaginary part of the root is `√(-p)₊`. -/
theorem SS_im (κ lam m x : ℝ) :
    (SS κ lam m x).im = √(x * (Real.exp (-x) - κ) - lam) := by
  have e : x * (Real.exp (-x) - κ) - lam = -(lam + κ * x - x * Real.exp (-x)) := by ring
  rw [e]
  rcases le_total (lam + κ * x - x * Real.exp (-x)) 0 with h | h
  · rw [SS_well κ lam m h, Complex.mul_im]; simp
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    rcases lt_or_ge m x with h1 | h1
    · rw [SS_right κ lam h1 h, Complex.ofReal_im]
    · rw [SS_left κ lam h1 h, Complex.neg_im, Complex.ofReal_im, neg_zero]

theorem continuous_pp (κ lam : ℝ) : Continuous (pp κ lam) := by unfold pp; fun_prop

theorem differentiable_pp (κ lam : ℝ) : Differentiable ℂ (pp κ lam) := by unfold pp; fun_prop

/-- Left of the well the root is `-√p`. -/
theorem SS_eventually_left {κ lam m x : ℝ} (H : Well κ lam m) (hx : x < m)
    (h : 0 < lam + κ * x - x * Real.exp (-x)) :
    SS κ lam m =ᶠ[𝓝[strip] (x : ℂ)] fun τ => -pp κ lam τ ^ (1 / 2 : ℂ) := by
  have h1 := eventually_im_neg κ lam (deriv_neg H hx h)
  have h2 : ∀ᶠ τ : ℂ in 𝓝 (x : ℂ), 0 < lam + κ * τ.re - τ.re * Real.exp (-τ.re) :=
    (Continuous.continuousAt (by fun_prop)).eventually (lt_mem_nhds (by simpa using h))
  have h3 : ∀ᶠ τ : ℂ in 𝓝 (x : ℂ), τ.re < m :=
    (Continuous.continuousAt (by fun_prop)).eventually (gt_mem_nhds (by simpa using hx))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    self_mem_nhdsWithin] with τ a1 a2 a3 a4
  rcases a4.1.lt_or_eq with h4 | h4
  · rw [SS_of_im_ne _ _ _ h4.ne', half_of_im_neg (a1 h4)]
  · have e : τ = (τ.re : ℂ) := Complex.ext rfl (by simpa using h4.symm)
    rw [e, SS_left κ lam a3.le a2.le, pp_ofReal, half_ofReal a2.le]

theorem SS_eventually_right {κ lam m x : ℝ} (H : Well κ lam m) (hx : m < x)
    (h : 0 < lam + κ * x - x * Real.exp (-x)) :
    SS κ lam m =ᶠ[𝓝[strip] (x : ℂ)] fun τ => pp κ lam τ ^ (1 / 2 : ℂ) := by
  have h1 := eventually_im_pos κ lam (deriv_pos H hx h)
  have h2 : ∀ᶠ τ : ℂ in 𝓝 (x : ℂ), 0 < lam + κ * τ.re - τ.re * Real.exp (-τ.re) :=
    (Continuous.continuousAt (by fun_prop)).eventually (lt_mem_nhds (by simpa using h))
  have h3 : ∀ᶠ τ : ℂ in 𝓝 (x : ℂ), m < τ.re :=
    (Continuous.continuousAt (by fun_prop)).eventually (lt_mem_nhds (by simpa using hx))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    self_mem_nhdsWithin] with τ a1 a2 a3 a4
  rcases a4.1.lt_or_eq with h4 | h4
  · rw [SS_of_im_ne _ _ _ h4.ne', half_of_im_pos (a1 h4)]
  · have e : τ = (τ.re : ℂ) := Complex.ext rfl (by simpa using h4.symm)
    rw [e, SS_right κ lam a3 a2.le, pp_ofReal, half_ofReal a2.le]

theorem SS_differentiableAt {κ lam m : ℝ} (H : Well κ lam m) {τ : ℂ} (h0 : 0 < τ.im)
    (h1 : τ.im ≤ Real.pi) : DifferentiableAt ℂ (SS κ lam m) τ := by
  have h2 : SS κ lam m =ᶠ[𝓝 τ] fun τ => Complex.I * (-pp κ lam τ) ^ (1 / 2 : ℂ) := by
    filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds h0] with z hz
    exact SS_of_im_ne _ _ _ (ne_of_gt hz)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h2
  exact (((differentiable_pp κ lam τ).neg).cpow_const (neg_pp_mem H h0 h1)).const_mul _

theorem SS_continuousOn {κ lam m : ℝ} (H : Well κ lam m) :
    ContinuousOn (SS κ lam m) strip := by
  intro τ hτ
  rcases hτ.1.lt_or_eq with h0 | h0
  · exact (SS_differentiableAt H h0 hτ.2).continuousAt.continuousWithinAt
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, τ = x := ⟨τ.re, Complex.ext rfl (by simpa using h0.symm)⟩
  have hs : (x : ℂ) ∈ strip := hτ
  have cp : ContinuousAt (pp κ lam) x := (continuous_pp κ lam).continuousAt
  rcases lt_trichotomy (lam + κ * x - x * Real.exp (-x)) 0 with h | h | h
  · -- in the well
    have h2 : ∀ᶠ τ : ℂ in 𝓝 (x : ℂ), lam + κ * τ.re - τ.re * Real.exp (-τ.re) < 0 :=
      (Continuous.continuousAt (by fun_prop)).eventually (gt_mem_nhds (by simpa using h))
    have h3 : SS κ lam m =ᶠ[𝓝 (x : ℂ)] fun τ => Complex.I * (-pp κ lam τ) ^ (1 / 2 : ℂ) := by
      filter_upwards [h2] with τ h2
      unfold SS
      split_ifs with h4
      · have e : τ = (τ.re : ℂ) := Complex.ext rfl (by simpa using h4.1)
        rw [e, pp_ofReal, half_neg h2.le]
      · rfl
    refine (ContinuousAt.congr ?_ h3.symm).continuousWithinAt
    refine continuousAt_const.mul (cp.neg.cpow continuousAt_const ?_)
    rw [Pi.neg_apply, pp_ofReal, Complex.mem_slitPlane_iff]; left
    rw [Complex.neg_re, Complex.ofReal_re]; linarith
  · -- at a zero
    have h1 : SS κ lam m x = 0 := by
      have := SS_sq κ lam m x
      rw [pp_ofReal, h, Complex.ofReal_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [ContinuousWithinAt, h1, tendsto_zero_iff_norm_tendsto_zero]
    have h2 (τ : ℂ) : ‖SS κ lam m τ‖ = √‖pp κ lam τ‖ := by
      rw [← SS_sq κ lam m τ, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    simp only [h2]
    have h3 : Continuous fun τ => √‖pp κ lam τ‖ := (continuous_pp κ lam).norm.sqrt
    have h4 := h3.tendsto (x : ℂ)
    rw [pp_ofReal, h] at h4
    simpa using h4.mono_left nhdsWithin_le_nhds
  · have h5 : pp κ lam x ∈ Complex.slitPlane := by
      rw [pp_ofReal, Complex.mem_slitPlane_iff]; left; rwa [Complex.ofReal_re]
    have h6 : ContinuousAt (fun τ => pp κ lam τ ^ (1 / 2 : ℂ)) x :=
      cp.cpow continuousAt_const h5
    rcases lt_trichotomy x m with h1 | h1 | h1
    · exact h6.neg.continuousWithinAt.congr_of_eventuallyEq_of_mem (SS_eventually_left H h1 h) hs
    · exact absurd H.hp (by rw [← h1]; exact not_le.2 h)
    · exact h6.continuousWithinAt.congr_of_eventuallyEq_of_mem (SS_eventually_right H h1 h) hs

/-! ### The path -/

theorem one_lt_xc {κ lam m : ℝ} (H : Well κ lam m) : 1 < xc κ lam := by
  have h1 : Real.log (κ + lam) ≤ κ + lam - 1 := Real.log_le_sub_one_of_pos H.hs
  have := H.hκ1; have := H.hl1
  unfold xc
  rw [one_div, Real.log_inv]; linarith

theorem pathSet_subset_strip (X : ℝ) : pathSet X ⊆ strip := by
  rintro τ (h | h | h)
  · exact h.2
  · exact ⟨h.1 ▸ Real.pi_pos.le, h.1.le⟩
  · exact h.2

theorem ne_zero_of_mem_pathSet {X : ℝ} (hX : 0 < X) {τ : ℂ} (h : τ ∈ pathSet X) : τ ≠ 0 := by
  rintro rfl
  rcases h with h | h | h
  · exact hX.ne h.1
  · exact Real.pi_pos.ne h.1
  · have := h.1; norm_num at this

theorem mem_right {X y : ℝ} (hy : y ∈ Icc 0 Real.pi) : (X : ℂ) + y * Complex.I ∈ pathSet X :=
  .inl (by simpa using hy)

theorem mem_top {X x : ℝ} (hx : x ∈ Icc (-2) X) : (x : ℂ) + Real.pi * Complex.I ∈ pathSet X :=
  .inr (.inl (by simpa using hx))

theorem mem_left {X y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    (((-2 : ℝ) : ℂ)) + y * Complex.I ∈ pathSet X := .inr (.inr (by simpa using hy))

theorem isPreconnected_pathSet {X : ℝ} (hX : -2 ≤ X) : IsPreconnected (pathSet X) := by
  have hc (A B : Set ℝ) (hA : Convex ℝ A) (hB : Convex ℝ B) :
      IsPreconnected {τ : ℂ | τ.re ∈ A ∧ τ.im ∈ B} :=
    ((hA.linear_preimage Complex.reLm).inter (hB.linear_preimage Complex.imLm)).isPreconnected
  have hp := Real.pi_pos.le
  have h1 := hc {X} (Icc 0 Real.pi) (convex_singleton _) (convex_Icc _ _)
  have h2 := hc (Icc (-2) X) {Real.pi} (convex_Icc _ _) (convex_singleton _)
  have h3 := hc {-2} (Icc 0 Real.pi) (convex_singleton _) (convex_Icc _ _)
  have h4 := (h1.union ((X : ℂ) + Real.pi * Complex.I) (by simp [hp]) (by simp [hX]) h2).union
    (((-2 : ℝ) : ℂ) + Real.pi * Complex.I) (mem_union_right _ (by simp [hX])) (by simp [hp]) h3
  convert h4 using 1
  ext τ
  simp only [pathSet, mem_ofPred, mem_union, mem_singleton_iff]
  tauto

theorem rp_continuousOn {κ lam m : ℝ} (H : Well κ lam m) {X : ℝ} (hX : xc κ lam ≤ X) :
    ContinuousOn (rp κ lam) (pathSet X) := by
  intro τ hτ
  have h0 : τ ≠ 0 := ne_zero_of_mem_pathSet (one_pos.trans ((one_lt_xc H).trans_le hX)) hτ
  have h1 := pp_div_mem_slitPlane H.hκ (H.hκ1.trans one_le_two) H.hl H.hl1 H.hs hX hτ
  have h2 : ContinuousAt (fun τ => pp κ lam τ / τ ^ 2) τ :=
    (continuous_pp κ lam).continuousAt.div (by fun_prop) (pow_ne_zero 2 h0)
  exact (continuousAt_id.mul (h2.cpow continuousAt_const h1)).continuousWithinAt

theorem rp_ne_zero {κ lam m : ℝ} (H : Well κ lam m) {X : ℝ} (hX : xc κ lam ≤ X) {τ : ℂ}
    (hτ : τ ∈ pathSet X) : rp κ lam τ ≠ 0 := by
  have h0 : τ ≠ 0 := ne_zero_of_mem_pathSet (one_pos.trans ((one_lt_xc H).trans_le hX)) hτ
  have h1 := pp_div_mem_slitPlane H.hκ (H.hκ1.trans one_le_two) H.hl H.hl1 H.hs hX hτ
  intro h2
  have h3 := rp_sq κ lam h0
  rw [h2] at h3
  exact Complex.slitPlane_ne_zero h1 (by rw [← h3]; simp)

theorem pp_pos {κ lam m : ℝ} (H : Well κ lam m) {x : ℝ} (hx : xc κ lam ≤ x) :
    0 < lam + κ * x - x * Real.exp (-x) := by
  have h0 := one_pos.trans ((one_lt_xc H).trans_le hx)
  have h1 := re_pp_div_pos H.hκ (H.hκ1.trans one_le_two) H.hl H.hl1 H.hs (τ := x)
    (by simpa using hx) (by simp [Real.pi_pos.le])
  rw [pp_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re] at h1
  exact (div_pos_iff_of_pos_right (by positivity)).1 h1

/-- On the path the root is the root in the definition of the periods. -/
theorem SS_eq_rp {κ lam m : ℝ} (H : Well κ lam m) {X : ℝ} (hX : xc κ lam ≤ X) :
    EqOn (SS κ lam m) (rp κ lam) (pathSet X) := by
  have hX1 := (one_lt_xc H).trans_le hX
  have hX0 := one_pos.trans hX1
  have hp := pp_pos H hX
  refine (isPreconnected_pathSet (by linarith)).eq_of_sq_eq (y := (X : ℂ))
    ((SS_continuousOn H).mono (pathSet_subset_strip X)) (rp_continuousOn H hX) (fun τ hτ => ?_)
    (fun hτ => rp_ne_zero H hX hτ) (.inl (by simp [Real.pi_pos.le])) ?_
  · simp only [Pi.pow_apply]
    rw [SS_sq, rp_sq κ lam (ne_zero_of_mem_pathSet hX0 hτ)]
  · rw [SS_right κ lam (H.hm1.trans_lt hX1) hp.le, rp, pp_ofReal, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, half_ofReal (by positivity), ← Complex.ofReal_mul,
      Real.sqrt_div' _ (sq_nonneg X), Real.sqrt_sq hX0.le]
    congr 1; field_simp

/-! ### Integrals over the path -/

/-- The closed rectangle above the segment `[-2, X]`. -/
def rect (X : ℝ) : Set ℂ := {τ | τ.re ∈ Icc (-2) X ∧ τ.im ∈ Icc 0 Real.pi}

theorem pathSet_subset_rect {X : ℝ} (hX : -2 ≤ X) : pathSet X ⊆ rect X := by
  rintro τ (h | h | h)
  · exact ⟨by rw [h.1]; exact ⟨hX, le_rfl⟩, h.2⟩
  · exact ⟨h.2, by rw [h.1]; exact ⟨Real.pi_pos.le, le_rfl⟩⟩
  · exact ⟨by rw [h.1]; exact ⟨le_rfl, hX⟩, h.2⟩

theorem side_eq_neg {f : ℂ → ℂ} {X : ℝ} (hX : -2 ≤ X) (hc : ContinuousOn f (rect X))
    (hd : ∀ τ : ℂ, τ.re ∈ Ioo (-2) X → τ.im ∈ Ioo 0 Real.pi → DifferentiableAt ℂ f τ) :
    side f X = -∫ x : ℝ in (-2 : ℝ)..X, f x := by
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    ((-2 : ℝ) : ℂ) ((X : ℂ) + Real.pi * Complex.I) ?_ ?_
  · simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at h
    unfold side
    linear_combination h
  · refine hc.mono fun τ hτ => ?_
    simpa [Complex.mem_reProdIm, uIcc_of_le hX, uIcc_of_le Real.pi_pos.le, rect] using hτ
  · intro τ hτ
    simp only [Complex.mem_reProdIm, Complex.ofReal_im, Complex.ofReal_re, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add, min_eq_left hX, max_eq_right hX,
      min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hτ
    exact (hd τ hτ.1 hτ.2).differentiableWithinAt

theorem side_congr {f g : ℂ → ℂ} {X : ℝ} (hX : -2 ≤ X) (h : EqOn f g (pathSet X)) :
    side f X = side g X := by
  have hp := Real.pi_pos.le
  unfold side
  congr 1
  · congr 1
    · congr 1
      exact intervalIntegral.integral_congr fun y hy => h (mem_right (by rwa [uIcc_of_le hp] at hy))
    · exact intervalIntegral.integral_congr fun y hy => h (mem_top (by rwa [uIcc_of_le hX] at hy))
  · congr 1
    exact intervalIntegral.integral_congr fun y hy => h (mem_left (by rwa [uIcc_of_le hp] at hy))

theorem side_add_mul {f g : ℂ → ℂ} {X : ℝ} (c : ℂ) (hX : -2 ≤ X) (hf : ContinuousOn f (pathSet X))
    (hg : ContinuousOn g (pathSet X)) :
    side (fun τ => f τ + c * g τ) X = side f X + c * side g X := by
  have hp := Real.pi_pos.le
  have h1 (f : ℂ → ℂ) (hf : ContinuousOn f (pathSet X)) :
      IntervalIntegrable (fun y : ℝ => f (X + y * Complex.I)) volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable (hf.comp (by fun_prop) fun y hy => ?_)
    exact mem_right (by rwa [uIcc_of_le hp] at hy)
  have h2 (f : ℂ → ℂ) (hf : ContinuousOn f (pathSet X)) :
      IntervalIntegrable (fun x : ℝ => f (x + Real.pi * Complex.I)) volume (-2) X := by
    refine ContinuousOn.intervalIntegrable (hf.comp (by fun_prop) fun y hy => ?_)
    exact mem_top (by rwa [uIcc_of_le hX] at hy)
  have h3 (f : ℂ → ℂ) (hf : ContinuousOn f (pathSet X)) :
      IntervalIntegrable (fun y : ℝ => f (((-2 : ℝ) : ℂ) + y * Complex.I)) volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable (hf.comp (by fun_prop) fun y hy => ?_)
    exact mem_left (by rwa [uIcc_of_le hp] at hy)
  unfold side
  rw [intervalIntegral.integral_add (h1 f hf) ((h1 g hg).const_mul c),
    intervalIntegral.integral_add (h2 f hf) ((h2 g hg).const_mul c),
    intervalIntegral.integral_add (h3 f hf) ((h3 g hg).const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- The argument of `τ - u` changes by `π` along the path. -/
theorem side_inv {u X : ℝ} (hu : -2 < u) (hX : u < X) :
    (side (fun τ => (τ - u)⁻¹) X).im = Real.pi := by
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have h1 := integral_inv_ver (u := u) (a := X) (c := 0) (e := Real.pi) (-Complex.I) hI
    fun y _ => Complex.mem_slitPlane_iff.2 (.inr (by simpa [sub_eq_zero] using hX.ne))
  have h2 := integral_inv_hor (u := u) (a := -2) (b := X) (s := Real.pi) (-Complex.I) hI
    fun y => Complex.mem_slitPlane_iff.2 (.inl (by simp [Real.pi_pos]))
  have h3 := integral_inv_ver (u := u) (a := -2) (c := 0) (e := Real.pi) (-Complex.I) hI
    fun y _ => Complex.mem_slitPlane_iff.2 (.inr
      (by simpa [add_eq_zero_iff_eq_neg] using hu.ne'))
  have e1 : (Complex.log (-Complex.I * ((((-2 : ℝ) : ℂ)) + ((0 : ℝ) : ℂ) * Complex.I - u))).im =
      Real.pi / 2 := by
    have : -Complex.I * ((((-2 : ℝ) : ℂ)) + ((0 : ℝ) : ℂ) * Complex.I - u) =
        ((u + 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.log_im, Complex.arg_ofReal_mul (by linarith), Complex.arg_I]
  have e2 : (Complex.log (-Complex.I * ((X : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - u))).im =
      -(Real.pi / 2) := by
    have : -Complex.I * ((X : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - u) =
        ((X - u : ℝ) : ℂ) * -Complex.I := by push_cast; ring
    rw [this, Complex.log_im, Complex.arg_ofReal_mul (by linarith), Complex.arg_neg_I]
  unfold side
  rw [h1, h2, h3]
  simp only [Complex.sub_im] at *
  rw [e1, e2]; ring

/-! ### The real integral -/

/-- Quotient with a removable singularity. -/
theorem continuousWithinAt_quot {g h : ℂ → ℂ} {s : Set ℂ} {u : ℂ} (hu : u ∈ s)
    (hd : DifferentiableAt ℂ h u) (he : ∀ᶠ τ in 𝓝[s] u, τ ≠ u → g τ = h τ) :
    ContinuousWithinAt (fun τ => if τ = u then deriv h u else (g τ - h u) / (τ - u)) s u := by
  have h1 : ContinuousWithinAt (dslope h u) s u :=
    (continuousAt_dslope_same.2 hd).continuousWithinAt
  refine h1.congr_of_eventuallyEq_of_mem ?_ hu
  filter_upwards [he] with τ h2
  split_ifs with h3
  · rw [h3, dslope_same]
  · rw [dslope_of_ne _ h3, slope_def_field, h2 h3]

theorem im_mul_of_real {z w : ℂ} (h : z.im = 0) : (z * w).im = z.re * w.im := by
  rw [Complex.mul_im, h, zero_mul, add_zero]

theorem eq_re_of_real {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h)

/-- **The contour integral over the path is an integral over the segment `[-2, X]`.** -/
theorem perAt_real {κ lam m : ℝ} (H : Well κ lam m) (hm : 0 < m) (hl : 0 < lam) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hF' : ∀ x : ℝ, (F x).im = 0) {X : ℝ} (hX : xc κ lam ≤ X) :
    perAt (fun τ => F τ * rp κ lam τ) X =
      -(∫ x : ℝ in (-2 : ℝ)..X, (F x).re * √(x * (Real.exp (-x) - κ) - lam) / (2 * x)) / Real.pi -
        (F 0).re * √lam / 2 := by
  have hX1 := (one_lt_xc H).trans_le hX
  have hX2 : -2 ≤ X := by linarith
  have p0 : 0 < lam + κ * 0 - 0 * Real.exp (-0) := by simpa using hl
  have sub : rect X ⊆ strip := fun τ h => h.2
  -- the function with the pole at `0` removed
  set h : ℂ → ℂ := fun τ => F τ * -pp κ lam τ ^ (1 / 2 : ℂ) / 2 with hh
  set g : ℂ → ℂ := fun τ => F τ * SS κ lam m τ / 2 with hg
  have hgh : g =ᶠ[𝓝[rect X] ((0 : ℝ) : ℂ)] h := by
    have h1 := (SS_eventually_left H hm p0).filter_mono (nhdsWithin_mono _ sub)
    filter_upwards [h1] with τ h2
    simp only [hg, hh, h2]
  have hd : DifferentiableAt ℂ h ((0 : ℝ) : ℂ) := by
    have h1 : pp κ lam ((0 : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [pp_ofReal, Complex.mem_slitPlane_iff]; left; rwa [Complex.ofReal_re]
    exact (hF.differentiableAt.mul ((differentiable_pp κ lam _).cpow_const h1).neg).div_const 2
  have hc0 : h ((0 : ℝ) : ℂ) = ((-((F 0).re * √lam / 2) : ℝ) : ℂ) := by
    simp only [hh]
    rw [pp_ofReal, half_ofReal p0.le, Complex.ofReal_zero, eq_re_of_real (z := F 0)
      (by simpa using hF' 0)]
    push_cast; simp; ring
  set G : ℂ → ℂ := fun τ => if τ = ((0 : ℝ) : ℂ) then deriv h ((0 : ℝ) : ℂ) else
    (g τ - h ((0 : ℝ) : ℂ)) / (τ - ((0 : ℝ) : ℂ)) with hG
  have cg : ContinuousOn g (rect X) :=
    ((hF.continuous.continuousOn).mul ((SS_continuousOn H).mono sub)).div_const 2
  have cG : ContinuousOn G (rect X) := by
    intro τ hτ
    by_cases h0 : τ = ((0 : ℝ) : ℂ)
    · rw [h0] at hτ ⊢
      exact continuousWithinAt_quot hτ hd (hgh.mono fun _ h _ => h)
    · have h1 : (fun τ => (g τ - h ((0 : ℝ) : ℂ)) / (τ - ((0 : ℝ) : ℂ))) =ᶠ[𝓝[rect X] τ] G := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with z hz
        exact (ite_eq_right hz).symm
      refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem ?_ h1.symm hτ
      exact ((cg τ hτ).sub continuousWithinAt_const).div (by fun_prop) (sub_ne_zero.2 h0)
  have dG (τ : ℂ) (_ : τ.re ∈ Ioo (-2) X) (h2 : τ.im ∈ Ioo 0 Real.pi) :
      DifferentiableAt ℂ G τ := by
    have h0 : τ ≠ ((0 : ℝ) : ℂ) := by rintro rfl; exact h2.1.ne (by simp)
    have h1 : (fun τ => (g τ - h ((0 : ℝ) : ℂ)) / (τ - ((0 : ℝ) : ℂ))) =ᶠ[𝓝 τ] G := by
      filter_upwards [isOpen_ne.mem_nhds h0] with z hz
      exact (ite_eq_right hz).symm
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1.symm
    have h3 := SS_differentiableAt H h2.1 h2.2.le
    exact (((hF.differentiableAt.mul h3).div_const 2).sub_const _).div (by fun_prop)
      (sub_ne_zero.2 h0)
  -- the integrand on the path
  have e1 : side (fun τ => F τ * rp κ lam τ / (2 * τ)) X =
      side G X + h ((0 : ℝ) : ℂ) * side (fun τ => (τ - ((0 : ℝ) : ℂ))⁻¹) X := by
    rw [← side_add_mul _ hX2 (cG.mono (pathSet_subset_rect hX2))]
    · refine side_congr hX2 fun τ hτ => ?_
      have h0 := ne_zero_of_mem_pathSet (one_pos.trans hX1) hτ
      have h1 : τ ≠ ((0 : ℝ) : ℂ) := by simpa using h0
      simp only [hG, hg, ite_eq_right h1, SS_eq_rp H hX hτ]
      rw [Complex.ofReal_zero, sub_zero]; field_simp; ring
    · intro τ hτ
      have h0 := ne_zero_of_mem_pathSet (one_pos.trans hX1) hτ
      exact (ContinuousAt.inv₀ (by fun_prop) (by simpa using h0)).continuousWithinAt
  have hi : IntervalIntegrable (fun x : ℝ => G x) volume (-2) X := by
    refine ContinuousOn.intervalIntegrable (cG.comp (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le hX2] at hx
    exact ⟨by simpa using hx, by simp [Real.pi_pos.le]⟩
  have e2 : (∫ x : ℝ in (-2 : ℝ)..X, G x).im =
      ∫ x : ℝ in (-2 : ℝ)..X, (F x).re * √(x * (Real.exp (-x) - κ) - lam) / (2 * x) := by
    have h1 := Complex.imCLM.intervalIntegral_comp_comm hi
    simp only [Complex.imCLM_apply] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx _
    have h2 : (x : ℂ) ≠ ((0 : ℝ) : ℂ) := by simpa using hx
    simp only [hG, ite_eq_right h2]
    rw [hc0, ← Complex.ofReal_sub, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im]
    simp only [hg]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, im_mul_of_real (hF' x),
      SS_im]
    field_simp; ring
  unfold perAt
  rw [e1, side_eq_neg hX2 cG dG, hc0, Complex.add_im, Complex.neg_im, e2,
    im_mul_of_real (Complex.ofReal_im _), Complex.ofReal_re,
    side_inv (by norm_num) (one_pos.trans hX1)]
  generalize (∫ x : ℝ in (-2 : ℝ)..X,
    (F x).re * √(x * (Real.exp (-x) - κ) - lam) / (2 * x)) = J
  have := Real.pi_pos
  field_simp; ring

theorem well_of_point {κ lam m : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ lam) (hs : 0 < κ + lam) (hm : 0 < m)
    (hm1 : m ≤ 1) (hp : lam + κ * m - m * Real.exp (-m) ≤ 0) : Well κ lam m := by
  have h1 : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨hκ, ?_, hl, ?_, hs, hm.le, hm1, hp⟩
  · by_contra h; push Not at h
    nlinarith [mul_pos hm (sub_pos.2 (h1.trans_lt h))]
  · nlinarith [mul_nonneg hκ hm.le]

theorem exists_well {κ lam : ℝ} (hκ : 0 ≤ κ) (hl : 0 < lam) (h : κ < kmax lam) :
    ∃ m, 0 < m ∧ Well κ lam m ∧ lam + κ * m - m * Real.exp (-m) < 0 := by
  obtain ⟨τ, h0, h1⟩ := exists_pp_neg h
  rcases le_total τ 1 with h2 | h2
  · exact ⟨τ, h0, well_of_point hκ hl.le (by linarith) h0 h2 h1.le, h1⟩
  · have h3 := mul_exp_neg_le τ
    have h4 : lam + κ * 1 - 1 * Real.exp (-1) < 0 := by nlinarith
    exact ⟨1, one_pos, well_of_point hκ hl.le (by linarith) one_pos le_rfl h4.le, h4⟩

/-- The substitution `x = e^{2y}`. -/
theorem integral_line {ψ : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X) (h0 : ∀ x ≤ 0, ψ x = 0)
    (h1 : ∀ x, X ≤ x → ψ x = 0) :
    ∫ x : ℝ in (-2 : ℝ)..X, ψ x / (2 * x) = ∫ y : ℝ, ψ (Real.exp (2 * y)) := by
  have e1 : ∫ x in Ioc (-2) X, ψ x / (2 * x) = ∫ x, ψ x / (2 * x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rcases le_or_gt x 0 with h2 | h2
    · rw [h0 x h2, zero_div]
    · rw [h1 x ?_, zero_div]
      by_contra h3; push Not at h3
      exact hx ⟨by linarith, h3.le⟩
  have e2 : ∫ x in Ioi 0, ψ x / (2 * x) = ∫ x, ψ x / (2 * x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [h0 x (by simpa using hx), zero_div]
  have hi : (fun y : ℝ => Real.exp (2 * y)) '' univ = Ioi 0 := by
    ext x
    simp only [image_univ, mem_range, mem_Ioi]
    refine ⟨?_, fun hx => ⟨Real.log x / 2, ?_⟩⟩
    · rintro ⟨y, rfl⟩; exact Real.exp_pos _
    · rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hx]
  rw [intervalIntegral.integral_of_le (by linarith), e1, ← e2, ← hi,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f' := fun y => Real.exp (2 * y) * 2) (fun y _ => ?_) (fun a _ b _ h => ?_),
    Measure.restrict_univ]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have := Real.exp_pos (2 * y)
    simp only [smul_eq_mul]
    rw [abs_of_pos (by positivity)]; field_simp
  · exact (((hasDerivAt_id y).const_mul 2).exp.congr_deriv (by simp)).hasDerivWithinAt
  · have := Real.exp_injective h; linarith

theorem sqrt_eq_zero_left {κ lam x : ℝ} (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hx : x ≤ 0) :
    √(x * (Real.exp (-x) - κ) - lam) = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos ?_
  have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
  nlinarith [mul_nonneg (neg_nonneg.2 hx) (by linarith : 0 ≤ Real.exp (-x) - κ)]

theorem sqrt_eq_zero_right {κ lam m x : ℝ} (H : Well κ lam m) (hx : xc κ lam ≤ x) :
    √(x * (Real.exp (-x) - κ) - lam) = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos ?_
  have := pp_pos H hx
  linarith

/-- F3 with the point in the well as a hypothesis; the bottom of the well is included. -/
theorem per_real_of_well {κ lam m : ℝ} (H : Well κ lam m) (hm : 0 < m) (hl : 0 < lam) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hF' : ∀ x : ℝ, (F x).im = 0) :
    per κ lam (fun τ => F τ * rp κ lam τ) =
      -(∫ y : ℝ, (F (Real.exp (2 * y) : ℝ)).re *
        √(Real.exp (2 * y) * (Real.exp (-Real.exp (2 * y)) - κ) - lam)) / Real.pi -
        (F 0).re * √lam / 2 := by
  unfold per
  rw [perAt_real H hm hl hF hF' le_rfl, integral_line
    (ψ := fun x => (F x).re * √(x * (Real.exp (-x) - κ) - lam))
    (one_pos.trans (one_lt_xc H)).le (fun x hx => ?_) fun x hx => ?_]
  · simp only [sqrt_eq_zero_left H.hκ1 H.hl hx, mul_zero]
  · simp only [sqrt_eq_zero_right H hx, mul_zero]

/-- The action as an integral over a segment. -/
theorem act_segment {κ lam m : ℝ} (H : Well κ lam m) (hm : 0 < m) (hl : 0 < lam) {X : ℝ}
    (hX : xc κ lam ≤ X) :
    act κ lam = (∫ x : ℝ in (-2 : ℝ)..X, √(x * (Real.exp (-x) - κ) - lam) / x) /
      (2 * Real.pi) := by
  have h1 := perAt_eq_per 0 0 1 H.hκ (H.hκ1.trans one_le_two) H.hl H.hl1 H.hs hX
  have h2 : mono 0 0 1 κ lam = fun τ => (1 : ℂ) * rp κ lam τ := by
    funext τ; simp [mono]
  have h3 := perAt_real H hm hl (F := fun _ => 1) (differentiable_const _) (by simp) hX
  rw [act_eq, ← h1, h2, h3]
  have h4 : ∫ x : ℝ in (-2 : ℝ)..X, (1 : ℂ).re * √(x * (Real.exp (-x) - κ) - lam) / (2 * x) =
      (∫ x : ℝ in (-2 : ℝ)..X, √(x * (Real.exp (-x) - κ) - lam) / x) / 2 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.one_re, one_mul]; rw [mul_comm 2 x, div_div]
  rw [h4, Complex.one_re]
  have := Real.pi_pos
  field_simp; ring

theorem act_real_of_well {κ lam m : ℝ} (H : Well κ lam m) (hm : 0 < m) (hl : 0 < lam) :
    act κ lam = (∫ y : ℝ,
      √(Real.exp (2 * y) * (Real.exp (-Real.exp (2 * y)) - κ) - lam)) / Real.pi := by
  have h1 := per_real_of_well H hm hl (F := fun _ => -1) (differentiable_const _) (by simp)
  simp only [neg_mul, one_mul, Complex.neg_re, Complex.one_re, integral_neg] at h1
  unfold act
  rw [h1]; ring

end NextOrder.Fourth.G3

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G3

/-- F3.  **The contour integral is the real integral**, for every entire factor `F` that is real on
the real axis.  The last term comes from the pole of `1/τ` at `0`, where `√p = -√λ`. -/
theorem per_real {κ lam : ℝ} (hκ : 0 ≤ κ) (hl : 0 < lam) (h : κ < kmax lam) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hF' : ∀ x : ℝ, (F x).im = 0) :
    per κ lam (fun τ => F τ * rp κ lam τ) =
      -(∫ y : ℝ, (F (Real.exp (2 * y) : ℝ)).re *
        √(Real.exp (2 * y) * (Real.exp (-Real.exp (2 * y)) - κ) - lam)) / Real.pi -
        (F 0).re * √lam / 2 := by
  obtain ⟨m, hm, H, _⟩ := exists_well hκ hl h
  exact per_real_of_well H hm hl hF hF'

/-- F3 for `F = -1`: the radial action. -/
theorem act_real {κ lam : ℝ} (hκ : 0 ≤ κ) (hl : 0 < lam) (h : κ < kmax lam) :
    act κ lam = (∫ y : ℝ,
      √(Real.exp (2 * y) * (Real.exp (-Real.exp (2 * y)) - κ) - lam)) / Real.pi := by
  obtain ⟨m, hm, H, _⟩ := exists_well hκ hl h
  exact act_real_of_well H hm hl

end NextOrder.Fourth.Gauss
