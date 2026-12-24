module

public import NextOrder.Fourth.Gauss.ToolsPath

/-!
# The root on the path (Q1)

`p = λ + κ τ - τ e^{-τ}` on the path `X → X + πi → -2 + πi → -2`: the quotient `p/τ²` stays in the
slit plane, `|p|` is bounded below, and `√p = τ √(p/τ²)` is analytic near the path.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss

theorem rp_sq (κ lam : ℝ) {τ : ℂ} (hτ : τ ≠ 0) : rp κ lam τ ^ 2 = pp κ lam τ := by
  have h : ((pp κ lam τ / τ ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = pp κ lam τ / τ ^ 2 := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [rp, mul_pow, h]
  field_simp

/-! ### Elementary bounds -/

theorem G2.pp_eq (κ lam : ℝ) {τ : ℂ} (hτ : τ ≠ 0) : pp κ lam τ / τ ^ 2 = zz κ lam τ := by
  rw [pp, zz]; field_simp

theorem G2.xc_ge {κ lam : ℝ} (h : 0 < κ + lam) (h3 : κ + lam ≤ 3) : 8 ≤ xc κ lam := by
  rw [xc, one_div, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos h]

/-- `x ≤ e^{x/2}`. -/
theorem G2.le_exp_half {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (x / 2) := by
  have := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by positivity)
  nlinarith [sq_nonneg (x - 4)]

theorem G2.exp_xc {κ lam x : ℝ} (h : 0 < κ + lam) (hx : xc κ lam ≤ x) :
    Real.exp (-x / 2) ≤ (κ + lam) / 400 := by
  have h1 : -x / 2 ≤ Real.log (κ + lam) + -6 := by
    rw [xc, one_div, Real.log_inv] at hx; linarith
  have h2 : Real.exp (-6) ≤ 1 / 400 := by
    have h3 : (400 : ℝ) ≤ Real.exp 6 := by
      have h4 : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
      rw [← Real.exp_natCast_mul] at h4; norm_num at h4 ⊢; linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  calc Real.exp (-x / 2) ≤ Real.exp (Real.log (κ + lam) + -6) := Real.exp_le_exp.2 h1
    _ = (κ + lam) * Real.exp (-6) := by rw [Real.exp_add, Real.exp_log h]
    _ ≤ (κ + lam) / 400 := by nlinarith

/-- `x e^{-x} ≤ (κ+λ)/400` for `x ≥ xc`. -/
theorem G2.mul_exp_small {κ lam x : ℝ} (h : 0 < κ + lam) (h3 : κ + lam ≤ 3) (hx : xc κ lam ≤ x) :
    x * Real.exp (-x) ≤ (κ + lam) / 400 := by
  have h8 := (G2.xc_ge h h3).trans hx
  have h1 := G2.le_exp_half (x := x) (by linarith)
  have h2 : Real.exp (-x) = Real.exp (-x / 2) * Real.exp (-x / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h5 := Real.exp_pos (-x / 2)
  calc x * Real.exp (-x) = (x * Real.exp (-x / 2)) * Real.exp (-x / 2) := by rw [h2]; ring
    _ ≤ (Real.exp (x / 2) * Real.exp (-x / 2)) * Real.exp (-x / 2) := by gcongr
    _ ≤ _ := by rw [h4, one_mul]; exact G2.exp_xc h hx

/-- `Re (p/τ²) ≥ (κ x + λ)/(4 |τ|²)` for `Re τ ≥ xc`. -/
theorem G2.re_zz_ge {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) {τ : ℂ} (hτ : xc κ lam ≤ τ.re)
    (hτ' : τ.im ∈ Icc 0 Real.pi) :
    (τ.re * κ + lam) / 4 / Complex.normSq τ ≤ (zz κ lam τ).re := by
  obtain ⟨t0, t1⟩ := hτ'
  have hp4 := Real.pi_lt_d2
  have h8 := (G2.xc_ge h (by linarith)).trans hτ
  have h9 := G2.mul_exp_small h (by linarith) hτ
  have hn : Complex.normSq τ = τ.re ^ 2 + τ.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hsq : τ.im ^ 2 ≤ 10 := by nlinarith
  have hsq8 : 64 ≤ τ.re ^ 2 := by nlinarith
  have hn0 : 0 < Complex.normSq τ := by rw [hn]; nlinarith
  have hτ0 : τ ≠ 0 := Complex.normSq_pos.1 hn0
  have hnn : ‖τ‖ ^ 2 = Complex.normSq τ := (Complex.normSq_eq_norm_sq τ).symm
  have hle : ‖τ‖ ≤ 2 * τ.re := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * τ.re), Complex.norm_def]
    apply Real.sqrt_le_sqrt; rw [hn]; nlinarith
  have hn1 : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  -- the three terms
  have e1 : ((lam : ℂ) / τ ^ 2).re = lam * (τ.re ^ 2 - τ.im ^ 2) / Complex.normSq τ ^ 2 := by
    rw [Complex.div_re, map_pow]; simp [pow_two]
  have e2 : ((κ : ℂ) / τ).re = κ * τ.re / Complex.normSq τ := by
    rw [Complex.div_re]; simp
  have e3 : (Complex.exp (-τ) / τ).re ≤ Real.exp (-τ.re) * ‖τ‖ / Complex.normSq τ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_div, Complex.norm_exp, ← hnn]; simp; field_simp
  have e4 : lam / 2 / Complex.normSq τ ≤ lam * (τ.re ^ 2 - τ.im ^ 2) / Complex.normSq τ ^ 2 := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    have : Complex.normSq τ / 2 ≤ τ.re ^ 2 - τ.im ^ 2 := by rw [hn]; linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hl hn0.le)]
  rw [zz, Complex.sub_re, Complex.add_re, e1, e2]
  have e5 : (τ.re * κ + lam) / 4 / Complex.normSq τ ≤
      lam / 2 / Complex.normSq τ + κ * τ.re / Complex.normSq τ -
        Real.exp (-τ.re) * ‖τ‖ / Complex.normSq τ := by
    rw [← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ hn0.le
    have : Real.exp (-τ.re) * ‖τ‖ ≤ 2 * (τ.re * Real.exp (-τ.re)) := by
      nlinarith [Real.exp_pos (-τ.re)]
    nlinarith [mul_le_mul_of_nonneg_right h8 hκ]
  linarith

theorem re_pp_div_pos {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) {τ : ℂ} (hτ : xc κ lam ≤ τ.re)
    (hτ' : τ.im ∈ Icc 0 Real.pi) : 0 < (pp κ lam τ / τ ^ 2).re := by
  have h8 := (G2.xc_ge h (by linarith)).trans hτ
  have hτ0 : τ ≠ 0 := by rintro rfl; norm_num at h8
  rw [G2.pp_eq κ lam hτ0]
  refine lt_of_lt_of_le ?_ (G2.re_zz_ge hκ hκ2 hl hl1 h hτ hτ')
  have : 0 < Complex.normSq τ := Complex.normSq_pos.2 hτ0
  have : 0 < τ.re * κ + lam := by nlinarith [mul_le_mul_of_nonneg_right h8 hκ]
  positivity

theorem G2.exp_two : 7 < Real.exp 2 ∧ Real.exp 2 < 8 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h3]; constructor <;> nlinarith

/-- Every point of the path is `≠ 0`; in fact `|τ| ≥ 2`. -/
theorem G2.two_le_norm {X : ℝ} (hX : 8 ≤ X) {τ : ℂ} (hτ : τ ∈ pathSet X) : 2 ≤ ‖τ‖ := by
  rcases hτ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · have := Complex.abs_re_le_norm τ; rw [h, abs_of_nonneg (by linarith)] at this; linarith
  · have := Complex.abs_im_le_norm τ
    rw [h, abs_of_nonneg Real.pi_pos.le] at this; linarith [Real.pi_gt_three]
  · have := Complex.abs_re_le_norm τ; rw [h] at this; norm_num at this; linarith

theorem G2.ne_zero {X : ℝ} (hX : 8 ≤ X) {τ : ℂ} (hτ : τ ∈ pathSet X) : τ ≠ 0 := by
  have := G2.two_le_norm hX hτ
  rintro rfl; norm_num at this

/-- `p/τ²` stays in the slit plane, so `√p` is analytic near the path. -/
theorem pp_div_mem_slitPlane {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) {X : ℝ} (hX : xc κ lam ≤ X) {τ : ℂ} (hτ : τ ∈ pathSet X) :
    pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane := by
  have h0 := G2.ne_zero ((G2.xc_ge h (by linarith)).trans hX) hτ
  have hmk : τ = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im τ).symm
  rcases hτ with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Or.inl (re_pp_div_pos hκ hκ2 hl hl1 h (h1 ▸ hX) h2)
  · rw [G2.pp_eq κ lam h0]
    refine Or.inr (ne_of_lt ?_)
    rw [hmk, h1]; exact im_zz_top hκ hl hl1
  · rcases h2.1.eq_or_lt with h3 | h3
    · left
      have h4 : τ = ((-2 : ℝ) : ℂ) := by rw [hmk, h1, ← h3]; simp
      have h5 : pp κ lam τ / τ ^ 2 = (((lam - 2 * κ + 2 * Real.exp 2) / 4 : ℝ) : ℂ) := by
        rw [pp, h4]; push_cast; norm_num; ring
      rw [h5, Complex.ofReal_re]
      have := G2.exp_two.1
      linarith
    · rw [G2.pp_eq κ lam h0]
      refine Or.inr (ne_of_lt ?_)
      rcases h2.2.eq_or_lt with h4 | h4
      · rw [hmk, h4]; exact im_zz_top hκ hl hl1
      · rw [hmk, h1]; exact im_zz_left hκ hl1 ⟨h3, h4⟩

/-- On the upper side. -/
theorem G2.pp_top (κ lam x : ℝ) : pp κ lam (x + Real.pi * Complex.I) =
    ((lam + x * (κ + Real.exp (-x)) : ℝ) : ℂ) +
      ((Real.pi * (κ + Real.exp (-x)) : ℝ) : ℂ) * Complex.I := by
  have : Complex.exp (-((x : ℂ) + Real.pi * Complex.I)) = -(Real.exp (-x) : ℝ) := by
    rw [neg_add, Complex.exp_add, Complex.exp_neg (Real.pi * Complex.I), Complex.exp_pi_mul_I]
    push_cast; ring
  rw [pp, this]; push_cast; ring

/-- Q1.  Lower bounds for `p` on the path, `X ≥ xc`. -/
theorem pp_lower : ∃ c > 0, ∀ κ lam : ℝ, 0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    (∀ x : ℝ, -2 ≤ x → c * ((1 + |x|) * (κ + Real.exp (-x)) + lam) ≤
      ‖pp κ lam (x + Real.pi * Complex.I)‖) ∧
    (∀ t ∈ Icc 0 Real.pi, c ≤ ‖pp κ lam (((-2 : ℝ) : ℂ) + t * Complex.I)‖) ∧
    (∀ x ≥ xc κ lam, ∀ t ∈ Icc 0 Real.pi, c * (x * κ + lam) ≤ ‖pp κ lam (x + t * Complex.I)‖) := by
  have hpi := Real.pi_gt_three
  refine ⟨1 / 4, by norm_num, fun κ lam hκ hκ2 hl hl1 h => ⟨fun x hx => ?_, fun t ht => ?_,
    fun x hx t ht => ?_⟩⟩
  · rw [G2.pp_top]
    have hu : 0 < Real.exp (-x) := Real.exp_pos _
    have h1 := Complex.abs_re_le_norm (((lam + x * (κ + Real.exp (-x)) : ℝ) : ℂ) +
      ((Real.pi * (κ + Real.exp (-x)) : ℝ) : ℂ) * Complex.I)
    have h2 := Complex.abs_im_le_norm (((lam + x * (κ + Real.exp (-x)) : ℝ) : ℂ) +
      ((Real.pi * (κ + Real.exp (-x)) : ℝ) : ℂ) * Complex.I)
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, add_zero,
      mul_one, zero_add] at h1 h2
    have h3 := (le_abs_self _).trans h1
    have h4 := (le_abs_self _).trans h2
    set u := κ + Real.exp (-x) with hudef
    have hu0 : 0 < u := by positivity
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]; nlinarith
    · have h5 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
      rw [abs_of_nonpos hx0]
      nlinarith
  · obtain ⟨t0, t1⟩ := ht
    set τ : ℂ := ((-2 : ℝ) : ℂ) + t * Complex.I with hτ
    have hre : τ.re = -2 := by simp [hτ]
    have h1 : (2 : ℝ) ≤ ‖τ‖ := by
      have := Complex.abs_re_le_norm τ; rw [hre] at this; norm_num at this; exact this
    have h2 : ‖Complex.exp (-τ)‖ = Real.exp 2 := by rw [Complex.norm_exp]; simp [hre]
    have h3 : Real.exp 2 - 2 ≤ ‖Complex.exp (-τ) - κ‖ := by
      have := norm_sub_norm_le (Complex.exp (-τ)) κ
      rw [h2, Complex.norm_real, Real.norm_of_nonneg hκ] at this; linarith
    have h4 : ‖τ * (Complex.exp (-τ) - κ)‖ - ‖(lam : ℂ)‖ ≤ ‖pp κ lam τ‖ := by
      have := norm_sub_norm_le (τ * (Complex.exp (-τ) - κ)) (lam : ℂ)
      refine this.trans (le_of_eq ?_)
      rw [← norm_neg]; congr 1; rw [pp]; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl] at h4
    have := G2.exp_two.1
    nlinarith
  · set τ : ℂ := (x : ℂ) + t * Complex.I with hτ
    have hre : τ.re = x := by simp [hτ]
    have him : τ.im = t := by simp [hτ]
    have h1 := G2.re_zz_ge hκ hκ2 hl hl1 h (τ := τ) (by rw [hre]; exact hx) (by rw [him]; exact ht)
    have h8 := (G2.xc_ge h (by linarith)).trans hx
    have hτ0 : τ ≠ 0 := by intro h0; rw [h0] at hre; simp at hre; linarith
    have hn : 0 < Complex.normSq τ := Complex.normSq_pos.2 hτ0
    have h2 : ‖pp κ lam τ‖ = ‖zz κ lam τ‖ * Complex.normSq τ := by
      rw [← G2.pp_eq κ lam hτ0, norm_div, norm_pow, Complex.normSq_eq_norm_sq]
      field_simp
    rw [h2, hre] at *
    have h3 := h1.trans (Complex.re_le_norm _)
    rw [div_le_iff₀ hn] at h3
    linarith

/-! ### The root as a function of `τ`, `κ`, `λ` -/

/-- `√p ≠ 0` and `p ≠ 0` where `p/τ²` is in the slit plane. -/
theorem G2.rp_ne_zero {κ lam : ℝ} {τ : ℂ} (h0 : τ ≠ 0)
    (h : pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane) : rp κ lam τ ≠ 0 := by
  intro h1
  have h2 := rp_sq κ lam h0
  rw [h1] at h2
  rw [← h2] at h
  norm_num at h

/-- Derivative of `τ √(g/τ²)` in a parameter that does not occur in the factor `τ`. -/
theorem G2.hasDerivAt_root {g : ℝ → ℂ} {g' τ : ℂ} {x : ℝ} (h0 : τ ≠ 0) (hg : HasDerivAt g g' x)
    (h : g x / τ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun x => τ * (g x / τ ^ 2) ^ (1 / 2 : ℂ))
      (g' / (2 * (τ * (g x / τ ^ 2) ^ (1 / 2 : ℂ)))) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (g x / τ ^ 2) ^ (1 / 2 - 1 : ℂ) * 1) (g x / τ ^ 2) :=
    (hasDerivAt_id _).cpow_const h
  have h2 := ((HasDerivAt.comp x h1 (hg.div_const (τ ^ 2))).const_mul τ)
  refine h2.congr_deriv ?_
  have hne : g x / τ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero h
  have h3 : ((g x / τ ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = g x / τ ^ 2 := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
  have h4 : (g x / τ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h5; rw [h5] at h3; exact hne (by rw [← h3]; norm_num)
  set w := (g x / τ ^ 2) ^ (1 / 2 : ℂ)
  rw [← h3]
  field_simp

theorem G2.hasDerivAt_rp_kappa {κ lam : ℝ} {τ : ℂ} (h0 : τ ≠ 0)
    (h : pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun κ => rp κ lam τ) (τ / (2 * rp κ lam τ)) κ := by
  refine G2.hasDerivAt_root (g := fun κ => pp κ lam τ) h0 ?_ h
  have h1 : HasDerivAt (fun κ : ℝ => (κ : ℂ)) 1 κ := Complex.ofRealCLM.hasDerivAt
  simpa [pp] using ((h1.mul_const τ).const_add (lam : ℂ)).sub_const (τ * Complex.exp (-τ))

theorem G2.hasDerivAt_rp_lam {κ lam : ℝ} {τ : ℂ} (h0 : τ ≠ 0)
    (h : pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun lam => rp κ lam τ) (1 / (2 * rp κ lam τ)) lam := by
  refine G2.hasDerivAt_root (g := fun lam => pp κ lam τ) h0 ?_ h
  have h1 : HasDerivAt (fun lam : ℝ => (lam : ℂ)) 1 lam := Complex.ofRealCLM.hasDerivAt
  simpa [pp] using (h1.add_const (κ * τ)).sub_const (τ * Complex.exp (-τ))

theorem G2.hasDerivAt_pp (κ lam : ℝ) (τ : ℂ) :
    HasDerivAt (pp κ lam) (κ - Complex.exp (-τ) * (1 - τ)) τ := by
  have h1 : HasDerivAt (fun τ : ℂ => Complex.exp (-τ)) (Complex.exp (-τ) * -1) τ :=
    ((hasDerivAt_id τ).neg).cexp
  have h2 := (((hasDerivAt_id τ).const_mul (κ : ℂ)).const_add (lam : ℂ)).sub
    ((hasDerivAt_id τ).mul h1)
  refine h2.congr_deriv ?_
  simp only [id]; ring

/-- `2τ ∂_τ √p = p'/(2√p)`, `p' = dpp`. -/
theorem G2.hasDerivAt_rp {κ lam : ℝ} {τ : ℂ} (h0 : τ ≠ 0)
    (h : pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (rp κ lam) (dpp κ τ / (2 * τ) / (2 * rp κ lam τ)) τ := by
  have hd : DifferentiableAt ℂ (rp κ lam) τ := by
    have h1 := (G2.hasDerivAt_pp κ lam τ).div ((hasDerivAt_id τ).pow 2) (pow_ne_zero 2 h0)
    exact ((hasDerivAt_id τ).mul (h1.cpow_const (c := (1 / 2 : ℂ)) h)).differentiableAt
  have h1 : HasDerivAt (fun τ => rp κ lam τ ^ 2) (κ - Complex.exp (-τ) * (1 - τ)) τ := by
    refine (G2.hasDerivAt_pp κ lam τ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz using rp_sq κ lam hz
  have h2 := h1.unique (hd.hasDerivAt.fun_pow 2)
  have hr := G2.rp_ne_zero h0 h
  refine hd.hasDerivAt.congr_deriv ?_
  rw [dpp]; field_simp; linear_combination (-1 : ℂ) * h2

/-- Joint continuity of `√p`. -/
theorem G2.continuousAt_rp {κ lam : ℝ} {τ : ℂ} (h0 : τ ≠ 0)
    (h : pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane) :
    ContinuousAt (fun w : (ℝ × ℝ) × ℂ => rp w.1.1 w.1.2 w.2) ((κ, lam), τ) := by
  have h1 : ContinuousAt (fun w : (ℝ × ℝ) × ℂ => pp w.1.1 w.1.2 w.2 / w.2 ^ 2) ((κ, lam), τ) := by
    refine ContinuousAt.div (Continuous.continuousAt ?_) (by fun_prop) (pow_ne_zero 2 h0)
    unfold pp; fun_prop
  exact continuousAt_snd.mul (ContinuousAt.comp (f := fun w : (ℝ × ℝ) × ℂ =>
    pp w.1.1 w.1.2 w.2 / w.2 ^ 2) (g := fun z : ℂ => z ^ (1 / 2 : ℂ))
    (continuousAt_cpow_const h) h1)

/-- `√p` is real on the real axis where `p > 0`. -/
theorem G2.rp_ofReal {κ lam x : ℝ} (h : 0 ≤ (pp κ lam x / (x : ℂ) ^ 2).re) :
    rp κ lam x = ((x * (pp κ lam x / (x : ℂ) ^ 2).re ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have h1 : pp κ lam x / (x : ℂ) ^ 2 =
      (((lam + κ * x - x * Real.exp (-x)) / x ^ 2 : ℝ) : ℂ) := by
    rw [pp]; push_cast; ring
  rw [h1, Complex.ofReal_re] at h
  rw [rp, h1, Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_cpow h]
  norm_num

end NextOrder.Fourth.Gauss
