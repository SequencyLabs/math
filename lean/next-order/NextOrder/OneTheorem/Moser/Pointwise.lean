module

public import NextOrder.OneTheorem.Stub.F2
public import NextOrder.Short.CellEnergy

/-!
# The pointwise estimate of Lemma 14 on a ball of radius `l`

Package F3; `notes/onetheorem/PROOF.md`, Section 9, (9.3b).

* `F3.norm_iteratedFDeriv_scale`, `F3.div_scale`: the functions `y ↦ c F(x + ly)`;
* `F3.holder_mul`: the Hölder norm of `r` from the one of `r/f`;
* `F3.C2_ball`: the bound (9.3b) for `div(a∇z) = r` on the ball `B(x,l)`, from the estimate
  `interior_C2` on the unit ball, by the substitution `y ↦ x + ly`;
* `F3.norm_field_le`: `|Z|/l + |DZ| ≤ C (a/f)(|∇z|/l + |D²z|)` for `Z = f⁻¹a∇z`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff Pointwise

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F3

/-! ## Dilations -/

theorem norm_iteratedFDeriv_scale {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) (x : Pos d) {l : ℝ}
    (hl : 0 < l) (c : ℝ) (n : ℕ) (y : Pos d) :
    ‖iteratedFDeriv ℝ n (fun y => c * F (x + l • y)) y‖ =
      |c| * (l ^ n * ‖iteratedFDeriv ℝ n F (x + l • y)‖) := by
  have h1 : ContDiff ℝ n fun u => F (x + u) := by
    have : ContDiff ℝ n F := hF.of_le (by exact_mod_cast le_top)
    fun_prop
  have h2 : ContDiff ℝ n fun y => F (x + l • y) := h1.comp (contDiff_const_smul l)
  have h3 := iteratedFDeriv_const_smul_apply' (a := c) (h2.contDiffAt (x := y))
  simp only [smul_eq_mul] at h3
  rw [h3, norm_smul, Real.norm_eq_abs, iteratedFDeriv_comp_const_smul l h1, norm_smul, norm_pow,
    Real.norm_eq_abs, abs_of_pos hl, iteratedFDeriv_comp_add_left]

theorem norm_fderiv_scale {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) (x : Pos d) {l : ℝ}
    (hl : 0 < l) (y : Pos d) :
    ‖fderiv ℝ (fun y => F (x + l • y)) y‖ = l * ‖fderiv ℝ F (x + l • y)‖ := by
  have := norm_iteratedFDeriv_scale hF x hl 1 1 y
  simpa using this

theorem pd_scale {F : Pos d → ℝ} (hF : Differentiable ℝ F) (x : Pos d) (l c : ℝ) (i : Fin d)
    (y : Pos d) : pd i (fun y => c * F (x + l • y)) y = c * (l * pd i F (x + l • y)) := by
  have h1 : HasFDerivAt (fun y : Pos d => x + l • y) (l • ContinuousLinearMap.id ℝ (Pos d)) y :=
    ((hasFDerivAt_id y).const_smul l).const_add x
  have h2 := ((hF (x + l • y)).hasFDerivAt.comp y h1).const_mul c
  have h3 : fderiv ℝ (fun y => c * F (x + l • y)) y = _ := h2.fderiv
  rw [pd, h3]
  simp [pd]

/-- The equation after the substitution `y ↦ x + ly`. -/
theorem div_scale {a z : Pos d → ℝ} (ha : ContDiff ℝ ∞ a) (hz : ContDiff ℝ ∞ z) (x : Pos d)
    (l c : ℝ) (y : Pos d) :
    ∑ i, pd i (fun y => c * a (x + l • y) * pd i (fun y => z (x + l • y)) y) y =
      c * l ^ 2 * ∑ i, pd i (fun y => a y * pd i z y) (x + l • y) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ y, pd i (fun y => z (x + l • y)) y = l * pd i z (x + l • y) := fun y => by
    have := pd_scale (hz.differentiable (by simp)) x l 1 i y
    simpa using this
  have h2 : (fun y => c * a (x + l • y) * pd i (fun y => z (x + l • y)) y) =
      fun y => c * l * (fun u => a u * pd i z u) (x + l • y) := by
    funext y; rw [h1]; ring
  have h3 : Differentiable ℝ fun u => a u * pd i z u :=
    (ha.mul (Op.Cell.contDiff_pd hz i)).differentiable (by simp)
  rw [h2, pd_scale h3]
  ring

theorem mem_ball_scale {x y : Pos d} {l : ℝ} (hl : 0 < l) (hy : ‖y‖ < 1) :
    x + l • y ∈ Metric.ball x l := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  exact mul_lt_of_lt_one_right hl hy

/-- `∫_{B₁} G(x+ly) dy = l^{-d} ∫_{B(x,l)} G`. -/
theorem integral_ball_scale (G : Pos d → ℝ) (x : Pos d) {l : ℝ} (hl : 0 < l) :
    ∫ y in Metric.ball (0 : Pos d) 1, G (x + l • y) = (l ^ d)⁻¹ * ∫ y in Metric.ball x l, G y := by
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun u => G (x + u)) _ hl, finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul, _root_.smul_ball hl.ne', smul_zero, Real.norm_eq_abs,
    abs_of_pos hl, mul_one]
  congr 1
  have h1 := (measurePreserving_add_left (volume : Measure (Pos d)) x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) G (Metric.ball x l)
  rw [← h1]
  congr 2
  ext u
  simp

/-! ## The Hölder norm of a product -/

/-- `[r]_{1/2} ≤ sup f [r/f]_{1/2} + sup |r/f| [f]_{1/2}` after the substitution `y ↦ x + ly`. -/
theorem holder_mul {f r : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) {x : Pos d} {l S C G₀ c : ℝ}
    {G₁ : ℝ≥0} (hl : 0 < l) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hf1 : ∀ y ∈ Metric.ball x l, 0 < f y ∧ f y ≤ 2 * S ∧ ‖fderiv ℝ f y‖ ≤ C * l⁻¹ * S)
    (hG : ∀ y ∈ Metric.ball x l, |r y| ≤ G₀ * f y)
    (hH : HolderOnWith G₁ (1 / 2) (fun y => r y / f y) (Metric.ball x l)) :
    HolderOnWith (Real.toNNReal (c * (S * (2 * √l * G₁ + 2 * C * G₀)))) (1 / 2)
      (fun y => c * r (x + l • y)) (Metric.ball (0 : Pos d) 1) := by
  intro y hy y' hy'
  rw [mem_ball_zero_iff] at hy hy'
  have m1 := mem_ball_scale (x := x) hl hy
  have m2 := mem_ball_scale (x := x) hl hy'
  set Y := x + l • y with hY
  set Y' := x + l • y' with hY'
  obtain ⟨p1, u1, -⟩ := hf1 Y m1
  obtain ⟨p2, -, -⟩ := hf1 Y' m2
  have hS : 0 < S := by linarith
  have hG0 : 0 ≤ G₀ := by
    by_contra h
    have h1 := (abs_nonneg _).trans (hG Y m1)
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 h) p1]
  have hdist : dist Y Y' = l * dist y y' := by
    rw [dist_eq_norm, dist_eq_norm, hY, hY', add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hl]
  set t := dist y y' with ht
  have ht0 : 0 ≤ t := dist_nonneg
  have ht2 : t ≤ 4 := by
    have := norm_sub_le y y'
    rw [ht, dist_eq_norm]; linarith
  have hsq : t ≤ 2 * √t := by
    have h1 := Real.sq_sqrt ht0
    have h2 : √t ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    nlinarith [Real.sqrt_nonneg t]
  have e1 : |r Y / f Y - r Y' / f Y'| ≤ G₁ * (√l * √t) := by
    have h1 := hH.dist_le m1 m2
    rw [Real.dist_eq, hdist] at h1
    have h2 : (l * t) ^ ((1 / 2 : ℝ≥0) : ℝ) = √l * √t := by
      rw [← Real.sqrt_mul hl.le, Real.sqrt_eq_rpow]; norm_num
    rwa [h2] at h1
  have e2 : |f Y - f Y'| ≤ C * S * t := by
    have h1 := (convex_ball x l).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun u _ => hf.differentiable (by simp) u) (fun u hu => (hf1 u hu).2.2) m2 m1
    rw [← dist_eq_norm Y Y', hdist, Real.norm_eq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp
  have e3 : |r Y' / f Y'| ≤ G₀ := by
    rw [abs_div, abs_of_pos p2, div_le_iff₀ p2]; exact hG Y' m2
  have e4 : r Y - r Y' = (r Y / f Y - r Y' / f Y') * f Y + r Y' / f Y' * (f Y - f Y') := by
    field_simp; ring
  have e5 : |r Y - r Y'| ≤ S * (2 * √l * G₁ + 2 * C * G₀) * √t := by
    rw [e4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos p1]
    have h1 : |r Y / f Y - r Y' / f Y'| * f Y ≤ G₁ * (√l * √t) * (2 * S) :=
      mul_le_mul e1 u1 p1.le (by positivity)
    have h2 : |r Y' / f Y'| * |f Y - f Y'| ≤ G₀ * (C * S * (2 * √t)) :=
      mul_le_mul e3 (e2.trans (by gcongr)) (abs_nonneg _) hG0
    linarith
  rw [edist_dist, edist_dist, ← ht, ENNReal.ofReal_rpow_of_nonneg ht0 (by positivity)]
  rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : t ^ ((1 / 2 : ℝ≥0) : ℝ) = √t := by rw [Real.sqrt_eq_rpow]; norm_num
  rw [h2, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left e5 hc

/-! ## The estimate on a ball -/

/-- **(9.3b)**: `|∇z|/l + |D²z| ≤ K (l⁻¹ (l^{-d} ∫_B |∇z|²)^{1/2} + (f/a)(G₀ + l^{1/2} G₁))` at the
centre `x` of the ball `B = B(x,l)`, if `a` and `f` vary slowly on `B`. -/
theorem C2_ball (hd : 1 ≤ d) (C : ℕ → ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a f r z : Pos d → ℝ) (x : Pos d) (l J : ℝ), 0 < l → ContDiff ℝ ∞ a → ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ r → ContDiff ℝ ∞ z → 0 < a x → (∀ y ∈ Metric.ball x l, a x ≤ 2 * a y) →
      (∀ n, ∀ y ∈ Metric.ball x l, ‖iteratedFDeriv ℝ n a y‖ ≤ C n * l⁻¹ ^ n * a x) →
      (∀ y ∈ Metric.ball x l, 0 < f y ∧ f y ≤ 2 * f x ∧ ‖fderiv ℝ f y‖ ≤ C 1 * l⁻¹ * f x) →
      (∀ y ∈ Metric.ball x l, ∑ i, pd i (fun y => a y * pd i z y) y = r y) →
      ∫ y in Metric.ball x l, ‖fderiv ℝ z y‖ ^ 2 ≤ J → ∀ (G₀ : ℝ) (G₁ : ℝ≥0),
      (∀ y ∈ Metric.ball x l, |r y| ≤ G₀ * f y) →
      HolderOnWith G₁ (1 / 2) (fun y => r y / f y) (Metric.ball x l) →
      l⁻¹ * ‖fderiv ℝ z x‖ + ‖iteratedFDeriv ℝ 2 z x‖ ≤
        K * (l⁻¹ * √((l ^ d)⁻¹ * J) + f x / a x * (G₀ + √l * G₁)) := by
  obtain ⟨A, hA, H⟩ := interior_C2 (d := d) hd C (b := 1 / 2) (by norm_num)
  refine ⟨A * (4 + 2 * |C 1|), by positivity, ?_⟩
  intro a f r z x l J hl ha hf hr hz ha0 ha1 ha2 hf1 heq hJ G₀ G₁ hG hH
  have hx0 : x ∈ Metric.ball x l := Metric.mem_ball_self hl
  have hfx : 0 < f x := (hf1 x hx0).1
  have hG0 : 0 ≤ G₀ := by
    by_contra h
    have h1 := (abs_nonneg _).trans (hG x hx0)
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 h) hfx]
  have hsm : ∀ {F : Pos d → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ fun y => F (x + l • y) :=
    fun hF => hF.comp (contDiff_const.add (contDiff_const_smul l))
  have hf1' : ∀ y ∈ Metric.ball x l,
      0 < f y ∧ f y ≤ 2 * f x ∧ ‖fderiv ℝ f y‖ ≤ |C 1| * l⁻¹ * f x := fun y hy =>
    ⟨(hf1 y hy).1, (hf1 y hy).2.1, (hf1 y hy).2.2.trans (by gcongr; exact le_abs_self _)⟩
  set c := (a x)⁻¹ * l ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have key := H (fun y => (a x)⁻¹ * a (x + l • y)) (fun y => c * r (x + l • y))
    (fun y => z (x + l • y)) (contDiff_const.mul (hsm ha)) (contDiff_const.mul (hsm hr)) (hsm hz)
    (fun y hy => by
      have h1 := ha1 _ (mem_ball_scale hl hy)
      rw [inv_mul_eq_div, le_div_iff₀ ha0]; linarith)
    (fun n y hy => by
      rw [norm_iteratedFDeriv_scale ha x hl, abs_of_pos (inv_pos.2 ha0)]
      have h1 := ha2 n _ (mem_ball_scale hl hy)
      calc (a x)⁻¹ * (l ^ n * ‖iteratedFDeriv ℝ n a (x + l • y)‖)
          ≤ (a x)⁻¹ * (l ^ n * (C n * l⁻¹ ^ n * a x)) := by gcongr
        _ = C n * (l ^ n * l⁻¹ ^ n) := by field_simp
        _ = C n := by rw [← mul_pow, mul_inv_cancel₀ hl.ne', one_pow, mul_one])
    (fun y hy => by
      have h1 := div_scale ha hz x l (a x)⁻¹ y
      rw [heq _ (mem_ball_scale hl hy)] at h1
      exact h1)
    (c * (f x * (2 * G₀))) (Real.toNNReal (c * (f x * (2 * √l * G₁ + 2 * |C 1| * G₀))))
    (fun y hy => by
      have h0 := mem_ball_scale (x := x) hl hy
      have h1 := hG _ h0
      have h2 := (hf1 _ h0).2.1
      rw [abs_mul, abs_of_pos hc0]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hc0.le
      nlinarith [mul_le_mul_of_nonneg_left h2 hG0])
    (holder_mul hf hl (abs_nonneg _) hc0.le hf1' hG hH)
  have k1 := norm_fderiv_scale hz x hl (0 : Pos d)
  have k2 := norm_iteratedFDeriv_scale hz x hl 1 2 (0 : Pos d)
  simp only [one_mul, abs_one, smul_zero, add_zero] at k1 k2
  have k3 : ∫ y in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ (fun y => z (x + l • y)) y‖ ^ 2 ≤
      l ^ 2 * ((l ^ d)⁻¹ * J) := by
    simp only [norm_fderiv_scale hz x hl, mul_pow]
    rw [integral_const_mul, integral_ball_scale (fun y => ‖fderiv ℝ z y‖ ^ 2) x hl]
    gcongr
  rw [k1, k2, Real.coe_toNNReal _ (by positivity)] at key
  have k4 : √(∫ y in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ (fun y => z (x + l • y)) y‖ ^ 2) ≤
      l * √((l ^ d)⁻¹ * J) := by
    refine (Real.sqrt_le_sqrt k3).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]
  set s := √((l ^ d)⁻¹ * J) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set p := ‖fderiv ℝ z x‖
  set q := ‖iteratedFDeriv ℝ 2 z x‖
  have k5 : l * p + l ^ 2 * q ≤ A * (l * s + c * (f x * (2 * G₀)) +
      c * (f x * (2 * √l * G₁ + 2 * |C 1| * G₀))) :=
    key.trans (mul_le_mul_of_nonneg_left (by gcongr) hA)
  have k6 : l⁻¹ * p + q = (l ^ 2)⁻¹ * (l * p + l ^ 2 * q) := by field_simp
  rw [k6]
  refine (mul_le_mul_of_nonneg_left k5 (by positivity)).trans ?_
  have k7 : (l ^ 2)⁻¹ * (A * (l * s + c * (f x * (2 * G₀)) +
      c * (f x * (2 * √l * G₁ + 2 * |C 1| * G₀)))) =
      A * (l⁻¹ * s + f x / a x * (2 * G₀ + 2 * √l * G₁ + 2 * |C 1| * G₀)) := by
    rw [hc]; field_simp; ring
  rw [k7, mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have t1 : 0 ≤ l⁻¹ * s := by positivity
  have t2 : 0 ≤ f x / a x * G₀ := by positivity
  have t3 : 0 ≤ f x / a x * (√l * G₁) := by positivity
  have t4 := abs_nonneg (C 1)
  nlinarith [mul_nonneg t4 t1, mul_nonneg t4 t2, mul_nonneg t4 t3]

/-! ## The field `Z = f⁻¹a∇z` -/

theorem norm_fderiv_gradient {z : Pos d → ℝ} (hz : ContDiff ℝ ∞ z) (x : Pos d) :
    ‖fderiv ℝ (gradient z) x‖ ≤ ‖iteratedFDeriv ℝ 2 z x‖ := by
  have h0 : ContDiff ℝ ∞ (gradient z) := Dyn.contDiff_gradient hz
  have h1 : DifferentiableAt ℝ (gradient z) x := h0.differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fderiv ℝ z) x :=
    (hz.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set w := fderiv ℝ (gradient z) x v with hw
  have h3 : HasFDerivAt (fun y => inner ℝ w (gradient z y))
      ((innerSL ℝ w).comp (fderiv ℝ (gradient z) x)) x :=
    (innerSL ℝ w).hasFDerivAt.comp x h1.hasFDerivAt
  have h4 : HasFDerivAt (fun y => fderiv ℝ z y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ z) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x h2.hasFDerivAt
  have h5 : (fun y => inner ℝ w (gradient z y)) = fun y => fderiv ℝ z y w := by
    funext y; rw [real_inner_comm, Op.inner_gradient]
  rw [h5] at h3
  have h6 := congrArg (fun T => T v) (h3.unique h4)
  have h7 : ‖w‖ * ‖w‖ = fderiv ℝ (fderiv ℝ z) x v w := by
    rw [← real_inner_self_eq_norm_mul_norm]; exact h6
  have h8 : iteratedFDeriv ℝ 2 z x ![v, w] = fderiv ℝ (fderiv ℝ z) x v w := by
    rw [iteratedFDeriv_two_apply]; rfl
  have h9 := (iteratedFDeriv ℝ 2 z x).le_opNorm ![v, w]
  rw [h8, ← h7, Fin.prod_univ_two] at h9
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_mul, abs_norm] at h9
  rcases (norm_nonneg w).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right (by linarith) h

/-- `|D(a/f)| ≤ 2C l⁻¹ a/f`, if `|Da| ≤ C l⁻¹ a` and `|Df| ≤ C l⁻¹ f`. -/
theorem norm_fderiv_div {a f : Pos d → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) {x : Pos d}
    {C l : ℝ} (ha0 : 0 < a x) (hf0 : 0 < f x) (h1 : ‖fderiv ℝ a x‖ ≤ C * l⁻¹ * a x)
    (h2 : ‖fderiv ℝ f x‖ ≤ C * l⁻¹ * f x) :
    ‖fderiv ℝ (fun y => a y / f y) x‖ ≤ 2 * C * l⁻¹ * (a x / f x) := by
  have h3 : DifferentiableAt ℝ (fun y => a y / f y) x :=
    (ha.contDiffAt.div hf.contDiffAt hf0.ne').differentiableAt (by simp)
  have h4 := h3.hasFDerivAt.mul (hf.differentiable (by simp) x).hasFDerivAt
  have hf' : ∀ᶠ y in 𝓝 x, 0 < f y := hf.continuous.continuousAt.eventually (lt_mem_nhds hf0)
  have h5 : HasFDerivAt a _ x := h4.congr_of_eventuallyEq (by
    filter_upwards [hf'] with y hy
    exact (div_mul_cancel₀ _ hy.ne').symm)
  have h6 := h5.unique (ha.differentiable (by simp) x).hasFDerivAt
  have h7 : f x • fderiv ℝ (fun y => a y / f y) x =
      fderiv ℝ a x - (a x / f x) • fderiv ℝ f x := by
    rw [← h6]; abel
  have h8 := norm_sub_le (fderiv ℝ a x) ((a x / f x) • fderiv ℝ f x)
  rw [← h7, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hf0,
    abs_of_pos (div_pos ha0 hf0)] at h8
  have h9 : a x / f x * ‖fderiv ℝ f x‖ ≤ a x / f x * (C * l⁻¹ * f x) :=
    mul_le_mul_of_nonneg_left h2 (div_pos ha0 hf0).le
  have h10 : a x / f x * (C * l⁻¹ * f x) = C * l⁻¹ * a x := by field_simp
  have h11 : f x * (2 * C * l⁻¹ * (a x / f x)) = 2 * (C * l⁻¹ * a x) := by field_simp
  exact le_of_mul_le_mul_left (by linarith) hf0

/-- `|Z|/l + |DZ| ≤ (1 + 2C)(a/f)(|∇z|/l + |D²z|)` for `Z = f⁻¹a∇z`. -/
theorem norm_field_le {a f z : Pos d → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (hz : ContDiff ℝ ∞ z) {x : Pos d} {C l : ℝ} (hC : 0 ≤ C) (hl : 0 < l) (ha0 : 0 < a x)
    (hf0 : ∀ y, 0 < f y) (h1 : ‖fderiv ℝ a x‖ ≤ C * l⁻¹ * a x)
    (h2 : ‖fderiv ℝ f x‖ ≤ C * l⁻¹ * f x) :
    ‖(a x / f x) • gradient z x‖ / l + ‖fderiv ℝ (fun y => (a y / f y) • gradient z y) x‖ ≤
      (1 + 2 * C) * (a x / f x * (l⁻¹ * ‖fderiv ℝ z x‖ + ‖iteratedFDeriv ℝ 2 z x‖)) := by
  have hq : 0 < a x / f x := div_pos ha0 (hf0 x)
  have hg : ContDiff ℝ ∞ (gradient z) := Dyn.contDiff_gradient hz
  have h3 : DifferentiableAt ℝ (fun y => a y / f y) x :=
    (ha.div hf fun y => (hf0 y).ne').differentiable (by simp) x
  have h4 := h3.hasFDerivAt.fun_smul (hg.differentiable (by simp) x).hasFDerivAt
  have h5 := norm_fderiv_div ha hf ha0 (hf0 x) h1 h2
  have h6 := norm_fderiv_gradient hz x
  rw [h4.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hq, Op.norm_gradient]
  have h7 := norm_add_le ((a x / f x) • fderiv ℝ (gradient z) x)
    ((fderiv ℝ (fun y => a y / f y) x).smulRight (gradient z x))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq, ContinuousLinearMap.norm_smulRight_apply,
    Op.norm_gradient] at h7
  set p := ‖fderiv ℝ z x‖
  set q := ‖iteratedFDeriv ℝ 2 z x‖
  set Q := a x / f x
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have h8 : Q * ‖fderiv ℝ (gradient z) x‖ ≤ Q * q := by gcongr
  have h9 : ‖fderiv ℝ (fun y => a y / f y) x‖ * p ≤ 2 * C * l⁻¹ * Q * p := by gcongr
  have h10 : Q * p / l = Q * (l⁻¹ * p) := by field_simp
  have h11 : 0 ≤ C * (Q * q) := by positivity
  calc _ ≤ Q * (l⁻¹ * p) + (Q * q + 2 * C * l⁻¹ * Q * p) := by rw [h10]; linarith
    _ ≤ _ := by linarith

end F3

end NextOrder.OneTheorem.Upper
