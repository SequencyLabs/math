module

public import NextOrder.Fourth.DefsGauss

/-!
# The path and the comparison with an approximate solution

Finished proofs of the plan `notes/plan4/GAUSS-A.md` and of its referee: the growing and the
decaying part of a solution along a path with corners, the geometry of the path, the algebra of the
second order term, square roots.
-/

set_option autoImplicit false

@[expose] public section

namespace NextOrder.Fourth.Gauss

section Pair

open Complex MeasureTheory Set intervalIntegral

/-- **Growing and decaying part along a path with corners, to second order.**  The derivatives are
needed only on the open interval and off a countable set `S` (the corners of the path), and `g` only
has to be integrable.  The third statement gives the term of first order in `g`, with an error of
second order if `ξ 0` is small. -/
theorem wkb_pair_corners {T : ℝ} (hT : 0 ≤ T) {θ ξ g Z z : ℝ → ℂ} {S : Set ℝ} (hS : S.Countable)
    (cθ : ContinuousOn θ (Icc 0 T)) (cξ : ContinuousOn ξ (Icc 0 T)) (cZ : ContinuousOn Z (Icc 0 T))
    (hg : IntervalIntegrable g volume 0 T)
    (hZ : ∀ t ∈ Ioo 0 T \ S, HasDerivAt Z (z t) t)
    (hθ : ∀ t ∈ Ioo 0 T \ S, HasDerivAt θ (-(g t / 2) * (θ t - ξ t)) t)
    (hξ : ∀ t ∈ Ioo 0 T \ S, HasDerivAt ξ (-2 * z t * ξ t - g t / 2 * (θ t - ξ t)) t)
    (hm : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, ‖cexp (-2 * (Z t - Z s))‖ ≤ 2)
    {E : ℝ} (hE : ∫ t in (0 : ℝ)..T, ‖g t‖ ≤ E) (hE' : E ≤ 1 / 4) :
    ∀ t ∈ Icc 0 T, ‖θ t - θ 0‖ ≤ 2 * E * (‖θ 0‖ + 2 * ‖ξ 0‖) ∧
      ‖ξ t - cexp (-2 * (Z t - Z 0)) * ξ 0‖ ≤ 4 * E * (‖θ 0‖ + 2 * ‖ξ 0‖) ∧
      ‖θ t - (1 - (∫ s in (0 : ℝ)..t, g s) / 2) * θ 0‖ ≤
        E * (2 * E * (‖θ 0‖ + 2 * ‖ξ 0‖) + ‖ξ 0‖) := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) (cθ.norm.add cξ.norm)
  set M := ‖θ t₀‖ + ‖ξ t₀‖ with hM
  have hMt (t : ℝ) (ht : t ∈ Icc 0 T) : ‖θ t - ξ t‖ ≤ M := (norm_sub_le _ _).trans (hmax ht)
  have hM0 : 0 ≤ M := by positivity
  have hE0 : 0 ≤ E := (integral_nonneg hT fun t _ => norm_nonneg _).trans hE
  have sub (t : ℝ) (ht : t ∈ Icc 0 T) : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have subo (t : ℝ) (ht : t ∈ Icc 0 T) : Ioo 0 t \ S ⊆ Ioo 0 T \ S :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo_right ht.2)
  have gt (t : ℝ) (ht : t ∈ Icc 0 T) : IntervalIntegrable g volume 0 t :=
    hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact ht))
  have gi (t : ℝ) (ht : t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..t, ‖g s‖ ≤ E :=
    (integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun s => norm_nonneg _) hg.norm).trans hE
  -- a weighted integral of `g`
  have wt (t : ℝ) (ht : t ∈ Icc 0 T) (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
      (hf : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ ‖g s‖ * C) : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ E * C := by
    calc _ ≤ ∫ s in (0 : ℝ)..t, ‖g s‖ * C :=
          norm_integral_le_of_norm_le ht.1
            (Filter.Eventually.of_forall fun s hs => hf s ⟨hs.1.le, hs.2⟩)
            ((gt t ht).norm.mul_const _)
      _ = (∫ s in (0 : ℝ)..t, ‖g s‖) * C := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (gi t ht) hC
  have gm (t : ℝ) (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s => -(g s / 2) * (θ s - ξ s))
      volume 0 t :=
    ((gt t ht).div_const 2).neg.mul_continuousOn (by
      rw [uIcc_of_le ht.1]; exact (cθ.sub cξ).mono (sub t ht))
  have h1 (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∫ s in (0 : ℝ)..t, (-(g s / 2) * (θ s - ξ s)) = θ t - θ 0 :=
    integral_eq_of_hasDerivAt_off_countable_of_le θ _ ht.1 hS (cθ.mono (sub t ht))
      (fun s hs => hθ s (subo t ht hs)) (gm t ht)
  have key1 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖θ t - θ 0‖ ≤ E * (M / 2) := by
    rw [← h1 t ht]
    refine wt t ht _ _ (by positivity) fun s hs => ?_
    rw [norm_mul, norm_neg, norm_div]; norm_num
    nlinarith [hMt s (sub t ht hs), norm_nonneg (g s)]
  have key2 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖ξ t - cexp (-2 * (Z t - Z 0)) * ξ 0‖ ≤ E * M := by
    have h2 : ∫ s in (0 : ℝ)..t, cexp (-2 * (Z t - Z s)) * (-(g s / 2) * (θ s - ξ s)) =
        cexp (-2 * (Z t - Z t)) * ξ t - cexp (-2 * (Z t - Z 0)) * ξ 0 := by
      have ce : ContinuousOn (fun s => cexp (-2 * (Z t - Z s))) (Icc 0 t) :=
        (continuousOn_const.mul (continuousOn_const.sub (cZ.mono (sub t ht)))).cexp
      refine integral_eq_of_hasDerivAt_off_countable_of_le
        (fun s => cexp (-2 * (Z t - Z s)) * ξ s) _ ht.1 hS (ce.mul (cξ.mono (sub t ht)))
        (fun s hs => ?_) ?_
      · have a := (((hZ s (subo t ht hs)).const_sub (Z t)).const_mul (-2)).cexp.mul
          (hξ s (subo t ht hs))
        refine a.congr_deriv ?_; ring
      · exact (gm t ht).continuousOn_mul (by rw [uIcc_of_le ht.1]; exact ce)
    simp only [sub_self, mul_zero, Complex.exp_zero, one_mul] at h2
    rw [← h2]
    refine wt t ht _ _ hM0 fun s hs => ?_
    have h3 := hm s (sub t ht hs) t ⟨hs.2, ht.2⟩
    have h4 : ‖-(g s / 2) * (θ s - ξ s)‖ ≤ ‖g s‖ / 2 * M := by
      rw [norm_mul, norm_neg, norm_div]; norm_num
      exact mul_le_mul_of_nonneg_left (hMt s (sub t ht hs)) (by positivity)
    rw [norm_mul]
    calc _ ≤ 2 * (‖g s‖ / 2 * M) := mul_le_mul h3 h4 (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have x0 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖ξ t‖ ≤ 2 * ‖ξ 0‖ + E * M := by
    have h := norm_sub_norm_le (ξ t) (cexp (-2 * (Z t - Z 0)) * ξ 0)
    rw [norm_mul] at h
    have := mul_le_mul_of_nonneg_right (hm 0 ⟨le_rfl, hT⟩ t ht) (norm_nonneg (ξ 0))
    linarith [key2 t ht]
  have hMle : M ≤ 2 * (‖θ 0‖ + 2 * ‖ξ 0‖) := by
    have a1 := key1 t₀ ht₀
    have a3 : ‖θ t₀‖ ≤ ‖θ 0‖ + E * (M / 2) := by
      have := norm_sub_norm_le (θ t₀) (θ 0); linarith
    have a4 := x0 t₀ ht₀
    nlinarith
  intro t ht
  refine ⟨(key1 t ht).trans ?_, (key2 t ht).trans ?_, ?_⟩
  · nlinarith
  · nlinarith [norm_nonneg (ξ 0), norm_nonneg (θ 0)]
  · have e : θ t - (1 - (∫ s in (0 : ℝ)..t, g s) / 2) * θ 0 =
        ∫ s in (0 : ℝ)..t, (-(g s / 2) * ((θ s - θ 0) - ξ s)) := by
      have e1 : (∫ s in (0 : ℝ)..t, g s) / 2 * θ 0 = ∫ s in (0 : ℝ)..t, g s / 2 * θ 0 := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
      have e2 : θ t - (1 - (∫ s in (0 : ℝ)..t, g s) / 2) * θ 0 =
          (θ t - θ 0) + (∫ s in (0 : ℝ)..t, g s) / 2 * θ 0 := by ring
      rw [e2, e1, ← h1 t ht, ← integral_add (gm t ht) (((gt t ht).div_const 2).mul_const _)]
      exact integral_congr fun s _ => by ring
    rw [e]
    have h5 : E * ((E * (M / 2) + (2 * ‖ξ 0‖ + E * M)) / 2) ≤
        E * (2 * E * (‖θ 0‖ + 2 * ‖ξ 0‖) + ‖ξ 0‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hE0
      nlinarith [norm_nonneg (ξ 0), norm_nonneg (θ 0), mul_le_mul_of_nonneg_left hMle hE0]
    refine (wt t ht _ _ (by positivity) fun s hs => ?_).trans h5
    rw [norm_mul, norm_neg, norm_div]; norm_num
    have h6 : ‖θ s - θ 0 - ξ s‖ ≤ E * (M / 2) + (2 * ‖ξ 0‖ + E * M) :=
      (norm_sub_le _ _).trans (add_le_add (key1 s (sub t ht hs)) (x0 s (sub t ht hs)))
    nlinarith [norm_nonneg (g s), mul_le_mul_of_nonneg_left h6 (norm_nonneg (g s))]

end Pair

section Quotient

open Complex MeasureTheory Set intervalIntegral

/-- The two components of an exact solution satisfy the system: `v = v₀ (θ - ξ)`,
`D v = v₀ ( (A/ħ - A'/(2A)) θ + (A/ħ + A'/(2A)) ξ )`; here only the algebra for `θ`, `ξ` as
functions of
`ω = v / v₀` and `ζ = Dω / A`.  `ω' = y' A ζ`, `ζ' = -(2 A/ħ) y' ζ - y' ρ/(ħ² A) ω`. -/
theorem pair_of_quotient {ω ζ y' A ρ : ℝ → ℂ} {ħ : ℂ} (hħ : ħ ≠ 0) {t : ℝ} (hA : A t ≠ 0)
    (h1 : HasDerivAt ω (y' t * A t * ζ t) t)
    (h2 : HasDerivAt ζ (-(2 * A t / ħ) * y' t * ζ t - y' t * ρ t / (ħ ^ 2 * A t) * ω t) t) :
    let g := fun t => y' t * ρ t / (ħ * A t)
    HasDerivAt (fun t => ω t + ħ / 2 * ζ t)
        (-(g t / 2) * ((ω t + ħ / 2 * ζ t) - ħ / 2 * ζ t)) t ∧
      HasDerivAt (fun t => ħ / 2 * ζ t)
        (-2 * (y' t * A t / ħ) * (ħ / 2 * ζ t) - g t / 2 * ((ω t +
            ħ / 2 * ζ t) - ħ / 2 * ζ t)) t := by
  intro g
  have h3 := h2.const_mul (ħ / 2)
  constructor
  · refine (h1.add h3).congr_deriv ?_
    simp only [g]; field_simp; ring
  · refine h3.congr_deriv ?_
    simp only [g]; field_simp; ring

end Quotient

section Path

open Complex Set

/-- `p / τ²` for `p = L² + κ τ - τ e^{-τ}`. -/
noncomputable def zz (κ lam : ℝ) (τ : ℂ) : ℂ := lam / τ ^ 2 + κ / τ - cexp (-τ) / τ

theorem im_zz (κ lam x t : ℝ) (h : 0 < x ^ 2 + t ^ 2) :
    (zz κ lam (x + t * I)).im = -((κ * t - Real.exp (-x) * (x * Real.sin t +
        t * Real.cos t)) / (x ^ 2 + t ^ 2)
      + 2 * x * t * lam / (x ^ 2 + t ^ 2) ^ 2) := by
  have hn : normSq ((x : ℂ) + t * I) = x ^ 2 + t ^ 2 := by simp [normSq_add_mul_I]
  have hn2 : normSq (((x : ℂ) + t * I) ^ 2) = (x ^ 2 + t ^ 2) ^ 2 := by rw [map_pow, hn]
  have e : cexp (-((x : ℂ) + t * I)) = (Real.exp (-x) * Real.cos t : ℝ) -
      (Real.exp (-x) * Real.sin t : ℝ) * I := by
    rw [neg_add, Complex.exp_add, ← neg_mul,
      show -(t : ℂ) * I = ((-t : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hs : ((x : ℂ) + t * I) ^ 2 = ((x ^ 2 - t ^ 2 : ℝ) : ℂ) + (2 * x * t : ℝ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  unfold zz
  rw [e, sub_im, add_im, div_im, div_im, div_im, hn2, hn, hs]
  have : x ^ 2 + t ^ 2 ≠ 0 := h.ne'
  have ec : Real.exp (-x) * (x * Real.sin t + t * Real.cos t) =
    x * (Real.exp (-x) * Real.sin t) + t * (Real.exp (-x) * Real.cos t) := by ring
  rw [ec]
  generalize Real.exp (-x) * Real.sin t = S
  generalize Real.exp (-x) * Real.cos t = C
  generalize hu : x ^ 2 - t ^ 2 = u
  generalize hw : 2 * x * t = w
  simp only [ofReal_re, ofReal_im, add_im, add_re, sub_im, sub_re, mul_im, mul_re, I_re, I_im]
  subst hw
  field_simp; ring

/-- On the upper side `Im τ = π` the quotient stays in the lower half-plane. -/
theorem im_zz_top {κ lam x : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (zz κ lam (x + Real.pi * I)).im < 0 := by
  have hp := Real.pi_gt_three
  have h0 : 0 < x ^ 2 + Real.pi ^ 2 := by positivity
  rw [im_zz κ lam x _ h0]
  simp only [Real.sin_pi, Real.cos_pi, mul_zero, zero_add]
  rw [neg_lt_zero, div_add_div _ _ h0.ne' (by positivity)]
  refine div_pos ?_ (by positivity)
  have h1 : -x + 1 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 0 < Real.exp (-x) := Real.exp_pos _
  have h3 : -(2 * x * lam) < (Real.exp (-x)) * (x ^ 2 + Real.pi ^ 2) := by
    rcases le_total 0 x with hx | hx
    · have : 0 ≤ x * lam := mul_nonneg hx hl
      nlinarith [mul_pos h2 h0]
    · have : -(2 * x * lam) ≤ -(2 * x) := by nlinarith
      nlinarith [mul_pos h2 h0, sq_nonneg (x + 1), mul_nonneg (neg_nonneg.2 hx) (sq_nonneg x)]
  have : (κ * Real.pi - Real.exp (-x) * (Real.pi * -1)) * (x ^ 2 + Real.pi ^ 2) ^ 2 +
      (x ^ 2 + Real.pi ^ 2) * (2 * x * Real.pi * lam) =
      Real.pi * (x ^ 2 + Real.pi ^ 2) * (κ * (x ^ 2 + Real.pi ^ 2) + (Real.exp (-x) * (x ^ 2 +
          Real.pi ^ 2)
        + 2 * x * lam)) := by ring
  rw [this]
  have : 0 ≤ κ * (x ^ 2 + Real.pi ^ 2) := by positivity
  have := Real.pi_pos
  refine mul_pos (by positivity) (by linarith)

/-- On the left side `Re τ = -2` it is in the closed lower half-plane. -/
theorem im_zz_left {κ lam t : ℝ} (hκ : 0 ≤ κ) (hl1 : lam ≤ 1) (ht : t ∈ Ioo 0 Real.pi) :
    (zz κ lam (((-2 : ℝ) : ℂ) + t * I)).im < 0 := by
  obtain ⟨h1, h2⟩ := ht
  have h0 : 0 < (-2 : ℝ) ^ 2 + t ^ 2 := by positivity
  rw [im_zz κ lam (-2) t h0]
  have s1 : t * Real.cos t < Real.sin t := by
    -- `sin t - t cos t > 0` on `(0,π)`
    have : StrictMonoOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Icc 0 Real.pi) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun s hs => ?_
      rw [interior_Icc] at hs
      have : HasDerivAt (fun t : ℝ => Real.sin t - t * Real.cos t)
          (Real.cos s - (1 * Real.cos s + s * -Real.sin s)) s :=
        (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s))
      rw [this.deriv]
      have := mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2); linarith
    have := this ⟨le_rfl, h1.le.trans h2.le⟩ ⟨h1.le, h2.le⟩ h1
    simp at this; linarith
  have s2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have e2 : 7 < Real.exp 2 := by
    have := Real.sum_le_exp_of_nonneg (x := 2) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
  -- `2 sin t - t cos t ≥ t / 7`
  have s3 : t / 7 ≤ 2 * Real.sin t - t * Real.cos t := by
    rcases le_total t 1 with h | h
    · have := Real.sin_gt_sub_cube h1; nlinarith [sq_nonneg t, pow_pos h1 3, sq_nonneg (1 - t)]
    · rcases le_total t 2 with h' | h'
      · have a : Real.sin t ≥ 1/3 := by
          have h5 : Real.sin 1 ≤ Real.sin t := by
            rcases le_total t (Real.pi / 2) with h6 | h6
            · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h6 h
            · rw [← Real.sin_pi_sub t]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
                (by linarith [Real.pi_gt_three])
          have := Real.sin_gt_sub_cube one_pos; linarith
        linarith
      · have a : Real.cos t ≤ -(1 / 3) := by
          have h5 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) h2.le h'
          have h6 : Real.cos 2 ≤ -(1/3) := by
            have h7 := Real.cos_sq' 1; have h8 := Real.sin_gt_sub_cube one_pos
            have h9 := Real.cos_two_mul 1; norm_num at h9 h8; nlinarith
          linarith
        nlinarith
  rw [neg_lt_zero, div_add_div _ _ h0.ne' (by positivity)]
  refine div_pos ?_ (by positivity)
  have h3 : -((-2 : ℝ)) = 2 := by norm_num
  rw [h3]
  have h4 : t < Real.exp 2 * (2 * Real.sin t - t * Real.cos t) := by nlinarith
  have h5 : 4 * t * lam ≤ 4 * t := by nlinarith
  have : (κ * t - Real.exp 2 * (-2 * Real.sin t + t * Real.cos t)) * ((-2) ^ 2 + t ^ 2) ^ 2 +
      ((-2) ^ 2 + t ^ 2) * (2 * -2 * t * lam) = ((-2) ^ 2 + t ^ 2) *
      (κ * t * ((-2) ^ 2 + t ^ 2) + (Real.exp 2 * (2 * Real.sin t - t * Real.cos t) * (4 +
          t ^ 2) - 4 * t * lam)) := by
    ring
  rw [this]
  have : 0 ≤ κ * t * ((-2) ^ 2 + t ^ 2) := by positivity
  refine mul_pos h0 ?_
  nlinarith [sq_nonneg t]

end Path

section Algebra



/-! Algebra of the second order term.  Letters: `T = τ`, `e = e^{-τ}`, `r = √p`.  `D = 2τ∂_τ`. -/

/-- `ħ² v₀''/v₀ = A² + ħ² (¾ (A'/A)² - ½ A''/A)` and, for `P = e^l`, `A = P^{1/2}`: the bracket is
`(l'² - 4 l'')/16`. -/
theorem schwarz (l1 l2 : ℂ) :
    3 / 4 * (l1 / 2) ^ 2 - 1 / 2 * (l2 / 2 + (l1 / 2) ^ 2) = (l1 ^ 2 - 4 * l2) / 16 := by ring

/-- `I₂ = ∂_κ Ξ`: pointwise, up to the total derivative `D(p^{1/2}/τ)`.  With `p' = Dp = 2τ(κ -
e(1-τ))`,
`p'' = D²p = 4τ(κ - e(τ²-3τ+1))`:
`p'' p^{-3/2} = ∂_κ (8 e τ(τ-2) p^{-1/2}) + ∂_κ (16 D(p^{1/2}/τ) · (-1/2) ...)`; written out with
`r² = p`. -/
theorem second_order (T e κ r : ℂ) (hT : T ≠ 0) (hr : r ≠ 0) :
    let p1 := 2 * T * (κ - e * (1 - T))
    let p2 := 4 * T * (κ - e * (T ^ 2 - 3 * T + 1))
    -- `F = 16 r/T - 2 (p2/T)/r`,  `∂_κ r = T/(2r)`
    let dF := 16 * (T / (2 * r)) / T - 2 * (4 / r - (p2 / T) * (T / (2 * r)) / r ^ 2)
    -- `G = 8 e T (T-2)/r`, `H = D(r/T) = p1/(2 r T) - 2 r/T`,  `F = G - 8 H`
    p2 / r ^ 3 = dF ∧ 16 * r / T - 2 * (p2 / T) / r = 8 * e * T * (T - 2) / r - 8 * (p1 / (2 * r *
        T) - 2 * r / T) := by
  intro p1 p2 dF
  constructor
  · simp only [dF, p2]; field_simp; ring
  · simp only [p1, p2]; field_simp; ring

end Algebra

section Root

open MeasureTheory Set Filter Topology intervalIntegral

/-- The root of `p = (τ-τ₁)(τ-τ₂)k` on the closed upper half-plane needs ONE factor `i`. -/
theorem root_sq {z₁ z₂ k : ℂ} :
    (Complex.I * (-Complex.I * z₁) ^ (1 / 2 : ℂ) * (-Complex.I * z₂) ^ (1 / 2 : ℂ) * k) ^ 2 =
      z₁ * z₂ * k ^ 2 := by
  have h (z : ℂ) : ((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 2 = -Complex.I * z := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [mul_pow, mul_pow, mul_pow, h, h]
  linear_combination (Complex.I ^ 2 * z₁ * z₂ * k ^ 2 - z₁ * z₂ * k ^ 2) * Complex.I_sq

end Root

section Sqrt

open Complex Set Topology

/-- **Analytic square root on a convex open set**, from `Mathlib.Analysis.Complex.BranchLogRoot`. -/
theorem exists_sqrt_convex {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hne : U.Nonempty) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) (h0 : ∀ z ∈ U, k z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ z ∈ U, s z ^ 2 = k z := by
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U := hc.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace U)
  obtain ⟨s, hs, hs2⟩ := exists_continuousOn_pow_eq hsc hU hk.continuousOn
    (by rintro ⟨z, hz, h⟩; exact h0 z hz h) two_ne_zero
  refine ⟨s, fun z hz => ?_, fun z _ => hs2 z⟩
  have hsz : s z ≠ 0 := fun h => h0 z hz (by rw [← hs2 z, h]; norm_num)
  have cs : ContinuousAt s z := hs.continuousAt (hU.mem_nhds hz)
  have dk : HasDerivAt k (deriv k z) z := (hk.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  -- `s(w) - s(z) = (k(w) - k(z)) / (s(w) + s(z))`
  refine DifferentiableAt.differentiableWithinAt (HasDerivAt.differentiableAt (f' :=
      deriv k z / (2 * s z)) ?_)
  rw [hasDerivAt_iff_tendsto_slope] at dk ⊢
  have h2 : Filter.Tendsto (fun w => s w + s z) (𝓝[≠] z) (𝓝 (2 * s z)) := by
    have := (cs.tendsto.add_const (s z)).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    rwa [← two_mul] at this
  have hne2 : 2 * s z ≠ 0 := mul_ne_zero two_ne_zero hsz
  refine (dk.div h2 hne2).congr' ?_
  filter_upwards [h2.eventually_ne hne2, self_mem_nhdsWithin] with w hw hwz
  have : w - z ≠ 0 := sub_ne_zero.2 hwz
  simp only [slope_def_field, Pi.div_apply, ← hs2]
  field_simp
  ring

end Sqrt

end NextOrder.Fourth.Gauss
