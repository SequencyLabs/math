module

public import NextOrder.OneTheorem.Moser.MoserFlow

/-!
# Pointwise bounds for Moser's map (Lemma 16)

Node N20; `notes/onetheorem/PROOF.md`, Section 9.  `l` is a slowly varying length, `om` a slowly
varying weight, `a = |Z|/l + |DZ| ≤ q` with a small number `q`, and `|∇f|, |∇r| ≤ A₀ f/l`.

* `F4.Scale.norm_fderiv_fld_le`: `|DV_t| ≤ K (|Z|/l + |DZ|)`, `K = 6A₀ + 2`;
* `F4.boot`: a curve with `γ(0) = 0` that is slower than `L/2` as long as `|γ| ≤ L` stays in the
  ball of radius `L` for `0 ≤ t ≤ 2`;
* `F4.Scale.near`, `F4.Scale.near_fderiv`: `|ψ_t(y) - y| ≤ 8 q l(y)`, `|Dψ_t(y) - 1| ≤ 3 K q`;
* `F4.norm_sq_le_integral`: `|γ(T) - γ(0)|² ≤ T ∫_0^T |γ'|²`;
* `F4.Scale.sq_le`: `om(y) (|Dw|² + l⁻²|w|²)(y) ≤ C ∫_0^T G(ψ_t(y)) dt` for `w = id - ψ_T`, where
  `G = om (|DZ|² + l⁻²|Z|²)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper.F4

/-! ## 1. Two lemmas on curves -/

section curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ γ' : ℝ → E}

theorem boot {L : ℝ} (hL : 0 < L) (h0 : γ 0 = 0) (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 2, ‖γ t‖ ≤ L → ‖γ' t‖ < L / 2) :
    ∀ t ∈ Icc (0 : ℝ) 2, ‖γ t‖ ≤ L := by
  have h1 := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := γ) (f' := γ') (a := 0)
    (b := 2) (B := fun t => L / 2 * t) (B' := fun _ => L / 2)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    (by simp [h0]) (fun t => by simpa using (hasDerivAt_id t).const_mul (L / 2))
    (fun t ht he => hb t ⟨ht.1, ht.2.le⟩ (by rw [he]; nlinarith [ht.1, ht.2]))
  intro t ht
  exact (h1 ht).trans (by nlinarith [ht.1, ht.2])

theorem norm_le_two_mul {C : ℝ} (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 2, ‖γ' t‖ ≤ C) : ∀ t ∈ Icc (0 : ℝ) 2, ‖γ t - γ 0‖ ≤ 2 * C := by
  intro t ht
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (f' := γ') (a := 0) (b := 2)
    (C := C) (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => hb t ⟨ht.1, ht.2.le⟩) t ht
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb t ht)
  exact h1.trans (by nlinarith [ht.1, ht.2])

/-- The inequality of Cauchy and Schwarz for the length of a curve. -/
theorem norm_sq_le_integral {b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t, HasDerivAt γ (γ' t) t) (hb : Continuous b) (h : ∀ t ∈ Icc 0 T, ‖γ' t‖ ^ 2 ≤ b t) :
    ‖γ T - γ 0‖ ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, b t := by
  have hI : 0 ≤ ∫ t in (0 : ℝ)..T, b t :=
    intervalIntegral.integral_nonneg hT fun t ht => (sq_nonneg _).trans (h t ht)
  rcases (norm_nonneg (γ T - γ 0)).eq_or_lt with hN | hN
  · rw [← hN]; simpa using mul_nonneg hT hI
  rcases hT.eq_or_lt with hT0 | hT0
  · rw [← hT0] at hN; simp at hN
  set N := ‖γ T - γ 0‖ with hNd
  set I := ∫ t in (0 : ℝ)..T, b t with hId
  have hm : 0 < N / T := div_pos hN hT0
  have h1 : ∀ t, HasDerivAt (fun t => (N / T * t + (N / T)⁻¹ * ∫ s in (0 : ℝ)..t, b s) / 2)
      ((N / T + (N / T)⁻¹ * b t) / 2) t := fun t => by
    have h2 := (hb.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (N / T)⁻¹
    have h3 := (hasDerivAt_id t).const_mul (N / T)
    rw [mul_one] at h3
    exact (h3.add h2).div_const 2
  have h2 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => γ t - γ 0)
    (f' := γ') (a := 0) (b := T)
    (fun t _ => ((hd t).sub_const _).continuousAt.continuousWithinAt)
    (fun t _ => ((hd t).sub_const _).hasDerivWithinAt) (by simp) h1
    (fun t ht => by
      have h3 := h t ⟨ht.1, ht.2.le⟩
      have h4 : 2 * ‖γ' t‖ ≤ N / T + (N / T)⁻¹ * ‖γ' t‖ ^ 2 := by
        have h5 : N / T + (N / T)⁻¹ * ‖γ' t‖ ^ 2 - 2 * ‖γ' t‖ =
            (N / T)⁻¹ * (N / T - ‖γ' t‖) ^ 2 := by field_simp; ring
        nlinarith [mul_nonneg (inv_pos.2 hm).le (sq_nonneg (N / T - ‖γ' t‖))]
      have h6 : (N / T)⁻¹ * ‖γ' t‖ ^ 2 ≤ (N / T)⁻¹ * b t := by gcongr
      linarith) (right_mem_Icc.2 hT)
  have h3 : N ≤ (N + T / N * I) / 2 := by
    refine h2.trans_eq ?_
    rw [← hId, inv_div, div_mul_cancel₀ _ hT0.ne']
  have h4 : N ≤ T / N * I := by linarith
  calc N ^ 2 = N * N := sq N
    _ ≤ T / N * I * N := by gcongr
    _ = T * I := by field_simp

end curves

/-! ## 2. The scale -/

variable {d : ℕ}

/-- The length `l`, the weight `om` and the size of `Z`. -/
structure Scale (A₀ q : ℝ) (f r l om : Pos d → ℝ) (Z : Pos d → Pos d) : Prop where
  l_pos : ∀ x, 0 < l x
  om_pos : ∀ x, 0 < om x
  gf : ∀ x, ‖fderiv ℝ f x‖ ≤ A₀ * f x / l x
  gr : ∀ x, ‖fderiv ℝ r x‖ ≤ A₀ * f x / l x
  size : ∀ x, ‖Z x‖ / l x + ‖fderiv ℝ Z x‖ ≤ q
  slow : ∀ x y, ‖x - y‖ ≤ l x → l y ≤ 2 * l x ∧ l x ≤ 2 * l y ∧ om y ≤ A₀ * om x

variable {A₀ q : ℝ} {f r l om : Pos d → ℝ} {Z : Pos d → Pos d}

theorem Scale.one_le (S : Scale A₀ q f r l om Z) : 1 ≤ A₀ := by
  have h1 := (S.slow 0 0 (by simpa using (S.l_pos 0).le)).2.2
  have h2 := S.om_pos 0
  by_contra h
  nlinarith

theorem Scale.norm_Z_le (S : Scale A₀ q f r l om Z) (x : Pos d) : ‖Z x‖ ≤ q * l x := by
  have h1 := S.size x
  have h2 : ‖Z x‖ / l x ≤ q := by linarith [norm_nonneg (fderiv ℝ Z x)]
  rwa [div_le_iff₀ (S.l_pos x)] at h2

/-- `|DV_t| ≤ K(|Z|/l + |DZ|)`. -/
theorem Scale.norm_fderiv_fld_le (S : Scale A₀ q f r l om Z) (D : Data f r Z) (t : ℝ) (x : Pos d) :
    ‖fderiv ℝ (fld f r Z t) x‖ ≤ (6 * A₀ + 2) * (‖Z x‖ / l x + ‖fderiv ℝ Z x‖) := by
  have hA := S.one_le
  have hl := S.l_pos x
  have hf := D.pos x
  have hF := D.ft_pos t x
  have hF2 := D.half_le t x
  have hcs : 0 ≤ Real.cos t ^ 2 ∧ Real.cos t ^ 2 ≤ 1 := ⟨sq_nonneg _, Real.cos_sq_le_one t⟩
  set c := Real.cos t ^ 2 with hc
  have h1 : HasFDerivAt f _ x := (D.hf.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt r _ x := (D.hr.differentiable (by simp) x).hasFDerivAt
  have h3 : HasFDerivAt Z _ x := (D.hZ.differentiable (by simp) x).hasFDerivAt
  have h4 : HasFDerivAt (ft f r t) (fderiv ℝ f x + c • fderiv ℝ r x) x := h1.add (h2.const_mul c)
  have h5 : HasFDerivAt (fun y => f y / ft f r t y)
      ((ft f r t x ^ 2)⁻¹ • (c • (r x • fderiv ℝ f x - f x • fderiv ℝ r x))) x := by
    have e0 : HasFDerivAt (fun y => (ft f r t y)⁻¹) _ x :=
      (hasDerivAt_inv hF.ne').comp_hasFDerivAt x h4
    simp only [div_eq_mul_inv]
    refine (h1.mul e0).congr_fderiv ?_
    have e1 : (ft f r t x)⁻¹ = (ft f r t x ^ 2)⁻¹ * (f x + c * r x) := by
      have : f x + c * r x = ft f r t x := rfl
      rw [this]; field_simp
    refine ContinuousLinearMap.ext fun a => ?_
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply, smul_eq_mul]
    rw [e1]
    ring
  have h6 : HasFDerivAt (fld f r Z t) _ x := (h5.const_mul (Real.sin (2 * t))).smul h3
  have b1 : ‖(ft f r t x ^ 2)⁻¹ • (c • (r x • fderiv ℝ f x - f x • fderiv ℝ r x))‖ ≤
      6 * A₀ / l x := by
    have e1 : ‖r x • fderiv ℝ f x - f x • fderiv ℝ r x‖ ≤ 3 / 2 * (A₀ * f x ^ 2 / l x) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hf]
      calc |r x| * ‖fderiv ℝ f x‖ + f x * ‖fderiv ℝ r x‖ ≤
          f x / 2 * (A₀ * f x / l x) + f x * (A₀ * f x / l x) := by
            gcongr
            · exact D.small x
            · exact S.gf x
            · exact S.gr x
        _ = _ := by ring
    have e2 : (ft f r t x ^ 2)⁻¹ ≤ 4 * (f x ^ 2)⁻¹ := by
      rw [show 4 * (f x ^ 2)⁻¹ = ((f x / 2) ^ 2)⁻¹ by field_simp; norm_num]
      gcongr
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcs.1,
      abs_of_nonneg (by positivity)]
    calc _ ≤ 4 * (f x ^ 2)⁻¹ * (1 * (3 / 2 * (A₀ * f x ^ 2 / l x))) := by
          gcongr
          exact hcs.2
      _ = _ := by field_simp; norm_num
  have b2 : |Real.sin (2 * t) * (f x / ft f r t x)| ≤ 2 := by
    have e3 : f x / ft f r t x ≤ 2 := by rw [div_le_iff₀ hF]; linarith
    rw [abs_mul, abs_of_nonneg (div_pos hf hF).le]
    calc |Real.sin (2 * t)| * (f x / ft f r t x) ≤ 1 * 2 := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = 2 := one_mul 2
  have b3 := Real.abs_sin_le_one (2 * t)
  rw [h6.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc _ ≤ 2 * ‖fderiv ℝ Z x‖ + 1 * (6 * A₀ / l x) * ‖Z x‖ := by gcongr
    _ = 6 * A₀ * (‖Z x‖ / l x) + 2 * ‖fderiv ℝ Z x‖ := by ring
    _ ≤ _ := by
        have e4 : 0 ≤ ‖Z x‖ / l x := by positivity
        have e5 := norm_nonneg (fderiv ℝ Z x)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A₀) e5]

/-! ## 3. The flow for `0 ≤ t ≤ 2` -/

section flow

variable {ψ φ : ℝ → Pos d → Pos d}

/-- `|ψ_t(y) - y| ≤ 8 q l(y)`. -/
theorem Scale.near (S : Scale A₀ q f r l om Z) (D : Data f r Z) (F : TFlow (fld f r Z) ψ φ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 16) (y : Pos d) :
    ∀ t ∈ Icc (0 : ℝ) 2, ‖ψ t y - y‖ ≤ 8 * q * l y := by
  have hl := S.l_pos y
  have hd : ∀ t, HasDerivAt (fun t => ψ t y - y) (fld f r Z t (ψ t y)) t := fun t =>
    (F.deriv t y).sub_const y
  have h1 : ∀ t, ‖ψ t y - y‖ ≤ l y → ‖fld f r Z t (ψ t y)‖ ≤ 4 * q * l y := fun t ht => by
    have h2 := (S.slow y (ψ t y) (by rwa [norm_sub_rev])).1
    calc _ ≤ 2 * ‖Z (ψ t y)‖ := D.norm_fld_le t _
      _ ≤ 2 * (q * l (ψ t y)) := by gcongr; exact S.norm_Z_le _
      _ ≤ 2 * (q * (2 * l y)) := by gcongr
      _ = _ := by ring
  have h2 := boot hl (by simp [F.zero]) hd fun t _ ht => (h1 t ht).trans_lt (by nlinarith)
  intro t ht
  have h3 := norm_le_two_mul hd (fun t ht => h1 t (h2 t ht)) t ht
  simp only [F.zero, sub_self, sub_zero] at h3
  linarith

/-- `y` lies in the ball of radius `l(x)` around `x = ψ_t(y)`. -/
theorem Scale.back (S : Scale A₀ q f r l om Z) (D : Data f r Z) (F : TFlow (fld f r Z) ψ φ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 16) (y : Pos d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    l (ψ t y) ≤ 2 * l y ∧ om y ≤ A₀ * om (ψ t y) := by
  have hl := S.l_pos y
  have h1 := S.near D F hq0 hq y t ht
  have h2 : ‖ψ t y - y‖ ≤ l y / 2 := h1.trans (by nlinarith)
  have h3 := S.slow y (ψ t y) (by rw [norm_sub_rev]; linarith)
  exact ⟨h3.1, (S.slow (ψ t y) y (by linarith [h3.2.1])).2.2⟩

/-- `|Dψ_t(y) - 1| ≤ 3 K q`. -/
theorem Scale.near_fderiv (S : Scale A₀ q f r l om Z) (D : Data f r Z)
    (F : TFlow (fld f r Z) ψ φ) (hq : (6 * A₀ + 2) * q ≤ 1 / 16) (y : Pos d) :
    ∀ t ∈ Icc (0 : ℝ) 2, ‖fderiv ℝ (ψ t) y - 1‖ ≤ 1 / 2 ∧
      ‖fderiv ℝ (ψ t) y - 1‖ ≤ 3 * (6 * A₀ + 2) * q := by
  have hA := S.one_le
  have h0 : fderiv ℝ (ψ 0) y = 1 := by
    have : ψ 0 = id := funext F.zero
    rw [this, fderiv_id]; rfl
  have hd : ∀ t, HasDerivAt (fun t => fderiv ℝ (ψ t) y - 1)
      ((fderiv ℝ (fld f r Z t) (ψ t y)).comp (fderiv ℝ (ψ t) y)) t := fun t =>
    (F.deriv_fderiv t y).sub_const 1
  have h1 : ∀ t, ‖fderiv ℝ (ψ t) y - 1‖ ≤ 1 / 2 →
      ‖(fderiv ℝ (fld f r Z t) (ψ t y)).comp (fderiv ℝ (ψ t) y)‖ ≤
        (6 * A₀ + 2) * q * (3 / 2) := fun t ht => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 : ‖fderiv ℝ (ψ t) y‖ ≤ 3 / 2 := by
      have h3 := norm_add_le (fderiv ℝ (ψ t) y - 1) 1
      rw [sub_add_cancel] at h3
      have h4 : ‖(1 : Pos d →L[ℝ] Pos d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith
    have h5 : 0 ≤ (6 * A₀ + 2) * q :=
      mul_nonneg (by linarith) ((by positivity [S.l_pos y] : (0 : ℝ) ≤ _).trans (S.size y))
    gcongr
    refine (S.norm_fderiv_fld_le D t _).trans ?_
    gcongr
    exact S.size _
  have h2 := boot (by norm_num : (0 : ℝ) < 1 / 2) (by simp [h0]) hd fun t _ ht =>
    (h1 t ht).trans_lt (by linarith)
  intro t ht
  refine ⟨h2 t ht, ?_⟩
  have h3 := norm_le_two_mul hd (fun t ht => h1 t (h2 t ht)) t ht
  simp only [h0, sub_self, sub_zero] at h3
  linarith

/-! ## 4. Weighted squares -/

/-- `G = om (|DZ|² + l⁻²|Z|²)`. -/
noncomputable def sqd (l om : Pos d → ℝ) (Z : Pos d → Pos d) (x : Pos d) : ℝ :=
  om x * (‖fderiv ℝ Z x‖ ^ 2 + (l x)⁻¹ ^ 2 * ‖Z x‖ ^ 2)

/-- **The pointwise bound** for `w = id - ψ_T`:
`om(y) (|Dw|² + l⁻²|w|²)(y) ≤ C ∫_0^T G(ψ_t(y)) dt`. -/
theorem Scale.sq_le (S : Scale A₀ q f r l om Z) (D : Data f r Z) (F : TFlow (fld f r Z) ψ φ)
    (hG : Continuous (sqd l om Z)) (hq0 : 0 ≤ q) (hq : (6 * A₀ + 2) * q ≤ 1 / 16) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 2) (y : Pos d) :
    om y * (‖fderiv ℝ (ψ T) y - 1‖ ^ 2 + (l y)⁻¹ ^ 2 * ‖ψ T y - y‖ ^ 2) ≤
      2 * (A₀ * (16 + 5 * (6 * A₀ + 2) ^ 2)) * ∫ t in (0 : ℝ)..T, sqd l om Z (ψ t y) := by
  have hA := S.one_le
  have hl := S.l_pos y
  have ho := S.om_pos y
  have hq' : q ≤ 1 / 16 := by nlinarith
  have hsub : ∀ t ∈ Icc 0 T, t ∈ Icc (0 : ℝ) 2 := fun t ht => ⟨ht.1, ht.2.trans hT⟩
  have hGc : Continuous fun t => sqd l om Z (ψ t y) :=
    hG.comp (F.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  set K := 6 * A₀ + 2 with hK
  have h0 : fderiv ℝ (ψ 0) y = 1 := by
    have : ψ 0 = id := funext F.zero
    rw [this, fderiv_id]; rfl
  set I := ∫ t in (0 : ℝ)..T, sqd l om Z (ψ t y) with hI
  have hG0 : ∀ x, 0 ≤ sqd l om Z x := fun x => mul_nonneg (S.om_pos x).le (by positivity)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hT0 fun t _ => hG0 _
  -- the map
  have h1 : ‖ψ T y - y‖ ^ 2 ≤ T * ((om y)⁻¹ * l y ^ 2 * (16 * A₀) * I) := by
    have h2 := norm_sq_le_integral hT0 (fun t => F.deriv t y)
      (hGc.const_mul ((om y)⁻¹ * l y ^ 2 * (16 * A₀))) fun t ht => by
        obtain ⟨b1, b2⟩ := S.back D F hq0 hq' y (hsub t ht)
        have hlx := S.l_pos (ψ t y)
        have hox := S.om_pos (ψ t y)
        have h3 : 1 ≤ (om y)⁻¹ * (A₀ * om (ψ t y)) := by
          rw [inv_mul_eq_div, one_le_div ho]; exact b2
        have h4 : 1 ≤ l y ^ 2 * (4 * (l (ψ t y))⁻¹ ^ 2) := by
          have h5 : 1 ≤ 2 * l y * (l (ψ t y))⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div hlx]; exact b1
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ (2 * l y * (l (ψ t y))⁻¹) ^ 2 := by gcongr
            _ = _ := by ring
        calc ‖fld f r Z t (ψ t y)‖ ^ 2 ≤ (2 * ‖Z (ψ t y)‖) ^ 2 := by
              gcongr; exact D.norm_fld_le t _
          _ = 1 * 1 * (4 * ‖Z (ψ t y)‖ ^ 2) := by ring
          _ ≤ ((om y)⁻¹ * (A₀ * om (ψ t y))) * (l y ^ 2 * (4 * (l (ψ t y))⁻¹ ^ 2)) *
              (4 * ‖Z (ψ t y)‖ ^ 2) := by gcongr
          _ = (om y)⁻¹ * l y ^ 2 * (16 * A₀) *
              (om (ψ t y) * (0 + (l (ψ t y))⁻¹ ^ 2 * ‖Z (ψ t y)‖ ^ 2)) := by ring
          _ ≤ _ := by
              rw [sqd]
              gcongr
              positivity
    rw [intervalIntegral.integral_const_mul] at h2
    simpa [F.zero] using h2
  -- its derivative
  have h2 : ‖fderiv ℝ (ψ T) y - 1‖ ^ 2 ≤ T * ((om y)⁻¹ * (A₀ * (5 * K ^ 2)) * I) := by
    have h3 := norm_sq_le_integral hT0 (fun t => F.deriv_fderiv t y)
      (hGc.const_mul ((om y)⁻¹ * (A₀ * (5 * K ^ 2)))) fun t ht => by
        obtain ⟨-, b2⟩ := S.back D F hq0 hq' y (hsub t ht)
        have hox := S.om_pos (ψ t y)
        have hlx := S.l_pos (ψ t y)
        have h3 : 1 ≤ (om y)⁻¹ * (A₀ * om (ψ t y)) := by
          rw [inv_mul_eq_div, one_le_div ho]; exact b2
        have h4 : ‖fderiv ℝ (ψ t) y‖ ≤ 3 / 2 := by
          have h3 := norm_add_le (fderiv ℝ (ψ t) y - 1) 1
          rw [sub_add_cancel] at h3
          have h4 : ‖(1 : Pos d →L[ℝ] Pos d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          linarith [(S.near_fderiv D F hq y t (hsub t ht)).1]
        set u := (l (ψ t y))⁻¹ * ‖Z (ψ t y)‖ with hu
        set v := ‖fderiv ℝ Z (ψ t y)‖ with hv
        have h5 : ‖(fderiv ℝ (fld f r Z t) (ψ t y)).comp (fderiv ℝ (ψ t) y)‖ ≤
            K * (u + v) * (3 / 2) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have h6 := S.norm_fderiv_fld_le D t (ψ t y)
          rw [div_eq_inv_mul] at h6
          gcongr
        calc _ ≤ (K * (u + v) * (3 / 2)) ^ 2 := by gcongr
          _ = 9 / 4 * K ^ 2 * (u + v) ^ 2 := by ring
          _ ≤ 5 * K ^ 2 * (v ^ 2 + u ^ 2) := by
              nlinarith [sq_nonneg (K * (u - v)), sq_nonneg (K * u), sq_nonneg (K * v)]
          _ = 1 * (5 * K ^ 2 * (v ^ 2 + u ^ 2)) := (one_mul _).symm
          _ ≤ ((om y)⁻¹ * (A₀ * om (ψ t y))) * (5 * K ^ 2 * (v ^ 2 + u ^ 2)) := by gcongr
          _ = _ := by rw [sqd, hu, mul_pow]; ring
    rw [intervalIntegral.integral_const_mul] at h3
    simpa [h0] using h3
  calc _ ≤ om y * (T * ((om y)⁻¹ * (A₀ * (5 * K ^ 2)) * I) +
        (l y)⁻¹ ^ 2 * (T * ((om y)⁻¹ * l y ^ 2 * (16 * A₀) * I))) := by gcongr
    _ = T * (A₀ * (16 + 5 * K ^ 2)) * I := by field_simp; ring
    _ ≤ _ := by gcongr

end flow

end NextOrder.OneTheorem.Upper.F4
