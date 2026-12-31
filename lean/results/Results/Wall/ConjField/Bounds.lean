import Results.Wall.Defs

/-! Exponentials of bounded operators: intertwining, kernels, and the two bounds for the
rotated annihilator `exp(-tA) a exp(tA') - a`. -/

set_option autoImplicit false

open NormedSpace
open scoped Nat

noncomputable section

namespace Results.Wall.ConjFieldAux

section Alg

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- Second-order remainder of the exponential in a Banach algebra. -/
theorem norm_exp_sub_one_sub_le (x : 𝔸) (hx : ‖x‖ ≤ 1) : ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  have h1 : HasSum (fun n : ℕ => ((n + 2)!⁻¹ : ℂ) • x ^ (n + 2))
      (exp x - ∑ i ∈ Finset.range 2, ((i !⁻¹ : ℂ)) • x ^ i) :=
    (hasSum_nat_add_iff' 2).2 (exp_series_hasSum_exp' (𝕂 := ℂ) x)
  have h2 : HasSum (fun n : ℕ => ‖x‖ ^ (n + 2) / ((n + 2)! : ℝ))
      (Real.exp ‖x‖ - ∑ i ∈ Finset.range 2, ‖x‖ ^ i / (i ! : ℝ)) := by
    refine (hasSum_nat_add_iff' 2).2 ?_
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp ‖x‖
  have e1 : ∑ i ∈ Finset.range 2, ((i !⁻¹ : ℂ)) • x ^ i = 1 + x := by
    simp [Finset.sum_range_succ]
  have e2 : ∑ i ∈ Finset.range 2, ‖x‖ ^ i / (i ! : ℝ) = 1 + ‖x‖ := by
    simp [Finset.sum_range_succ]
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ‖exp x - (1 + x)‖ ≤ Real.exp ‖x‖ - (1 + ‖x‖) := by
    rw [← h1.tsum_eq]
    refine tsum_of_norm_bounded h2 fun n => ?_
    rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)
  have h4 := Real.abs_exp_sub_one_sub_id_le (x := ‖x‖) (by rwa [abs_norm])
  rw [sub_sub]
  refine h3.trans ?_
  rw [← sub_sub]
  exact (le_abs_self _).trans h4

/-- First-order remainder of the exponential. -/
theorem norm_exp_sub_one_le (x : 𝔸) (hx : ‖x‖ ≤ 1) : ‖exp x - 1‖ ≤ 2 * ‖x‖ := by
  have h := norm_exp_sub_one_sub_le x hx
  have h' : ‖exp x - 1‖ ≤ ‖exp x - 1 - x‖ + ‖x‖ := by
    have := norm_add_le (exp x - 1 - x) x
    rwa [sub_add_cancel] at this
  have h'' : ‖x‖ ^ 2 ≤ ‖x‖ := by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  linarith

/-- `exp (-x) * exp x = 1`. -/
theorem exp_neg_mul_exp (x : 𝔸) : exp (-x) * exp x = 1 := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  rw [← exp_add_of_commute (Commute.neg_left (Commute.refl x)), neg_add_cancel, exp_zero]

/-- `exp (x + y) = exp x * exp y` for commuting `x`, `y`. -/
theorem exp_add_comm' {x y : 𝔸} (h : Commute x y) : exp (x + y) = exp x * exp y := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  exact exp_add_of_commute h

end Alg

section Op

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- An operator that intertwines `X` and `Y` intertwines their exponentials. -/
theorem exp_intertwine (a : E →L[ℂ] F) (X : E →L[ℂ] E) (Y : F →L[ℂ] F) (h : a ∘L X = Y ∘L a) :
    a ∘L exp X = exp Y ∘L a := by
  have hn : ∀ n : ℕ, a ∘L (X ^ n) = (Y ^ n) ∘L a := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc, h,
        ← ContinuousLinearMap.comp_assoc]
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) X).mapL (ContinuousLinearMap.compL ℂ E E F a)
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) Y).mapL
    ((ContinuousLinearMap.compL ℂ E F F).flip a)
  refine h1.unique ?_
  have he : (fun n : ℕ => ContinuousLinearMap.compL ℂ E E F a ((n !⁻¹ : ℂ) • X ^ n))
      = fun n : ℕ => (ContinuousLinearMap.compL ℂ E F F).flip a ((n !⁻¹ : ℂ) • Y ^ n) := by
    funext n
    rw [map_smul, map_smul]
    exact congrArg _ (hn n)
  rw [he]
  exact h2

/-- A vector killed by `A` is fixed by `exp A`. -/
theorem exp_apply_of_apply_eq_zero (A : E →L[ℂ] E) (v : E) (h : A v = 0) : exp A v = v := by
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL (ContinuousLinearMap.apply ℂ E v)
  have h2 : HasSum (fun n : ℕ => ContinuousLinearMap.apply ℂ E v ((n !⁻¹ : ℂ) • A ^ n))
      (ContinuousLinearMap.apply ℂ E v (((0 : ℕ) !⁻¹ : ℂ) • A ^ 0)) := by
    refine hasSum_single 0 fun n hn => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_smul, ContinuousLinearMap.apply_apply, pow_succ, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, h, map_zero, smul_zero]
  have h3 := h1.unique h2
  simpa using h3

/-- `‖exp Z - 1‖ ≤ 2|t|` when `‖Z‖ ≤ |t| ≤ 1`. -/
theorem norm_exp_sub_one_le' (Z : E →L[ℂ] E) {t : ℝ} (hZ : ‖Z‖ ≤ |t|) (ht : |t| ≤ 1) :
    ‖exp Z - 1‖ ≤ 2 * |t| :=
  (norm_exp_sub_one_le Z (hZ.trans ht)).trans (by linarith)

/-- The first-order terms of `exp Z - 1` and `exp (-Z) - 1` cancel. -/
theorem norm_exp_pair_le (Z : E →L[ℂ] E) {t : ℝ} (hZ : ‖Z‖ ≤ |t|) (ht : |t| ≤ 1) :
    ‖(exp Z - 1) + (exp (-Z) - 1)‖ ≤ 2 * t ^ 2 := by
  have h1 := norm_exp_sub_one_sub_le Z (hZ.trans ht)
  have h2 := norm_exp_sub_one_sub_le (-Z) (by rw [norm_neg]; exact hZ.trans ht)
  rw [norm_neg] at h2
  have h3 : ‖Z‖ ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have e : (exp Z - 1) + (exp (-Z) - 1) = (exp Z - 1 - Z) + (exp (-Z) - 1 - -Z) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- `exp(-tA) a exp(tA') - a`. -/
def rot (A : F →L[ℂ] F) (A' : E →L[ℂ] E) (a : E →L[ℂ] F) (t : ℝ) : E →L[ℂ] F :=
  exp (((-t : ℝ) : ℂ) • A) ∘L a ∘L exp ((t : ℂ) • A') - a

/-- The norm of `t A` is at most `|t|`. -/
theorem norm_ofReal_smul_le {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G] {x : G}
    (hx : ‖x‖ ≤ 1) (t : ℝ) : ‖(t : ℂ) • x‖ ≤ |t| := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

omit [CompleteSpace E] [CompleteSpace F] in
/-- Splitting `(1 + P) a (1 + Q) - a`. -/
theorem split_rot (X : F →L[ℂ] F) (Y : E →L[ℂ] E) (a : E →L[ℂ] F) :
    X ∘L a ∘L Y - a = (X - 1) ∘L a + a ∘L (Y - 1) + (X - 1) ∘L a ∘L (Y - 1) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    map_sub]
  abel

omit [CompleteSpace E] [CompleteSpace F] in
/-- A composition bound. -/
theorem norm_comp_le' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (X : F →L[ℂ] G)
    (Y : E →L[ℂ] F) {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) : ‖X ∘L Y‖ ≤ x * y :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- First-order bound for the rotated operator. -/
theorem norm_rot_le (A : F →L[ℂ] F) (A' : E →L[ℂ] E) (a : E →L[ℂ] F) (hA : ‖A‖ ≤ 1)
    (hA' : ‖A'‖ ≤ 1) (ha : ‖a‖ ≤ 1) {t : ℝ} (ht : |t| ≤ 1) : ‖rot A A' a t‖ ≤ 8 * |t| := by
  set X := ((-t : ℝ) : ℂ) • A with hX
  set Y := (t : ℂ) • A' with hY
  have nX : ‖X‖ ≤ |t| := by
    have := norm_ofReal_smul_le hA (-t)
    rwa [abs_neg] at this
  have nY : ‖Y‖ ≤ |t| := norm_ofReal_smul_le hA' t
  have eX : ‖exp X - 1‖ ≤ 2 * |t| :=
    (norm_exp_sub_one_le X (nX.trans ht)).trans (by linarith)
  have eY : ‖exp Y - 1‖ ≤ 2 * |t| :=
    (norm_exp_sub_one_le Y (nY.trans ht)).trans (by linarith)
  have h1 := norm_comp_le' _ _ eX ha
  have h2 := norm_comp_le' _ _ ha eY
  have h3 := norm_comp_le' _ _ eX (norm_comp_le' _ _ ha eY)
  have h4 : |t| * |t| ≤ |t| := mul_le_of_le_one_left (abs_nonneg _) ht
  rw [rot, ← hX, ← hY, split_rot]
  refine (norm_add₃_le).trans ?_
  nlinarith

/-- Second-order bound: the first-order terms of `rot t + rot (-t)` cancel. -/
theorem norm_rot_add_le (A : F →L[ℂ] F) (A' : E →L[ℂ] E) (a : E →L[ℂ] F) (hA : ‖A‖ ≤ 1)
    (hA' : ‖A'‖ ≤ 1) (ha : ‖a‖ ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    ‖rot A A' a t + rot A A' a (-t)‖ ≤ 12 * t ^ 2 := by
  set X := ((-t : ℝ) : ℂ) • A with hX
  set Y := (t : ℂ) • A' with hY
  have hX' : ((-(-t) : ℝ) : ℂ) • A = -X := by
    rw [hX, ← neg_smul]
    push_cast
    rfl
  have hY' : ((-t : ℝ) : ℂ) • A' = -Y := by
    rw [hY, ← neg_smul]
    push_cast
    rfl
  have nX : ‖X‖ ≤ |t| := by
    have := norm_ofReal_smul_le hA (-t)
    rwa [abs_neg] at this
  have nY : ‖Y‖ ≤ |t| := norm_ofReal_smul_le hA' t
  have nX' : ‖-X‖ ≤ |t| := by rwa [norm_neg]
  have nY' : ‖-Y‖ ≤ |t| := by rwa [norm_neg]
  have e : rot A A' a t + rot A A' a (-t)
      = ((exp X - 1) + (exp (-X) - 1)) ∘L a + a ∘L ((exp Y - 1) + (exp (-Y) - 1))
        + ((exp X - 1) ∘L a ∘L (exp Y - 1) + (exp (-X) - 1) ∘L a ∘L (exp (-Y) - 1)) := by
    rw [rot, rot, hX', hY', ← hX, ← hY, split_rot, split_rot, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
    abel
  have h1 := norm_comp_le' _ _ (norm_exp_pair_le X nX ht) ha
  have h2 := norm_comp_le' _ _ ha (norm_exp_pair_le Y nY ht)
  have h3 := norm_comp_le' _ _ (norm_exp_sub_one_le' X nX ht)
    (norm_comp_le' _ _ ha (norm_exp_sub_one_le' Y nY ht))
  have h4 := norm_comp_le' _ _ (norm_exp_sub_one_le' (-X) nX' ht)
    (norm_comp_le' _ _ ha (norm_exp_sub_one_le' (-Y) nY' ht))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
  have h5 : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
  nlinarith

omit [CompleteSpace F] in
/-- The rotated operator vanishes on a range that `A'` and `a` kill. -/
theorem rot_comp_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (A : F →L[ℂ] F)
    (A' : E →L[ℂ] E) (a : E →L[ℂ] F) (P : G →L[ℂ] E) (h1 : A' ∘L P = 0) (h2 : a ∘L P = 0)
    (t : ℝ) : rot A A' a t ∘L P = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hA : ((t : ℂ) • A') (P v) = 0 := by
    have : A' (P v) = 0 := by
      have := DFunLike.congr_fun h1 v
      simpa using this
    rw [smul_apply, this, smul_zero]
  have ha : a (P v) = 0 := by
    have := DFunLike.congr_fun h2 v
    simpa using this
  simp only [rot, ContinuousLinearMap.comp_apply, sub_apply,
    exp_apply_of_apply_eq_zero _ _ hA, ha, map_zero, sub_zero, zero_apply]

end Op

end Results.Wall.ConjFieldAux
