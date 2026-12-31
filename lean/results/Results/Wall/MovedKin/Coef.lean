import Results.Wall.Moved

/-! Package A34: the coefficients of the moved kinetic form and of the generator, as bounded
continuous functions of the positions that depend holomorphically on the time `t`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BoundedContinuousFunction
open D69N (E3 Pos Molecule)
open Results.Wall.MovedAux (ev)

noncomputable section

namespace Results.Wall.MovedKinAux

variable {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} {n : ℕ}

/-! ### The derivatives of the displacement -/

/-- `∂_e w`. -/
def de (w : E3 → ℝ) (e : E3) (y : E3) : ℝ := fderiv ℝ w y e

/-- `∂_a w`. -/
def dw (w : E3 → ℝ) (a : Fin 3) (y : E3) : ℝ := fderiv ℝ w y (ev a)

/-- `∂_a ∂_e w`. -/
def dae (w : E3 → ℝ) (e : E3) (a : Fin 3) (y : E3) : ℝ := fderiv ℝ (de w e) y (ev a)

/-- `∂_e ∂_e w`. -/
def dee (w : E3 → ℝ) (e : E3) (y : E3) : ℝ := fderiv ℝ (de w e) y e

/-- The unit vectors have norm one. -/
theorem norm_ev (a : Fin 3) : ‖ev a‖ = 1 := by simp [ev]

/-- `∂_e w` is smooth. -/
theorem contDiff_de (h : IsPush U mol w e) : ContDiff ℝ ∞ (de w e) :=
  (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const

/-- The first derivative is bounded by one. -/
theorem norm_fderiv_w (h : IsPush U mol w e) (y : E3) : ‖fderiv ℝ w y‖ ≤ 1 := by
  have := h.small 1 (by norm_num) y
  rwa [norm_iteratedFDeriv_one] at this

/-- `∂_e w` has a derivative bounded by one. -/
theorem norm_fderiv_de (h : IsPush U mol w e) (y : E3) : ‖fderiv ℝ (de w e) y‖ ≤ 1 := by
  have h2 : ‖fderiv ℝ (fderiv ℝ w) y‖ ≤ 1 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h.small 2 le_rfl y
  have hd : DifferentiableAt ℝ (fderiv ℝ w) y :=
    ((h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  have h3 : fderiv ℝ (de w e) y = (fderiv ℝ (fderiv ℝ w) y).flip e := by
    have h4 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const e y)
    have h5 : fderiv ℝ (de w e) y = _ := h4.fderiv
    rw [h5, ContinuousLinearMap.comp_zero, zero_add]
  rw [h3]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [ContinuousLinearMap.flip_apply, one_mul]
  have h6 := (fderiv ℝ (fderiv ℝ w) y).le_of_opNorm_le h2 v
  rw [one_mul] at h6
  have h7 := (fderiv ℝ (fderiv ℝ w) y v).le_of_opNorm_le h6 e
  rwa [h.unit, mul_one] at h7

/-- The displacement is bounded by one. -/
theorem abs_w (h : IsPush U mol w e) (y : E3) : ‖w y‖ ≤ 1 := by
  have := h.small 0 (by norm_num) y
  rwa [norm_iteratedFDeriv_zero] at this

/-- `∂_e w` is bounded by one. -/
theorem abs_de (h : IsPush U mol w e) (y : E3) : ‖de w e y‖ ≤ 1 := by
  have := (fderiv ℝ w y).le_of_opNorm_le (norm_fderiv_w h y) e
  rwa [h.unit, mul_one] at this

/-- `∂_a w` is bounded by one. -/
theorem abs_dw (h : IsPush U mol w e) (a : Fin 3) (y : E3) : ‖dw w a y‖ ≤ 1 := by
  have := (fderiv ℝ w y).le_of_opNorm_le (norm_fderiv_w h y) (ev a)
  rwa [norm_ev, mul_one] at this

/-- `∂_a ∂_e w` is bounded by one. -/
theorem abs_dae (h : IsPush U mol w e) (a : Fin 3) (y : E3) : ‖dae w e a y‖ ≤ 1 := by
  have := (fderiv ℝ (de w e) y).le_of_opNorm_le (norm_fderiv_de h y) (ev a)
  rwa [norm_ev, mul_one] at this

/-- `∂_e ∂_e w` is bounded by one. -/
theorem abs_dee (h : IsPush U mol w e) (y : E3) : ‖dee w e y‖ ≤ 1 := by
  have := (fderiv ℝ (de w e) y).le_of_opNorm_le (norm_fderiv_de h y) e
  rwa [h.unit, mul_one] at this

/-- All the functions vanish off `U`. -/
theorem off (h : IsPush U mol w e) {y : E3} (hy : y ∉ U) :
    w y = 0 ∧ de w e y = 0 ∧ (∀ a, dw w a y = 0) ∧ (∀ a, dae w e a y = 0) ∧ dee w e y = 0 := by
  have h1 : y ∉ tsupport w := fun h' => hy (h.supp h')
  have h2 : fderiv ℝ w y = 0 := fderiv_of_notMem_tsupport ℝ h1
  have h3 : y ∉ tsupport (de w e) := fun h' => h1 (tsupport_fderiv_apply_subset ℝ e h')
  have h4 : fderiv ℝ (de w e) y = 0 := fderiv_of_notMem_tsupport ℝ h3
  refine ⟨image_eq_zero_of_notMem_tsupport h1, ?_, fun a => ?_, fun a => ?_, ?_⟩
  · simp [de, h2]
  · simp [dw, h2]
  · simp [dae, h4]
  · simp [dee, h4]

/-! ### The functions of the positions -/

/-- A continuous function of one electron, bounded by one. -/
def lf (f : E3 → ℝ) (hf : Continuous f) (hb : ∀ y, ‖f y‖ ≤ 1) (j : Fin n) : Pos n →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f (x j) : ℂ))
    (Complex.continuous_ofReal.comp (hf.comp (continuous_apply j))) 1
    (fun x => by rw [Complex.norm_real]; exact hb _)

/-- `w(x_j)`. -/
def bW (h : IsPush U mol w e) (j : Fin n) : Pos n →ᵇ ℂ := lf w h.smooth.continuous (abs_w h) j

/-- `∂_e w(x_j)`. -/
def bWe (h : IsPush U mol w e) (j : Fin n) : Pos n →ᵇ ℂ :=
  lf (de w e) (contDiff_de h).continuous (abs_de h) j

/-- `∂_a w(x_j)`. -/
def bWa (h : IsPush U mol w e) (j : Fin n) (a : Fin 3) : Pos n →ᵇ ℂ :=
  lf (dw w a) ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const) (abs_dw h a) j

/-- `∂_a ∂_e w(x_j)`. -/
def bWae (h : IsPush U mol w e) (j : Fin n) (a : Fin 3) : Pos n →ᵇ ℂ :=
  lf (dae w e a) (((contDiff_de h).continuous_fderiv (by simp)).clm_apply continuous_const)
    (abs_dae h a) j

/-- `∂_e ∂_e w(x_j)`. -/
def bWee (h : IsPush U mol w e) (j : Fin n) : Pos n →ᵇ ℂ :=
  lf (dee w e) (((contDiff_de h).continuous_fderiv (by simp)).clm_apply continuous_const)
    (abs_dee h) j

/-- `1 / (1 + t ∂_e w)`. -/
def bI (h : IsPush U mol w e) (t : ℂ) (j : Fin n) : Pos n →ᵇ ℂ := Ring.inverse (1 + t • bWe h j)

/-- The coefficients of the pulled back gradient: `some b` for `∂_b u`, `none` for `u`. -/
def bK (h : IsPush U mol w e) (t : ℂ) (j : Fin n) (a : Fin 3) : Option (Fin 3) → (Pos n →ᵇ ℂ)
  | some b => BoundedContinuousFunction.const _ (if a = b then 1 else 0)
      - (t * (e b : ℂ)) • (bWa h j a * bI h t j)
  | none => (-(t / 2)) • (bWae h j a * bI h t j
      - t • (bWa h j a * bWee h j * (bI h t j * bI h t j)))

/-- The coefficients of the generator. -/
def bH (h : IsPush U mol w e) (t : ℂ) (j : Fin n) : Option (Fin 3) → (Pos n →ᵇ ℂ)
  | some b => (e b : ℂ) • (bW h j * bI h t j)
  | none => (1 / 2 : ℂ) • (bWe h j * bI h t j - t • (bW h j * bWee h j * (bI h t j * bI h t j)))

/-! ### Invertibility, values, holomorphy -/

/-- `t ∂_e w` is small. -/
theorem norm_t_de (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (y : E3) :
    ‖t * (de w e y : ℂ)‖ ≤ 1 / 4 := by
  rw [norm_mul, Complex.norm_real]
  calc ‖t‖ * ‖de w e y‖ ≤ 1 / 4 * 1 :=
        mul_le_mul ht (abs_de h y) (norm_nonneg _) (by norm_num)
    _ = 1 / 4 := mul_one _

/-- The determinant is at least `3/4` in modulus. -/
theorem den_ge (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (y : E3) :
    3 / 4 ≤ ‖1 + t * (de w e y : ℂ)‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (-(t * (de w e y : ℂ)))
  rw [sub_neg_eq_add, norm_neg, norm_one] at h1
  linarith [norm_t_de h ht y]

/-- The determinant does not vanish. -/
theorem den_ne (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (y : E3) :
    1 + t * (de w e y : ℂ) ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (den_ge h ht y))

/-- The inverse of the determinant is bounded. -/
theorem norm_den_inv (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (y : E3) :
    ‖(1 + t * (de w e y : ℂ))⁻¹‖ ≤ 4 / 3 := by
  rw [norm_inv]
  have := inv_anti₀ (by norm_num) (den_ge h ht y)
  linarith

/-- The determinant is invertible as a bounded function. -/
theorem isUnit_den (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n) :
    IsUnit (1 + t • bWe h j) := by
  have h1 : ‖-(t • bWe h j)‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (C := 1 / 4) (by norm_num)).2
      fun x => ?_) (by norm_num)
    exact norm_t_de h ht (x j)
  have := isUnit_one_sub_of_norm_lt_one h1
  rwa [sub_neg_eq_add] at this

/-- The values of `bI`. -/
theorem bI_apply (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n) (x : Pos n) :
    bI h t j x = (1 + t * (de w e (x j) : ℂ))⁻¹ := by
  have h1 := Ring.mul_inverse_cancel _ (isUnit_den h ht j)
  have h2 := congrArg (fun f : Pos n →ᵇ ℂ => f x) h1
  exact eq_inv_of_mul_eq_one_right h2

/-- `bI` is holomorphic. -/
theorem diff_bI (h : IsPush U mol w e) (j : Fin n) :
    DifferentiableOn ℂ (fun t => bI h t j) (Metric.ball 0 (1 / 4)) := by
  intro t ht
  rw [mem_ball_zero_iff] at ht
  have h1 : DifferentiableAt ℂ (fun t : ℂ => 1 + t • bWe h j) t :=
    (differentiableAt_const _).add (differentiableAt_id.smul_const _)
  have h2 : DifferentiableAt ℂ Ring.inverse (1 + t • bWe h j) :=
    differentiableAt_inverse (isUnit_den h ht.le j)
  exact (h2.comp t h1).differentiableWithinAt

/-- `bK` is holomorphic. -/
theorem diff_bK (h : IsPush U mol w e) (j : Fin n) (a : Fin 3) (k : Option (Fin 3)) :
    DifferentiableOn ℂ (fun t => bK h t j a k) (Metric.ball 0 (1 / 4)) := by
  have hI := diff_bI h j
  cases k with
  | some b =>
    exact (differentiableOn_const _).sub
      ((differentiableOn_id.mul_const _).smul ((differentiableOn_const _).mul hI))
  | none =>
    refine ((differentiableOn_id.div_const 2).neg).smul (((differentiableOn_const _).mul hI).sub
      (differentiableOn_id.smul ((differentiableOn_const _).mul (hI.mul hI))))

/-- `bH` is holomorphic. -/
theorem diff_bH (h : IsPush U mol w e) (j : Fin n) (k : Option (Fin 3)) :
    DifferentiableOn ℂ (fun t => bH h t j k) (Metric.ball 0 (1 / 4)) := by
  have hI := diff_bI h j
  cases k with
  | some b =>
    exact (differentiableOn_const (e b : ℂ)).smul ((differentiableOn_const (bW h j)).mul hI)
  | none =>
    exact (differentiableOn_const (1 / 2 : ℂ)).smul
      (((differentiableOn_const (bWe h j)).mul hI).sub
        (differentiableOn_id.smul
          ((differentiableOn_const (bW h j * bWee h j)).mul (hI.mul hI))))

/-- The values of the first order coefficients. -/
theorem bK_some (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n) (a b : Fin 3)
    (x : Pos n) : bK h t j a (some b) x = (if a = b then 1 else 0)
      - t * (e b : ℂ) * ((dw w a (x j) : ℂ) * (1 + t * (de w e (x j) : ℂ))⁻¹) := by
  change (if a = b then 1 else 0) - (t * (e b : ℂ)) * ((dw w a (x j) : ℂ) * bI h t j x) = _
  rw [bI_apply h ht]

/-- The values of the zeroth order coefficients. -/
theorem bK_none (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n) (a : Fin 3)
    (x : Pos n) : bK h t j a none x = -(t / 2) *
      ((dae w e a (x j) : ℂ) * (1 + t * (de w e (x j) : ℂ))⁻¹
        - t * ((dw w a (x j) : ℂ) * (dee w e (x j) : ℂ)
          * ((1 + t * (de w e (x j) : ℂ))⁻¹ * (1 + t * (de w e (x j) : ℂ))⁻¹))) := by
  change -(t / 2) * ((dae w e a (x j) : ℂ) * bI h t j x
    - t * ((dw w a (x j) : ℂ) * (dee w e (x j) : ℂ) * (bI h t j x * bI h t j x))) = _
  rw [bI_apply h ht]

/-- The values of the first order coefficients of the generator. -/
theorem bH_some (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n) (b : Fin 3)
    (x : Pos n) : bH h t j (some b) x
      = (e b : ℂ) * ((w (x j) : ℂ) * (1 + t * (de w e (x j) : ℂ))⁻¹) := by
  change (e b : ℂ) * ((w (x j) : ℂ) * bI h t j x) = _
  rw [bI_apply h ht]

/-- The values of the zeroth order coefficient of the generator. -/
theorem bH_none (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n) (x : Pos n) :
    bH h t j none x = (1 / 2 : ℂ) * ((de w e (x j) : ℂ) * (1 + t * (de w e (x j) : ℂ))⁻¹
      - t * ((w (x j) : ℂ) * (dee w e (x j) : ℂ)
        * ((1 + t * (de w e (x j) : ℂ))⁻¹ * (1 + t * (de w e (x j) : ℂ))⁻¹))) := by
  change (1 / 2 : ℂ) * ((de w e (x j) : ℂ) * bI h t j x
    - t * ((w (x j) : ℂ) * (dee w e (x j) : ℂ) * (bI h t j x * bI h t j x))) = _
  rw [bI_apply h ht]

/-! ### Bounds -/

/-- A product of norm bounds. -/
theorem nm {z z' : ℂ} {p q : ℝ} (h1 : ‖z‖ ≤ p) (h2 : ‖z'‖ ≤ q) : ‖z * z'‖ ≤ p * q := by
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)

/-- The norm of a real number as a complex number. -/
theorem nr {r p : ℝ} (h : ‖r‖ ≤ p) : ‖(r : ℂ)‖ ≤ p := by rwa [Complex.norm_real]

/-- The coefficient of `∂_b u` or `u` at time zero. -/
def δK (a : Fin 3) : Option (Fin 3) → ℂ
  | some b => if a = b then 1 else 0
  | none => 0

/-- The coordinates of `e` are bounded by one. -/
theorem abs_e (h : IsPush U mol w e) (b : Fin 3) : ‖e b‖ ≤ 1 :=
  (PiLp.norm_apply_le e b).trans h.unit.le

/-- The coefficients differ from those at time zero by `2|t|`, and only on `U`. -/
theorem bK_sub (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n) (a : Fin 3)
    (k : Option (Fin 3)) (x : Pos n) :
    ‖bK h t j a k x - δK a k‖ ≤ 2 * ‖t‖ * U.indicator (fun _ => (1 : ℝ)) (x j) := by
  have hI := norm_den_inv h ht (x j)
  by_cases hx : x j ∈ U
  swap
  · obtain ⟨-, -, h2, h3, h4⟩ := off h hx
    cases k <;> simp [bK_some h ht, bK_none h ht, δK, h2, h3, h4, hx]
  rw [Set.indicator_of_mem hx, mul_one]
  cases k with
  | some b =>
    rw [bK_some h ht, δK, sub_sub_cancel_left, norm_neg]
    refine (nm (nm le_rfl (nr (abs_e h b))) (nm (nr (abs_dw h a (x j))) hI)).trans ?_
    linarith [norm_nonneg t]
  | none =>
    rw [bK_none h ht, δK, sub_zero]
    have h1 : ‖-(t / 2)‖ = ‖t‖ / 2 := by rw [norm_neg, norm_div, RCLike.norm_ofNat]
    have h2 := nm (nr (abs_dae h a (x j))) hI
    have h3 := nm ht (nm (nm (nr (abs_dw h a (x j))) (nr (abs_dee h (x j)))) (nm hI hI))
    refine (nm h1.le ((norm_sub_le _ _).trans (add_le_add h2 h3))).trans ?_
    linarith [norm_nonneg t]

/-- The coefficients of the generator are bounded and supported on `U`. -/
theorem bH_le (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (j : Fin n)
    (k : Option (Fin 3)) (x : Pos n) :
    ‖bH h t j k x‖ ≤ 2 * U.indicator (fun _ => (1 : ℝ)) (x j) := by
  have hI := norm_den_inv h ht (x j)
  by_cases hx : x j ∈ U
  swap
  · obtain ⟨h0, h1, -, -, h4⟩ := off h hx
    cases k <;> simp [bH_some h ht, bH_none h ht, h0, h1, h4, hx]
  rw [Set.indicator_of_mem hx, mul_one]
  cases k with
  | some b =>
    rw [bH_some h ht]
    refine (nm (nr (abs_e h b)) (nm (nr (abs_w h (x j))) hI)).trans ?_
    norm_num
  | none =>
    rw [bH_none h ht]
    have h1 : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by rw [norm_div, norm_one, RCLike.norm_ofNat]
    have h2 := nm (nr (abs_de h (x j))) hI
    have h3 := nm ht (nm (nm (nr (abs_w h (x j))) (nr (abs_dee h (x j)))) (nm hI hI))
    refine (nm h1 ((norm_sub_le _ _).trans (add_le_add h2 h3))).trans ?_
    norm_num

end Results.Wall.MovedKinAux
