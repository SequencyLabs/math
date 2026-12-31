import Results.Wall.PairDeriv.Diffeo
import Results.Wall.PairDeriv.Terms
import Results.Wall.Moved

/-! The motion `y ↦ y + t w(y) e` as a `Step`, with explicit derivatives of its inverse. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PD

/-- A displacement function supported in the ball of radius `6ρ`. -/
structure Bmp (ρ : ℝ) where
  w : E3 → ℝ
  smooth : ContDiff ℝ ∞ w
  zero : ∀ x, 6 * ρ ≤ ‖x‖ → w x = 0
  small : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ 1

/-- A motion parameter. -/
structure Par3 where
  e : E3
  unit : ‖e‖ = 1
  t : ℝ
  small : |t| ≤ 1 / 2

variable {ρ : ℝ} (b : Bmp ρ) (p : Par3)

/-- A bump is a displacement function for the molecule without nuclei. -/
theorem Bmp.isPush (hρ : 0 < ρ) {e : E3} (he : ‖e‖ = 1) :
    IsPush (Metric.ball 0 (7 * ρ)) mol0 b.w e := by
  have hs : tsupport b.w ⊆ Metric.closedBall 0 (6 * ρ) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (b.zero x (le_of_lt (not_le.1 h)))
  refine ⟨b.smooth, ?_, hs.trans (Metric.closedBall_subset_ball (by linarith)), b.small,
    fun m => m.elim0, he⟩
  exact (isCompact_closedBall (0 : E3) (6 * ρ)).of_isClosed_subset (isClosed_tsupport _) hs

/-- The first derivative. -/
theorem Bmp.d1 (x v : E3) : |fderiv ℝ b.w x v| ≤ ‖v‖ := by
  have h := b.small 1 (by norm_num) x
  rw [norm_iteratedFDeriv_one] at h
  refine ((fderiv ℝ b.w x).le_opNorm v).trans ?_
  calc _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := one_mul _

/-- The derivative of a bump is smooth. -/
theorem Bmp.smooth' : ContDiff ℝ ∞ (fderiv ℝ b.w) := (contDiff_infty_iff_fderiv.1 b.smooth).2

/-- The second derivative. -/
theorem Bmp.d2 (x v u : E3) : |fderiv ℝ (fderiv ℝ b.w) x v u| ≤ ‖v‖ * ‖u‖ := by
  have h := b.small 2 le_rfl x
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  refine ((fderiv ℝ (fderiv ℝ b.w) x v).le_opNorm u).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine ((fderiv ℝ (fderiv ℝ b.w) x).le_opNorm v).trans ?_
  calc _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := one_mul _

/-- Both derivatives vanish outside the ball, and on its boundary. -/
theorem Bmp.d_zero (hρ : 0 < ρ) {x : E3} (hx : 6 * ρ ≤ ‖x‖) :
    fderiv ℝ b.w x = 0 ∧ fderiv ℝ (fderiv ℝ b.w) x = 0 := by
  set O : Set E3 := (Metric.closedBall 0 (6 * ρ))ᶜ with hO
  have hOo : IsOpen O := Metric.isClosed_closedBall.isOpen_compl
  have h1 : Set.EqOn (fderiv ℝ b.w) 0 O := by
    intro y hy
    have h : b.w =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hOo.mem_nhds hy] with z hz
      exact b.zero z (le_of_lt (by simpa [hO] using hz))
    rw [h.fderiv_eq]; simp
  have h2 : Set.EqOn (fderiv ℝ (fderiv ℝ b.w)) 0 O := by
    intro y hy
    have h : fderiv ℝ b.w =ᶠ[𝓝 y] fun _ => (0 : E3 →L[ℝ] ℝ) :=
      Filter.eventuallyEq_of_mem (hOo.mem_nhds hy) h1
    rw [h.fderiv_eq]; simp
  have hc : x ∈ closure O := by
    rw [hO, closure_compl, interior_closedBall _ (by positivity : (6 : ℝ) * ρ ≠ 0)]
    simpa using hx
  exact ⟨h1.closure b.smooth'.continuous continuous_const hc,
    h2.closure ((contDiff_infty_iff_fderiv.1 b.smooth').2.continuous) continuous_const hc⟩

/-- `det Dm`. -/
def dlt (y : E3) : ℝ := 1 + p.t * fderiv ℝ b.w y p.e

/-- Bound of `t ∂w`. -/
theorem abs_td (y v : E3) : |p.t * fderiv ℝ b.w y v| ≤ |p.t| * ‖v‖ := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b.d1 y v) (abs_nonneg _)

/-- `det Dm` is between `1/2` and `3/2`. -/
theorem dlt_mem (y : E3) : 1 / 2 ≤ dlt b p y ∧ dlt b p y ≤ 3 / 2 := by
  have h := abs_td b p y p.e
  rw [p.unit, mul_one] at h
  have h2 := abs_le.1 (h.trans p.small)
  unfold dlt
  constructor <;> linarith [h2.1, h2.2]

/-- `det Dm` is positive. -/
theorem dlt_pos (y : E3) : 0 < dlt b p y := lt_of_lt_of_le (by norm_num) (dlt_mem b p y).1

/-- The derivative of the motion. -/
theorem hasFDerivAt_push (y : E3) : HasFDerivAt (push b.w p.e p.t)
    (ContinuousLinearMap.id ℝ E3 + (p.t • fderiv ℝ b.w y).smulRight p.e) y := by
  have h : HasFDerivAt (fun y => p.t * b.w y) (p.t • fderiv ℝ b.w y) y :=
    ((b.smooth.differentiable (by simp) y).hasFDerivAt).const_mul p.t
  exact (hasFDerivAt_id y).add (h.smul_const p.e)

/-- The determinant of a rank one change of the identity. -/
theorem det_rank_one (f : E3 →L[ℝ] ℝ) (e : E3) :
    (ContinuousLinearMap.id ℝ E3 + f.smulRight e).det = 1 + f e := by
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hB
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix B]
  have h : LinearMap.toMatrix B B
      ((ContinuousLinearMap.id ℝ E3 + f.smulRight e : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
      = 1 + Matrix.replicateCol Unit (fun i => B.repr e i)
          * Matrix.replicateRow Unit (fun j => f (B j)) := by
    have e1 : ((ContinuousLinearMap.id ℝ E3 + f.smulRight e : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
        = LinearMap.id + (f.smulRight e : E3 →ₗ[ℝ] E3) := rfl
    rw [e1, map_add, LinearMap.toMatrix_id]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (f (B j) • e) i = _
    rw [map_smul]
    simp [Matrix.mul_apply, mul_comm]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  unfold dotProduct
  conv_rhs => rw [← B.sum_repr e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The Jacobian factor of the motion. -/
theorem jac_push (y : E3) : jac (push b.w p.e p.t) y = √(dlt b p y) := by
  have e : (p.t • fderiv ℝ b.w y) p.e = p.t * fderiv ℝ b.w y p.e := rfl
  rw [jac, (hasFDerivAt_push b p y).fderiv, det_rank_one, e]
  exact congrArg _ (abs_of_pos (dlt_pos b p y))

/-- The inverse of the derivative of the motion. -/
def Dinv (y v : E3) : E3 := v - (p.t * fderiv ℝ b.w y v / dlt b p y) • p.e

/-- `Dinv` is a right inverse of the derivative. -/
theorem D_Dinv (y v : E3) : (ContinuousLinearMap.id ℝ E3
    + (p.t • fderiv ℝ b.w y).smulRight p.e) (Dinv b p y v) = v := by
  have hd := (dlt_pos b p y).ne'
  set c := p.t * fderiv ℝ b.w y v / dlt b p y with hc
  have h1 : p.t * fderiv ℝ b.w y (v - c • p.e) = c := by
    rw [map_sub, map_smul, smul_eq_mul]
    have e : p.t * fderiv ℝ b.w y p.e = dlt b p y - 1 := by unfold dlt; ring
    have e2 : p.t * fderiv ℝ b.w y v = c * dlt b p y := by rw [hc, div_mul_cancel₀ _ hd]
    linear_combination e2 - c * e
  have e3 : (ContinuousLinearMap.id ℝ E3 + (p.t • fderiv ℝ b.w y).smulRight p.e) (v - c • p.e)
      = (v - c • p.e) + (p.t * fderiv ℝ b.w y (v - c • p.e)) • p.e := rfl
  unfold Dinv
  rw [← hc, e3, h1, sub_add_cancel]

/-- Bound of the inverse derivative. -/
theorem norm_Dinv (y v : E3) : ‖Dinv b p y v‖ ≤ 2 * ‖v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, p.unit, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (dlt_pos b p y)]
  have h1 : |p.t * fderiv ℝ b.w y v| ≤ 1 / 2 * ‖v‖ :=
    (abs_td b p y v).trans (mul_le_mul_of_nonneg_right p.small (norm_nonneg _))
  have h2 : |p.t * fderiv ℝ b.w y v| / dlt b p y ≤ ‖v‖ := by
    rw [div_le_iff₀ (dlt_pos b p y)]
    nlinarith [(dlt_mem b p y).1, norm_nonneg v]
  linarith

variable (hρ : 0 < ρ)

/-- The inverse of the motion. -/
def inv : E3 → E3 :=
  (IsMotion.inv (push_motion (b.isPush hρ p.unit) p.small)).choose

/-- The inverse is a motion. -/
theorem inv_motion : IsMotion (Metric.ball 0 (7 * ρ)) (inv b p hρ) :=
  (IsMotion.inv (push_motion (b.isPush hρ p.unit) p.small)).choose_spec.1

/-- Left inverse. -/
theorem inv_push (y : E3) : inv b p hρ (push b.w p.e p.t y) = y :=
  (IsMotion.inv (push_motion (b.isPush hρ p.unit) p.small)).choose_spec.2.1 y

/-- Right inverse. -/
theorem push_inv (x : E3) : push b.w p.e p.t (inv b p hρ x) = x :=
  (IsMotion.inv (push_motion (b.isPush hρ p.unit) p.small)).choose_spec.2.2 x

include hρ in
/-- The motion is smooth. -/
theorem smooth_push : ContDiff ℝ ∞ (push b.w p.e p.t) :=
  (push_motion (b.isPush hρ p.unit) p.small).smooth

/-- The derivative of the inverse. -/
theorem fderiv_inv (y v : E3) :
    fderiv ℝ (inv b p hρ) (push b.w p.e p.t y) v = Dinv b p y v := by
  have h1 : HasFDerivAt (inv b p hρ) (fderiv ℝ (inv b p hρ) (push b.w p.e p.t y))
      (push b.w p.e p.t y) :=
    ((inv_motion b p hρ).smooth.differentiable (by simp) _).hasFDerivAt
  have h2 := h1.comp y (hasFDerivAt_push b p y)
  have h3 : (inv b p hρ) ∘ (push b.w p.e p.t) = id := funext fun z => inv_push b p hρ z
  rw [h3] at h2
  have h4 := congrArg (fun L : E3 →L[ℝ] E3 => L (Dinv b p y v)) (h2.unique (hasFDerivAt_id y))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, D_Dinv] at h4
  exact h4

/-- The Jacobian factor of the inverse. -/
theorem jac_inv (x : E3) : jac (inv b p hρ) x = (√(dlt b p (inv b p hρ x)))⁻¹ := by
  set y := inv b p hρ x with hy
  have hx : push b.w p.e p.t y = x := push_inv b p hρ x
  have hm := push_motion (b.isPush hρ p.unit) p.small
  have h1 : HasFDerivAt (fun z => push b.w p.e p.t (inv b p hρ z))
      ((fderiv ℝ (push b.w p.e p.t) y).comp (fderiv ℝ (inv b p hρ) x)) x :=
    ((hm.smooth.differentiable (by simp) y).hasFDerivAt).comp x
      ((inv_motion b p hρ).smooth.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z => push b.w p.e p.t (inv b p hρ z))
      (ContinuousLinearMap.id ℝ E3) x := by
    simp only [push_inv]; exact hasFDerivAt_id x
  have h3 := congrArg ContinuousLinearMap.det (h1.unique h2)
  have h4 : ((fderiv ℝ (push b.w p.e p.t) y).comp (fderiv ℝ (inv b p hρ) x)).det
      = (fderiv ℝ (push b.w p.e p.t) y).det * (fderiv ℝ (inv b p hρ) x).det :=
    LinearMap.det_comp _ _
  have h5 : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
  rw [h4, h5] at h3
  have h6 : jac (inv b p hρ) x * jac (push b.w p.e p.t) y = 1 := by
    rw [jac, jac, ← Real.sqrt_mul (abs_nonneg _), ← abs_mul, mul_comm, h3, abs_one,
      Real.sqrt_one]
  rw [jac_push] at h6
  exact eq_inv_of_mul_eq_one_left h6

/-- It is smooth. -/
theorem smooth_jac_inv : ContDiff ℝ ∞ (jac (inv b p hρ)) := by
  have h1 : ContDiff ℝ ∞ (dlt b p) := by
    unfold dlt
    exact contDiff_const.add (contDiff_const.mul (b.smooth'.clm_apply contDiff_const))
  have h2 : ContDiff ℝ ∞ fun x => dlt b p (inv b p hρ x) := h1.comp (inv_motion b p hρ).smooth
  have h3 : ContDiff ℝ ∞ fun x => (√(dlt b p (inv b p hρ x)))⁻¹ :=
    (h2.sqrt fun x => (dlt_pos b p _).ne').inv fun x => (Real.sqrt_pos.2 (dlt_pos b p _)).ne'
  have e : jac (inv b p hρ) = fun x => (√(dlt b p (inv b p hρ x)))⁻¹ := funext (jac_inv b p hρ)
  rw [e]; exact h3

/-- It is between `1/2` and `2`. -/
theorem jac_inv_bounds (x : E3) : 1 / 2 ≤ jac (inv b p hρ) x ∧ jac (inv b p hρ) x ≤ 2 := by
  rw [jac_inv]
  obtain ⟨h1, h2⟩ := dlt_mem b p (inv b p hρ x)
  have hs : 0 < √(dlt b p (inv b p hρ x)) := Real.sqrt_pos.2 (dlt_pos b p _)
  have h3 : √(dlt b p (inv b p hρ x)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have h4 : 1 / 2 ≤ √(dlt b p (inv b p hρ x)) := by
    rw [Real.le_sqrt (by norm_num) (dlt_pos b p _).le]; linarith
  constructor
  · rw [one_div]; exact inv_anti₀ hs h3
  · have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h4
    simpa using this

/-- The logarithmic derivative of the Jacobian of the inverse. -/
theorem dlog_jac_inv (y v : E3) :
    fderiv ℝ (jac (inv b p hρ)) (push b.w p.e p.t y) v / jac (inv b p hρ) (push b.w p.e p.t y)
      = -(p.t * fderiv ℝ (fderiv ℝ b.w) y (Dinv b p y v) p.e) / (2 * dlt b p y) := by
  set x := push b.w p.e p.t y with hx
  have hy : inv b p hρ x = y := inv_push b p hρ y
  have h1 : HasFDerivAt (dlt b p)
      (p.t • (fderiv ℝ (fderiv ℝ b.w) y).flip p.e) y := by
    have h := ((b.smooth'.differentiable (by simp) y).hasFDerivAt).clm_apply
      (hasFDerivAt_const p.e y)
    have h' := (h.const_mul p.t).const_add 1
    refine h'.congr_fderiv ?_
    rw [ContinuousLinearMap.comp_zero, zero_add]
  have h2 : HasFDerivAt (fun z => dlt b p (inv b p hρ z))
      ((p.t • (fderiv ℝ (fderiv ℝ b.w) y).flip p.e).comp (fderiv ℝ (inv b p hρ) x)) x := by
    have hg := ((inv_motion b p hρ).smooth.differentiable (by simp) x).hasFDerivAt
    rw [← hy] at h1
    have := h1.comp x hg
    rw [hy] at this
    exact this
  have hd : dlt b p (inv b p hρ x) ≠ 0 := (dlt_pos b p _).ne'
  have h3 := h2.sqrt hd
  have hs : √(dlt b p (inv b p hρ x)) ≠ 0 := (Real.sqrt_pos.2 (dlt_pos b p _)).ne'
  have h4 := (hasDerivAt_inv hs).comp_hasFDerivAt x h3
  have e : jac (inv b p hρ) = (fun u => u⁻¹) ∘ fun z => √(dlt b p (inv b p hρ z)) :=
    funext (jac_inv b p hρ)
  rw [e, h4.fderiv]
  have hv : fderiv ℝ (inv b p hρ) x v = Dinv b p y v := fderiv_inv b p hρ y v
  simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hv, hy]
  have hs' : √(dlt b p y) ≠ 0 := (Real.sqrt_pos.2 (dlt_pos b p _)).ne'
  have hsq : √(dlt b p y) ^ 2 = dlt b p y := Real.sq_sqrt (dlt_pos b p y).le
  have hd' := (dlt_pos b p y).ne'
  field_simp
  rw [hsq]
  ring

/-- The `Step` of the pull back by the inverse of the motion. -/
def stp : Step where
  g := inv b p hρ
  m := push b.w p.e p.t
  g_smooth := (inv_motion b p hρ).smooth
  m_smooth := smooth_push b p hρ
  gm := inv_push b p hρ
  mg := push_inv b p hρ
  J_smooth := smooth_jac_inv b p hρ
  J_lo x := (jac_inv_bounds b p hρ x).1
  J_hi x := (jac_inv_bounds b p hρ x).2
  dJ_bdd := by
    refine ⟨4, fun x v hv => ?_⟩
    have hx : push b.w p.e p.t (inv b p hρ x) = x := push_inv b p hρ x
    set y := inv b p hρ x with hy
    have h := dlog_jac_inv b p hρ y v
    rw [hx] at h
    have hJ := jac_inv_bounds b p hρ x
    have hJp : 0 < jac (inv b p hρ) x := lt_of_lt_of_le (by norm_num) hJ.1
    rw [div_eq_iff hJp.ne'] at h
    rw [h, abs_mul, abs_of_pos hJp, abs_div, abs_neg, abs_of_pos (show 0 < 2 * dlt b p y by
      have := dlt_pos b p y; positivity)]
    have h1 : |p.t * fderiv ℝ (fderiv ℝ b.w) y (Dinv b p y v) p.e| ≤ 1 := by
      rw [abs_mul]
      have h2 := b.d2 y (Dinv b p y v) p.e
      rw [p.unit, mul_one] at h2
      have h3 : ‖Dinv b p y v‖ ≤ 2 := (norm_Dinv b p y v).trans (by linarith)
      calc |p.t| * _ ≤ 1 / 2 * 2 :=
            mul_le_mul p.small (h2.trans h3) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have h4 : |p.t * fderiv ℝ (fderiv ℝ b.w) y (Dinv b p y v) p.e| / (2 * dlt b p y) ≤ 1 := by
      rw [div_le_one (by have := dlt_pos b p y; positivity)]
      linarith [(dlt_mem b p y).1]
    calc _ ≤ 1 * 2 := mul_le_mul h4 hJ.2 hJp.le zero_le_one
      _ ≤ 4 := by norm_num
  dg_bdd := by
    refine ⟨2, fun x v hv => ?_⟩
    have hx : push b.w p.e p.t (inv b p hρ x) = x := push_inv b p hρ x
    have h := fderiv_inv b p hρ (inv b p hρ x) v
    rw [hx] at h
    rw [h]
    exact (norm_Dinv b p _ v).trans (by linarith)

/-- Outside the ball nothing moves. -/
theorem inv_off {x : E3} (hx : 6 * ρ ≤ ‖x‖) : inv b p hρ x = x := by
  have h : push b.w p.e p.t x = x := by simp [push, b.zero x hx]
  conv_lhs => rw [← h]
  exact inv_push b p hρ x

/-- It is `1` outside the ball. -/
theorem jac_inv_off {x : E3} (hx : 6 * ρ ≤ ‖x‖) : jac (inv b p hρ) x = 1 := by
  rw [jac_inv, inv_off b p hρ hx, dlt, (b.d_zero hρ hx).1]
  simp

/-- The pull back is a motion that moves only the ball of radius `6ρ`. -/
theorem isMotion_stp (U : Set E3) (hU : ∀ x, x ∉ U → 6 * ρ ≤ ‖x‖ ∨ U = Set.univ) :
    IsMotion U (stp b p hρ).g := by
  refine ⟨(inv_motion b p hρ).smooth, (inv_motion b p hρ).bij, (inv_motion b p hρ).det,
    fun x hx => ?_⟩
  rcases hU x hx with h | h
  · exact inv_off b p hρ h
  · exact absurd (h ▸ Set.mem_univ x) hx

/-! ### The change of the gradient -/

/-- The pointwise bound for the gradient of the moved function. -/
theorem grad_bound (y : E3) (f : ℂ) (fd : Fin 3 → ℂ) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : χ = 1 ∨ 6 * ρ ≤ ‖y‖) :
    ∑ a, ‖(Step.beta (stp b p hρ) a ((stp b p hρ).m y) : ℂ) * f
        + ∑ c, (Step.Dmat (stp b p hρ) a c ((stp b p hρ).m y) : ℂ) * fd c‖ ^ 2
      ≤ (∑ a, ‖fd a‖ ^ 2) + |p.t| * (80 * χ * (‖f‖ ^ 2 + ∑ a, ‖fd a‖ ^ 2)) := by
  set t := |p.t| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 / 2 := p.small
  have hd := dlt_pos b p y
  set q : Fin 3 → ℝ := fun a =>
    p.t * fderiv ℝ b.w y (EuclideanSpace.single a 1) / dlt b p y with hq
  set be : Fin 3 → ℝ := fun a => Step.beta (stp b p hρ) a ((stp b p hρ).m y) with hbe
  set fe : ℂ := ∑ c, (p.e c : ℂ) * fd c with hfe
  set E : Fin 3 → ℂ := fun a => (be a : ℂ) * f - (q a : ℂ) * fe with hE
  have hsplit : ∀ a, (Step.beta (stp b p hρ) a ((stp b p hρ).m y) : ℂ) * f
        + ∑ c, (Step.Dmat (stp b p hρ) a c ((stp b p hρ).m y) : ℂ) * fd c = fd a + E a := by
    intro a
    have hD : ∀ c, Step.Dmat (stp b p hρ) a c ((stp b p hρ).m y)
        = (if c = a then 1 else 0) - q a * p.e c := by
      intro c
      have h := fderiv_inv b p hρ y (EuclideanSpace.single a 1)
      change fderiv ℝ (inv b p hρ) (push b.w p.e p.t y) (EuclideanSpace.single a 1) c = _
      rw [h]
      simp [Dinv, hq, PiLp.single_apply]
    have h2 : ∑ c, (Step.Dmat (stp b p hρ) a c ((stp b p hρ).m y) : ℂ) * fd c
        = fd a - (q a : ℂ) * fe := by
      simp only [hD, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib,
        hfe, Finset.mul_sum, mul_assoc]
      congr 1
      simp [apply_ite, ite_mul]
    rw [h2]
    simp only [hE, hbe]
    ring
  simp only [hsplit]
  rcases hχ with hχ | hy
  swap
  · have h0 := b.d_zero hρ hy
    have hE0 : ∀ a, E a = 0 := by
      intro a
      have h1 : q a = 0 := by simp [hq, h0.1]
      have h2 : be a = 0 := by
        have h := dlog_jac_inv b p hρ y (EuclideanSpace.single a 1)
        have e : be a = fderiv ℝ (jac (inv b p hρ)) (push b.w p.e p.t y)
            (EuclideanSpace.single a 1) / jac (inv b p hρ) (push b.w p.e p.t y) := rfl
        rw [e, h, h0.2]
        simp
      simp [hE, h1, h2]
    simp only [hE0, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg ht0 (by positivity))
  rw [hχ, mul_one]
  set S := ∑ a, ‖fd a‖ with hS
  set Q := ∑ a, ‖fd a‖ ^ 2 with hQ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
  have hSQ : S ^ 2 ≤ 3 * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖fd a‖)
    simpa using this
  have hfeS : ‖fe‖ ≤ S := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, Complex.norm_real]
    have := PiLp.norm_apply_le p.e c
    rw [p.unit] at this
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hqb : ∀ a, |q a| ≤ 2 * t := by
    intro a
    have h1 := abs_td b p y (EuclideanSpace.single a 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    rw [hq]
    simp only [abs_div, abs_of_pos hd]
    rw [div_le_iff₀ hd]
    nlinarith [(dlt_mem b p y).1]
  have hbb : ∀ a, |be a| ≤ 2 * t := by
    intro a
    have h := dlog_jac_inv b p hρ y (EuclideanSpace.single a 1)
    have e : be a = fderiv ℝ (jac (inv b p hρ)) (push b.w p.e p.t y)
        (EuclideanSpace.single a 1) / jac (inv b p hρ) (push b.w p.e p.t y) := rfl
    rw [e, h, abs_div, abs_neg, abs_of_pos (show 0 < 2 * dlt b p y by positivity),
      div_le_iff₀ (by positivity), abs_mul]
    have h2 := b.d2 y (Dinv b p y (EuclideanSpace.single a 1)) p.e
    rw [p.unit, mul_one] at h2
    have h3 := norm_Dinv b p y (EuclideanSpace.single a 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h3
    have h4 : t * |fderiv ℝ (fderiv ℝ b.w) y (Dinv b p y (EuclideanSpace.single a 1)) p.e|
        ≤ t * 2 := mul_le_mul_of_nonneg_left (h2.trans h3) ht0
    rw [← ht]
    nlinarith [(dlt_mem b p y).1]
  set F := ‖f‖ with hF
  have hF0 : 0 ≤ F := norm_nonneg _
  have hEb : ∀ a, ‖E a‖ ≤ 2 * t * (F + S) := by
    intro a
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hbb a) hF0)
      (mul_le_mul (hqb a) hfeS (norm_nonneg _) (by positivity))
  have h1 : ∀ a, ‖fd a + E a‖ ^ 2
      ≤ ‖fd a‖ ^ 2 + (2 * ‖fd a‖ * (2 * t * (F + S)) + (2 * t * (F + S)) ^ 2) := by
    intro a
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (fd a) (E a)) 2
    refine h.trans ?_
    have h2 := hEb a
    have h3 := norm_nonneg (E a)
    have h4 := norm_nonneg (fd a)
    have h5 : ‖E a‖ ^ 2 ≤ (2 * t * (F + S)) ^ 2 := pow_le_pow_left₀ h3 h2 2
    have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two h4)
    linear_combination h6 + h5
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hS,
    ← hQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have hsum : (F + S) ^ 2 ≤ 2 * F ^ 2 + 6 * Q := by nlinarith [sq_nonneg (F - S)]
  have h7 : 2 * S * (2 * t * (F + S)) ≤ 4 * t * (F + S) ^ 2 := by
    have : S * (F + S) ≤ (F + S) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * t)
    linear_combination this
  have h8 : (3 : ℕ) * (2 * t * (F + S)) ^ 2 ≤ 6 * t * (F + S) ^ 2 := by
    have : t * t ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left ht1 ht0
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (F + S))
    push_cast
    linear_combination 12 * this
  have h9 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 10 * t)
  have h10 : 0 ≤ t * F ^ 2 := by positivity
  have h11 : 0 ≤ t * Q := by positivity
  linear_combination h7 + h8 + h9 + 60 * h10 + 20 * h11

end Results.Wall.PD
