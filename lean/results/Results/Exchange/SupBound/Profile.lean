import Results.Exchange.SupBound.Energy
import Results.Exchange.Imports

/-! Package B6: the smooth radial weight `(t² σ(t/e))²` with `t = r² - |z - x|²`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff

namespace Results.Exchange.SupB

variable {n : ℕ}

/-! ### The smooth step -/

/-- The smooth step. -/
abbrev st : ℝ → ℝ := Real.smoothTransition

/-- `(t² σ(t/e))' = t pf(t/e)`. -/
def pf (y : ℝ) : ℝ := 2 * st y + y * deriv st y

/-- `(t pf(t/e))' = qf(t/e)`. -/
def qf (y : ℝ) : ℝ := 2 * st y + 4 * (y * deriv st y) + y ^ 2 * deriv (deriv st) y

/-- The step is smooth. -/
theorem contDiff_st : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff

/-- The derivative of the step is smooth. -/
theorem contDiff_st' : ContDiff ℝ ∞ (deriv st) := (contDiff_infty_iff_deriv.1 contDiff_st).2

/-- The step has derivative `deriv st`. -/
theorem hasDerivAt_st (y : ℝ) : HasDerivAt st (deriv st y) y :=
  (contDiff_st.differentiable (by simp) y).hasDerivAt

/-- The derivative of the step has derivative `deriv (deriv st)`. -/
theorem hasDerivAt_st' (y : ℝ) : HasDerivAt (deriv st) (deriv (deriv st) y) y :=
  (contDiff_st'.differentiable (by simp) y).hasDerivAt

/-- A function that vanishes on an open set has derivative zero there. -/
theorem deriv_zero_of_eqOn {f : ℝ → ℝ} {c y : ℝ} {U : Set ℝ} (hU : IsOpen U) (hy : y ∈ U)
    (h : ∀ z ∈ U, f z = c) : deriv f y = 0 := by
  have e : f =ᶠ[𝓝 y] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds hy) h
  rw [e.deriv_eq, deriv_const]

/-- The derivatives of the step vanish left of `0`. -/
theorem deriv_st_neg {y : ℝ} (hy : y < 0) : deriv st y = 0 ∧ deriv (deriv st) y = 0 := by
  have h : ∀ z ∈ Set.Iio (0 : ℝ), deriv st z = 0 := fun z hz =>
    deriv_zero_of_eqOn isOpen_Iio hz fun w hw =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt hw)
  exact ⟨h y hy, deriv_zero_of_eqOn isOpen_Iio hy h⟩

/-- The derivatives of the step vanish right of `1`. -/
theorem deriv_st_one {y : ℝ} (hy : 1 < y) : deriv st y = 0 ∧ deriv (deriv st) y = 0 := by
  have h : ∀ z ∈ Set.Ioi (1 : ℝ), deriv st z = 0 := fun z hz =>
    deriv_zero_of_eqOn isOpen_Ioi hz fun w hw =>
      Real.smoothTransition.one_of_one_le (le_of_lt hw)
  exact ⟨h y hy, deriv_zero_of_eqOn (U := Set.Ioi (1 : ℝ)) isOpen_Ioi hy h⟩

/-- `y σ'(y)` and `y² σ''(y)` are bounded. -/
theorem exists_st_bound : ∃ S : ℝ, 0 ≤ S ∧ ∀ y, |y * deriv st y| ≤ S ∧
    |y ^ 2 * deriv (deriv st) y| ≤ S := by
  have h1 : Continuous fun y => y * deriv st y := continuous_id.mul contDiff_st'.continuous
  have h2 : Continuous fun y => y ^ 2 * deriv (deriv st) y :=
    (continuous_id.pow 2).mul (contDiff_infty_iff_deriv.1 contDiff_st').2.continuous
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h1.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h2.continuousOn
  refine ⟨|A| + |B|, by positivity, fun y => ?_⟩
  have out : y < 0 ∨ 1 < y → deriv st y = 0 ∧ deriv (deriv st) y = 0 := by
    rintro (h | h)
    · exact deriv_st_neg h
    · exact deriv_st_one h
  by_cases h : y ∈ Set.Icc (0 : ℝ) 1
  · have a1 := (hA y h).trans (le_abs_self A)
    have a2 := (hB y h).trans (le_abs_self B)
    rw [Real.norm_eq_abs] at a1 a2
    exact ⟨a1.trans (le_add_of_nonneg_right (abs_nonneg B)),
      a2.trans (le_add_of_nonneg_left (abs_nonneg A))⟩
  · have h' : y < 0 ∨ 1 < y := by
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      exact h
    rw [(out h').1, (out h').2]
    simp only [mul_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩

/-- `pf` and `qf` are bounded. -/
theorem exists_pf_bound : ∃ P : ℝ, 0 ≤ P ∧ ∀ y, |pf y| ≤ P ∧ |qf y| ≤ P := by
  obtain ⟨S, hS0, hS⟩ := exists_st_bound
  refine ⟨2 + 5 * S, by positivity, fun y => ?_⟩
  have s0 := Real.smoothTransition.nonneg y
  have s1 := Real.smoothTransition.le_one y
  have a := abs_le.1 (hS y).1
  have b := abs_le.1 (hS y).2
  constructor
  · rw [abs_le, pf]
    constructor <;> linarith [a.1, a.2]
  · rw [abs_le, qf]
    constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- `pf` and `qf` for `y ≤ 0`. -/
theorem pf_nonpos {y : ℝ} (hy : y ≤ 0) : st y = 0 ∧ pf y = 0 ∧ qf y = 0 := by
  have h0 : st y = 0 := Real.smoothTransition.zero_of_nonpos hy
  rcases hy.lt_or_eq with h | h
  · simp [pf, qf, h0, (deriv_st_neg h).1, (deriv_st_neg h).2]
  · subst h
    simp [pf, qf, h0]

/-- `pf` and `qf` for `y > 1`. -/
theorem pf_one {y : ℝ} (hy : 1 < y) : st y = 1 ∧ pf y = 2 ∧ qf y = 2 := by
  have h0 : st y = 1 := Real.smoothTransition.one_of_one_le hy.le
  simp [pf, qf, h0, (deriv_st_one hy).1, (deriv_st_one hy).2]

/-! ### The profile in one variable -/

/-- `a(t) = t² σ(t/e)`. -/
def af (e t : ℝ) : ℝ := t ^ 2 * st (t / e)
/-- `a'(t)`. -/
def af1 (e t : ℝ) : ℝ := t * pf (t / e)
/-- `h = a²`, first derivative. -/
def hf1 (e t : ℝ) : ℝ := 2 * af e t * af1 e t
/-- `h = a²`, second derivative. -/
def hf2 (e t : ℝ) : ℝ := 2 * af1 e t * af1 e t + 2 * af e t * qf (t / e)

/-- The derivative of `a`. -/
theorem hasDerivAt_af {e : ℝ} (he : e ≠ 0) (t : ℝ) : HasDerivAt (af e) (af1 e t) t := by
  have h0 : HasDerivAt (fun t => t / e) (1 / e) t := (hasDerivAt_id' t).div_const e
  have h1 : HasDerivAt (fun t => st (t / e)) (deriv st (t / e) * (1 / e)) t := by
    have h := HasDerivAt.comp t (hasDerivAt_st (t / e)) h0
    exact h
  have h : HasDerivAt (af e) _ t := (hasDerivAt_pow 2 t).mul h1
  refine h.congr_deriv ?_
  unfold af1 pf
  push_cast
  field_simp

/-- The derivative of `a'`. -/
theorem hasDerivAt_af1 {e : ℝ} (he : e ≠ 0) (t : ℝ) : HasDerivAt (af1 e) (qf (t / e)) t := by
  have h0 : HasDerivAt (fun t => t / e) (1 / e) t := (hasDerivAt_id' t).div_const e
  have h1 : HasDerivAt (fun t => st (t / e)) (deriv st (t / e) * (1 / e)) t := by
    have h := HasDerivAt.comp t (hasDerivAt_st (t / e)) h0
    exact h
  have h2 : HasDerivAt (fun t => deriv st (t / e)) (deriv (deriv st) (t / e) * (1 / e)) t := by
    have h := HasDerivAt.comp t (hasDerivAt_st' (t / e)) h0
    exact h
  have h : HasDerivAt (af1 e) _ t := (hasDerivAt_id t).mul ((h1.const_mul 2).add (h0.mul h2))
  refine h.congr_deriv ?_
  simp only [qf, pf, id_eq]
  field_simp
  ring

/-- The derivative of `h = a²`. -/
theorem hasDerivAt_hf {e : ℝ} (he : e ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => af e t ^ 2) (hf1 e t) t := by
  refine ((hasDerivAt_af he t).pow 2).congr_deriv ?_
  unfold hf1
  push_cast
  ring

/-- The derivative of `h'`. -/
theorem hasDerivAt_hf1 {e : ℝ} (he : e ≠ 0) (t : ℝ) : HasDerivAt (hf1 e) (hf2 e t) t := by
  have h : HasDerivAt (hf1 e) _ t :=
    ((hasDerivAt_af he t).const_mul 2).mul (hasDerivAt_af1 he t)
  exact h

/-! ### The weight on configuration space -/

/-- `t(z) = r² - ∑ |z_j - x_j|²`. -/
def tz (x : Pos n) (r : ℝ) (z : Pos n) : ℝ := r ^ 2 - ∑ j, ‖z j - x j‖ ^ 2

/-- The derivative `∂_{j,b} t`. -/
def dt (x : Pos n) (j : Fin n) (b : Fin 3) (z : Pos n) : ℝ := -(2 * (z j - x j) b)

/-- `α = a(t)`, whose square is the weight. -/
def alf (x : Pos n) (r e : ℝ) (z : Pos n) : ℝ := af e (tz x r z)

/-- `t` is smooth. -/
theorem contDiff_tz (x : Pos n) (r : ℝ) : ContDiff ℝ ∞ (tz x r) := by
  refine contDiff_const.sub (ContDiff.sum fun j _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) j).contDiff.sub
    contDiff_const).norm_sq ℝ

/-- The square of `dt` summed over all coordinates. -/
theorem sum_dt_sq (x z : Pos n) :
    ∑ j, ∑ b, dt x j b z ^ 2 = 4 * ∑ j, ‖z j - x j‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Hardy.sum_sq_coord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by unfold dt; ring

/-- `t` in the direction `(j,b)`. -/
theorem fderiv_tz (x : Pos n) (r : ℝ) (j : Fin n) (b : Fin 3) (z : Pos n) :
    fderiv ℝ (tz x r) z (Pi.single j (EuclideanSpace.single b 1)) = dt x j b z := by
  have h1 : ∀ i : Fin n, HasFDerivAt (fun z : Pos n => z i - x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i).hasFDerivAt).sub_const _
  have h : HasFDerivAt (tz x r) _ z :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h1 i).norm_sq).const_sub (r ^ 2)
  rw [h.fderiv]
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single j]
  · simp [dt, EuclideanSpace.inner_single_right]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- The chain rule for a function of `t`. -/
theorem rd_comp_tz {g : ℝ → ℝ} {g' : ℝ} (x : Pos n) (r : ℝ) (j : Fin n) (b : Fin 3) (z : Pos n)
    (hg : HasDerivAt g g' (tz x r z)) :
    rd (fun z => g (tz x r z)) j b z = g' * dt x j b z := by
  have ht : HasFDerivAt (tz x r) (fderiv ℝ (tz x r) z) z :=
    ((contDiff_tz x r).differentiable (by simp) z).hasFDerivAt
  have h : HasFDerivAt (fun z => g (tz x r z)) (g' • fderiv ℝ (tz x r) z) z :=
    hg.comp_hasFDerivAt z ht
  rw [rd, h.fderiv, smul_apply, fderiv_tz, smul_eq_mul]

/-- The derivatives of `α`. -/
theorem rd_alf (x : Pos n) (r : ℝ) {e : ℝ} (he : e ≠ 0) (j : Fin n) (b : Fin 3) (z : Pos n) :
    rd (alf x r e) j b z = af1 e (tz x r z) * dt x j b z :=
  rd_comp_tz x r j b z (hasDerivAt_af he _)

/-- The derivative of `dt` in its own direction is `-2`. -/
theorem rd_dt (x : Pos n) (j : Fin n) (b : Fin 3) (z : Pos n) :
    rd (dt x j b) j b z = -2 := by
  set L : Pos n →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) j) with hL
  have e : dt x j b = fun z => -(2 * (L z - (x j) b)) := by
    funext z
    simp [dt, hL]
  have h : HasFDerivAt (dt x j b) (-((2 : ℝ) • L)) z := by
    rw [e]
    exact ((L.hasFDerivAt.sub_const _).const_mul 2).neg
  rw [rd, h.fderiv]
  simp [hL]

/-- The Laplacian of `α²`. -/
theorem lap_alf (x : Pos n) (r : ℝ) {e : ℝ} (he : e ≠ 0) (z : Pos n) :
    ∑ j, ∑ b, rd (rd (fun z => alf x r e z ^ 2) j b) j b z
      = hf2 e (tz x r z) * (4 * ∑ j, ‖z j - x j‖ ^ 2)
        - 6 * n * hf1 e (tz x r z) := by
  have h1 : ∀ j b, rd (fun z => alf x r e z ^ 2) j b
      = fun z => hf1 e (tz x r z) * dt x j b z := fun j b => by
    funext z
    exact rd_comp_tz x r j b z (hasDerivAt_hf he _)
  have h2 : ∀ j b, rd (rd (fun z => alf x r e z ^ 2) j b) j b z
      = hf2 e (tz x r z) * dt x j b z ^ 2 - 2 * hf1 e (tz x r z) := by
    intro j b
    rw [h1]
    have d1 : Differentiable ℝ fun z => hf1 e (tz x r z) := fun z =>
      (hasDerivAt_hf1 he _).differentiableAt.comp z
        ((contDiff_tz x r).differentiable (by simp) z)
    have d2 : Differentiable ℝ (dt x j b) := by
      have ed : dt x j b = fun z : Pos n => -(2 * (EuclideanSpace.proj (𝕜 := ℝ) b (z j)
          - (x j) b)) := by
        funext z
        simp [dt]
      rw [ed]
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) b).differentiable.comp
        (differentiable_apply j)).sub_const _).const_mul 2).neg
    rw [rd_mul d1 d2, rd_dt, rd_comp_tz x r j b z (hasDerivAt_hf1 he _)]
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dt_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `α` is smooth. -/
theorem contDiff_alf (x : Pos n) (r e : ℝ) : ContDiff ℝ ∞ (alf x r e) := by
  have h : ContDiff ℝ ∞ (af e) :=
    (contDiff_id.pow 2).mul (contDiff_st.comp (contDiff_id.div_const e))
  exact h.comp (contDiff_tz x r)

/-- `α` vanishes where `t ≤ 0`. -/
theorem alf_eq_zero {x z : Pos n} {r e : ℝ} (he : 0 ≤ e) (h : tz x r z ≤ 0) : alf x r e z = 0 := by
  have h0 := (pf_nonpos (div_nonpos_of_nonpos_of_nonneg h he)).1
  simp [alf, af, h0]

/-- The points with `t > 0` lie in the ball of radius `r`. -/
theorem mem_ball_of_tz {x z : Pos n} {r : ℝ} (hr : 0 ≤ r) (h : 0 < tz x r z) :
    z ∈ Metric.closedBall x r := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  intro j
  have h1 : ‖z j - x j‖ ^ 2 ≤ ∑ i, ‖z i - x i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖z i - x i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  unfold tz at h
  rw [dist_eq_norm]
  have h2 : ‖z j - x j‖ ^ 2 ≤ r ^ 2 := by linarith
  have h3 := abs_le_abs_of_nonneg (norm_nonneg (z j - x j)) (le_refl ‖z j - x j‖)
  have h4 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr] at h4

/-- The support of `α` lies in the ball of radius `r`. -/
theorem support_alf_subset (x : Pos n) {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) :
    Function.support (alf x r e) ⊆ Metric.closedBall x r := by
  intro z hz
  refine mem_ball_of_tz hr ?_
  by_contra h
  exact hz (alf_eq_zero he (not_lt.1 h))

/-- `α` has compact support. -/
theorem hasCompactSupport_alf (x : Pos n) {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) :
    HasCompactSupport (alf x r e) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
    (support_alf_subset x hr he)

end Results.Exchange.SupB
