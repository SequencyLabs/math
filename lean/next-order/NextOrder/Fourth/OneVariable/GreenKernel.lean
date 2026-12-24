module

public import NextOrder.Fourth.OneVariable.GreenAlgebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Tactic

/-!
# The explicit Green function

`γ` is a function with values in the half-plane `Re (1/γ) ≥ β > 0`, with two derivatives.  The
functions `√γ e^{∓P/h}`, `P' = 1/γ`, solve `h²ψ'' = Qψ` with
`Q = γ⁻² + (h²/2)γ''/γ - (h²/4)(γ'/γ)²`, exactly.  So the Green function is explicit, and its
diagonal is `γ/(2h)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.OV

/-- The data of the explicit Green function. -/
structure Dat (h β c C : ℝ) (γ γ1 γ2 : ℝ → ℂ) : Prop where
  h_pos : 0 < h
  β_pos : 0 < β
  c_pos : 0 < c
  d1 : ∀ x, HasDerivAt γ (γ1 x) x
  d2 : ∀ x, HasDerivAt γ1 (γ2 x) x
  cont : Continuous γ2
  lower : ∀ x, c ≤ ‖γ x‖
  upper : ∀ x, ‖γ x‖ ≤ C
  upper1 : ∀ x, ‖γ1 x‖ ≤ C
  upper2 : ∀ x, ‖γ2 x‖ ≤ C
  re : ∀ x, β ≤ ((γ x)⁻¹).re

/-- The potential that belongs to `γ`. -/
def QN (h : ℝ) (γ γ1 γ2 : ℝ → ℂ) (x : ℝ) : ℂ :=
  (γ x)⁻¹^2 + h^2/2 * (γ2 x / γ x) - h^2/4 * (γ1 x / γ x)^2

/-- `√γ`. -/
def rt (γ : ℝ → ℂ) (x : ℝ) : ℂ := (γ x) ^ ((1/2 : ℂ))
/-- `P(x) = ∫_0^x 1/γ`. -/
def PP (γ : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in (0:ℝ)..x, (γ t)⁻¹
/-- The solution that decays at `+∞`. -/
def up (h : ℝ) (γ : ℝ → ℂ) (x : ℝ) : ℂ := rt γ x * cexp (-(PP γ x) / h)
/-- The solution that decays at `-∞`. -/
def um (h : ℝ) (γ : ℝ → ℂ) (x : ℝ) : ℂ := rt γ x * cexp (PP γ x / h)
/-- The Green function. -/
def ker (h : ℝ) (γ : ℝ → ℂ) (x y : ℝ) : ℂ :=
  if x ≤ y then um h γ x * up h γ y / (2*h) else up h γ x * um h γ y / (2*h)

variable {h β c C : ℝ} {γ γ1 γ2 : ℝ → ℂ}

namespace Dat
variable (D : Dat h β c C γ γ1 γ2)
include D

theorem ne_zero (x : ℝ) : γ x ≠ 0 := norm_pos_iff.1 (D.c_pos.trans_le (D.lower x))

theorem hC : 0 < C := (D.c_pos.trans_le (D.lower 0)).trans_le (D.upper 0)

theorem slit (x : ℝ) : γ x ∈ slitPlane := by
  have h1 := D.β_pos.trans_le (D.re x)
  rw [inv_re] at h1
  refine Or.inl ?_
  have h2 : 0 < normSq (γ x) := normSq_pos.2 (D.ne_zero x)
  by_contra h3
  exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) h2.le))

theorem contγ : Continuous γ := continuous_iff_continuousAt.2 fun x => (D.d1 x).continuousAt
theorem contγ1 : Continuous γ1 := continuous_iff_continuousAt.2 fun x => (D.d2 x).continuousAt
theorem contp : Continuous fun x => (γ x)⁻¹ := D.contγ.inv₀ D.ne_zero

theorem sq_ne (x : ℝ) : rt γ x ≠ 0 := by
  rw [rt, Ne, cpow_eq_zero_iff]; exact fun h => D.ne_zero x h.1

omit D in
theorem sq_sq (γ : ℝ → ℂ) (x : ℝ) : rt γ x ^ 2 = γ x := by
  rw [rt, ← cpow_nat_mul]; norm_num

theorem hasDerivAt_sq (x : ℝ) : HasDerivAt (rt γ) (γ1 x / (2 * γ x) * rt γ x) x := by
  have h1 : HasDerivAt (fun u : ℂ => u ^ ((1/2 : ℂ))) _ (γ x) :=
    (hasDerivAt_id' (γ x)).cpow_const (D.slit x)
  have h2 := h1.comp_of_eq x (D.d1 x) rfl
  refine h2.congr_deriv ?_
  rw [cpow_sub _ _ (D.ne_zero x), cpow_one, rt]
  have := D.ne_zero x
  field_simp

theorem hasDerivAt_PP (x : ℝ) : HasDerivAt (PP γ) (γ x)⁻¹ x :=
  intervalIntegral.integral_hasDerivAt_right (D.contp.intervalIntegrable _ _)
    (D.contp.stronglyMeasurableAtFilter _ _) D.contp.continuousAt

/-- The logarithmic derivatives. -/
theorem hasDerivAt_up (x : ℝ) :
    HasDerivAt (up h γ) ((γ1 x / (2 * γ x) - (γ x)⁻¹ / h) * up h γ x) x := by
  have h1 := (D.hasDerivAt_sq x).mul (((D.hasDerivAt_PP x).neg.div_const (h:ℂ)).cexp)
  refine h1.congr_deriv ?_
  simp only [up, Pi.neg_apply]; ring

theorem hasDerivAt_um (x : ℝ) :
    HasDerivAt (um h γ) ((γ1 x / (2 * γ x) + (γ x)⁻¹ / h) * um h γ x) x := by
  have h1 := (D.hasDerivAt_sq x).mul (((D.hasDerivAt_PP x).div_const (h:ℂ)).cexp)
  refine h1.congr_deriv ?_
  simp only [um]; ring

theorem hasDerivAt_quot (x : ℝ) : HasDerivAt (fun x => γ1 x / (2 * γ x))
    (γ2 x / (2 * γ x) - γ1 x ^ 2 / (2 * γ x ^ 2)) x := by
  have h1 := (D.d2 x).div ((D.d1 x).const_mul 2) (mul_ne_zero two_ne_zero (D.ne_zero x))
  refine h1.congr_deriv ?_
  have := D.ne_zero x
  field_simp

/-- `h² up'' = Q up`. -/
theorem hasDerivAt_up1 (x : ℝ) :
    HasDerivAt (fun x => (γ1 x / (2 * γ x) - (γ x)⁻¹ / h) * up h γ x)
      (QN h γ γ1 γ2 x / h^2 * up h γ x) x := by
  have h1 := ((D.hasDerivAt_quot x).sub (((D.d1 x).fun_inv (D.ne_zero x)).div_const (h:ℂ))).mul
    (D.hasDerivAt_up x)
  refine h1.congr_deriv ?_
  have h2 := D.ne_zero x
  have h3 : (h:ℂ) ≠ 0 := ofReal_ne_zero.2 D.h_pos.ne'
  rw [QN]
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem hasDerivAt_um1 (x : ℝ) :
    HasDerivAt (fun x => (γ1 x / (2 * γ x) + (γ x)⁻¹ / h) * um h γ x)
      (QN h γ γ1 γ2 x / h^2 * um h γ x) x := by
  have h1 := ((D.hasDerivAt_quot x).add (((D.d1 x).fun_inv (D.ne_zero x)).div_const (h:ℂ))).mul
    (D.hasDerivAt_um x)
  refine h1.congr_deriv ?_
  have h2 := D.ne_zero x
  have h3 : (h:ℂ) ≠ 0 := ofReal_ne_zero.2 D.h_pos.ne'
  rw [QN]
  simp only [Pi.add_apply]
  field_simp
  ring

/-! ## Decay -/

theorem PP_sub (x y : ℝ) : PP γ y - PP γ x = ∫ t in x..y, (γ t)⁻¹ :=
  intervalIntegral.integral_interval_sub_left (D.contp.intervalIntegrable _ _)
    (D.contp.intervalIntegrable _ _)

theorem re_PP_sub {x y : ℝ} (hxy : x ≤ y) : β * (y - x) ≤ (PP γ y - PP γ x).re := by
  rw [D.PP_sub, ← reCLM_apply, ← reCLM.intervalIntegral_comp_comm (D.contp.intervalIntegrable _ _)]
  have h1 := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume) (c := β))
    ((reCLM.continuous.comp D.contp).intervalIntegrable x y) fun t _ => D.re t
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  exact h1

omit D in
theorem norm_sq_sq (γ : ℝ → ℂ) (x : ℝ) : ‖rt γ x‖ ^ 2 = ‖γ x‖ := by
  rw [← norm_pow, sq_sq]

theorem norm_mul_le {x y : ℝ} (hxy : x ≤ y) :
    ‖um h γ x * up h γ y‖ ≤ C * Real.exp (-(β/h) * (y - x)) := by
  have h1 : um h γ x * up h γ y = rt γ x * rt γ y * cexp (-(PP γ y - PP γ x)/h) := by
    rw [um, up, mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
  have h2 : ‖rt γ x‖ * ‖rt γ y‖ ≤ C := by
    have a1 := norm_sq_sq γ x
    have a2 := norm_sq_sq γ y
    nlinarith [sq_nonneg (‖rt γ x‖ - ‖rt γ y‖), D.upper x, D.upper y]
  rw [h1, norm_mul, norm_mul, Complex.norm_exp]
  have h3 : (-(PP γ y - PP γ x) / (h:ℂ)).re ≤ -(β/h) * (y - x) := by
    rw [div_ofReal_re, neg_re, div_le_iff₀ D.h_pos]
    have h4 := D.re_PP_sub hxy
    have h5 : -(β/h) * (y - x) * h = -(β * (y - x)) := by
      have := D.h_pos.ne'
      field_simp
    linarith
  exact mul_le_mul h2 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le D.hC.le

theorem norm_ker_le (x y : ℝ) :
    ‖ker h γ x y‖ ≤ C / (2*h) * Real.exp (-(β/h) * |y - x|) := by
  have hh := D.h_pos
  have h0 : ‖(2 * (h:ℂ))‖ = 2 * h := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh]; simp
  rw [ker]
  split_ifs with hxy
  · rw [norm_div, h0, div_mul_eq_mul_div, abs_of_nonneg (sub_nonneg.2 hxy)]
    gcongr
    exact D.norm_mul_le hxy
  · rw [norm_div, h0, div_mul_eq_mul_div, abs_of_nonpos (by linarith), neg_sub, mul_comm (up h γ x)]
    gcongr
    exact D.norm_mul_le (not_le.1 hxy).le

omit D in
theorem ker_comm (h : ℝ) (γ : ℝ → ℂ) (x y : ℝ) : ker h γ x y = ker h γ y x := by
  rw [ker, ker]
  rcases lt_trichotomy x y with h1 | h1 | h1
  · rw [ite_eq_left h1.le, ite_eq_right (not_le.2 h1), mul_comm]
  · subst h1; rfl
  · rw [ite_eq_right (not_le.2 h1), ite_eq_left h1.le, mul_comm]

omit D in
/-- On the diagonal. -/
theorem ker_self (h : ℝ) (γ : ℝ → ℂ) (x : ℝ) : ker h γ x x = γ x / (2*h) := by
  rw [ker, ite_eq_left le_rfl, um, up, mul_mul_mul_comm, ← Complex.exp_add, ← sq_sq γ x]
  rw [neg_div, add_neg_cancel, Complex.exp_zero]; ring

/-! ## The equation -/

theorem um_ne (x : ℝ) : um h γ x ≠ 0 := mul_ne_zero (D.sq_ne x) (Complex.exp_ne_zero _)
theorem up_ne (x : ℝ) : up h γ x ≠ 0 := mul_ne_zero (D.sq_ne x) (Complex.exp_ne_zero _)

theorem contup : Continuous (up h γ) := continuous_iff_continuousAt.2 fun x =>
  (D.hasDerivAt_up x).continuousAt
theorem contum : Continuous (um h γ) := continuous_iff_continuousAt.2 fun x =>
  (D.hasDerivAt_um x).continuousAt

theorem up_decay (x : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ y, x ≤ y → ‖up h γ y‖ ≤ K * Real.exp (-(β/h) * (y-x)) := by
  have h0 := norm_pos_iff.2 (D.um_ne x)
  refine ⟨C / ‖um h γ x‖, by have := D.hC; positivity, fun y hy => ?_⟩
  have h1 := D.norm_mul_le hy
  rw [norm_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  linarith

theorem um_decay (x : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ y, y ≤ x → ‖um h γ y‖ ≤ K * Real.exp (-(β/h) * (x-y)) := by
  have h0 := norm_pos_iff.2 (D.up_ne x)
  refine ⟨C / ‖up h γ x‖, by have := D.hC; positivity, fun y hy => ?_⟩
  have h1 := D.norm_mul_le hy
  rw [norm_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  linarith

theorem norm_quot_le (x : ℝ) : ‖γ1 x / (2 * γ x)‖ ≤ C / c := by
  have hc := D.c_pos
  have h1 := D.lower x
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  have h3 := norm_pos_iff.2 (D.ne_zero x)
  rw [norm_div, norm_mul, h2, div_le_div_iff₀ (by positivity) hc]
  nlinarith [D.upper1 x, norm_nonneg (γ1 x), D.hC, mul_le_mul_of_nonneg_left h1 D.hC.le]

theorem norm_inv_le (x : ℝ) : ‖(γ x)⁻¹ / (h:ℂ)‖ ≤ 1 / (c * h) := by
  have hc := D.c_pos
  have hh := D.h_pos
  rw [norm_div, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hh, ← one_div, div_div]
  have := D.lower x
  gcongr

theorem continuous_QN : Continuous (QN h γ γ1 γ2) := by
  have h1 := D.contγ
  have h2 := D.contγ1
  have h3 := D.cont
  unfold QN
  exact (((h1.inv₀ D.ne_zero).pow 2).add (continuous_const.mul (h3.div h1 D.ne_zero))).sub
    (continuous_const.mul ((h2.div h1 D.ne_zero).pow 2))

theorem norm_QN_le : ∃ K, 0 ≤ K ∧ ∀ x, ‖QN h γ γ1 γ2 x‖ ≤ K := by
  have hc := D.c_pos
  have hC := D.hC
  refine ⟨(1/c)^2 + ‖(h^2/2 : ℂ)‖ * (C/c) + ‖(h^2/4 : ℂ)‖ * (C/c)^2, by positivity, fun x => ?_⟩
  have h1 := D.lower x
  have e0 : ‖(γ x)⁻¹‖ ≤ 1/c := by rw [norm_inv, ← one_div]; gcongr
  have e1 : ‖γ1 x / γ x‖ ≤ C/c := by rw [norm_div]; gcongr; exact D.upper1 x
  have e2 : ‖γ2 x / γ x‖ ≤ C/c := by rw [norm_div]; gcongr; exact D.upper2 x
  rw [QN]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_pow]; gcongr
  · rw [norm_mul]; gcongr
  · rw [norm_mul, norm_pow]; gcongr

omit D in
theorem tendsto_exp {b x : ℝ} (hb : 0 < b) :
    Tendsto (fun y => Real.exp (-b * (y - x))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  exact (tendsto_atTop_add_const_right atTop (-x) tendsto_id).const_mul_atTop_of_neg
    (neg_lt_zero.2 hb)

/-- The half-line to the right. -/
theorem integral_up {f f1 f2 : ℝ → ℂ} {M : ℝ} (d1 : ∀ x, HasDerivAt f (f1 x) x)
    (d2 : ∀ x, HasDerivAt f1 (f2 x) x) (hc : Continuous f2) (b0 : ∀ x, ‖f x‖ ≤ M)
    (b1 : ∀ x, ‖f1 x‖ ≤ M) (b2 : ∀ x, ‖f2 x‖ ≤ M) (x : ℝ) :
    IntegrableOn (fun y => up h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y)) (Ioi x) ∧
    ∫ y in Ioi x, up h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y) =
      h^2 * (up h γ x * f1 x - (γ1 x / (2 * γ x) - (γ x)⁻¹ / h) * up h γ x * f x) := by
  have hh := D.h_pos
  have hb : 0 < β/h := div_pos D.β_pos hh
  have hM : 0 ≤ M := (norm_nonneg _).trans (b0 0)
  obtain ⟨K, hK, hup⟩ := D.up_decay x
  obtain ⟨K', hK', hQ⟩ := D.norm_QN_le
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  have hi : IntegrableOn (fun y => up h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y)) (Ioi x) := by
    have h1 : IntegrableOn (fun y => K * (‖(h^2:ℂ)‖ * M + K' * M) * Real.exp (-(β/h) * (y-x)))
        (Ioi x) := by
      have h2 : (fun y => Real.exp (-(β/h) * (y-x))) =
          fun y => Real.exp ((β/h)*x) * Real.exp (-(β/h) * y) := by
        funext y; rw [← Real.exp_add]; congr 1; ring
      have h3 : IntegrableOn (fun y => Real.exp (-(β/h) * (y-x))) (Ioi x) := by
        rw [h2]; exact (exp_neg_integrableOn_Ioi x hb).const_mul _
      exact h3.const_mul _
    refine Integrable.mono' h1 ?_ ?_
    · exact (D.contup.mul ((continuous_const.mul hc).add
        (D.continuous_QN.mul cf))).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
      rw [norm_mul]
      calc _ ≤ (K * Real.exp (-(β/h) * (y-x))) * (‖(h^2:ℂ)‖ * M + K' * M) := by
            gcongr
            · exact hup y (le_of_lt hy)
            · refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, norm_neg]
              gcongr
              exacts [b2 y, hQ y, b0 y]
        _ = _ := by ring
  refine ⟨hi, ?_⟩
  let F : ℝ → ℂ := fun y =>
    h^2 * ((γ1 y / (2 * γ y) - (γ y)⁻¹ / h) * up h γ y * f y - up h γ y * f1 y)
  have hF (y : ℝ) : HasDerivAt F (up h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y)) y := by
    have h1 := (((D.hasDerivAt_up1 y).mul (d1 y)).sub
      ((D.hasDerivAt_up y).mul (d2 y))).const_mul ((h:ℂ)^2)
    refine h1.congr_deriv ?_
    have h3 : (h:ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun y => ‖(h^2:ℂ)‖ * ((C/c + 1/(c*h)) * M + M) *
        (K * Real.exp (-(β/h) * (y - x)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp (x := x) hb).const_mul K).const_mul _
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop x] with y hy
    have a1 : ‖γ1 y / (2 * γ y) - (γ y)⁻¹ / h‖ ≤ C/c + 1/(c*h) :=
      (norm_sub_le _ _).trans (add_le_add (D.norm_quot_le y) (D.norm_inv_le y))
    have a2 : ‖(γ1 y / (2 * γ y) - (γ y)⁻¹ / h) * up h γ y * f y - up h γ y * f1 y‖ ≤
        ((C/c + 1/(c*h)) * M + M) * ‖up h γ y‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      have a3 := mul_le_mul (mul_le_mul_of_nonneg_right a1 (norm_nonneg (up h γ y))) (b0 y)
        (norm_nonneg _) (by have := D.hC; have := D.c_pos; positivity)
      have a4 := mul_le_mul_of_nonneg_left (b1 y) (norm_nonneg (up h γ y))
      nlinarith
    calc ‖F y‖ = ‖(h^2:ℂ)‖ * _ := norm_mul _ _
      _ ≤ ‖(h^2:ℂ)‖ * (((C/c + 1/(c*h)) * M + M) * ‖up h γ y‖) := by gcongr
      _ ≤ ‖(h^2:ℂ)‖ * (((C/c + 1/(c*h)) * M + M) * (K * Real.exp (-(β/h) * (y-x)))) := by
          have := hup y hy
          have := D.hC; have := D.c_pos
          gcongr
      _ = _ := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hF y) hi hlim]
  simp only [F]; ring

omit D in
theorem comp_neg {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' (-x)) :
    HasDerivAt (fun x => f (-x)) (-f') x := by
  have h1 := hf.scomp x (hasDerivAt_neg x)
  rw [neg_smul, one_smul] at h1
  exact h1

/-- The reflected data. -/
theorem refl : Dat h β c C (fun x => γ (-x)) (fun x => -γ1 (-x)) (fun x => γ2 (-x)) where
  h_pos := D.h_pos
  β_pos := D.β_pos
  c_pos := D.c_pos
  d1 x := comp_neg (D.d1 (-x))
  d2 x := by simpa using (comp_neg (D.d2 (-x))).fun_neg
  cont := D.cont.comp continuous_neg
  lower x := D.lower _
  upper x := D.upper _
  upper1 x := by rw [norm_neg]; exact D.upper1 _
  upper2 x := D.upper2 _
  re x := D.re _

omit D in
theorem up_refl (h : ℝ) (γ : ℝ → ℂ) (y : ℝ) : up h (fun x => γ (-x)) y = um h γ (-y) := by
  have h1 : PP (fun x => γ (-x)) y = -PP γ (-y) := by
    rw [PP, PP, intervalIntegral.integral_comp_neg (fun t => (γ t)⁻¹), neg_zero,
      intervalIntegral.integral_symm]
  rw [up, um, h1, neg_neg]; rfl

/-- The half-line to the left. -/
theorem integral_um {f f1 f2 : ℝ → ℂ} {M : ℝ} (d1 : ∀ x, HasDerivAt f (f1 x) x)
    (d2 : ∀ x, HasDerivAt f1 (f2 x) x) (hc : Continuous f2) (b0 : ∀ x, ‖f x‖ ≤ M)
    (b1 : ∀ x, ‖f1 x‖ ≤ M) (b2 : ∀ x, ‖f2 x‖ ≤ M) (x : ℝ) :
    IntegrableOn (fun y => um h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y)) (Iic x) ∧
    ∫ y in Iic x, um h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y) =
      h^2 * ((γ1 x / (2 * γ x) + (γ x)⁻¹ / h) * um h γ x * f x - um h γ x * f1 x) := by
  obtain ⟨i1, e1⟩ := D.refl.integral_up (f := fun y => f (-y)) (f1 := fun y => -f1 (-y))
    (f2 := fun y => f2 (-y)) (M := M)
    (fun y => comp_neg (d1 (-y))) (fun y => by simpa using (comp_neg (d2 (-y))).fun_neg)
    (hc.comp continuous_neg) (fun y => b0 _) (fun y => by rw [norm_neg]; exact b1 _)
    (fun y => b2 _) (-x)
  have e0 : (fun y => up h (fun x => γ (-x)) y * (-h^2 * f2 (-y) +
      QN h (fun x => γ (-x)) (fun x => -γ1 (-x)) (fun x => γ2 (-x)) y * f (-y))) =
      fun y => (fun t => um h γ t * (-h^2 * f2 t + QN h γ γ1 γ2 t * f t)) (-y) := by
    funext y
    simp only [up_refl, QN]; ring
  rw [e0] at i1 e1
  constructor
  · have := i1.comp_neg_Iio
    simp only [neg_neg] at this
    exact (integrableOn_Iic_iff_integrableOn_Iio eNorm_ne_top).2 this
  · rw [integral_comp_neg_Ioi (-x) (fun t => um h γ t * (-h^2 * f2 t + QN h γ γ1 γ2 t * f t)),
      neg_neg] at e1
    rw [e1, up_refl]; simp only [neg_neg]; ring

/-- **The explicit function is the Green function** of `-h²∂² + Q`. -/
theorem integral_ker {f f1 f2 : ℝ → ℂ} {M : ℝ} (d1 : ∀ x, HasDerivAt f (f1 x) x)
    (d2 : ∀ x, HasDerivAt f1 (f2 x) x) (hc : Continuous f2) (b0 : ∀ x, ‖f x‖ ≤ M)
    (b1 : ∀ x, ‖f1 x‖ ≤ M) (b2 : ∀ x, ‖f2 x‖ ≤ M) (x : ℝ) :
    ∫ y, ker h γ x y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y) = f x := by
  obtain ⟨i1, e1⟩ := D.integral_up d1 d2 hc b0 b1 b2 x
  obtain ⟨i2, e2⟩ := D.integral_um d1 d2 hc b0 b1 b2 x
  have hh : (h:ℂ) ≠ 0 := ofReal_ne_zero.2 D.h_pos.ne'
  have k1 : EqOn (fun y => ker h γ x y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y))
      (fun y => um h γ x / (2*h) * (up h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y))) (Ioi x) :=
    fun y hy => by
      simp only [ker, ite_eq_left (le_of_lt hy)]; ring
  have k2 : EqOn (fun y => ker h γ x y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y))
      (fun y => up h γ x / (2*h) * (um h γ y * (-h^2 * f2 y + QN h γ γ1 γ2 y * f y))) (Iic x) :=
    fun y hy => by
      change ker h γ x y * _ = _
      rw [ker_comm h γ x y, ker, ite_eq_left (show y ≤ x from hy)]; ring
  have j1 := (integrableOn_congr_fun k1 measurableSet_Ioi).2 (i1.const_mul _)
  have j2 := (integrableOn_congr_fun k2 measurableSet_Iic).2 (i2.const_mul _)
  rw [← intervalIntegral.integral_Iic_add_Ioi j2 j1, setIntegral_congr_fun measurableSet_Ioi k1,
    setIntegral_congr_fun measurableSet_Iic k2, integral_const_mul, integral_const_mul, e1, e2]
  have hw : um h γ x * up h γ x = γ x := by
    have := ker_self h γ x
    rw [ker, ite_eq_left le_rfl] at this
    field_simp at this
    exact this
  have h2 := D.ne_zero x
  have e3 : up h γ x / (2*h) * (h^2 * ((γ1 x / (2 * γ x) + (γ x)⁻¹ / h) * um h γ x * f x
      - um h γ x * f1 x)) + um h γ x / (2*h) * (h^2 * (up h γ x * f1 x
      - (γ1 x / (2 * γ x) - (γ x)⁻¹ / h) * up h γ x * f x)) =
      (um h γ x * up h γ x) * (γ x)⁻¹ * f x := by
    field_simp; ring
  rw [e3, hw, mul_inv_cancel₀ h2, one_mul]

/-! ## Bounds in `L²` -/

omit D in
theorem integral_exp_abs {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Integrable (fun y => Real.exp (-(2*b) * |y - x|)) ∧
      ∫ y, Real.exp (-(2*b) * |y - x|) = 1 / b := by
  have h2 : ∫ y, Real.exp (-(2*b) * |y|) = 1 / b := by
    rw [integral_comp_abs (f := fun y => Real.exp (-(2*b) * y)),
      integral_exp_mul_Ioi (by linarith : -(2*b) < 0) 0]
    simp; field_simp
  have h1 : Integrable fun y => Real.exp (-(2*b) * |y|) :=
    .of_integral_ne_zero (by rw [h2]; positivity)
  exact ⟨h1.comp_sub_right x, by rw [integral_sub_right_eq_self
    (fun y => Real.exp (-(2*b) * |y|)) x, h2]⟩

theorem continuous_ker (x : ℝ) : Continuous (ker h γ x) := by
  unfold ker
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun y hy => ?_
  · exact (continuous_const.mul D.contup).div_const _
  · exact (continuous_const.mul D.contum).div_const _
  · rw [hy]; ring

theorem integral_ker_sq (x : ℝ) : Integrable (fun y => ‖ker h γ x y‖^2) ∧
    ∫ y, ‖ker h γ x y‖^2 ≤ C^2 / (4 * h * β) := by
  have hh := D.h_pos
  have hβ := D.β_pos
  obtain ⟨i1, e1⟩ := integral_exp_abs (div_pos hβ hh) x
  have hb (y : ℝ) : ‖ker h γ x y‖^2 ≤ (C/(2*h))^2 * Real.exp (-(2*(β/h)) * |y - x|) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (D.norm_ker_le x y) 2
    rw [mul_pow, ← Real.exp_natCast_mul] at h1
    refine h1.trans_eq ?_
    congr 2; push_cast; ring
  have i2 : Integrable (fun y => ‖ker h γ x y‖^2) :=
    (i1.const_mul _).mono' ((D.continuous_ker x).norm.pow 2).aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hb y)
  refine ⟨i2, (integral_mono i2 (i1.const_mul _) hb).trans_eq ?_⟩
  rw [integral_const_mul, e1]
  field_simp; ring

/-- The derivative from the right in the first variable. -/
theorem ker_right_deriv (x y : ℝ) : ∃ k', HasDerivWithinAt (fun t => ker h γ t y) k' (Ici x) x ∧
    ‖k'‖ ≤ (C/c + 1/(c*h)) * (C/(2*h) * Real.exp (-(β/h) * |y - x|)) := by
  have hq : ∀ s : ℂ, ‖s‖ ≤ 1/(c*h) → ‖γ1 x / (2 * γ x) + s‖ ≤ C/c + 1/(c*h) := fun s hs =>
    (norm_add_le _ _).trans (add_le_add (D.norm_quot_le x) hs)
  rcases lt_or_ge x y with hxy | hxy
  · refine ⟨(γ1 x / (2 * γ x) + (γ x)⁻¹ / h) * ker h γ x y, ?_, ?_⟩
    · have h1 : HasDerivAt (fun t => um h γ t * up h γ y / (2*h))
          ((γ1 x / (2 * γ x) + (γ x)⁻¹ / h) * ker h γ x y) x := by
        refine (((D.hasDerivAt_um x).mul_const _).div_const _).congr_deriv ?_
        rw [ker, ite_eq_left hxy.le]; ring
      refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [eventually_le_nhds hxy] with t ht
      rw [ker, ite_eq_left ht]
    · rw [norm_mul]
      have := D.hC; have := D.c_pos; have := D.h_pos
      exact mul_le_mul (hq _ (D.norm_inv_le x)) (D.norm_ker_le x y) (norm_nonneg _) (by positivity)
  · refine ⟨(γ1 x / (2 * γ x) + -((γ x)⁻¹ / h)) * ker h γ x y, ?_, ?_⟩
    · have h1 : HasDerivAt (fun t => um h γ y * up h γ t / (2*h))
          ((γ1 x / (2 * γ x) + -((γ x)⁻¹ / h)) * ker h γ x y) x := by
        refine (((D.hasDerivAt_up x).const_mul _).div_const _).congr_deriv ?_
        rw [ker_comm, ker, ite_eq_left hxy]; ring
      refine h1.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · rw [ker_comm, ker, ite_eq_left (hxy.trans ht)]
      · rw [ker_comm, ker, ite_eq_left hxy]
    · rw [norm_mul]
      have := D.hC; have := D.c_pos; have := D.h_pos
      exact mul_le_mul (hq _ (by rw [norm_neg]; exact D.norm_inv_le x)) (D.norm_ker_le x y)
        (norm_nonneg _) (by positivity)

theorem continuous_ker_left (y : ℝ) : Continuous fun x => ker h γ x y := by
  simp_rw [ker_comm h γ _ y]; exact D.continuous_ker y

/-- Lipschitz bound for `|x' - x| ≤ h`. -/
theorem norm_ker_sub_le {x x' : ℝ} (h1 : x ≤ x') (h2 : x' ≤ x + h) (y : ℝ) :
    ‖ker h γ x' y - ker h γ x y‖ ≤
      ((C/c + 1/(c*h)) * (C/(2*h)) * Real.exp β * (x' - x)) * Real.exp (-(β/h) * |y - x|) := by
  have hh := D.h_pos
  have hβ := D.β_pos
  have hC := D.hC
  have hc := D.c_pos
  choose k' hk using fun t => D.ker_right_deriv t y
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun t => ker h γ t y)
    (f' := k') (a := x) (b := x')
    (C := (C/c + 1/(c*h)) * (C/(2*h) * (Real.exp β * Real.exp (-(β/h) * |y - x|))))
    (D.continuous_ker_left y).continuousOn (fun t _ => (hk t).1) (fun t ht => ?_) x'
    (right_mem_Icc.2 h1)
  · refine key.trans_eq ?_; ring
  · refine (hk t).2.trans ?_
    gcongr
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a1 : |y - x| ≤ |y - t| + h := by
      have a2 : |t - x| ≤ h := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      calc |y - x| = |(y - t) + (t - x)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have a3 : β/h * |y - x| ≤ β/h * (|y - t| + h) := by gcongr
    have a4 : β/h * h = β := by field_simp
    nlinarith

theorem integral_ker_sub_sq {x x' : ℝ} (h1 : x ≤ x') (h2 : x' ≤ x + h) :
    ∫ y, ‖ker h γ x' y - ker h γ x y‖^2 ≤
      ((C/c + 1/(c*h)) * (C/(2*h)) * Real.exp β * (x' - x))^2 * (h/β) := by
  have hh := D.h_pos
  have hβ := D.β_pos
  obtain ⟨i1, e1⟩ := integral_exp_abs (div_pos hβ hh) x
  set K := (C/c + 1/(c*h)) * (C/(2*h)) * Real.exp β * (x' - x) with hK
  have hb (y : ℝ) : ‖ker h γ x' y - ker h γ x y‖^2 ≤
      K^2 * Real.exp (-(2*(β/h)) * |y - x|) := by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (D.norm_ker_sub_le h1 h2 y) 2
    rw [mul_pow, ← Real.exp_natCast_mul] at h3
    refine h3.trans_eq ?_
    congr 2; push_cast; ring
  refine (integral_mono_of_nonneg (.of_forall fun y => by positivity) (i1.const_mul _)
    (.of_forall hb)).trans_eq ?_
  rw [integral_const_mul, e1, one_div_div]

end Dat

end NextOrder.Fourth.OV
