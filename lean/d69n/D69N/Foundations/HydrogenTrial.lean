/-
D69N formalization, foundations: the hydrogen 1s trial function `exp(−a|x − y|)`, its weak
gradient and its integrals.  Everything in this file is proved.
-/
module

public import D69N.StatementSanity0
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The hydrogen 1s trial function and its integrals

For `a > 0` and a centre `y ∈ ℝ³` let `ψ(x) = exp(−a|x − y|)` be the (unnormalized) 1s orbital,
as a function of the position of one electron.  It is Lipschitz but not `C¹` (it has a cusp at
`x = y`).  This file provides the ingredients of the upper bound in the exact ground energy of a
one-electron atom:

* `hydrogenTrial a y : Pos 1 → ℂ` is `ψ`, and `hydrogenTrialGrad a y b` is
  `−a (x − y)_b / |x − y| · exp(−a|x − y|)`;
* `hydrogenTrial_hasWeakPartial`: `hydrogenTrialGrad a y b` is the weak partial derivative of
  `ψ` in the `b`-th coordinate, in the sense of `HasWeakPartial` (and its classical partial
  derivative away from `y`, `partialDeriv_hydrogenTrial`);
* `hydrogenTrial_memLp`, `hydrogenTrialGrad_memLp`: both are square integrable;
* `integral_hydrogenTrial_sq`: `∫ |ψ|² = π/a³`;
* `integral_hydrogenTrialGrad_sq`: `∫ |∇ψ|² = π/a`;
* `integral_hydrogenTrial_sq_div`: `∫ |ψ|²/|x − y| = π/a²`;
* `integrable_hydrogenTrial_sq_div`: `|ψ|²/|x − y'|` is integrable for every centre `y'`.

With `ρ = |ψ|² = exp(−2a r)`, `r = |x − y|`: `∫ ρ = 4π · 2/(2a)³`, `∫ ρ/r = 4π · 1/(2a)²` and
`|∇ψ|² = a² ρ` away from `y`.

## Method

Integrals over `Pos 1 = Fin 1 → E3` are transported to `E3` (`integral_pos_one`), translated to
the origin and computed in polar coordinates (`integral_comp_norm_E3`).  No integral is ever
evaluated through the junk value of a non-integrable function: integrability is proved
(`integrable_exp_neg_mul_norm_sub`, `integrable_exp_neg_mul_norm_sub_div`).  The weak derivative
comes from Rademacher-type integration by parts for Lipschitz functions
(`integral_mul_fderiv_eq_neg_lineDeriv_mul`) and the classical derivative of `ψ` away from the
null set `{x | x 0 = y}` (`fderiv_exp_neg_mul_norm_sub`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## The trial function and its gradient -/

/-- The function `x ↦ exp(−a |x₀ − y|)` on `Pos 1`. -/
noncomputable def hydrogenTrial (a : ℝ) (y : E3) : Pos 1 → ℂ :=
  fun x => (Real.exp (-(a * ‖x 0 - y‖)) : ℂ)

/-- Its weak partial derivative in direction `b`: `−a (x₀ − y)_b / |x₀ − y| · exp(−a |x₀ − y|)`. -/
noncomputable def hydrogenTrialGrad (a : ℝ) (y : E3) (b : Fin 3) : Pos 1 → ℂ :=
  fun x => ((-(a * ((x 0 - y) b / ‖x 0 - y‖)) * Real.exp (-(a * ‖x 0 - y‖)) : ℝ) : ℂ)

/-! ## Radial integrals on `E3` -/

/-- The unit ball of `ℝ³` has volume `4π/3`. -/
theorem measureReal_unitBall_E3 :
    (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Polar coordinates in `ℝ³`: `∫ f(|x|) dx = 4π ∫₀^∞ r² f(r) dr`.  (If one side is the integral of
a non-integrable function then so is the other, by `integrable_comp_norm_E3_iff`, and both are
`0`.) -/
theorem integral_comp_norm_E3 (f : ℝ → ℝ) :
    ∫ x : E3, f ‖x‖ = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure E3) f
  rw [finrank_euclideanSpace_fin, measureReal_unitBall_E3] at h
  rw [h]
  simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- A radial function `x ↦ f(|x|)` is integrable on `ℝ³` if and only if `r ↦ r² f(r)` is
integrable on `(0, ∞)`. -/
theorem integrable_comp_norm_E3_iff (f : ℝ → ℝ) :
    Integrable (fun x : E3 => f ‖x‖) ↔
      IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Set.Ioi 0) := by
  have h := integrable_fun_norm_addHaar (volume : Measure E3) (f := f)
  rw [finrank_euclideanSpace_fin] at h
  simpa using h

/-- `∫₀^∞ r² exp(−c r) dr = 2/c³` for `c > 0`. -/
theorem integral_sq_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(c * r)) = 2 / c ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := c) (by norm_num) hc
  have h3 : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  have e : ∀ t : ℝ, t ^ ((3 : ℝ) - 1) = t ^ 2 := fun t => by
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have e3 : (1 / c) ^ (3 : ℝ) = 1 / c ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, one_div, one_div, inv_pow]
  simp only [e] at h
  rw [h, h3, e3]
  ring

/-- `∫₀^∞ r exp(−c r) dr = 1/c²` for `c > 0`. -/
theorem integral_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(c * r)) = 1 / c ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) (by norm_num) hc
  have h2 : Real.Gamma 2 = 1 := by simp [Nat.factorial]
  have e : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) = t := fun t => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have e2 : (1 / c) ^ (2 : ℝ) = 1 / c ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div, one_div, inv_pow]
  simp only [e] at h
  rw [h, h2, e2, mul_one]

/-- `∫_{ℝ³} exp(−c|u − y|) du = 8π/c³` for `c > 0`. -/
theorem integral_exp_neg_mul_norm_sub {c : ℝ} (hc : 0 < c) (y : E3) :
    ∫ u : E3, Real.exp (-(c * ‖u - y‖)) = 8 * Real.pi / c ^ 3 := by
  rw [integral_sub_right_eq_self (fun u : E3 => Real.exp (-(c * ‖u‖))) y,
    integral_comp_norm_E3 (fun r => Real.exp (-(c * r))), integral_sq_mul_exp_neg_mul_Ioi hc]
  ring

/-- `∫_{ℝ³} exp(−c|u − y|)/|u − y| du = 4π/c²` for `c > 0`. -/
theorem integral_exp_neg_mul_norm_sub_div {c : ℝ} (hc : 0 < c) (y : E3) :
    ∫ u : E3, Real.exp (-(c * ‖u - y‖)) / ‖u - y‖ = 4 * Real.pi / c ^ 2 := by
  have e : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (Real.exp (-(c * r)) / r)
      = ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(c * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := (Set.mem_Ioi.1 hr).ne'
    field_simp
  rw [integral_sub_right_eq_self (fun u : E3 => Real.exp (-(c * ‖u‖)) / ‖u‖) y,
    integral_comp_norm_E3 (fun r => Real.exp (-(c * r)) / r), e,
    integral_mul_exp_neg_mul_Ioi hc]
  ring

/-- `u ↦ exp(−c|u − y|)` is integrable on `ℝ³` for `c > 0`. -/
theorem integrable_exp_neg_mul_norm_sub {c : ℝ} (hc : 0 < c) (y : E3) :
    Integrable (fun u : E3 => Real.exp (-(c * ‖u - y‖))) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_exp_neg_mul_norm_sub hc y] at h0
  have : 0 < 8 * Real.pi / c ^ 3 := by positivity
  linarith

/-- `u ↦ exp(−c|u − y|)/|u − y'|` is integrable on `ℝ³` for `c > 0` and all centres `y`, `y'`:
the Coulomb singularity at `y'` is integrable and the exponential decays at infinity. -/
theorem integrable_exp_neg_mul_norm_sub_div {c : ℝ} (hc : 0 < c) (y y' : E3) :
    Integrable (fun u : E3 => Real.exp (-(c * ‖u - y‖)) / ‖u - y'‖) := by
  have h0 : Integrable (fun u : E3 => Real.exp (-(c * ‖u - y'‖)) / ‖u - y'‖) := by
    by_contra h
    have h0 := integral_undef h
    rw [integral_exp_neg_mul_norm_sub_div hc y'] at h0
    have : 0 < 4 * Real.pi / c ^ 2 := by positivity
    linarith
  have hm : Measurable (fun u : E3 => Real.exp (-(c * ‖u - y‖)) / ‖u - y'‖) := by fun_prop
  refine (h0.const_mul (Real.exp (c * ‖y - y'‖))).mono' hm.aestronglyMeasurable
    (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ‖u - y'‖ ≤ ‖u - y‖ + ‖y - y'‖ := norm_sub_le_norm_sub_add_norm_sub u y y'
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  rw [mul_add] at h2
  linarith

/-! ## One electron: `Pos 1` versus `E3` -/

/-- An integral over the configurations of one electron is an integral over `ℝ³`. -/
theorem integral_pos_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E3 → G) :
    ∫ x : Pos 1, F (x 0) = ∫ u : E3, F u :=
  (volume_preserving_funUnique (Fin 1) E3).integral_comp' F

/-- Integrability over the configurations of one electron is integrability over `ℝ³`. -/
theorem integrable_pos_one_iff {G : Type*} [NormedAddCommGroup G] (F : E3 → G) :
    Integrable (fun x : Pos 1 => F (x 0)) ↔ Integrable F :=
  (volume_preserving_funUnique (Fin 1) E3).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)

/-! ## Pointwise identities -/

/-- `|ψ(x)|² = exp(−2a|x₀ − y|)`. -/
theorem norm_hydrogenTrial_sq (a : ℝ) (y : E3) (x : Pos 1) :
    ‖hydrogenTrial a y x‖ ^ 2 = Real.exp (-(2 * a * ‖x 0 - y‖)) := by
  rw [hydrogenTrial, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `|∂_b ψ(x)|² = a² ((x₀ − y)_b / |x₀ − y|)² exp(−2a|x₀ − y|)`. -/
theorem norm_hydrogenTrialGrad_sq (a : ℝ) (y : E3) (b : Fin 3) (x : Pos 1) :
    ‖hydrogenTrialGrad a y b x‖ ^ 2
      = a ^ 2 * ((x 0 - y) b / ‖x 0 - y‖) ^ 2 * Real.exp (-(2 * a * ‖x 0 - y‖)) := by
  rw [hydrogenTrialGrad, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, mul_pow,
    ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- `|∇ψ(x)|² = a² |ψ(x)|²` away from the nucleus. -/
theorem sum_norm_hydrogenTrialGrad_sq (a : ℝ) (y : E3) {x : Pos 1} (hx : x 0 ≠ y) :
    ∑ b : Fin 3, ‖hydrogenTrialGrad a y b x‖ ^ 2 = a ^ 2 * ‖hydrogenTrial a y x‖ ^ 2 := by
  simp only [norm_hydrogenTrialGrad_sq, norm_hydrogenTrial_sq]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hn : ‖x 0 - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hs : ∑ b : Fin 3, ((x 0 - y) b / ‖x 0 - y‖) ^ 2 = 1 := by
    simp only [div_pow]
    rw [← Finset.sum_div]
    have h := EuclideanSpace.norm_sq_eq (x 0 - y)
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [← h]
    exact div_self (pow_ne_zero 2 hn)
  rw [hs, mul_one]

/-- `|∂_b ψ(x)|² ≤ a² |ψ(x)|²` at every point (also at the nucleus, where the left side is `0`
by Lean's `a / 0 = 0`). -/
theorem norm_hydrogenTrialGrad_sq_le (a : ℝ) (y : E3) (b : Fin 3) (x : Pos 1) :
    ‖hydrogenTrialGrad a y b x‖ ^ 2 ≤ a ^ 2 * ‖hydrogenTrial a y x‖ ^ 2 := by
  rw [norm_hydrogenTrialGrad_sq, norm_hydrogenTrial_sq]
  have hq : ((x 0 - y) b / ‖x 0 - y‖) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_norm]
    exact div_le_one_of_le₀ (PiLp.norm_apply_le (x 0 - y) b) (norm_nonneg _)
  have he := Real.exp_pos (-(2 * a * ‖x 0 - y‖))
  nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) he.le]

/-- The trial function is continuous. -/
theorem continuous_hydrogenTrial (a : ℝ) (y : E3) : Continuous (hydrogenTrial a y) := by
  unfold hydrogenTrial
  fun_prop

/-- The gradient of the trial function is (Borel) measurable. -/
theorem measurable_hydrogenTrialGrad (a : ℝ) (y : E3) (b : Fin 3) :
    Measurable (hydrogenTrialGrad a y b) := by
  unfold hydrogenTrialGrad
  fun_prop

/-! ## Square integrability and the three integrals -/

/-- `|ψ|²` is integrable. -/
theorem integrable_norm_hydrogenTrial_sq {a : ℝ} (ha : 0 < a) (y : E3) :
    Integrable (fun x : Pos 1 => ‖hydrogenTrial a y x‖ ^ 2) := by
  simp only [norm_hydrogenTrial_sq]
  exact (integrable_pos_one_iff (fun u : E3 => Real.exp (-(2 * a * ‖u - y‖)))).2
    (integrable_exp_neg_mul_norm_sub (by positivity) y)

/-- The trial function `ψ(x) = exp(−a|x − y|)`, `a > 0`, is square integrable. -/
theorem hydrogenTrial_memLp {a : ℝ} (ha : 0 < a) (y : E3) : MemLp (hydrogenTrial a y) 2 volume :=
  (memLp_two_iff _).2 ⟨(continuous_hydrogenTrial a y).aestronglyMeasurable,
    integrable_norm_hydrogenTrial_sq ha y⟩

/-- The gradient `−a (x − y)_b/|x − y| · exp(−a|x − y|)` of the trial function is square
integrable. -/
theorem hydrogenTrialGrad_memLp {a : ℝ} (ha : 0 < a) (y : E3) (b : Fin 3) :
    MemLp (hydrogenTrialGrad a y b) 2 volume := by
  have hm := measurable_hydrogenTrialGrad a y b
  refine (memLp_two_iff _).2 ⟨hm.aestronglyMeasurable, ?_⟩
  refine ((integrable_norm_hydrogenTrial_sq ha y).const_mul (a ^ 2)).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_hydrogenTrialGrad_sq_le a y b x

/-- `|∂_b ψ|²` is integrable. -/
theorem integrable_norm_hydrogenTrialGrad_sq {a : ℝ} (ha : 0 < a) (y : E3) (b : Fin 3) :
    Integrable (fun x : Pos 1 => ‖hydrogenTrialGrad a y b x‖ ^ 2) :=
  ((memLp_two_iff _).1 (hydrogenTrialGrad_memLp ha y b)).2

/-- **Normalization**: `∫ exp(−2a|x − y|) dx = π/a³` for `a > 0`. -/
theorem integral_hydrogenTrial_sq {a : ℝ} (ha : 0 < a) (y : E3) :
    ∫ x : Pos 1, ‖hydrogenTrial a y x‖ ^ 2 = Real.pi / a ^ 3 := by
  simp only [norm_hydrogenTrial_sq]
  rw [integral_pos_one (fun u : E3 => Real.exp (-(2 * a * ‖u - y‖))),
    integral_exp_neg_mul_norm_sub (by positivity) y]
  field_simp
  ring

/-- **Kinetic energy**: `∫ |∇ψ|² dx = a² ∫ exp(−2a|x − y|) dx = π/a` for `a > 0`. -/
theorem integral_hydrogenTrialGrad_sq {a : ℝ} (ha : 0 < a) (y : E3) :
    ∑ b : Fin 3, ∫ x : Pos 1, ‖hydrogenTrialGrad a y b x‖ ^ 2 = Real.pi / a := by
  rw [← integral_finsetSum _ fun b _ => integrable_norm_hydrogenTrialGrad_sq ha y b]
  have hae : (fun x : Pos 1 => ∑ b : Fin 3, ‖hydrogenTrialGrad a y b x‖ ^ 2)
      =ᵐ[volume] fun x => a ^ 2 * ‖hydrogenTrial a y x‖ ^ 2 := by
    filter_upwards [compl_mem_ae_iff.2 (volume_electron_at 1 0 y)] with x hx
    exact sum_norm_hydrogenTrialGrad_sq a y hx
  rw [integral_congr_ae hae, integral_const_mul, integral_hydrogenTrial_sq ha y]
  field_simp

/-- **Coulomb energy**: `∫ exp(−2a|x − y|)/|x − y| dx = π/a²` for `a > 0`. -/
theorem integral_hydrogenTrial_sq_div {a : ℝ} (ha : 0 < a) (y : E3) :
    ∫ x : Pos 1, ‖hydrogenTrial a y x‖ ^ 2 / ‖x 0 - y‖ = Real.pi / a ^ 2 := by
  simp only [norm_hydrogenTrial_sq]
  rw [integral_pos_one (fun u : E3 => Real.exp (-(2 * a * ‖u - y‖)) / ‖u - y‖),
    integral_exp_neg_mul_norm_sub_div (by positivity) y]
  field_simp
  ring

/-- `exp(−2a|x − y|)/|x − y'|` is integrable for `a > 0` and every centre `y'`, equal to `y` or
not. -/
theorem integrable_hydrogenTrial_sq_div {a : ℝ} (ha : 0 < a) (y y' : E3) :
    Integrable (fun x : Pos 1 => ‖hydrogenTrial a y x‖ ^ 2 / ‖x 0 - y'‖) := by
  simp only [norm_hydrogenTrial_sq]
  exact (integrable_pos_one_iff (fun u : E3 => Real.exp (-(2 * a * ‖u - y‖)) / ‖u - y'‖)).2
    (integrable_exp_neg_mul_norm_sub_div (by positivity) y y')

/-! ## The weak gradient -/

/-- The Euclidean norm of `ℝ³` is differentiable away from the origin, with derivative
`v ↦ ⟨x, v⟩ / |x|`. -/
theorem hasFDerivAt_norm_E3 {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun u : E3 => ‖u‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt (by simpa using hx)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [one_div, mul_inv_rev, smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  field_simp

/-- `|exp(−s) − exp(−t)| ≤ |s − t|` for `s, t ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this ht hs (le_of_not_ge hst)
  rw [abs_of_nonneg (by simpa using Real.exp_le_exp.2 (neg_le_neg hst)),
    abs_of_nonpos (by linarith)]
  have h := Real.add_one_le_exp (-(t - s))
  have e : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]
    ring_nf
  have hs1 : Real.exp (-s) ≤ 1 := by simpa using Real.exp_le_exp.2 (neg_nonpos.2 hs)
  have hpos := Real.exp_pos (-s)
  nlinarith [Real.exp_pos (-(t - s))]

/-- The real trial function `x ↦ exp(−a|x₀ − y|)` is `a`-Lipschitz on `Pos 1` (for `a ≥ 0`). -/
theorem lipschitzWith_exp_neg_mul_norm_sub {a : ℝ} (ha : 0 ≤ a) (y : E3) :
    LipschitzWith ⟨a, ha⟩ (fun x : Pos 1 => Real.exp (-(a * ‖x 0 - y‖))) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.dist_eq]
  have h1 := abs_exp_neg_sub_exp_neg_le (s := a * ‖x 0 - y‖) (t := a * ‖x' 0 - y‖)
    (by positivity) (by positivity)
  have h2 : |a * ‖x 0 - y‖ - a * ‖x' 0 - y‖| ≤ a * dist x x' := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_left ?_ ha
    calc |‖x 0 - y‖ - ‖x' 0 - y‖| ≤ ‖(x 0 - y) - (x' 0 - y)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x 0 - x' 0‖ := by rw [sub_sub_sub_cancel_right]
      _ = dist (x 0) (x' 0) := (dist_eq_norm _ _).symm
      _ ≤ dist x x' := dist_le_pi_dist x x' 0
  exact h1.trans h2

/-- Away from the nucleus the real trial function `x ↦ exp(−a|x₀ − y|)` is differentiable, with
derivative `v ↦ −a exp(−a|x₀ − y|) ⟨x₀ − y, v₀⟩ / |x₀ − y|`. -/
theorem hasFDerivAt_exp_neg_mul_norm_sub (a : ℝ) (y : E3) {x : Pos 1} (hx : x 0 ≠ y) :
    HasFDerivAt (fun x : Pos 1 => Real.exp (-(a * ‖x 0 - y‖)))
      (Real.exp (-(a * ‖x 0 - y‖)) • -(a • ((‖x 0 - y‖⁻¹ • innerSL ℝ (x 0 - y)).comp
        (ContinuousLinearMap.proj 0)))) x := by
  have h0 : HasFDerivAt (fun x : Pos 1 => x 0 - y)
      (ContinuousLinearMap.proj 0 : Pos 1 →L[ℝ] E3) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 x).sub_const y
  have h1 := (hasFDerivAt_norm_E3 (sub_ne_zero.2 hx)).comp x h0
  exact ((h1.const_mul a).neg).exp

/-- Away from the nucleus, the classical partial derivative of `exp(−a|x₀ − y|)` in the `b`-th
coordinate is `−a (x₀ − y)_b / |x₀ − y| · exp(−a|x₀ − y|)`. -/
theorem fderiv_exp_neg_mul_norm_sub (a : ℝ) (y : E3) (b : Fin 3) {x : Pos 1} (hx : x 0 ≠ y) :
    fderiv ℝ (fun x : Pos 1 => Real.exp (-(a * ‖x 0 - y‖))) x
        (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))
      = -(a * ((x 0 - y) b / ‖x 0 - y‖)) * Real.exp (-(a * ‖x 0 - y‖)) := by
  rw [(hasFDerivAt_exp_neg_mul_norm_sub a y hx).fderiv]
  simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, coe_innerSL_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul]
  ring

/-- Sanity check of the definition of `hydrogenTrialGrad`: away from the nucleus the trial
function is differentiable and `hydrogenTrialGrad a y b` is its classical partial derivative
`∂ψ/∂x_b`. -/
theorem partialDeriv_hydrogenTrial (a : ℝ) (y : E3) (b : Fin 3) {x : Pos 1} (hx : x 0 ≠ y) :
    partialDeriv (hydrogenTrial a y) 0 b x = hydrogenTrialGrad a y b x := by
  have hd := hasFDerivAt_exp_neg_mul_norm_sub a y hx
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hd
  have e : (⇑Complex.ofRealCLM ∘ fun x : Pos 1 => Real.exp (-(a * ‖x 0 - y‖)))
      = hydrogenTrial a y := rfl
  rw [e] at h
  rw [partialDeriv, h.fderiv, hydrogenTrialGrad, ← fderiv_exp_neg_mul_norm_sub a y b hx,
    hd.fderiv]
  rfl

/-- Integration by parts for a Lipschitz real function `f` against a compactly supported `C¹`
function `g` on `Pos N`: `∫ f ∂_v g = −∫ (∂_v f) g`, where `∂_v f` is the line derivative of `f`
in the direction `v` (it exists almost everywhere, by Rademacher's theorem). -/
theorem integral_mul_fderiv_eq_neg_lineDeriv_mul {N : ℕ} {f g : Pos N → ℝ} {C : NNReal}
    (hf : LipschitzWith C f) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : Pos N) :
    ∫ x, f x * fderiv ℝ g x v = -∫ x, lineDeriv ℝ f x v * g x := by
  obtain ⟨D, hD⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  rw [hf.integral_lineDeriv_mul_eq (μ := volume) hD hgc v, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hx : DifferentiableAt ℝ g x := hg.differentiable one_ne_zero x
  simp only [hx.lineDeriv_eq_fderiv, map_neg]
  ring

/-- **Weak gradient of the trial function.**  For `a > 0`, the function
`−a (x − y)_b / |x − y| · exp(−a|x − y|)` is the weak partial derivative of `exp(−a|x − y|)` in
the `b`-th coordinate: `∫ ψ ∂_b φ = −∫ (∂_b ψ) φ` for every test function `φ`.  The trial function
is Lipschitz but not differentiable at `x = y`. -/
theorem hydrogenTrial_hasWeakPartial {a : ℝ} (ha : 0 < a) (y : E3) (b : Fin 3) :
    HasWeakPartial (hydrogenTrial a y) (hydrogenTrialGrad a y b) 0 b := by
  refine HasWeakPartialReal.complex ((hydrogenTrial_memLp ha y).locallyIntegrable one_le_two)
    ((hydrogenTrialGrad_memLp ha y b).locallyIntegrable one_le_two) ?_
  intro φ hφ hφc
  have h := integral_mul_fderiv_eq_neg_lineDeriv_mul (lipschitzWith_exp_neg_mul_norm_sub ha.le y)
    (hφ.of_le (by norm_cast)) hφc (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))
  have e : ∫ x : Pos 1, lineDeriv ℝ (fun x : Pos 1 => Real.exp (-(a * ‖x 0 - y‖))) x
        (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) * φ x
      = ∫ x : Pos 1, (-(a * ((x 0 - y) b / ‖x 0 - y‖)) * Real.exp (-(a * ‖x 0 - y‖))) * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (volume_electron_at 1 0 y)] with x hx
    rw [(hasFDerivAt_exp_neg_mul_norm_sub a y hx).differentiableAt.lineDeriv_eq_fderiv,
      fderiv_exp_neg_mul_norm_sub a y b hx]
  rw [e] at h
  simp only [hydrogenTrial, hydrogenTrialGrad, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, h, Complex.ofReal_neg]

end D69N
