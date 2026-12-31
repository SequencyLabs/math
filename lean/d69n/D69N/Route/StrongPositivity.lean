/-
D69N formalization, the route to `WitnessHartree`: node F4 of `BLUEPRINT.md`, strong positivity.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Node F4: strong positivity (strong maximum principle, weak form)

Let `U ⊂ (ℝ³)^N` be open and connected and `f ≥ 0` locally integrable on `U`, with `Δf ≤ M f`
locally in the weak sense.  Then `f = 0` a.e. on `U` or `f > 0` a.e. on `U`
(`F4_StrongPositivity_holds`).

## Method

Let `D = 3N`, `s = |z - x|` the Euclidean distance, `β_r(z) = (r² - s²)₊⁴` and
`A(r) = ∫ f(z) r^{-(D+6)} (r² - s²)₊³ dz`.  Then `Δβ_r = 48 s² (r² - s²)₊² - 8 D (r² - s²)₊³`
(`F4.lapR_beta`) and `∂_r [r^{-(D+6)} (r² - s²)₊³] = (1/8) r^{-(D+7)} Δβ_r` (`F4.hasDerivAt_ker`).
The hypothesis with the test function `β_r ≤ r² (r² - s²)₊³` gives `A'(r) ≤ (M/8) r A(r)`, so
`A(r) exp(-M r²/16)` is nonincreasing (`F4.antitoneOn_avg`).  At a Lebesgue point `x` of `f` with
`f(x) = 0` it tends to zero as `r → 0`; hence `A = 0` and `f = 0` a.e. near `x`, in a ball whose
radius is locally uniform (`F4.local_alternative`).  So the sets of points near which `f = 0` a.e.,
respectively `f > 0` a.e., are open, disjoint and cover `U`, and `U` is connected.

The norm of `Pos N` is the largest of the norms `‖x j‖`; the Euclidean norm enters only through its
square `F4.sq`.  The case `N = 0` (a point) needs no separate treatment.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Filter
open scoped ContDiff Topology

namespace D69N

namespace F4

variable {N : ℕ}

/-! ## Powers of the positive part -/

theorem hasDerivAt_posPow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * max t 0 ^ (n + 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : (fun s : ℝ => max s 0 ^ (n + 2)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [max_eq_right (le_of_lt hs)]
    simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h
  · have h : (fun s : ℝ => max s 0 ^ (n + 2)) =O[𝓝 0] fun s => ‖s - 0‖ ^ (n + 2) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
      have h1 : |max s 0| ≤ |s| := by
        rcases le_total s 0 with h | h <;> simp [h]
      simpa using pow_le_pow_left₀ (abs_nonneg _) h1 (n + 2)
    have h2 := (h.hasFDerivAt (by omega)).hasDerivAt
    simpa using h2
  · have h : (fun s : ℝ => max s 0 ^ (n + 2)) =ᶠ[𝓝 t] fun s => s ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [max_eq_left (le_of_lt hs)]
    simpa [max_eq_left ht.le] using (hasDerivAt_pow (n + 2) t).congr_of_eventuallyEq h

theorem contDiff_posPow (n : ℕ) : ContDiff ℝ n fun s : ℝ => max s 0 ^ (n + 1) := by
  induction n with
  | zero => exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    have hd : deriv (fun s : ℝ => max s 0 ^ (n + 1 + 1)) =
        fun t => ((n + 2 : ℕ) : ℝ) * max t 0 ^ (n + 1) :=
      funext fun t => (hasDerivAt_posPow n t).deriv
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (hasDerivAt_posPow n t).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [hd]
      exact contDiff_const.mul ih

/-! ## The Euclidean square of the norm on `Pos N` and the test functions -/

/-- The square of the Euclidean norm on `(ℝ³)^N`. -/
noncomputable def sq (v : Pos N) : ℝ := ∑ j, ‖v j‖ ^ 2

/-- The Euclidean scalar product on `(ℝ³)^N`. -/
noncomputable def ip (u v : Pos N) : ℝ := ∑ j, inner ℝ (u j) (v j)

/-- The test function `β_r(z) = (r² - |z - x|²)₊⁴` centred at `x`. -/
noncomputable def beta (x : Pos N) (r : ℝ) (z : Pos N) : ℝ := max (r ^ 2 - sq (z - x)) 0 ^ 4

theorem sq_nonneg' (v : Pos N) : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => by positivity

theorem contDiff_sq {n : WithTop ℕ∞} : ContDiff ℝ n (sq : Pos N → ℝ) := by
  unfold sq
  exact ContDiff.sum fun j _ => ContDiff.norm_sq ℝ (by fun_prop)

theorem norm_le_of_sq_le {v : Pos N} {r : ℝ} (hr : 0 ≤ r) (h : sq v ≤ r ^ 2) : ‖v‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun j => ?_
  refine (sq_le_sq₀ (norm_nonneg _) hr).1 ?_
  exact (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ j)).trans h

theorem sq_le (v : Pos N) : sq v ≤ N * ‖v‖ ^ 2 := by
  have : ∀ j ∈ Finset.univ, ‖v j‖ ^ 2 ≤ ‖v‖ ^ 2 := fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
  simpa [sq] using Finset.sum_le_sum this

theorem sq_add_smul (u v : Pos N) (t : ℝ) :
    sq (u + t • v) = sq u + 2 * t * ip u v + t ^ 2 * sq v := by
  simp only [sq, ip, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply, Pi.smul_apply, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

theorem hasDerivAt_sq_line (u v : Pos N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => sq (u + t • v)) (2 * ip u v + 2 * t * sq v) t := by
  simp only [sq_add_smul]
  have h1 := ((hasDerivAt_id t).const_mul 2).mul_const (ip u v)
  have h2 := ((hasDerivAt_id t).pow 2).mul_const (sq v)
  have h := ((h1.const_add (sq u)).add h2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp
  · simp [id]

theorem contDiff_beta (x : Pos N) (r : ℝ) : ContDiff ℝ 2 (beta x r) := by
  have h := (contDiff_posPow 3).of_le (m := 2) (by norm_cast)
  exact h.comp (contDiff_const.sub (contDiff_sq.comp (contDiff_id.sub contDiff_const)))

theorem ip_add_smul (u v : Pos N) (t : ℝ) : ip (u + t • v) v = ip u v + t * sq v := by
  simp only [sq, ip, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

theorem fderiv_beta (x : Pos N) (r : ℝ) (z v : Pos N) :
    fderiv ℝ (beta x r) z v = -8 * max (r ^ 2 - sq (z - x)) 0 ^ 3 * ip (z - x) v := by
  have hd : DifferentiableAt ℝ (beta x r) z := (contDiff_beta x r).differentiable (by simp) z
  rw [← hd.lineDeriv_eq_fderiv]
  have h0 : ∀ t : ℝ, z + t • v - x = (z - x) + t • v := fun t => by abel
  have h1 : HasDerivAt (fun t : ℝ => r ^ 2 - sq ((z - x) + t • v)) (-(2 * ip (z - x) v)) 0 := by
    simpa using (hasDerivAt_sq_line (z - x) v 0).const_sub (r ^ 2)
  have h2 := (hasDerivAt_posPow 2 (r ^ 2 - sq ((z - x) + (0 : ℝ) • v))).comp (0 : ℝ) h1
  have h3 : HasLineDerivAt ℝ (beta x r)
      (-8 * max (r ^ 2 - sq (z - x)) 0 ^ 3 * ip (z - x) v) z v := by
    unfold HasLineDerivAt
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [zero_smul, add_zero]; push_cast; ring
    · simp only [beta, h0, Function.comp]
  exact h3.lineDeriv

theorem fderiv2_beta (x : Pos N) (r : ℝ) (z v : Pos N) :
    iteratedFDeriv ℝ 2 (beta x r) z (fun _ => v) =
      48 * max (r ^ 2 - sq (z - x)) 0 ^ 2 * ip (z - x) v ^ 2
        - 8 * max (r ^ 2 - sq (z - x)) 0 ^ 3 * sq v := by
  rw [iteratedFDeriv_two_apply]
  have hc : ContDiff ℝ 1 (fderiv ℝ (beta x r)) :=
    (contDiff_beta x r).fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ (beta x r)) z := hc.differentiable (by simp) z
  have hd' : DifferentiableAt ℝ (fun y => fderiv ℝ (beta x r) y v) z :=
    hd.clm_apply (differentiableAt_const v)
  have e : fderiv ℝ (fderiv ℝ (beta x r)) z v v =
      fderiv ℝ (fun y => fderiv ℝ (beta x r) y v) z v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [e, ← hd'.lineDeriv_eq_fderiv]
  have h0 : ∀ t : ℝ, z + t • v - x = (z - x) + t • v := fun t => by abel
  have h1 : HasDerivAt (fun t : ℝ => r ^ 2 - sq ((z - x) + t • v)) (-(2 * ip (z - x) v)) 0 := by
    simpa using (hasDerivAt_sq_line (z - x) v 0).const_sub (r ^ 2)
  have h2 := (hasDerivAt_posPow 1 (r ^ 2 - sq ((z - x) + (0 : ℝ) • v))).comp (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => ip (z - x) v + t * sq v) (sq v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (sq v)).const_add (ip (z - x) v)
  have h5 := (h2.const_mul (-8)).mul h4
  have h3 : HasLineDerivAt ℝ (fun y => fderiv ℝ (beta x r) y v)
      (48 * max (r ^ 2 - sq (z - x)) 0 ^ 2 * ip (z - x) v ^ 2
        - 8 * max (r ^ 2 - sq (z - x)) 0 ^ 3 * sq v) z v := by
    unfold HasLineDerivAt
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [zero_smul, add_zero, Function.comp]; push_cast; ring
    · simp only [fderiv_beta, h0, ip_add_smul, Function.comp, Pi.mul_apply]
  exact h3.lineDeriv

/-- `Δβ_r = 48 s² (r² - s²)₊² - 8 D (r² - s²)₊³` with `s = |z - x|` and `D = 3N`. -/
theorem lapR_beta (x : Pos N) (r : ℝ) (z : Pos N) :
    lapR (beta x r) z = 48 * sq (z - x) * max (r ^ 2 - sq (z - x)) 0 ^ 2
      - 8 * (3 * N) * max (r ^ 2 - sq (z - x)) 0 ^ 3 := by
  unfold lapR
  simp only [fderiv2_beta]
  have h1 : ∀ (j : Fin N) (a : Fin 3),
      sq (Pi.single j (EuclideanSpace.single a (1 : ℝ)) : Pos N) = 1 := by
    intro j a
    unfold sq
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have h2 : ∀ (u : Pos N) (j : Fin N) (a : Fin 3),
      ip u (Pi.single j (EuclideanSpace.single a (1 : ℝ)) : Pos N) = u j a := by
    intro u j a
    unfold ip
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.inner_single_right]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h3 : ∑ j, ∑ a, (z - x) j a ^ 2 = sq (z - x) := by
    unfold sq
    exact Finset.sum_congr rfl fun j _ => (EuclideanSpace.real_norm_sq_eq _).symm
  rw [h3]
  simp
  ring

theorem lapR_beta_eq_zero {x : Pos N} {r : ℝ} {z : Pos N} (h : r ^ 2 ≤ sq (z - x)) :
    lapR (beta x r) z = 0 := by
  rw [lapR_beta, max_eq_right (sub_nonpos.2 h)]
  simp

theorem abs_lapR_beta_le (x : Pos N) {r b : ℝ} (hr : 0 ≤ r) (hb : r ≤ b) (z : Pos N) :
    |lapR (beta x r) z| ≤ 8 * (6 + 3 * N) * b ^ 6 := by
  have hb0 : 0 ≤ b := hr.trans hb
  rcases le_total (r ^ 2) (sq (z - x)) with h | h
  · rw [lapR_beta_eq_zero h, abs_zero]; positivity
  · have hs := sq_nonneg' (z - x)
    have hrb : r ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hr hb 2
    rw [lapR_beta, max_eq_left (sub_nonneg.2 h)]
    have h1 : 0 ≤ r ^ 2 - sq (z - x) := sub_nonneg.2 h
    have h2 : r ^ 2 - sq (z - x) ≤ b ^ 2 := by linarith
    have h3 : (r ^ 2 - sq (z - x)) ^ 2 ≤ (b ^ 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
    have h4 : (r ^ 2 - sq (z - x)) ^ 3 ≤ (b ^ 2) ^ 3 := pow_le_pow_left₀ h1 h2 3
    have h5 : sq (z - x) * (r ^ 2 - sq (z - x)) ^ 2 ≤ b ^ 2 * (b ^ 2) ^ 2 :=
      mul_le_mul (h.trans hrb) h3 (by positivity) (by positivity)
    have h6 : (N : ℝ) * (r ^ 2 - sq (z - x)) ^ 3 ≤ N * (b ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg N)
    have h7 : 0 ≤ sq (z - x) * (r ^ 2 - sq (z - x)) ^ 2 := by positivity
    have h8 : 0 ≤ (N : ℝ) * (r ^ 2 - sq (z - x)) ^ 3 := by positivity
    have h9 : 0 ≤ (N : ℝ) * (b ^ 2) ^ 3 := by positivity
    have h10 : 0 ≤ (b ^ 2) ^ 3 := by positivity
    rw [abs_le]
    constructor <;> nlinarith

/-! ## The kernel and its derivative in the radius -/

/-- The kernel `r^{-(D+6)} (r² - |z - x|²)₊³`, `D = 3N`. -/
noncomputable def ker (x : Pos N) (r : ℝ) (z : Pos N) : ℝ :=
  (r ^ (3 * N + 6))⁻¹ * max (r ^ 2 - sq (z - x)) 0 ^ 3

theorem ker_nonneg (x : Pos N) {r : ℝ} (hr : 0 ≤ r) (z : Pos N) : 0 ≤ ker x r z := by
  unfold ker
  have : 0 ≤ max (r ^ 2 - sq (z - x)) 0 := le_max_right _ _
  positivity

theorem ker_eq_zero {x : Pos N} {r : ℝ} {z : Pos N} (h : r ^ 2 ≤ sq (z - x)) : ker x r z = 0 := by
  rw [ker, max_eq_right (sub_nonpos.2 h)]
  simp

theorem ker_pos {x : Pos N} {r : ℝ} {z : Pos N} (hr : 0 < r) (h : sq (z - x) < r ^ 2) :
    0 < ker x r z := by
  rw [ker, max_eq_left (sub_nonneg.2 h.le)]
  have := sub_pos.2 h
  positivity

theorem ker_le (x : Pos N) {r : ℝ} (hr : 0 < r) (z : Pos N) : ker x r z ≤ (r ^ (3 * N))⁻¹ := by
  have h1 : max (r ^ 2 - sq (z - x)) 0 ≤ r ^ 2 :=
    max_le (by linarith [sq_nonneg' (z - x)]) (by positivity)
  have h2 : max (r ^ 2 - sq (z - x)) 0 ^ 3 ≤ (r ^ 2) ^ 3 :=
    pow_le_pow_left₀ (le_max_right _ _) h1 3
  calc ker x r z ≤ (r ^ (3 * N + 6))⁻¹ * (r ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (r ^ (3 * N))⁻¹ := by rw [pow_add]; field_simp

theorem continuous_sq : Continuous (sq : Pos N → ℝ) := (contDiff_sq (n := 0)).continuous

theorem continuous_ker (x : Pos N) (r : ℝ) : Continuous (ker x r) := by
  unfold ker
  have := (continuous_sq (N := N)).comp (continuous_id.sub (continuous_const (y := x)))
  simp only [Function.comp_def] at this
  fun_prop

theorem continuous_lapR_beta (x : Pos N) (r : ℝ) : Continuous (lapR (beta x r)) := by
  have h : lapR (beta x r) = fun z => 48 * sq (z - x) * max (r ^ 2 - sq (z - x)) 0 ^ 2
      - 8 * (3 * N) * max (r ^ 2 - sq (z - x)) 0 ^ 3 := funext fun z => lapR_beta x r z
  rw [h]
  have := (continuous_sq (N := N)).comp (continuous_id.sub (continuous_const (y := x)))
  simp only [Function.comp_def] at this
  fun_prop

/-- The kernel identity
`∂_r [r^{-(D+6)} (r² - s²)₊³] = (1/8) r^{-(D+7)} Δβ_r`. -/
theorem hasDerivAt_ker (x z : Pos N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => ker x r z) ((r ^ (3 * N + 7))⁻¹ / 8 * lapR (beta x r) z) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 - sq (z - x)) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (sq (z - x))
  have h2 := (hasDerivAt_posPow 1 (r ^ 2 - sq (z - x))).comp r h1
  have h3 := (hasDerivAt_pow (3 * N + 6) r).inv (pow_ne_zero _ hr.ne')
  have h4 := h3.mul h2
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · rw [lapR_beta]
    have e : 3 * N + 6 - 1 = 3 * N + 5 := by omega
    simp only [Function.comp, Pi.inv_apply, e]
    have hp : r ^ (3 * N) ≠ 0 := pow_ne_zero _ hr.ne'
    have hs : max (r ^ 2 - sq (z - x)) 0 ^ 3 =
        (r ^ 2 - sq (z - x)) * max (r ^ 2 - sq (z - x)) 0 ^ 2 := by
      rcases le_total (r ^ 2 - sq (z - x)) 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h]; ring
    rw [hs]
    push_cast
    simp only [pow_add]
    field_simp
    ring
  · simp [ker, Function.comp]

/-! ## Monotonicity of the weighted averages -/

section Average

variable {f : Pos N → ℝ} {x : Pos N} {R M : ℝ}

/-- The weighted average `A(r) = ∫ f(z) r^{-(D+6)} (r² - |z - x|²)₊³ dz`, for `r ≤ R`. -/
noncomputable def avg (f : Pos N → ℝ) (x : Pos N) (R r : ℝ) : ℝ :=
  ∫ z in closedBall x R, f z * ker x r z

theorem lt_sq_of_notMem {r : ℝ} (hr : 0 ≤ r) {z : Pos N} (hz : z ∉ closedBall x r) :
    r ^ 2 ≤ sq (z - x) := by
  by_contra h
  exact hz (mem_closedBall_iff_norm.2 (norm_le_of_sq_le hr (not_le.1 h).le))

theorem integrableOn_mul_ker (hf : IntegrableOn f (closedBall x R)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z => f z * ker x r z) (closedBall x R) := by
  refine Integrable.mul_bdd (c := (r ^ (3 * N))⁻¹) hf
    (continuous_ker x r).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (ker_nonneg x hr.le z)]
  exact ker_le x hr z

theorem hasDerivAt_avg (hf : IntegrableOn f (closedBall x R)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avg f x R)
      ((r ^ (3 * N + 7))⁻¹ / 8 * ∫ z in closedBall x R, f z * lapR (beta x r) z) r := by
  have hs : Set.Icc (r / 2) (2 * r) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  set C : ℝ := ((r / 2) ^ (3 * N + 7))⁻¹ / 8 * (8 * (6 + 3 * N) * (2 * r) ^ 6) with hC
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (closedBall x R)) (F := fun r z => f z * ker x r z)
    (F' := fun r z => f z * ((r ^ (3 * N + 7))⁻¹ / 8 * lapR (beta x r) z))
    (bound := fun z => ‖f z‖ * C) hs
    (Eventually.of_forall fun t =>
      hf.aestronglyMeasurable.mul (continuous_ker x t).aestronglyMeasurable)
    (integrableOn_mul_ker hf hr)
    (hf.aestronglyMeasurable.mul
      (continuous_const.mul (continuous_lapR_beta x r)).aestronglyMeasurable)
    (Eventually.of_forall fun z t ht => ?_) (hf.norm.mul_const C)
    (Eventually.of_forall fun z t ht => ?_)
  · refine h.2.congr_deriv ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  · have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht.1
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hC]
    refine mul_le_mul ?_ (abs_lapR_beta_le x ht0.le ht.2 z) (abs_nonneg _) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ht.1 _)
  · have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht.1
    exact (hasDerivAt_ker x z ht0).const_mul (f z)

/-- `A(r) exp(-M r²/16)` is nonincreasing on `(0, R)`. -/
theorem antitoneOn_avg (hf : IntegrableOn f (closedBall x R)) (h0 : ∀ z, 0 ≤ f z) (hM : 0 ≤ M)
    (h : ∀ r, 0 < r → r < R →
      ∫ z, f z * lapR (beta x r) z ≤ M * ∫ z, f z * beta x r z) :
    AntitoneOn (fun r => avg f x R r * Real.exp (-(M * r ^ 2 / 16))) (Set.Ioo 0 R) := by
  have hd : ∀ r ∈ Set.Ioo 0 R, HasDerivAt (fun r => avg f x R r * Real.exp (-(M * r ^ 2 / 16)))
      (((r ^ (3 * N + 7))⁻¹ / 8 * ∫ z in closedBall x R, f z * lapR (beta x r) z)
        * Real.exp (-(M * r ^ 2 / 16))
        + avg f x R r * (Real.exp (-(M * r ^ 2 / 16)) * (-(M * r / 8)))) r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => -(M * r ^ 2 / 16)) (-(M * r / 8)) r := by
      refine ((((hasDerivAt_pow 2 r).const_mul M).div_const 16).neg).congr_deriv ?_
      norm_num
      ring
    exact (hasDerivAt_avg hf hr.1).mul h1.exp
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 R)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    fun r hr => ?_
  have hr := interior_subset hr
  rw [(hd r hr).deriv]
  have e1 : ∫ z in closedBall x R, f z * lapR (beta x r) z = ∫ z, f z * lapR (beta x r) z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [lapR_beta_eq_zero (lt_sq_of_notMem hr.1.le
      fun hz' => hz (closedBall_subset_closedBall hr.2.le hz')), mul_zero]
  have e2 : ∫ z, f z * beta x r z = ∫ z in closedBall x R, f z * beta x r z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [beta, max_eq_right (sub_nonpos.2 (lt_sq_of_notMem hr.1.le
      fun hz' => hz (closedBall_subset_closedBall hr.2.le hz')))]
    simp
  have hb : ∀ z, beta x r z ≤ r ^ 2 * r ^ (3 * N + 6) * ker x r z := fun z => by
    have h1 : max (r ^ 2 - sq (z - x)) 0 ≤ r ^ 2 :=
      max_le (by linarith [sq_nonneg' (z - x)]) (by positivity)
    have h2 : (0 : ℝ) ≤ max (r ^ 2 - sq (z - x)) 0 ^ 3 := pow_nonneg (le_max_right _ _) 3
    have h3 : r ^ (3 * N + 6) ≠ 0 := pow_ne_zero _ hr.1.ne'
    calc beta x r z = max (r ^ 2 - sq (z - x)) 0 * max (r ^ 2 - sq (z - x)) 0 ^ 3 := by
          rw [beta]; ring
      _ ≤ r ^ 2 * max (r ^ 2 - sq (z - x)) 0 ^ 3 := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by rw [ker]; field_simp
  have e3 : ∫ z in closedBall x R, f z * beta x r z ≤ r ^ 2 * r ^ (3 * N + 6) * avg f x R r := by
    rw [avg, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
      ((integrableOn_mul_ker hf hr.1).const_mul _) (Eventually.of_forall fun z => ?_)
    · exact mul_nonneg (h0 z) (pow_nonneg (le_max_right _ _) 4)
    · have := mul_le_mul_of_nonneg_left (hb z) (h0 z)
      simp only
      linarith
  have e4 : ∫ z in closedBall x R, f z * lapR (beta x r) z
      ≤ M * (r ^ 2 * r ^ (3 * N + 6) * avg f x R r) := by
    rw [e1]
    refine (h r hr.1 hr.2).trans ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_left e3 hM
  have hp : 0 < r ^ (3 * N + 7) := pow_pos hr.1 _
  have e5 : (r ^ (3 * N + 7))⁻¹ / 8 * ∫ z in closedBall x R, f z * lapR (beta x r) z
      ≤ M * r / 8 * avg f x R r := by
    calc _ ≤ (r ^ (3 * N + 7))⁻¹ / 8 * (M * (r ^ 2 * r ^ (3 * N + 6) * avg f x R r)) :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by
        have h3 : r ≠ 0 := hr.1.ne'
        have h4 : r ^ (3 * N + 7) = r ^ (3 * N + 6) * r := pow_succ r (3 * N + 6)
        rw [h4]
        field_simp
  have hexp := Real.exp_pos (-(M * r ^ 2 / 16))
  nlinarith [mul_le_mul_of_nonneg_right e5 hexp.le]

theorem avg_nonneg (h0 : ∀ z, 0 ≤ f z) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ avg f x R r :=
  integral_nonneg fun z => mul_nonneg (h0 z) (ker_nonneg x hr z)

/-- The weighted average is at most a constant times the average over the sup-norm ball. -/
theorem avg_le (hf : IntegrableOn f (closedBall x R)) (h0 : ∀ z, 0 ≤ f z) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) : avg f x R r ≤
      volume.real (closedBall (0 : Pos N) 1) * ⨍ z in closedBall x r, f z := by
  have hsub : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall hrR
  have e1 : avg f x R r = ∫ z in closedBall x r, f z * ker x r z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall hsub
      fun z hz => ?_
    rw [ker_eq_zero (lt_sq_of_notMem hr.le hz.2), mul_zero]
  have e2 : ∫ z in closedBall x r, f z * ker x r z
      ≤ (r ^ (3 * N))⁻¹ * ∫ z in closedBall x r, f z := by
    rw [← integral_const_mul]
    refine integral_mono ((integrableOn_mul_ker hf hr).mono_set hsub)
      ((hf.mono_set hsub).const_mul _) fun z => ?_
    have := mul_le_mul_of_nonneg_left (ker_le x hr z) (h0 z)
    simp only
    linarith
  have hfr : Module.finrank ℝ (Pos N) = 3 * N := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  have hV : volume.real (closedBall (0 : Pos N) 1) ≠ 0 :=
    (measureReal_ne_zero_iff measure_closedBall_lt_top.ne).2
      (measure_closedBall_pos volume _ one_pos).ne'
  rw [e1, setAverage_eq, Measure.addHaar_real_closedBall' volume x hr.le, hfr, smul_eq_mul]
  refine e2.trans (le_of_eq ?_)
  have hp : r ^ (3 * N) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp

/-- If the averages of `f` over the balls at `x` tend to zero, then `f` vanishes near `x`. -/
theorem ae_zero_of_average (hf : IntegrableOn f (closedBall x R)) (h0 : ∀ z, 0 ≤ f z) (hM : 0 ≤ M)
    (h : ∀ r, 0 < r → r < R →
      ∫ z, f z * lapR (beta x r) z ≤ M * ∫ z, f z * beta x r z)
    (hlim : Tendsto (fun r => ⨍ z in closedBall x r, f z) (𝓝[>] 0) (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ᵐ z ∂volume, sq (z - x) < r ^ 2 → f z = 0 := by
  have hA : avg f x R r = 0 := by
    refine le_antisymm ?_ (avg_nonneg h0 hr.le)
    have hexp := Real.exp_pos (-(M * r ^ 2 / 16))
    have hle : avg f x R r * Real.exp (-(M * r ^ 2 / 16)) ≤ 0 := by
      have hlim' := hlim.const_mul (volume.real (closedBall (0 : Pos N) 1))
      rw [mul_zero] at hlim'
      refine ge_of_tendsto hlim' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      have h1 := antitoneOn_avg hf h0 hM h ⟨ht.1, ht.2.trans hrR⟩ ⟨hr, hrR⟩ ht.2.le
      have h2 : avg f x R t * Real.exp (-(M * t ^ 2 / 16)) ≤ avg f x R t :=
        mul_le_of_le_one_right (avg_nonneg h0 ht.1.le)
          (Real.exp_le_one_iff.2 (by have := ht.1; simp only [neg_nonpos]; positivity))
      exact h1.trans (h2.trans (avg_le hf h0 ht.1 (ht.2.trans hrR).le))
    exact nonpos_of_mul_nonpos_left hle hexp
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => mul_nonneg (h0 z) (ker_nonneg x hr.le z))
    (integrableOn_mul_ker hf hr)).1 hA
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_closedBall] at h1
  filter_upwards [h1] with z hz hs
  have h2 : z ∈ closedBall x R := mem_closedBall_iff_norm.2
    ((norm_le_of_sq_le hr.le hs.le).trans hrR.le)
  have h3 := hz h2
  exact (mul_eq_zero.1 h3).resolve_right (ker_pos hr hs).ne'

end Average

/-! ## Local and global alternative -/

/-- Near every point of `U` the function vanishes a.e. or is positive a.e. -/
theorem local_alternative {U : Set (Pos N)} {f : Pos N → ℝ} (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U volume) (h0 : ∀ x, 0 ≤ f x) {x₀ : Pos N} (hx₀ : x₀ ∈ U)
    (h : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ β : Pos N → ℝ, ContDiff ℝ 2 β →
      tsupport β ⊆ ball x₀ r → (∀ z, 0 ≤ β z) →
      ∫ z, f z * lapR β z ≤ M * ∫ z, f z * β z) :
    ∃ δ : ℝ, 0 < δ ∧ ((∀ᵐ z ∂volume, z ∈ ball x₀ δ → f z = 0) ∨
      ∀ᵐ z ∂volume, z ∈ ball x₀ δ → 0 < f z) := by
  obtain ⟨ρ, hρ, M, h⟩ := h
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  have hfi : IntegrableOn f (closedBall x₀ ε) :=
    hf.integrableOn_compact_subset hεU (isCompact_closedBall x₀ ε)
  set g : Pos N → ℝ := (closedBall x₀ ε).indicator f with hg
  have hgi : LocallyIntegrable g volume :=
    ((integrable_indicator_iff measurableSet_closedBall).2 hfi).locallyIntegrable
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hgi 1
  set R : ℝ := min (ρ / 2) (ε / 2) with hR
  have hR0 : 0 < R := lt_min (by positivity) (by positivity)
  have hRρ : 2 * R ≤ ρ := by linarith [min_le_left (ρ / 2) (ε / 2)]
  have hRε : 2 * R ≤ ε := by linarith [min_le_right (ρ / 2) (ε / 2)]
  have hN : (0 : ℝ) < N + 1 := by positivity
  set δ : ℝ := R / (4 * (N + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδR : δ ≤ R := by
    refine div_le_self hR0.le ?_
    linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨δ, hδ0, ?_⟩
  by_cases hpos : ∀ᵐ z ∂volume, z ∈ ball x₀ δ → 0 < f z
  · exact Or.inr hpos
  left
  obtain ⟨x, hx, hxl⟩ := ((not_eventually.1 hpos).and_eventually hleb).exists
  rw [Classical.not_imp] at hx
  obtain ⟨hxδ, hfx⟩ := hx
  have hfx0 : f x = 0 := le_antisymm (not_lt.1 hfx) (h0 x)
  have hxR : dist x x₀ < R := (mem_ball.1 hxδ).trans_le hδR
  have hsubε : closedBall x R ⊆ closedBall x₀ ε :=
    closedBall_subset_closedBall' (by linarith)
  have hsubρ : closedBall x R ⊆ ball x₀ ρ := closedBall_subset_ball' (by linarith)
  have hlim : Tendsto (fun r => ⨍ z in closedBall x r, f z) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hxl (l := 𝓝[>] (0 : ℝ)) (fun _ => x) (fun r => r) tendsto_id
      (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [one_mul]
        exact mem_closedBall_self (le_of_lt hr))
    have h2 : g x = 0 := by
      rw [hg, Set.indicator_of_mem (hsubε (mem_closedBall_self hR0.le)), hfx0]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR0] with r hr
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
    exact Set.indicator_of_mem (hsubε (closedBall_subset_closedBall hr.2.le hz)) f
  have hineq : ∀ r, 0 < r → r < R →
      ∫ z, f z * lapR (beta x r) z ≤ |M| * ∫ z, f z * beta x r z := by
    intro r hr hrR
    have hβ0 : ∀ z, 0 ≤ beta x r z := fun z => pow_nonneg (le_max_right _ _) 4
    have hsupp : tsupport (beta x r) ⊆ closedBall x r := by
      refine closure_minimal (fun z hz => ?_) isClosed_closedBall
      by_contra hz'
      refine hz ?_
      rw [beta, max_eq_right (sub_nonpos.2 (lt_sq_of_notMem hr.le hz'))]
      simp
    refine (h _ (contDiff_beta x r)
      ((hsupp.trans (closedBall_subset_closedBall hrR.le)).trans hsubρ) hβ0).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self M)
      (integral_nonneg fun z => mul_nonneg (h0 z) (hβ0 z))
  have hz := ae_zero_of_average (hfi.mono_set hsubε) h0 (abs_nonneg M) hineq hlim
    (r := R / 2) (by linarith) (by linarith)
  filter_upwards [hz] with z hz hzδ
  refine hz ?_
  have hzx : ‖z - x‖ < 2 * δ := by
    rw [← dist_eq_norm]
    have h1 := dist_triangle_right z x x₀
    have h2 := mem_ball.1 hzδ
    have h3 := mem_ball.1 hxδ
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N : ℝ) * ‖z - x‖ ^ 2 ≤ (N + 1) ^ 2 * ‖z - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : (N + 1) * ‖z - x‖ < R / 2 := by
    have h3 := mul_lt_mul_of_pos_left hzx hN
    have h4 : ((N : ℝ) + 1) * (2 * δ) = R / 2 := by rw [hδ]; field_simp; ring
    linarith
  have h3 : ((N + 1) * ‖z - x‖) ^ 2 < (R / 2) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
  calc sq (z - x) ≤ N * ‖z - x‖ ^ 2 := sq_le _
    _ ≤ (N + 1) ^ 2 * ‖z - x‖ ^ 2 := h1
    _ < (R / 2) ^ 2 := by rw [← mul_pow]; exact h3

/-- The points near which `P` holds a.e. -/
def nearAE (P : Pos N → Prop) : Set (Pos N) :=
  {x | ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂volume, z ∈ ball x δ → P z}

theorem isOpen_nearAE (P : Pos N → Prop) : IsOpen (nearAE P) := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  obtain ⟨δ, hδ, h⟩ := hx
  refine ⟨δ, hδ, fun y hy => ⟨δ - dist y x, sub_pos.2 (mem_ball.1 hy), ?_⟩⟩
  filter_upwards [h] with z hz hzy
  exact hz (ball_subset_ball' (by linarith) hzy)

theorem ae_restrict_of_subset_nearAE {P : Pos N → Prop} {U : Set (Pos N)} (hU : MeasurableSet U)
    (h : U ⊆ nearAE P) : ∀ᵐ z ∂volume.restrict U, P z := by
  rw [ae_restrict_iff' hU, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hx' : x ∈ U := by
    by_contra hxU
    exact hx fun hxU' => absurd hxU' hxU
  obtain ⟨δ, hδ, h⟩ := h hx'
  refine ⟨ball x δ ∩ {z | ¬(z ∈ U → P z)},
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin, ?_⟩
  refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
  exact fun hzP => hz.2 fun _ => hzP hz.1

end F4

open F4 in
/-- **F4, strong positivity.**  Let `U ⊂ (ℝ³)^N` be open and connected and `f ≥ 0` locally
integrable on `U`, with `Δf ≤ M f` locally in the weak sense (`M` may depend on the place).  Then
`f = 0` a.e. on `U` or `f > 0` a.e. on `U`. -/
theorem F4_StrongPositivity_holds : F4_StrongPositivity := by
  intro N U f hU hUc hf h0 h
  have hcov : U ⊆ nearAE (fun z => f z = 0) ∪ nearAE (fun z => 0 < f z) := by
    intro x hx
    obtain ⟨δ, hδ, h1 | h1⟩ := local_alternative hU hf h0 hx (h x hx)
    · exact Or.inl ⟨δ, hδ, h1⟩
    · exact Or.inr ⟨δ, hδ, h1⟩
  have hdis : Disjoint (nearAE fun z => f z = 0) (nearAE fun z => 0 < f z) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨δ, hδ, h1⟩ := hx
    obtain ⟨δ', hδ', h2⟩ := hx'
    have h3 : ∀ᵐ z ∂volume, z ∉ ball x (min δ δ') := by
      filter_upwards [h1, h2] with z h1 h2 hz
      have h4 := h2 (ball_subset_ball (min_le_right _ _) hz)
      rw [h1 (ball_subset_ball (min_le_left _ _) hz)] at h4
      exact lt_irrefl _ h4
    have h5 : volume (ball x (min δ δ')) = 0 := measure_eq_zero_iff_ae_notMem.2 h3
    exact (measure_ball_pos volume x (lt_min hδ hδ')).ne' h5
  exact (hUc.isPreconnected.subset_or_subset (isOpen_nearAE _) (isOpen_nearAE _) hdis hcov).imp
    (ae_restrict_of_subset_nearAE hU.measurableSet) (ae_restrict_of_subset_nearAE hU.measurableSet)

end D69N
