module

public import NextOrder.Statement
public import NextOrder.Locality.Symbol
public import NextOrder.Sphere.Main

/-!
# The densities `ρ_R` of Section 3.3: smooth, positive, with Gaussian decay

`ρ_R(x) = ρ_∞(x) exp(-g(|x|²/R²))`, `g(s) = s e^{-1/(s-1)}` for `s > 1`, `g(s) = 0` for `s ≤ 1`.
The logarithmic derivative of `ρ_R` is `-2x (d/(1+|x|²) + g'(|x|²/R²)/R²)`, and all derivatives of
`g'` are bounded.  This gives `|D^n ρ_R| ≤ C (1+|x|)^n ρ_R` (`cutDensityDecay`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology Polynomial
open scoped ContDiff

namespace NextOrder.Loc

variable {d : ℕ}

/-! ## The function `g` -/

theorem cutExponent_eq (s : ℝ) : cutExponent s = s * expNegInvGlue (s - 1) := by
  by_cases h : s ≤ 1
  · simp [cutExponent, expNegInvGlue, h]
  · rw [cutExponent, expNegInvGlue, ite_eq_right h, ite_eq_right (by linarith), neg_div, one_div]

theorem cutExponent_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cutExponent s := by
  rw [cutExponent_eq]; exact mul_nonneg hs (expNegInvGlue.nonneg _)

theorem expNegInvGlue_le_one (t : ℝ) : expNegInvGlue t ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

theorem cutExponent_le {s : ℝ} (hs : 0 ≤ s) : cutExponent s ≤ s := by
  rw [cutExponent_eq]; exact mul_le_of_le_one_right hs (expNegInvGlue_le_one _)

theorem sub_two_le_cutExponent {s : ℝ} (hs : 0 ≤ s) : s - 2 ≤ cutExponent s := by
  rcases le_or_gt s 2 with h | h
  · exact (sub_nonpos.2 h).trans (cutExponent_nonneg hs)
  · rw [cutExponent, ite_eq_right (by linarith)]
    have h1 : 0 < s - 1 := by linarith
    have h2 := Real.add_one_le_exp (-1 / (s - 1))
    have h3 : s * (-1 / (s - 1) + 1) = s - 1 - 1 / (s - 1) := by field_simp; ring
    have h4 : 1 / (s - 1) ≤ 1 := by rw [div_le_one h1]; linarith
    nlinarith

/-- The polynomials `p_k` with `g^{(k+1)}(s) = p_k(1/(s-1)) e^{-1/(s-1)}` for `s > 1`. -/
def cutPoly : ℕ → ℝ[X]
  | 0 => 1 + X + X ^ 2
  | k + 1 => X ^ 2 * (cutPoly k - derivative (cutPoly k))

/-- The derivative of order `k + 1` of `g`. -/
def cutDeriv (k : ℕ) (s : ℝ) : ℝ := (cutPoly k).eval (s - 1)⁻¹ * expNegInvGlue (s - 1)

theorem hasDerivAt_cutExponent (s : ℝ) : HasDerivAt cutExponent (cutDeriv 0 s) s := by
  have h1 := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (s - 1)).comp_sub_const s 1
  have h2 := (hasDerivAt_id s).mul h1
  have e : cutExponent = fun s => id s * ((1 : ℝ[X]).eval (s - 1)⁻¹ * expNegInvGlue (s - 1)) := by
    funext s; rw [cutExponent_eq]; simp
  rw [e]
  refine h2.congr_deriv ?_
  rcases eq_or_ne (s - 1) 0 with h | h
  · simp [cutDeriv, h]
  · have h3 : s * ((s - 1)⁻¹) ^ 2 = (s - 1)⁻¹ + ((s - 1)⁻¹) ^ 2 := by field_simp; ring
    simp only [cutDeriv, cutPoly, id, eval_add, eval_pow, eval_X, eval_one,
      derivative_one, sub_zero, mul_one, one_mul]
    linear_combination expNegInvGlue (s - 1) * h3

theorem hasDerivAt_cutDeriv (k : ℕ) (s : ℝ) : HasDerivAt (cutDeriv k) (cutDeriv (k + 1) s) s :=
  (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (cutPoly k) (s - 1)).comp_sub_const s 1

/-- `p(1/t) e^{-1/t}` is bounded. -/
theorem exists_bound_poly (p : ℝ[X]) : ∃ C : ℝ, ∀ t, |p.eval t⁻¹ * expNegInvGlue t| ≤ C := by
  have h1 : Continuous fun y : ℝ => p.eval y / Real.exp y :=
    p.continuous.div Real.continuous_exp fun y => (Real.exp_pos y).ne'
  obtain ⟨M, hM⟩ := eventually_atTop.1 (p.tendsto_div_exp_atTop.eventually (Metric.ball_mem_nhds 0
    one_pos))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    h1.continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  rcases le_or_gt t 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]; simp
  · have h2 : p.eval t⁻¹ * expNegInvGlue t = p.eval t⁻¹ / Real.exp t⁻¹ := by
      rw [expNegInvGlue, ite_eq_right (not_le.2 h), Real.exp_neg, div_eq_mul_inv]
    rw [h2]
    rcases le_total t⁻¹ M with h3 | h3
    · exact (hC _ ⟨(inv_pos.2 h).le, h3⟩).trans (le_max_left _ _)
    · have h4 := hM _ h3
      rw [dist_zero_right] at h4
      exact h4.le.trans (le_max_right _ _)

/-! ## The logarithmic derivative of `ρ_R` -/

theorem hasDerivAt_inv_one_add_pow {s : ℝ} (hs : 1 + s ≠ 0) (n : ℕ) :
    HasDerivAt (fun s : ℝ => ((1 + s)⁻¹) ^ n) (-(n * ((1 + s)⁻¹) ^ (n + 1))) s := by
  have h := (((hasDerivAt_id s).const_add 1).fun_inv hs).fun_pow n
  refine h.congr_deriv ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [id, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [div_eq_mul_inv, ← inv_pow]; ring

/-- The derivatives of `s ↦ d/ds log ((1+s)^{-d} exp(-g(s/R²)))`. -/
def logDerivs (d : ℕ) (R : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  -(d * ((-1) ^ k * k.factorial * ((1 + s)⁻¹) ^ (k + 1))) -
    ((R ^ 2)⁻¹) ^ (k + 1) * cutDeriv k (s / R ^ 2)

theorem boundedDerivs_logDerivs (d : ℕ) (R : ℝ) : BoundedDerivs (logDerivs d R) := by
  refine ⟨fun k s hs => ?_, fun k => ?_⟩
  · have h0 : 1 + s ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => ((1 + s)⁻¹) ^ (k + 1))
        (-((k + 1 : ℕ) * ((1 + s)⁻¹) ^ (k + 2))) s := hasDerivAt_inv_one_add_pow h0 (k + 1)
    have h3 : HasDerivAt (fun s : ℝ => cutDeriv k (s / R ^ 2))
        (cutDeriv (k + 1) (s / R ^ 2) * (R ^ 2)⁻¹) s := by
      have := (hasDerivAt_cutDeriv k (s / R ^ 2)).comp s ((hasDerivAt_id s).div_const (R ^ 2))
      simpa [Function.comp_def, one_div] using this
    refine (((h1.const_mul ((-1) ^ k * (k.factorial : ℝ))).const_mul (d : ℝ)).neg.sub
      (h3.const_mul (((R ^ 2)⁻¹) ^ (k + 1)))).congr_deriv ?_
    simp only [logDerivs, Nat.factorial_succ]
    push_cast
    ring
  · obtain ⟨C, hC⟩ := exists_bound_poly (cutPoly k)
    refine ⟨d * k.factorial + |((R ^ 2)⁻¹) ^ (k + 1)| * C, fun s hs => ?_⟩
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have h1 : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ (1 + s)⁻¹ := by positivity
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast, Nat.abs_cast, abs_of_nonneg (pow_nonneg h2 _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ h2 h1)) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

theorem L0_pos (d : ℕ) : 0 < L0 d := Sphere.L0_pos d

/-- `ρ_∞ = 2^d L₀ (1+|x|²)^{-d}` with an integer exponent. -/
theorem fishEye_eq (x : Pos d) : fishEye d x = 2 ^ d * L0 d * ((1 + ‖x‖ ^ 2)⁻¹) ^ d := by
  have h : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [fishEye, powerDensity, Real.rpow_neg h.le, Real.rpow_natCast, inv_pow]

theorem fishEye_pos (x : Pos d) : 0 < fishEye d x := by
  rw [fishEye_eq]; have := L0_pos d; positivity

theorem cutFishEye_pos (R : ℝ) (x : Pos d) : 0 < cutFishEye d R x :=
  mul_pos (fishEye_pos x) (Real.exp_pos _)

theorem contDiff_fishEye : ContDiff ℝ ∞ (fishEye d) := by
  have e : fishEye d = fun x : Pos d => 2 ^ d * L0 d * ((1 + ‖x‖ ^ 2)⁻¹) ^ d := funext fishEye_eq
  rw [e]
  exact contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x => by
    positivity).pow d)

theorem contDiff_cutFishEye (R : ℝ) : ContDiff ℝ ∞ (cutFishEye d R) := by
  have h1 : ContDiff ℝ ∞ cutExponent := by
    rw [show cutExponent = fun s => s * expNegInvGlue (s - 1) from funext cutExponent_eq]
    exact contDiff_id.mul ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const))
  exact contDiff_fishEye.mul (Real.contDiff_exp.comp
    (h1.comp ((contDiff_norm_sq ℝ).div_const _)).neg)

theorem cutFishEye_eq_fishEye {R : ℝ} (hR : 0 < R) {x : Pos d} (hx : ‖x‖ ≤ R) :
    cutFishEye d R x = fishEye d x := by
  have h : ‖x‖ ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  simp [cutFishEye, cutExponent, h]

/-- `Dρ_R = ρ_R (φ(|x|²) 2x)` with `φ = logDerivs d R 0`. -/
theorem fderiv_cutFishEye (R : ℝ) (x : Pos d) : fderiv ℝ (cutFishEye d R) x =
    cutFishEye d R x • (logDerivs d R 0 (‖x‖ ^ 2) • dSq d x) := by
  have hs : (0 : ℝ) ≤ ‖x‖ ^ 2 := sq_nonneg _
  set s := ‖x‖ ^ 2 with hsd
  have h0 : 1 + s ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => ((1 + s)⁻¹) ^ d) (-(d * (1 + s)⁻¹) * ((1 + s)⁻¹) ^ d) s := by
    refine (hasDerivAt_inv_one_add_pow h0 d).congr_deriv ?_
    rw [pow_succ]; ring
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (-cutExponent (s / R ^ 2)))
      (Real.exp (-cutExponent (s / R ^ 2)) * -(cutDeriv 0 (s / R ^ 2) * (R ^ 2)⁻¹)) s := by
    have := ((hasDerivAt_cutExponent (s / R ^ 2)).comp s
      ((hasDerivAt_id s).div_const (R ^ 2))).neg.exp
    simpa [Function.comp_def, one_div] using this
  have h4 := ((h1.const_mul (2 ^ d * L0 d)).mul h3).comp_hasFDerivAt x (hasFDerivAt_sq x)
  have h5 : cutFishEye d R = fun x : Pos d => 2 ^ d * L0 d * ((1 + ‖x‖ ^ 2)⁻¹) ^ d *
      Real.exp (-cutExponent (‖x‖ ^ 2 / R ^ 2)) := funext fun x => by
    rw [cutFishEye, fishEye_eq]
  rw [h5]
  refine h4.fderiv.trans ?_
  rw [smul_smul]
  congr 1
  simp only [← hsd, logDerivs, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add,
    pow_one]
  ring

/-- All derivatives of `ρ_R`. -/
theorem symAt_cutFishEye (R : ℝ) (n : ℕ) :
    SymAt n (cutFishEye d R) (cutFishEye d R) := by
  have hF := boundedDerivs_logDerivs d R
  refine symAt_of_logDeriv (contDiff_cutFishEye R) (fun x => (cutFishEye_pos R x).le)
    ((hF.contDiff 0).smul (dSq d).contDiff) (fun n => ?_) (fderiv_cutFishEye R) n
  have h := symAt_smul (n := n) (hF.contDiff (d := d) 0) (dSq d).contDiff
    (fun i _ => symAt_radial hF i 0) fun i _ => symAt_dSq i
  simp only [one_mul] at h
  exact h

/-- Upper and lower Gaussian bounds. -/
theorem gaussian_bounds {R : ℝ} (hR : 0 < R) : ∃ c₁ c₂ a b : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < a ∧ 0 < b ∧
    ∀ x : Pos d, c₁ * Real.exp (-a * ‖x‖ ^ 2) ≤ cutFishEye d R x ∧
      cutFishEye d R x ≤ c₂ * Real.exp (-b * ‖x‖ ^ 2) := by
  have hc : 0 < 2 ^ d * L0 d := mul_pos (by positivity) (L0_pos d)
  refine ⟨2 ^ d * L0 d, 2 ^ d * L0 d * Real.exp 2, d + (R ^ 2)⁻¹, (R ^ 2)⁻¹, hc, by positivity,
    by positivity, by positivity, fun x => ?_⟩
  have hs : 0 ≤ ‖x‖ ^ 2 / R ^ 2 := by positivity
  rw [cutFishEye, fishEye_eq, mul_assoc (2 ^ d * L0 d)]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h1 : Real.exp (-(d * ‖x‖ ^ 2)) ≤ ((1 + ‖x‖ ^ 2)⁻¹) ^ d := by
      rw [inv_pow, Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      rw [Real.exp_natCast_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      linarith [Real.add_one_le_exp (‖x‖ ^ 2)]
    have h2 : Real.exp (-(‖x‖ ^ 2 / R ^ 2)) ≤ Real.exp (-cutExponent (‖x‖ ^ 2 / R ^ 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (cutExponent_le hs))
    refine le_trans (le_of_eq ?_) (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity))
    rw [← Real.exp_add]; congr 1; rw [div_eq_mul_inv]; ring
  · rw [mul_assoc (2 ^ d * L0 d)]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h1 : ((1 + ‖x‖ ^ 2)⁻¹) ^ d ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖]))
    refine (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := sub_two_le_cutExponent hs
    rw [div_eq_mul_inv] at this ⊢
    linarith

end NextOrder.Loc

namespace NextOrder
open Loc

/-- **Lemma 3.4**, first part: the densities `ρ_R` are smooth, positive, equal to `ρ_∞` for `|x| ≤
R`, and have Gaussian decay. -/
theorem cutDensityDecay : CutDensityDecay := fun d _ R hR => by
  have hR0 : 0 < R := by linarith
  refine ⟨contDiff_cutFishEye R, cutFishEye_pos R, fun x hx => cutFishEye_eq_fishEye hR0 hx,
    gaussian_bounds hR0, fun k => ?_⟩
  obtain ⟨C, -, hC⟩ := symAt_cutFishEye (d := d) R k
  exact ⟨C, hC⟩

end NextOrder
