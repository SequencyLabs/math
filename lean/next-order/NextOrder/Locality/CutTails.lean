module

public import NextOrder.Locality.CutDensity
public import NextOrder.Locality.Smooth
public import NextOrder.Locality.Main

/-!
# The tails of `ρ_∞` and `ρ_R`, (3.3) of the paper

`tail_{R/2}(ρ_R) + tail_{R/2}(ρ_∞) ≤ A(d) R^{-d-2}` (`tail_cutFishEye_le`, `tail_fishEye_le`).

For `x ≠ 0` one has `|∇√ρ_R|² ≤ M |x|^{-2} ρ_∞` with `M = 2d² + 36`, and
`∫_{|x|>a} (1+|x|²)^{-d} dx ≤ a^{-d} ∫_{|x|>1} |x|^{-2d} dx`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Loc

variable {d : ℕ}

/-- `|∇√ρ|² = ρ φ² |x|²` if `Dρ = ρ φ(x) 2x`. -/
theorem gradSq_sqrt_of_logDeriv {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x)
    {φ : Pos d → ℝ} (h : ∀ x, fderiv ℝ ρ x = ρ x • (φ x • dSq d x)) (x : Pos d) :
    gradSq (fun y => √(ρ y)) x = ρ x * (φ x ^ 2 * ‖x‖ ^ 2) := by
  have h1 := ((hρ.differentiable (by simp) x).hasFDerivAt.sqrt (h0 x).ne').fderiv
  have h2 : ∀ j, pd (fun y => √(ρ y)) j x = √(ρ x) * φ x * x j := fun j => by
    rw [pd, h1, h, smul_apply, smul_apply, smul_apply, dSq_single]
    simp only [smul_eq_mul]
    have h3 : √(ρ x) ≠ 0 := (Real.sqrt_pos.2 (h0 x)).ne'
    have h4 : ρ x = √(ρ x) * √(ρ x) := (Real.mul_self_sqrt (h0 x).le).symm
    conv_lhs => rw [h4]
    rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
    field_simp
  simp_rw [gradSq, h2, mul_pow, Real.sq_sqrt (h0 x).le]
  rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- `(σ g'(σ))² e^{-g(σ)} ≤ 18` for `σ ≥ 0`. -/
theorem mul_cutDeriv_sq_le {s : ℝ} (hs : 0 ≤ s) :
    (s * cutDeriv 0 s) ^ 2 * Real.exp (-cutExponent s) ≤ 18 := by
  rcases le_or_gt s 1 with h | h
  · simp [cutDeriv, expNegInvGlue, h]
  · have h1 : 0 < s - 1 := by linarith
    set v := (s - 1)⁻¹ with hv
    have hv0 : 0 < v := inv_pos.2 h1
    have e1 : cutExponent s = s * Real.exp (-v) := by
      rw [cutExponent_eq, expNegInvGlue, ite_eq_right (not_le.2 h1)]
    have e2 : s * cutDeriv 0 s = cutExponent s * (1 + v + v ^ 2) := by
      rw [e1, cutDeriv, expNegInvGlue, ite_eq_right (not_le.2 h1), ← hv]
      simp only [cutPoly, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_pow]
      ring
    have e3 : s = 1 + 1 / v := by rw [hv, one_div, inv_inv]; ring
    have g0 := cutExponent_nonneg hs
    set g := cutExponent s with hg
    have hexp : g ^ 2 * Real.exp (-g) ≤ 2 := by
      have := Real.quadratic_le_exp_of_nonneg g0
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    rw [e2, mul_pow]
    rcases le_total v 1 with h2 | h2
    · have h3 : (1 + v + v ^ 2) ^ 2 ≤ 9 := by
        have : 1 + v + v ^ 2 ≤ 3 := by nlinarith
        nlinarith [sq_nonneg v]
      have h4 : 0 ≤ g ^ 2 * Real.exp (-g) := by positivity
      nlinarith [sq_nonneg (1 + v + v ^ 2)]
    · have h3 : s ≤ 2 := by
        rw [e3]
        have : 1 / v ≤ 1 := by rw [div_le_one hv0]; exact h2
        linarith
      have h4 := Real.quadratic_le_exp_of_nonneg hv0.le
      have h5 : g * (1 + v + v ^ 2) ≤ 4 := by
        have h6 : 1 + v + v ^ 2 ≤ 2 * Real.exp v := by nlinarith
        have h7 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
        calc g * (1 + v + v ^ 2) ≤ (2 * Real.exp (-v)) * (2 * Real.exp v) := by
              rw [e1]; gcongr
          _ = 4 := by linear_combination 4 * h7
      have h8 : Real.exp (-g) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 g0)
      have h9 : 0 ≤ g * (1 + v + v ^ 2) := by positivity
      rw [← mul_pow]
      nlinarith [sq_nonneg (g * (1 + v + v ^ 2)), Real.exp_pos (-g)]

/-- The pointwise bound for `|∇√ρ_R|²` away from the origin. -/
theorem gradSq_cutFishEye_le {R : ℝ} (hR : 0 < R) (x : Pos d) (hx : x ≠ 0) :
    gradSq (fun y => √(cutFishEye d R y)) x ≤ (2 * d ^ 2 + 36) / ‖x‖ ^ 2 * fishEye d x := by
  rw [gradSq_sqrt_of_logDeriv (contDiff_cutFishEye R) (cutFishEye_pos R) (fderiv_cutFishEye R)]
  have hx0 : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
  set s := ‖x‖ ^ 2 with hs
  set σ := s / R ^ 2 with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have e1 : logDerivs d R 0 s * s = -(d * (s / (1 + s))) - σ * cutDeriv 0 σ := by
    simp only [logDerivs, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one]
    rw [← hσ]
    have : (R ^ 2)⁻¹ * cutDeriv 0 σ * s = σ * cutDeriv 0 σ := by rw [hσ]; ring
    rw [sub_mul, this]; ring
  have h1 : 0 ≤ s / (1 + s) := by positivity
  have h2 : s / (1 + s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have e2 : cutFishEye d R x = fishEye d x * Real.exp (-cutExponent σ) := rfl
  have h3 := mul_cutDeriv_sq_le hσ0
  have h4 : Real.exp (-cutExponent σ) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (cutExponent_nonneg hσ0))
  have h5 := Real.exp_pos (-cutExponent σ)
  have key : (logDerivs d R 0 s * s) ^ 2 * Real.exp (-cutExponent σ) ≤ 2 * d ^ 2 + 36 := by
    rw [e1]
    have h6 : (d * (s / (1 + s))) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h1 h2)
    have h7 : (-(d * (s / (1 + s))) - σ * cutDeriv 0 σ) ^ 2 ≤
        2 * (d : ℝ) ^ 2 + 2 * (σ * cutDeriv 0 σ) ^ 2 := by
      nlinarith [sq_nonneg (d * (s / (1 + s)) - σ * cutDeriv 0 σ)]
    nlinarith [sq_nonneg (d : ℝ)]
  have h8 := fishEye_pos x
  calc cutFishEye d R x * (logDerivs d R 0 s ^ 2 * s)
      = fishEye d x / s * ((logDerivs d R 0 s * s) ^ 2 * Real.exp (-cutExponent σ)) := by
        rw [e2]; field_simp
    _ ≤ fishEye d x / s * (2 * d ^ 2 + 36) := by gcongr
    _ = _ := by ring

theorem cutFishEye_le (R : ℝ) (x : Pos d) : cutFishEye d R x ≤ fishEye d x :=
  mul_le_of_le_one_right (fishEye_pos x).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (cutExponent_nonneg (by positivity))))

/-- The same bound for `ρ_∞` itself: near a given point `ρ_∞ = ρ_R` for large `R`. -/
theorem gradSq_fishEye_le (x : Pos d) (hx : x ≠ 0) :
    gradSq (fun y => √(fishEye d y)) x ≤ (2 * d ^ 2 + 36) / ‖x‖ ^ 2 * fishEye d x := by
  have h1 : 0 < ‖x‖ + 1 := by positivity
  have h2 : (fun y => √(cutFishEye d (‖x‖ + 1) y)) =ᶠ[𝓝 x] fun y => √(fishEye d y) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_one ‖x‖)] with y hy
    rw [cutFishEye_eq_fishEye h1 hy.le]
  have h3 := gradSq_cutFishEye_le h1 x hx
  simpa only [gradSq, pd, h2.fderiv_eq] using h3

/-- The mass of `ρ_∞` far away. -/
theorem exists_fishEye_mass (hd : 2 ≤ d) : ∃ I : ℝ, 0 ≤ I ∧ ∀ a : ℝ, 0 < a →
    ∫⁻ x in {x : Pos d | a < ‖x‖}, ENNReal.ofReal (fishEye d x) ≤ ENNReal.ofReal (I / a ^ d) := by
  have e0 : (fishEye d : Pos d → ℝ) = Sphere.rhoInf d := funext fun x => (Sphere.rhoInf_eq x).symm
  have hm : ∫⁻ x : Pos d, ENNReal.ofReal (fishEye d x) ≠ ⊤ := by
    rw [e0]; exact (Sphere.isH1Density_rho hd).mass_lt_top.ne
  set J := ∫⁻ x : Pos d, ENNReal.ofReal (fishEye d x) with hJ
  refine ⟨2 ^ d * J.toReal, by positivity, fun a ha => ?_⟩
  have hc : 0 < 2 ^ d * L0 d := mul_pos (by positivity) (L0_pos d)
  -- compare with the dilated function
  have key : ∀ x : Pos d, {x : Pos d | a < ‖x‖}.indicator
      (fun x => ENNReal.ofReal (fishEye d x)) x ≤
        ENNReal.ofReal (2 ^ d / a ^ (2 * d)) * ENNReal.ofReal (fishEye d (a⁻¹ • x)) := fun x => by
    by_cases hx : x ∈ {x : Pos d | a < ‖x‖}
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx' : a < ‖x‖ := hx
      rw [fishEye_eq, fishEye_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 ha).le]
      have h1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 2 / a ^ 2 * (1 + (a⁻¹ * ‖x‖) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_div, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : a ^ 2 * (1 + (a⁻¹ * ‖x‖) ^ 2) = a ^ 2 + ‖x‖ ^ 2 := by field_simp
        rw [this]
        nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 d
      calc 2 ^ d * L0 d * ((1 + ‖x‖ ^ 2)⁻¹) ^ d
          ≤ 2 ^ d * L0 d * (2 / a ^ 2 * (1 + (a⁻¹ * ‖x‖) ^ 2)⁻¹) ^ d := by gcongr
        _ = _ := by rw [mul_pow, div_pow, ← pow_mul]; ring
    · rw [indicator_of_notMem hx]; exact bot_le
  have hS : MeasurableSet {x : Pos d | a < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have h3 := lintegral_comp_dilation (fun x : Pos d => ENNReal.ofReal (fishEye d x))
    (inv_pos.2 ha)
  rw [← lintegral_indicator hS]
  refine (lintegral_mono key).trans ?_
  obtain ⟨j, hj0, hj⟩ : ∃ j : ℝ, 0 ≤ j ∧ J = ENNReal.ofReal j :=
    ⟨J.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hm).symm⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h3, ← hJ, hj, ENNReal.toReal_ofReal hj0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [inv_pow, inv_inv, two_mul, pow_add]
  field_simp

/-- A density below `ρ_∞` with the pointwise bound for the gradient has small tails. -/
theorem tailOn_le_of_bound {I : ℝ} (hI : ∀ a : ℝ, 0 < a →
    ∫⁻ x in {x : Pos d | a < ‖x‖}, ENNReal.ofReal (fishEye d x) ≤ ENNReal.ofReal (I / a ^ d))
    {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) (h1 : ∀ x, ρ x ≤ fishEye d x)
    (h2 : ∀ x, x ≠ 0 →
      gradSq (fun y => √(ρ y)) x ≤ (2 * d ^ 2 + 36) / ‖x‖ ^ 2 * fishEye d x)
    {R : ℝ} (hR : 0 < R) : tailOn univ (R / 2) ρ ≤
      ENNReal.ofReal ((16 * (2 * d ^ 2 + 36) + 4) * 4 ^ d * I / R ^ (d + 2)) := by
  have e : ρ = fun x => √(ρ x) ^ 2 := funext fun x => (Real.sq_sqrt (h0 x).le).symm
  have hu := contDiff_sqrt hρ h0
  conv_lhs => rw [e]
  rw [tailOn_sq hu (fun x => Real.sqrt_nonneg _), univ_inter,
    ← lintegral_add_left (continuous_gradSq hu).measurable.ennreal_ofReal]
  have hS : MeasurableSet {x : Pos d | R / 2 / 2 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have h3 : R / 2 / 2 = R / 4 := by ring
  have key : ∀ x ∈ {x : Pos d | R / 2 / 2 < ‖x‖},
      ENNReal.ofReal (gradSq (fun y => √(ρ y)) x) + ENNReal.ofReal (√(ρ x) ^ 2 / (R / 2) ^ 2) ≤
        ENNReal.ofReal ((16 * (2 * d ^ 2 + 36) + 4) / R ^ 2) * ENNReal.ofReal (fishEye d x) := by
    intro x hx
    have hx' : R / 4 < ‖x‖ := by rw [← h3]; exact hx
    have hx0 : 0 < ‖x‖ := by linarith
    rw [Real.sq_sqrt (h0 x).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (gradSq_nonneg _ x) (div_nonneg (h0 x).le (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := h2 x (norm_pos_iff.1 hx0)
    have h5 : (2 * (d : ℝ) ^ 2 + 36) / ‖x‖ ^ 2 ≤ 16 * (2 * d ^ 2 + 36) / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : R ^ 2 ≤ 16 * ‖x‖ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2 + 36 by positivity)]
    have h7 : ρ x / (R / 2) ^ 2 ≤ 4 / R ^ 2 * fishEye d x := by
      rw [show ρ x / (R / 2) ^ 2 = 4 / R ^ 2 * ρ x by field_simp; ring]
      exact mul_le_mul_of_nonneg_left (h1 x) (by positivity)
    have h8 := mul_le_mul_of_nonneg_right h5 (fishEye_pos x).le
    calc _ ≤ 16 * (2 * (d : ℝ) ^ 2 + 36) / R ^ 2 * fishEye d x + 4 / R ^ 2 * fishEye d x :=
          add_le_add (h4.trans h8) h7
      _ = _ := by ring
  refine (setLIntegral_mono' hS key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h3]
  refine (mul_le_mul_right (hI (R / 4) (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [div_pow, pow_add]
  field_simp

/-- `ρ_R` belongs to the class of densities with `√ρ ∈ H¹`. -/
theorem isH1Density_cutFishEye (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    IsH1Density (cutFishEye d R) := by
  have e0 : (fishEye d : Pos d → ℝ) = Sphere.rhoInf d := funext fun x => (Sphere.rhoInf_eq x).symm
  have hm : ∫⁻ x : Pos d, ENNReal.ofReal (fishEye d x) ≠ ⊤ := by
    rw [e0]; exact (Sphere.isH1Density_rho hd).mass_lt_top.ne
  have hu := contDiff_sqrt (contDiff_cutFishEye (d := d) R) (cutFishEye_pos R)
  have h1 := isLocWeakGradient_of_contDiff hu
  obtain ⟨C, hC⟩ := (boundedDerivs_logDerivs d R).bound 0
  have h2 : ∀ x : Pos d, gradSq (fun y => √(cutFishEye d R y)) x ≤
      (C ^ 2 + (2 * d ^ 2 + 36)) * fishEye d x := fun x => by
    have h3 := fishEye_pos x
    have h4 : (0 : ℝ) ≤ 2 * d ^ 2 + 36 := by positivity
    rcases le_total ‖x‖ 1 with h | h
    · rw [gradSq_sqrt_of_logDeriv (contDiff_cutFishEye R) (cutFishEye_pos R) (fderiv_cutFishEye R)]
      have h5 : logDerivs d R 0 (‖x‖ ^ 2) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _ (sq_nonneg _)) 2
      have h6 : logDerivs d R 0 (‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 ≤ C ^ 2 + (2 * d ^ 2 + 36) :=
        (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg x) h)).trans
          (by linarith)
      rw [mul_comm]
      exact mul_le_mul h6 (cutFishEye_le R x) (cutFishEye_pos R x).le (by positivity)
    · refine (gradSq_cutFishEye_le hR x (norm_pos_iff.1 (by linarith))).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ h3.le
      refine (div_le_self h4 (one_le_pow₀ h)).trans (by nlinarith [sq_nonneg C])
  refine ⟨.of_forall fun x => (cutFishEye_pos R x).le, _, h1.glob ?_ ?_⟩
  · refine ne_top_of_le_ne_top hm (lintegral_mono fun x => ?_)
    rw [← ofReal_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (cutFishEye_pos R x).le]
    exact ENNReal.ofReal_le_ofReal (cutFishEye_le R x)
  · rw [← lintegral_finsetSum _ fun j _ => ((continuous_pd hu j).measurable.eNorm.pow_const 2)]
    simp_rw [sum_enorm_pd]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top
      (r := C ^ 2 + (2 * d ^ 2 + 36))) hm) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h2 x)

/-- **(3.3) of the paper**: `tail_{R/2}(ρ_∞)` and `tail_{R/2}(ρ_R)` are at most `A(d) R^{-d-2}`. -/
theorem exists_tail_bound (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 0 < R →
    tailOn univ (R / 2) (fishEye d) ≤ ENNReal.ofReal (A * (R ^ (d + 2))⁻¹) ∧
      tailOn univ (R / 2) (cutFishEye d R) ≤ ENNReal.ofReal (A * (R ^ (d + 2))⁻¹) := by
  obtain ⟨I, I0, hI⟩ := exists_fishEye_mass hd
  refine ⟨(16 * (2 * d ^ 2 + 36) + 4) * 4 ^ d * I, by positivity, fun R hR => ⟨?_, ?_⟩⟩
  · exact tailOn_le_of_bound hI contDiff_fishEye fishEye_pos (fun x => le_rfl) gradSq_fishEye_le hR
  · exact tailOn_le_of_bound hI (contDiff_cutFishEye R) (cutFishEye_pos R) (cutFishEye_le R)
      (gradSq_cutFishEye_le hR) hR

end NextOrder.Loc
