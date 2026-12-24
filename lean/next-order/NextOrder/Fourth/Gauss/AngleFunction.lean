module

public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Stub.G3

/-!
# The angle function: derivatives and bounds (node R1, first part)

At the energy `0` one has `p = λ - τ e^{-τ}`, `λ = L²`.  The algebraic identity
`p + τ e^{-τ} = λ` gives `I - 𝒜 = -L² per(1/√p) - L/2`, and the right side is `L ∂_L I(0,L²)`
(`hasDerivAt_act_zero`).  The other statements follow from the derivatives, the continuity and the
bounds of the periods (F1, F2) and from the lower bound of `J` (F4).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

namespace G9

/-! ### Linearity of the periods -/

/-- A function that is continuous on the path is integrable along each of the three sides. -/
theorem side_integrable {X : ℝ} (hX : -2 ≤ X) {f : ℂ → ℂ} (hf : ContinuousOn f (pathSet X)) :
    IntervalIntegrable (fun y : ℝ => f (X + y * Complex.I)) volume 0 Real.pi ∧
      IntervalIntegrable (fun x : ℝ => f (x + Real.pi * Complex.I)) volume (-2) X ∧
      IntervalIntegrable (fun y : ℝ => f (((-2 : ℝ) : ℂ) + y * Complex.I)) volume 0 Real.pi := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable (hf.comp (by fun_prop) ?_)
  · intro y hy
    rw [uIcc_of_le Real.pi_pos.le] at hy
    exact Or.inl ⟨by simp, by simpa using hy⟩
  · intro x hx
    rw [uIcc_of_le hX] at hx
    exact Or.inr (Or.inl ⟨by simp, by simpa using hx⟩)
  · intro y hy
    rw [uIcc_of_le Real.pi_pos.le] at hy
    exact Or.inr (Or.inr ⟨by simp, by simpa using hy⟩)

/-- Linearity of the integral over the path. -/
theorem side_add {X : ℝ} (hX : -2 ≤ X) {f g k : ℂ → ℂ} {c : ℂ} (hf : ContinuousOn f (pathSet X))
    (hg : ContinuousOn g (pathSet X)) (h : ∀ τ ∈ pathSet X, f τ + g τ = c * k τ) :
    side f X + side g X = c * side k X := by
  obtain ⟨f1, f2, f3⟩ := side_integrable hX hf
  obtain ⟨g1, g2, g3⟩ := side_integrable hX hg
  have e1 : (∫ y : ℝ in (0 : ℝ)..Real.pi, f (X + y * Complex.I)) +
      (∫ y : ℝ in (0 : ℝ)..Real.pi, g (X + y * Complex.I)) =
      c * ∫ y : ℝ in (0 : ℝ)..Real.pi, k (X + y * Complex.I) := by
    rw [← intervalIntegral.integral_add f1 g1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hy
    exact Or.inl ⟨by simp, by simpa using hy⟩
  have e2 : (∫ x : ℝ in (-2 : ℝ)..X, f (x + Real.pi * Complex.I)) +
      (∫ x : ℝ in (-2 : ℝ)..X, g (x + Real.pi * Complex.I)) =
      c * ∫ x : ℝ in (-2 : ℝ)..X, k (x + Real.pi * Complex.I) := by
    rw [← intervalIntegral.integral_add f2 g2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hX] at hx
    exact Or.inr (Or.inl ⟨by simp, by simpa using hx⟩)
  have e3 : (∫ y : ℝ in (0 : ℝ)..Real.pi, f (((-2 : ℝ) : ℂ) + y * Complex.I)) +
      (∫ y : ℝ in (0 : ℝ)..Real.pi, g (((-2 : ℝ) : ℂ) + y * Complex.I)) =
      c * ∫ y : ℝ in (0 : ℝ)..Real.pi, k (((-2 : ℝ) : ℂ) + y * Complex.I) := by
    rw [← intervalIntegral.integral_add f3 g3, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hy
    exact Or.inr (Or.inr ⟨by simp, by simpa using hy⟩)
  unfold side
  linear_combination Complex.I * e1 - e2 - Complex.I * e3

/-- On the path `τ ≠ 0`, `√p ≠ 0`, and `√p` is continuous, for `κ = 0`. -/
theorem rp_path {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) :
    -2 ≤ xc 0 lam ∧ (∀ τ ∈ pathSet (xc 0 lam), τ ≠ 0 ∧ rp 0 lam τ ≠ 0) ∧
      ContinuousOn (rp 0 lam) (pathSet (xc 0 lam)) := by
  have hsl : ∀ τ ∈ pathSet (xc 0 lam), pp 0 lam τ / τ ^ 2 ∈ Complex.slitPlane := fun τ hτ =>
    pp_div_mem_slitPlane le_rfl zero_le_two hl.le hl1 (by simpa using hl) le_rfl hτ
  have h0 : ∀ τ ∈ pathSet (xc 0 lam), τ ≠ 0 := by
    rintro τ hτ rfl
    have := hsl 0 hτ
    simp at this
  refine ⟨?_, fun τ hτ => ⟨h0 τ hτ, ?_⟩, ?_⟩
  · have : 0 ≤ Real.log (1 / (0 + lam)) :=
      Real.log_nonneg (by rw [zero_add]; exact (one_le_div hl).2 hl1)
    unfold xc; linarith
  · refine mul_ne_zero (h0 τ hτ) fun h => ?_
    exact Complex.slitPlane_ne_zero (hsl τ hτ) ((Complex.cpow_eq_zero_iff _ _).1 h).1
  · refine continuousOn_id.mul (ContinuousOn.cpow_const (ContinuousOn.div ?_ (by fun_prop)
      fun τ hτ => pow_ne_zero 2 (h0 τ hτ)) hsl)
    unfold pp; fun_prop

/-- `per(√p) + per(τ e^{-τ}/√p) = λ per(1/√p)` at `κ = 0`, because `p + τ e^{-τ} = λ`. -/
theorem per_identity {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) :
    per 0 lam (mono 0 0 1 0 lam) + per 0 lam (mono 1 1 (-1) 0 lam) =
      lam * per 0 lam (mono 0 0 (-1) 0 lam) := by
  obtain ⟨hX, h0, hc⟩ := rp_path hl hl1
  have hcm : ∀ (a b : ℕ) (m : ℤ),
      ContinuousOn (fun τ => mono a b m 0 lam τ / (2 * τ)) (pathSet (xc 0 lam)) := by
    intro a b m
    refine ContinuousOn.div ?_ (by fun_prop) fun τ hτ => mul_ne_zero two_ne_zero (h0 τ hτ).1
    unfold mono
    exact ContinuousOn.mul (by fun_prop) (hc.zpow₀ m fun τ hτ => Or.inl (h0 τ hτ).2)
  have h := side_add (k := fun τ => mono 0 0 (-1) 0 lam τ / (2 * τ)) (c := (lam : ℂ)) hX
    (hcm 0 0 1) (hcm 1 1 (-1)) fun τ hτ => by
      obtain ⟨h1, h2⟩ := h0 τ hτ
      have h3 := rp_sq 0 lam h1
      unfold mono
      simp only [zpow_one, zpow_neg, Nat.cast_zero, Nat.cast_one, neg_zero, zero_mul,
        Complex.exp_zero, pow_zero, one_mul, pow_one, neg_mul]
      field_simp
      rw [h3, pp]
      push_cast
      ring
  unfold per perAt
  rw [← add_div, ← Complex.add_im, h, Complex.im_ofReal_mul, mul_div_assoc]

/-! ### Derivatives in `L` -/

theorem sq_mem {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) : L ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos hL.1 2, pow_lt_one₀ hL.1.le hL.2 two_ne_zero⟩

/-- The derivative of a period in `L`, at `κ = 0`. -/
theorem hasDerivAt_per_sq (a b : ℕ) (m : ℤ) {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun L => per 0 (L ^ 2) (mono a b m 0 (L ^ 2)))
      (m * L * per 0 (L ^ 2) (mono a b (m - 2) 0 (L ^ 2))) L := by
  have h1 := (per_deriv a b m le_rfl zero_lt_two (sq_mem hL).1.le (sq_mem hL).2).2 (sq_mem hL).1
  refine (HasDerivAt.comp (h := fun L : ℝ => L ^ 2) L h1 (hasDerivAt_pow 2 L)).congr_deriv ?_
  push_cast
  ring

theorem continuousOn_per_sq (a b : ℕ) (m : ℤ) :
    ContinuousOn (fun L : ℝ => per 0 (L ^ 2) (mono a b m 0 (L ^ 2))) (Ioo 0 1) := by
  refine (per_cont a b m).comp (f := fun L : ℝ => ((0 : ℝ), L ^ 2)) (by fun_prop) fun L hL => ?_
  have h := sq_mem hL
  exact ⟨le_rfl, zero_le_two, h.1.le, h.2.le, by simpa using h.1⟩

/-- A function with a continuous derivative on an open set is `C¹`. -/
theorem contDiffOn_one_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h : ∀ x ∈ s, HasDerivAt f (f' x) x) (hc : ContinuousOn f' s) : ContDiffOn ℝ 1 f s := by
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun x hx => (h x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr fun x hx => (h x hx).deriv

theorem contDiffOn_per_sq (a b : ℕ) (m : ℤ) :
    ContDiffOn ℝ 1 (fun L : ℝ => per 0 (L ^ 2) (mono a b m 0 (L ^ 2))) (Ioo 0 1) :=
  contDiffOn_one_of_hasDerivAt isOpen_Ioo (fun _ hL => hasDerivAt_per_sq a b m hL)
    ((by fun_prop : ContinuousOn (fun L : ℝ => (m : ℝ) * L) _).mul (continuousOn_per_sq a b _))

theorem lam_lt_one : Real.exp (-(1 / 2)) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)

theorem lam_sq : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
  rw [← Real.exp_natCast_mul]; norm_num

theorem jac_sq (L : ℝ) :
    jac 0 (L ^ 2) = 1 / 2 * per 0 (L ^ 2) (mono 1 0 (-1) 0 (L ^ 2)) := by
  rw [jac_eq]; ring

/-- The bounds of `J` for `0 < L ≤ e^{-1/2}` at `κ = 0`. -/
theorem jac_lower_sq : ∃ c > 0, ∀ L ∈ Ioc (0 : ℝ) (Real.exp (-(1 / 2))),
    1 / 4 ≤ jac 0 (L ^ 2) ∧
      c * (1 + Real.log (3 / L ^ 2)) ^ (-1 : ℝ) * (L ^ 2) ^ (-(1 / 2) : ℝ) ≤ jac 0 (L ^ 2) := by
  obtain ⟨c, hc, h⟩ := jac_lower
  refine ⟨c, hc, fun L hL => ?_⟩
  have h1 : 0 < L ^ 2 := pow_pos hL.1 2
  have h2 : L ^ 2 ≤ Real.exp (-1) := by
    rw [← lam_sq]; exact pow_le_pow_left₀ hL.1.le hL.2 2
  have h3 := h 0 (L ^ 2) le_rfl h1.le h2 (by simpa using h1) (kmax_nonneg h1.le)
  rwa [zero_add] at h3

/-- `λ^{1/2} (1 + log(3/λ))^K` is bounded for `0 < λ ≤ 1`. -/
theorem log_pow_bound (K : ℕ) : ∃ C, 0 ≤ C ∧ ∀ L ∈ Ioo (0 : ℝ) 1,
    (1 + Real.log (3 / L ^ 2)) ^ K * L ≤ C := by
  -- `1 + log (3/L²) ≤ log (9/L²) = 2 log (3/L) ≤ 2 (K+1) (3/L)^{1/(K+1)}`
  refine ⟨(2 * (K + 1)) ^ K * 3, by positivity, fun L hL => ?_⟩
  have hL0 := hL.1
  have hy : 1 ≤ 3 / L := by rw [one_le_div hL0]; linarith [hL.2]
  have hy0 : 0 < 3 / L := by positivity
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h1 : 1 + Real.log (3 / L ^ 2) ≤ 2 * Real.log (3 / L) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_div (by norm_num) hL0.ne',
      Real.log_pow]
    push_cast
    linarith
  have h0 : 0 ≤ 1 + Real.log (3 / L ^ 2) := by
    have : 0 ≤ Real.log (3 / L ^ 2) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; nlinarith [hL.2])
    linarith
  have hK : (0 : ℝ) < K + 1 := by positivity
  have h2 : Real.log (3 / L) ≤ (K + 1) * (3 / L) ^ (1 / ((K : ℝ) + 1)) := by
    have := Real.log_le_rpow_div hy0.le (by positivity : 0 < 1 / ((K : ℝ) + 1))
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have h4 : ((3 / L) ^ (1 / ((K : ℝ) + 1))) ^ K ≤ 3 / L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    calc (3 / L) ^ (1 / ((K : ℝ) + 1) * K) ≤ (3 / L) ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hy ?_
          rw [one_div_mul_eq_div, div_le_one hK]; linarith
      _ = 3 / L := Real.rpow_one _
  calc (1 + Real.log (3 / L ^ 2)) ^ K * L
      ≤ (2 * (K + 1) * (3 / L) ^ (1 / ((K : ℝ) + 1))) ^ K * L := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (h1.trans ?_) K) hL0.le
        linarith
    _ ≤ (2 * (K + 1)) ^ K * (3 / L) * L := by
        rw [mul_pow]
        gcongr
    _ = (2 * (K + 1)) ^ K * 3 := by field_simp

/-- The bound F1 for the exponent `-n/2`, in the variable `L`. -/
theorem per_bound_sq (a b n : ℕ) (m : ℤ) (hab : b ≤ a) (hm : (b : ℝ) + m / 2 = -(n / 2)) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ L ∈ Ioo (0 : ℝ) 1,
      L ^ n * |per 0 (L ^ 2) (mono a b m 0 (L ^ 2))| ≤ C * (1 + Real.log (3 / L ^ 2)) ^ K := by
  obtain ⟨C, K, h⟩ := per_bound a b m hab
  refine ⟨|C|, K, abs_nonneg C, fun L hL => ?_⟩
  have h1 := sq_mem hL
  have h2 := h 0 (L ^ 2) le_rfl zero_le_two h1.1.le h1.2.le (by simpa using h1.1)
  have h3 : (L ^ 2) ^ (-(n / 2) : ℝ) = (L ^ n)⁻¹ := by
    rw [Real.rpow_neg h1.1.le, ← Real.rpow_natCast L 2, ← Real.rpow_mul hL.1.le]
    congr 1
    rw [← Real.rpow_natCast L n]
    congr 1
    push_cast; ring
  have h4 : 0 ≤ Real.log (3 / L ^ 2) :=
    Real.log_nonneg (by rw [one_le_div h1.1]; linarith [h1.2])
  rw [zero_add, hm, min_eq_left (neg_nonpos.2 (by positivity)), h3] at h2
  have h5 : 0 ≤ (1 + Real.log (3 / L ^ 2)) ^ K := by positivity
  have h8 : 0 < L ^ n := pow_pos hL.1 n
  have h6 := mul_le_mul_of_nonneg_left h2 h8.le
  rw [mul_comm (L ^ n) (_ * _), inv_mul_cancel_right₀ h8.ne'] at h6
  exact h6.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h5)

end G9

open G9

/-- `∂_L I(0,L²) = (I - 𝒜)/L`. -/
theorem hasDerivAt_act_zero {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun L => act 0 (L ^ 2)) ((act 0 (L ^ 2) - adens L) / L) L := by
  have h0 := hL.1.ne'
  have e : ∀ l : ℝ, 0 < l → act 0 (l ^ 2) = -per 0 (l ^ 2) (mono 0 0 1 0 (l ^ 2)) - l / 2 :=
    fun l hl => by rw [act_eq, Real.sqrt_sq hl.le]
  have h1 : HasDerivAt (fun l => -per 0 (l ^ 2) (mono 0 0 1 0 (l ^ 2)) - l / 2)
      (-(((1 : ℤ) : ℝ) * L * per 0 (L ^ 2) (mono 0 0 (1 - 2) 0 (L ^ 2))) - 1 / 2) L :=
    (hasDerivAt_per_sq 0 0 1 hL).neg.sub ((hasDerivAt_id L).div_const 2)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hL.1] with l hl using e l hl
  · have h2 := per_identity (sq_mem hL).1 (sq_mem hL).2.le
    rw [e L hL.1, adens, eq_div_iff h0]
    norm_num
    linear_combination h2

theorem contDiffOn_adens : ContDiffOn ℝ 1 adens (Ioo 0 1) := contDiffOn_per_sq 1 1 (-1)

theorem contDiffOn_inv_jac : ∃ ε > 0,
    ContDiffOn ℝ 1 (fun L => (jac 0 (L ^ 2))⁻¹) (Ioo 0 (Real.exp (-(1 / 2)) + ε)) := by
  obtain ⟨_, -, hJ⟩ := jac_lower_sq
  have hE : (0 : ℝ) < Real.exp (-(1 / 2)) := Real.exp_pos _
  have h1 : ContDiffOn ℝ 1 (fun L => jac 0 (L ^ 2)) (Ioo 0 1) := by
    simp only [jac_sq]
    exact contDiffOn_const.mul (contDiffOn_per_sq 1 0 (-1))
  have h2 : ContinuousAt (fun L => jac 0 (L ^ 2)) (Real.exp (-(1 / 2))) :=
    h1.continuousOn.continuousAt (Ioo_mem_nhds hE lam_lt_one)
  have h3 : ∀ᶠ L in 𝓝 (Real.exp (-(1 / 2))), 0 < jac 0 (L ^ 2) :=
    h2.eventually (Ioi_mem_nhds (by linarith [(hJ _ ⟨hE, le_rfl⟩).1]))
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (h3.and (Iio_mem_nhds lam_lt_one))
  refine ⟨ε, hε, ContDiffOn.inv (h1.mono fun L hL => ⟨hL.1, ?_⟩) fun L hL => ?_⟩
  · rcases le_or_gt L (Real.exp (-(1 / 2))) with h | h
    · exact h.trans_lt lam_lt_one
    · exact (h4 (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h)]; linarith [hL.2])).2
  · rcases le_or_gt L (Real.exp (-(1 / 2))) with h | h
    · exact (lt_of_lt_of_le (by norm_num) (hJ L ⟨hL.1, h⟩).1).ne'
    · exact (h4 (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h)]; linarith [hL.2])).1.ne'

theorem amplitude_bounds : ∃ C, ∀ L ∈ Ioo (0 : ℝ) (Real.exp (-(1 / 2))),
    |L * deriv adens L| ≤ C ∧ |(jac 0 (L ^ 2))⁻¹| ≤ C ∧
      |L * deriv (fun L => (jac 0 (L ^ 2))⁻¹) L| ≤ C := by
  obtain ⟨c, hc, hJ⟩ := jac_lower_sq
  obtain ⟨C₁, K₁, hC₁, h1⟩ := per_bound_sq 1 1 1 (-3) le_rfl (by norm_num)
  obtain ⟨C₂, K₂, hC₂, h2⟩ := per_bound_sq 1 0 3 (-3) zero_le_one (by norm_num)
  obtain ⟨B₁, hB₁, h3⟩ := log_pow_bound K₁
  obtain ⟨B₂, hB₂, h4⟩ := log_pow_bound (K₂ + 2)
  have hsub : ∀ L ∈ Ioo (0 : ℝ) (Real.exp (-(1 / 2))), L ∈ Ioo (0 : ℝ) 1 := fun L hL =>
    ⟨hL.1, hL.2.trans lam_lt_one⟩
  refine ⟨max (max (C₁ * B₁) 4) (C₂ * B₂ / c ^ 2), fun L hL => ⟨?_, ?_, ?_⟩⟩
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    have hd : deriv adens L = _ := (hasDerivAt_per_sq 1 1 (-1) (hsub L hL)).deriv
    rw [hd]
    have h5 := h1 L (hsub L hL)
    have h6 := h3 L (hsub L hL)
    rw [pow_one] at h5
    rw [show ((-1 : ℤ) - 2) = -3 by norm_num]
    set P := per 0 (L ^ 2) (mono 1 1 (-3) 0 (L ^ 2))
    have e : |L * (((-1 : ℤ) : ℝ) * L * P)| = L * (L * |P|) := by
      rw [show L * (((-1 : ℤ) : ℝ) * L * P) = -(L * (L * P)) by push_cast; ring, abs_neg, abs_mul,
        abs_mul, abs_of_pos hL.1]
    rw [e]
    calc L * (L * |P|) ≤ L * (C₁ * (1 + Real.log (3 / L ^ 2)) ^ K₁) :=
          mul_le_mul_of_nonneg_left h5 hL.1.le
      _ = C₁ * ((1 + Real.log (3 / L ^ 2)) ^ K₁ * L) := by ring
      _ ≤ C₁ * B₁ := mul_le_mul_of_nonneg_left h6 hC₁
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    have h5 := (hJ L ⟨hL.1, hL.2.le⟩).1
    have h6 : 0 < jac 0 (L ^ 2) := lt_of_lt_of_le (by norm_num) h5
    rw [abs_of_pos (inv_pos.2 h6)]
    calc (jac 0 (L ^ 2))⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) h5
      _ = 4 := by norm_num
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨h5, h6⟩ := hJ L ⟨hL.1, hL.2.le⟩
    have h7 : 0 < jac 0 (L ^ 2) := lt_of_lt_of_le (by norm_num) h5
    have h8 : HasDerivAt (fun L => jac 0 (L ^ 2))
        (1 / 2 * (((-1 : ℤ) : ℝ) * L * per 0 (L ^ 2) (mono 1 0 (-1 - 2) 0 (L ^ 2)))) L := by
      simp only [jac_sq]
      exact (hasDerivAt_per_sq 1 0 (-1) (hsub L hL)).const_mul _
    have h9 := h2 L (hsub L hL)
    have h10 := h4 L (hsub L hL)
    have hl1 := (sq_mem (hsub L hL))
    have h11 : 0 < 1 + Real.log (3 / L ^ 2) := by
      have : 0 ≤ Real.log (3 / L ^ 2) :=
        Real.log_nonneg (by rw [one_le_div hl1.1]; linarith [hl1.2])
      linarith
    rw [Real.rpow_neg h11.le, Real.rpow_one, Real.rpow_neg hl1.1.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hL.1.le] at h6
    rw [(h8.fun_inv h7.ne').deriv, show ((-1 : ℤ) - 2) = -3 by norm_num]
    set P := per 0 (L ^ 2) (mono 1 0 (-3) 0 (L ^ 2))
    set J := jac 0 (L ^ 2)
    set l := 1 + Real.log (3 / L ^ 2)
    have hJ1 : J⁻¹ ≤ l * L / c := by
      rw [inv_le_comm₀ h7 (by have := hL.1; positivity)]
      refine le_trans (le_of_eq ?_) h6
      have := hL.1.ne'
      have := h11.ne'
      field_simp
    have e : |L * (-(1 / 2 * (((-1 : ℤ) : ℝ) * L * P)) / J ^ 2)| =
        L ^ 2 * |P| / 2 * J⁻¹ ^ 2 := by
      rw [show L * (-(1 / 2 * (((-1 : ℤ) : ℝ) * L * P)) / J ^ 2) = L ^ 2 * J⁻¹ ^ 2 / 2 * P by
        push_cast; field_simp, abs_mul, abs_of_nonneg (by positivity)]
      ring
    rw [e]
    calc L ^ 2 * |P| / 2 * J⁻¹ ^ 2 ≤ L ^ 2 * |P| / 2 * (l * L / c) ^ 2 := by gcongr
      _ = L * (L ^ 3 * |P|) * l ^ 2 / (2 * c ^ 2) := by field_simp
      _ ≤ L * (C₂ * l ^ K₂) * l ^ 2 / (2 * c ^ 2) := by have := hL.1; gcongr
      _ = C₂ * (l ^ (K₂ + 2) * L) / (2 * c ^ 2) := by ring
      _ ≤ C₂ * B₂ / (2 * c ^ 2) := by gcongr
      _ ≤ C₂ * B₂ / c ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith [pow_pos hc 2]

end NextOrder.Fourth.Gauss
