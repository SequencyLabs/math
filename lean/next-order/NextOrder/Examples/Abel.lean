module

public import NextOrder.Statement

/-!
# An Abel transform with prescribed values

For `v ∈ C_c^∞((0,1))` there is a smooth function `Q`, which vanishes near `[1, ∞)`, such that for
`0 < L < 1`, `R² = 1 - L²`,

  `∫_0^{π/2} (-2 L R sin a) Q'(1 - R² sin² a) da = v(L)`.

With `g(s) = v(√s)/√s` the solution is `Q(s) = (2/π) ∫_0^1 g(s + x²) dx`.  Indeed
`1 - R² sin² a = L² + u²` with `u = R cos a`, so that the left side is `-2L ∫_0^R Q'(L² + u²) du`,
which is `-(L/π) ∫_{ℝ²} g'(L² + |z|²) dz = L g(L²) = v(L)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace NextOrder.Ex

/-- A function with closed support in `(0, 1)` vanishes outside `[ε, 1 - ε]`. -/
theorem exists_eq_zero_off {v : ℝ → ℝ} (hs' : tsupport v ⊆ Ioo 0 1) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ x, x < ε ∨ 1 - ε < x → v x = 0 := by
  have h0 : v =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => (hs' h).1.false
  have h1 : v =ᶠ[𝓝 1] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => (hs' h).2.false
  obtain ⟨a, ha, h0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨b, hb, h1⟩ := Metric.eventually_nhds_iff.1 h1
  have hout (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : v x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hs' h)
  refine ⟨min (1 / 2) (min a b), ⟨by positivity, ?_⟩, fun x hx => ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · by_cases hx1 : x ∈ Ioo (0 : ℝ) 1
    · rcases hx with hx | hx
      · refine h0 ?_
        have := (hx.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_pos hx1.1]
      · refine h1 ?_
        have := (min_le_right (1 / 2 : ℝ) (min a b)).trans (min_le_right a b)
        rw [Real.dist_eq, abs_of_neg (by linarith [hx1.2])]
        linarith
    · exact hout x hx1

/-- The function `s ↦ v(√s)/√s` is smooth if `v` is smooth and vanishes on `(-∞, ε)`. -/
theorem contDiff_comp_sqrt_div {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x, x < ε → v x = 0) : ContDiff ℝ ∞ fun s => v √s / √s := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge 0 s with hs | hs
  · have h1 : ContDiffAt ℝ ∞ (fun s => √s) s := Real.contDiffAt_sqrt hs.ne'
    exact (hv.contDiffAt.comp s h1).div h1 (Real.sqrt_pos.2 hs).ne'
  · have h2 : (fun s => v √s / √s) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (hs.trans_lt (pow_pos hε 2))] with t ht
      rw [h _ ((Real.sqrt_lt' hε).2 ht), zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq h2

/-- `∫_{ℝ²} F'(c + |z|²) dz = -π F(c)`, for `F ∈ C¹` that vanishes on `[s₁, ∞)`. -/
theorem integral_deriv_sq_add_sq {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {s₁ : ℝ}
    (h0 : ∀ s, s₁ ≤ s → g s = 0) (c : ℝ) :
    ∫ p : ℝ × ℝ, deriv g (c + (p.1 ^ 2 + p.2 ^ 2)) = -(π * g c) := by
  let F : ℝ → ℝ := fun r => g (c + r ^ 2) / 2
  have hF : ContDiff ℝ 1 F := by fun_prop
  have hF' (r : ℝ) : deriv F r = r * deriv g (c + r ^ 2) := by
    have h1 : HasDerivAt (fun r : ℝ => c + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add c
    have h2 := ((hg.differentiable one_ne_zero (c + r ^ 2)).hasDerivAt.comp r h1).div_const 2
    refine (h2.deriv).trans ?_
    ring
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (|s₁ - c| + 1)) fun r hr => ?_
    have hr' : |s₁ - c| + 1 < |r| := by simpa using hr
    have h3 : |s₁ - c| ≤ r ^ 2 := by
      rw [← sq_abs r]; nlinarith [abs_nonneg (s₁ - c)]
    simp only [F]
    rw [h0 _ (by linarith [le_abs_self (s₁ - c)]), zero_div]
  have h4 := hFs.integral_Ioi_deriv_eq hF 0
  rw [← integral_comp_polarCoord_symm]
  have h5 : ∀ p : ℝ × ℝ, p.1 • deriv g (c + ((polarCoord.symm p).1 ^ 2 +
      (polarCoord.symm p).2 ^ 2)) = deriv F p.1 * 1 := by
    intro p
    have h6 : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    rw [polarCoord_symm_apply, h6, hF', smul_eq_mul, mul_one]
  simp_rw [h5]
  rw [polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (deriv F) (fun _ : ℝ => (1 : ℝ)), h4]
  simp only [F, integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo, smul_eq_mul]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

/-- If `G` vanishes on `[A², ∞)`, `A ≥ 0`, then `∫_0^A G(x²) dx = ½ ∫_ℝ G(x²) dx`. -/
theorem integral_sq_eq_half {G : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (h0 : ∀ s, A ^ 2 ≤ s → G s = 0) :
    ∫ x in (0 : ℝ)..A, G (x ^ 2) = (∫ x, G (x ^ 2)) / 2 := by
  have h1 : ∫ x, G (x ^ 2) = 2 * ∫ x in Ioi (0 : ℝ), G (x ^ 2) := by
    rw [← integral_comp_abs (f := fun x => G (x ^ 2))]
    simp only [sq_abs]
  rw [h1, intervalIntegral.integral_of_le hA, mul_div_cancel_left₀ _ two_ne_zero]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun x hx => h0 _ ?_).symm
  have h2 : A < x := by
    by_contra h
    exact hx.2 ⟨hx.1, not_lt.1 h⟩
  exact pow_le_pow_left₀ hA h2.le 2

/-- The solution `Q(s) = (2/π) ∫_0^1 g(s + x²) dx` of the Abel equation. -/
noncomputable def abelQ (g : ℝ → ℝ) (s : ℝ) : ℝ := 2 / π * ∫ x in (0 : ℝ)..1, g (s + x ^ 2)

/-- `Q` is smooth if `g` is smooth. -/
theorem contDiff_abelQ {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (abelQ g) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => g (p.1 + p.2 ^ 2) := by
    fun_prop
  exact contDiff_const.mul (h.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1))

/-- `Q'(s) = (2/π) ∫_0^1 g'(s + x²) dx`. -/
theorem deriv_abelQ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (s : ℝ) :
    deriv (abelQ g) s = 2 / π * ∫ x in (0 : ℝ)..1, deriv g (s + x ^ 2) := by
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s - 1) (b := s + 2)).exists_bound_of_continuousOn
    hg'.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (bound := fun _ => C) (F := fun s x => g (s + x ^ 2))
    (F' := fun s x => deriv g (s + x ^ 2)) (x₀ := s) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun t => (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((hg.continuous.comp (by fun_prop)).intervalIntegrable _ _)
    (hg'.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun x hx t ht => ?_) intervalIntegrable_const
    (.of_forall fun x _ t _ => ?_)
  · exact (h.2.const_mul _).deriv
  · rw [uIoc_of_le zero_le_one] at hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact hC _ ⟨by nlinarith [sq_nonneg x], by nlinarith [hx.1, hx.2]⟩
  · exact (hg.differentiable one_ne_zero (t + x ^ 2)).hasDerivAt.comp_add_const t (x ^ 2)

/-- The Abel equation in the variable `u = R cos a`: `-2 ∫_0^R Q'(c + u²) du = g(c)`. -/
theorem integral_deriv_abelQ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h0 : ∀ s, 1 ≤ s → g s = 0)
    {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hcR : c + R ^ 2 = 1) :
    ∫ u in (0 : ℝ)..R, deriv (abelQ g) (c + u ^ 2) = -(g c / 2) := by
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have h0' (s : ℝ) (hs : 1 ≤ s) : deriv g s = 0 := by
    have h1 : HasDerivWithinAt g (deriv g s) (Ici s) s :=
      (hg.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt g 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr (fun t ht => h0 t (hs.trans ht)) (h0 s hs)
    exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h2
  have h1 (u : ℝ) : deriv (abelQ g) (c + u ^ 2) =
      π⁻¹ * ∫ x : ℝ, deriv g (c + (u ^ 2 + x ^ 2)) := by
    rw [deriv_abelQ hg, integral_sq_eq_half (G := fun t => deriv g (c + u ^ 2 + t)) zero_le_one]
    · simp_rw [← add_assoc]
      ring
    · intro s hs
      exact h0' _ (by nlinarith [sq_nonneg u])
  rw [integral_sq_eq_half (G := fun t => deriv (abelQ g) (c + t)) hR]
  · simp_rw [h1]
    have hi : Integrable (fun p : ℝ × ℝ => deriv g (c + (p.1 ^ 2 + p.2 ^ 2)))
        ((volume : Measure ℝ).prod volume) := by
      refine (hg'.comp (by fun_prop)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 1) fun p hp => h0' _ ?_
      have h2 : 1 < ‖p‖ := by simpa using hp
      rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h2
      rcases h2 with h2 | h2
      · nlinarith [sq_abs p.1, sq_nonneg p.2]
      · nlinarith [sq_abs p.2, sq_nonneg p.1]
    rw [integral_const_mul, ← integral_prod _ hi, ← Measure.volume_eq_prod,
      integral_deriv_sq_add_sq hg h0]
    field_simp
  · intro s hs
    rw [deriv_abelQ hg]
    have h3 : ∫ x in (0 : ℝ)..1, deriv g (c + s + x ^ 2) = 0 :=
      intervalIntegral.integral_zero_ae (.of_forall fun x _ => h0' _ (by nlinarith [sq_nonneg x]))
    rw [h3, mul_zero]

/-- X11.  An Abel transform with prescribed values `v ∈ C_c^∞((0,1))`; the compactness of the support
follows from the inclusion. -/
theorem exists_abel_of_tsupport {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hs' : tsupport v ⊆ Ioo 0 1) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ (∃ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s, s₁ ≤ s → Q s = 0) ∧
      ∀ L ∈ Ioo (0 : ℝ) 1, ∫ a in (0 : ℝ)..π / 2,
        -(2 * L * √(1 - L ^ 2) * Real.sin a) * deriv Q (1 - (1 - L ^ 2) * Real.sin a ^ 2) = v L := by
  obtain ⟨ε, ⟨hε, hε1⟩, hv0⟩ := exists_eq_zero_off hs'
  let g : ℝ → ℝ := fun s => v √s / √s
  have hg : ContDiff ℝ ∞ g := contDiff_comp_sqrt_div hv hε fun x hx => hv0 x (.inl hx)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hg0 (s : ℝ) (h : 1 - ε / 2 ≤ s) : g s = 0 := by
    have h1 : 1 - ε < √s := by
      rw [Real.lt_sqrt (by linarith)]
      nlinarith
    simp only [g]
    rw [hv0 _ (.inr h1), zero_div]
  have hQ := contDiff_abelQ hg
  have hQ' : Continuous (deriv (abelQ g)) := hQ.continuous_deriv (by simp)
  refine ⟨abelQ g, hQ, ⟨1 - ε / 2, ⟨by linarith, by linarith⟩, fun s h => ?_⟩, fun L hL => ?_⟩
  · have h3 : ∫ x in (0 : ℝ)..1, g (s + x ^ 2) = 0 :=
      intervalIntegral.integral_zero_ae
        (.of_forall fun x _ => hg0 _ (by nlinarith [sq_nonneg x]))
    rw [abelQ, h3, mul_zero]
  · have hR0 : 0 ≤ 1 - L ^ 2 := by nlinarith [hL.1, hL.2]
    set R := √(1 - L ^ 2) with hR
    have hR2 : R ^ 2 = 1 - L ^ 2 := Real.sq_sqrt hR0
    have h4 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2)
      (f := fun a => R * Real.cos a) (f' := fun a => R * -Real.sin a)
      (g := fun u => deriv (abelQ g) (L ^ 2 + u ^ 2))
      (fun a _ => (Real.hasDerivAt_cos a).const_mul R) (by fun_prop) (by fun_prop)
    have h5 : ∀ a : ℝ, -(2 * L * R * Real.sin a) *
        deriv (abelQ g) (1 - (1 - L ^ 2) * Real.sin a ^ 2) = 2 * L *
        (((fun u => deriv (abelQ g) (L ^ 2 + u ^ 2)) ∘ fun a => R * Real.cos a) a *
          (R * -Real.sin a)) := by
      intro a
      have h6 : 1 - (1 - L ^ 2) * Real.sin a ^ 2 = L ^ 2 + (R * Real.cos a) ^ 2 := by
        rw [mul_pow, hR2]
        linear_combination (L ^ 2 - 1) * Real.sin_sq_add_cos_sq a
      rw [h6, Function.comp_apply]
      ring
    simp_rw [h5]
    rw [intervalIntegral.integral_const_mul, h4, Real.cos_pi_div_two, Real.cos_zero, mul_zero,
      mul_one, intervalIntegral.integral_symm,
      integral_deriv_abelQ hg1 (fun s h => hg0 s (by linarith)) (sq_nonneg L) (Real.sqrt_nonneg _)
        (by rw [← hR, hR2]; ring)]
    simp only [g]
    rw [Real.sqrt_sq hL.1.le]
    field_simp [hL.1.ne']

set_option linter.unusedVariables false in
/-- X11.  An Abel transform with prescribed values `v ∈ C_c^∞((0,1))`.  This is
`exists_abel_of_tsupport` in the form of the plan. -/
theorem exists_abel {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v)
    (hs' : tsupport v ⊆ Ioo 0 1) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ (∃ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s, s₁ ≤ s → Q s = 0) ∧
      ∀ L ∈ Ioo (0 : ℝ) 1, ∫ a in (0 : ℝ)..π / 2,
        -(2 * L * √(1 - L ^ 2) * Real.sin a) * deriv Q (1 - (1 - L ^ 2) * Real.sin a ^ 2) = v L :=
  exists_abel_of_tsupport hv hs'

end NextOrder.Ex
