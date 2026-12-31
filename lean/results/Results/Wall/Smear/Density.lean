import Results.Wall.Smear.Laplacian

/-! The smearing function exists; `ς` and `s = ς * ς` are radial densities. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ContDiff Convolution
open D69N (E3)

noncomputable section

namespace Results.Wall.Sm

/-- There is a smearing function for every `η ∈ (0, 1]`. -/
theorem exists_smear' {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : ∃ σ : Smear, σ.η = η := by
  set b : E3 → ℝ := fun x => Real.smoothTransition ((η / 2) ^ 2 - ‖x‖ ^ 2) with hb
  have hbs : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hbp : ∀ x, ‖x‖ < η / 2 → 0 < b x := fun x hx =>
    Real.smoothTransition.pos_of_pos (by
      have := pow_lt_pow_left₀ hx (norm_nonneg x) two_ne_zero
      linarith)
  have hbz : ∀ x, η / 2 ≤ ‖x‖ → b x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by
      have := pow_le_pow_left₀ (by positivity) hx 2
      linarith)
  have hbc : HasCompactSupport b :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E3) (η / 2)) fun x hx => hbz x (by
      rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)
  have hI : 0 < ∫ x, b x :=
    hbs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hbc
      (fun x => Real.smoothTransition.nonneg _) (x := 0)
      (hbp 0 (by rw [norm_zero]; positivity)).ne'
  refine ⟨⟨η, fun x => (∫ y, b y)⁻¹ * b x, h0, h1, contDiff_const.mul hbs, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro x y h
    simp only [hb, h]
  · intro x hx
    exact mul_pos (inv_pos.2 hI) (hbp x hx)
  · intro x hx
    simp only [hbz x hx, mul_zero]
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

variable (σ : Smear)

/-- `ς` is a radial density. -/
theorem rad_vs : Rad (σ.η / 2) σ.ς :=
  ⟨half_pos σ.η0, σ.smooth, σ.radial, σ.zero⟩

/-- `ς` is nonnegative. -/
theorem vs_nonneg (x : E3) : 0 ≤ σ.ς x := by
  rcases lt_or_ge ‖x‖ (σ.η / 2) with h | h
  · exact (σ.pos x h).le
  · exact (σ.zero x h).ge

/-- `s` as a convolution. -/
theorem s_eq_conv : σ.s = (σ.ς ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ.ς) := by
  funext x
  rw [convolution_def]
  rfl

/-- `s` is smooth. -/
theorem s_smooth : ContDiff ℝ ∞ σ.s := by
  rw [s_eq_conv]
  exact (rad_vs σ).compact.contDiff_convolution_right _
    σ.smooth.continuous.locallyIntegrable σ.smooth

/-- `s` is nonnegative. -/
theorem s_nonneg (x : E3) : 0 ≤ σ.s x :=
  integral_nonneg fun y => mul_nonneg (vs_nonneg σ y) (vs_nonneg σ _)

/-- `s` has integral one. -/
theorem s_integral : ∫ x, σ.s x = 1 := by
  rw [s_eq_conv, integral_convolution _ (rad_vs σ).integrable (rad_vs σ).integrable,
    σ.int]
  simp

/-- `s` vanishes outside the ball of radius `η`. -/
theorem s_zero (x : E3) (hx : σ.η ≤ ‖x‖) : σ.s x = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  simp only [Pi.zero_apply]
  rcases lt_or_ge ‖y‖ (σ.η / 2) with h | h
  · have : σ.η / 2 ≤ ‖x - y‖ := by
      have := norm_sub_norm_le x y
      linarith
    rw [σ.zero _ this, mul_zero]
  · rw [σ.zero _ h, zero_mul]

/-- `s` is positive inside the ball of radius `η`. -/
theorem s_pos (x : E3) (hx : ‖x‖ < σ.η) : 0 < σ.s x := by
  have hc : Continuous fun y => σ.ς y * σ.ς (x - y) :=
    σ.smooth.continuous.mul (σ.smooth.continuous.comp (by fun_prop))
  have h2 : ‖(1 / 2 : ℝ) • x‖ < σ.η / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h3 : x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x := by module
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (rad_vs σ).compact.mul_right
    (fun y => mul_nonneg (vs_nonneg σ y) (vs_nonneg σ _)) (x := (1 / 2 : ℝ) • x) ?_
  rw [h3]
  exact (mul_pos (σ.pos _ h2) (σ.pos _ h2)).ne'

/-- `s` is radial. -/
theorem s_radial (x y : E3) (h : ‖x‖ = ‖y‖) : σ.s x = σ.s y := by
  let O : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (x - y))ᗮ.reflection
  have hO : O x = y := Submodule.reflection_sub h
  have hp : MeasurePreserving O volume volume := O.measurePreserving
  symm
  unfold Smear.s
  rw [← hp.integral_comp O.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [σ.radial (O z) z (O.norm_map z), ← hO, ← map_sub,
    σ.radial (O (x - z)) (x - z) (O.norm_map _)]

/-- `s` is a radial density. -/
theorem rad_s : Rad σ.η σ.s :=
  ⟨σ.η0, s_smooth σ, s_radial σ, s_zero σ⟩

/-- The potential of a radial function is even. -/
theorem pot_neg {ρ : E3 → ℝ} (h : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) (x : E3) :
    pot ρ (-x) = pot ρ x := by
  unfold pot
  rw [← integral_neg_eq_self (fun y => ρ y * (1 / ‖x - y‖)) volume]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [h (-y) y (norm_neg y), ← norm_neg (-x - y)]
  congr 3
  abel

end Results.Wall.Sm
