import Results.Wall.Defs

/-! Package A35, helper: `(1 + 2αt + γt²)^(-1/2)` as a holomorphic function of `t` with values in
the continuous functions of `(α, γ)`. -/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace Results.Wall.MovedPot

/-- The range of the parameters `(α, γ)`. -/
abbrev Box : Type := ↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (0 : ℝ) 1)

/-- The coordinate `α` as a continuous function. -/
def alC : C(Box, ℂ) := ⟨fun p => ((p.1 : ℝ) : ℂ), by fun_prop⟩

/-- The coordinate `γ` as a continuous function. -/
def gaC : C(Box, ℂ) := ⟨fun p => ((p.2 : ℝ) : ℂ), by fun_prop⟩

/-- `2αt + γt²`. -/
def zf (t : ℂ) : C(Box, ℂ) := (2 * t) • alC + t ^ 2 • gaC

/-- Pointwise bound for `zf`. -/
theorem norm_zf_apply_le (t : ℂ) (p : Box) : ‖zf t p‖ ≤ 2 * ‖t‖ + ‖t‖ ^ 2 := by
  have h1 : |(p.1 : ℝ)| ≤ 1 := abs_le.2 p.1.2
  have h2 : |(p.2 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [p.2.2.1], p.2.2.2⟩
  have e : zf t p = 2 * t * ((p.1 : ℝ) : ℂ) + t ^ 2 * ((p.2 : ℝ) : ℂ) := rfl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
    exact mul_le_of_le_one_right (by positivity) h1
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) h2

/-- `zf` is small for small `t`. -/
theorem norm_zf_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) : ‖zf t‖ ≤ 9 / 16 := by
  refine (ContinuousMap.norm_le _ (by norm_num)).2 fun p => (norm_zf_apply_le t p).trans ?_
  nlinarith [norm_nonneg t]

/-- The binomial coefficients of `(1 + z)^(-1/2)`. -/
def cf (m : ℕ) : ℂ := Ring.choose (-(1 / 2) : ℂ) m

/-- The binomial coefficients are summable against a geometric factor. -/
theorem summable_cf : Summable fun m => ‖cf m‖ * (9 / 16 : ℝ) ^ m := by
  have hr : ((9 / 16 : NNReal) : ENNReal) < (binomialSeries ℂ (-(1 / 2) : ℂ)).radius := by
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    norm_num
  have h := (binomialSeries ℂ (-(1 / 2) : ℂ)).summable_norm_mul_pow hr
  refine h.congr fun m => ?_
  have e : ‖binomialSeries ℂ (-(1 / 2) : ℂ) m‖ = ‖cf m‖ :=
    FormalMultilinearSeries.ofScalars_norm (𝕜 := ℂ) ℂ _ _
  rw [e]
  norm_num

/-- The function `(1 + zf t)^(-1/2)`. -/
def kf (t : ℂ) : C(Box, ℂ) := ∑' m, cf m • zf t ^ m

/-- The norm of a term of the series. -/
theorem norm_term_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (m : ℕ) :
    ‖cf m • zf t ^ m‖ ≤ ‖cf m‖ * (9 / 16 : ℝ) ^ m := by
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
  rw [show (zf t ^ m) p = zf t p ^ m from rfl, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((zf t).norm_coe_le_norm p).trans (norm_zf_le ht)) m

/-- The series is holomorphic. -/
theorem differentiableOn_kf : DifferentiableOn ℂ kf (Metric.ball 0 (1 / 4)) := by
  refine Complex.differentiableOn_tsum_of_summable_norm summable_cf (fun m => ?_) Metric.isOpen_ball
    fun m t ht => norm_term_le (mem_ball_zero_iff.1 ht).le m
  have h : Differentiable ℂ zf := by
    unfold zf
    fun_prop
  exact ((h.pow m).const_smul (cf m)).differentiableOn

/-- The values of the series. -/
theorem kf_apply {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (p : Box) :
    kf t p = (1 + zf t p) ^ (-(1 / 2) : ℂ) := by
  have hs : Summable fun m => cf m • zf t ^ m :=
    Summable.of_norm_bounded summable_cf (norm_term_le ht)
  have h1 : HasSum (fun m => (cf m • zf t ^ m) p) (kf t p) :=
    hs.hasSum.map (ContinuousMap.evalCLM ℂ p) (ContinuousMap.evalCLM ℂ p).continuous
  have hz : zf t p ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff]
    exact ((zf t).norm_coe_le_norm p).trans_lt ((norm_zf_le ht).trans_lt (by norm_num))
  have h2 := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2))).hasSum hz
  rw [zero_add] at h2
  refine h1.unique (h2.congr_fun fun m => ?_)
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate]
  rfl

end Results.Wall.MovedPot
