module

public import NextOrder.Fourth.Rods.ToolsFilter

/-!
# A kernel is an entire function of exponential type (R0')

`osc φ z = ∫ φ(t) e^{itz} dt` for `φ ∈ C_c^∞(ℝ)` is entire, and
`|osc φ (x+iσ)| ≤ C e^m / (1+x²)`, where `m` is the maximum of `-tσ` on the support of `φ`
(`osc_bound`; two integrations by parts).  For a kernel `κ` with `k = κ^` one has
`κ(s) e^{iSs} = osc φ s` with `φ(t) = k(t-S)/(2π)` (`exists_osc`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff

namespace NextOrder.Fourth.Rods

namespace R4

/-- `∫ φ(t) e^{itz} dt`. -/
def osc (φ : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t : ℝ, φ t * cexp (I * t * z)

variable {φ : ℝ → ℂ}

theorem norm_cexp_le (t : ℝ) (z : ℂ) : ‖cexp (I * t * z)‖ ≤ Real.exp (|t| * ‖z‖) := by
  refine (Complex.norm_exp_le_exp_norm _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]

theorem norm_cexp_line (t x σ : ℝ) : ‖cexp (I * t * (x + σ * I))‖ = Real.exp (-(t * σ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem integrable_mul_cexp (hφ : Continuous φ) (hc : HasCompactSupport φ) (z : ℂ) :
    Integrable fun t : ℝ => φ t * cexp (I * t * z) :=
  (by fun_prop : Continuous fun t : ℝ => φ t * cexp (I * t * z)).integrable_of_hasCompactSupport
    hc.mul_right

/-- `osc φ` is entire. -/
theorem osc_differentiable (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Differentiable ℂ (osc φ) := fun z₀ => by
  have hb : Integrable fun t : ℝ => ‖φ t‖ * (|t| * Real.exp (|t| * (‖z₀‖ + 1))) :=
    (by fun_prop : Continuous fun t : ℝ =>
      ‖φ t‖ * (|t| * Real.exp (|t| * (‖z₀‖ + 1)))).integrable_of_hasCompactSupport
      hc.norm.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z₀)
    (F := fun z (t : ℝ) => φ t * cexp (I * t * z))
    (F' := fun z (t : ℝ) => φ t * (cexp (I * t * z) * (I * t)))
    (bound := fun t : ℝ => ‖φ t‖ * (|t| * Real.exp (|t| * (‖z₀‖ + 1))))
    (Metric.ball_mem_nhds z₀ one_pos) (.of_forall fun z => ?_) (integrable_mul_cexp hφ hc z₀)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t z hz => ?_) hb
    (.of_forall fun t z _ => ?_)).2.differentiableAt
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      have h2 := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at h2
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_comm |t|]
    gcongr
    exact (norm_cexp_le t z).trans (by gcongr)
  · have h1 : HasDerivAt (fun z : ℂ => I * t * z) (I * t) z := by
      simpa using (hasDerivAt_id z).const_mul (I * (t : ℂ))
    exact h1.cexp.const_mul (φ t)

/-- Integration by parts. -/
theorem osc_deriv (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : ℂ) :
    osc (deriv φ) z = -(I * z) * osc φ z := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (I * t * z)) (cexp (I * t * z) * (I * z)) t :=
    fun t => by
      have h2 : HasDerivAt (fun w : ℂ => I * w * z) (I * z) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul I).mul_const z
      exact h2.cexp.comp_ofReal
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have h3 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (u' := deriv φ)
    (v := fun t : ℝ => cexp (I * t * z)) (v' := fun t : ℝ => cexp (I * t * z) * (I * z))
    (fun t _ => (hφ.differentiable (by simp) t).hasDerivAt) (fun t _ => h1 t)
    (((integrable_mul_cexp hφ.continuous hc z).mul_const (I * z)).congr
      (.of_forall fun t => by simp only [Pi.mul_apply]; ring))
    (integrable_mul_cexp hd hc.deriv z) (integrable_mul_cexp hφ.continuous hc z)
  have h4 : osc (deriv φ) z = -∫ t : ℝ, φ t * (cexp (I * t * z) * (I * z)) := by
    rw [h3, neg_neg, osc]
  rw [h4, osc, ← integral_const_mul, ← integral_neg]
  exact integral_congr_ae (.of_forall fun t => by ring)

/-- The size of the integral, without cancellation. -/
theorem norm_osc_le (hφ : Continuous φ) (hc : HasCompactSupport φ) {x σ m : ℝ}
    (hm : tsupport φ ⊆ {t | -(t * σ) ≤ m}) :
    ‖osc φ (x + σ * I)‖ ≤ (∫ t, ‖φ t‖) * Real.exp m := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hφ.integrable_of_hasCompactSupport hc).norm.mul_const _) (.of_forall fun t => ?_)
  rw [norm_mul, norm_cexp_line]
  by_cases h : t ∈ tsupport φ
  · gcongr
    exact hm h
  · simp [image_eq_zero_of_notMem_tsupport h]

/-- **The bound on horizontal lines.** -/
theorem osc_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C, 0 ≤ C ∧ ∀ x σ m : ℝ, tsupport φ ⊆ {t | -(t * σ) ≤ m} →
      ‖osc φ (x + σ * I)‖ ≤ C * Real.exp m * (1 + x ^ 2)⁻¹ := by
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 hφ1).2
  refine ⟨(∫ t, ‖φ t‖) + ∫ t, ‖deriv (deriv φ) t‖, by positivity, fun x σ m hm => ?_⟩
  have h1 := norm_osc_le hφ.continuous hc (x := x) hm
  have hs : tsupport (deriv (deriv φ)) ⊆ tsupport φ :=
    tsupport_deriv_subset.trans tsupport_deriv_subset
  have h2 := norm_osc_le hφ2.continuous hc.deriv.deriv (x := x) (hs.trans hm)
  rw [osc_deriv hφ1 hc.deriv, osc_deriv hφ hc, ← mul_assoc, norm_mul] at h2
  have h3 : ‖-(I * ((x : ℂ) + σ * I)) * -(I * ((x : ℂ) + σ * I))‖ = x ^ 2 + σ ^ 2 := by
    rw [neg_mul_neg, norm_mul, norm_mul, norm_I, one_mul, ← sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I]
  rw [h3] at h2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h4 : 0 ≤ σ ^ 2 * ‖osc φ (x + σ * I)‖ := by positivity
  linarith

/-- A kernel times `e^{iSs}` is `osc φ` for a function `φ ∈ C_c^∞` with support in
`[S-δ, S+δ]`. -/
theorem exists_osc {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Icc (S - δ) (S + δ) ∧
      ∀ s : ℝ, osc φ s = (κ s : ℂ) * cexp (I * S * s) := by
  obtain ⟨k, hk, hhat, -, -⟩ := hκ.smoother hκ.pos
  have he := Op.kapOf_eq_of_hatR hκ.band.cont hκ.band.integrable hk hhat
  have hs : tsupport (fun t : ℝ => (2 * Real.pi : ℂ)⁻¹ * (k (t - S) : ℂ)) ⊆
      Icc (S - δ) (S + δ) := by
    refine closure_minimal (fun t ht => ?_) isClosed_Icc
    by_contra h
    refine ht ?_
    have h1 : δ ≤ |t - S| := by
      by_contra h2
      have h3 := abs_lt.1 (not_le.1 h2)
      exact h ⟨by linarith, by linarith⟩
    simp [hk.supp _ h1]
  refine ⟨fun t => (2 * Real.pi : ℂ)⁻¹ * (k (t - S) : ℂ),
    contDiff_const.mul (hk.contDiff_ofReal.comp (contDiff_id.sub contDiff_const)),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs, hs, fun s => ?_⟩
  rw [he, Op.kapOf_eq_osc hk, osc, mul_assoc, ← integral_mul_const, ← integral_const_mul,
    ← integral_sub_right_eq_self (fun t : ℝ => (2 * Real.pi : ℂ)⁻¹ *
      ((k t : ℂ) * cexp (I * ((t * s : ℝ) : ℂ)) * cexp (I * S * s))) S]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [mul_assoc (k (t - S) : ℂ), ← Complex.exp_add, mul_assoc]
  congr 3
  push_cast
  ring

end R4

open R4 in
/-- **R0'.**  A kernel is the restriction of an entire function of exponential type `δ`. -/
theorem kernel_entire {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) : ∃ Ψ : ℂ → ℂ, Differentiable ℂ Ψ ∧
    (∀ x : ℝ, Ψ x = κ x) ∧ ∃ C, 0 ≤ C ∧ ∀ x σ : ℝ,
      ‖Ψ (x + σ * I)‖ ≤ C * Real.exp (δ * |σ|) * (1 + x ^ 2)⁻¹ := by
  obtain ⟨φ, hφ, hc, hs, he⟩ := exists_osc hκ 0
  obtain ⟨C, hC, hb⟩ := osc_bound hφ hc
  refine ⟨osc φ, osc_differentiable hφ.continuous hc, fun x => by simp [he], C, hC,
    fun x σ => hb x σ _ (hs.trans fun t ht => ?_)⟩
  have h1 : |t| ≤ δ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc -(t * σ) ≤ |t * σ| := neg_le_abs _
    _ = |t| * |σ| := abs_mul t σ
    _ ≤ δ * |σ| := by gcongr

end NextOrder.Fourth.Rods
