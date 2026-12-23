module

public import NextOrder.Locality.Whole

/-!
# Smooth densities, and local properties of weak gradients

* a `C¹` function has its gradient as weak gradient, without any condition at infinity;
* `∫_Q |∇√(u²)|² = ∫_Q |∇u|²` for smooth `u ≥ 0`;
* weak gradients are local: if two functions agree on an open set, so do their weak gradients.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Loc

variable {d : ℕ}

theorem continuous_pd {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin d) : Continuous (pd u j) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_gradSq {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (gradSq u) :=
  continuous_finsetSum _ fun j _ => (continuous_pd hu j).pow 2

/-- A continuous function is in `L²` on compact sets. -/
theorem memLp_two_of_continuous {f : Pos d → ℝ} (hf : Continuous f) (K : Set (Pos d))
    (hK : IsCompact K) : MemLp f 2 (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict K : Measure (Pos d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_restrict_of_forall_mem hK.measurableSet hC)

theorem continuous_pd_one {u : Pos d → ℝ} (hu : ContDiff ℝ 1 u) (j : Fin d) :
    Continuous (pd u j) := (hu.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The gradient of a `C¹` function is its weak gradient. -/
theorem isLocWeakGradient_of_contDiff_one {u : Pos d → ℝ} (hu : ContDiff ℝ 1 u) :
    IsLocWeakGradient u (pd u) where
  memLp := memLp_two_of_continuous hu.continuous
  memLp_grad j := memLp_two_of_continuous (continuous_pd_one hu j)
  integral_eq j φ hφ hc := by
    have h1 := continuous_pd hφ j
    have h2 := continuous_pd_one hu j
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((h1.smul hu.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ _).smul_right))
      ((hφ.continuous.smul h2).integrable_of_hasCompactSupport hc.smul_right)
      ((hφ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_right)
      (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)

/-- The gradient of a smooth function is its weak gradient. -/
theorem isLocWeakGradient_of_contDiff {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsLocWeakGradient u (pd u) := isLocWeakGradient_of_contDiff_one (hu.of_le (by simp))

theorem sum_enorm_pd (u : Pos d → ℝ) (x : Pos d) :
    ∑ j, ‖pd u j x‖ₑ ^ 2 = ENNReal.ofReal (gradSq u x) := by
  rw [gradSq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun j _ => by rw [← ofReal_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The gradient energy of `u²` on a set is the integral of `|∇u|²`; `C¹` functions. -/
theorem gradOn_sq_one {Q : Set (Pos d)} {u : Pos d → ℝ} (hu : ContDiff ℝ 1 u)
    (h0 : ∀ x, 0 ≤ u x) :
    gradOn Q (fun x => u x ^ 2) = ∫⁻ x in Q, ENNReal.ofReal (gradSq u x) := by
  have h : IsLocWeakGradient (fun x => √(u x ^ 2)) (pd u) := by
    simp_rw [Real.sqrt_sq (h0 _)]
    exact isLocWeakGradient_of_contDiff_one hu
  rw [gradOn_eq h, ← lintegral_finsetSum _ fun j _ =>
    ((continuous_pd_one hu j).measurable.eNorm.pow_const 2)]
  exact lintegral_congr fun x => sum_enorm_pd u x

/-- The gradient energy of `u²` on a set is the integral of `|∇u|²`. -/
theorem gradOn_sq {Q : Set (Pos d)} {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (h0 : ∀ x, 0 ≤ u x) :
    gradOn Q (fun x => u x ^ 2) = ∫⁻ x in Q, ENNReal.ofReal (gradSq u x) :=
  gradOn_sq_one (hu.of_le (by simp)) h0

/-- The tail of `u²`. -/
theorem tailOn_sq {Q : Set (Pos d)} {R : ℝ} {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u)
    (h0 : ∀ x, 0 ≤ u x) : tailOn Q R (fun x => u x ^ 2) =
      (∫⁻ x in Q ∩ {x | R / 2 < ‖x‖}, ENNReal.ofReal (gradSq u x)) +
        ∫⁻ x in Q ∩ {x | R / 2 < ‖x‖}, ENNReal.ofReal (u x ^ 2 / R ^ 2) := by
  have h : IsLocWeakGradient (fun x => √(u x ^ 2)) (pd u) := by
    simp_rw [Real.sqrt_sq (h0 _)]
    exact isLocWeakGradient_of_contDiff hu
  rw [tailOn_eq h, ← lintegral_finsetSum _ fun j _ =>
    ((continuous_pd hu j).measurable.eNorm.pow_const 2)]
  congr 1
  exact lintegral_congr fun x => sum_enorm_pd u x

/-- `√ρ` is smooth for a smooth, strictly positive `ρ`. -/
theorem contDiff_sqrt {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) :
    ContDiff ℝ ∞ fun x => √(ρ x) := hρ.sqrt fun x => (h0 x).ne'

/-- Weak gradients are local. -/
theorem IsLocWeakGradient.ae_eq_on {f f' : Pos d → ℝ} {G G' : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient f G) (h' : IsLocWeakGradient f' G') {U : Set (Pos d)} (hU : IsOpen U)
    (hf : ∀ᵐ x, x ∈ U → f x = f' x) (j : Fin d) : ∀ᵐ x, x ∈ U → G j x = G' j x := by
  have l1 := locallyIntegrable_of_loc (h.memLp_grad j)
  have l2 := locallyIntegrable_of_loc (h'.memLp_grad j)
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => G j x - G' j x) ((l1.sub l2).locallyIntegrableOn U) fun φ hφ hc hs => by
      simp_rw [smul_sub]
      rw [integral_sub (integrable_test_mul hφ.continuous hc (h.memLp_grad j))
        (integrable_test_mul hφ.continuous hc (h'.memLp_grad j)), sub_eq_zero]
      refine neg_injective ((h.integral_eq j φ hφ hc).symm.trans
        (Eq.trans (integral_congr_ae ?_) (h'.integral_eq j φ hφ hc)))
      filter_upwards [hf] with x hx
      by_cases hxU : x ∈ U
      · rw [hx hxU]
      · have h1 : x ∉ tsupport φ := fun h2 => hxU (hs h2)
        have h2 : fderiv ℝ φ x = 0 := by
          by_contra h3
          exact h1 (support_fderiv_subset ℝ h3)
        rw [h2]; simp
  filter_upwards [key] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)

end NextOrder.Loc
