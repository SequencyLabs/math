module

public import NextOrder.Sphere.Decay

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! cut-offs and integration by parts -/

theorem exists_cut (d : ℕ) : ∃ (χ : ℕ → Pos d → ℝ) (K : ℝ), (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
    (∀ n x, |χ n x| ≤ 1) ∧ (∀ n x j, |pd (χ n) j x| ≤ K * om x ^ (1 / 2 : ℝ)) ∧
    ∀ x, ∀ᶠ n in Filter.atTop, χ n x = 1 ∧ ∀ j, pd (χ n) j x = 0 := by
  let B : ContDiffBump (0 : Pos d) := ⟨1, 2, one_pos, by norm_num⟩
  have hB : ContDiff ℝ ∞ B := B.contDiff
  have hB' : Continuous (fderiv ℝ B) := hB.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖fderiv ℝ B x‖ ≤ M := (B.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hB'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let c (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hc (n : ℕ) : 0 < c n := by positivity
  let χ (n : ℕ) (x : Pos d) : ℝ := B (c n • x)
  have hpd (n : ℕ) (x : Pos d) (j : Fin d) : pd (χ n) j x = c n * fderiv ℝ B (c n • x) (EuclideanSpace.single j 1) := by
    have h1 : pd (χ n) j x = fderiv ℝ (fun x : Pos d => B (c n • x)) x (EuclideanSpace.single j 1) := rfl
    rw [h1, fderiv_comp_smul]; simp
  refine ⟨χ, M * 2, fun n => hB.comp (contDiff_const_smul _), fun n => B.hasCompactSupport.comp_smul (hc n).ne', fun n x => ?_, fun n x j => ?_, fun x => ?_⟩
  · rw [abs_of_nonneg B.nonneg]; exact B.le_one
  · have h0 := om_pos x
    by_cases hx : ‖c n • x‖ ≤ 2
    · rw [hpd, abs_mul, abs_of_pos (hc n)]
      have h1 : |fderiv ℝ B (c n • x) (EuclideanSpace.single j 1)| ≤ M := by
        have := (fderiv ℝ B (c n • x)).le_of_opNorm_le (hM _) (EuclideanSpace.single j (1 : ℝ))
        simpa using this
      have h2 : c n ≤ 2 * om x ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt h0.le]
        rw [norm_smul, Real.norm_of_nonneg (hc n).le] at hx
        have h3 : c n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        have h4 : (1 + ‖x‖ ^ 2) * om x = 2 := by unfold om; field_simp
        have h5 : (c n * ‖x‖) ^ 2 ≤ 2 ^ 2 := by have := hc n; gcongr
        have h6 : (c n) ^ 2 ≤ 1 := by have := hc n; nlinarith
        have h7 : c n ^ 2 * (1 + ‖x‖ ^ 2) ≤ 5 := by nlinarith
        have h8 : c n ^ 2 * (1 + ‖x‖ ^ 2) * om x ≤ 5 * om x := by gcongr
        nlinarith
      calc _ ≤ (2 * om x ^ (1 / 2 : ℝ)) * M := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · have h1 : fderiv ℝ B (c n • x) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
        have := tsupport_fderiv_subset ℝ h
        rw [B.tsupport_eq] at this
        simpa using this
      rw [hpd, h1]; simp; positivity
  · have h1 : Filter.Tendsto (fun n : ℕ => c n • x) Filter.atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).smul_const x
      simpa [c] using this
    filter_upwards [h1.eventually (Metric.ball_mem_nhds (0 : Pos d) one_pos)] with n hn
    have h2 : (B : Pos d → ℝ) =ᶠ[nhds (c n • x)] 1 := B.eventuallyEq_one_of_mem_ball hn
    refine ⟨h2.eq_of_nhds, fun j => ?_⟩
    rw [hpd, h2.fderiv_eq]; simp

/-- weak derivative relation without growth conditions -/
def LocalGrad (f : Pos d → ℝ) (g : Fin d → Pos d → ℝ) : Prop :=
  LocallyIntegrable f ∧ ∀ (j : Fin d) (φ : Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, pd φ j x * f x = -∫ x, φ x * g j x

theorem LocalGrad.of_weak {f : Pos d → ℝ} {g : Fin d → Pos d → ℝ} (h : IsWeakGradient f g) : LocalGrad f g :=
  ⟨h.memLp.locallyIntegrable (by norm_num), fun j φ hφ hc => h.integral_eq j φ hφ hc⟩

theorem LocalGrad.of_contDiff {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) : LocalGrad f (pd f) := by
  refine ⟨hf.continuous.locallyIntegrable, fun j φ hφ hφc => ?_⟩
  have h1 := (contDiff_pd hφ j).continuous
  have h2 := (contDiff_pd hf j).continuous
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := φ) (g := f) (v := EuclideanSpace.single j 1)
      ((h1.mul hf.continuous).integrable_of_hasCompactSupport ((hφc.fderiv_apply ℝ _).mul_right))
      ((hφ.continuous.mul h2).integrable_of_hasCompactSupport hφc.mul_right)
      ((hφ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hφc.mul_right)
      (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  simp only [pd]
  linarith

theorem ibp {f : Pos d → ℝ} {g G : Fin d → Pos d → ℝ} (hf : LocalGrad f g) (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (h1 : ∀ j, Integrable fun x => om x ^ (1 / 2 : ℝ) * (G j x * f x)) (h2 : ∀ j, Integrable fun x => G j x * g j x)
    (h3 : Integrable fun x => (∑ j, pd (G j) j x) * f x) :
    ∑ j, ∫ x, G j x * g j x = -∫ x, (∑ j, pd (G j) j x) * f x := by
  obtain ⟨χ, K, hχ, hχc, hχ1, hχK, hχe⟩ := exists_cut d
  -- identity for each cut-off
  have hmem (n : ℕ) (j : Fin d) : Integrable fun x => χ n x * (pd (G j) j x * f x) := by
    have := hf.1.integrable_smul_left_of_hasCompactSupport ((hχ n).continuous.mul (contDiff_pd (hG j) j).continuous) (hχc n).mul_right
    exact this.congr (.of_forall fun x => by simp [mul_assoc])
  have hmem2 (n : ℕ) (j : Fin d) : Integrable fun x => pd (χ n) j x * (G j x * f x) := by
    have := hf.1.integrable_smul_left_of_hasCompactSupport ((contDiff_pd (hχ n) j).continuous.mul (hG j).continuous) ((hχc n).fderiv_apply ℝ _).mul_right
    exact this.congr (.of_forall fun x => by simp [mul_assoc])
  have key (n : ℕ) : ∑ j, ∫ x, χ n x * (G j x * g j x) =
      -(∫ x, χ n x * ((∑ j, pd (G j) j x) * f x)) - ∑ j, ∫ x, pd (χ n) j x * (G j x * f x) := by
    have h (j : Fin d) : ∫ x, χ n x * (G j x * g j x) = -(∫ x, χ n x * (pd (G j) j x * f x)) - ∫ x, pd (χ n) j x * (G j x * f x) := by
      have := hf.2 j (fun x => χ n x * G j x) ((hχ n).mul (hG j)) (hχc n).mul_right
      have e (x : Pos d) : pd (fun x => χ n x * G j x) j x * f x = χ n x * (pd (G j) j x * f x) + pd (χ n) j x * (G j x * f x) := by
        rw [pd_mul ((hχ n).differentiable (by simp) x) ((hG j).differentiable (by simp) x)]; ring
      simp_rw [e] at this
      rw [integral_add (hmem n j) (hmem2 n j)] at this
      simp_rw [← mul_assoc] at this ⊢
      linarith
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ fun j _ => hmem n j]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- limits
  have lim {F : Pos d → ℝ} (hF : Integrable F) : Filter.Tendsto (fun n => ∫ x, χ n x * F x) Filter.atTop (nhds (∫ x, F x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |F x|) (fun n => (hχ n).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable) hF.abs
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 n x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχe x] with n hn
      rw [hn.1, one_mul]
  have lim2 (j : Fin d) : Filter.Tendsto (fun n => ∫ x, pd (χ n) j x * (G j x * f x)) Filter.atTop (nhds 0) := by
    rw [← integral_zero (Pos d) ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun x => K * |om x ^ (1 / 2 : ℝ) * (G j x * f x)|) (fun n => (hmem2 n j).aestronglyMeasurable) ((h1 j).abs.const_mul K)
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul (om x ^ (1 / 2 : ℝ)), abs_of_pos (Real.rpow_pos_of_pos (om_pos x) _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hχK n x j) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχe x] with n hn
      rw [hn.2, zero_mul]
  have L := tendsto_finsetSum Finset.univ fun j _ => lim (h2 j)
  have R := (lim h3).neg.sub (tendsto_finsetSum Finset.univ fun j _ => lim2 j)
  simp only [Finset.sum_const_zero, sub_zero] at R
  exact tendsto_nhds_unique (L.congr key) R

end NextOrder.Sphere
