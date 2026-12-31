import Results.DiluteGas.Defs
import D69N.Foundations.Cutoff

/-! Cutting off a smooth real state far away changes its energy as little as we like. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv cutoff)

noncomputable section

namespace Results.DiluteGas.Gauss

variable {N : ℕ} {g : Pos N → ℝ}

/-- A directional derivative of a real function, complexified. -/
theorem partialDeriv_real (hg : Differentiable ℝ g) (j : Fin N) (a : Fin 3) (x : Pos N) :
    partialDeriv (fun x => (g x : ℂ)) j a x = ((fderiv ℝ g x (unit (j, a)) : ℝ) : ℂ) := by
  have h' : HasFDerivAt (fun x => (g x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hg x).hasFDerivAt
  rw [partialDeriv, h'.fderiv]
  rfl

theorem kinS_real (hg : Differentiable ℝ g) (B : Finset (Fin N)) :
    kinS B (fun x => (g x : ℂ)) = ∑ j ∈ B, ∑ a, ∫ x, (fderiv ℝ g x (unit (j, a))) ^ 2 := by
  simp only [kinS, partialDeriv_real hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem cutoff_tendsto_one (x : Pos N) :
    Tendsto (fun n : ℕ => cutoff N (n + 1) x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  have hn' : ‖x‖ ≤ (n : ℝ) + 1 :=
    (Nat.le_ceil ‖x‖).trans ((Nat.cast_le.2 hn).trans (by linarith))
  exact (D69N.cutoff_eq_one N (by positivity) x fun j => (norm_le_pi_norm x j).trans hn').symm

/-- Dominated convergence for a weight with a cutoff. -/
theorem tendsto_weight_cutoff {F : Pos N → ℝ} (hF : Integrable F) :
    Tendsto (fun n : ℕ => ∫ x, F x * cutoff N (n + 1) x ^ 2) atTop (𝓝 (∫ x, F x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖) (fun n => ?_) hF.norm
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact hF.aestronglyMeasurable.mul
      ((D69N.cutoff_contDiff' N _).continuous.pow 2).aestronglyMeasurable
  · have h := D69N.cutoff_mem_Icc' N ((n : ℝ) + 1) x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (cutoff N ((n : ℝ) + 1) x))]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h.1 h.2)
  · simpa using ((cutoff_tendsto_one x).pow 2).const_mul (F x)

/-- The kinetic term of one coordinate of the cut off function converges. -/
theorem tendsto_kin_cutoff (hg : ContDiff ℝ ∞ g) (h2 : Integrable fun x => g x ^ 2)
    (j : Fin N) (a : Fin 3) (hd : Integrable fun x => (fderiv ℝ g x (unit (j, a))) ^ 2) :
    Tendsto (fun n : ℕ => ∫ x, (fderiv ℝ (fun x => cutoff N (n + 1) x * g x) x
        (unit (j, a))) ^ 2) atTop (𝓝 (∫ x, (fderiv ℝ g x (unit (j, a))) ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := D69N.exists_cutoff_deriv_bound
  have hg' : Differentiable ℝ g := hg.differentiable (by simp)
  have hχ : ∀ R, Differentiable ℝ (cutoff N R) := fun R =>
    (D69N.cutoff_contDiff' N R).differentiable (by simp)
  have hC' : ∀ (n : ℕ) x, |fderiv ℝ (cutoff N (n + 1)) x (unit (j, a))| ≤ C / (n + 1) := by
    intro n x
    have h := hC N ((n : ℝ) + 1) (by positivity) x j a
    rwa [partialDeriv_real (hχ _), Complex.norm_real, Real.norm_eq_abs] at h
  have hprod : ∀ (n : ℕ) x, fderiv ℝ (fun x => cutoff N (n + 1) x * g x) x (unit (j, a))
      = cutoff N (n + 1) x * fderiv ℝ g x (unit (j, a))
        + g x * fderiv ℝ (cutoff N (n + 1)) x (unit (j, a)) := by
    intro n x
    rw [fderiv_fun_mul (hχ _ x) (hg' x)]
    rfl
  have hmeas : ∀ f : Pos N → ℝ, ContDiff ℝ ∞ f →
      Continuous fun x => fderiv ℝ f x (unit (j, a)) := fun f hf =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbd : Integrable fun x =>
      2 * (fderiv ℝ g x (unit (j, a))) ^ 2 + 2 * C ^ 2 * g x ^ 2 :=
    (hd.const_mul 2).add (h2.const_mul _)
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hbd
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact ((hmeas _ ((D69N.cutoff_contDiff' N _).mul hg)).pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _), hprod]
    have hχ1 := D69N.cutoff_mem_Icc' N ((n : ℝ) + 1) x
    set D := fderiv ℝ g x (unit (j, a))
    set e := fderiv ℝ (cutoff N (n + 1)) x (unit (j, a))
    have he : |e| ≤ C := (hC' n x).trans
      (div_le_self hC0 (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    have h3 : (cutoff N (n + 1) x * D) ^ 2 ≤ D ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hχ1.1 hχ1.2)
    have h4 : (g x * e) ^ 2 ≤ C ^ 2 * g x ^ 2 := by
      rw [mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) he 2
    nlinarith [sq_nonneg (cutoff N (n + 1) x * D - g x * e)]
  · simp only [hprod]
    have h0 : Tendsto (fun n : ℕ => fderiv ℝ (cutoff N (n + 1)) x (unit (j, a))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => by simpa using hC' n x) ?_
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    have := ((cutoff_tendsto_one x).mul_const (fderiv ℝ g x (unit (j, a)))).add
      (h0.const_mul (g x))
    simpa using this.pow 2

/-- The normalised cut off state. -/
theorem exists_compact_state (hg : ContDiff ℝ ∞ g) (h2 : Integrable fun x => g x ^ 2)
    (h1 : ∫ x, g x ^ 2 = 1)
    (hd : ∀ j a, Integrable fun x => (fderiv ℝ g x (unit (j, a))) ^ 2)
    {W : Pos N → ℝ} (hW : Integrable fun x => W x * g x ^ 2) (h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Pos N → ℂ, Unit1 ψ ∧ Integrable (fun x => W x * ‖ψ x‖ ^ 2) ∧
      en h W Finset.univ ψ ≤ en h W Finset.univ (fun x => (g x : ℂ)) + δ := by
  have hg' : Differentiable ℝ g := hg.differentiable (by simp)
  set f : ℕ → Pos N → ℝ := fun n x => cutoff N (n + 1) x * g x with hf
  have hfs : ∀ n, ContDiff ℝ ∞ (f n) := fun n => (D69N.cutoff_contDiff' N _).mul hg
  set m : ℕ → ℝ := fun n => ∫ x, f n x ^ 2 with hm
  have hfsq : ∀ (n : ℕ) (F : Pos N → ℝ),
      (fun x => F x * f n x ^ 2) = fun x => F x * g x ^ 2 * cutoff N (n + 1) x ^ 2 := by
    intro n F
    funext x
    simp only [hf]
    ring
  have hmt : Tendsto m atTop (𝓝 1) := by
    have := tendsto_weight_cutoff h2
    rw [h1] at this
    refine this.congr fun n => integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hf]; ring
  have hpt : Tendsto (fun n => ∫ x, W x * f n x ^ 2) atTop (𝓝 (∫ x, W x * g x ^ 2)) := by
    simpa only [hfsq] using tendsto_weight_cutoff hW
  have hkt : Tendsto (fun n => ∑ j, ∑ a, ∫ x, (fderiv ℝ (f n) x (unit (j, a))) ^ 2) atTop
      (𝓝 (∑ j, ∑ a, ∫ x, (fderiv ℝ g x (unit (j, a))) ^ 2)) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ =>
      tendsto_kin_cutoff hg h2 j a (hd j a)
  have htot := ((hkt.const_mul (h ^ 2)).add hpt).div hmt one_ne_zero
  have hlim : en h W Finset.univ (fun x => (g x : ℂ))
      = h ^ 2 * (∑ j, ∑ a, ∫ x, (fderiv ℝ g x (unit (j, a))) ^ 2) + ∫ x, W x * g x ^ 2 := by
    rw [en, kinS_real hg']
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_one, ← hlim] at htot
  obtain ⟨n, hn, hmn⟩ := ((htot.eventually_le_const (lt_add_of_pos_right _ hδ)).and
    (hmt.eventually_const_lt zero_lt_one)).exists
  set c : ℝ := (√(m n))⁻¹ with hc
  have hc2 : c ^ 2 = (m n)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hmn.le]
  set F : Pos N → ℝ := fun x => c * f n x with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_const.mul (hfs n)
  have hnorm : ∀ x, ‖(F x : ℂ)‖ ^ 2 = (m n)⁻¹ * f n x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hF, mul_pow, hc2]
  have hfcs : HasCompactSupport (f n) :=
    (D69N.cutoff_hasCompactSupport N (by positivity : (0 : ℝ) < n + 1)).mul_right
  have hFcs : HasCompactSupport fun x => (F x : ℂ) :=
    (hfcs.mul_left (f := fun _ => c)).comp_left Complex.ofReal_zero
  refine ⟨fun x => (F x : ℂ), ⟨⟨Complex.ofRealCLM.contDiff.comp hFs, hFcs⟩, ?_⟩, ?_, ?_⟩
  · simp only [hnorm, integral_const_mul]
    exact inv_mul_cancel₀ hmn.ne'
  · have hWf : Integrable fun x => W x * f n x ^ 2 := by
      rw [hfsq]
      refine hW.mul_bdd (c := 1)
        ((D69N.cutoff_contDiff' N _).continuous.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have hχ := D69N.cutoff_mem_Icc' N ((n : ℝ) + 1) x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ hχ.1 hχ.2
    refine (hWf.const_mul (m n)⁻¹).congr (ae_of_all _ fun x => ?_)
    simp only [hnorm]; ring
  · refine le_trans (le_of_eq ?_) hn
    have hkin : kinS Finset.univ (fun x => (F x : ℂ))
        = (m n)⁻¹ * ∑ j, ∑ a, ∫ x, (fderiv ℝ (f n) x (unit (j, a))) ^ 2 := by
      rw [kinS_real (hFs.differentiable (by simp)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (fderiv ℝ (fun y => c * f n y) x (unit (j, a))) ^ 2 = _
      rw [fderiv_const_mul (((hfs n).differentiable (by simp)) x), smul_apply, smul_eq_mul,
        mul_pow, hc2]
    have hpot : ∫ x, W x * ‖(F x : ℂ)‖ ^ 2 = (m n)⁻¹ * ∫ x, W x * f n x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hnorm]; ring
    rw [en, hkin, hpot, Pi.div_apply]
    ring

end Results.DiluteGas.Gauss
