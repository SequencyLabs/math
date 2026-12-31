import Results.Exchange.Flux.Basic

/-! Package B6: the energy identity of a weak solution tested with `β conj u`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.SupB

variable {n : ℕ}

/-! ### The Coulomb weight -/

/-- `1 + ∑ 1/|x_i - C_j| + ∑ 1/|x_i - x_k|`. -/
def wt (C : Fin n → E3) (x : Pos n) : ℝ :=
  1 + (∑ i, ∑ j, 1 / ‖x i - C j‖) + ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖

/-- The weight is at least `1`. -/
theorem one_le_wt (C : Fin n → E3) (x : Pos n) : 1 ≤ wt C x := by
  have h1 : 0 ≤ ∑ i, ∑ j, 1 / ‖x i - C j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold wt
  linarith

/-- A constant weight. -/
theorem isWeight_one : ScalarSpace.IsWeight fun _ : Pos n => (1 : ℝ) where
  measurable := measurable_const
  nonneg := fun _ => zero_le_one
  integrable := fun f => by
    simpa only [one_mul] using
      (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp
  bound := ⟨1, fun f => by
    simp only [one_mul]
    exact le_add_of_nonneg_right (ScalarSpace.kin_nonneg f)⟩

/-- The weight is form bounded. -/
theorem isWeight_wt (C : Fin n → E3) : ScalarSpace.IsWeight (wt C) :=
  (isWeight_one.add (ScalarSpace.IsWeight.sum _ fun i => ScalarSpace.IsWeight.sum _ fun j =>
    ScalarSpace.isWeight_attraction i (C j))).add
    (ScalarSpace.IsWeight.sum _ fun p => ScalarSpace.isWeight_repulsion p.1 p.2)

/-! ### Limits of pairings -/

/-- `∫ b conj(f_m) g_m` converges when `f_m`, `g_m` converge in `L²` and `b` is bounded. -/
theorem tendsto_pair {f g : ℕ → Pos n → ℂ} {f₀ g₀ b : Pos n → ℂ}
    (hf : ∀ m, MemLp (f m) 2 volume) (hf₀ : MemLp f₀ 2 volume)
    (hft : Tendsto (fun m => eLpNorm (f m - f₀) 2 volume) atTop (𝓝 0))
    (hg : ∀ m, MemLp (g m) 2 volume) (hg₀ : MemLp g₀ 2 volume)
    (hgt : Tendsto (fun m => eLpNorm (g m - g₀) 2 volume) atTop (𝓝 0))
    (hb : AEStronglyMeasurable b volume) {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M) :
    Tendsto (fun m => ∫ x, b x * (conj (f m x) * g m x)) atTop
      (𝓝 (∫ x, b x * (conj (f₀ x) * g₀ x))) := by
  have hmul : ∀ h : Pos n → ℂ, MemLp h 2 volume → MemLp (fun x => b x * h x) 2 volume := by
    intro h hh
    refine hh.of_le_mul (c := M) (hb.mul hh.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have e : ∀ (f g : Pos n → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume),
      ∫ x, b x * (conj (f x) * g x) = inner ℂ (hf.toLp f) ((hmul g hg).toLp _) := by
    intro f g hf hg
    rw [D69N.inner_toLp]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have t1 : Tendsto (fun m => (hf m).toLp (f m)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hf₀).2 hft
  have t2 : Tendsto (fun m => (hmul _ (hg m)).toLp _) atTop (𝓝 ((hmul _ hg₀).toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m => hmul _ (hg m)) _ (hmul _ hg₀)).2 ?_
    have h2 : Tendsto (fun m => ENNReal.ofReal M * eLpNorm (g m - g₀) 2 volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hgt (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun m => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hmul _ (hg m)).sub (hmul _ hg₀)).aestronglyMeasurable (.of_forall fun x => ?_) 2
    rw [Pi.sub_apply, Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  rw [e f₀ g₀ hf₀ hg₀]
  simp only [e _ _ (hf _) (hg _)]
  exact t1.inner t2

/-! ### Derivatives of a smooth real multiplier -/

/-- A derivative of a smooth function is smooth. -/
theorem contDiff_rd {β : Pos n → ℝ} (hβ : ContDiff ℝ ∞ β) (j : Fin n) (b : Fin 3) :
    ContDiff ℝ ∞ (rd β j b) :=
  (hβ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A derivative of a compactly supported function has compact support. -/
theorem hasCompactSupport_rd {β : Pos n → ℝ} (hβ : HasCompactSupport β) (j : Fin n) (b : Fin 3) :
    HasCompactSupport (rd β j b) :=
  hβ.fderiv_apply ℝ _

/-- A continuous compactly supported function is bounded. -/
theorem exists_bound {β : Pos n → ℝ} (hβ : Continuous β) (hc : HasCompactSupport β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖((β x : ℝ) : ℂ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hβ
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun x => ?_⟩
  rw [Complex.norm_real]
  exact hM x

/-- The integral of a real multiple of `|z|²`, written as a complex integral. -/
theorem integral_ofReal_conj_mul (b : Pos n → ℝ) (f : Pos n → ℂ) :
    ∫ x, (b x : ℂ) * (conj (f x) * f x) = ((∫ x, b x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

/-! ### The identity -/

/-- `∫ (Δβ) |u|² = 2 ∫ β |∇u|² + 4 ∫ V β |u|² - 4 ∫ β F Re u`. -/
theorem identity (C : Fin n → E3) (u : H1Fun n) (V F : Pos n → ℝ) (hV : Measurable V)
    (hF : Measurable F) {K M : ℝ} (hK : 0 ≤ K) {β : Pos n → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβc : HasCompactSupport β) (hVb : ∀ z, β z ≠ 0 → |V z| ≤ K * wt C z)
    (hFb : ∀ z, β z ≠ 0 → |F z| ≤ M)
    (heq : ∀ χ : Pos n → ℂ, IsTestFunction χ → tsupport χ ⊆ tsupport β →
      1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv χ j b x * u.grad j b x)
        + ∫ x, (V x : ℂ) * (χ x * u.ψ x) = ∫ x, χ x * (F x : ℂ)) :
    ∫ x, (∑ j, ∑ b, rd (rd β j b) j b x) * ‖u.ψ x‖ ^ 2
      = 2 * (∑ j, ∑ b, ∫ x, β x * ‖u.grad j b x‖ ^ 2)
        + 4 * (∫ x, V x * β x * ‖u.ψ x‖ ^ 2) - 4 * ∫ x, β x * F x * (u.ψ x).re := by
  obtain ⟨φ, hφ, ht, htg⟩ := ScalarSpace.exists_testFunction_approx u
  have hw := isWeight_wt C
  have hφ2 : ∀ m, MemLp (φ m) 2 volume := fun m => (hφ m).memLp_two
  have hdφ2 : ∀ m j b, MemLp (partialDeriv (φ m) j b) 2 volume := fun m j b =>
    ((hφ m).partialDeriv j b).memLp_two
  have hφ1 : ∀ m, ContDiff ℝ 1 (φ m) := fun m => (hφ m).1.of_le (by norm_cast)
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  obtain ⟨M0, hM00, hM0⟩ := exists_bound hβ.continuous hβc
  have hm0 : AEStronglyMeasurable (fun x => (β x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hβ.continuous).aestronglyMeasurable
  have c1 : ∀ j b, Continuous (rd β j b) := fun j b => (contDiff_rd hβ j b).continuous
  have c2 : ∀ j b, Continuous (rd (rd β j b) j b) := fun j b =>
    (contDiff_rd (contDiff_rd hβ j b) j b).continuous
  have b1 := fun j b => exists_bound (c1 j b) (hasCompactSupport_rd hβc j b)
  have b2 := fun j b => exists_bound (c2 j b)
    (hasCompactSupport_rd (hasCompactSupport_rd hβc j b) j b)
  have m1 : ∀ j b, AEStronglyMeasurable (fun x => (rd β j b x : ℂ)) volume := fun j b =>
    (Complex.continuous_ofReal.comp (c1 j b)).aestronglyMeasurable
  have m2 : ∀ j b, AEStronglyMeasurable (fun x => (rd (rd β j b) j b x : ℂ)) volume :=
    fun j b => (Complex.continuous_ofReal.comp (c2 j b)).aestronglyMeasurable
  set I : Fin n → Fin 3 → ℂ :=
    fun j b => ∫ x, (rd β j b x : ℂ) * (conj (u.ψ x) * u.grad j b x) with hI
  set J : Fin n → Fin 3 → ℝ := fun j b => ∫ x, rd (rd β j b) j b x * ‖u.ψ x‖ ^ 2 with hJ
  set G : Fin n → Fin 3 → ℝ := fun j b => ∫ x, β x * ‖u.grad j b x‖ ^ 2 with hG
  -- integration by parts
  have ibp : ∀ j b, I j b + conj (I j b) = -((J j b : ℝ) : ℂ) := by
    intro j b
    have step : ∀ m, (∫ x, (rd β j b x : ℂ) * (conj (φ m x) * partialDeriv (φ m) j b x))
        + conj (∫ x, (rd β j b x : ℂ) * (conj (φ m x) * partialDeriv (φ m) j b x))
        = -∫ x, (rd (rd β j b) j b x : ℂ) * (conj (φ m x) * φ m x) := by
      intro m
      have hc : ContDiff ℝ 1 fun x => conj (φ m x) :=
        Complex.conjCLE.contDiff.comp (hφ1 m)
      have hf : ContDiff ℝ 1 fun x => conj (φ m x) * φ m x := hc.mul (hφ1 m)
      have hχ : IsTestFunction fun x => (rd β j b x : ℂ) :=
        ⟨Complex.ofRealCLM.contDiff.comp (contDiff_rd hβ j b),
          (hasCompactSupport_rd hβc j b).comp_left Complex.ofReal_zero⟩
      have h := hasWeakPartial_of_contDiff hf j b _ hχ
      have e1 : ∀ x, partialDeriv (fun x => (rd β j b x : ℂ)) j b x
          = (rd (rd β j b) j b x : ℂ) := fun x =>
        ResponseProps.partialDeriv_ofReal ((contDiff_rd hβ j b).differentiable (by simp)) j b x
      have e2 : ∀ x, partialDeriv (fun x => conj (φ m x) * φ m x) j b x
          = conj (φ m x) * partialDeriv (φ m) j b x
            + φ m x * conj (partialDeriv (φ m) j b x) := by
        intro x
        have hd := ((hφ1 m).differentiable one_ne_zero x).hasFDerivAt
        have hdc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hd
        have hp : HasFDerivAt (fun x => conj (φ m x) * φ m x) _ x := hdc.mul hd
        simp only [partialDeriv, hp.fderiv]
        simp
      simp only [e1, e2] at h
      have hb : Integrable fun x =>
          (rd β j b x : ℂ) * (conj (φ m x) * partialDeriv (φ m) j b x) := by
        refine Continuous.integrable_of_hasCompactSupport ?_
          (((hasCompactSupport_rd hβc j b).comp_left Complex.ofReal_zero).mul_right)
        exact (Complex.continuous_ofReal.comp (c1 j b)).mul
          (hc.continuous.mul ((hφ1 m).continuous_fderiv one_ne_zero |>.clm_apply continuous_const))
      have hbc : Integrable fun x =>
          conj ((rd β j b x : ℂ) * (conj (φ m x) * partialDeriv (φ m) j b x)) :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hb
      rw [← integral_conj, ← integral_add hb hbc]
      have h3 : ∫ x, (rd (rd β j b) j b x : ℂ) * (conj (φ m x) * φ m x)
          = -∫ x, ((rd β j b x : ℂ) * (conj (φ m x) * partialDeriv (φ m) j b x)
              + conj ((rd β j b x : ℂ) * (conj (φ m x) * partialDeriv (φ m) j b x))) := by
        refine (integral_congr_ae (.of_forall fun x => ?_)).trans
          (h.trans (congrArg _ (integral_congr_ae (.of_forall fun x => ?_))))
        · ring
        · simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
          ring
      rw [h3, neg_neg]
    have t1 := tendsto_pair hφ2 u.ψ_memLp ht (fun m => hdφ2 m j b) (u.grad_memLp j b) (htg j b)
      (m1 j b) (b1 j b).choose_spec.2
    have t2 := tendsto_pair hφ2 u.ψ_memLp ht hφ2 u.ψ_memLp ht (m2 j b) (b2 j b).choose_spec.2
    have tl := t1.add ((Complex.continuous_conj.tendsto _).comp t1)
    have tr := t2.neg
    simp only [Function.comp_def, step] at tl
    have h := tendsto_nhds_unique tl tr
    rw [integral_ofReal_conj_mul] at h
    exact h
  -- the equation
  set P : ℝ := ∫ x, V x * β x * ‖u.ψ x‖ ^ 2 with hP
  have eqn : 1 / 2 * (∑ j, ∑ b, (I j b + (G j b : ℂ))) + (P : ℂ)
      = ∫ x, ((β x * F x : ℝ) : ℂ) * conj (u.ψ x) := by
    have hχ : ∀ m, IsTestFunction fun x => (β x : ℂ) * conj (φ m x) := fun m =>
      ⟨(Complex.ofRealCLM.contDiff.comp hβ).mul (Complex.conjCLE.contDiff.comp (hφ m).1),
        (hβc.comp_left Complex.ofReal_zero).mul_right⟩
    have hsupp : ∀ m, tsupport (fun x => (β x : ℂ) * conj (φ m x)) ⊆ tsupport β := by
      intro m
      refine closure_mono fun x hx => ?_
      intro h0
      exact hx (by simp [h0])
    have hdχ : ∀ m j b x, partialDeriv (fun x => (β x : ℂ) * conj (φ m x)) j b x
        = (rd β j b x : ℂ) * conj (φ m x) + (β x : ℂ) * conj (partialDeriv (φ m) j b x) := by
      intro m j b x
      have hd := ((hφ1 m).differentiable one_ne_zero x).hasFDerivAt
      have hdc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hd
      have hdb := Complex.ofRealCLM.hasFDerivAt.comp x (hβd x).hasFDerivAt
      have hp : HasFDerivAt (fun x => (β x : ℂ) * conj (φ m x)) _ x := hdb.mul hdc
      simp only [partialDeriv, rd, hp.fderiv]
      simp [mul_comm, add_comm]
    -- the gradient term
    have i1 : ∀ m j b, Integrable fun x =>
        (rd β j b x : ℂ) * (conj (φ m x) * u.grad j b x) := fun m j b =>
      (((hφ2 m).star.integrable_mul (u.grad_memLp j b)).bdd_mul (m1 j b)
        (.of_forall (b1 j b).choose_spec.2))
    have i2 : ∀ m j b, Integrable fun x =>
        (β x : ℂ) * (conj (partialDeriv (φ m) j b x) * u.grad j b x) := fun m j b =>
      (((hdφ2 m j b).star.integrable_mul (u.grad_memLp j b)).bdd_mul hm0 (.of_forall hM0))
    have s1 : ∀ m j b, ∫ x, partialDeriv (fun x => (β x : ℂ) * conj (φ m x)) j b x * u.grad j b x
        = (∫ x, (rd β j b x : ℂ) * (conj (φ m x) * u.grad j b x))
          + ∫ x, (β x : ℂ) * (conj (partialDeriv (φ m) j b x) * u.grad j b x) := by
      intro m j b
      rw [← integral_add (i1 m j b) (i2 m j b)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hdχ]
      ring
    have t1 : Tendsto (fun m => ∑ j, ∑ b, ∫ x,
          partialDeriv (fun x => (β x : ℂ) * conj (φ m x)) j b x * u.grad j b x) atTop
        (𝓝 (∑ j, ∑ b, (I j b + (G j b : ℂ)))) := by
      refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun b _ => ?_
      simp only [s1]
      refine (tendsto_pair hφ2 u.ψ_memLp ht (fun _ => u.grad_memLp j b) (u.grad_memLp j b)
        (by simp) (m1 j b) (b1 j b).choose_spec.2).add ?_
      have h := tendsto_pair (fun m => hdφ2 m j b) (u.grad_memLp j b) (htg j b)
        (fun _ => u.grad_memLp j b) (u.grad_memLp j b) (by simp) hm0 hM0
      rwa [integral_ofReal_conj_mul] at h
    -- the potential term
    set ρ : Pos n → ℂ := fun x => ((β x * V x / wt C x : ℝ) : ℂ) with hρ
    have hρb : ∀ x, ‖ρ x‖ ≤ M0 * K := by
      intro x
      have hw0 : 0 < wt C x := lt_of_lt_of_le one_pos (one_le_wt C x)
      have hb : |β x| ≤ M0 := by simpa [Complex.norm_real] using hM0 x
      rw [hρ]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0, abs_mul]
      by_cases h0 : β x = 0
      · rw [h0, abs_zero, zero_mul]
        exact mul_nonneg (mul_nonneg hM00 hK) hw0.le
      · rw [mul_assoc]
        exact mul_le_mul hb (hVb x h0) (abs_nonneg _) hM00
    have hρm : Measurable ρ :=
      Complex.measurable_ofReal.comp ((hβ.continuous.measurable.mul hV).div hw.measurable)
    have hH : MemLp (fun x => ρ x * ((√(wt C x) : ℂ) * u.ψ x)) 2 volume := by
      refine (hw.memLp_fun u).of_le_mul (c := M0 * K)
        (hρm.aestronglyMeasurable.mul (hw.memLp_fun u).aestronglyMeasurable)
        (.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hρb x) (norm_nonneg _)
    have key : ∀ (f : H1Fun n), inner ℂ (ScalarSpace.mulSqrt hw f.toS) (hH.toLp _)
        = ∫ x, (V x : ℂ) * ((β x : ℂ) * conj (f.ψ x) * u.ψ x) := by
      intro f
      have e : ScalarSpace.mulSqrt hw f.toS = (hw.memLp_fun f).toLp _ := hw.mulₗ_toS f
      rw [e, D69N.inner_toLp]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hw0 : 0 < wt C x := lt_of_lt_of_le one_pos (one_le_wt C x)
      have hs : (√(wt C x) : ℂ) * (√(wt C x) : ℂ) = (wt C x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw0.le]
      have hr : (wt C x : ℂ) * ρ x = (β x : ℂ) * (V x : ℂ) := by
        rw [hρ, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hw0.ne']
      simp only [map_mul, Complex.conj_ofReal]
      linear_combination (ρ x * conj (f.ψ x) * u.ψ x) * hs + (conj (f.ψ x) * u.ψ x) * hr
    have t2 : Tendsto (fun m => ∫ x, (V x : ℂ) * ((β x : ℂ) * conj (φ m x) * u.ψ x)) atTop
        (𝓝 (P : ℂ)) := by
      have h0 : Tendsto (fun m => (H1Fun.ofTest (φ m) (hφ m)).toS) atTop (𝓝 u.toS) :=
        ScalarSpace.tendsto_toS (F := fun m => H1Fun.ofTest (φ m) (hφ m)) ht htg
      have h1 := (((ScalarSpace.mulSqrt hw).continuous.tendsto _).comp h0).inner (𝕜 := ℂ)
        (tendsto_const_nhds (x := hH.toLp _))
      have e : ∫ x, (V x : ℂ) * ((β x : ℂ) * conj (u.ψ x) * u.ψ x) = (P : ℂ) := by
        rw [hP, ← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
      simp only [Function.comp_def, key] at h1
      rw [e] at h1
      exact h1
    -- the right side
    have t3 : Tendsto (fun m => ∫ x, (β x : ℂ) * conj (φ m x) * (F x : ℂ)) atTop
        (𝓝 (∫ x, ((β x * F x : ℝ) : ℂ) * conj (u.ψ x))) := by
      have hH3 : MemLp (fun x => ((β x * F x : ℝ) : ℂ)) 2 volume := by
        have hb : MemLp (fun x => M * ‖((β x : ℝ) : ℂ)‖) 2 volume :=
          (((Complex.continuous_ofReal.comp hβ.continuous).memLp_of_hasCompactSupport
            (p := 2) (μ := volume) (hβc.comp_left Complex.ofReal_zero)).norm).const_mul M
        refine hb.mono' (Complex.measurable_ofReal.comp
          (hβ.continuous.measurable.mul hF)).aestronglyMeasurable (.of_forall fun x => ?_)
        rw [Complex.ofReal_mul, norm_mul, mul_comm M]
        by_cases h0 : β x = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (by simpa [Complex.norm_real] using hFb x h0)
            (norm_nonneg _)
      have h := tendsto_pair hφ2 u.ψ_memLp ht (fun _ => hH3) hH3 (by simp)
        (b := fun _ => 1) aestronglyMeasurable_const (M := 1) (fun _ => by simp)
      simp only [one_mul] at h
      have e1 : ∀ f : Pos n → ℂ, ∫ x, conj (f x) * ((β x * F x : ℝ) : ℂ)
          = ∫ x, (β x : ℂ) * conj (f x) * (F x : ℂ) := fun f =>
        integral_congr_ae (.of_forall fun x => by simp only [Complex.ofReal_mul]; ring)
      have e2 : ∫ x, conj (u.ψ x) * ((β x * F x : ℝ) : ℂ)
          = ∫ x, ((β x * F x : ℝ) : ℂ) * conj (u.ψ x) :=
        integral_congr_ae (.of_forall fun x => mul_comm _ _)
      rw [e2] at h
      simp only [e1] at h
      exact h
    have tl := (t1.const_mul (1 / 2 : ℂ)).add t2
    have e : ∀ m, 1 / 2 * (∑ j, ∑ b, ∫ x,
          partialDeriv (fun x => (β x : ℂ) * conj (φ m x)) j b x * u.grad j b x)
        + (∫ x, (V x : ℂ) * ((β x : ℂ) * conj (φ m x) * u.ψ x))
        = ∫ x, (β x : ℂ) * conj (φ m x) * (F x : ℂ) := fun m => heq _ (hχ m) (hsupp m)
    simp only [e] at tl
    exact tendsto_nhds_unique tl t3
  -- real parts
  have hre : (∫ x, ((β x * F x : ℝ) : ℂ) * conj (u.ψ x)).re
      = ∫ x, β x * F x * (u.ψ x).re := by
    by_cases hi : Integrable fun x => ((β x * F x : ℝ) : ℂ) * conj (u.ψ x)
    · have h := integral_re hi
      simp only [RCLike.re_to_complex] at h
      rw [← h]
      exact integral_congr_ae (.of_forall fun x => by simp)
    · have h2 : ¬ Integrable fun x => β x * F x * (u.ψ x).re := by
        intro h2
        apply hi
        have hbs : MemLp (fun x => ((β x * F x : ℝ) : ℂ)) 2 volume := by
          have hb : MemLp (fun x => M * ‖((β x : ℝ) : ℂ)‖) 2 volume :=
            (((Complex.continuous_ofReal.comp hβ.continuous).memLp_of_hasCompactSupport
              (p := 2) (μ := volume) (hβc.comp_left Complex.ofReal_zero)).norm).const_mul M
          refine hb.mono' (Complex.measurable_ofReal.comp
            (hβ.continuous.measurable.mul hF)).aestronglyMeasurable (.of_forall fun x => ?_)
          rw [Complex.ofReal_mul, norm_mul, mul_comm M]
          by_cases h0 : β x = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (by simpa [Complex.norm_real] using hFb x h0)
              (norm_nonneg _)
        exact hbs.integrable_mul u.ψ_memLp.star
      rw [integral_undef hi, integral_undef h2, Complex.zero_re]
  have hIre : ∀ j b, (I j b).re = -(J j b) / 2 := by
    intro j b
    have h := congrArg Complex.re (ibp j b)
    simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.ofReal_re] at h
    linarith
  have h := congrArg Complex.re eqn
  rw [hre] at h
  have h2 : (1 / 2 * (∑ j, ∑ b, (I j b + (G j b : ℂ)))).re
      = 1 / 2 * ∑ j, ∑ b, (-(J j b) / 2 + G j b) := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [e, Complex.re_ofReal_mul]
    simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, hIre]
  rw [Complex.add_re, h2, Complex.ofReal_re] at h
  have hsum : ∫ x, (∑ j, ∑ b, rd (rd β j b) j b x) * ‖u.ψ x‖ ^ 2 = ∑ j, ∑ b, J j b := by
    have hu2 := (memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp
    have i : ∀ j b, Integrable fun x => rd (rd β j b) j b x * ‖u.ψ x‖ ^ 2 := by
      intro j b
      obtain ⟨M2, -, hM2⟩ := b2 j b
      refine hu2.bdd_mul (c := M2) (c2 j b).aestronglyMeasurable (.of_forall fun x => ?_)
      simpa [Complex.norm_real] using hM2 x
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => i j b]
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun b _ => i j b
  have h4 : ∑ j, ∑ b, (-(J j b) / 2 + G j b) = -(∑ j, ∑ b, J j b) / 2 + ∑ j, ∑ b, G j b := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h4] at h
  rw [hsum]
  linarith

end Results.Exchange.SupB
