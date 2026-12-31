/-
D69N formalization, the route to `WitnessHartree`: auxiliary facts for node F5
(`D69N/Route/TwoElectron.lean`): the modulus of a minimiser is a minimiser.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.ScalarSpace
public import D69N.Route.HydrogenGapAux
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The modulus of a zero-energy function of a nonnegative form

Let `V` be a labelled Coulomb potential on `(ℝ³)^N` and suppose that
`form_V(f) = ½ ‖∇f‖² + ∫ V |f|² ≥ 0` for all `f ∈ H¹`.  If `form_V(f) = 0`, then `|f| ∈ H¹` and
`form_V(|f|) = 0` (`F5.exists_abs`).

## Method

For a test function `φ` and `ε > 0` the function `(|φ|² + ε²)^{1/2} - ε` is a test function whose
gradient is pointwise at most `|∇φ|` (`F5.sm`).  For small `ε` its form is at most
`form_V(φ) + δ` and its distance to `|φ|` in `L²` is at most `δ` (`F5.exists_smooth_abs`).
Applied to test functions `φ_n → f` this gives `k_n` with `form_V(k_n) → 0` and `k_n → |f|` in
`L²`.  By the parallelogram identity for the nonnegative form and Gårding's inequality `k_n` is a
Cauchy sequence in `H¹`; its limit is `|f|`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff ComplexConjugate Topology

namespace D69N

namespace F5

variable {N : ℕ}

/-! ## The smoothed modulus -/

/-- The smoothed modulus `(|z|² + ε²)^{1/2} - ε`. -/
noncomputable def sm (ε : ℝ) (z : ℂ) : ℝ := Real.sqrt (‖z‖ ^ 2 + ε ^ 2) - ε

theorem sm_zero {ε : ℝ} (hε : 0 < ε) : sm ε 0 = 0 := by
  simp [sm, Real.sqrt_sq hε.le]

theorem sm_nonneg (ε : ℝ) (z : ℂ) : 0 ≤ sm ε z := by
  refine sub_nonneg.2 (Real.le_sqrt_of_sq_le ?_)
  linarith [sq_nonneg ‖z‖]

theorem sm_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) : sm ε z ≤ ‖z‖ := by
  have h : Real.sqrt (‖z‖ ^ 2 + ε ^ 2) ≤ ‖z‖ + ε := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (norm_nonneg z) hε.le]
  simp only [sm]
  linarith

theorem contDiff_sm {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (sm ε) := by
  unfold sm
  exact (((contDiff_id.norm_sq ℝ).add contDiff_const).sqrt fun z => by positivity).sub
    contDiff_const

theorem sm_sub_le {ε : ℝ} (z w : ℂ) : sm ε z - sm ε w ≤ ‖z - w‖ := by
  have h1 : ‖w‖ ≤ Real.sqrt (‖w‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  have h2 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa using norm_add_le w (z - w)
  have h : Real.sqrt (‖z‖ ^ 2 + ε ^ 2) ≤ Real.sqrt (‖w‖ ^ 2 + ε ^ 2) + ‖z - w‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 := Real.sq_sqrt (show 0 ≤ ‖w‖ ^ 2 + ε ^ 2 by positivity)
    have h4 := pow_le_pow_left₀ (norm_nonneg z) h2 2
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (z - w))]
  simp only [sm]
  linarith

theorem lipschitz_sm (ε : ℝ) : LipschitzWith 1 (sm ε) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h := sm_sub_le (ε := ε) w z
  rw [norm_sub_rev] at h
  exact ⟨by linarith, sm_sub_le z w⟩

theorem tendsto_sm (z : ℂ) : Tendsto (fun n : ℕ => sm (1 / ((n : ℝ) + 1)) z) atTop (𝓝 ‖z‖) := by
  have hc : Continuous fun ε : ℝ => sm ε z := by unfold sm; fun_prop
  have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h0 : sm 0 z = ‖z‖ := by simp [sm]
  rwa [h0] at h

/-- `(|φ|² + ε²)^{1/2} - ε` is a test function if `φ` is one. -/
theorem isTestFunction_sm {ε : ℝ} (hε : 0 < ε) {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    IsTestFunction fun x => (sm ε (φ x) : ℂ) :=
  isTestFunction_ofReal ((contDiff_sm hε).comp hφ.1) (hφ.2.comp_left (sm_zero hε))

/-- `|∂ (|φ|² + ε²)^{1/2}| ≤ |∂φ|`. -/
theorem norm_partialDeriv_sm_le {ε : ℝ} (hε : 0 < ε) {φ : Pos N → ℂ} (hφ : IsTestFunction φ)
    (j : Fin N) (a : Fin 3) (x : Pos N) :
    ‖partialDeriv (fun x => (sm ε (φ x) : ℂ)) j a x‖ ≤ ‖partialDeriv φ j a x‖ := by
  have h1 : Differentiable ℝ (sm ε) := (contDiff_sm hε).differentiable (by simp)
  have h2 : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  rw [partialDeriv_ofReal (φ := fun x => sm ε (φ x)) (h1.comp h2),
    fderiv_fun_comp (g := sm ε) x (h1 _) (h2 x), Complex.norm_real]
  have h3 := norm_fderiv_le_of_lipschitz ℝ (x₀ := φ x) (lipschitz_sm ε)
  rw [NNReal.coe_one] at h3
  exact ((fderiv ℝ (sm ε) (φ x)).le_of_opNorm_le h3 _).trans_eq (one_mul _)

/-! ## The potential -/

theorem measurable_labPot (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ) :
    Measurable (labPot C R c) := by
  unfold labPot
  fun_prop

theorem integrable_labPot (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (f : H1Fun N) : Integrable fun x => labPot C R c x * ‖f.ψ x‖ ^ 2 := by
  have hr := (ScalarSpace.isWeight_repul R).integrable f
  have hq := (ScalarSpace.isWeight_attr C).integrable f
  have hc := (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp
  refine ((hr.sub hq).add (hc.const_mul c)).congr (.of_forall fun x => ?_)
  simp only [labPot, ScalarSpace.repul, ScalarSpace.attr, Pi.add_apply, Pi.sub_apply]
  ring

/-! ## Smooth approximation of the modulus of a test function -/

/-- For a test function `φ` and `δ > 0` there is `k ∈ H¹` with `form_V(k) ≤ form_V(φ) + δ` and
`‖k - |φ|‖ ≤ δ`. -/
theorem exists_smooth_abs (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    {φ : Pos N → ℂ} (hφ : IsTestFunction φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : H1Fun N, sform (labPot C R c) k ≤ sform (labPot C R c) (.ofTest φ hφ) + δ ∧
      eLpNorm (k.ψ - fun x => (‖φ x‖ : ℂ)) 2 volume ≤ ENNReal.ofReal δ := by
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hV := integrable_labPot C R c (.ofTest φ hφ)
  have hφ2 : Integrable fun x => ‖φ x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hφ.memLp_two.aestronglyMeasurable).1 hφ.memLp_two
  have hm : ∀ n : ℕ, AEStronglyMeasurable (fun x => sm (1 / ((n : ℝ) + 1)) (φ x)) volume :=
    fun n => ((contDiff_sm (hε n)).continuous.comp hφ.1.continuous).aestronglyMeasurable
  have h1 : Tendsto (fun n : ℕ => ∫ x, labPot C R c x * sm (1 / ((n : ℝ) + 1)) (φ x) ^ 2) atTop
      (𝓝 (∫ x, labPot C R c x * ‖φ x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖labPot C R c x * ‖φ x‖ ^ 2‖)
      (fun n => (measurable_labPot C R c).aestronglyMeasurable.mul ((hm n).pow 2)) hV.norm
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_pow, norm_pow, norm_norm, Real.norm_of_nonneg (sm_nonneg _ _)]
      exact pow_le_pow_left₀ (sm_nonneg _ _) (sm_le (hε n) _) 2
    · exact ((tendsto_sm (φ x)).pow 2).const_mul _
  have h2 : Tendsto (fun n : ℕ => ∫ x, ‖(sm (1 / ((n : ℝ) + 1)) (φ x) : ℂ) - (‖φ x‖ : ℂ)‖ ^ 2)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (Pos N)))
      (F := fun (n : ℕ) x => ‖(sm (1 / ((n : ℝ) + 1)) (φ x) : ℂ) - (‖φ x‖ : ℂ)‖ ^ 2)
      (f := fun _ => 0) (fun x => ‖φ x‖ ^ 2) (fun n => ?_) hφ2 (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · simpa using h
    · have := hφ.1.continuous
      have := (contDiff_sm (hε n)).continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_eq_abs, sq_abs]
      nlinarith [sm_nonneg (1 / ((n : ℝ) + 1)) (φ x), sm_le (hε n) (φ x)]
    · have h := ((tendsto_sm (φ x)).sub_const ‖φ x‖).norm.pow 2
      rw [sub_self, norm_zero, zero_pow two_ne_zero] at h
      refine h.congr fun n => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real]
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually_le_const (lt_add_of_pos_right _ hδ)).and
    (h2.eventually_le_const (show 0 < δ ^ 2 by positivity))).exists
  have ht := isTestFunction_sm (hε n) hφ
  refine ⟨.ofTest _ ht, ?_, ?_⟩
  · have hk : ∀ j a, ∫ x, ‖partialDeriv (fun x => (sm (1 / ((n : ℝ) + 1)) (φ x) : ℂ)) j a x‖ ^ 2
        ≤ ∫ x, ‖partialDeriv φ j a x‖ ^ 2 := fun j a => by
      refine integral_mono ((memLp_two_iff _).1 (ht.partialDeriv j a).memLp_two).2
        ((memLp_two_iff _).1 (hφ.partialDeriv j a).memLp_two).2 fun x => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_partialDeriv_sm_le (hε n) hφ j a x) 2
    have hk' := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hk j a
    simp only [sform, H1Fun.ofTest, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  · have hu : MemLp ((H1Fun.ofTest _ ht).ψ - fun x => (‖φ x‖ : ℂ)) 2 volume :=
      ht.memLp_two.sub hφ.memLp_two.norm.ofReal
    refine (ENNReal.le_ofReal_iff_toReal_le hu.eLpNorm_lt_top.ne hδ.le).2 ?_
    refine le_of_sq_le_sq ?_ hδ.le
    rw [toReal_eLpNorm_two_sq hu]
    exact hn2

/-! ## The modulus of a zero of the form -/

/-- Consequence of the parallelogram identity for a nonnegative Hermitian form `a` with Gårding's
inequality `¼ ‖u‖² ≤ a(u,u) + K ‖ι u‖²`. -/
theorem norm_sub_sq_le {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ι : W →L[ℂ] H} {a : W →L⋆[ℂ] W →L[ℂ] ℂ}
    (ha : ∀ u v, a u v = conj (a v u)) (h0 : ∀ u, 0 ≤ (a u u).re) {K : ℝ}
    (hG : ∀ u, 1 / 4 * ‖u‖ ^ 2 ≤ (a u u).re + K * ‖ι u‖ ^ 2) (u v : W) :
    ‖u - v‖ ^ 2 ≤ 4 * (2 * (a u u).re + 2 * (a v v).re + K * ‖ι u - ι v‖ ^ 2) := by
  have g1 := hG (u - v)
  have g2 := h0 (u + v)
  rw [FormGap.re_add_self ha] at g2
  rw [FormGap.re_sub_self ha, map_sub] at g1
  linarith

/-- If `form_V ≥ 0` on `H¹` and `form_V(f) = 0`, then `|f| ∈ H¹` and `form_V(|f|) = 0`. -/
theorem exists_abs {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c : ℝ}
    (h0 : ∀ f : H1Fun N, 0 ≤ sform (labPot C R c) f) {f : H1Fun N}
    (hf : sform (labPot C R c) f = 0) :
    ∃ h : H1Fun N, (∀ x, h.ψ x = (‖f.ψ x‖ : ℂ)) ∧ sform (labPot C R c) h = 0 := by
  set B := ScalarSpace.labForm C R c with hB
  have hBs : ∀ g : H1Fun N, (B g.toS g.toS).re = sform (labPot C R c) g := fun g => by
    rw [hB, ScalarSpace.labForm_self, Complex.ofReal_re]
  have hBh : ∀ u v, B u v = conj (B v u) := ScalarSpace.labForm_hermitian C R c
  have hB0 : ∀ u, 0 ≤ (B u u).re := fun u => by
    obtain ⟨g, rfl⟩ := ScalarSpace.exists_h1Fun u
    rw [hBs]
    exact h0 g
  have hBc : Continuous fun u => (B u u).re :=
    Complex.continuous_re.comp (B.continuous.clm_apply continuous_id)
  -- smooth functions whose forms tend to `0` and which tend to `|f|` in `L²`
  obtain ⟨φ, hφ, l0, l1⟩ := ScalarSpace.exists_testFunction_approx f
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose k hk1 hk2 using fun n => exists_smooth_abs C R c (hφ n) (hδ n)
  have lF : Tendsto (fun n => sform (labPot C R c) (.ofTest (φ n) (hφ n))) atTop (𝓝 0) := by
    have h := (hBc.tendsto _).comp
      (ScalarSpace.tendsto_toS (F := fun n => H1Fun.ofTest (φ n) (hφ n)) l0 l1)
    simpa only [Function.comp_def, hBs, hf] using h
  have lk : Tendsto (fun n => (B (k n).toS (k n).toS).re) atTop (𝓝 0) := by
    have h := lF.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    refine squeeze_zero (fun n => hB0 _) (fun n => ?_) h
    rw [hBs]
    exact hk1 n
  have hm : MemLp (fun x => (‖f.ψ x‖ : ℂ)) 2 volume := f.ψ_memLp.norm.ofReal
  have lL : Tendsto (fun n => scalarIncl N (k n).toS) atTop (𝓝 (hm.toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (k n).ψ_memLp) _ hm).2 ?_
    have h := (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).add l0
    rw [ENNReal.ofReal_zero, add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    have e : (k n).ψ - (fun x => (‖f.ψ x‖ : ℂ))
        = ((k n).ψ - fun x => (‖φ n x‖ : ℂ)) + ((fun x => (‖φ n x‖ : ℂ)) - fun x =>
          (‖f.ψ x‖ : ℂ)) := by
      funext x
      simp
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add (hk2 n) ?_)
    refine eLpNorm_mono ((hφ n).memLp_two.norm.ofReal.sub hm).aestronglyMeasurable fun x => ?_
    rw [Pi.sub_apply, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
    exact abs_norm_sub_norm_le _ _
  -- they form a Cauchy sequence in `H¹`
  have hcau : CauchySeq fun n => (k n).toS := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have l2 := cauchySeq_iff_tendsto_dist_atTop_0.1 lL.cauchySeq
    have l3 : Tendsto (fun p : ℕ × ℕ => (B (k p.1).toS (k p.1).toS).re) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      exact lk.comp tendsto_fst
    have l4 : Tendsto (fun p : ℕ × ℕ => (B (k p.2).toS (k p.2).toS).re) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      exact lk.comp tendsto_snd
    set K := (1 / 4 + (∑ j, ((C j).card : ℝ) ^ 2 + |c|)) with hK
    have l5 := (((l3.const_mul 2).add (l4.const_mul 2)).add ((l2.pow 2).const_mul K)).const_mul 4
    have l6 := (Real.continuous_sqrt.tendsto _).comp l5
    simp only [mul_zero, add_zero, zero_pow two_ne_zero, Real.sqrt_zero] at l6
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) l6
    refine Real.le_sqrt_of_sq_le ?_
    have g1 := norm_sub_sq_le hBh hB0 (ScalarSpace.labForm_garding C R c) (k p.1).toS (k p.2).toS
    rwa [← dist_eq_norm, ← dist_eq_norm] at g1
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hw0 : (B w w).re = 0 := tendsto_nhds_unique ((hBc.tendsto w).comp hw) lk
  have hw1 : scalarIncl N w = hm.toLp _ :=
    tendsto_nhds_unique (((scalarIncl N).continuous.tendsto w).comp hw) lL
  obtain ⟨g, rfl⟩ := ScalarSpace.exists_h1Fun w
  have hg : g.ψ =ᵐ[volume] fun x => (‖f.ψ x‖ : ℂ) :=
    (MemLp.toLp_eq_toLp_iff g.ψ_memLp hm).1 hw1
  let h : H1Fun N :=
    { ψ := fun x => (‖f.ψ x‖ : ℂ)
      grad := g.grad
      ψ_memLp := hm
      grad_memLp := g.grad_memLp
      weak := fun j a => (g.weak j a).congr_ae hg .rfl }
  refine ⟨h, fun _ => rfl, ?_⟩
  rw [← hBs, (ScalarSpace.toS_eq_iff h g).2 hg.symm, hw0]

end F5

end D69N
