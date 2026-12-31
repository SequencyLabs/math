import Results.Wall.TwoCharge.Core
import Results.Wall.Filters
import Results.Wall.Counts

/-! Package A16: the second order bound for the charge fluctuations. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ContDiff
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace TwoCharge

variable {n : ℕ}

/-- The restriction to a large box converges to the identity. -/
theorem tendsto_box (v : Sec n) : Tendsto (fun R : ℕ => mo (box (R : ℝ)) v) atTop (𝓝 v) := by
  have key : Tendsto (fun R : ℕ => ‖mo (box (R : ℝ)) v - v‖ ^ 2) atTop (𝓝 0) := by
    have e : ∀ R : ℕ, ‖mo (box (R : ℝ)) v - v‖ ^ 2
        = ∑ s, ∫ x, ‖((box (R : ℝ) x : ℝ) : ℂ) * cf v s x - cf v s x‖ ^ 2 := by
      intro R
      rw [norm_sq_sec]
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
      filter_upwards [cf_sub (mo (box (R : ℝ)) v) v s, cf_mo (good_box (R : ℝ)) v s] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    simp only [e]
    rw [show (0 : ℝ) = ∑ _s : Spin n, 0 by simp]
    refine tendsto_finsetSum _ fun s _ => ?_
    rw [show (0 : ℝ) = ∫ _x : Pos n, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖cf v s x‖ ^ 2)
      (fun R => ?_) (integrable_norm_sq v s) (fun R => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (((Complex.measurable_ofReal.comp (good_box (R : ℝ)).meas).aestronglyMeasurable.mul
        (memLp_cf v s).aestronglyMeasurable).sub (memLp_cf v s).aestronglyMeasurable).norm.pow 2
    · rw [Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      unfold box
      by_cases hx : x ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ (R : ℝ)}
      · rw [indicator_of_mem hx, Complex.ofReal_one, one_mul, sub_self, norm_zero]
        exact norm_nonneg _
      · rw [indicator_of_notMem hx, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
    · refine tendsto_const_nhds.congr' ?_
      have h : ∀ᶠ R : ℕ in atTop, ∀ i, ‖x i‖ ≤ (R : ℝ) := by
        rw [eventually_all]
        exact fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      filter_upwards [h] with R hR
      unfold box
      rw [indicator_of_mem (show x ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ (R : ℝ)} from hR),
        Complex.ofReal_one, one_mul, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := key.sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun R => Real.sqrt_sq (norm_nonneg _)

theorem box_box (R : ℝ) (v : Sec n) : mo (box R) (mo (box R) v) = mo (box R) v := by
  rw [mo_mo (good_box R) (good_box R)]
  have e : (fun x : Pos n => box R x * box R x) = box R := by
    funext x
    unfold box
    by_cases hx : x ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ R}
    · rw [indicator_of_mem hx, mul_one]
    · rw [indicator_of_notMem hx, mul_zero]
  rw [e]

/-- The second order bound for all elements of `Sec n`. -/
theorem core_all {ρ : ℝ} (σ : Smear) (hρ : 0 < ρ) (hσ : σ.η ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mol : Molecule) (n : ℕ) (W : Wins ρ) (ψ : Sec n) (t : ℝ), |t| ≤ 1 →
      |(inner ℂ (expOp t W.tot n ψ) (mo (dd σ mol) (expOp (-t) W.tot n ψ))).re
          - (inner ℂ ψ (mo (dd σ mol) ψ)).re|
        ≤ C * t ^ 2 * ((inner ℂ ψ (mo (dd σ mol) ψ)).re + ∑ j, ‖Nw W j ψ‖ ^ 2) := by
  obtain ⟨C, hC0, h⟩ := core σ hρ hσ
  refine ⟨C, hC0, fun mol n W ψ t ht => ?_⟩
  set D : Sec n →L[ℂ] Sec n := mo (dd σ mol) with hD
  set ψR : ℕ → Sec n := fun R => mo (box (R : ℝ)) ψ with hψR
  have hlim : Tendsto ψR atTop (𝓝 ψ) := tendsto_box ψ
  have happ : ∀ (A : Sec n →L[ℂ] Sec n), Tendsto (fun R => A (ψR R)) atTop (𝓝 (A ψ)) :=
    fun A => (A.continuous.tendsto _).comp hlim
  have hpair : ∀ (A B : Sec n →L[ℂ] Sec n),
      Tendsto (fun R => (inner ℂ (A (ψR R)) (D (B (ψR R)))).re) atTop
        (𝓝 (inner ℂ (A ψ) (D (B ψ))).re) := fun A B =>
    (Complex.continuous_re.tendsto _).comp
      ((happ A).inner ((D.continuous.tendsto _).comp (happ B)))
  have h1 := ((hpair (expOp t W.tot n) (expOp (-t) W.tot n)).sub
    (hpair (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _))).abs
  have h2 := ((hpair (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)).add
    (tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (happ (Nw W j)).norm.pow 2)).const_mul (C * t ^ 2)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  have hlarge : ∀ᶠ R : ℕ in atTop, ∀ j, ‖W.p j‖ + 4 * ρ ≤ (R : ℝ) := by
    rw [eventually_all]
    exact fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlarge] with R hR
  exact h mol n W (ψR R) R (box_box _ _) hR t ht

/-- The short repulsion is integrable against every state. -/
theorem integrable_vshort (σ : Smear) (Φ : H1State n) (s : Spin n) :
    Integrable (fun x => vshort σ x * ‖Φ.ψ s x‖ ^ 2) := by
  have hψ : Integrable (fun x => ‖Φ.ψ s x‖ ^ 2) :=
    (Φ.ψ_memLp s).integrable_norm_pow two_ne_zero
  have hg0 : Measurable σ.g0 := by
    refine (measurable_const.div measurable_norm).sub ?_
    exact (Smear.g_smooth σ).continuous.measurable
  have e : (fun x => vshort σ x * ‖Φ.ψ s x‖ ^ 2)
      = fun x => ∑ i, ∑ j with i < j, σ.g0 (x i - x j) * ‖Φ.ψ s x‖ ^ 2 := by
    funext x
    unfold vshort
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  rw [e]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_filter.1 hj).2.ne
  refine (((Φ.coulomb_integrable s).2 i j hij).add (hψ.const_mul (σ.g 0))).mono' ?_
    (ae_of_all _ fun x => ?_)
  · exact (hg0.comp ((measurable_pi_apply i).sub
      (measurable_pi_apply j))).aestronglyMeasurable.mul hψ.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖Φ.ψ s x‖ ^ 2),
      Pi.add_apply, div_eq_mul_one_div, mul_comm (‖Φ.ψ s x‖ ^ 2), ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := (Smear.g_bounds σ (x i - x j)).1
    have h2 := (Smear.g_bounds σ (x i - x j)).2
    have h3 : (0 : ℝ) ≤ 1 / ‖x i - x j‖ := by positivity
    rw [Real.norm_eq_abs, Smear.g0, abs_le]
    constructor <;> linarith

/-- `Σ_j ‖n_j Φ‖²` is bounded by the short repulsion. -/
theorem sum_Nw_le {ρ : ℝ} (σ : Smear) {C : ℝ}
    (hcount : ∀ (n m : ℕ) (x : Pos n) (K : Fin m → Set E3), Function.Injective x →
      Pairwise (Function.onFun Disjoint K) → (∀ j, ∀ u ∈ K j, ∀ v ∈ K j, ‖u - v‖ ≤ 8 * ρ) →
        ∑ j, cnt (K j) x ^ 2 ≤ C * (vshort σ x + n))
    (hρ : 0 < ρ) (W : Wins ρ) (Φ : H1State n) :
    ∑ j, ‖Nw W j Φ.toL2‖ ^ 2 ≤ C * (avg (vshort σ) Φ.ψ + n * Φ.normSq) := by
  have hψ : ∀ s, Integrable (fun x => ‖Φ.ψ s x‖ ^ 2) := fun s =>
    (Φ.ψ_memLp s).integrable_norm_pow two_ne_zero
  have hcnt : ∀ j : Fin W.m, Good (fun x : Pos n => cnt (win ρ (W.p j)) x) := fun j =>
    good_cnt measurableSet_ball
  have hi : ∀ (j : Fin W.m) (s : Spin n),
      Integrable (fun x => cnt (win ρ (W.p j)) x ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
    intro j s
    obtain ⟨B, hB⟩ := (hcnt j).bdd
    refine (hψ s).bdd_mul (c := B ^ 2) ((hcnt j).meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have e : ∀ j, ‖Nw W j Φ.toL2‖ ^ 2
      = ∑ s, ∫ x, cnt (win ρ (W.p j)) x ^ 2 * ‖Φ.ψ s x‖ ^ 2 := by
    intro j
    rw [norm_sq_sec]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
    filter_upwards [cf_mo (hcnt j) Φ.toL2 s, Φ.coeFn_toL2 s] with x h1 h2
    unfold Nw
    rw [h1, show cf Φ.toL2 s x = Φ.ψ s x from h2, norm_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hs : ∀ s : Spin n, ∑ j, ∫ x, cnt (win ρ (W.p j)) x ^ 2 * ‖Φ.ψ s x‖ ^ 2
      ≤ C * ((∫ x, vshort σ x * ‖Φ.ψ s x‖ ^ 2) + n * ∫ x, ‖Φ.ψ s x‖ ^ 2) := by
    intro s
    have i1 := integrable_vshort σ Φ s
    have i2 := (hψ s).const_mul (n : ℝ)
    rw [← integral_finsetSum _ fun j _ => hi j s, ← integral_const_mul, ← integral_add i1 i2,
      ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => hi j s)
      ((i1.add i2).const_mul C) ?_
    filter_upwards [ae_injective n] with x hx
    have h := hcount n W.m x (fun j => win ρ (W.p j)) hx
      (fun i j hij => win_disjoint hρ W hij) (fun j u hu v hv => by
        rw [win, mem_ball] at hu hv
        rw [← dist_eq_norm]
        linarith [dist_triangle_right u v (W.p j)])
    rw [← Finset.sum_mul, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  simp only [e]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun s _ => hs s).trans_eq ?_
  unfold avg H1State.normSq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

end TwoCharge

open TwoCharge

theorem two_charge {ρ : ℝ} {k : ℕ} (T : Fin k → Test ρ) (σ : Smear) (hσ : σ.η ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mol : Molecule) (m : ℕ) (p : Fin m → E3),
      (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) → ∀ w : Fin m → Fin k → ℝ, IsWeight w →
        ∀ (n : ℕ) (Φ Φp Φm : H1State n) (t : ℝ), |t| ≤ 1 →
          Φp.toL2 = expOp t (siteOp T p w) n Φ.toL2 →
          Φm.toL2 = expOp (-t) (siteOp T p w) n Φ.toL2 →
            |(∑ s, ∫ x, (dd σ mol x : ℂ) * (starRingEnd ℂ (Φp.ψ s x) * Φm.ψ s x) : ℂ).re
                - avg (dd σ mol) Φ.ψ|
              ≤ C * t ^ 2 * (avg (dd σ mol) Φ.ψ + avg (vshort σ) Φ.ψ + n * Φ.normSq) := by
  have hρ : 0 < ρ := σ.η0.trans_le hσ
  obtain ⟨C₁, hC₁, hcore⟩ := core_all σ hρ hσ
  obtain ⟨C₂, hC₂, hcount⟩ := count_sq_le σ (8 * ρ)
  refine ⟨C₁ * max 1 C₂, mul_nonneg hC₁ (le_trans zero_le_one (le_max_left _ _)), ?_⟩
  intro mol m p hp w hw n Φ Φp Φm t ht hΦp hΦm
  obtain ⟨W, -, -, -, htot⟩ := exists_wins T p hp hw
  have htot' : W.tot = siteOp T p w := funext htot
  rw [← htot'] at hΦp hΦm
  have h := hcore mol n W Φ.toL2 t ht
  rw [← hΦp, ← hΦm] at h
  -- translation into integrals
  have e1 : (inner ℂ Φp.toL2 (mo (dd σ mol) Φm.toL2) : ℂ)
      = ∑ s, ∫ x, (dd σ mol x : ℂ) * (starRingEnd ℂ (Φp.ψ s x) * Φm.ψ s x) := by
    rw [inner_mo (good_dd σ mol)]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
    filter_upwards [Φp.coeFn_toL2 s, Φm.coeFn_toL2 s] with x h1 h2
    rw [show cf Φp.toL2 s x = Φp.ψ s x from h1, show cf Φm.toL2 s x = Φm.ψ s x from h2]
  have hψ : ∀ s, Integrable (fun x => ‖Φ.ψ s x‖ ^ 2) := fun s =>
    (Φ.ψ_memLp s).integrable_norm_pow two_ne_zero
  have e2 : (inner ℂ Φ.toL2 (mo (dd σ mol) Φ.toL2) : ℂ).re = avg (dd σ mol) Φ.ψ := by
    have e3 : (inner ℂ Φ.toL2 (mo (dd σ mol) Φ.toL2) : ℂ) = (avg (dd σ mol) Φ.ψ : ℂ) := by
      rw [inner_mo (good_dd σ mol), avg, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [Φ.coeFn_toL2 s] with x h1
      rw [show cf Φ.toL2 s x = Φ.ψ s x from h1, Complex.conj_mul', Complex.ofReal_mul,
        Complex.ofReal_pow]
    rw [e3, Complex.ofReal_re]
  rw [e1, e2] at h
  have hA : 0 ≤ avg (dd σ mol) Φ.ψ :=
    Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
      mul_nonneg (dd_nonneg σ mol x) (by positivity)
  have hV : 0 ≤ avg (vshort σ) Φ.ψ := by
    refine Finset.sum_nonneg fun s _ => integral_nonneg_of_ae ?_
    filter_upwards [ae_injective n] with x hx
    exact mul_nonneg (vshort_nonneg σ hx) (by positivity)
  have hN : 0 ≤ (n : ℝ) * Φ.normSq :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun s _ => integral_nonneg fun x => by positivity)
  have hsum := sum_Nw_le σ (fun n m x K => hcount n m x K) hρ W Φ
  have key : avg (dd σ mol) Φ.ψ + ∑ j, ‖Nw W j Φ.toL2‖ ^ 2
      ≤ max 1 C₂ * (avg (dd σ mol) Φ.ψ + avg (vshort σ) Φ.ψ + n * Φ.normSq) := by
    have m1 : (1 : ℝ) ≤ max 1 C₂ := le_max_left _ _
    have m2 : C₂ ≤ max 1 C₂ := le_max_right _ _
    have h1 : 1 * avg (dd σ mol) Φ.ψ ≤ max 1 C₂ * avg (dd σ mol) Φ.ψ :=
      mul_le_mul_of_nonneg_right m1 hA
    have h2 : C₂ * (avg (vshort σ) Φ.ψ + n * Φ.normSq)
        ≤ max 1 C₂ * (avg (vshort σ) Φ.ψ + n * Φ.normSq) :=
      mul_le_mul_of_nonneg_right m2 (add_nonneg hV hN)
    rw [add_assoc, mul_add]
    linarith
  refine h.trans ((mul_le_mul_of_nonneg_left key (mul_nonneg hC₁ (sq_nonneg t))).trans_eq ?_)
  ring

end Results.Wall
