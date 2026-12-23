module

public import Kinetic.Consequences

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! weak duality -/

theorem _root_.Kinetic.IsWeakGradient.comp_clm {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] (L : F →L[ℝ] F') {f : Pos d → F}
    {G : Fin d → Pos d → F} (h : IsWeakGradient f G) : IsWeakGradient (fun x => L (f x)) fun j x => L (G j x) where
  memLp := L.comp_memLp' h.memLp
  memLp_grad j := L.comp_memLp' (h.memLp_grad j)
  integral_eq j φ hφ hc := by
    have e := congrArg L (h.integral_eq j φ hφ hc)
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_of_memLp ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const) (hc.fderiv_apply ℝ _) h.memLp),
      ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_of_memLp hφ.continuous hc (h.memLp_grad j))] at e
    simpa using e

theorem lintegral_enorm_sq_eq {F : Type*} [NormedAddCommGroup F] {u : Pos d → F} (hu : MemLp u 2 volume) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow (by norm_num)) (.of_forall fun x => by positivity)]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem memLp_two_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Pos d → ℝ} (hu : MemLp u 2 volume) (e : F) :
    MemLp (fun x => u x • e) 2 volume :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight e).comp_memLp' hu

theorem weak_duality {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) {γ : OneBody d 1 →L[ℂ] OneBody d 1} (hγ : Admissible γ ρ)
    {V : Pos d → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {C : ℝ} (hVC : ∀ x, V x ≤ C) {ι : Type*} [Fintype ι]
    (φ : ι → Pos d → ℝ) (hφ : ∀ i, MemLp (φ i) 2 volume)
    (H : ∀ (f : Pos d → ℝ) (g : Fin d → Pos d → ℝ), IsWeakGradient f g →
      ∫ x, V x * f x ^ 2 ≤ (∑ j, ∫ x, g j x ^ 2) + ∑ i, (∫ x, φ i x * f x) ^ 2) :
    ∫⁻ x, ENNReal.ofReal (V x) * ENNReal.ofReal (ρ x) ≤ kinetic γ + ENNReal.ofReal (∑ i, ∫ x, φ i x ^ 2) := by
  obtain ⟨w, ψ, hw, hB, hd, hk⟩ := hγ.exists_bessel hρ
  have : Countable w := hw
  let e : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hΦm (i : ι) : MemLp (fun x => φ i x • e) 2 volume := memLp_two_smul (hφ i) e
  let Φ (i : ι) : OneBody d 1 := (hΦm i).toLp
  let Lr : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ).restrictScalars ℝ)
  let Li : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℝ := Complex.imCLM.comp ((EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ).restrictScalars ℝ)
  have hn (v : EuclideanSpace ℂ (Fin 1)) : ‖v‖ ^ 2 = Lr v ^ 2 + Li v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Complex.sq_norm, Complex.normSq_apply]
    simp [Lr, Li, pow_two]
  have hVb {u : Pos d → ℝ} (hu : MemLp u 2 volume) : Integrable fun x => V x * u x ^ 2 :=
    hu.integrable_sq.bdd_mul (c := C) hVm.aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_of_nonneg (hV0 x)]; exact hVC x)
  have key (n : w) : ∫⁻ x, ENNReal.ofReal (V x) * ‖ψ n x‖ₑ ^ 2 ≤ dirichlet (ψ n) + ∑ i, ‖inner ℂ (ψ n) (Φ i)‖ₑ ^ 2 := by
    by_cases hD : MemH1 (ψ n)
    · obtain ⟨G, hG⟩ := hD
      have hr := hG.comp_clm Lr
      have hi := hG.comp_clm Li
      have h1 := H _ _ hr
      have h2 := H _ _ hi
      have ir := hVb hr.memLp
      have ii := hVb hi.memLp
      have a1 : ∫⁻ x, ENNReal.ofReal (V x) * ‖ψ n x‖ₑ ^ 2 = ENNReal.ofReal ((∫ x, V x * Lr (ψ n x) ^ 2) + ∫ x, V x * Li (ψ n x) ^ 2) := by
        have i3 : Integrable fun x => V x * Lr (ψ n x) ^ 2 + V x * Li (ψ n x) ^ 2 := ir.add ii
        rw [← integral_add ir ii, ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun x =>
          add_nonneg (mul_nonneg (hV0 x) (sq_nonneg _)) (mul_nonneg (hV0 x) (sq_nonneg _)))]
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hV0 x), hn, mul_add]
      have a2 : dirichlet (ψ n) = ENNReal.ofReal ((∑ j, ∫ x, Lr (G j x) ^ 2) + ∑ j, ∫ x, Li (G j x) ^ 2) := by
        rw [Kinetic.dirichlet_eq hG, ← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun j _ =>
          add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_enorm_sq_eq (hG.memLp_grad j), ← integral_add (hr.memLp_grad j).integrable_sq (hi.memLp_grad j).integrable_sq]
        simp_rw [hn]
      have a3 (i : ι) : ‖inner ℂ (ψ n) (Φ i)‖ₑ ^ 2 = ENNReal.ofReal ((∫ x, φ i x * Lr (ψ n x)) ^ 2 + (∫ x, φ i x * Li (ψ n x)) ^ 2) := by
        have b1 : Integrable fun x => φ i x * Lr (ψ n x) := (hφ i).integrable_mul hr.memLp
        have b2 : Integrable fun x => φ i x * Li (ψ n x) := (hφ i).integrable_mul hi.memLp
        have b3 : inner ℂ (ψ n) (Φ i) = ∫ x, (((φ i x * Lr (ψ n x) : ℝ) : ℂ) - ((φ i x * Li (ψ n x) : ℝ) : ℂ) * Complex.I) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(hΦm i).coeFn_toLp] with x hx
          rw [hx, PiLp.inner_apply]
          apply Complex.ext <;> simp [e, Lr, Li]
        rw [b3, integral_sub b1.ofReal (b2.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
          ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        congr 1; simp; ring
      rw [a1, a2]
      simp_rw [a3]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← ENNReal.ofReal_add _ (Finset.sum_nonneg fun i _ => by positivity)]
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_add_distrib]; linarith
      · exact add_nonneg (Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg (Lr (G j x))) (Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg (Li (G j x)))
    · rw [Kinetic.dirichlet_eq_top hD, top_add]; exact le_top
  calc ∫⁻ x, ENNReal.ofReal (V x) * ENNReal.ofReal (ρ x)
      = ∫⁻ x, ∑' n, ENNReal.ofReal (V x) * ‖ψ n x‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hd] with x hx
        rw [← hx, ENNReal.tsum_mul_left]
    _ = ∑' n, ∫⁻ x, ENNReal.ofReal (V x) * ‖ψ n x‖ₑ ^ 2 :=
        lintegral_tsum fun n => hVm.ennreal_ofReal.aemeasurable.mul ((Lp.aestronglyMeasurable (ψ n)).eNorm.pow_const 2)
    _ ≤ ∑' n, (dirichlet (ψ n) + ∑ i, ‖inner ℂ (ψ n) (Φ i)‖ₑ ^ 2) := tsum_le_tsum key
    _ = kinetic γ + ∑ i, ∑' n, ‖inner ℂ (ψ n) (Φ i)‖ₑ ^ 2 := by
        rw [tsum_add, hk, Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
    _ ≤ kinetic γ + ∑ i, ‖Φ i‖ₑ ^ 2 := by gcongr with i; exact hB (Φ i)
    _ = _ := by
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [enorm_sq_eq_lintegral]
        have : ∫⁻ x, ‖Φ i x‖ₑ ^ 2 = ∫⁻ x, ‖φ i x • e‖ₑ ^ 2 := by
          refine lintegral_congr_ae ?_
          filter_upwards [(hΦm i).coeFn_toLp] with x hx
          rw [hx]
        rw [this, lintegral_enorm_sq_eq (hΦm i)]
        simp_rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

end NextOrder.Sphere
