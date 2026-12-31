import Results.Exchange.Comparison.Core

/-! Package B3: the weak inequality, after removing the cut-off. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Cmp

variable {n : ℕ}

/-- A test function that is `1` on a compact set. -/
theorem exists_one_on {K : Set (Pos n)} (hK : IsCompact K) :
    ∃ φ : H1Fun n, ∀ x ∈ K, ‖φ.ψ x‖ = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hR0 : (0 : ℝ) < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨H1Fun.ofTest _ (isTestFunction_cutoff n hR0), fun x hx => ?_⟩
  have h : cutoff n (max R 1) x = 1 :=
    cutoff_eq_one n hR0 x fun j => (norm_le_pi_norm x j).trans ((hR x hx).trans (le_max_left _ _))
  change ‖(cutoff n (max R 1) x : ℂ)‖ = 1
  rw [h, Complex.ofReal_one, norm_one]

/-- **The weak inequality.**  If `(-½Δ + V) S ≥ 0` pointwise in `Ω`, off the singular set and off
`Z`, then the form of `S` against a nonnegative `w ∈ H¹` that is supported in a compact subset of
`Ω` and vanishes on `Z` is nonnegative. -/
theorem weak_super (C : Fin n → E3) {V : Pos n → ℝ} (hVm : Measurable V) {c : ℝ}
    (hV : ∀ x, |V x| ≤ Qw C x + c) {Ω K : Set (Pos n)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {S : Pos n → ℝ} (hS : LocallyLipschitzOn Ω S)
    (hS2 : ∀ x ∈ Ω, x ∉ sing C → ContDiffAt ℝ 2 S x) {Z : Set (Pos n)} (hZ : MeasurableSet Z)
    (hsup : ∀ x ∈ Ω, x ∉ sing C → x ∉ Z → 0 ≤ -(1 / 2) * lapR S x + V x * S x)
    (w : H1Fun n) {f : Pos n → ℝ} (hf : ∀ x, w.ψ x = f x) (h0 : ∀ x, 0 ≤ f x)
    (hfK : ∀ x ∉ K, f x = 0) (hfZ : ∀ᵐ x, x ∈ Z → f x = 0) :
    0 ≤ 1 / 2 * (∑ p, ∫ x, gr w p x * fderiv ℝ S x (bv p)) + ∫ x, V x * (f x * S x) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set K' := Metric.cthickening δ K with hK'
  have hK'c : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ K' := Metric.self_subset_cthickening K
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_bound hΩ hK'c hδΩ hS
  have hSc : ContinuousOn S Ω := hS.continuousOn
  have hwK : ∀ x ∉ K, w.ψ x = 0 := fun x hx => by rw [hf, hfK x hx, Complex.ofReal_zero]
  have hsupp : ∀ᶠ m in atTop, tsupport (mol m w) ⊆ K' := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
      with m hm
    refine (closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening).trans
      (Metric.cthickening_mono hm.le K)
    by_contra h
    exact hx (mol_eq_zero m w hwK h)
  set ρ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hρ
  have hρ0 : ∀ m, 0 < ρ m := fun m => by positivity
  have hρt : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hineq := fun m => weak_cut C hVm hV hΩ hK'c hδΩ hSc hS2 hZ hsup w hf h0 hfZ hsupp hL
    (hρ0 m)
  have haeS : ∀ᵐ x : Pos n, x ∉ sing C := measure_eq_zero_iff_ae_notMem.1 (volume_sing C)
  have lim1 : ∀ p, Tendsto (fun m => ∫ x, gr w p x * fac1 C (ρ m) K' S p x) atTop
      (𝓝 (1 / 2 * ∫ x, gr w p x * fderiv ℝ S x (bv p))) := fun p => by
    have hB : MemLp (K'.indicator fun _ => L * ‖(bv p : Pos n)‖) 2 volume :=
      memLp_indicator_const 2 hK'c.measurableSet.nullMeasurableSet _ (Or.inr hK'c.measure_lt_top.ne)
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖gr w p x‖ * ‖K'.indicator (fun _ => L * ‖(bv p : Pos n)‖) x‖)
      (fun m => ?_) ?_ (fun m => .of_forall fun x => ?_) ?_
    · exact (memLp_gr w p).aestronglyMeasurable.mul
        (memLp_fac1 C (ρ m) hK'c hL p).aestronglyMeasurable
    · exact (memLp_gr w p).norm.integrable_mul hB.norm
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hx : x ∈ K'
      · rw [fac1, Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg hL0 (norm_nonneg _))]
        have h1 := hL x hx (bv p)
        have h2 : |eta C (ρ m) x| ≤ 1 := by
          rw [abs_of_nonneg (eta_nonneg C _ x)]
          exact eta_le_one C _ x
        have h3 := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
        have h4 := mul_nonneg (abs_nonneg (eta C (ρ m) x)) (abs_nonneg (fderiv ℝ S x (bv p)))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · rw [fac1, Set.indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    · filter_upwards [haeS, grad_zero_outside hK.isClosed w hwK p] with x hx hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_eta C hx hρ0 hρt] with m hm
      by_cases hxK : x ∈ K
      · rw [fac1, Set.indicator_of_mem (hKK' hxK), hm.1]
        ring
      · rw [hg hxK]
        ring
  have lim2 : Tendsto (fun m => ∫ x, f x * (fac2 C (ρ m) K' S x + fac3 C (ρ m) K' V S x)) atTop
      (𝓝 (∫ x, V x * (f x * S x))) := by
    obtain ⟨M, hM0, hM⟩ := exists_fderiv_eta_bound C
    obtain ⟨φ, hφ⟩ := exists_one_on hK'c
    obtain ⟨BS, hBS⟩ := hK'c.exists_bound_of_continuousOn (hSc.mono hδΩ)
    set A : ℝ := 1 / 2 * ∑ p : Fin n × Fin 3, M * ‖(bv p : Pos n)‖ * (L * ‖(bv p : Pos n)‖)
      with hA
    have hA0 : 0 ≤ A := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => ?_)
      exact mul_nonneg (mul_nonneg hM0 (norm_nonneg _)) (mul_nonneg hL0 (norm_nonneg _))
    refine tendsto_integral_of_dominated_convergence
      (fun x => (A + |BS|) * (Qw C x * (‖w.ψ x‖ * ‖φ.ψ x‖))
        + (|c| * |BS|) * (‖w.ψ x‖ * ‖φ.ψ x‖))
      (fun m => ?_) ?_ (fun m => .of_forall fun x => ?_) ?_
    · have hfm : AEStronglyMeasurable f volume := by
        have e : f = fun x => (w.ψ x).re := funext fun x => by rw [hf, Complex.ofReal_re]
        rw [e]
        exact Complex.continuous_re.comp_aestronglyMeasurable w.ψ_memLp.aestronglyMeasurable
      exact hfm.mul ((memLp_fac2 C (hρ0 m) hK'c hL).aestronglyMeasurable.add
        (memLp_fac3 C hVm hV (hρ0 m) hK'c (hSc.mono hδΩ)).aestronglyMeasurable)
    · exact ((integrable_Qw_mul C w φ).const_mul _).add ((integrable_norm_mul w φ).const_mul _)
    · have hQ := Qw_nonneg C x
      by_cases hx : x ∈ K'
      swap
      · rw [fac2, fac3, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero,
          mul_zero, norm_zero]
        positivity
      have hfx : ‖w.ψ x‖ = f x := by rw [hf, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
      rw [hφ x hx, mul_one, hfx, norm_mul, Real.norm_of_nonneg (h0 x), Real.norm_eq_abs]
      have h2 : |fac2 C (ρ m) K' S x| ≤ A * Qw C x := by
        rw [fac2, Set.indicator_of_mem hx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          hA, mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun p _ => ?_)) (by norm_num)
        rw [abs_mul]
        refine (mul_le_mul (hM (ρ m) (hρ0 m) x (bv p)) (hL x hx (bv p)) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hM0 (norm_nonneg _)) hQ)).trans_eq ?_
        ring
      have h3 : |fac3 C (ρ m) K' V S x| ≤ (Qw C x + |c|) * |BS| := by
        rw [fac3, Set.indicator_of_mem hx, abs_mul, abs_mul,
          abs_of_nonneg (eta_nonneg C _ x)]
        have h4 : |V x| ≤ Qw C x + |c| := (hV x).trans (by linarith [le_abs_self c])
        have h5 : |S x| ≤ |BS| := by
          have := hBS x hx
          rw [Real.norm_eq_abs] at this
          exact this.trans (le_abs_self _)
        refine mul_le_mul ?_ h5 (abs_nonneg _) (by positivity)
        exact (mul_le_of_le_one_right (abs_nonneg _) (eta_le_one C _ x)).trans h4
      have h6 := (abs_add_le _ _).trans (add_le_add h2 h3)
      refine (mul_le_mul_of_nonneg_left h6 (h0 x)).trans_eq ?_
      ring
    · filter_upwards [haeS] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_eta C hx hρ0 hρt] with m hm
      by_cases hxK : x ∈ K
      · rw [fac2, fac3, Set.indicator_of_mem (hKK' hxK), Set.indicator_of_mem (hKK' hxK), hm.1,
          hm.2]
        simp only [zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, mul_one]
        ring
      · rw [hfK x hxK]
        ring
  have h := (tendsto_finsetSum Finset.univ fun p _ => lim1 p).add lim2
  rw [← Finset.mul_sum] at h
  exact ge_of_tendsto' h hineq

end Cmp
end Results.Exchange
