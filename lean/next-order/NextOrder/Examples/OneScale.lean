module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Finite sets with small exponential sums on one scale (node X08)

`one_scale`: there are `M` points `a i` in `[0,1]` such that `|∑ i, exp (i η (a i))| ≤ δ M` for all
real `η` with `16/δ ≤ |η| ≤ Λ`, if `Λ` is not too large (`hbig`).  Proof: independent uniformly
distributed points, Hoeffding's inequality at the points `j δ/4`, and the Lipschitz bound of the
sum in `η`.  This replaces the random Cantor set of Section 10 of the paper; every scale is chosen
separately.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Real

namespace NextOrder.Ex

/-- The law of `M` independent uniformly distributed points of `[0,1]`. -/
noncomputable abbrev unifM (M : ℕ) : Measure (Fin M → ℝ) :=
  Measure.pi fun _ => (volume.restrict (Set.Icc (0 : ℝ) 1))

theorem isProbabilityMeasure_unit :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

attribute [local instance] isProbabilityMeasure_unit

/-- Hoeffding's inequality for `∑ i, f (a i)` with independent uniformly distributed `a i`. -/
theorem dev_bound (M : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    (m t : ℝ) (ht : 0 ≤ t) (hm : ∫ x in Set.Icc (0 : ℝ) 1, f x ≤ m) :
    (unifM M).real {a | (M : ℝ) * (m + t) ≤ ∑ i, f (a i)} ≤ Real.exp (-(M * t ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set e := ∫ x in Set.Icc (0 : ℝ) 1, f x with he
  let X : Fin M → (Fin M → ℝ) → ℝ := fun i a => f (a i) - e
  have hind : iIndepFun X (unifM M) :=
    iIndepFun_pi (X := fun _ x => f x - e) (fun _ => (hf.sub_const e).aemeasurable)
  have hsub : ∀ i ∈ Finset.univ, HasSubgaussianMGF (X i) 1 (unifM M) := by
    intro i _
    have h1 : HasSubgaussianMGF (fun x => f x - e) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have := hasSubgaussianMGF_of_mem_Icc (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
        (hf.aemeasurable) (Eventually.of_forall hb)
      convert this using 1
      ext; norm_num
    have hmp : Measure.map (fun a : Fin M → ℝ => a i) (unifM M) =
        volume.restrict (Set.Icc (0 : ℝ) 1) :=
      (measurePreserving_eval (fun _ : Fin M => volume.restrict (Set.Icc (0 : ℝ) 1)) i).map_eq
    exact HasSubgaussianMGF.of_map (Y := fun a : Fin M → ℝ => a i)
      (measurable_pi_apply i).aemeasurable (hmp ▸ h1)
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub (ε := M * t) (by positivity)
  refine (measureReal_mono ?_ ?_).trans (this.trans (le_of_eq ?_))
  · intro a ha
    simp only [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at ha ⊢
    nlinarith
  · exact measure_ne_top _ _
  · congr 1
    simp
    field_simp

/-- One scale: `M` points with small exponential sums for `16/δ ≤ |η| ≤ Λ`. -/
theorem one_scale (M : ℕ) (δ Λ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΛ : 0 ≤ Λ)
    (hbig : 4 * (8 * Λ / δ + 3) * Real.exp (-(M * δ ^ 2 / 32)) < 1) :
    ∃ a : Fin M → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ η : ℝ, 16 / δ ≤ |η| → |η| ≤ Λ →
        ‖∑ i, Complex.exp (Complex.I * η * a i)‖ ≤ δ * M := by
  -- means
  have hmean : ∀ η : ℝ, 8 / δ ≤ |η| →
      |∫ x in Set.Icc (0 : ℝ) 1, Real.cos (η * x)| ≤ δ / 4 ∧
      |∫ x in Set.Icc (0 : ℝ) 1, Real.sin (η * x)| ≤ δ / 4 := by
    intro η hη
    have h8 : 0 < 8 / δ := by positivity
    have hη0 : η ≠ 0 := fun h => by rw [h, abs_zero] at hη; linarith
    have hinv : |η⁻¹| ≤ δ / 8 := by
      rw [abs_inv]; refine (inv_anti₀ h8 hη).trans (le_of_eq ?_); field_simp
    have h1 : ∫ x in Set.Icc (0 : ℝ) 1, Real.cos (η * x) = η⁻¹ * Real.sin η := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hη0]
      simp
    have h2 : ∫ x in Set.Icc (0 : ℝ) 1, Real.sin (η * x) = η⁻¹ * (1 - Real.cos η) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hη0]
      simp
    rw [h1, h2, abs_mul, abs_mul]
    have h3 := Real.abs_sin_le_one η
    have h4 : |1 - Real.cos η| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.cos_le_one η, Real.neg_one_le_cos η]
    constructor
    · nlinarith [abs_nonneg η⁻¹, abs_nonneg (Real.sin η)]
    · nlinarith [abs_nonneg η⁻¹, abs_nonneg (1 - Real.cos η)]
  let n : ℕ := ⌈4 * Λ / δ⌉₊
  let net : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter fun j => 8 / δ ≤ |(j : ℝ) * (δ / 4)|
  let F : Fin 4 → ℝ → ℝ → ℝ := ![fun η x => Real.cos (η * x), fun η x => -Real.cos (η * x),
    fun η x => Real.sin (η * x), fun η x => -Real.sin (η * x)]
  let B : ℤ → Fin 4 → Set (Fin M → ℝ) := fun j k =>
    {a | (M : ℝ) * (δ / 4 + δ / 4) ≤ ∑ i, F k (j * (δ / 4)) (a i)}
  have hB : ∀ j ∈ net, ∀ k, (unifM M).real (B j k) ≤ Real.exp (-(M * δ ^ 2 / 32)) := by
    intro j hj k
    have hj' : 8 / δ ≤ |(j : ℝ) * (δ / 4)| := (Finset.mem_filter.1 hj).2
    obtain ⟨hc, hs⟩ := hmean _ hj'
    rw [abs_le] at hc hs
    have key := dev_bound M (F k (j * (δ / 4)))
      (by fin_cases k <;> simp only [F] <;> simp <;> fun_prop)
      (fun x => by
        fin_cases k <;> simp only [F] <;> simp <;> constructor <;>
          linarith [Real.cos_le_one (j * (δ / 4) * x), Real.neg_one_le_cos (j * (δ / 4) * x),
            Real.sin_le_one (j * (δ / 4) * x), Real.neg_one_le_sin (j * (δ / 4) * x)])
      (δ / 4) (δ / 4) (by positivity)
      (by fin_cases k <;> simp only [F] <;> simp [integral_neg] <;> linarith)
    refine key.trans (le_of_eq ?_)
    congr 1; ring
  let bad : Set (Fin M → ℝ) := ⋃ j ∈ net, ⋃ k : Fin 4, B j k
  have hcard : (net.card : ℝ) ≤ 8 * Λ / δ + 3 := by
    have h1 : net.card ≤ 2 * n + 1 := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Int.card_Icc]; omega
    have h2 : (n : ℝ) < 4 * Λ / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (net.card : ℝ) ≤ 2 * n + 1 := by exact_mod_cast h1
    have : 8 * Λ / δ = 2 * (4 * Λ / δ) := by ring
    linarith
  have hbad : (unifM M).real bad < 1 := by
    have h1 : (unifM M).real bad ≤ ∑ j ∈ net, ∑ k : Fin 4, (unifM M).real (B j k) := by
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact measureReal_iUnion_fintype_le _
    refine h1.trans_lt (lt_of_le_of_lt (Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun k _ => hB j hj k) ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine lt_of_le_of_lt ?_ hbig
    have he := Real.exp_pos (-(M * δ ^ 2 / 32))
    push_cast
    nlinarith
  have hfull : (unifM M).real (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [measureReal_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
    simp only [Measure.real, Measure.pi_pi]
    simp
  obtain ⟨a, ha⟩ : ∃ a, a ∉ bad ∪ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)ᶜ := by
    by_contra hcon
    push Not at hcon
    have h1 : (unifM M).real Set.univ ≤ (unifM M).real bad + 0 := by
      rw [← hfull]
      exact le_trans (measureReal_mono (fun x _ => hcon x) (measure_ne_top _ _))
        (measureReal_union_le _ _)
    rw [probReal_univ] at h1
    linarith
  rw [Set.mem_union, not_or, Set.notMem_compl_iff] at ha
  have haI : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1 := fun i => ha.2 i (Set.mem_univ i)
  refine ⟨a, haI, fun η hη1 hη2 => ?_⟩
  -- nearest net point
  let j : ℤ := round (η / (δ / 4))
  have hj1 : |η - j * (δ / 4)| ≤ δ / 8 := by
    have := abs_sub_round (η / (δ / 4))
    have h2 : η - j * (δ / 4) = (η / (δ / 4) - j) * (δ / 4) := by field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
    have h3 : |η / (δ / 4) - j| * (δ / 4) ≤ 1 / 2 * (δ / 4) :=
      mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have h16 : 8 / δ ≤ |(j : ℝ) * (δ / 4)| := by
    have h1 : |η| ≤ |(j : ℝ) * (δ / 4)| + δ / 8 := by
      have := abs_sub_abs_le_abs_sub η (j * (δ / 4)); linarith
    have h2 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : 16 / δ = 16 * (1 / δ) := by ring
    have h4 : 8 / δ = 8 * (1 / δ) := by ring
    rw [h3] at hη1; rw [h4]; linarith
  have hjn : j ∈ net := by
    refine Finset.mem_filter.2 ⟨?_, h16⟩
    have h1 : |η / (δ / 4)| ≤ n := by
      rw [abs_div, abs_of_pos (by positivity : 0 < δ / 4)]
      refine le_trans ?_ (Nat.le_ceil _)
      rw [div_le_div_iff₀ (by positivity) hδ]; nlinarith
    have h0 : |η / (δ / 4) - j| ≤ 1 / 2 := abs_sub_round (η / (δ / 4))
    rw [abs_le] at h1 h0
    have h5 : (j : ℝ) < n + 1 := by linarith [h0.1, h1.2]
    have h6 : (-(n : ℝ) - 1) < j := by linarith [h0.2, h1.1]
    rw [Finset.mem_Icc]
    constructor
    · have : (-(n : ℤ) - 1 : ℤ) < j := by exact_mod_cast h6
      omega
    · have : j < (n : ℤ) + 1 := by exact_mod_cast h5
      omega
  have hnot : ∀ k, ∑ i, F k (j * (δ / 4)) (a i) < M * (δ / 4 + δ / 4) := by
    intro k
    by_contra hcon
    push Not at hcon
    exact ha.1 (Set.mem_biUnion hjn (Set.mem_iUnion.2 ⟨k, hcon⟩))
  have c0 := hnot 0; have c1 := hnot 1; have c2 := hnot 2; have c3 := hnot 3
  simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.sum_neg_distrib]
    at c0 c1 c2 c3
  set β := (j : ℝ) * (δ / 4) with hβ
  have hz : ∑ i, Complex.exp (Complex.I * β * a i) =
      ((∑ i, Real.cos (β * a i) : ℝ) : ℂ) + ((∑ i, Real.sin (β * a i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_mul_I]; congr 1; ring
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : ‖∑ i, Complex.exp (Complex.I * β * a i)‖ ≤ 7 / 8 * (δ * M) := by
    rw [hz, Complex.norm_add_mul_I]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : (∑ i, Real.cos (β * a i)) ^ 2 ≤ (M * δ / 2) ^ 2 := by
      apply sq_le_sq'  <;> linarith
    have e2 : (∑ i, Real.sin (β * a i)) ^ 2 ≤ (M * δ / 2) ^ 2 := by
      apply sq_le_sq'  <;> linarith
    nlinarith [sq_nonneg (M * δ)]
  have h2 : ‖∑ i, Complex.exp (Complex.I * η * a i) - ∑ i, Complex.exp (Complex.I * β * a i)‖ ≤
      1 / 8 * (δ * M) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ,
        ‖Complex.exp (Complex.I * η * a i) - Complex.exp (Complex.I * β * a i)‖ ≤ δ / 8 := by
      intro i _
      have e1 : Complex.exp (Complex.I * η * a i) - Complex.exp (Complex.I * β * a i) =
          Complex.exp (Complex.I * (β * a i : ℝ)) *
            (Complex.exp (Complex.I * ((η - β) * a i : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2 <;> push_cast <;> ring
      rw [e1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (haI i).1]
      nlinarith [(haI i).1, (haI i).2, abs_nonneg (η - β)]
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp; ring
  have h3 := norm_add_le (∑ i, Complex.exp (Complex.I * η * a i) -
    ∑ i, Complex.exp (Complex.I * β * a i))
    (∑ i, Complex.exp (Complex.I * β * a i))
  rw [sub_add_cancel] at h3
  linarith

end NextOrder.Ex
