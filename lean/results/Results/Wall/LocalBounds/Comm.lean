import Results.Wall.Fields
import Results.Wall.Locality
import Results.Wall.LocalBounds.Weight
import Results.Wall.LocalBounds.Slice

/-! The commutator of the field with the sum of the window operators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.LocalBounds

variable {n : ℕ}

/-- The field components are in `L²`. -/
theorem memLp_fld (Ψ : Sec (n + 1)) (σ : Fin 2) : MemLp (fun x => fld Ψ x σ) 2 volume :=
  (isFld_fld Ψ).memLp σ

/-- The field of a finite sum is the sum of the fields. -/
theorem fld_sum {ι : Type*} (t : Finset ι) (Ψ : ι → Sec (n + 1)) (σ : Fin 2) :
    ∀ᵐ x, fld (∑ i ∈ t, Ψ i) x σ = ∑ i ∈ t, fld (Ψ i) x σ := by
  have h : IsFld (∑ i ∈ t, Ψ i) (fun x σ => ∑ i ∈ t, fld (Ψ i) x σ) := by
    refine ⟨fun τ => memLp_finsetSum _ fun i _ => memLp_fld (Ψ i) τ, fun f => ?_⟩
    have hf : ∀ τ : Fin 2, MemLp (fun x => starRingEnd ℂ ((f x) τ)) 2 volume := by
      intro τ
      refine (memLp_component f τ).norm.of_le ?_ (Eventually.of_forall fun x => ?_)
      · exact continuous_star.comp_aestronglyMeasurable (memLp_component f τ).aestronglyMeasurable
      · simp
    have hi : ∀ (i : ι) (τ : Fin 2),
        Integrable fun x => starRingEnd ℂ ((f x) τ) • fld (Ψ i) x τ :=
      fun i τ => by
      have h2 : Integrable fun x =>
          ‖starRingEnd ℂ ((f x) τ)‖ ^ 2 + ‖fld (Ψ i) x τ‖ ^ 2 :=
        ((memLp_two_iff_integrable_sq_norm (hf τ).aestronglyMeasurable).1 (hf τ)).add
          ((memLp_two_iff_integrable_sq_norm (memLp_fld (Ψ i) τ).aestronglyMeasurable).1
            (memLp_fld (Ψ i) τ))
      refine h2.mono' ((hf τ).aestronglyMeasurable.smul
        (memLp_fld (Ψ i) τ).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      have h3 := two_mul_le_add_sq ‖starRingEnd ℂ ((f x) τ)‖ ‖fld (Ψ i) x τ‖
      have h4 := mul_nonneg (norm_nonneg (starRingEnd ℂ ((f x) τ))) (norm_nonneg (fld (Ψ i) x τ))
      linarith
    rw [map_sum, Finset.sum_congr rfl fun i _ => (isFld_fld (Ψ i)).ann_eq f, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← integral_finsetSum _ fun i _ => hi i τ]
    exact integral_congr_ae (Eventually.of_forall fun x => Finset.smul_sum.symm)
  exact (h.ae_eq σ).mono fun x hx => hx.symm

/-- The window is measurable. -/
theorem measurableSet_win (ρ : ℝ) (p : E3) : MeasurableSet (win ρ p) := measurableSet_ball

/-- Different windows are disjoint. -/
theorem win_disjoint {ρ : ℝ} (hρ : 0 < ρ) (W : Wins ρ) {i j : Fin W.m} (hij : i ≠ j) {x : E3}
    (hi : x ∈ win ρ (W.p i)) : x ∉ win ρ (W.p j) := by
  intro hj
  rw [win, Metric.mem_ball, dist_eq_norm] at hi hj
  have h := W.sep i j hij
  have h1 := norm_sub_le_norm_sub_add_norm_sub (W.p i) x (W.p j)
  rw [norm_sub_rev (W.p i) x] at h1
  linarith

/-- The weighted masses in the windows add up to at most the total weighted mass. -/
theorem sum_window_le {ρ : ℝ} (hρ : 0 < ρ) (W : Wins ρ) {f : E3 → ℝ} (hf : Integrable f)
    (h0 : ∀ x, 0 ≤ f x) : ∑ j, ∫ x in win ρ (W.p j), f x ≤ ∫ x, f x := by
  have hi : ∀ j : Fin W.m, Integrable ((win ρ (W.p j)).indicator f) := fun j =>
    hf.indicator (measurableSet_win _ _)
  rw [Finset.sum_congr rfl fun j _ => (integral_indicator (measurableSet_win ρ (W.p j))).symm,
    ← integral_finsetSum _ fun j _ => hi j]
  refine integral_mono (integrable_finsetSum _ fun j _ => hi j) hf fun x => ?_
  by_cases h : ∃ j, x ∈ win ρ (W.p j)
  · obtain ⟨j, hj⟩ := h
    simp only
    rw [Finset.sum_eq_single j, Set.indicator_of_mem hj]
    · intro i _ hi
      exact Set.indicator_of_notMem (win_disjoint hρ W hi.symm hj) _
    · simp
  · simp only
    rw [Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hj => h ⟨j, hj⟩) _]
    exact h0 x

/-- The expected number of electrons in a set as an integral of the field. -/
theorem avg_cnt_fld (Ψ : Sec (n + 1)) {U : Set E3} (hU : MeasurableSet U) :
    avg (cnt U) (wf Ψ) = ∑ σ, ∫ x in U, ‖fld Ψ x σ‖ ^ 2 := by
  have h := integral_fld_sq Ψ (χ := U.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hU) (C := 1) (fun x => by
      by_cases hx : x ∈ U <;> simp [hx])
  refine h.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [← integral_indicator hU]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U <;> simp [hx]

/-- The bound of the commutator term. -/
theorem comm_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 20) (W : Wins ρ) (Ψ : Sec (n + 1))
    (z : E3) :
    |∑ σ, ∫ x, wgt z x ^ 2 * (inner ℂ (fld Ψ x σ)
        (fld (W.tot (n + 1) Ψ) x σ - W.tot n (fld Ψ x σ)) : ℂ).re|
      ≤ (1 / 2 + 2 * Real.exp 2) * ∑ σ, ∫ x, wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2 := by
  have hwm : Measurable fun x => wgt z x ^ 2 := (wgt_contDiff z).continuous.measurable.pow_const 2
  have hwb : ∀ x, |wgt z x ^ 2| ≤ 1 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (wgt_pos z x).le (wgt_le_one z x)
  set c : Fin W.m → Fin 2 → E3 → Sec n := fun j σ x =>
    fld (W.M j (n + 1) Ψ) x σ - W.M j n (fld Ψ x σ) with hc
  have hcm : ∀ j σ, MemLp (c j σ) 2 volume := fun j σ =>
    (memLp_fld _ σ).sub ((W.M j n).comp_memLp' (memLp_fld Ψ σ))
  have hai : ∀ σ, Integrable fun x => wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2 := fun σ =>
    integrable_weight (memLp_fld Ψ σ) hwm hwb
  have hci : ∀ j σ, Integrable fun x => ‖c j σ x‖ ^ 2 := fun j σ =>
    (memLp_two_iff_integrable_sq_norm (hcm j σ).aestronglyMeasurable).1 (hcm j σ)
  have hcwi : ∀ j σ, Integrable fun x => wgt z x ^ 2 * ‖c j σ x‖ ^ 2 := fun j σ =>
    integrable_weight (hcm j σ) hwm hwb
  -- one component
  have hσ : ∀ σ, |∫ x, wgt z x ^ 2 * (inner ℂ (fld Ψ x σ)
        (fld (W.tot (n + 1) Ψ) x σ - W.tot n (fld Ψ x σ)) : ℂ).re|
      ≤ ∑ j, ((1 / 2) * (∫ x in win ρ (W.p j), wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2)
          + (1 / 2) * ∫ x in win ρ (W.p j), wgt z x ^ 2 * ‖c j σ x‖ ^ 2) := by
    intro σ
    have htot : W.tot (n + 1) Ψ = ∑ j, W.M j (n + 1) Ψ := by
      simp only [Wins.tot, sum_apply]
    have hsplit : ∀ᵐ x, fld (W.tot (n + 1) Ψ) x σ - W.tot n (fld Ψ x σ) = ∑ j, c j σ x := by
      refine (fld_sum Finset.univ (fun j => W.M j (n + 1) Ψ) σ).mono fun x hx => ?_
      rw [htot, hx]
      simp only [hc, Wins.tot, sum_apply, Finset.sum_sub_distrib]
    have hloc : ∀ᵐ x, ∀ j, x ∉ win ρ (W.p j) → c j σ x = 0 := by
      refine ae_all_iff.2 fun j => ?_
      refine ((W.loc j).fld (measurableSet_win _ _) Ψ σ).mono fun x hx hxU => ?_
      simp only [hc, hx hxU, sub_self]
    have hterm : ∀ j, Integrable fun x => (win ρ (W.p j)).indicator (fun x =>
        (1 / 2) * (wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2) + (1 / 2) * (wgt z x ^ 2 * ‖c j σ x‖ ^ 2)) x :=
      fun j => (((hai σ).const_mul _).add ((hcwi j σ).const_mul _)).indicator
        (measurableSet_win _ _)
    have e : ∑ j, ((1 / 2) * (∫ x in win ρ (W.p j), wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2)
          + (1 / 2) * ∫ x in win ρ (W.p j), wgt z x ^ 2 * ‖c j σ x‖ ^ 2)
        = ∫ x, ∑ j, (win ρ (W.p j)).indicator (fun x =>
          (1 / 2) * (wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2)
            + (1 / 2) * (wgt z x ^ 2 * ‖c j σ x‖ ^ 2)) x := by
      rw [integral_finsetSum _ fun j _ => hterm j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator (measurableSet_win _ _),
        integral_add ((hai σ).const_mul _).integrableOn ((hcwi j σ).const_mul _).integrableOn,
        integral_const_mul, integral_const_mul]
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun j _ => hterm j) ?_
    filter_upwards [hsplit, hloc] with x h1 h2
    rw [h1, inner_sum, Complex.re_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hx : x ∈ win ρ (W.p j)
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have h3 : ‖(inner ℂ (fld Ψ x σ) (c j σ x) : ℂ).re‖ ≤ ‖fld Ψ x σ‖ * ‖c j σ x‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have h4 : ‖fld Ψ x σ‖ * ‖c j σ x‖
          ≤ (1 / 2) * ‖fld Ψ x σ‖ ^ 2 + (1 / 2) * ‖c j σ x‖ ^ 2 := by
        have := two_mul_le_add_sq ‖fld Ψ x σ‖ ‖c j σ x‖
        linarith
      refine (mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    · rw [Set.indicator_of_notMem hx, h2 j hx]
      simp
  -- the commutator part of one window
  have hwin : ∀ j, ∑ σ, ∫ x in win ρ (W.p j), wgt z x ^ 2 * ‖c j σ x‖ ^ 2
      ≤ 4 * Real.exp 2 * ∑ σ, ∫ x in win ρ (W.p j), wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2 := by
    intro j
    set U := win ρ (W.p j) with hU
    have hUm : MeasurableSet U := measurableSet_win _ _
    set w0 := wgt z (W.p j) ^ 2 with hw0
    have hw00 : 0 ≤ w0 := sq_nonneg _
    have hnear : ∀ x ∈ U, wgt z x ^ 2 ≤ Real.exp 1 * w0 ∧ w0 ≤ Real.exp 1 * wgt z x ^ 2 := by
      intro x hx
      rw [hU, win, Metric.mem_ball, dist_eq_norm] at hx
      have key : ∀ a b : E3, ‖a - b‖ ≤ 4 * ρ → wgt z a ^ 2 ≤ Real.exp 1 * wgt z b ^ 2 := by
        intro a b hab
        have h1 : wgt z a ≤ Real.exp (4 * ρ) * wgt z b :=
          (wgt_le_exp_mul z a b).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hab) (wgt_pos z b).le)
        have h2 := pow_le_pow_left₀ (wgt_pos z a).le h1 2
        rw [mul_pow, ← Real.exp_natCast_mul] at h2
        refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _))
        push_cast
        linarith
      exact ⟨key _ _ hx.le, key _ _ (by rw [norm_sub_rev]; exact hx.le)⟩
    have h1 : ∑ σ, ∫ x in U, wgt z x ^ 2 * ‖c j σ x‖ ^ 2
        ≤ Real.exp 1 * w0 * ∑ σ, ∫ x in U, ‖c j σ x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hcwi j σ).integrableOn
        ((hci j σ).const_mul _).integrableOn hUm fun x hx => ?_
      exact mul_le_mul_of_nonneg_right (hnear x hx).1 (sq_nonneg _)
    have h2 : ∑ σ, ∫ x in U, ‖c j σ x‖ ^ 2 ≤ 4 * ∑ σ, ∫ x in U, ‖fld Ψ x σ‖ ^ 2 := by
      have h := (W.loc j).comm_fld_le hUm (C := 1) (fun m => W.norm j m) Ψ
      rw [avg_cnt_fld Ψ hUm, one_pow, mul_one] at h
      exact h
    have h3 : w0 * ∑ σ, ∫ x in U, ‖fld Ψ x σ‖ ^ 2
        ≤ Real.exp 1 * ∑ σ, ∫ x in U, wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      have hn : Integrable fun x => ‖fld Ψ x σ‖ ^ 2 :=
        (memLp_two_iff_integrable_sq_norm (memLp_fld Ψ σ).aestronglyMeasurable).1 (memLp_fld Ψ σ)
      refine setIntegral_mono_on (hn.const_mul _).integrableOn
        ((hai σ).const_mul _).integrableOn hUm fun x hx => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hnear x hx).2 (sq_nonneg _)
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have he := Real.exp_pos 1
    calc ∑ σ, ∫ x in U, wgt z x ^ 2 * ‖c j σ x‖ ^ 2
        ≤ Real.exp 1 * w0 * ∑ σ, ∫ x in U, ‖c j σ x‖ ^ 2 := h1
      _ ≤ Real.exp 1 * w0 * (4 * ∑ σ, ∫ x in U, ‖fld Ψ x σ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg he.le hw00)
      _ = 4 * Real.exp 1 * (w0 * ∑ σ, ∫ x in U, ‖fld Ψ x σ‖ ^ 2) := by ring
      _ ≤ 4 * Real.exp 1 * (Real.exp 1 * ∑ σ, ∫ x in U, wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * Real.exp 2 * ∑ σ, ∫ x in U, wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2 := by rw [e2]; ring
  -- sum up
  have htotal : ∑ j, ∑ σ, ∫ x in win ρ (W.p j), wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2
      ≤ ∑ σ, ∫ x, wgt z x ^ 2 * ‖fld Ψ x σ‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun σ _ =>
      sum_window_le hρ W (hai σ) fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => hσ σ).trans ?_)
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htotal (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h := hwin j
  linarith

end Results.Wall.LocalBounds
