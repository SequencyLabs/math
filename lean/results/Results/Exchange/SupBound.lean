import Results.Exchange.SupBound.Mean

/-! Local sup bound with Coulomb poles (package B6 of `notes/B/PLAN.md`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- Lemma 5, the local sup bound with Coulomb poles. -/
theorem sup_bound (n : ℕ) (K : ℝ) : ∃ A : ℝ, ∀ (C : Fin n → E3) (u : H1Fun n) (V F : Pos n → ℝ)
    (M : ℝ) (x₀ : Pos n), Measurable V → Measurable F →
    (∀ z ∈ Metric.closedBall x₀ 2, |V z| ≤ K + (∑ i, ∑ j, K / ‖z i - C j‖)
      + ∑ p ∈ allPairs n, K / ‖z p.1 - z p.2‖) →
    (∀ z ∈ Metric.closedBall x₀ 2, |F z| ≤ M) →
    (∀ β : Pos n → ℂ, IsTestFunction β → tsupport β ⊆ Metric.closedBall x₀ 2 →
      1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv β j b x * u.grad j b x)
        + ∫ x, (V x : ℂ) * (β x * u.ψ x) = ∫ x, β x * (F x : ℂ)) →
    ∀ᵐ x, x ∈ Metric.closedBall x₀ 1 →
      ‖u.ψ x‖ ^ 2 ≤ A * ((∫ z in Metric.closedBall x₀ 2, ‖u.ψ z‖ ^ 2) + M ^ 2) := by
  obtain ⟨P, -, hP⟩ := SupB.exists_pf_bound
  set κ : ℝ := 4 * P ^ 2 / 3 with hκ
  set c : ℝ := 4 * |K| + 2 + |K| * SupB.nterm n * (4 * |K| * SupB.nterm n + 1) with hc
  set vl : ℝ := SupB.vol1 n with hvl
  set lam : ℝ := (κ * (3 * n + 6) + c + 2 * vl) / 8 with hlam
  have hc3 := SupB.c3_pos n
  refine ⟨Real.exp lam / SupB.c3 n, fun C u V F M x₀ hV hF hVb hFb heq => ?_⟩
  have hK : 0 ≤ |K| := abs_nonneg K
  have hVb' : ∀ z ∈ Metric.closedBall x₀ 2, |V z| ≤ |K| * SupB.wt C z := by
    intro z hz
    have hdiv : ∀ t : ℝ, K / ‖t‖ ≤ |K| * (1 / ‖t‖) := fun t => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self K) (norm_nonneg _)
    have hdivv : ∀ v : E3, K / ‖v‖ ≤ |K| * (1 / ‖v‖) := fun v => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self K) (norm_nonneg _)
    refine (hVb z hz).trans ?_
    rw [SupB.wt, mul_add, mul_add, mul_one]
    refine add_le_add (add_le_add (le_abs_self K) ?_) ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hdivv _
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hdivv _
  have hu2 := (memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp
  filter_upwards [SupB.ae_tendsto_Am u] with x hx hmem
  set I : ℝ := ∫ z in Metric.closedBall x₀ 2, ‖u.ψ z‖ ^ 2 with hI
  -- the mean of radius one
  have hA1 : SupB.Am u x 1 ≤ I := by
    have h1 : SupB.Am u x 1 = SupB.Tk u x 3 1 := by
      rw [SupB.Am, one_pow, div_one]
    have hsub : Metric.closedBall x 1 ⊆ Metric.closedBall x₀ 2 := by
      refine Metric.closedBall_subset_closedBall' ?_
      have := Metric.mem_closedBall.1 hmem
      linarith
    rw [h1, SupB.Tk, hI, ← integral_indicator measurableSet_closedBall]
    refine integral_mono (SupB.integrable_Tk u x three_ne_zero zero_le_one)
      ((integrable_indicator_iff measurableSet_closedBall).2 hu2.integrableOn) fun z => ?_
    dsimp only
    rcases le_or_gt (SupB.tz x 1 z) 0 with h | h
    · rw [max_eq_right h, zero_pow three_ne_zero, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) z
    · rw [Set.indicator_of_mem (hsub (SupB.mem_ball_of_tz zero_le_one h))]
      refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (le_max_right _ _) ?_)
      exact (SupB.max_tz_le x z 1).trans_eq (one_pow 2)
  -- all smaller radii
  have hstep : ∀ r : ℝ, 0 < r → r ≤ 1 →
      -(6 * κ * r ^ 3 * SupB.Tk u x 2 r) - c * r * SupB.Tk u x 3 r
          - 2 * M ^ 2 * vl * r ^ (3 * n + 8)
        ≤ 48 * r ^ 2 * SupB.Tk u x 2 r - 8 * (3 * n + 6) * SupB.Tk u x 3 r := by
    intro r hr hr1
    have h := SupB.step C u V F hV hF hK (fun y => (hP y).1) hmem hr hr1 hVb' hFb heq
    have h4 := SupB.Tk_succ_le u x three_ne_zero hr.le
    change SupB.Tk u x 4 r ≤ r ^ 2 * SupB.Tk u x 3 r at h4
    have hc0 : 0 ≤ c := by
      have := SupB.nterm_nonneg n
      rw [hc]
      positivity
    have h5 : c / r * SupB.Tk u x 4 r ≤ c * r * SupB.Tk u x 3 r := by
      refine (mul_le_mul_of_nonneg_left h4 (div_nonneg hc0 hr.le)).trans_eq ?_
      field_simp
    have e1 : 6 * κ * r ^ 3 * SupB.Tk u x 2 r = 8 * P ^ 2 * r ^ 3 * SupB.Tk u x 2 r := by
      rw [hκ]
      ring
    have e2 : 2 * M ^ 2 * vl * r ^ (3 * n + 8) = 2 * M ^ 2 * (r ^ (3 * n + 8) * vl) := by ring
    rw [← hc, ← hvl] at h
    linarith
  have hbound : ∀ r : ℝ, 0 < r → r ≤ 1 → SupB.Am u x r ≤ (I + M ^ 2) * Real.exp lam := by
    intro r hr hr1
    have hc0 : 0 ≤ c := by
      have := SupB.nterm_nonneg n
      rw [hc]
      positivity
    have h := SupB.Am_le u x (κ := κ) (c := c) (om := vl) (M := M) (by positivity) hc0
      (SupB.vol1_nonneg n) hstep hr hr1
    rw [← hlam] at h
    exact h.trans (mul_le_mul_of_nonneg_right (add_le_add hA1 le_rfl) (Real.exp_pos _).le)
  have hlim : ‖u.ψ x‖ ^ 2 * SupB.c3 n ≤ (I + M ^ 2) * Real.exp lam := by
    refine le_of_tendsto hx ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact hbound r hr.1 hr.2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc3, mul_comm (Real.exp lam)]
  exact hlim

end Results.Exchange
