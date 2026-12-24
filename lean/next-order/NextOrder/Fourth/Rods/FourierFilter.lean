module

public import NextOrder.Fourth.Rods.MeanFilter

/-!
# A Fourier coefficient in `s` sees only times near one action (R2)

`F(t) = ∫ κ(s) e^{iSs} ⟨u, e^{itA_s}u⟩ ds`, `A_s = K - 2sG`, `a₀ ≤ G ≤ b₀`, `S > δ`.  `F` and
`W = -iF'` vanish unless `S-δ ≤ 2b₀t` and `2a₀t ≤ S+δ`, so they live in a compact subset of
`(0,∞)`.  Hence `∫ κ e^{iSs} ⟨u,(A_s)₋u⟩ ds = -𝓛_k[W] = (2πi)⁻¹ ∫ W/t dt = -(2π)⁻¹ ∫ F/t² dt`; the
last step is `∫ (F/t)' dt = 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

namespace R4

/-- A smoother that is `1` on `[-τ,τ]`. -/
theorem exists_flat {τ : ℝ} (hτ : 0 < τ) :
    ∃ k : ℝ → ℝ, IsSmoother (τ + 1) k ∧ ∀ t, |t| ≤ τ → k t = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨τ, τ + 1, hτ, by linarith⟩
  have h1 : ∀ t, |t| ≤ τ → f t = 1 := fun t ht =>
    f.one_of_mem_closedBall (by simpa [f] using ht)
  exact ⟨f, ⟨f.contDiff, f.neg, fun t ht => f.zero_of_le_dist (by simpa [f] using ht),
    h1 0 (by simpa using hτ.le)⟩, h1⟩

/-- `∫ F/t² = i ∫ W/t` if `F' = iW` and both live in a compact subset of `(0,∞)`. -/
theorem integral_div_sq {F W : ℝ → ℂ} (hF : ∀ t, HasDerivAt F (I * W t) t) (hW : Continuous W)
    {α β : ℝ} (hα : 0 < α) (hF0 : ∀ t, t ∉ Icc α β → F t = 0) (hW0 : ∀ t, t ∉ Icc α β → W t = 0) :
    ∫ t : ℝ, F t / (t : ℂ) ^ 2 = I * ∫ t : ℝ, W t / (t : ℂ) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  -- division by a power of `t` keeps the integrability
  have hint : ∀ (g : ℝ → ℂ) (n : ℕ), Continuous g → (∀ t, t ∉ Icc α β → g t = 0) →
      Integrable fun t : ℝ => g t / (t : ℂ) ^ n := fun g n hg h0 => by
    have h1 : IntegrableOn (fun t : ℝ => g t / (t : ℂ) ^ n) (Icc α β) :=
      ContinuousOn.integrableOn_Icc (hg.continuousOn.div (by fun_prop) fun t ht =>
        pow_ne_zero _ (ofReal_ne_zero.2 (hα.trans_le ht.1).ne'))
    exact (integrableOn_iff_integrable_of_support_subset fun t ht => by
      by_contra h; exact ht (by simp [h0 t h])).1 h1
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F t / (t : ℂ) ^ 1)
      (I * (W t / (t : ℂ) ^ 1) - F t / (t : ℂ) ^ 2) t := fun t => by
    rcases lt_or_ge t α with h | h
    · have h1 : t ∉ Icc α β := fun h' => absurd h'.1 (not_le.2 h)
      rw [hF0 t h1, hW0 t h1]
      have h2 : (fun t : ℝ => F t / (t : ℂ) ^ 1) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with r hr
        rw [hF0 r fun h' => absurd h'.1 (not_le.2 hr), zero_div]
      exact ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h2).congr_deriv (by simp)
    · have h1 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (hα.trans_le h).ne'
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 1) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      refine ((hF t).div h2 (pow_ne_zero _ h1)).congr_deriv ?_
      field_simp
  have h3 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((hint W 1 hW hW0).const_mul I).sub (hint F 2 hFc hF0)) (hint F 1 hFc hF0)
  rw [integral_sub ((hint W 1 hW hW0).const_mul I) (hint F 2 hFc hF0), integral_const_mul,
    sub_eq_zero] at h3
  rw [← h3]
  simp

end R4

open R4 in
/-- **R2.**  The Fourier coefficient at the frequency `S` sees only the times with
`2a₀|t| ≤ S+δ`, `S-δ ≤ 2b₀|t|`, all of one sign. -/
theorem fourier_filter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : ℝ → ℝ} {δ S : ℝ} (hκ : IsKernel κ δ) (hS : δ < S) {K G : H →L[ℂ] H}
    (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) {a₀ b₀ : ℝ} (ha : 0 < a₀)
    (hGa : ∀ u, a₀ * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re) (hGb : ∀ u, (⟪u, G u⟫_ℂ).re ≤ b₀ * ‖u‖ ^ 2)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ0 : tsupport θ ⊆ Ioi 0)
    (hθ1 : ∀ t, S - δ ≤ 2 * b₀ * t → 2 * a₀ * t ≤ S + δ → θ t = 1) (u : H) :
    ∫ s, (κ s : ℂ) * cexp (I * S * s) * ⟪u, fcal negP (K - ((2 * s : ℝ) : ℂ) • G) u⟫_ℂ =
      -(2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((θ t / t ^ 2 : ℝ) : ℂ) *
        ∫ s, (κ s : ℂ) * cexp (I * S * s) * ⟪u, prop (K - ((2 * s : ℝ) : ℂ) • G) t u⟫_ℂ := by
  have _ := hθ
  have _ := hθc
  have _ := hθ0
  have hδ := hκ.pos
  obtain ⟨φ, hφ, hc, hs, he⟩ := exists_osc hκ S
  simp_rw [← he]
  change _ = -(2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((θ t / t ^ 2 : ℝ) : ℂ) * genF φ K G u u t
  -- where `F` and `W` vanish
  have hs' : tsupport (deriv φ) ⊆ Icc (S - δ) (S + δ) := tsupport_deriv_subset.trans hs
  have hF0 : ∀ v t, ¬ (S - δ ≤ 2 * b₀ * t ∧ 2 * a₀ * t ≤ S + δ ∧ 0 < t) →
      genF φ K G v u t = 0 ∧ genF (deriv φ) K G v u t = 0 := fun v t ht => by
    rcases le_or_gt t 0 with h0 | h0
    · have h1 : -(S - δ) < 2 * a₀ * -t := by
        have : 0 ≤ 2 * a₀ * -t := mul_nonneg (by linarith) (by linarith)
        linarith
      exact ⟨vanish_neg hφ hc (hs.trans Icc_subset_Ici_self) hK hG hGa h0 h1 v u,
        vanish_neg (smoothD hφ) hc.deriv (hs'.trans Icc_subset_Ici_self) hK hG hGa h0 h1 v u⟩
    · rcases lt_or_ge (2 * b₀ * t) (S - δ) with h1 | h1
      · exact ⟨vanish_low hφ hc (hs.trans Icc_subset_Ici_self) hK hG hGb h0.le h1 v u,
          vanish_low (smoothD hφ) hc.deriv (hs'.trans Icc_subset_Ici_self) hK hG hGb h0.le h1 v u⟩
      · have h2 : S + δ < 2 * a₀ * t := by
          by_contra h2
          exact ht ⟨h1, not_lt.1 h2, h0⟩
        exact ⟨vanish_pos hφ hc (hs.trans Icc_subset_Iic_self) hK hG hGa h0.le h2 v u,
          vanish_pos (smoothD hφ) hc.deriv (hs'.trans Icc_subset_Iic_self) hK hG hGa h0.le h2 v u⟩
  have hW0 : ∀ t, ¬ (S - δ ≤ 2 * b₀ * t ∧ 2 * a₀ * t ≤ S + δ ∧ 0 < t) →
      genW φ K G u t = 0 := fun t ht => by
    rw [genW_eq hφ hc hK hG, (hF0 _ t ht).1, (hF0 _ t ht).2]; simp
  -- a compact interval of `(0,∞)`
  set τ : ℝ := (S + δ) / (2 * a₀) with hτ
  have hτ0 : 0 < τ := by have := hδ.trans hS; positivity
  set α : ℝ := (S - δ) / (2 * (|b₀| + 1)) with hα
  have hα0 : 0 < α := by have := sub_pos.2 hS; positivity
  have hI : ∀ t, t ∉ Icc α τ → ¬ (S - δ ≤ 2 * b₀ * t ∧ 2 * a₀ * t ≤ S + δ ∧ 0 < t) := by
    rintro t ht ⟨h1, h2, h3⟩
    refine ht ⟨?_, ?_⟩
    · rw [hα, div_le_iff₀ (by positivity)]
      have h4 : b₀ * t ≤ (|b₀| + 1) * t := by
        gcongr; linarith [le_abs_self b₀]
      linarith
    · rw [hτ, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨k, hk, hk1⟩ := exists_flat hτ0
  have hW1 : ∀ t, τ < |t| → genW φ K G u t = 0 := fun t ht => hW0 t (hI t fun h => by
    rw [abs_of_pos (hα0.trans_le h.1)] at ht
    exact absurd h.2 (not_le.2 ht))
  rw [integral_negP hφ hc hK hG hk hk1 u hW1, Lam, hW0 0 (by simp)]
  -- the integral over the half line
  have e1 : ∫ t in Ioi (0 : ℝ), ((k (1 * t) / t : ℝ) : ℂ) * (genW φ K G u t - genW φ K G u (-t)) =
      ∫ t : ℝ, genW φ K G u t / (t : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    by_cases h : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h, hW0 (-t) (fun h' => by linarith [h'.2.2, mem_Ioi.1 h]), one_mul]
      rcases le_or_gt |t| τ with h1 | h1
      · rw [hk1 t h1]; push_cast; ring
      · rw [hW1 t h1]; simp
    · rw [indicator_of_notMem h, hW0 t (fun h' => h h'.2.2), zero_div]
  have e2 : ∫ t : ℝ, ((θ t / t ^ 2 : ℝ) : ℂ) * genF φ K G u u t =
      ∫ t : ℝ, genF φ K G u u t / (t : ℂ) ^ 2 := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    by_cases h : S - δ ≤ 2 * b₀ * t ∧ 2 * a₀ * t ≤ S + δ ∧ 0 < t
    · rw [hθ1 t h.1 h.2.1]; push_cast; ring
    · rw [(hF0 u t h).1]; simp
  rw [e1, e2, integral_div_sq (hasDerivAt_genF hφ hc hK hG u) (continuous_genW hφ hc hK hG u) hα0
    (fun t ht => (hF0 u t (hI t ht)).1) (fun t ht => hW0 t (hI t ht))]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI2 := I_ne_zero
  field_simp
  simp only [I_sq]
  ring

end NextOrder.Fourth.Rods
