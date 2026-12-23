module

public import NextOrder.Defs

/-!
# The part of Fenchel's theorem that is used in Lemma 4.3

A closed `C^1` curve `e` on the unit sphere with `∫ w e = 0` for a positive weight `w` has length at
least `2π`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- a curve on the unit sphere is at least as long as the angle it covers -/
theorem abs_arccos_sub_le {e e' : ℝ → E} (he : ∀ t, HasDerivAt e (e' t) t) (hc : Continuous e')
    (hn : ∀ t, ‖e t‖ = 1) (r : E) (hr : ‖r‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    |Real.arccos (inner ℝ (e b) r) - Real.arccos (inner ℝ (e a) r)| ≤ ∫ t in a..b, ‖e' t‖ := by
  have hcont : Continuous e := continuous_iff_continuousAt.2 fun t => (he t).continuousAt
  -- `e' ⊥ e`
  have horth : ∀ t, inner ℝ (e t) (e' t) = 0 := by
    intro t
    have h1 : HasDerivAt (fun s => inner ℝ (e s) (e s)) (inner ℝ (e t) (e' t) + inner ℝ (e' t)
        (e t)) t :=
      (he t).inner ℝ (he t)
    have h2 : (fun s => inner ℝ (e s) (e s)) = fun _ => (1 : ℝ) := by
      funext s; rw [real_inner_self_eq_norm_sq, hn]; norm_num
    rw [h2] at h1
    have := h1.unique (hasDerivAt_const t (1 : ℝ))
    rw [real_inner_comm (e t) (e' t)] at this; linarith
  have key : ∀ l ∈ Ioo (0 : ℝ) 1, |Real.arccos (l * inner ℝ (e b) r) - Real.arccos
      (l * inner ℝ (e a) r)|
      ≤ ∫ t in a..b, ‖e' t‖ := by
    rintro l ⟨hl0, hl1⟩
    let g : ℝ → ℝ := fun t => inner ℝ (e t) r
    have hg1 : ∀ t, |g t| ≤ 1 := fun t => by
      have := abs_real_inner_le_norm (e t) r
      rwa [hn, hr, one_mul] at this
    have hlg : ∀ t, |l * g t| < 1 := fun t => by
      rw [abs_mul, abs_of_pos hl0]; nlinarith [hg1 t, abs_nonneg (g t)]
    have hgd : ∀ t, HasDerivAt g (inner ℝ (e' t) r) t := fun t => by
      simpa using (he t).inner ℝ (hasDerivAt_const t r)
    have hd : ∀ t, HasDerivAt (fun t => Real.arccos (l * g t))
        (-(1 / √(1 - (l * g t) ^ 2)) * (l * inner ℝ (e' t) r)) t := fun t => by
      have h1 := abs_lt.1 (hlg t)
      exact (Real.hasDerivAt_arccos (by linarith [h1.1]) (by linarith [h1.2])).comp t
          ((hgd t).const_mul l)
    have hpos : ∀ t, 0 < 1 - (l * g t) ^ 2 := fun t => by
      have := (sq_lt_one_iff_abs_lt_one _).2 (hlg t); linarith
    have hbd : ∀ t, ‖-(1 / √(1 - (l * g t) ^ 2)) * (l * inner ℝ (e' t) r)‖ ≤ ‖e' t‖ := fun t => by
      have h1 : |inner ℝ (e' t) r| ≤ ‖e' t‖ * √(1 - g t ^ 2) := by
        have h2 : inner ℝ (e' t) r = inner ℝ (e' t) (r - g t • e t) := by
          rw [inner_sub_right, inner_smul_right, ← real_inner_comm (e' t) (e t), horth, mul_zero,
              sub_zero]
        rw [h2]
        refine (abs_real_inner_le_norm _ _).trans_eq ?_
        congr 1
        rw [← Real.sqrt_sq (norm_nonneg (r - g t • e t))]
        congr 1
        rw [norm_sub_sq_real, hr, norm_smul, hn, inner_smul_right, real_inner_comm]
        change _ - 2 * (g t * g t) + _ = _
        rw [mul_one, Real.norm_eq_abs, sq_abs]; ring
      have h3 : l * √(1 - g t ^ 2) ≤ √(1 - (l * g t) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h4 := (sq_le_one_iff_abs_le_one _).2 (hg1 t)
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith [mul_pos hl0 hl0]
      have h5 := Real.sqrt_pos.2 (hpos t)
      rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos h5, abs_of_pos hl0, one_div, inv_mul_le_iff₀ h5]
      calc l * |inner ℝ (e' t) r| ≤ l * (‖e' t‖ * √(1 - g t ^ 2)) := by gcongr
        _ = ‖e' t‖ * (l * √(1 - g t ^ 2)) := by ring
        _ ≤ ‖e' t‖ * √(1 - (l * g t) ^ 2) := by gcongr
        _ = _ := by ring
    have hgc : Continuous g := by fun_prop
    have hdc : Continuous fun t => -(1 / √(1 - (l * g t) ^ 2)) * (l * inner ℝ (e' t) r) := by
      refine (Continuous.neg ?_).mul (by fun_prop)
      exact continuous_const.div (by fun_prop) fun t => (Real.sqrt_pos.2 (hpos t)).ne'
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hdc.intervalIntegrable _
        _),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    exact intervalIntegral.integral_mono_on hab (hdc.norm.intervalIntegrable _ _)
      (hc.norm.intervalIntegrable _ _) fun t _ => hbd t
  have hlim : Filter.Tendsto (fun l : ℝ => |Real.arccos (l * inner ℝ (e b) r) - Real.arccos
      (l * inner ℝ (e a) r)|)
      (𝓝[<] 1) (𝓝 |Real.arccos (inner ℝ (e b) r) - Real.arccos (inner ℝ (e a) r)|) := by
    have : Continuous fun l : ℝ => |Real.arccos (l * inner ℝ (e b) r) - Real.arccos
        (l * inner ℝ (e a) r)| := by
      have := Real.continuous_arccos
      fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with l hl using key l hl

/-- the needed part of Fenchel's theorem -/
theorem two_pi_le_length {e e' : ℝ → E} (he : ∀ t, HasDerivAt e (e' t) t) (hc : Continuous e')
    (hn : ∀ t, ‖e t‖ = 1) {τ : ℝ} (hτ : 0 < τ) (hclosed : e τ = e 0)
    {w : ℝ → ℝ} (hw : Continuous w) (hwpos : ∀ t, 0 < w t) (hmean : ∫ t in (0 : ℝ)..τ,
        w t • e t = 0) [CompleteSpace E] :
    2 * Real.pi ≤ ∫ t in (0 : ℝ)..τ, ‖e' t‖ := by
  by_contra hlt
  push Not at hlt
  have hcont : Continuous e := continuous_iff_continuousAt.2 fun t => (he t).continuousAt
  have hint : ∀ a b, IntervalIntegrable (fun t => ‖e' t‖) volume a b :=
      fun a b => hc.norm.intervalIntegrable _ _
  set L := ∫ t in (0 : ℝ)..τ, ‖e' t‖ with hL
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg hτ.le fun t _ => norm_nonneg _
  -- half-way point
  have hψ : Continuous fun s => ∫ t in (0 : ℝ)..s, ‖e' t‖ := intervalIntegral.continuous_primitive
      hint 0
  obtain ⟨t₁, ht₁, h1⟩ : L / 2 ∈ (fun s => ∫ t in (0 : ℝ)..s, ‖e' t‖) '' Icc 0 τ := by
    refine intermediate_value_Icc hτ.le hψ.continuousOn ⟨?_, ?_⟩
    · simpa using by positivity
    · change L / 2 ≤ L; linarith
  have h2 : ∫ t in t₁..τ, ‖e' t‖ = L / 2 := by
    have := intervalIntegral.integral_add_adjacent_intervals (hint 0 t₁) (hint t₁ τ)
    simp only at h1; rw [h1] at this; linarith
  simp only at h1
  set P := e 0
  set Q := e t₁
  have hpi := Real.pi_pos
  have hPQ : -1 < inner ℝ Q P := by
    by_contra hcon
    push Not at hcon
    have h3 := abs_arccos_sub_le he hc hn P (hn 0) ht₁.1
    rw [h1, Real.arccos_of_le_neg_one hcon, real_inner_self_eq_norm_sq, hn 0] at h3
    norm_num at h3
    linarith
  -- the curve does not meet the equator of the midpoint
  have hne : ∀ t ∈ Icc 0 τ, inner ℝ (e t) (P + Q) ≠ (0 : ℝ) := by
    intro t ht h0
    rw [inner_add_right] at h0
    have hR := hn t
    have hself : (inner ℝ (e t) (e t) : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hR]; norm_num
    rcases le_total t t₁ with h | h
    · have h3 := abs_arccos_sub_le he hc hn (e t) hR ht.1
      have h4 := abs_arccos_sub_le he hc hn (e t) hR h
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t t₁)
      rw [hself, Real.arccos_one] at h3 h4
      have h6 : inner ℝ (e t₁) (e t) = -(inner ℝ (e 0) (e t) : ℝ) := by
        rw [real_inner_comm (e t) (e t₁), real_inner_comm (e t) (e 0)]; linarith
      rw [h6, Real.arccos_neg] at h4
      have := abs_le.1 h3; have := abs_le.1 h4; linarith
    · have h3 := abs_arccos_sub_le he hc hn (e t) hR h
      have h4 := abs_arccos_sub_le he hc hn (e t) hR ht.2
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hint t₁ t) (hint t τ)
      rw [hself, Real.arccos_one] at h3 h4
      have h6 : inner ℝ (e t₁) (e t) = -(inner ℝ (e τ) (e t) : ℝ) := by
        rw [hclosed, real_inner_comm (e t) (e t₁), real_inner_comm (e t) (e 0)]; linarith
      rw [h6, Real.arccos_neg] at h3
      have := abs_le.1 h3; have := abs_le.1 h4; linarith
  have hpos0 : 0 < (inner ℝ (e 0) (P + Q) : ℝ) := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hn 0, real_inner_comm]; linarith
  have hpos : ∀ t ∈ Icc 0 τ, 0 < (inner ℝ (e t) (P + Q) : ℝ) := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have hc2 : ContinuousOn (fun s => (inner ℝ (e s) (P + Q) : ℝ)) (Icc 0 t) := by fun_prop
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hc2 ⟨hcon, hpos0.le⟩
    exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  have h7 : ∫ t in (0 : ℝ)..τ, w t * inner ℝ (e t) (P + Q) = 0 := by
    have h8 := ((innerSL ℝ (P + Q)).intervalIntegral_comp_comm (a := 0) (b := τ) (μ := volume)
      (f := fun t => w t • e t) ((hw.smul hcont : Continuous fun t => w t • e t).intervalIntegrable
          _ _))
    rw [hmean, map_zero] at h8
    refine Eq.trans ?_ h8
    apply intervalIntegral.integral_congr
    intro t _
    change _ = (inner ℝ (P + Q) (w t • e t) : ℝ)
    rw [inner_smul_right, real_inner_comm]
  have h9 : 0 < ∫ t in (0 : ℝ)..τ, w t * inner ℝ (e t) (P + Q) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
        ((by fun_prop : Continuous fun t => w t * (inner ℝ (e t) (P + Q) : ℝ)).intervalIntegrable _
        _)
      (fun t ht => mul_pos (hwpos t) (hpos t ⟨ht.1.le, ht.2.le⟩)) hτ
  linarith

end NextOrder.Dyn
