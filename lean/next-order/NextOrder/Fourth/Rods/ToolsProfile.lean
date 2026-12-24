module

public import NextOrder.Fourth.DefsRods

/-!
# The profile, the radial equation, the angle

Finished proofs of the plan `notes/plan4/PERIODIC.md` (Appendix C), with the repair of the referee
(`radial_periodic` needs `0 < r t` for one `t` only).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace NextOrder.Fourth.Rods

section Profile

open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate

/-! ## The function `F(r) = r W`, `r = |x|²`, for `W = 1 + 5 exp(-1/(1-r))` -/

/-- `5 e^{-1/v} (1-v-v²)/v²`, `v = 1 - r`: then `F'(r) = 1 - gB (1-r)`. -/
def gB (v : ℝ) : ℝ := 5 * Real.exp (-1 / v) * (1 - v - v ^ 2) / v ^ 2


theorem hasDerivAt_gB {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt gB (5 * Real.exp (-1 / v) * (1 - 3 * v) / v ^ 4) v := by
  have h1 : HasDerivAt (fun v : ℝ => -1 / v) (1 / v ^ 2) v := by
    have := (hasDerivAt_inv hv).const_mul (-1)
    simpa [div_eq_mul_inv] using this
  have h2 := (((h1.exp.const_mul 5).mul
    (((hasDerivAt_id v).const_sub 1).sub (hasDerivAt_pow 2 v))).div (hasDerivAt_pow 2 v)
      (pow_ne_zero 2 hv))
  refine h2.congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem hasDerivAt_FB {r : ℝ} (hr : r < 1) : HasDerivAt FB (1 - gB (1 - r)) r := by
  have hv : (1 - r) ≠ 0 := by linarith
  have e : FB =ᶠ[𝓝 r] fun r => r * (1 + 5 * Real.exp (-1 / (1 - r))) := by
    filter_upwards [gt_mem_nhds hr] with s hs
    rw [FB, expNegInvGlue, ite_eq_right (by linarith), neg_div, one_div]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have h0 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := by simpa using (hasDerivAt_id r).const_sub 1
  have h1 : HasDerivAt (fun r : ℝ => -1 / (1 - r)) (-1 / (1 - r) ^ 2) r := by
    have := (h0.inv hv).const_mul (-1)
    simpa [div_eq_mul_inv] using this
  refine ((hasDerivAt_id r).mul ((h1.exp.const_mul 5).const_add 1)).congr_deriv ?_
  simp only [id, gB]
  field_simp
  ring

/-- **The shape of `F`.**  There are `0 < r₁ < r₀ < 1` with `F' > 0` on `(0,r₁)`, `F' < 0` on
`(r₁,r₀)`, `F' > 0` on `(r₀,1)`, `F'(r₁) = F'(r₀) = 0`; and `F''(r₀) > 0`. -/
theorem exists_shape : ∃ r₁ r₀ : ℝ, 0 < r₁ ∧ r₁ < r₀ ∧ r₀ < 1 ∧ gB (1 - r₁) = 1 ∧ gB (1 - r₀) = 1 ∧
    (∀ r ∈ Ioo 0 r₁, gB (1 - r) < 1) ∧ (∀ r ∈ Ioo r₁ r₀, 1 < gB (1 - r)) ∧
    (∀ r ∈ Ioo r₀ 1, gB (1 - r) < 1) ∧ 1 - r₀ < 1 / 3 := by
  have hmono : StrictMonoOn gB (Ioc 0 (1 / 3)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun v hv => (hasDerivAt_gB hv.1.ne').continuousAt.continuousWithinAt) fun v hv => ?_
    rw [interior_Ioc] at hv
    rw [(hasDerivAt_gB hv.1.ne').deriv]
    have h1 : 0 < 1 - 3 * v := by linarith [hv.2]
    have := hv.1
    positivity
  have hanti : StrictAntiOn gB (Ico (1 / 3) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (fun v hv => (hasDerivAt_gB (by linarith [hv.1] : v ≠ 0)).continuousAt.continuousWithinAt)
      fun v hv => ?_
    rw [interior_Ico] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    rw [(hasDerivAt_gB hv0.ne').deriv]
    have h1 : 1 - 3 * v < 0 := by linarith [hv.1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h1) (by positivity)
  have hc : ContinuousOn gB (Ioi 0) := fun v hv =>
    (hasDerivAt_gB (ne_of_gt hv)).continuousAt.continuousWithinAt
  have hs : ∀ {a b : ℝ}, 0 < a → Icc a b ⊆ Ioi (0 : ℝ) := fun ha x hx => ha.trans_le hx.1
  -- three values
  have v1 : gB (1 / 10) < 1 := by
    have h1 : (2 : ℝ) ^ 10 < Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    have h2 : Real.exp (-1 / (1 / 10)) = (Real.exp 10)⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    have h3 : (Real.exp 10)⁻¹ < ((2 : ℝ) ^ 10)⁻¹ := inv_strictAnti₀ (by norm_num) h1
    rw [gB, h2]
    norm_num at h3 ⊢
    linarith
  have v2 : 1 < gB (1 / 3) := by
    have h1 : Real.exp 3 < (2.7182818286 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
    have h2 : Real.exp (-1 / (1 / 3)) = (Real.exp 3)⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    have h3 : ((2.7182818286 : ℝ) ^ 3)⁻¹ < (Real.exp 3)⁻¹ := inv_strictAnti₀ (Real.exp_pos _) h1
    rw [gB, h2]
    norm_num at h3 ⊢
    linarith
  have v3 : gB (2 / 3) < 1 := by
    have h1 := Real.exp_pos (-1 / (2 / 3))
    rw [gB]
    have : 5 * Real.exp (-1 / (2 / 3)) * (1 - 2 / 3 - (2 / 3) ^ 2) / (2 / 3) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)) (by positivity)
    linarith
  obtain ⟨a, ha, ha1⟩ := intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)
    (hc.mono (hs (by norm_num))) ⟨v1.le, v2.le⟩
  obtain ⟨b, hb, hb1⟩ := intermediate_value_Icc' (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
    (hc.mono (hs (by norm_num))) ⟨v3.le, v2.le⟩
  have ha3 : a < 1 / 3 := lt_of_le_of_ne ha.2 fun h => by rw [h] at ha1; linarith
  have hb3 : 1 / 3 < b := lt_of_le_of_ne hb.1 fun h => by rw [← h] at hb1; linarith
  have ha0 : 0 < a := by linarith [ha.1]
  have hb2 : b < 1 := by linarith [hb.2]
  refine ⟨1 - b, 1 - a, by linarith, by linarith, by linarith, by simpa using hb1,
    by simpa using ha1, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, by linarith⟩
  · have h := hanti ⟨hb3.le, hb2⟩ (b := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      (by linarith [hr.2])
    rwa [hb1] at h
  · rcases le_total (1 - r) (1 / 3) with h | h
    · have h1 := hmono ⟨ha0, ha3.le⟩ (b := 1 - r) ⟨by linarith [hr.2], h⟩ (by linarith [hr.2])
      rwa [ha1] at h1
    · have h1 := hanti (a := 1 - r) ⟨h, by linarith [hr.1]⟩ ⟨hb3.le, hb2⟩ (by linarith [hr.1])
      rwa [hb1] at h1
  · have h := hmono (a := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ ⟨ha0, ha3.le⟩
      (by linarith [hr.1])
    rwa [ha1] at h

/-! ## The radial equation

For an orbit on `|p|² = W(|x|²)` let `r = |x|²`.  Then `r' = 4 x·p`, `r'' = 8 F'(r)`, and the
angular
momentum satisfies `16 L² = 16 F(r) - r'²`. -/

/-- **A positive periodic solution of the radial equation** satisfies `L² ≥ F(r₀)`; if there is
equality, it touches the equilibrium `r₀`. -/
theorem radial_periodic {F F' r r' : ℝ → ℝ} {r₁ r₀ T L2 : ℝ} (hT : 0 < T) (h01 : r₁ < r₀)
    (hF : ∀ s ∈ Icc r₁ r₀, HasDerivAt F (F' s) s) (hneg : ∀ s ∈ Ioo r₁ r₀, F' s < 0)
    (hpos : ∀ s, 0 < s → s < r₁ ∨ r₀ < s → 0 < F' s)
    (hr0 : ∃ t, 0 < r t) (hr : ∀ t, HasDerivAt r (r' t) t) (hr' : ∀ t,
        HasDerivAt r' (8 * F' (r t)) t)
    (hL : ∀ t, r' t ^ 2 = 16 * (F (r t) - L2)) (hp : ∀ t, r (t + T) = r t) :
    F r₀ ≤ L2 ∧ (L2 = F r₀ → ∃ m, r m = r₀ ∧ r' m = 0) := by
  have hc : Continuous r := continuous_iff_continuousAt.2 fun t => (hr t).continuousAt
  -- the maximum
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) hc.continuousOn
  have hmax : ∀ t, r t ≤ r m := fun t => by
    obtain ⟨y, hy, e⟩ := (show Function.Periodic r T from hp).exists_mem_Ico₀ hT t
    rw [e]; exact hm ⟨hy.1, hy.2.le⟩
  have hlm : IsLocalMax r m := .of_forall hmax
  have hm0 : r' m = 0 := hlm.hasDerivAt_eq_zero (hr m)
  have hd : deriv r = r' := funext fun t => (hr t).deriv
  have hm1 : F' (r m) ≤ 0 := by
    by_contra h
    push Not at h
    have h1 : IsLocalMin r m := isLocalMin_of_deriv_deriv_pos
      (by rw [hd, (hr' m).deriv]; positivity) (by rw [hd, hm0]) hc.continuousAt
    have h2 : r =ᶠ[𝓝 m] fun _ => r m := by
      filter_upwards [h1, hlm] with t h3 h4 using le_antisymm h4 h3
    have h3 : r' =ᶠ[𝓝 m] fun _ => 0 := by
      filter_upwards [h2.eventually_nhds] with t ht
      rw [← hd, Filter.EventuallyEq.deriv_eq ht, deriv_const]
    have h4 := (hr' m).unique ((hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq h3)
    linarith
  have hmem : r m ∈ Icc r₁ r₀ := by
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    obtain ⟨t0, ht0⟩ := hr0
    linarith [hpos _ (ht0.trans_le (hmax t0)) h]
  have hanti : StrictAntiOn F (Icc r₁ r₀) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt) fun s hs => by
      rw [interior_Icc] at hs
      rw [(hF s (Ioo_subset_Icc_self hs)).deriv]
      exact hneg s hs
  have hLm : L2 = F (r m) := by have := hL m; rw [hm0] at this; linarith
  refine ⟨hLm ▸ hanti.antitoneOn hmem ⟨h01.le, le_rfl⟩ hmem.2, fun h => ⟨m, ?_, hm0⟩⟩
  exact hanti.injOn hmem ⟨h01.le, le_rfl⟩ (hLm ▸ h)

/-! ## The angle -/

/-- **A closed planar curve with angular momentum `L ≠ 0` has the action at least `2π|L|`**.  Here
`x' = 2p`, `L = Im(conj x · p)` is constant, and the action is `∫ 2|p|²`. -/
theorem two_pi_mul_le_action {x p : ℝ → ℂ} {L T : ℝ} (hT : 0 < T) (hp : Continuous p)
    (hx : ∀ t, HasDerivAt x (2 * p t) t) (hL : ∀ t, (conj (x t) * p t).im = L) (hL0 : L ≠ 0)
    (hT' : x T = x 0) : 2 * Real.pi * |L| ≤ ∫ t in (0 : ℝ)..T, 2 * ‖p t‖ ^ 2 := by
  have hx0 : ∀ t, x t ≠ 0 := fun t h => hL0 (by rw [← hL t, h]; simp)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hwc : Continuous fun t => 2 * p t / x t := (continuous_const.mul hp).div hxc hx0
  -- `x(t) exp(-∫ x'/x)` is constant
  let A : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, 2 * p s / x s
  have hA : ∀ t, HasDerivAt A (2 * p t / x t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable _ _)
      (hwc.stronglyMeasurableAtFilter _ _) hwc.continuousAt
  have hconst : ∀ t, HasDerivAt (fun t => x t * cexp (-A t)) 0 t := fun t => by
    refine ((hx t).mul (hA t).neg.cexp).congr_deriv ?_
    field_simp [hx0 t]
    ring
  have h1 := is_const_of_deriv_eq_zero (fun t => (hconst t).differentiableAt)
    (fun t => (hconst t).deriv) T 0
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  rw [hT', hA0, neg_zero, Complex.exp_zero, mul_right_inj' (hx0 0)] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  -- the imaginary part of `x'/x` is `2L/|x|²`
  have him : ∀ t, (2 * p t / x t).im = 2 * L / ‖x t‖ ^ 2 := fun t => by
    have h2 : 2 * p t / x t = 2 * (conj (x t) * p t) / ((‖x t‖ ^ 2 : ℝ) : ℂ) := by
      rw [ofReal_pow, ← conj_mul']
      have h3 : conj (x t) ≠ 0 := (map_ne_zero _).2 (hx0 t)
      field_simp [hx0 t]
    rw [h2, div_ofReal_im, ← hL t]
    simp
  have hsum : ∫ t in (0 : ℝ)..T, 2 * L / ‖x t‖ ^ 2 = -(n * (2 * Real.pi)) := by
    have h2 : (A T).im = -(n * (2 * Real.pi)) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    rw [← h2]
    simp only [A]
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      (hwc.intervalIntegrable _ _)]
    simp only [Complex.imCLM_apply, him]
  have hxn : ∀ t, 0 < ‖x t‖ ^ 2 := fun t => by have := norm_pos_iff.2 (hx0 t); positivity
  have hic : Continuous fun t => 2 * L / ‖x t‖ ^ 2 :=
    continuous_const.div (hxc.norm.pow 2) fun t => (hxn t).ne'
  -- `|L| ∫ 2|L|/|x|² ≤ ∫ 2|p|²`
  have hpt : ∀ t, L ^ 2 / ‖x t‖ ^ 2 ≤ ‖p t‖ ^ 2 := fun t => by
    rw [div_le_iff₀ (hxn t), ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |L| ≤ ‖conj (x t) * p t‖ := by rw [← hL t]; exact abs_im_le_norm _
      _ = _ := by rw [norm_mul, RCLike.norm_conj, mul_comm]
  have hint : L * ∫ t in (0 : ℝ)..T, 2 * L / ‖x t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, 2 * ‖p t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT.le ((hic.const_mul L).intervalIntegrable _ _)
      ((continuous_const.mul (hp.norm.pow 2)).intervalIntegrable _ _) fun t _ => ?_
    have := hpt t
    calc L * (2 * L / ‖x t‖ ^ 2) = 2 * (L ^ 2 / ‖x t‖ ^ 2) := by ring
      _ ≤ _ := by linarith
  have hpos : 0 < L * ∫ t in (0 : ℝ)..T, 2 * L / ‖x t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.intervalIntegral_pos_of_pos ((hic.const_mul L).intervalIntegrable _ _)
      (fun t => ?_) hT
    have h3 : 0 < L ^ 2 := by positivity
    have h4 := hxn t
    calc 0 < 2 * L ^ 2 / ‖x t‖ ^ 2 := by positivity
      _ = _ := by ring
  rw [hsum] at hint hpos
  have hn0 : n ≠ 0 := by rintro rfl; simp at hpos
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  refine le_trans ?_ hint
  rw [← abs_of_pos hpos, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  calc 2 * Real.pi * |L| = |L| * (1 * (2 * Real.pi)) := by ring
    _ ≤ _ := by gcongr

/-- X4, the reason: a periodic solution of `δ'' = c² δ` vanishes. -/
theorem periodic_hyperbolic {δ δ' : ℝ → ℝ} {c T : ℝ} (hc : c ≠ 0) (hT : 0 < T)
    (h1 : ∀ t, HasDerivAt δ (δ' t) t) (h2 : ∀ t, HasDerivAt δ' (c ^ 2 * δ t) t)
    (e1 : δ T = δ 0) (e2 : δ' T = δ' 0) : δ 0 = 0 ∧ δ' 0 = 0 := by
  have h3 : ∀ t, HasDerivAt (fun t => δ t * δ' t) (δ' t ^ 2 + c ^ 2 * δ t ^ 2) t := fun t =>
    ((h1 t).mul (h2 t)).congr_deriv (by ring)
  have hc1 : Continuous δ := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  have hc2 : Continuous δ' := continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  have hc3 : Continuous fun t => δ' t ^ 2 + c ^ 2 * δ t ^ 2 := by fun_prop
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => h3 t)
    (hc3.intervalIntegrable _ _)
  rw [e1, e2, sub_self] at h4
  have h5 : δ' 0 ^ 2 + c ^ 2 * δ 0 ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < δ' 0 ^ 2 + c ^ 2 * δ 0 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have := intervalIntegral.integral_pos hT hc3.continuousOn (fun t _ => by positivity)
      ⟨0, left_mem_Icc.2 hT.le, hpos⟩
    linarith
  have h6 : 0 ≤ c ^ 2 * δ 0 ^ 2 := by positivity
  have h7 := sq_nonneg (δ' 0)
  have h8 : c ^ 2 * δ 0 ^ 2 = 0 := by linarith
  have h9 : δ' 0 ^ 2 = 0 := by linarith
  exact ⟨by simpa [hc] using h8, by simpa using h9⟩

end Profile

end NextOrder.Fourth.Rods
