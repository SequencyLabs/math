import Results.Exchange.SupBound.Step
import Results.Exchange.Imports

/-! Package B6: monotonicity of the weighted means of `|u|²` and their value at a point. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff

namespace Results.Exchange.SupB

variable {n : ℕ}

/-- The derivative of `max t 0 ^ 3`. -/
theorem hasDerivAt_max_cube (t : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ 3) (3 * max t 0 ^ 2) t := by
  have hneg : ∀ t : ℝ, t ≤ 0 → HasDerivWithinAt (fun t : ℝ => max t 0 ^ 3) 0 (Set.Iic 0) t := by
    intro t ht
    refine (hasDerivWithinAt_const t (Set.Iic 0) (0 : ℝ)).congr (fun s hs => ?_) ?_
    · simp [max_eq_right (Set.mem_Iic.1 hs)]
    · simp [max_eq_right ht]
  have hpos : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun t : ℝ => max t 0 ^ 3) (3 * t ^ 2) (Set.Ici 0) t := by
    intro t ht
    have h := (hasDerivAt_pow 3 t).hasDerivWithinAt (s := Set.Ici 0)
    refine (h.congr (fun s hs => ?_) ?_).congr_deriv (by norm_num)
    · simp [max_eq_left (Set.mem_Ici.1 hs)]
    · simp [max_eq_left ht]
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 := (hneg t h.le).hasDerivAt (Iic_mem_nhds h)
    simpa [max_eq_right h.le] using h1
  · subst h
    have h1 := hneg 0 le_rfl
    have h2 := hpos 0 le_rfl
    norm_num at h2
    have h3 := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa using h3
  · have h1 := (hpos t h.le).hasDerivAt (Ici_mem_nhds h)
    simpa [max_eq_left h.le] using h1

/-- The chain rule for `max g 0 ^ 3`. -/
theorem hasDerivAt_comp_max_cube {g : ℝ → ℝ} {g' s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => max (g s) 0 ^ 3) (3 * max (g s) 0 ^ 2 * g') s := by
  have h := HasDerivAt.comp (𝕜 := ℝ) (𝕜' := ℝ) s (h₂ := fun t : ℝ => max t 0 ^ 3) (h := g)
    (hasDerivAt_max_cube (g s)) hg
  exact h

/-- `d/dr ∫ t₊³ |u|² = 6 r ∫ t₊² |u|²`. -/
theorem hasDerivAt_Tk (u : H1Fun n) (x : Pos n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasDerivAt (Tk u x 3) (6 * r * Tk u x 2 r) r := by
  have hu2 := (memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp
  have hmeas : ∀ (k : ℕ) (s : ℝ), AEStronglyMeasurable
      (fun z => max (tz x s z) 0 ^ k * ‖u.ψ z‖ ^ 2) volume := fun k s =>
    (((contDiff_tz x s).continuous.max continuous_const).pow k).aestronglyMeasurable.mul
      (u.ψ_memLp.aestronglyMeasurable.norm.pow 2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s z => max (tz x s z) 0 ^ 3 * ‖u.ψ z‖ ^ 2)
    (F' := fun s z => 6 * s * (max (tz x s z) 0 ^ 2 * ‖u.ψ z‖ ^ 2))
    (x₀ := r) (s := Metric.ball r 1)
    (bound := fun z => (Metric.closedBall x 2).indicator (fun z => 12 * 16 * ‖u.ψ z‖ ^ 2) z)
    (Metric.ball_mem_nhds r one_pos) (.of_forall fun s => hmeas 3 s)
    (integrable_Tk u x three_ne_zero hr.le) ((hmeas 2 r).const_mul _) ?_ ?_ ?_
  · refine h.2.congr_deriv ?_
    rw [integral_const_mul]
    rfl
  · refine .of_forall fun z s hs => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs2 : |s| ≤ 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have htz : tz x s z = tz x |s| z := by
      unfold tz
      rw [sq_abs]
    rcases le_or_gt (tz x s z) 0 with h0 | h0
    · rw [max_eq_right h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
        norm_zero]
      refine Set.indicator_nonneg (fun _ _ => ?_) z
      positivity
    · have hz : z ∈ Metric.closedBall x 2 :=
        Metric.closedBall_subset_closedBall hs2 (mem_ball_of_tz (abs_nonneg s) (htz ▸ h0))
      rw [Set.indicator_of_mem hz, norm_mul, norm_mul, norm_mul,
        Real.norm_of_nonneg (sq_nonneg ‖u.ψ z‖),
        Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hm : max (tz x s z) 0 ≤ 4 := by
        refine (max_tz_le x z s).trans ?_
        have := pow_le_pow_left₀ (abs_nonneg s) hs2 2
        rw [sq_abs] at this
        linarith
      have hm2 : max (tz x s z) 0 ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ (le_max_right _ _) hm 2).trans_eq (by norm_num)
      have h6 : ‖(6 : ℝ)‖ * ‖s‖ ≤ 12 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
        linarith
      exact mul_le_mul h6 hm2 (pow_nonneg (le_max_right _ _) _) (by norm_num)
  · exact (integrable_indicator_iff measurableSet_closedBall).2 (hu2.const_mul _).integrableOn
  · refine .of_forall fun z s _ => ?_
    have h1 : HasDerivAt (fun s => tz x s z) (2 * s) s := by
      have h := (hasDerivAt_pow 2 s).sub_const (∑ j, ‖z j - x j‖ ^ 2)
      exact h.congr_deriv (by norm_num)
    have h2 := hasDerivAt_comp_max_cube h1
    exact (h2.mul_const (‖u.ψ z‖ ^ 2)).congr_deriv (by ring)

/-- The weighted mean of `|u|²` at radius `r`. -/
def Am (u : H1Fun n) (x : Pos n) (r : ℝ) : ℝ := Tk u x 3 r / r ^ (3 * n + 6)

/-- The weighted mean is nonnegative. -/
theorem Am_nonneg (u : H1Fun n) (x : Pos n) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Am u x r :=
  div_nonneg (Tk_nonneg _ _ _ _) (pow_nonneg hr _)

/-- The derivative of the weighted mean. -/
theorem hasDerivAt_Am (u : H1Fun n) (x : Pos n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasDerivAt (Am u x)
      ((r * (6 * r * Tk u x 2 r) - (3 * n + 6) * Tk u x 3 r) / r ^ (3 * n + 7)) r := by
  have h := (hasDerivAt_Tk u x hr hr1).div (hasDerivAt_pow (3 * n + 6) r)
    (pow_ne_zero _ hr.ne')
  have h' : HasDerivAt (Am u x) _ r := h
  refine h'.congr_deriv ?_
  have e : 3 * n + 6 - 1 = 3 * n + 5 := by omega
  rw [e]
  push_cast
  field_simp
  ring

/-- The elementary inequality behind the monotonicity. -/
theorem mono_algebra {r A D κ q c om M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hom : 0 ≤ om)
    (h : -(κ * (r * D + q * A)) - c * A - 2 * M ^ 2 * om * r ≤ 8 * D) :
    0 ≤ D + (κ * q + c + 2 * om) / 8 * (A + M ^ 2) := by
  have hM := sq_nonneg M
  have hL : 0 ≤ (κ * q + c + 2 * om) * (A + M ^ 2) := by positivity
  rcases le_or_gt 0 D with hD | hD
  · linarith
  · have h1 : κ * r * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hD.le
    have h2 : 2 * M ^ 2 * om * r ≤ 2 * M ^ 2 * om := mul_le_of_le_one_right (by positivity) hr1
    have h3 : 0 ≤ κ * q * M ^ 2 := by positivity
    have h4 : 0 ≤ c * M ^ 2 := by positivity
    have h5 : 0 ≤ om * A := by positivity
    nlinarith

/-- `(A(r) + M²) e^{λ r}` does not decrease, so `A(r) ≤ (A(1) + M²) e^λ`. -/
theorem Am_le (u : H1Fun n) (x : Pos n) {κ c om M : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hom : 0 ≤ om)
    (hstep : ∀ r : ℝ, 0 < r → r ≤ 1 →
      -(6 * κ * r ^ 3 * Tk u x 2 r) - c * r * Tk u x 3 r - 2 * M ^ 2 * om * r ^ (3 * n + 8)
        ≤ 48 * r ^ 2 * Tk u x 2 r - 8 * (3 * n + 6) * Tk u x 3 r)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Am u x r ≤ (Am u x 1 + M ^ 2) * Real.exp ((κ * (3 * n + 6) + c + 2 * om) / 8) := by
  set lam : ℝ := (κ * (3 * n + 6) + c + 2 * om) / 8 with hlam
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    positivity
  set D : ℝ → ℝ := fun r =>
    (r * (6 * r * Tk u x 2 r) - (3 * n + 6) * Tk u x 3 r) / r ^ (3 * n + 7) with hD
  have hder : ∀ s : ℝ, 0 < s → s ≤ 1 → HasDerivAt
      (fun s => (Am u x s + M ^ 2) * Real.exp (lam * s))
      (Real.exp (lam * s) * (D s + lam * (Am u x s + M ^ 2))) s := by
    intro s hs hs1
    have h1 := (hasDerivAt_Am u x hs hs1).add_const (M ^ 2)
    have h2 := ((hasDerivAt_id' s).const_mul lam).exp
    exact (h1.mul h2).congr_deriv (by simp only [hD]; ring)
  have hpos : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ D s + lam * (Am u x s + M ^ 2) := by
    intro s hs hs1
    refine mono_algebra hs hs1 (Am_nonneg u x hs.le) hκ (by positivity) hc hom ?_
    have h := hstep s hs hs1
    have hp : 0 < s ^ (3 * n + 7) := pow_pos hs _
    have e1 : s ^ (3 * n + 8) = s * s ^ (3 * n + 7) := by ring
    have e2 : Am u x s = s * Tk u x 3 s / s ^ (3 * n + 7) := by
      rw [Am, div_eq_div_iff (pow_pos hs _).ne' hp.ne']
      ring
    have lhs : -(κ * (s * D s + (3 * n + 6) * Am u x s)) - c * Am u x s - 2 * M ^ 2 * om * s
        = (-(6 * κ * s ^ 3 * Tk u x 2 s) - c * s * Tk u x 3 s
            - 2 * M ^ 2 * om * s ^ (3 * n + 8)) / s ^ (3 * n + 7) := by
      rw [e1, e2]
      simp only [hD]
      field_simp
      ring
    have rhs : 8 * D s = (48 * s ^ 2 * Tk u x 2 s - 8 * (3 * n + 6) * Tk u x 3 s)
        / s ^ (3 * n + 7) := by
      simp only [hD]
      ring
    rw [lhs, rhs]
    gcongr
  have hmono : MonotoneOn (fun s => (Am u x s + M ^ 2) * Real.exp (lam * s)) (Set.Ioc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
      (f' := fun s => Real.exp (lam * s) * (D s + lam * (Am u x s + M ^ 2)))
      (fun s hs => (hder s hs.1 hs.2).continuousAt.continuousWithinAt) (fun s hs => ?_)
      (fun s hs => ?_)
    · rw [interior_Ioc] at hs
      exact (hder s hs.1 hs.2.le).hasDerivWithinAt
    · rw [interior_Ioc] at hs
      exact mul_nonneg (Real.exp_pos _).le (hpos s hs.1 hs.2.le)
  have h := hmono ⟨hr, hr1⟩ ⟨one_pos, le_rfl⟩ hr1
  simp only [mul_one] at h
  refine le_trans ?_ h
  refine (le_add_of_nonneg_right (sq_nonneg M)).trans (le_mul_of_one_le_right ?_ ?_)
  · exact add_nonneg (Am_nonneg u x hr.le) (sq_nonneg M)
  · exact Real.one_le_exp (mul_nonneg hlam0 hr.le)

/-! ### The value at a point -/

/-- The integral of the weight of radius `1`. -/
def c3 (n : ℕ) : ℝ := ∫ z : Pos n, max (tz 0 1 z) 0 ^ 3

/-- The integral of the weight is positive. -/
theorem c3_pos (n : ℕ) : 0 < c3 n := by
  have hc : Continuous fun z : Pos n => max (tz 0 1 z) 0 ^ 3 :=
    ((contDiff_tz 0 1).continuous.max continuous_const).pow 3
  have hs : HasCompactSupport fun z : Pos n => max (tz 0 1 z) 0 ^ 3 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz => ?_
    refine mem_ball_of_tz zero_le_one ?_
    by_contra h
    exact hz (by simp [max_eq_right (not_lt.1 h)])
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
    (fun z => pow_nonneg (le_max_right _ _) _) (x := 0) ?_
  simp [tz]

/-- The integral of the weight of radius `r`. -/
theorem integral_weight (x : Pos n) {r : ℝ} (hr : 0 < r) :
    ∫ z, max (tz x r z) 0 ^ 3 = r ^ (3 * n + 6) * c3 n := by
  have h1 : ∫ z, max (tz x r z) 0 ^ 3 = ∫ z : Pos n, max (tz 0 r z) 0 ^ 3 := by
    rw [← integral_sub_right_eq_self (fun z : Pos n => max (tz 0 r z) 0 ^ 3) x]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [tz]
  have h2 : ∀ z : Pos n, max (tz 0 r (r • z)) 0 ^ 3 = r ^ 6 * max (tz 0 1 z) 0 ^ 3 := by
    intro z
    have e : tz 0 r (r • z) = r ^ 2 * tz 0 1 z := by
      unfold tz
      simp only [Pi.smul_apply, Pi.zero_apply, sub_zero, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, ← Finset.mul_sum]
      ring
    have e2 : max (r ^ 2 * tz 0 1 z) 0 = r ^ 2 * max (tz 0 1 z) 0 := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg r), mul_zero]
    rw [e, e2]
    ring
  have h3 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Pos n))
    (fun z : Pos n => max (tz 0 r z) 0 ^ 3) r (hR := hr.le)
  simp only [h2, finrank_Pos, smul_eq_mul] at h3
  rw [integral_const_mul] at h3
  rw [h1, c3, pow_add, mul_assoc, h3, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- The weighted mean differs from the value at `x` by at most a multiple of the ball average. -/
theorem abs_Am_sub_le (u : H1Fun n) (x : Pos n) {r : ℝ} (hr : 0 < r) (L : ℝ) :
    |Am u x r - L * c3 n|
      ≤ vol1 n * ⨍ z in Metric.closedBall x r, ‖‖u.ψ z‖ ^ 2 - L‖ := by
  have hu2 := (memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp
  have hp : 0 < r ^ (3 * n + 6) := pow_pos hr _
  have hc : Continuous fun z => max (tz x r z) 0 ^ 3 :=
    ((contDiff_tz x r).continuous.max continuous_const).pow 3
  have hsupp : ∀ z, z ∉ Metric.closedBall x r → max (tz x r z) 0 ^ 3 = 0 := by
    intro z hz
    have h : tz x r z ≤ 0 := not_lt.1 fun h => hz (mem_ball_of_tz hr.le h)
    simp [max_eq_right h]
  have iw : Integrable fun z => max (tz x r z) 0 ^ 3 :=
    hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall x r) hsupp)
  have i1 := integrable_Tk u x three_ne_zero hr.le
  have e : Tk u x 3 r - L * (r ^ (3 * n + 6) * c3 n)
      = ∫ z, max (tz x r z) 0 ^ 3 * (‖u.ψ z‖ ^ 2 - L) := by
    rw [← integral_weight x hr, Tk, ← integral_const_mul, ← integral_sub i1 (iw.const_mul L)]
    exact integral_congr_ae (.of_forall fun z => by ring)
  have iB : IntegrableOn (fun z => ‖‖u.ψ z‖ ^ 2 - L‖) (Metric.closedBall x r) volume :=
    (hu2.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hb : |∫ z, max (tz x r z) 0 ^ 3 * (‖u.ψ z‖ ^ 2 - L)|
      ≤ r ^ 6 * ∫ z in Metric.closedBall x r, ‖‖u.ψ z‖ ^ 2 - L‖ := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((integrable_indicator_iff measurableSet_closedBall).2 (iB.const_mul _))
      (.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.closedBall x r
    · rw [Set.indicator_of_mem hz, norm_mul,
        Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (pow_le_pow_left₀ (le_max_right _ _) (max_tz_le x z r) 3).trans_eq (by ring)
    · rw [Set.indicator_of_notMem hz, hsupp z hz, zero_mul, norm_zero]
  have hv : (volume : Measure (Pos n)).real (Metric.closedBall x r)
      • ⨍ z in Metric.closedBall x r, ‖‖u.ψ z‖ ^ 2 - L‖
      = ∫ z in Metric.closedBall x r, ‖‖u.ψ z‖ ^ 2 - L‖ :=
    measure_smul_setAverage _ measure_closedBall_lt_top.ne
  rw [vol_ball x hr.le, smul_eq_mul] at hv
  have e2 : Am u x r - L * c3 n
      = (∫ z, max (tz x r z) 0 ^ 3 * (‖u.ψ z‖ ^ 2 - L)) / r ^ (3 * n + 6) := by
    rw [← e, Am]
    field_simp
  rw [e2, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine hb.trans_eq ?_
  rw [← hv]
  ring

/-- At almost every point the weighted means tend to `c |u(x)|²`. -/
theorem ae_tendsto_Am (u : H1Fun n) :
    ∀ᵐ x : Pos n, Tendsto (Am u x) (𝓝[>] 0) (𝓝 (‖u.ψ x‖ ^ 2 * c3 n)) := by
  have hu2 := (memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure (Pos n))) hu2.locallyIntegrable 1] with x hx
  have h := hx (l := 𝓝[>] (0 : ℝ)) (fun _ => x) (fun r => r) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [one_mul]
    exact Metric.mem_closedBall_self (le_of_lt hr))
  have h2 := h.const_mul (vol1 n)
  rw [mul_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.norm_eq_abs]
  exact abs_Am_sub_le u x hr _

end Results.Exchange.SupB
