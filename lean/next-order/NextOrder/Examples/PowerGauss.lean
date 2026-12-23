module

public import NextOrder.Examples.ProfileAnalytic
public import NextOrder.Stub.X4
public import NextOrder.Stub.X9

/-!
# Gaussians and powers have almost no closed orbits (node X28, Theorem 8.5)

Let `|x|² W(x) = c e^{2φ(log |x|)}` with an analytic `φ` that tends to `-∞` at `±∞` and has
exactly one critical point `t₀`, with `φ''(t₀) = κ < 0`.  Write `p = φ'`.  The potential `W` has a
profile with an analytic `u` (`RadProf.exists_profile'`), and `(Lm² - Z²) u(Z)/Lm = (Z/Lm)/(-p)`.
If `1/p → 1` at `-∞` and `-1/p → q` at `+∞`, the angle `turn` of one radial oscillation tends to
`π(q+1)` for `L → 0` and to `2π/√(-κ)` for `L → Lm`.  If these numbers differ, `turn` is an analytic
function that is not constant, and almost no orbit is closed (`RadProf.null_of_phase`).

* `null_power`: `W = c(1+|x|²)^{-b}`, `b > 1`: the limits are `2πβ` and `2π√β`, `β = b/(2(b-1))`;
  they are equal for `b = 2` only (the fish-eye).
* `null_gauss`: `W = c e^{-a|x|²}`: the limits are `π` and `√2 π`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ} {W : Pos d → ℝ}

namespace Ex

open RadProf

/-- If the angle has different limits for `L → 0` and `L → Lm`, and the profile is analytic, then
almost no point of the energy surface lies on a closed orbit. -/
theorem RadProf.null_of_limits {Lm : ℝ} {U u Z : ℝ → ℝ} (hd : 2 ≤ d) (hW : IsPotential W)
    (h : RadialProfile W Lm U u Z) (hu : ∀ ζ ∈ Ioo (-Lm) Lm, AnalyticAt ℝ u ζ) {A B : ℝ}
    (hA : Tendsto (turn Lm u) (𝓝[>] 0) (𝓝 A)) (hB : Tendsto (turn Lm u) (𝓝[<] Lm) (𝓝 B))
    (hAB : A ≠ B) : liouville .whole W (closedPts W) = 0 := by
  obtain ⟨s, t, hs, ht, hst⟩ := t2_separation_nhds hAB
  obtain ⟨a, ha, ha'⟩ := ((hA.eventually hs).and (Ioo_mem_nhdsGT h.Lm_pos)).exists
  obtain ⟨b, hb, hb'⟩ := ((hB.eventually ht).and (Ioo_mem_nhdsLT h.Lm_pos)).exists
  have hne : turn Lm u a ≠ turn Lm u b := fun e =>
    Set.disjoint_left.1 hst ha (e ▸ hb)
  have h1 := ae_not_closed hd hW h (L₁ := Lm) ⟨h.Lm_pos, le_rfl⟩ (fun ζ hζ _ => hu ζ hζ) ha' hb' hne
  have h2 := ae_angMom hd hW h (p := fun _ => True) (Eventually.of_forall fun _ _ => trivial)
  have h3 : ∀ᵐ z ∂liouvilleOn W univ, z ∉ closedPts W := by
    filter_upwards [h1, h2] with z hz1 hz2 using hz1 hz2.1.2
  have h4 := ae_iff.1 h3
  simp only [not_not, ofPred_mem_eq] at h4
  exact h4

/-- If `|x|² W(x) = c e^{2φ(log|x|)}` with one nondegenerate maximum of `φ`, and the two
limits of the angle are different, then almost no orbit is closed.  Here `p = φ'`. -/
theorem RadProf.null_of_phase (hd : 2 ≤ d) (hW : IsPotential W) {c : ℝ} (hc : 0 < c)
    {φ p : ℝ → ℝ} {t₀ κ q : ℝ} (hφ : ∀ t, AnalyticAt ℝ φ t) (hp : ∀ t, HasDerivAt φ (p t) t)
    (hp' : HasDerivAt p κ t₀) (hp0 : p t₀ = 0) (hκ : κ < 0) (h3 : ∀ t < t₀, 0 < p t)
    (h4 : ∀ t > t₀, p t < 0) (h1 : Tendsto φ atBot atBot) (h2 : Tendsto φ atTop atBot)
    (hq₂ : Tendsto (fun t => (p t)⁻¹) atBot (𝓝 1)) (hq₁ : Tendsto (fun t => -(p t)⁻¹) atTop (𝓝 q))
    (hne : Real.pi * (q + 1) ≠ 2 * Real.pi / √(-κ))
    (hx : ∀ x : Pos d, x ≠ 0 → ‖x‖ ^ 2 * W x = c * Real.exp (2 * φ (Real.log ‖x‖))) :
    liouville .whole W (closedPts W) = 0 := by
  let w : ℝ → ℝ := fun t => c * Real.exp (2 * φ t)
  have hw : AnalyticOnNhd ℝ w univ := fun t _ =>
    analyticAt_const.mul (analyticAt_const.mul (hφ t)).rexp'
  have h0 : ∀ t, 0 < w t := fun t => by positivity
  have hw' : ∀ t, HasDerivAt w (2 * w t * p t) t := fun t =>
    ((((hp t).const_mul 2).exp).const_mul c).congr_deriv (by simp only [w]; ring)
  have hdw : deriv w = fun t => 2 * w t * p t := funext fun t => (hw' t).deriv
  have hlim : ∀ {l : Filter ℝ}, Tendsto φ l atBot → Tendsto w l (𝓝 0) := by
    intro l hl
    have := ((Real.tendsto_exp_atBot.comp (hl.const_mul_atBot (two_pos (α := ℝ)))).const_mul c)
    rw [mul_zero] at this
    exact this
  have hddw : deriv (deriv w) t₀ = 2 * w t₀ * κ := by
    rw [hdw]
    refine ((((hw' t₀).const_mul 2).mul hp').congr_deriv ?_).deriv
    rw [hp0]; ring
  obtain ⟨U, u, Z, h, hu, hu0, huZ, hZ0, hZsq⟩ := exists_profile' (W := W) (t₀ := t₀) hw h0
    (hlim h1) (hlim h2) (fun t ht => by rw [hdw]; have := h3 t ht; have := h0 t; positivity)
    (fun t ht => by
      rw [hdw]; exact mul_neg_of_pos_of_neg (by have := h0 t; positivity) (h4 t ht))
    (by rw [hddw]; exact mul_neg_of_pos_of_neg (by have := h0 t₀; positivity) hκ) hx
  set Lm : ℝ := √(w t₀) with hLm
  have hLp : 0 < Lm := h.Lm_pos
  have hLs : Lm ^ 2 = w t₀ := Real.sq_sqrt (h0 t₀).le
  have hmono := AngDist.strictMonoOn_U h
  -- `(Lm² - ζ²) u(ζ)/Lm = (ζ/Lm)/(-p(U ζ))`
  have key : ∀ ζ ∈ Ioo (-Lm) Lm, ζ ≠ 0 →
      ζ / Lm * -(p (U ζ))⁻¹ = (Lm ^ 2 - ζ ^ 2) * u ζ / Lm := by
    intro ζ hζ hζ0
    have hZU : Z (U ζ) = ζ := AngDist.Z_U h hζ
    have ht : U ζ ≠ t₀ := fun e => hζ0 (by rw [← hZU, e, hZ0])
    have e1 := huZ (U ζ) ht
    have e2 := hZsq (U ζ)
    rw [hZU, hdw] at e1
    rw [hZU] at e2
    have hpn : p (U ζ) ≠ 0 := by
      rcases lt_or_gt_of_ne ht with h' | h'
      · exact (h3 _ h').ne'
      · exact (h4 _ h').ne
    have hwn := (h0 (U ζ)).ne'
    have e3 : Lm ^ 2 - ζ ^ 2 = w (U ζ) := by rw [hLs, e2]; ring
    rw [e1, e3]
    field_simp
  have hUtop : Tendsto U (𝓝[<] Lm) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [Ioo_mem_nhdsLT (h.Z_mem M).2] with ζ hζ
    have := hmono (h.Z_mem M) ⟨(h.Z_mem M).1.trans hζ.1, hζ.2⟩ hζ.1
    rw [h.U_Z] at this
    exact this.le
  have hUbot : Tendsto U (𝓝[>] (-Lm)) atBot := by
    refine tendsto_atBot.2 fun M => ?_
    filter_upwards [Ioo_mem_nhdsGT (h.Z_mem M).1] with ζ hζ
    have := hmono ⟨hζ.1, hζ.2.trans (h.Z_mem M).2⟩ (h.Z_mem M) hζ.2
    rw [h.U_Z] at this
    exact this.le
  have hz1 : Tendsto (fun ζ : ℝ => ζ / Lm) (𝓝[<] Lm) (𝓝 1) := by
    have : Tendsto (fun ζ : ℝ => ζ / Lm) (𝓝 Lm) (𝓝 (Lm / Lm)) := tendsto_id.div_const Lm
    rw [div_self hLp.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hz2 : Tendsto (fun ζ : ℝ => ζ / Lm) (𝓝[>] (-Lm)) (𝓝 (-1)) := by
    have : Tendsto (fun ζ : ℝ => ζ / Lm) (𝓝 (-Lm)) (𝓝 (-Lm / Lm)) := tendsto_id.div_const Lm
    rw [neg_div, div_self hLp.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l1 : Tendsto (fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ / Lm) (𝓝[<] Lm) (𝓝 q) := by
    have := hz1.mul (hq₁.comp hUtop)
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hLp] with ζ hζ
    exact key ζ ⟨by linarith [hζ.1], hζ.2⟩ hζ.1.ne'
  have l2 : Tendsto (fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ / Lm) (𝓝[>] (-Lm)) (𝓝 1) := by
    have := hz2.mul (hq₂.neg.comp hUbot)
    rw [neg_mul_neg, one_mul] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_neg_of_pos hLp)] with ζ hζ
    exact key ζ ⟨hζ.1, by linarith [hζ.2]⟩ hζ.2.ne
  refine null_of_limits hd hW h hu (tendsto_turn_zero h l1 l2) (tendsto_turn_max h) ?_
  have e : 2 * Real.pi * Lm * u 0 = 2 * Real.pi / √(-κ) := by
    have e1 : -(deriv (deriv w) t₀) / 2 = w t₀ * -κ := by rw [hddw]; ring
    have hk : √(-κ) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hκ)).ne'
    rw [hu0, e1, Real.sqrt_mul (h0 t₀).le, ← hLm]
    field_simp
  rwa [e]

/-- `e^{2t}` for `t = log|x|` is `|x|²`. -/
theorem RadProf.exp_two_log {x : Pos d} (hx : x ≠ 0) : Real.exp (2 * Real.log ‖x‖) = ‖x‖ ^ 2 := by
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [mul_comm, Real.exp_mul, Real.exp_log h]
  exact Real.rpow_two _

/-- `(e^{2t})' = 2e^{2t}`. -/
theorem RadProf.hasDerivAt_exp_two (t : ℝ) :
    HasDerivAt (fun t => Real.exp (2 * t)) (2 * Real.exp (2 * t)) t :=
  (((hasDerivAt_id t).const_mul 2).exp).congr_deriv (by simp [mul_comm])

theorem RadProf.tendsto_exp_two_atTop : Tendsto (fun t : ℝ => Real.exp (2 * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)

theorem RadProf.tendsto_exp_two_atBot : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)

/-- X27, X28. -/
theorem null_gauss (hd : 2 ≤ d) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    liouville .whole (fun x : Pos d => c * Real.exp (-a * ‖x‖ ^ 2))
      (closedPts fun x : Pos d => c * Real.exp (-a * ‖x‖ ^ 2)) = 0 := by
  have hW : IsPotential fun x : Pos d => c * Real.exp (-a * ‖x‖ ^ 2) := by
    refine ⟨?_, fun x => by positivity, c, fun x => ?_⟩
    · exact contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
    · refine mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.2 ?_)
      nlinarith [mul_nonneg ha.le (sq_nonneg ‖x‖)]
  have hE : Real.exp (2 * (-(Real.log a) / 2)) = a⁻¹ := by
    rw [show 2 * (-(Real.log a) / 2) = -Real.log a by ring, Real.exp_neg, Real.exp_log ha]
  have hp : ∀ t, HasDerivAt (fun t : ℝ => t - a / 2 * Real.exp (2 * t))
      (1 - a * Real.exp (2 * t)) t := fun t =>
    ((hasDerivAt_id t).sub ((hasDerivAt_exp_two t).const_mul (a / 2))).congr_deriv (by ring)
  have hlt : ∀ s t : ℝ, s < t → a * Real.exp (2 * s) < a * Real.exp (2 * t) := fun s t hst =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) ha
  have ht0 : a * Real.exp (2 * (-(Real.log a) / 2)) = 1 := by rw [hE, mul_inv_cancel₀ ha.ne']
  refine null_of_phase hd hW hc (φ := fun t => t - a / 2 * Real.exp (2 * t))
    (p := fun t => 1 - a * Real.exp (2 * t)) (t₀ := -(Real.log a) / 2) (κ := -2) (q := 0)
    (fun t => ?_) hp ?_ ?_ (by norm_num) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · exact analyticAt_id.sub (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).rexp')
  · refine (((hasDerivAt_exp_two _).const_mul a).const_sub 1).congr_deriv ?_
    linear_combination -2 * ht0
  · simp only [ht0, sub_self]
  · have := hlt _ _ ht; rw [ht0] at this; exact sub_pos.2 this
  · have := hlt _ _ ht; rw [ht0] at this; exact sub_neg.2 this
  · refine tendsto_atBot_mono (fun t => ?_) tendsto_id
    have : 0 < a / 2 * Real.exp (2 * t) := by positivity
    simp only [id]; linarith
  · have h1 : Tendsto (fun t : ℝ => 1 - a * t) atTop atBot :=
      tendsto_atBot_add_const_left _ _
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.atTop_mul_atBot₀ h1)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * t)
    have h3 : a / 2 * (2 * t ^ 2) ≤ a / 2 * Real.exp (2 * t) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    simp only [id]; linarith
  · have := (((tendsto_exp_two_atBot.const_mul a).const_sub 1).inv₀ (by simp))
    simpa using this
  · have h1 : Tendsto (fun t : ℝ => a * Real.exp (2 * t) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_exp_two_atTop.const_mul_atTop ha)
    refine h1.inv_tendsto_atTop.congr fun t => ?_
    simp only [Pi.inv_apply]
    rw [← inv_neg, neg_sub]
  · rw [neg_neg, zero_add, mul_one]
    intro e
    have h2 : √2 ≠ 0 := by positivity
    rw [eq_div_iff h2] at e
    have h3 : √2 = 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have h4 := Real.sq_sqrt (zero_le_two (α := ℝ))
    rw [h3] at h4; norm_num at h4
  · intro x hx
    rw [show 2 * (Real.log ‖x‖ - a / 2 * Real.exp (2 * Real.log ‖x‖)) =
      2 * Real.log ‖x‖ + -a * Real.exp (2 * Real.log ‖x‖) by ring, Real.exp_add, exp_two_log hx]
    ring

/-- X27, X28. -/
theorem null_power (hd : 2 ≤ d) {c b : ℝ} (hc : 0 < c) (hb : 1 < b) (hb' : b ≠ 2) :
    liouville .whole (fun x : Pos d => c * (1 + ‖x‖ ^ 2) ^ (-b))
      (closedPts fun x : Pos d => c * (1 + ‖x‖ ^ 2) ^ (-b)) = 0 := by
  have hb0 : 0 < b := one_pos.trans hb
  have hb1 : 0 < b - 1 := sub_pos.2 hb
  have hW : IsPotential fun x : Pos d => c * (1 + ‖x‖ ^ 2) ^ (-b) := by
    refine ⟨?_, fun x => by positivity, c, fun x => ?_⟩
    · refine contDiff_const.mul (ContDiff.rpow_const_of_ne ?_ fun x => ?_)
      · exact contDiff_const.add (contDiff_norm_sq ℝ)
      · positivity
    · refine mul_le_of_le_one_right hc.le (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith))
      nlinarith [sq_nonneg ‖x‖]
  set t₀ : ℝ := -(Real.log (b - 1)) / 2 with ht₀
  have hE : Real.exp (2 * t₀) = (b - 1)⁻¹ := by
    rw [ht₀, show 2 * (-(Real.log (b - 1)) / 2) = -Real.log (b - 1) by ring, Real.exp_neg,
      Real.exp_log hb1]
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp (2 * t) := fun t => by positivity
  have hd1 : ∀ t, HasDerivAt (fun t : ℝ => 1 + Real.exp (2 * t)) (2 * Real.exp (2 * t)) t :=
    fun t => (hasDerivAt_exp_two t).const_add 1
  have hp : ∀ t, HasDerivAt (fun t : ℝ => t - b / 2 * Real.log (1 + Real.exp (2 * t)))
      (1 - b + b * (1 + Real.exp (2 * t))⁻¹) t := fun t =>
    ((hasDerivAt_id t).sub (((hd1 t).log (hpos t).ne').const_mul (b / 2))).congr_deriv (by
      have := (hpos t).ne'
      field_simp; ring)
  have ht0 : 1 - b + b * (1 + Real.exp (2 * t₀))⁻¹ = 0 := by
    rw [hE]
    have := hb1.ne'
    have h2 : 1 + (b - 1)⁻¹ ≠ 0 := by positivity
    field_simp; ring
  have hlt : ∀ s t : ℝ, s < t →
      1 - b + b * (1 + Real.exp (2 * t))⁻¹ < 1 - b + b * (1 + Real.exp (2 * s))⁻¹ := by
    intro s t hst
    have h1 : Real.exp (2 * s) < Real.exp (2 * t) := Real.exp_lt_exp.2 (by linarith)
    have h2 : (1 + Real.exp (2 * t))⁻¹ < (1 + Real.exp (2 * s))⁻¹ :=
      inv_strictAnti₀ (hpos s) (by linarith)
    linarith [mul_lt_mul_of_pos_left h2 hb0]
  have htop : Tendsto (fun t : ℝ => 1 + Real.exp (2 * t)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_exp_two_atTop
  have hbot : Tendsto (fun t : ℝ => 1 + Real.exp (2 * t)) atBot (𝓝 1) := by
    simpa using tendsto_exp_two_atBot.const_add 1
  refine null_of_phase hd hW hc (φ := fun t => t - b / 2 * Real.log (1 + Real.exp (2 * t)))
    (p := fun t => 1 - b + b * (1 + Real.exp (2 * t))⁻¹) (t₀ := t₀) (κ := -(2 * (b - 1) / b))
    (q := (b - 1)⁻¹) (fun t => ?_) hp ?_ ht0 (neg_neg_of_pos (by positivity)) (fun t ht => ?_)
    (fun t ht => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · exact analyticAt_id.sub (analyticAt_const.mul
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id).rexp').log (hpos t)))
  · refine ((((hd1 t₀).inv (hpos t₀).ne').const_mul b).const_add (1 - b)).congr_deriv ?_
    rw [hE]
    have := hb1.ne'
    have h2 : 1 + (b - 1)⁻¹ ≠ 0 := by positivity
    field_simp; ring
  · exact ht0 ▸ hlt _ _ ht
  · exact ht0 ▸ hlt _ _ ht
  · refine tendsto_atBot_mono (fun t => ?_) tendsto_id
    have : 0 ≤ b / 2 * Real.log (1 + Real.exp (2 * t)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.exp_pos (2 * t)]))
    simp only [id]; linarith
  · refine tendsto_atBot_mono (fun t => ?_) (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hb1))
    have : 2 * t ≤ Real.log (1 + Real.exp (2 * t)) := by
      rw [Real.le_log_iff_exp_le (hpos t)]; linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ b / 2)
    simp only [id]; nlinarith
  · have := (((hbot.inv₀ one_ne_zero).const_mul b).const_add (1 - b)).inv₀ (by simp)
    simpa using this
  · have := ((htop.inv_tendsto_atTop.const_mul b).const_add (1 - b)).inv₀
      (by simpa using (sub_neg.2 hb).ne)
    have := this.neg
    rw [mul_zero, add_zero, ← inv_neg, neg_sub] at this
    exact this
  · rw [neg_neg]
    intro e
    set s : ℝ := √(2 * (b - 1) / b) with hs
    have hs2 : s ^ 2 = 2 * (b - 1) / b := Real.sq_sqrt (by positivity)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have e1 : ((b - 1)⁻¹ + 1) * s = 2 := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      rw [eq_div_iff hs0.ne'] at e
      linarith
    have e2 : ((b - 1)⁻¹ + 1) ^ 2 * (2 * (b - 1) / b) = 4 := by
      rw [← hs2, ← mul_pow, e1]; norm_num
    have := hb1.ne'
    field_simp at e2
    apply hb'
    have h7 : b * (b - 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · linarith
    · linarith
  · intro x hx
    have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [exp_two_log hx, show 2 * (Real.log ‖x‖ - b / 2 * Real.log (1 + ‖x‖ ^ 2)) =
      2 * Real.log ‖x‖ + Real.log (1 + ‖x‖ ^ 2) * -b by ring, Real.exp_add, exp_two_log hx,
      ← Real.rpow_def_of_pos h1]
    ring

end Ex

end NextOrder
