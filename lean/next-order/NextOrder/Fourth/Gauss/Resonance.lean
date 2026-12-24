module

public import NextOrder.Fourth.Gauss.AngleFunction
public import NextOrder.Fourth.Gauss.ToolsReal
public import NextOrder.Examples.Converse

/-!
# The angle function increases (node R1, second part)

Let `Λ = e^{-1/2}`.  The potential `W = e^{-|x|²}` has a radial profile `u` with
`|x|² W = Λ² - ζ²` (`G9.exists_gaussProfile`), and for `0 < L < Λ`
`2π I(0,L²) = radAction L - L turn L` (`G9.act_eq_radial`), so `2π 𝒜(L) = radAction L` and
`𝒜'(L) = L turn'(L)/(2π)`.

*The angle increases.*  With `tan a = Λ t/L`,
`turn L = ∫ (1+t²)⁻¹ Q(ζ(L,t)) dt`, `ζ(L,t)² = (Λ²-L²) Λ² t²/(L²+Λ²t²)`, and
`Q(ζ) = (ζ/Λ)(1/a + 1/b)`, where `1+a > 1` and `1-b < 1` are the two solutions `τ` of
`τ e^{-τ} = Λ² - ζ²`.  By `psi_deriv_neg` we have `Q' < 0` on `(0,Λ)`.  As `ζ(L,t)²` decreases in
`L`, with a rate for `1 ≤ t ≤ 2`, the angle grows at least linearly near every `L`, so `turn' > 0`.
No differentiation under the integral is needed.

*Values.*  `turn → π`, `I(0,L²) → (2π)^{-1/2}` for `L → 0`, and `turn → √2 π`,
`𝒜 → Λ/√2` for `L → Λ`.  So `7/18 ≤ 𝒜 ≤ 43/100`, and `turn = 4π/3` has a solution.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

namespace G9

open NextOrder.Ex

/-- The largest angular momentum `Λ = e^{-1/2}`. -/
noncomputable abbrev La : ℝ := Real.exp (-(1 / 2))

theorem La_pos : 0 < La := Real.exp_pos _

/-- The radial profile of `e^{-|x|²}`; the variable is `ζ`, with `τ e^{-τ} = Λ² - ζ²`,
`τ = e^{2U(ζ)}`. -/
structure GaussProfile (U u Z : ℝ → ℝ) : Prop where
  prof : RadialProfile (fun x : Pos 2 => Real.exp (-‖x‖ ^ 2)) La U u Z
  an : ∀ ζ ∈ Ioo (-La) La, AnalyticAt ℝ u ζ
  u_zero : u 0 = 1 / √(2 * La ^ 2)
  u_Z : ∀ t, t ≠ 0 → u (Z t) =
    Z t / (Real.exp (2 * t) * Real.exp (-Real.exp (2 * t)) * (Real.exp (2 * t) - 1))
  Z_zero : Z 0 = 0
  Z_sq : ∀ t, Z t ^ 2 = La ^ 2 - Real.exp (2 * t) * Real.exp (-Real.exp (2 * t))

/-- The profile exists: the construction is the one in `Ex.null_gauss`. -/
theorem exists_gaussProfile : ∃ U u Z : ℝ → ℝ, GaussProfile U u Z := by
  let w : ℝ → ℝ := fun t => Real.exp (2 * t) * Real.exp (-Real.exp (2 * t))
  have h0 : ∀ t, 0 < w t := fun t => by positivity
  have hw : AnalyticOnNhd ℝ w univ := fun t _ => by
    have h1 : AnalyticAt ℝ (fun t : ℝ => Real.exp (2 * t)) t :=
      (analyticAt_const.mul analyticAt_id).rexp'
    exact h1.mul h1.neg.rexp'
  have hw' : ∀ t, HasDerivAt w (2 * w t * (1 - Real.exp (2 * t))) t := fun t => by
    have h1 := RadProf.hasDerivAt_exp_two t
    refine (h1.mul h1.neg.exp).congr_deriv ?_
    simp only [w, Pi.neg_apply]; ring
  have hdw : deriv w = fun t => 2 * w t * (1 - Real.exp (2 * t)) := funext fun t => (hw' t).deriv
  have hw0 : w 0 = La ^ 2 := by simp only [w, lam_sq]; norm_num
  have hddw : deriv (deriv w) 0 = -(4 * La ^ 2) := by
    rw [hdw]
    refine ((((hw' 0).const_mul 2).mul ((RadProf.hasDerivAt_exp_two 0).const_sub 1)).congr_deriv
      ?_).deriv
    rw [hw0]; norm_num; ring
  have h1 : Tendsto w atBot (𝓝 0) := by
    have := RadProf.tendsto_exp_two_atBot.mul (RadProf.tendsto_exp_two_atBot.neg.rexp)
    simpa using this
  have h2 : Tendsto w atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp RadProf.tendsto_exp_two_atTop
    simpa [Function.comp_def, w] using this
  obtain ⟨U, u, Z, h, hu, hu0, huZ, hZ0, hZsq⟩ := RadProf.exists_profile' (d := 2)
    (W := fun x : Pos 2 => Real.exp (-‖x‖ ^ 2)) (t₀ := 0) hw h0 h1 h2
    (fun t ht => by
      have h3 : Real.exp (2 * t) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      rw [hdw]; exact mul_pos (mul_pos two_pos (h0 t)) (sub_pos.2 h3))
    (fun t ht => by
      have h3 : 1 < Real.exp (2 * t) := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      rw [hdw]; exact mul_neg_of_pos_of_neg (mul_pos two_pos (h0 t)) (sub_neg.2 h3))
    (by rw [hddw]; have := La_pos; exact neg_neg_of_pos (by positivity))
    (fun x hx => by simp only [w]; rw [RadProf.exp_two_log hx])
  have hL : √(w 0) = La := by rw [hw0, Real.sqrt_sq La_pos.le]
  rw [hL] at h hu
  refine ⟨U, u, Z, h, hu, ?_, fun t ht => ?_, hZ0, fun t => by rw [hZsq, hw0]⟩
  · rw [hu0, hddw]; congr 2; ring
  · rw [huZ t ht, hdw]
    simp only
    rw [show -(2 * w t * (1 - Real.exp (2 * t))) = 2 * (w t * (Real.exp (2 * t) - 1)) by ring,
      mul_div_mul_left _ _ two_ne_zero]

variable {U u Z : ℝ → ℝ}

/-! ### The even part of `q` -/

/-- `q(ζ) = (Λ² - ζ²) u(ζ)/Λ`. -/
noncomputable def qq (u : ℝ → ℝ) (ζ : ℝ) : ℝ := (La ^ 2 - ζ ^ 2) * u ζ / La

/-- `Q(ζ) = q(ζ) + q(-ζ)`. -/
noncomputable def qe (u : ℝ → ℝ) (ζ : ℝ) : ℝ := qq u ζ + qq u (-ζ)

theorem neg_mem {ζ : ℝ} (hζ : ζ ∈ Ioo (-La) La) : -ζ ∈ Ioo (-La) La :=
  ⟨neg_lt_neg hζ.2, by linarith [hζ.1]⟩

theorem U_zero (h : GaussProfile U u Z) : U 0 = 0 := by
  have := h.prof.U_Z 0
  rwa [h.Z_zero] at this

/-- `τ e^{-τ} = Λ² - ζ²` for `τ = e^{2U(ζ)}`. -/
theorem tau_eq (h : GaussProfile U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo (-La) La) :
    Real.exp (2 * U ζ) * Real.exp (-Real.exp (2 * U ζ)) = La ^ 2 - ζ ^ 2 := by
  have h1 := h.Z_sq (U ζ)
  rw [AngDist.Z_U h.prof hζ] at h1
  linarith

theorem tau_gt (h : GaussProfile U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 La) : 1 < Real.exp (2 * U ζ) := by
  have h1 := AngDist.strictMonoOn_U h.prof ⟨neg_neg_of_pos La_pos, La_pos⟩
    ⟨(neg_neg_of_pos La_pos).trans hζ.1, hζ.2⟩ hζ.1
  rw [U_zero h] at h1
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

theorem tau_lt (h : GaussProfile U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo (-La) 0) :
    Real.exp (2 * U ζ) < 1 := by
  have h1 := AngDist.strictMonoOn_U h.prof ⟨hζ.1, hζ.2.trans La_pos⟩
    ⟨neg_neg_of_pos La_pos, La_pos⟩ hζ.2
  rw [U_zero h] at h1
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

theorem u_eq (h : GaussProfile U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo (-La) La) (h0 : ζ ≠ 0) :
    u ζ = ζ / ((La ^ 2 - ζ ^ 2) * (Real.exp (2 * U ζ) - 1)) := by
  have h1 : U ζ ≠ 0 := fun e => h0 (by rw [← AngDist.Z_U h.prof hζ, e, h.Z_zero])
  have h2 := h.u_Z (U ζ) h1
  rwa [AngDist.Z_U h.prof hζ, tau_eq h hζ] at h2

theorem qq_eq (h : GaussProfile U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo (-La) La) (h0 : ζ ≠ 0) :
    qq u ζ = ζ / La * (Real.exp (2 * U ζ) - 1)⁻¹ := by
  have h1 : La ^ 2 - ζ ^ 2 ≠ 0 := by rw [← tau_eq h hζ]; positivity
  have h2 := La_pos.ne'
  rw [qq, u_eq h hζ h0]
  field_simp

theorem qe_neg (ζ : ℝ) : qe u (-ζ) = qe u ζ := by rw [qe, qe, neg_neg, add_comm]

theorem qe_abs (ζ : ℝ) : qe u |ζ| = qe u ζ := by
  rcases abs_choice ζ with e | e <;> rw [e]
  exact qe_neg ζ

theorem analyticAt_qe (h : GaussProfile U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo (-La) La) :
    AnalyticAt ℝ (qe u) ζ := by
  have h1 : ∀ ξ ∈ Ioo (-La) La, AnalyticAt ℝ (qq u) ξ := fun ξ hξ =>
    ((analyticAt_const.sub (analyticAt_id.pow 2)).mul (h.an ξ hξ)).div analyticAt_const La_pos.ne'
  exact (h1 ζ hζ).add (AnalyticAt.comp (g := qq u) (h1 _ (neg_mem hζ)) analyticAt_id.neg)

/-- `Q' < 0` on `(0,Λ)`. -/
theorem deriv_qe_neg (h : GaussProfile U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 La) :
    deriv (qe u) ζ < 0 := by
  have hL := La_pos
  have hm : ∀ ξ ∈ Ioo 0 La, ξ ∈ Ioo (-La) La := fun ξ hξ => ⟨by linarith [hξ.1], hξ.2⟩
  have hm' : ∀ ξ ∈ Ioo 0 La, -ξ ∈ Ioo (-La) 0 := fun ξ hξ =>
    ⟨neg_lt_neg hξ.2, neg_neg_of_pos hξ.1⟩
  let a : ℝ → ℝ := fun ξ => Real.exp (2 * U ξ) - 1
  let b : ℝ → ℝ := fun ξ => 1 - Real.exp (2 * U (-ξ))
  have hE : ∀ ξ ∈ Ioo 0 La, qe u ξ = ξ / La * ((a ξ)⁻¹ + (b ξ)⁻¹) := fun ξ hξ => by
    rw [qe, qq_eq h (hm ξ hξ) hξ.1.ne', qq_eq h (neg_mem (hm ξ hξ)) (neg_ne_zero.2 hξ.1.ne'),
      ← neg_sub 1 (Real.exp (2 * U (-ξ))), inv_neg]
    simp only [a, b]; ring
  have ha : 0 < a ζ := sub_pos.2 (tau_gt h hζ)
  have hb : 0 < b ζ := sub_pos.2 (tau_lt h (hm' ζ hζ))
  have hb1 : b ζ < 1 := sub_lt_self _ (Real.exp_pos _)
  have ea := tau_eq h (hm ζ hζ)
  have eb := tau_eq h (neg_mem (hm ζ hζ))
  have ua := u_eq h (hm ζ hζ) hζ.1.ne'
  have ub := u_eq h (neg_mem (hm ζ hζ)) (neg_ne_zero.2 hζ.1.ne')
  have da : HasDerivAt a (Real.exp (2 * U ζ) * (2 * u ζ)) ζ :=
    (((h.prof.hasDeriv ζ (hm ζ hζ)).const_mul 2).exp).sub_const 1
  have db : HasDerivAt b (-(Real.exp (2 * U (-ζ)) * (2 * (u (-ζ) * -1)))) ζ :=
    ((((h.prof.hasDeriv (-ζ) (neg_mem (hm ζ hζ))).comp ζ
      (hasDerivAt_neg ζ)).const_mul 2).exp).const_sub 1
  have hD := (((hasDerivAt_id ζ).div_const La).mul ((da.inv ha.ne').add (db.inv hb.ne')))
  have hS : 0 < La ^ 2 - ζ ^ 2 := by rw [← ea]; positivity
  -- the inequality
  set nu : ℝ := Real.log (La ^ 2 / (La ^ 2 - ζ ^ 2)) with hnu
  have hen : Real.exp nu = La ^ 2 / (La ^ 2 - ζ ^ 2) := Real.exp_log (by positivity)
  have ha1 : Real.exp (2 * U ζ) = 1 + a ζ := by simp only [a]; ring
  have hb2 : Real.exp (2 * U (-ζ)) = 1 - b ζ := by simp only [b]; ring
  rw [neg_sq] at eb ub
  rw [ha1] at ea ua da hD
  rw [hb2] at eb ub db hD
  have key : ∀ x s : ℝ, x * Real.exp (-x) = s → 0 < s → x * (La ^ 2 / s) = Real.exp (x - 1) := by
    intro x s hx hs
    have h3 : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have h4 : x ≠ 0 := by rintro rfl; rw [zero_mul] at hx; exact hs.ne hx
    rw [← hx, lam_sq, show x - 1 = -1 - -x by ring, Real.exp_sub]
    field_simp
  have h1 : (1 + a ζ) * Real.exp nu = Real.exp (a ζ) := by
    rw [hen, key _ _ ea hS]; congr 1; ring
  have h2 : (1 - b ζ) * Real.exp nu = Real.exp (-b ζ) := by
    rw [hen, key _ _ eb hS]; congr 1; ring
  have h3 := psi_deriv_neg ha hb hb1 h1 h2
  have e4 : Real.exp nu - 1 = ζ ^ 2 / (La ^ 2 - ζ ^ 2) := by
    rw [hen, div_sub_one hS.ne']; congr 1; ring
  have hev : qe u =ᶠ[𝓝 ζ] fun ξ => ξ / La * ((a ξ)⁻¹ + (b ξ)⁻¹) := by
    filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with ξ hξ using hE ξ hξ
  rw [hev.deriv_eq]
  refine lt_of_eq_of_lt (HasDerivAt.deriv hD) ?_
  rw [e4] at h3
  have h5 := mul_neg_of_pos_of_neg (inv_pos.2 hL) h3
  refine lt_of_eq_of_lt ?_ h5
  rw [ua, ub, add_sub_cancel_left, show 1 - b ζ - 1 = -b ζ by ring]
  simp only [Pi.add_apply, Pi.inv_apply, id]
  have := ha.ne'; have := hb.ne'; have := hS.ne'
  generalize a ζ = A at *
  generalize b ζ = B at *
  field_simp
  ring

/-- `Q` decreases on `[0,Λ)`. -/
theorem antitoneOn_qe (h : GaussProfile U u Z) : AntitoneOn (qe u) (Ico 0 La) := by
  have hm : ∀ ζ ∈ Ico 0 La, ζ ∈ Ioo (-La) La := fun ζ hζ => ⟨by linarith [hζ.1, La_pos], hζ.2⟩
  refine (strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun ζ hζ =>
    (analyticAt_qe h (hm ζ hζ)).continuousAt.continuousWithinAt) fun ζ hζ => ?_).antitoneOn
  rw [interior_Ico] at hζ
  exact deriv_qe_neg h hζ

/-! ### Limits of the angle -/

theorem tendsto_U_top (h : GaussProfile U u Z) : Tendsto U (𝓝[<] La) atTop := by
  have hmono := AngDist.strictMonoOn_U h.prof
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [Ioo_mem_nhdsLT (h.prof.Z_mem M).2] with ζ hζ
  have := hmono (h.prof.Z_mem M) ⟨(h.prof.Z_mem M).1.trans hζ.1, hζ.2⟩ hζ.1
  rw [h.prof.U_Z] at this
  exact this.le

theorem tendsto_U_bot (h : GaussProfile U u Z) : Tendsto U (𝓝[>] (-La)) atBot := by
  have hmono := AngDist.strictMonoOn_U h.prof
  refine tendsto_atBot.2 fun M => ?_
  filter_upwards [Ioo_mem_nhdsGT (h.prof.Z_mem M).1] with ζ hζ
  have := hmono ⟨hζ.1, hζ.2.trans (h.prof.Z_mem M).2⟩ (h.prof.Z_mem M) hζ.2
  rw [h.prof.U_Z] at this
  exact this.le

theorem tendsto_qq_max (h : GaussProfile U u Z) : Tendsto (qq u) (𝓝[<] La) (𝓝 0) := by
  have hL := La_pos
  have h1 : Tendsto (fun ζ : ℝ => ζ / La) (𝓝[<] La) (𝓝 (La / La)) :=
    (tendsto_id.div_const La).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ζ => Real.exp (2 * U ζ) - 1) (𝓝[<] La) atTop :=
    tendsto_atTop_add_const_right _ (-1) (RadProf.tendsto_exp_two_atTop.comp (tendsto_U_top h))
  have h3 := h1.mul h2.inv_tendsto_atTop
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hL] with ζ hζ
  exact (qq_eq h ⟨by linarith [hζ.1], hζ.2⟩ hζ.1.ne').symm

theorem tendsto_qq_min (h : GaussProfile U u Z) : Tendsto (qq u) (𝓝[>] (-La)) (𝓝 1) := by
  have hL := La_pos
  have h1 : Tendsto (fun ζ : ℝ => ζ / La) (𝓝[>] (-La)) (𝓝 (-La / La)) :=
    (tendsto_id.div_const La).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ζ => Real.exp (2 * U ζ) - 1) (𝓝[>] (-La)) (𝓝 (0 - 1)) :=
    (RadProf.tendsto_exp_two_atBot.comp (tendsto_U_bot h)).sub_const 1
  have h3 := h1.mul (h2.inv₀ (by norm_num))
  rw [neg_div, div_self hL.ne', show (-1 : ℝ) * (0 - 1)⁻¹ = 1 by norm_num] at h3
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (neg_neg_of_pos hL)] with ζ hζ
  exact (qq_eq h ⟨hζ.1, by linarith [hζ.2]⟩ hζ.2.ne).symm

/-- `turn → π` for `L → 0`. -/
theorem tendsto_turn_left (h : GaussProfile U u Z) :
    Tendsto (turn La u) (𝓝[>] 0) (𝓝 Real.pi) := by
  have := tendsto_turn_zero h.prof (tendsto_qq_max h) (tendsto_qq_min h)
  rwa [zero_add, mul_one] at this

theorem La_mul_u_zero (h : GaussProfile U u Z) : La * u 0 = 1 / √2 := by
  have hL := La_pos
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  rw [h.u_zero, Real.sqrt_mul zero_le_two, Real.sqrt_sq hL.le]
  field_simp

/-- `turn → √2 π` for `L → Λ`. -/
theorem tendsto_turn_right (h : GaussProfile U u Z) :
    Tendsto (turn La u) (𝓝[<] La) (𝓝 (√2 * Real.pi)) := by
  have h1 := tendsto_turn_max h.prof
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have h3 := Real.sq_sqrt (zero_le_two (α := ℝ))
  rwa [mul_assoc, La_mul_u_zero h, show 2 * Real.pi * (1 / √2) = √2 * Real.pi by
    field_simp; rw [h3]] at h1

/-! ### The angle grows at least linearly -/

/-- `ζ(L,t)`: the argument of `q` after the substitution `tan a = Λ t/L`. -/
noncomputable def zz (L t : ℝ) : ℝ := rad La L * Real.sin (Real.arctan (La / L * t))

theorem zz_mem {L : ℝ} (hL : L ∈ Ioo 0 La) (t : ℝ) : zz L t ∈ Ioo (-La) La :=
  Angle.mul_sin_mem (Angle.abs_rad_lt La_pos hL.1) _

theorem zz_neg (L t : ℝ) : zz L (-t) = -zz L t := by
  rw [zz, zz, mul_neg, Real.arctan_neg, Real.sin_neg, mul_neg]

theorem continuous_zz (L : ℝ) : Continuous (zz L) := by
  have := Real.continuous_arctan
  unfold zz; fun_prop

theorem zz_sq {L : ℝ} (hL : L ∈ Ioo 0 La) (t : ℝ) :
    zz L t ^ 2 = La ^ 2 - La ^ 2 * (L ^ 2 * (1 + t ^ 2)) / (L ^ 2 + La ^ 2 * t ^ 2) := by
  have h1 := hL.1
  have h2 := La_pos
  have h3 : 0 < L ^ 2 + La ^ 2 * t ^ 2 := by positivity
  rw [zz, mul_pow, Orbit.rad_sq hL, Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The integrand `q(ζ(L,t))/(1+t²)` is integrable. -/
theorem integrable_qq (h : GaussProfile U u Z) {L : ℝ} (hL : L ∈ Ioo 0 La) :
    Integrable fun t => (1 + t ^ 2)⁻¹ * qq u (zz L t) := by
  have hq : ContinuousOn (qq u) (Ioo (-La) La) :=
    ((by fun_prop : ContinuousOn (fun ζ : ℝ => La ^ 2 - ζ ^ 2) _).mul h.prof.u_cont).div_const _
  obtain ⟨C, hC⟩ := Angle.exists_bound hq (tendsto_qq_max h) (tendsto_qq_min h)
  refine (integrable_inv_one_add_sq.mul_const C).mono' ?_ (Eventually.of_forall fun t => ?_)
  · refine (Continuous.mul ?_ (hq.comp_continuous (continuous_zz L)
      (zz_mem hL))).aestronglyMeasurable
    exact Continuous.inv₀ (by fun_prop) fun t => by positivity
  · have hp : 0 < (1 + t ^ 2)⁻¹ := by positivity
    rw [norm_mul, Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left (hC _ (zz_mem hL t)) hp.le

theorem turn_eq_qe (h : GaussProfile U u Z) {L : ℝ} (hL : L ∈ Ioo 0 La) :
    (Integrable fun t => (1 + t ^ 2)⁻¹ * qe u (zz L t)) ∧
      turn La u L = ∫ t : ℝ, (1 + t ^ 2)⁻¹ * qe u (zz L t) := by
  have i1 := integrable_qq h hL
  have e1 : (fun t : ℝ => (1 + t ^ 2)⁻¹ * qe u (zz L t)) = fun t =>
      (1 + t ^ 2)⁻¹ * qq u (zz L t) + (1 + (-t) ^ 2)⁻¹ * qq u (zz L (-t)) := by
    funext t
    rw [zz_neg, neg_sq, qe]; ring
  have i2 : Integrable fun t : ℝ => (1 + (-t) ^ 2)⁻¹ * qq u (zz L (-t)) := i1.comp_neg
  rw [e1]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_neg_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹ * qq u (zz L t)) volume,
    ← two_mul]
  have h1 := Angle.half_eq La_pos hL u
  have h2 : turn La u L = 2 * ∫ a in -(Real.pi / 2)..Real.pi / 2,
      L * u (rad La L * Real.sin a) := by
    refine Angle.integral_sin_eq_two_mul (g := fun s => L * u (rad La L * s)) ?_
    exact continuous_const.mul (h.prof.u_cont.comp_continuous (by fun_prop)
      (Angle.mul_sin_mem (Angle.abs_rad_lt La_pos hL.1)))
  rw [h2, h1]
  rfl

/-- The square of `ζ(L,t)` decreases in `L`; for `1 ≤ t ≤ 2` with a rate. -/
theorem zz_sq_sub {L y : ℝ} (hL : L ∈ Ioo 0 La) (hy : y ∈ Ioo 0 La) (hLy : L ≤ y) (t : ℝ) :
    zz y t ^ 2 ≤ zz L t ^ 2 ∧
      (t ∈ Icc (1 : ℝ) 2 → 4 / 25 * L * (y - L) ≤ zz L t ^ 2 - zz y t ^ 2) := by
  have h1 := hL.1
  have h2 := hy.1
  have h3 := La_pos
  have p1 : 0 < L ^ 2 + La ^ 2 * t ^ 2 := by positivity
  have p2 : 0 < y ^ 2 + La ^ 2 * t ^ 2 := by positivity
  have h4 : L ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1.le hLy 2
  have h5 : 0 ≤ y ^ 2 - L ^ 2 := sub_nonneg.2 h4
  have e : zz L t ^ 2 - zz y t ^ 2 = La ^ 4 * ((1 + t ^ 2) * t ^ 2) * (y ^ 2 - L ^ 2) /
      ((L ^ 2 + La ^ 2 * t ^ 2) * (y ^ 2 + La ^ 2 * t ^ 2)) := by
    rw [zz_sq hL, zz_sq hy]
    field_simp
    ring
  refine ⟨?_, fun ht => ?_⟩
  · have : 0 ≤ zz L t ^ 2 - zz y t ^ 2 := by rw [e]; positivity
    linarith
  · have t1 : 1 ≤ t ^ 2 := by nlinarith [ht.1]
    have t2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
    have hs : 0 < La ^ 2 := by positivity
    have q1 : L ^ 2 + La ^ 2 * t ^ 2 ≤ 5 * La ^ 2 := by
      nlinarith [pow_le_pow_left₀ h1.le hL.2.le 2]
    have q2 : y ^ 2 + La ^ 2 * t ^ 2 ≤ 5 * La ^ 2 := by
      nlinarith [pow_le_pow_left₀ h2.le hy.2.le 2]
    rw [e, le_div_iff₀ (mul_pos p1 p2)]
    have q3 := mul_le_mul q1 q2 p2.le (by positivity)
    have q4 : 0 ≤ L * (y - L) := mul_nonneg h1.le (sub_nonneg.2 hLy)
    have q5 : 2 * (L * (y - L)) ≤ y ^ 2 - L ^ 2 := by nlinarith [sq_nonneg (y - L)]
    have q6 : 2 ≤ (1 + t ^ 2) * t ^ 2 := by nlinarith
    calc 4 / 25 * L * (y - L) * ((L ^ 2 + La ^ 2 * t ^ 2) * (y ^ 2 + La ^ 2 * t ^ 2))
        = 4 / 25 * (L * (y - L)) * ((L ^ 2 + La ^ 2 * t ^ 2) * (y ^ 2 + La ^ 2 * t ^ 2)) := by ring
      _ ≤ 4 / 25 * (L * (y - L)) * (5 * La ^ 2 * (5 * La ^ 2)) :=
          mul_le_mul_of_nonneg_left q3 (by positivity)
      _ = La ^ 4 * 2 * (2 * (L * (y - L))) := by ring
      _ ≤ La ^ 4 * ((1 + t ^ 2) * t ^ 2) * (y ^ 2 - L ^ 2) := by gcongr

theorem zz_pos {L t : ℝ} (hL : L ∈ Ioo 0 La) (ht : 0 < t) : 0 < zz L t := by
  have h1 := hL.1
  have h2 := La_pos
  rw [zz, Real.sin_arctan]
  exact mul_pos (Orbit.rad_pos hL) (by positivity)

/-- `Q(ζ(L,t))` increases in `L`. -/
theorem qe_zz_mono (h : GaussProfile U u Z) {L y : ℝ} (hL : L ∈ Ioo 0 La) (hy : y ∈ Ioo 0 La)
    (hLy : L ≤ y) (t : ℝ) : qe u (zz L t) ≤ qe u (zz y t) := by
  rw [← qe_abs (zz L t), ← qe_abs (zz y t)]
  exact antitoneOn_qe h ⟨abs_nonneg _, abs_lt.2 (zz_mem hy t)⟩
    ⟨abs_nonneg _, abs_lt.2 (zz_mem hL t)⟩ (sq_le_sq.1 (zz_sq_sub hL hy hLy t).1)

/-- Near every `L ∈ (0,Λ)` the angle grows at least linearly to the right of `L`. -/
theorem turn_growth (h : GaussProfile U u Z) {L : ℝ} (hL : L ∈ Ioo 0 La) :
    ∃ c > 0, ∀ᶠ y in 𝓝[>] L, c * (y - L) ≤ turn La u y - turn La u L := by
  have hLa := La_pos
  obtain ⟨L', hL1, hL2⟩ := exists_between hL.2
  have hy0 : ∀ y ∈ Icc L L', y ∈ Ioo 0 La := fun y hy =>
    ⟨hL.1.trans_le hy.1, hy.2.trans_lt hL2⟩
  -- for `y ∈ [L,L']` and `t ∈ [1,2]` the point `ζ(y,t)` stays in `[z₁,z₂] ⊂ (0,Λ)`
  let K : Set ℝ := (fun p : ℝ × ℝ => zz p.1 p.2) '' (Icc L L' ×ˢ Icc 1 2)
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => La / p.1 * p.2) (Icc L L' ×ˢ Icc 1 2) :=
      (continuousOn_const.div continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc L L' ×ˢ Icc 1 2) =>
        (hy0 _ hp.1).1.ne').mul continuousOn_snd
    exact ((Angle.continuous_rad (Lm := La)).comp_continuousOn continuousOn_fst).mul
      ((Real.continuous_sin.comp Real.continuous_arctan).comp_continuousOn h1)
  have hKne : K.Nonempty := ⟨_, (L, 1), ⟨⟨le_rfl, hL1.le⟩, by norm_num, by norm_num⟩, rfl⟩
  have hKm : ∀ z ∈ K, z ∈ Ioo 0 La := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨zz_pos (hy0 _ hp.1) (zero_lt_one.trans_le hp.2.1), (zz_mem (hy0 _ hp.1) _).2⟩
  obtain ⟨z₁, hz1, hz1'⟩ := hK.exists_isLeast hKne
  obtain ⟨z₂, hz2, hz2'⟩ := hK.exists_isGreatest hKne
  have hI : ∀ z ∈ Icc z₁ z₂, z ∈ Ioo 0 La := fun z hz =>
    ⟨(hKm _ hz1).1.trans_le hz.1, hz.2.trans_lt (hKm _ hz2).2⟩
  have hA : ∀ z ∈ Icc z₁ z₂, AnalyticAt ℝ (qe u) z := fun z hz =>
    analyticAt_qe h ⟨by linarith [(hI z hz).1], (hI z hz).2⟩
  obtain ⟨ζ₀, hζ₀, hmax⟩ := (isCompact_Icc (a := z₁) (b := z₂)).exists_isMaxOn
    ⟨z₁, le_rfl, hz1' hz2⟩ (fun z hz => (hA z hz).deriv.continuousAt.continuousWithinAt)
  set M := deriv (qe u) ζ₀ with hM
  have hM0 : M < 0 := deriv_qe_neg h (hI _ hζ₀)
  have hr : 0 < L / La := div_pos hL.1 hLa
  refine ⟨5⁻¹ * (-M * (2 / 25 * (L / La))), by have := neg_pos.2 hM0; positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hL1] with y hy
  have hym : y ∈ Icc L L' := ⟨hy.1.le, hy.2.le⟩
  have hyL := hy0 y hym
  obtain ⟨i1, e1⟩ := turn_eq_qe h hL
  obtain ⟨i2, e2⟩ := turn_eq_qe h hyL
  rw [e1, e2, ← integral_sub i2 i1]
  set c := 5⁻¹ * (-M * (2 / 25 * (L / La))) with hc
  have e3 : ∫ t, (Icc (1 : ℝ) 2).indicator (fun _ => c * (y - L)) t = c * (y - L) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    simp [Measure.real]
    norm_num
  rw [← e3]
  refine integral_mono (IntegrableOn.integrable_indicator (integrableOn_const (by simp))
    measurableSet_Icc) (i2.sub i1) fun t => ?_
  have hp : 0 < (1 + t ^ 2)⁻¹ := by positivity
  have hmono := qe_zz_mono h hL hyL hy.1.le t
  simp only
  rw [← mul_sub]
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · rw [indicator_of_mem ht]
    have m1 : zz y t ∈ Icc z₁ z₂ := by
      have : zz y t ∈ K := ⟨(y, t), ⟨hym, ht⟩, rfl⟩
      exact ⟨hz1' this, hz2' this⟩
    have m2 : zz L t ∈ Icc z₁ z₂ := by
      have : zz L t ∈ K := ⟨(L, t), ⟨⟨le_rfl, hL1.le⟩, ht⟩, rfl⟩
      exact ⟨hz1' this, hz2' this⟩
    obtain ⟨s1, s2⟩ := zz_sq_sub hL hyL hy.1.le t
    have p1 := hI _ m1
    have p2 := hI _ m2
    have hle : zz y t ≤ zz L t := (sq_le_sq₀ p1.1.le p2.1.le).1 s1
    have h5 := (convex_Icc z₁ z₂).image_sub_le_mul_sub_of_deriv_le
      (fun z hz => (hA z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hA z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => hmax (interior_subset hz)) _ m1 _ m2 hle
    have h6 : 2 / 25 * (L / La) * (y - L) ≤ zz L t - zz y t := by
      have s3 := s2 ht
      have h7 : zz L t ^ 2 - zz y t ^ 2 ≤ (zz L t - zz y t) * (2 * La) := by
        nlinarith [p1.2, p2.2, mul_nonneg (sub_nonneg.2 hle)
          (by linarith [p1.2, p2.2] : 0 ≤ 2 * La - (zz L t + zz y t))]
      have h8 := s3.trans h7
      rw [← div_le_iff₀ (by positivity)] at h8
      refine le_trans (le_of_eq ?_) h8
      field_simp
      ring
    have h9 : -M * (2 / 25 * (L / La) * (y - L)) ≤ qe u (zz y t) - qe u (zz L t) := by
      have := mul_le_mul_of_nonneg_left h6 (neg_pos.2 hM0).le
      linarith
    have h10 : (5 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [ht.1, ht.2])
    calc c * (y - L) = 5⁻¹ * (-M * (2 / 25 * (L / La) * (y - L))) := by rw [hc]; ring
      _ ≤ 5⁻¹ * (qe u (zz y t) - qe u (zz L t)) := mul_le_mul_of_nonneg_left h9 (by norm_num)
      _ ≤ (1 + t ^ 2)⁻¹ * (qe u (zz y t) - qe u (zz L t)) :=
          mul_le_mul_of_nonneg_right h10 (sub_nonneg.2 hmono)
  · rw [indicator_of_notMem ht]
    exact mul_nonneg hp.le (sub_nonneg.2 hmono)

/-! ### The action -/

/-- `2π I(0,L²) = radAction L - L turn L` for `0 < L < Λ`: the substitution `y = U(R sin a)`. -/
theorem act_eq_radial (h : GaussProfile U u Z) {L : ℝ} (hL : L ∈ Ioo 0 La) :
    2 * Real.pi * act 0 (L ^ 2) = radAction La u L - L * turn La u L := by
  have hR0 := Orbit.rad_pos hL
  have hR1 := Orbit.rad_lt hL
  have hR2 := Orbit.rad_sq hL
  set R := rad La L with hR
  have hl : 0 < L ^ 2 := pow_pos hL.1 2
  have hl1 : L ^ 2 < Real.exp (-1) := by
    rw [← lam_sq]; exact pow_lt_pow_left₀ hL.2 hL.1.le two_ne_zero
  have hm : ∀ a, R * Real.sin a ∈ Ioo (-La) La := Orbit.mul_sin_mem hR0.le hR1
  have hu := Orbit.continuous_u_sin h.prof hR0.le hR1
  -- the right side
  have e1 : radAction La u L - L * turn La u L =
      2 * ∫ a in -(Real.pi / 2)..Real.pi / 2, R ^ 2 * (1 - Real.sin a ^ 2) *
        u (R * Real.sin a) := by
    rw [Orbit.radAction_sub h.prof hL, Orbit.integral_sin_mul_U h.prof hR0.le hR1, ← mul_assoc,
      ← Angle.integral_sin_eq_two_mul (g := fun s => R ^ 2 * (1 - s ^ 2) * u (R * s))
        (by exact (by fun_prop : Continuous fun a => R ^ 2 * (1 - Real.sin a ^ 2)).mul hu),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a _ => ?_
    linear_combination R ^ 2 * u (R * Real.sin a) * Real.cos_sq' a
  -- the left side
  let f : ℝ → ℝ := fun a => U (R * Real.sin a)
  let s : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let g : ℝ → ℝ := fun y =>
    √(Real.exp (2 * y) * (Real.exp (-Real.exp (2 * y)) - 0) - L ^ 2)
  have hf : ∀ a ∈ s, HasDerivWithinAt f (u (R * Real.sin a) * (R * Real.cos a)) s a :=
    fun a _ => ((h.prof.hasDeriv _ (hm a)).comp a
      ((Real.hasDerivAt_sin a).const_mul R)).hasDerivWithinAt
  have hinj : InjOn f s := fun a ha b hb hab => by
    have h1 := (AngDist.strictMonoOn_U h.prof).injOn (hm a) (hm b) hab
    exact Real.injOn_sin (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
      (mul_left_cancel₀ hR0.ne' h1)
  have hzero : ∀ y, y ∉ f '' s → g y = 0 := by
    intro y hy
    refine Real.sqrt_eq_zero_of_nonpos ?_
    by_contra hcon
    refine hy ⟨Real.arcsin (Z y / R), ?_, ?_⟩ <;>
    have h1 : |Z y| < R := by
      refine abs_lt_of_sq_lt_sq ?_ hR0.le
      rw [h.Z_sq, hR2]
      rw [sub_zero] at hcon
      linarith
    all_goals
      have h2 : |Z y / R| < 1 := by rwa [abs_div, abs_of_pos hR0, div_lt_one hR0]
      have h3 := abs_lt.1 h2
    · exact ⟨Real.neg_pi_div_two_lt_arcsin.2 h3.1, Real.arcsin_lt_pi_div_two.2 h3.2⟩
    · simp only [f]
      rw [Real.sin_arcsin h3.1.le h3.2.le, mul_div_cancel₀ _ hR0.ne', h.prof.U_Z]
  have e2 : act 0 (L ^ 2) = (∫ y, g y) / Real.pi :=
    act_real le_rfl hl ((kmax_facts.2.1 _ hl.le).2 hl1)
  have e3 : ∫ y, g y = ∫ a in -(Real.pi / 2)..Real.pi / 2, R ^ 2 * (1 - Real.sin a ^ 2) *
      u (R * Real.sin a) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf hinj,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
    have hc : 0 < R * Real.cos a := mul_pos hR0 (Real.cos_pos_of_mem_Ioo ha)
    have hg : g (f a) = R * Real.cos a := by
      simp only [g, f]
      rw [sub_zero, tau_eq h (hm a), ← Real.sqrt_sq hc.le]
      congr 1
      rw [mul_pow, mul_pow, Real.cos_sq']
      linear_combination -hR2
    simp only [smul_eq_mul]
    rw [hg, abs_of_pos (mul_pos (h.prof.u_pos _ (hm a)) hc)]
    linear_combination R ^ 2 * u (R * Real.sin a) * Real.cos_sq' a
  rw [e1, e2, e3]
  have := Real.pi_pos.ne'
  field_simp

/-- `𝒜(L) = radAction L/(2π)`, that is `𝒜 = I + L turn/(2π)`. -/
theorem adens_eq (h : GaussProfile U u Z) {L : ℝ} (hL : L ∈ Ioo 0 La) :
    adens L = act 0 (L ^ 2) + L * turn La u L / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have h1 := hasDerivAt_act_zero ⟨hL.1, hL.2.trans lam_lt_one⟩
  have h2 : HasDerivAt (fun L => act 0 (L ^ 2)) (-turn La u L / (2 * Real.pi)) L := by
    refine ((radAction_deriv h.prof hL).div_const (2 * Real.pi)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hL.1 hL.2] with y hy
    rw [← act_eq_radial h hy]
    field_simp
  have h3 := h1.unique h2
  have := hL.1.ne'
  field_simp at h3 ⊢
  linarith

/-- `𝒜' > 0` on `(0,Λ)`. -/
theorem deriv_adens_pos (h : GaussProfile U u Z) {L : ℝ} (hL : L ∈ Ioo 0 La) :
    0 < deriv adens L := by
  have hpi := Real.pi_pos
  have hL1 : L ∈ Ioo (0 : ℝ) 1 := ⟨hL.1, hL.2.trans lam_lt_one⟩
  have h0 := hL.1.ne'
  have hA : HasDerivAt adens (deriv adens L) L :=
    ((contDiffOn_adens.differentiableOn one_ne_zero).differentiableAt
      (Ioo_mem_nhds hL1.1 hL1.2)).hasDerivAt
  have hT : HasDerivAt (turn La u) (2 * Real.pi * deriv adens L / L) L := by
    have h1 := (((hA.sub (hasDerivAt_act_zero hL1)).const_mul (2 * Real.pi)).div
      (hasDerivAt_id L) h0)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hL.1 hL.2] with y hy
      have := hy.1.ne'
      simp only [Pi.div_apply, Pi.sub_apply, id]
      rw [adens_eq h hy]
      field_simp
      ring
    · simp only [Pi.sub_apply, id]
      field_simp
      ring
  obtain ⟨c, hc, hg⟩ := turn_growth h hL
  have h2 : c ≤ 2 * Real.pi * deriv adens L / L := by
    have h3 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1
      (hT.hasDerivWithinAt (s := Ioi L))
    refine ge_of_tendsto h3 ?_
    filter_upwards [hg, self_mem_nhdsWithin] with y hy hy'
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy')]
    exact hy
  have h4 := hc.trans_le h2
  have h5 := mul_pos h4 hL.1
  rw [div_mul_cancel₀ _ h0] at h5
  exact pos_of_mul_pos_right h5 (by positivity)

/-- `I(0,L²) → (2π)^{-1/2} > 7/18` for `L → 0`. -/
theorem eventually_act_gt : ∀ᶠ L in 𝓝[>] (0 : ℝ), 7 / 18 < act 0 (L ^ 2) := by
  have hpi := Real.pi_pos
  let g : ℝ → ℝ := fun r => Real.exp (-(1 / 2) * r ^ 2)
  let F : ℝ → ℝ → ℝ := fun L y =>
    √(Real.exp (2 * y) * (Real.exp (-Real.exp (2 * y)) - 0) - L ^ 2)
  let G : ℝ → ℝ := fun y => Real.exp y • g (Real.exp y)
  have hG : ∀ y, F 0 y = G y := fun y => by
    have e : 0 ≤ G y := by simp only [G, g, smul_eq_mul]; positivity
    simp only [F]
    rw [← Real.sqrt_sq e]
    congr 1
    simp only [G, g, smul_eq_mul]
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    push_cast
    rw [sub_zero, zero_pow two_ne_zero, sub_zero]
    congr 2; ring
  have hgi : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  have hGi : Integrable G := (integrable_comp_exp g).2 hgi.integrableOn
  have h1 : Tendsto (fun L => ∫ y, F L y) (𝓝[>] 0) (𝓝 (∫ y, G y)) := by
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hGi ?_
    · exact Eventually.of_forall fun L => (by fun_prop : Continuous (F L)).aestronglyMeasurable
    · refine Eventually.of_forall fun L => Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hG]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg L]
    · refine Eventually.of_forall fun y => ?_
      rw [← hG]
      exact ((by fun_prop : Continuous fun L => F L y).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : ∫ y, G y = √(Real.pi / (1 / 2)) / 2 := by
    rw [integral_comp_exp g, integral_gaussian_Ioi]
  have h3 : 7 / 18 * Real.pi < ∫ y, G y := by
    rw [h2]
    have h4 : 7 / 9 * Real.pi < √(Real.pi / (1 / 2)) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith [Real.pi_lt_d2]
    linarith
  filter_upwards [h1.eventually (Ioi_mem_nhds h3), Ioo_mem_nhdsGT La_pos] with L hL hL'
  have hl : 0 < L ^ 2 := pow_pos hL'.1 2
  have hl1 : L ^ 2 < Real.exp (-1) := by
    rw [← lam_sq]; exact pow_lt_pow_left₀ hL'.2 hL'.1.le two_ne_zero
  rw [act_real le_rfl hl ((kmax_facts.2.1 _ hl.le).2 hl1), lt_div_iff₀ hpi]
  exact hL

/-- The value at the right end point: `𝒜(Λ) = Λ/√2`. -/
theorem adens_La (h : GaussProfile U u Z) : adens La = La / √2 := by
  have hpi := Real.pi_pos
  have h1 : Tendsto adens (𝓝[<] La) (𝓝 (adens La)) :=
    (contDiffOn_adens.continuousOn.continuousAt
      (Ioo_mem_nhds La_pos lam_lt_one)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun L => radAction La u L / (2 * Real.pi)) (𝓝[<] La)
      (𝓝 (radAction La u La / (2 * Real.pi))) :=
    ((Conv.continuousOn_radAction h.prof).continuousAt
      (Ioi_mem_nhds La_pos)).tendsto.div_const _ |>.mono_left nhdsWithin_le_nhds
  have h3 : adens =ᶠ[𝓝[<] La] fun L => radAction La u L / (2 * Real.pi) := by
    filter_upwards [Ioo_mem_nhdsLT La_pos] with L hL
    have h4 := act_eq_radial h hL
    rw [adens_eq h hL, eq_div_iff (by positivity)]
    field_simp
    linarith
  rw [tendsto_nhds_unique (h1.congr' h3) h2]
  have h5 : radAction La u La = 2 * Real.pi * (La * (La * u 0)) := by
    simp [radAction, rad]; ring
  rw [h5, mul_div_cancel_left₀ _ (by positivity), La_mul_u_zero h]
  ring

theorem strictMonoOn_adens (h : GaussProfile U u Z) : StrictMonoOn adens (Ioc 0 La) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (contDiffOn_adens.continuousOn.mono fun L hL => ⟨hL.1, hL.2.trans_lt lam_lt_one⟩)
    fun L hL => ?_
  rw [interior_Ioc] at hL
  exact deriv_adens_pos h hL

theorem adens_bounds (h : GaussProfile U u Z) {L : ℝ} (hL : L ∈ Ioc 0 La) :
    7 / 18 ≤ adens L ∧ adens L ≤ 43 / 100 := by
  have hpi := Real.pi_pos
  have hmono := strictMonoOn_adens h
  constructor
  · obtain ⟨l, h1, h2⟩ := (eventually_act_gt.and (Ioo_mem_nhdsGT hL.1)).exists
    have hl : l ∈ Ioo 0 La := ⟨h2.1, h2.2.trans_le hL.2⟩
    have h3 := hmono.monotoneOn ⟨h2.1, hl.2.le⟩ hL h2.2.le
    rw [adens_eq h hl] at h3
    have h4 : 0 ≤ l * turn La u l / (2 * Real.pi) := by
      have := Conv.turn_pos h.prof hl
      have := hl.1
      positivity
    linarith
  · refine (hmono.monotoneOn hL ⟨La_pos, le_rfl⟩ hL.2).trans ?_
    rw [adens_La h, div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt zero_le_two, lam_sq, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    refine le_trans ?_ Real.exp_one_gt_d9.le
    norm_num

end G9

open G9 Ex in
/-- R1.  **The angle function `𝒜 = adens` increases, and there is a closed orbit with `k = 3`**:
at `L₀` one has `3 𝒜(L₀) = 3 I(L₀) + 2 L₀`, so this orbit closes after `3` radial oscillations and
`2` turns.  By the bounds `7/18 ≤ 𝒜 ≤ 43/100` only the term `k = 3` is resonant at the frequency
`3 𝒜(L₀)` (`G10.gap_facts` in `Averages.lean`).  There are other closed orbits, for example with
`k = 5` and `3` turns, but they have other frequencies. -/
theorem resonance : StrictMonoOn adens (Ioc 0 (Real.exp (-(1 / 2)))) ∧
    (∀ L ∈ Ioc (0 : ℝ) (Real.exp (-(1 / 2))), 7 / 18 ≤ adens L ∧ adens L ≤ 43 / 100) ∧
    ∃ L₀ ∈ Ioo (0 : ℝ) (Real.exp (-(1 / 2))),
      3 * adens L₀ = 3 * act 0 (L₀ ^ 2) + 2 * L₀ ∧ 0 < deriv adens L₀ := by
  obtain ⟨U, u, Z, h⟩ := exists_gaussProfile
  have hpi := Real.pi_pos
  refine ⟨strictMonoOn_adens h, fun L hL => adens_bounds h hL, ?_⟩
  -- `turn = 4π/3` has a solution, because the limits are `π` and `√2 π`
  have h2 : 4 / 3 < √(2 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨a, ha, ha'⟩ := (((tendsto_turn_left h).eventually
    (Iio_mem_nhds (by linarith : Real.pi < 4 / 3 * Real.pi))).and (Ioo_mem_nhdsGT La_pos)).exists
  obtain ⟨b, hb, hb'⟩ := (((tendsto_turn_right h).eventually
    (Ioi_mem_nhds (mul_lt_mul_of_pos_right h2 hpi))).and (Ioo_mem_nhdsLT La_pos)).exists
  obtain ⟨L₀, hL₀, e⟩ := isPreconnected_Ioo.intermediate_value ha' hb'
    (continuousOn_turn h.prof) ⟨le_of_lt ha, le_of_lt hb⟩
  refine ⟨L₀, hL₀, ?_, deriv_adens_pos h hL₀⟩
  rw [adens_eq h hL₀, e]
  field_simp
  ring

end NextOrder.Fourth.Gauss
