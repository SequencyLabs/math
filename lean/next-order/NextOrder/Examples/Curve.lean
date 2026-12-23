module

public import NextOrder.Defs
public import NextOrder.Dynamics.Period

/-!
# Radial potentials: Hamilton's equations are solved explicitly

`W` is radial with the profile `|x|² W(x) = Lm² - ζ²`, `log |x| = U(ζ)`.  An orbit on the energy
surface with angular momentum `L` in `(0, Lm)` is a curve in the angle `α` of `ζ = R sin α`,
`R² = Lm² - L²`; no turning points and no improper integrals occur (EXAMPLES, X21).

* `hasDerivAt_curve`: the curve solves `y' = ½ e^{2U} u · X_H(y)`.
* `Orbit.exists_curve_eq`: every point of the energy surface with `0 < L < Lm` lies on such a curve.
* `Orbit.flow_curve`, `flow_eq_curve`: the flow moves along the curve, with an explicit time.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology
open Kinetic (Pos)
open scoped InnerProductSpace ContDiff

namespace NextOrder

namespace Ex

variable {d : ℕ} {W : Pos d → ℝ} {Lm : ℝ} {U u Z : ℝ → ℝ}

/-- The orbit with angular momentum `L`, parametrised by the angle `α` of `ζ = R sin α`.  With
`r = e^{U(ζ)}`, `φ(α) = ∫_{α₀}^α L u(R sin a) da`, `e' = cos φ e + sin φ f` and
`f' = -sin φ e + cos φ f` it is `(r e', r⁻¹(R cos α e' + L f'))`. -/
def curve (U u : ℝ → ℝ) (L R α₀ : ℝ) (e f : Pos d) (α : ℝ) : Phase d :=
  let r := Real.exp (U (R * Real.sin α))
  let φ := ∫ a in α₀..α, L * u (R * Real.sin a)
  let e' := Real.cos φ • e + Real.sin φ • f
  let f' := -Real.sin φ • e + Real.cos φ • f
  (r • e', r⁻¹ • ((R * Real.cos α) • e' + L • f'))

/-! The auxiliary lemmas are in the namespace `Orbit`. -/

namespace Orbit

/-- The conversion to the structure of the folder `Dynamics`. -/
theorem toDyn (h : IsPotential W) : Dyn.IsPotential W := ⟨h.smooth, h.pos, h.bdd⟩

/-! ### The profile -/

theorem strictMonoOn (h : RadialProfile W Lm U u Z) :
    StrictMonoOn U (Ioo (-Lm) Lm) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (h.hasDeriv x hx).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [interior_Ioo] at hx; rw [(h.hasDeriv x hx).deriv]; exact h.u_pos x hx

theorem Z_U (h : RadialProfile W Lm U u Z) {ζ : ℝ} (hζ : ζ ∈ Ioo (-Lm) Lm) :
    Z (U ζ) = ζ :=
  (strictMonoOn h).injOn (h.Z_mem _) hζ (h.U_Z _)

theorem continuous_Z (h : RadialProfile W Lm U u Z) : Continuous Z := by
  have hU := strictMonoOn h
  have hm : StrictMono Z := fun s t hst => by
    by_contra hcon
    have := hU.monotoneOn (h.Z_mem t) (h.Z_mem s) (not_lt.1 hcon)
    rw [h.U_Z, h.U_Z] at this; linarith
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hz := h.Z_mem t
  obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt hz.1 (sub_lt_self (Z t) hε))
  obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min hz.2 (lt_add_of_pos_right (Z t) hε))
  have ha : a ∈ Ioo (-Lm) Lm := ⟨(le_max_left _ _).trans_lt ha1, ha2.trans hz.2⟩
  have hb : b ∈ Ioo (-Lm) Lm := ⟨hz.1.trans hb1, hb2.trans_le (min_le_left _ _)⟩
  have h1 : U a < t := by simpa [h.U_Z] using hU ha hz ha2
  have h2 : t < U b := by simpa [h.U_Z] using hU hz hb hb1
  filter_upwards [Ioo_mem_nhds h1 h2] with s hs
  have h3 : a < Z s := by simpa [Z_U h ha] using hm hs.1
  have h4 : Z s < b := by simpa [Z_U h hb] using hm hs.2
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(le_max_right (-Lm) (Z t - ε)).trans_lt ha1]
  · linarith [hb2.trans_le (min_le_right Lm (Z t + ε))]

theorem hasDerivAt_Z (h : RadialProfile W Lm U u Z) (t : ℝ) :
    HasDerivAt Z (u (Z t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse (continuous_Z h).continuousAt
    (h.hasDeriv _ (h.Z_mem t)) (h.u_pos _ (h.Z_mem t)).ne' (Eventually.of_forall h.U_Z)

/-- The force of a radial potential in terms of the profile. -/
theorem gradient_eq (h : RadialProfile W Lm U u Z) {x : Pos d} (hx : x ≠ 0) :
    gradient W x = (-(2 * (Z (Real.log ‖x‖) * (u (Z (Real.log ‖x‖)))⁻¹ +
      (Lm ^ 2 - Z (Real.log ‖x‖) ^ 2)) / ‖x‖ ^ 4)) • x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  let G : ℝ → ℝ := fun s => (Lm ^ 2 - Z (Real.log s / 2) ^ 2) / s
  have hG : ∀ y : Pos d, y ≠ 0 → W y = G (‖y‖ ^ 2) := by
    intro y hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have := h.eq y hy
    simp only [G]
    rw [Real.log_pow]
    push_cast
    rw [mul_div_cancel_left₀ _ (two_ne_zero), eq_div_iff (by positivity), mul_comm, this]
  set ζ := Z (Real.log ‖x‖) with hζ
  have hl : Real.log (‖x‖ ^ 2) / 2 = Real.log ‖x‖ := by rw [Real.log_pow]; push_cast; ring
  have h1 : HasDerivAt G ((-(2 * ζ * ((u ζ)⁻¹ * ((‖x‖ ^ 2)⁻¹ / 2))) * ‖x‖ ^ 2 -
      (Lm ^ 2 - ζ ^ 2) * 1) / (‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    have hs : (‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have e1 : HasDerivAt (fun s => Z (Real.log s / 2)) ((u ζ)⁻¹ * ((‖x‖ ^ 2)⁻¹ / 2))
        (‖x‖ ^ 2) := by
      have := hasDerivAt_Z h (Real.log (‖x‖ ^ 2) / 2)
      rw [hl] at this
      rw [← hl] at this
      have e0 := this.comp (‖x‖ ^ 2) ((Real.hasDerivAt_log hs).div_const 2)
      rw [hl] at e0
      exact e0
    have e2 := ((e1.pow 2).const_sub (Lm ^ 2)).div (hasDerivAt_id (‖x‖ ^ 2)) hs
    refine e2.congr_deriv ?_
    simp only [id, hl, ← hζ, Pi.pow_apply]
    push_cast
    ring
  have h2 : HasFDerivAt (fun y : Pos d => ‖y‖ ^ 2) (2 • (innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h3 := h1.comp_hasFDerivAt x h2
  have h4 : W =ᶠ[𝓝 x] fun y => G (‖y‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hG y hy
  have h5 : HasGradientAt W
      ((-(2 * (ζ * (u ζ)⁻¹ + (Lm ^ 2 - ζ ^ 2)) / ‖x‖ ^ 4)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h3.congr_of_eventuallyEq h4).congr_fderiv ?_
    ext y
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_left]
    change ((-(2 * ζ * ((u ζ)⁻¹ * ((‖x‖ ^ 2)⁻¹ / 2))) * ‖x‖ ^ 2 - (Lm ^ 2 - ζ ^ 2) * 1) /
      (‖x‖ ^ 2) ^ 2) * (2 • ⟪x, y⟫_ℝ) = _
    simp only [conj_trivial, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  exact h5.gradient

/-! ### `R = (Lm² - L²)^{1/2}` -/

theorem rad_sq {L : ℝ} (hL : L ∈ Ioo 0 Lm) : rad Lm L ^ 2 = Lm ^ 2 - L ^ 2 := by
  rw [rad, Real.sq_sqrt]; nlinarith [hL.1, hL.2]

theorem rad_pos {L : ℝ} (hL : L ∈ Ioo 0 Lm) : 0 < rad Lm L :=
  Real.sqrt_pos.2 (by nlinarith [hL.1, hL.2])

theorem rad_lt {L : ℝ} (hL : L ∈ Ioo 0 Lm) : rad Lm L < Lm := by
  nlinarith [rad_sq hL, rad_pos hL, hL.1, hL.1.trans hL.2]

/-- `R sin a` stays in the domain of the profile. -/
theorem mul_sin_mem {R : ℝ} (h0 : 0 ≤ R) (hR : R < Lm) (a : ℝ) :
    R * Real.sin a ∈ Ioo (-Lm) Lm := by
  have := Real.sin_le_one a; have := Real.neg_one_le_sin a
  constructor <;> nlinarith

theorem U_cont (h : RadialProfile W Lm U u Z) : ContinuousOn U (Ioo (-Lm) Lm) :=
  fun ζ hζ => (h.hasDeriv ζ hζ).continuousAt.continuousWithinAt

theorem continuous_u_sin (h : RadialProfile W Lm U u Z) {R : ℝ} (h0 : 0 ≤ R)
    (hR : R < Lm) : Continuous fun a => u (R * Real.sin a) :=
  h.u_cont.comp_continuous (by fun_prop) (mul_sin_mem h0 hR)

theorem continuous_U_sin (h : RadialProfile W Lm U u Z) {R : ℝ} (h0 : 0 ≤ R)
    (hR : R < Lm) : Continuous fun a => U (R * Real.sin a) :=
  (U_cont h).comp_continuous (by fun_prop) (mul_sin_mem h0 hR)

/-- The integrand of the time is continuous. -/
theorem continuous_speed (h : RadialProfile W Lm U u Z) {R : ℝ} (h0 : 0 ≤ R)
    (hR : R < Lm) :
    Continuous fun a => 1 / 2 * Real.exp (2 * U (R * Real.sin a)) * u (R * Real.sin a) := by
  have h1 := continuous_u_sin h h0 hR
  have h2 := continuous_U_sin h h0 hR
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h2))).mul h1

/-! ### The curve -/

section frame

variable {e f : Pos d}

theorem norm_rot (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (φ : ℝ) :
    ‖Real.cos φ • e + Real.sin φ • f‖ = 1 := by
  have : ‖Real.cos φ • e + Real.sin φ • f‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, he, hf, hef,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp
  nlinarith [norm_nonneg (Real.cos φ • e + Real.sin φ • f)]

theorem norm_rot' (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (φ : ℝ) :
    ‖-Real.sin φ • e + Real.cos φ • f‖ = 1 := by
  have := norm_rot he hf hef (φ + Real.pi / 2)
  rwa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this

theorem inner_rot (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (φ : ℝ) :
    ⟪Real.cos φ • e + Real.sin φ • f, -Real.sin φ • e + Real.cos φ • f⟫_ℝ = 0 := by
  have hfe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm, hef]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hef, hfe,
    real_inner_self_eq_norm_sq, he, hf, conj_trivial]
  ring

theorem curve_self (U u : ℝ → ℝ) (L R α₀ : ℝ) (e f : Pos d) :
    curve U u L R α₀ e f α₀ = (Real.exp (U (R * Real.sin α₀)) • e,
      (Real.exp (U (R * Real.sin α₀)))⁻¹ • ((R * Real.cos α₀) • e + L • f)) := by
  simp [curve]

/-- `|x| = e^{U(R sin α)}` along the curve. -/
theorem norm_curve_fst (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (L R α₀ α : ℝ) :
    ‖(curve U u L R α₀ e f α).1‖ = Real.exp (U (R * Real.sin α)) := by
  simp only [curve]
  rw [norm_smul, norm_rot he hf hef, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- `x·p = R cos α` along the curve. -/
theorem inner_curve (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (L R α₀ α : ℝ) :
    ⟪(curve U u L R α₀ e f α).1, (curve U u L R α₀ e f α).2⟫_ℝ = R * Real.cos α := by
  simp only [curve]
  rw [inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_rot he hf hef, real_inner_self_eq_norm_sq, norm_rot he hf hef, conj_trivial]
  have := Real.exp_pos (U (R * Real.sin α))
  field_simp
  ring

/-- `|x|²|p|² = R² cos²α + L²` along the curve. -/
theorem norm_curve_snd (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (L R α₀ α : ℝ) :
    ‖(curve U u L R α₀ e f α).2‖ ^ 2 =
      (Real.exp (U (R * Real.sin α)))⁻¹ ^ 2 * ((R * Real.cos α) ^ 2 + L ^ 2) := by
  simp only [curve]
  rw [norm_smul, mul_pow, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, inner_rot he hf hef, norm_rot he hf hef, norm_rot' he hf hef,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- The angular momentum of the curve is `L`. -/
theorem angMom_curve (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) {L : ℝ} (hL : 0 ≤ L)
    (R α₀ α : ℝ) : angMom (curve U u L R α₀ e f α) = L := by
  rw [angMom, norm_curve_fst he hf hef, inner_curve he hf hef, norm_curve_snd he hf hef]
  have := Real.exp_pos (U (R * Real.sin α))
  rw [show Real.exp (U (R * Real.sin α)) ^ 2 *
    ((Real.exp (U (R * Real.sin α)))⁻¹ ^ 2 * ((R * Real.cos α) ^ 2 + L ^ 2)) -
      (R * Real.cos α) ^ 2 = L ^ 2 by field_simp; ring, Real.sqrt_sq hL]

/-- The curve lies on the energy surface. -/
theorem curve_mem_shell (h : RadialProfile W Lm U u Z) {L : ℝ} (hL : L ∈ Ioo 0 Lm)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (α₀ α : ℝ) :
    curve U u L (rad Lm L) α₀ e f α ∈ shell W := by
  have h0 := norm_curve_fst (U := U) (u := u) he hf hef L (rad Lm L) α₀ α
  have hr := Real.exp_pos (U (rad Lm L * Real.sin α))
  have hx : (curve U u L (rad Lm L) α₀ e f α).1 ≠ 0 := by
    rw [← norm_pos_iff, h0]; exact hr
  have h1 := h.eq _ hx
  rw [h0, Real.log_exp, Z_U h (mul_sin_mem (rad_pos hL).le (rad_lt hL) α)] at h1
  rw [shell, mem_ofPred_eq, norm_curve_snd he hf hef]
  have h2 : (rad Lm L * Real.cos α) ^ 2 + L ^ 2 = Lm ^ 2 - (rad Lm L * Real.sin α) ^ 2 := by
    linear_combination rad Lm L ^ 2 * Real.sin_sq_add_cos_sq α + rad_sq hL
  rw [h2, ← h1]
  field_simp

/-- The value of the potential along the curve. -/
theorem potential_curve (h : RadialProfile W Lm U u Z) {L : ℝ} (hL : L ∈ Ioo 0 Lm)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (α₀ α : ℝ) :
    Real.exp (2 * U (rad Lm L * Real.sin α)) * W (curve U u L (rad Lm L) α₀ e f α).1 =
      Lm ^ 2 - (rad Lm L * Real.sin α) ^ 2 := by
  have h0 := norm_curve_fst (U := U) (u := u) he hf hef L (rad Lm L) α₀ α
  have hx : (curve U u L (rad Lm L) α₀ e f α).1 ≠ 0 := by
    rw [← norm_pos_iff, h0]; exact Real.exp_pos _
  have h1 := h.eq _ hx
  rw [h0, Real.log_exp, Z_U h (mul_sin_mem (rad_pos hL).le (rad_lt hL) α)] at h1
  rw [← h1, ← Real.exp_natCast_mul]
  norm_num

/-- **X21.**  The curve solves Hamilton's equations up to the change of time
`dt = ½ e^{2U} u dα`. -/
theorem _root_.NextOrder.Ex.hasDerivAt_curve (h : RadialProfile W Lm U u Z) {L : ℝ}
    (hL : L ∈ Ioo 0 Lm)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (α₀ α : ℝ) :
    HasDerivAt (curve U u L (rad Lm L) α₀ e f)
      ((1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin α)) * u (rad Lm L * Real.sin α)) •
        hamField W (curve U u L (rad Lm L) α₀ e f α)) α := by
  have hR2 := rad_sq hL
  have hmem := mul_sin_mem (rad_pos hL).le (rad_lt hL)
  have hc : Continuous fun a => L * u (rad Lm L * Real.sin a) :=
    continuous_const.mul (continuous_u_sin h (rad_pos hL).le (rad_lt hL))
  have hee := norm_rot he hf hef
  set R := rad Lm L with hR
  set ζ := R * Real.sin α with hζ
  set r := Real.exp (U ζ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  set φ := ∫ a in α₀..α, L * u (R * Real.sin a) with hφ
  have dφ : HasDerivAt (fun α => ∫ a in α₀..α, L * u (R * Real.sin a)) (L * u ζ) α :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have dr : HasDerivAt (fun α => Real.exp (U (R * Real.sin α)))
      (r * (u ζ * (R * Real.cos α))) α :=
    ((h.hasDeriv ζ (hmem α)).comp α ((Real.hasDerivAt_sin α).const_mul R)).exp
  have de : HasDerivAt (fun α => Real.cos (∫ a in α₀..α, L * u (R * Real.sin a)) • e +
      Real.sin (∫ a in α₀..α, L * u (R * Real.sin a)) • f)
      ((-Real.sin φ * (L * u ζ)) • e + (Real.cos φ * (L * u ζ)) • f) α :=
    (dφ.cos.smul_const e).add (dφ.sin.smul_const f)
  have df : HasDerivAt (fun α => -Real.sin (∫ a in α₀..α, L * u (R * Real.sin a)) • e +
      Real.cos (∫ a in α₀..α, L * u (R * Real.sin a)) • f)
      ((-(Real.cos φ * (L * u ζ))) • e + (-Real.sin φ * (L * u ζ)) • f) α :=
    (dφ.sin.neg.smul_const e).add (dφ.cos.smul_const f)
  have d1 := dr.smul de
  have d2 := (dr.inv hr0.ne').smul
    ((((Real.hasDerivAt_cos α).const_mul R).smul de).add (df.const_smul L))
  have hnorm : ‖r • (Real.cos φ • e + Real.sin φ • f)‖ = r := by
    rw [norm_smul, hee, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  have hx0 : r • (Real.cos φ • e + Real.sin φ • f) ≠ 0 := by
    rw [← norm_pos_iff, hnorm]; exact hr0
  have hgrad := gradient_eq h hx0
  rw [hnorm, hr, Real.log_exp, Z_U h (hmem α), ← hζ] at hgrad
  have hu := h.u_pos ζ (hmem α)
  have hexp : Real.exp (2 * U ζ) = r ^ 2 := by
    rw [hr, ← Real.exp_natCast_mul]; push_cast; ring_nf
  have hsc : R ^ 2 * Real.cos α ^ 2 = Lm ^ 2 - L ^ 2 - ζ ^ 2 := by
    have := Real.sin_sq_add_cos_sq α
    rw [hζ, mul_pow, ← hR2]; nlinarith
  refine (d1.prodMk d2).congr_deriv ?_
  ext1
  · change r • ((-Real.sin φ * (L * u ζ)) • e + (Real.cos φ * (L * u ζ)) • f) +
      (r * (u ζ * (R * Real.cos α))) • (Real.cos φ • e + Real.sin φ • f) =
      (1 / 2 * Real.exp (2 * U ζ) * u ζ) • ((2 : ℝ) • (r⁻¹ • ((R * Real.cos α) •
        (Real.cos φ • e + Real.sin φ • f) + L • (-Real.sin φ • e + Real.cos φ • f))))
    rw [hexp]
    match_scalars <;> field_simp <;> ring
  · change r⁻¹ • ((R * Real.cos α) •
            ((-Real.sin φ * (L * u ζ)) • e + (Real.cos φ * (L * u ζ)) • f) +
          (R * -Real.sin α) • (Real.cos φ • e + Real.sin φ • f) +
          L • ((-(Real.cos φ * (L * u ζ))) • e + (-Real.sin φ * (L * u ζ)) • f)) +
        (-(r * (u ζ * (R * Real.cos α))) / r ^ 2) •
          ((R * Real.cos α) • (Real.cos φ • e + Real.sin φ • f) +
            L • (-Real.sin φ • e + Real.cos φ • f)) =
      (1 / 2 * Real.exp (2 * U ζ) * u ζ) •
        gradient W (r • (Real.cos φ • e + Real.sin φ • f))
    rw [hr, hgrad, ← hr, hexp, show R * -Real.sin α = -ζ by rw [hζ]; ring]
    clear_value r φ ζ
    match_scalars
    · field_simp
      linear_combination (-(Real.cos φ) * u ζ) * hsc
    · field_simp
      linear_combination (-(Real.sin φ) * u ζ) * hsc

/-- The flow moves along the curve; the time from `α₀` to `α` is `∫ ½ e^{2U} u`. -/
theorem flow_curve (hW : IsPotential W) (h : RadialProfile W Lm U u Z) {L : ℝ}
    (hL : L ∈ Ioo 0 Lm) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (α₀ α : ℝ) :
    flow W (∫ a in α₀..α, 1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin a)) *
      u (rad Lm L * Real.sin a)) (curve U u L (rad Lm L) α₀ e f α₀) =
        curve U u L (rad Lm L) α₀ e f α := by
  have hF := (toDyn hW).isGlobalFlow
  have hv : ContDiff ℝ 1 (hamField W) := (toDyn hW).contDiff_field_one
  have hs := continuous_speed h (rad_pos hL).le (rad_lt hL)
  set g : ℝ → ℝ := fun a => 1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin a)) *
    u (rad Lm L * Real.sin a) with hg
  set T : ℝ → ℝ := fun α => ∫ a in α₀..α, g a with hT
  set c := curve U u L (rad Lm L) α₀ e f with hc
  have dT (α : ℝ) : HasDerivAt T (g α) α :=
    intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable _ _)
      hs.stronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt
  have dc (α : ℝ) : HasDerivAt c (g α • hamField W (c α)) α :=
    hasDerivAt_curve h hL he hf hef α₀ α
  -- `α ↦ Φ^{-T(α)}(c(α))` is constant
  have hj : Differentiable ℝ fun q : ℝ × Phase d => flow W q.1 q.2 :=
    (Dyn.contDiff_flow hF hv).differentiable one_ne_zero
  have hG (α : ℝ) : HasDerivAt (fun α => flow W (-T α) (c α)) 0 α := by
    have h1 := (hj (-T α, c α)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt α ((dT α).neg.prodMk (dc α))
    refine h2.congr_deriv ?_
    have h3 : fderiv ℝ (fun q : ℝ × Phase d => flow W q.1 q.2) (-T α, c α) (1, 0) =
        hamField W (flow W (-T α) (c α)) := by
      have h4 : HasDerivAt (fun s : ℝ => (s, c α)) ((1 : ℝ), (0 : Phase d)) (-T α) :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      exact (h1.comp_hasDerivAt (-T α) h4).unique (hF.hasDerivAt (-T α) (c α))
    have h5 : fderiv ℝ (fun q : ℝ × Phase d => flow W q.1 q.2) (-T α, c α)
        (0, hamField W (c α)) = hamField W (flow W (-T α) (c α)) := by
      have h6 : HasFDerivAt (fun z : Phase d => (-T α, z))
          (ContinuousLinearMap.inr ℝ ℝ (Phase d)) (c α) :=
        hasFDerivAt_prodMk_right (-T α) (c α)
      have h7 := (h1.comp (c α) h6).fderiv
      have h8 : fderiv ℝ (flow W (-T α)) (c α) (hamField W (c α)) =
        hamField W (flow W (-T α) (c α)) := Dyn.fderiv_flow_field hF hv (-T α) (c α)
      rw [← h8]
      exact (congrArg (fun A : Phase d →L[ℝ] Phase d => A (hamField W (c α))) h7).symm
    have h9 : (-g α, g α • hamField W (c α)) =
        (-g α) • ((1 : ℝ), (0 : Phase d)) + g α • ((0 : ℝ), hamField W (c α)) := by
      ext <;> simp
    rw [h9, map_add, map_smul, map_smul, h3, h5, neg_smul, neg_add_cancel]
  have h1 := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt)
    (fun s => (hG s).deriv) α α₀
  have h2 : T α₀ = 0 := intervalIntegral.integral_same
  simp only [h2, neg_zero, hF.zero] at h1
  rw [← h1]
  change flow W (T α) (flow W (-T α) (c α)) = c α
  rw [← hF.add, add_neg_cancel, hF.zero]

/-- Every point of the energy surface with `0 < L < Lm` lies on a curve. -/
theorem exists_curve_eq (h : RadialProfile W Lm U u Z) {z : Phase d} (hz : z ∈ shell W)
    (hL : angMom z ∈ Ioo 0 Lm) : ∃ (α₀ : ℝ) (e f : Pos d), ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℝ = 0 ∧
      curve U u (angMom z) (rad Lm (angMom z)) α₀ e f α₀ = z := by
  obtain ⟨x, p⟩ := z
  have hL2 : angMom (x, p) ^ 2 = ‖x‖ ^ 2 * ‖p‖ ^ 2 - ⟪x, p⟫_ℝ ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.1 hL.1).le
  have hR2 := rad_sq hL
  have hR0 := rad_pos hL
  set L := angMom (x, p) with hLdef
  set R := rad Lm L with hR
  have hL0 : 0 < L := hL.1
  have hx : x ≠ 0 := by
    rintro rfl
    rw [norm_zero, inner_zero_left] at hL2
    nlinarith
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set r := ‖x‖ with hrdef
  set s := ⟪x, p⟫_ℝ with hs
  have hW : r ^ 2 * ‖p‖ ^ 2 = Lm ^ 2 - Z (Real.log r) ^ 2 := by
    rw [show ‖p‖ ^ 2 = W x from hz, h.eq x hx]
  set ζ := Z (Real.log r) with hζ
  have hsum : s ^ 2 + ζ ^ 2 = R ^ 2 := by linarith
  have hw : ‖(⟨s, ζ⟩ : ℂ)‖ = R := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hsum, Real.sqrt_sq hR0.le]
  have hcos := Complex.norm_mul_cos_arg ⟨s, ζ⟩
  have hsin := Complex.norm_mul_sin_arg ⟨s, ζ⟩
  rw [hw] at hcos hsin
  simp only at hcos hsin
  have hee : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxx : ⟪x, x⟫_ℝ = r ^ 2 := real_inner_self_eq_norm_sq x
  refine ⟨Complex.arg ⟨s, ζ⟩, r⁻¹ • x, L⁻¹ • (r • p - (s / r) • x), hee, ?_, ?_, ?_⟩
  · have h1 : ‖r • p - (s / r) • x‖ ^ 2 = L ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        real_inner_comm, ← hs, hL2, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
        sq_abs, conj_trivial, ← hrdef]
      field_simp
      ring
    have h2 : ‖r • p - (s / r) • x‖ = L := by
      rw [← abs_of_nonneg (norm_nonneg (r • p - (s / r) • x)), ← abs_of_pos hL0]
      exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h1
    rw [norm_smul, h2, norm_inv, Real.norm_eq_abs, abs_of_pos hL0, inv_mul_cancel₀ hL0.ne']
  · rw [inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
      hxx, ← hs]
    field_simp
    simp
  · rw [curve_self, hsin, hcos, h.U_Z, Real.exp_log hr]
    ext1
    · simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · simp only
      match_scalars <;> field_simp
      ring

/-- **X21.**  The flow through a point of the energy surface with `0 < L < Lm`. -/
theorem _root_.NextOrder.Ex.flow_eq_curve (hW : IsPotential W)
    (h : RadialProfile W Lm U u Z) {z : Phase d} (hz : z ∈ shell W) (hL : angMom z ∈ Ioo 0 Lm) :
    ∃ (α₀ : ℝ) (e f : Pos d), ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℝ = 0 ∧
      ∀ α, flow W (∫ a in α₀..α, 1 / 2 * Real.exp (2 * U (rad Lm (angMom z) * Real.sin a)) *
        u (rad Lm (angMom z) * Real.sin a)) z =
          curve U u (angMom z) (rad Lm (angMom z)) α₀ e f α := by
  obtain ⟨α₀, e, f, he, hf, hef, h1⟩ := exists_curve_eq h hz hL
  refine ⟨α₀, e, f, he, hf, hef, fun α => ?_⟩
  have := flow_curve hW h hL he hf hef α₀ α
  rwa [h1] at this

end frame

end Orbit

end Ex

end NextOrder
