module

public import NextOrder.Fourth.Gauss.ToolsPath
public import NextOrder.Fourth.Stub.G2

/-!
# The exact and the approximate solution along a path

Nodes Q2a (application), Q2b and Q2d of Theorem G; `notes/plan4/REPAIRS.md`, Section 2.

The equation is `4ħ²(τφ'' + (m+1)φ') = (κ - e^{-τ})φ`.  The approximate solution is
`τ^{-m/2} p^{-1/4} e^Z` with `dZ = -√p dτ/(2ħτ)`, its residual is exactly `ħ² Q`,
`Q = (l'² - 4l'')/16`, `l = log p`, `' = 2τ d/dτ`.  The quotient `ω` of the two solutions and
`ζ = -ω'/√p` satisfy a system to which `wkb_pair_corners` applies (`compare`).  From it follows the
change of the argument of the exact solution (`phase`).  The last parts contain the
parametrisation of the path `C_X` and the bound of the error integrals (`err_bound`):
`∫ ħ|Q|/|√p| |dy| ≤ C s⁻¹ (log s)³ (κ+λ)^{-1/2}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Complex

namespace NextOrder.Fourth.Gauss.G1

/-- `(2τ∂_τ)² p`. -/
noncomputable def ddp (κ : ℝ) (τ : ℂ) : ℂ := 4 * τ * (κ - cexp (-τ) * (τ ^ 2 - 3 * τ + 1))

/-- The residual `Q = (l'² - 4 l'')/16`, `l = log p`, of the approximate solution. -/
noncomputable def qq (κ lam : ℝ) (τ : ℂ) : ℂ :=
  (5 * (dpp κ τ / pp κ lam τ) ^ 2 - 4 * (ddp κ τ / pp κ lam τ)) / 16

/-- The points near which the root and the logarithm are analytic. -/
def Good (κ lam : ℝ) (τ : ℂ) : Prop :=
  pp κ lam τ / τ ^ 2 ∈ slitPlane ∧ -I * τ ∈ slitPlane

theorem Good.ne {κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) : τ ≠ 0 := by
  rintro rfl
  exact slitPlane_ne_zero h.2 (mul_zero _)

theorem Good.pp_ne {κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) : pp κ lam τ ≠ 0 := by
  intro h0
  exact slitPlane_ne_zero h.1 (by rw [h0, zero_div])

theorem rp_sq' (κ lam : ℝ) {τ : ℂ} (hτ : τ ≠ 0) : rp κ lam τ ^ 2 = pp κ lam τ := by
  have h : ((pp κ lam τ / τ ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = pp κ lam τ / τ ^ 2 := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [rp, mul_pow, h]; field_simp

theorem Good.rp_ne {κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) : rp κ lam τ ≠ 0 := by
  intro h0
  have := rp_sq' κ lam h.ne
  rw [h0] at this
  exact h.pp_ne (by rw [← this]; norm_num)

theorem hasDerivAt_pp (κ lam : ℝ) (τ : ℂ) :
    HasDerivAt (pp κ lam) (κ - cexp (-τ) * (1 - τ)) τ := by
  have h1 := ((hasDerivAt_id τ).const_mul (κ : ℂ)).const_add (lam : ℂ)
  have h2 := (hasDerivAt_id τ).mul (hasDerivAt_neg τ).cexp
  exact (h1.sub h2).congr_deriv (by simp only [id]; ring)

theorem hasDerivAt_dpp (κ : ℝ) (τ : ℂ) :
    HasDerivAt (dpp κ) (2 * (κ - cexp (-τ) * (τ ^ 2 - 3 * τ + 1))) τ := by
  have h1 := ((hasDerivAt_neg τ).cexp.mul ((hasDerivAt_id τ).const_sub 1)).const_sub (κ : ℂ)
  have h2 := ((hasDerivAt_id τ).const_mul (2 : ℂ)).mul h1
  exact h2.congr_deriv (by simp only [id, Pi.mul_apply]; ring)

theorem hasDerivAt_pp' (κ lam : ℝ) {τ : ℂ} (hτ : τ ≠ 0) :
    HasDerivAt (pp κ lam) (dpp κ τ / (2 * τ)) τ :=
  (hasDerivAt_pp κ lam τ).congr_deriv (by rw [dpp]; field_simp)

theorem hasDerivAt_dpp' (κ : ℝ) {τ : ℂ} (hτ : τ ≠ 0) :
    HasDerivAt (dpp κ) (ddp κ τ / (2 * τ)) τ :=
  (hasDerivAt_dpp κ τ).congr_deriv (by rw [ddp]; field_simp; ring)

theorem hasDerivAt_quot (κ lam : ℝ) {τ : ℂ} (hτ : τ ≠ 0) :
    HasDerivAt (fun τ => pp κ lam τ / τ ^ 2)
      (dpp κ τ / (2 * τ ^ 3) - 2 * pp κ lam τ / τ ^ 3) τ := by
  refine ((hasDerivAt_pp κ lam τ).div (hasDerivAt_pow 2 τ) (pow_ne_zero 2 hτ)).congr_deriv ?_
  rw [dpp]; push_cast; field_simp

theorem hasDerivAt_rp {κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) :
    HasDerivAt (rp κ lam) (dpp κ τ / (4 * τ * rp κ lam τ)) τ := by
  have hτ := h.ne
  have h1 := (hasDerivAt_id τ).mul ((hasDerivAt_quot κ lam hτ).cpow_const (c := 1 / 2) h.1)
  refine h1.congr_deriv ?_
  have hR : ((pp κ lam τ / τ ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = pp κ lam τ / τ ^ 2 := by
    rw [← Complex.cpow_nat_mul]; norm_num
  have hq := slitPlane_ne_zero h.1
  rw [Complex.cpow_sub _ _ hq, Complex.cpow_one, rp]
  simp only [id]
  generalize (pp κ lam τ / τ ^ 2) ^ (1 / 2 : ℂ) = R at *
  have hR0 : R ≠ 0 := by rintro rfl; exact hq (by rw [← hR]; norm_num)
  have hp : pp κ lam τ = τ ^ 2 * R ^ 2 := by rw [hR]; field_simp
  rw [hp]
  field_simp
  ring

/-- The exponent without `Z`: `((m+1)/2) log τ + (1/4) log(p/τ²)`. -/
noncomputable def ex (m κ lam : ℝ) (τ : ℂ) : ℂ :=
  (m + 1) / 2 * (log (-I * τ) + Real.pi / 2 * I) + log (pp κ lam τ / τ ^ 2) / 4

theorem hasDerivAt_ex (m : ℝ) {κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) :
    HasDerivAt (ex m κ lam) ((m + dpp κ τ / pp κ lam τ / 4) / (2 * τ)) τ := by
  have hτ := h.ne
  have hp := h.pp_ne
  have h1 := ((hasDerivAt_id τ).const_mul (-I)).clog h.2
  have h2 := (hasDerivAt_quot κ lam hτ).clog h.1
  refine (((h1.add_const (Real.pi / 2 * I)).const_mul ((m + 1) / 2 : ℂ)).add
    (h2.div_const 4)).congr_deriv ?_
  simp only [id]
  have := I_ne_zero
  field_simp
  ring

/-- `ω = v/v₀` without the factor `e^{-Z}`. -/
noncomputable def om (m κ lam : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ := f τ * cexp (ex m κ lam τ)

/-- `ζ = Dω/A`, `A = -√p`, without the factor `e^{-Z}`. -/
noncomputable def ze (m ħ κ lam : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -((2 * τ * deriv f τ + (m + dpp κ τ / pp κ lam τ / 4 + rp κ lam τ / ħ) * f τ) *
    cexp (ex m κ lam τ)) / rp κ lam τ

section Along

variable {m ħ κ lam : ℝ} {f : ℂ → ℂ} {γ Z : ℝ → ℂ} {γ' : ℂ} {t : ℝ}

theorem hasDerivAt_om (hħ : ħ ≠ 0) (hf : Differentiable ℂ f) (hγ : HasDerivAt γ γ' t)
    (hZ : HasDerivAt Z (-(γ' * rp κ lam (γ t) / (2 * ħ * γ t))) t) (h : Good κ lam (γ t)) :
    HasDerivAt (fun t => om m κ lam f (γ t) * cexp (-Z t))
      (γ' / (2 * γ t) * -rp κ lam (γ t) * (ze m ħ κ lam f (γ t) * cexp (-Z t))) t := by
  have hτ := h.ne
  have hr := h.rp_ne
  have hp := h.pp_ne
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 := ((hf (γ t)).hasDerivAt.comp_of_eq t hγ rfl)
  have h2 := ((hasDerivAt_ex m h).comp_of_eq t hγ rfl).cexp
  refine ((h1.mul h2).mul hZ.neg.cexp).congr_deriv ?_
  simp only [ze, Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
  field_simp
  ring

theorem hasDerivAt_ze (hħ : ħ ≠ 0) (hlam : lam = (m * ħ) ^ 2) (hf : Differentiable ℂ f)
    (hf2 : Differentiable ℂ (deriv f))
    (hode : ∀ τ, 4 * (ħ : ℂ) ^ 2 * (τ * deriv (deriv f) τ + (m + 1) * deriv f τ) =
      (κ - cexp (-τ)) * f τ) (hγ : HasDerivAt γ γ' t)
    (hZ : HasDerivAt Z (-(γ' * rp κ lam (γ t) / (2 * ħ * γ t))) t) (h : Good κ lam (γ t)) :
    HasDerivAt (fun t => ze m ħ κ lam f (γ t) * cexp (-Z t))
      (-(2 * -rp κ lam (γ t) / ħ) * (γ' / (2 * γ t)) * (ze m ħ κ lam f (γ t) * cexp (-Z t)) -
        γ' / (2 * γ t) * ((ħ : ℂ) ^ 2 * qq κ lam (γ t)) / ((ħ : ℂ) ^ 2 * -rp κ lam (γ t)) *
          (om m κ lam f (γ t) * cexp (-Z t))) t := by
  have hτ := h.ne
  have hr := h.rp_ne
  have hp := h.pp_ne
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 := ((hf (γ t)).hasDerivAt.comp_of_eq t hγ rfl)
  have h1' := ((hf2 (γ t)).hasDerivAt.comp_of_eq t hγ rfl)
  have h2 := ((hasDerivAt_ex m h).comp_of_eq t hγ rfl).cexp
  have h3 := (((hasDerivAt_dpp' κ hτ).div (hasDerivAt_pp' κ lam hτ) hp).comp_of_eq t hγ rfl)
  have h4 := ((hasDerivAt_rp h).comp_of_eq t hγ rfl)
  have h5 := (((((hγ.const_mul 2).mul h1').add
    ((((h3.div_const 4).const_add (m : ℂ)).add (h4.div_const (ħ : ℂ))).mul h1)).mul
      h2).neg.div h4 hr).mul hZ.neg.cexp
  refine h5.congr_deriv ?_
  have hrp := rp_sq' κ lam hτ
  have hode' : deriv (deriv f) (γ t) = ((rp κ lam (γ t) ^ 2 - (m * ħ) ^ 2) * f (γ t) /
      (4 * (ħ : ℂ) ^ 2 * γ t) - (m + 1) * deriv f (γ t)) / γ t := by
    have := hode (γ t)
    have h6 : (κ - cexp (-γ t)) = (rp κ lam (γ t) ^ 2 - (m * ħ) ^ 2) / γ t := by
      rw [hrp, pp, hlam]; push_cast; field_simp; ring
    rw [h6] at this
    field_simp
    field_simp at this
    linear_combination this
  simp only [ze, om, Function.comp_apply, qq, hode', Pi.div_apply, Pi.mul_apply, Pi.neg_apply,
    Pi.add_apply]
  rw [← hrp]
  generalize rp κ lam (γ t) = r at *
  generalize ddp κ (γ t) = d2 at *
  generalize dpp κ (γ t) = d1 at *
  generalize γ t = τ at *
  field_simp
  ring

end Along

theorem continuousAt_om {m κ lam : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) {τ : ℂ}
    (h : Good κ lam τ) : ContinuousAt (om m κ lam f) τ :=
  hf.continuous.continuousAt.mul (hasDerivAt_ex m h).continuousAt.cexp

theorem continuousAt_ze {m ħ κ lam : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf2 : Differentiable ℂ (deriv f)) {τ : ℂ} (h : Good κ lam τ) :
    ContinuousAt (ze m ħ κ lam f) τ := by
  have h1 := (hasDerivAt_ex m h).continuousAt.cexp
  have h2 := (hasDerivAt_rp h).continuousAt
  have h3 := (hasDerivAt_dpp κ τ).continuousAt.div₀ (hasDerivAt_pp κ lam τ).continuousAt h.pp_ne
  have h4 := hf.continuous.continuousAt (x := τ)
  have h5 := hf2.continuous.continuousAt (x := τ)
  exact ((((continuousAt_const.mul continuousAt_id).mul h5).add
    (((continuousAt_const.add (h3.div_const 4)).add (h2.div_const (ħ : ℂ))).mul h4)).mul
      h1).neg.div₀ h2 h.rp_ne

theorem continuousAt_qq {κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) :
    ContinuousAt (qq κ lam) τ := by
  have h3 := (hasDerivAt_dpp κ τ).continuousAt.div₀ (hasDerivAt_pp κ lam τ).continuousAt h.pp_ne
  have h4 : ContinuousAt (ddp κ) τ := by unfold ddp; fun_prop
  exact ((continuousAt_const.mul (h3.pow 2)).sub (continuousAt_const.mul
    (h4.div₀ (hasDerivAt_pp κ lam τ).continuousAt h.pp_ne))).div_const _

/-- `dZ/dτ`. -/
noncomputable def dz (ħ κ lam : ℝ) (τ : ℂ) : ℂ := -(rp κ lam τ / (2 * ħ * τ))

/-- The coefficient `g dt = gg dτ` of the system for `θ`, `ξ`. -/
noncomputable def gg (ħ κ lam : ℝ) (τ : ℂ) : ℂ := -(ħ * qq κ lam τ) / (2 * τ * rp κ lam τ)

theorem continuousAt_dz {ħ κ lam : ℝ} (hħ : ħ ≠ 0) {τ : ℂ} (h : Good κ lam τ) :
    ContinuousAt (dz ħ κ lam) τ := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  exact ((hasDerivAt_rp h).continuousAt.div₀ (continuousAt_const.mul continuousAt_id)
    (mul_ne_zero (mul_ne_zero two_ne_zero hħ') h.ne)).neg

theorem continuousAt_gg {ħ κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) :
    ContinuousAt (gg ħ κ lam) τ :=
  (continuousAt_const.mul (continuousAt_qq h)).neg.div₀
    ((continuousAt_const.mul continuousAt_id).mul (hasDerivAt_rp h).continuousAt)
    (mul_ne_zero (mul_ne_zero two_ne_zero h.ne) h.rp_ne)

/-- A path with finitely many corners inside the set where everything is analytic. -/
structure Path (κ lam T : ℝ) (γ γ' : ℝ → ℂ) (S : Set ℝ) : Prop where
  T_nonneg : 0 ≤ T
  countable : S.Countable
  cont : ContinuousOn γ (Icc 0 T)
  int : IntervalIntegrable γ' volume 0 T
  deriv : ∀ t ∈ Ioo 0 T \ S, HasDerivAt γ (γ' t) t
  cont' : ∀ t ∈ Ioo 0 T \ S, ContinuousAt γ' t
  good : ∀ t ∈ Icc 0 T, Good κ lam (γ t)

/-- `Z(t) = ∫ dZ` along the path. -/
noncomputable def ZZ (ħ κ lam : ℝ) (γ γ' : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, γ' s * dz ħ κ lam (γ s)

theorem Path.integrable {κ lam T : ℝ} {γ γ' : ℝ → ℂ} {S : Set ℝ} (h : Path κ lam T γ γ' S)
    {F : ℂ → ℂ} (hF : ∀ t ∈ Icc 0 T, ContinuousAt F (γ t)) :
    IntervalIntegrable (fun t => γ' t * F (γ t)) volume 0 T := by
  refine h.int.mul_continuousOn ?_
  rw [uIcc_of_le h.T_nonneg]
  exact fun t ht => (hF t ht).comp_continuousWithinAt (h.cont t ht)

theorem Path.hasDerivAt_integral {κ lam T : ℝ} {γ γ' : ℝ → ℂ} {S : Set ℝ}
    (h : Path κ lam T γ γ' S) {F : ℂ → ℂ} (hF : ∀ t ∈ Icc 0 T, ContinuousAt F (γ t)) {t : ℝ}
    (ht : t ∈ Ioo 0 T \ S) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, γ' s * F (γ s)) (γ' t * F (γ t)) t := by
  have h1 := h.integrable hF
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht.1
  refine intervalIntegral.integral_hasDerivAt_right (h1.mono_set ?_) ?_
    ((h.cont' t ht).mul ((hF t ht').comp (h.deriv t ht).continuousAt))
  · rw [uIcc_of_le ht'.1, uIcc_of_le h.T_nonneg]; exact Icc_subset_Icc_right ht'.2
  · refine ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht.1, ?_⟩
    have := h1.aestronglyMeasurable
    exact this.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)

theorem Path.continuousOn_integral {κ lam T : ℝ} {γ γ' : ℝ → ℂ} {S : Set ℝ}
    (h : Path κ lam T γ γ' S) {F : ℂ → ℂ} (hF : ∀ t ∈ Icc 0 T, ContinuousAt F (γ t)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, γ' s * F (γ s)) (Icc 0 T) := by
  have := intervalIntegral.continuousOn_primitive_interval' (h.integrable hF) left_mem_uIcc
  rwa [uIcc_of_le h.T_nonneg] at this

/-- The decaying part `ξ = (ħ/2) ζ`. -/
noncomputable def xii (m ħ κ lam : ℝ) (f : ℂ → ℂ) (γ γ' : ℝ → ℂ) (t : ℝ) : ℂ :=
  ħ / 2 * (ze m ħ κ lam f (γ t) * cexp (-ZZ ħ κ lam γ γ' t))

/-- The growing part `θ = ω + ξ`. -/
noncomputable def the (m ħ κ lam : ℝ) (f : ℂ → ℂ) (γ γ' : ℝ → ℂ) (t : ℝ) : ℂ :=
  om m κ lam f (γ t) * cexp (-ZZ ħ κ lam γ γ' t) + xii m ħ κ lam f γ γ' t

theorem norm_exp_neg_two_mul_le {z : ℂ} (h : -(1 / 4) ≤ z.re) : ‖cexp (-2 * z)‖ ≤ 2 := by
  rw [Complex.norm_exp]
  have h2 : (-2 * z).re ≤ 1 / 2 := by
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  refine (Real.exp_le_exp.2 h2).trans ?_
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The comparison along a path. -/
theorem compare {m ħ κ lam T : ℝ} {f : ℂ → ℂ} {γ γ' : ℝ → ℂ} {S : Set ℝ} (hħ : ħ ≠ 0)
    (hlam : lam = (m * ħ) ^ 2) (hf : Differentiable ℂ f)
    (hode : ∀ τ, 4 * (ħ : ℂ) ^ 2 * (τ * deriv (deriv f) τ + (m + 1) * deriv f τ) =
      (κ - cexp (-τ)) * f τ) (h : Path κ lam T γ γ' S)
    (hm : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
      -(1 / 4) ≤ (ZZ ħ κ lam γ γ' t - ZZ ħ κ lam γ γ' s).re)
    {E : ℝ} (hE : ∫ t in (0 : ℝ)..T, ‖γ' t * gg ħ κ lam (γ t)‖ ≤ E) (hE' : E ≤ 1 / 4) :
    ∀ t ∈ Icc 0 T,
      ‖the m ħ κ lam f γ γ' t - the m ħ κ lam f γ γ' 0‖ ≤
        2 * E * (‖the m ħ κ lam f γ γ' 0‖ + 2 * ‖xii m ħ κ lam f γ γ' 0‖) ∧
      ‖xii m ħ κ lam f γ γ' t - cexp (-2 * ZZ ħ κ lam γ γ' t) * xii m ħ κ lam f γ γ' 0‖ ≤
        4 * E * (‖the m ħ κ lam f γ γ' 0‖ + 2 * ‖xii m ħ κ lam f γ γ' 0‖) ∧
      ‖the m ħ κ lam f γ γ' t -
          (1 - (∫ s in (0 : ℝ)..t, γ' s * gg ħ κ lam (γ s)) / 2) * the m ħ κ lam f γ γ' 0‖ ≤
        E * (2 * E * (‖the m ħ κ lam f γ γ' 0‖ + 2 * ‖xii m ħ κ lam f γ γ' 0‖) +
          ‖xii m ħ κ lam f γ γ' 0‖) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hf2 : Differentiable ℂ (deriv f) := hf.deriv
  have cdz (t : ℝ) (ht : t ∈ Icc 0 T) := continuousAt_dz hħ (h.good t ht)
  have cZ : ContinuousOn (ZZ ħ κ lam γ γ') (Icc 0 T) := h.continuousOn_integral cdz
  have cξ : ContinuousOn (xii m ħ κ lam f γ γ') (Icc 0 T) := by
    refine continuousOn_const.mul (ContinuousOn.mul (fun t ht => ?_) cZ.neg.cexp)
    exact (continuousAt_ze hf hf2 (h.good t ht)).comp_continuousWithinAt (h.cont t ht)
  have cθ : ContinuousOn (the m ħ κ lam f γ γ') (Icc 0 T) := by
    refine ContinuousOn.add (ContinuousOn.mul (fun t ht => ?_) cZ.neg.cexp) cξ
    exact (continuousAt_om hf (h.good t ht)).comp_continuousWithinAt (h.cont t ht)
  have Z0 : ZZ ħ κ lam γ γ' 0 = 0 := intervalIntegral.integral_same
  have dZ (t : ℝ) (ht : t ∈ Ioo 0 T \ S) : HasDerivAt (ZZ ħ κ lam γ γ')
      (γ' t * dz ħ κ lam (γ t)) t := h.hasDerivAt_integral cdz ht
  have key (t : ℝ) (ht : t ∈ Ioo 0 T \ S) := by
    have hg := h.good t (Ioo_subset_Icc_self ht.1)
    have hZ : HasDerivAt (ZZ ħ κ lam γ γ')
        (-(γ' t * rp κ lam (γ t) / (2 * ħ * γ t))) t :=
      (dZ t ht).congr_deriv (by rw [dz]; ring)
    exact pair_of_quotient (ω := fun t => om m κ lam f (γ t) * cexp (-ZZ ħ κ lam γ γ' t))
      (ζ := fun t => ze m ħ κ lam f (γ t) * cexp (-ZZ ħ κ lam γ γ' t))
      (y' := fun t => γ' t / (2 * γ t)) (A := fun t => -rp κ lam (γ t))
      (ρ := fun t => (ħ : ℂ) ^ 2 * qq κ lam (γ t)) hħ' (neg_ne_zero.2 hg.rp_ne)
      (hasDerivAt_om hħ hf (h.deriv t ht) hZ hg)
      (hasDerivAt_ze hħ hlam hf hf2 hode (h.deriv t ht) hZ hg)
  have eg (t : ℝ) (ht : t ∈ Ioo 0 T \ S) : γ' t / (2 * γ t) * ((ħ : ℂ) ^ 2 * qq κ lam (γ t)) /
      (ħ * -rp κ lam (γ t)) = γ' t * gg ħ κ lam (γ t) := by
    have hg := h.good t (Ioo_subset_Icc_self ht.1)
    have := hg.ne; have := hg.rp_ne
    rw [gg]; field_simp
  have ez (t : ℝ) (ht : t ∈ Ioo 0 T \ S) : γ' t / (2 * γ t) * -rp κ lam (γ t) / ħ =
      γ' t * dz ħ κ lam (γ t) := by
    have hg := h.good t (Ioo_subset_Icc_self ht.1)
    have := hg.ne
    rw [dz]; field_simp
  have main := wkb_pair_corners (θ := the m ħ κ lam f γ γ') (ξ := xii m ħ κ lam f γ γ')
    (g := fun t => γ' t * gg ħ κ lam (γ t)) (Z := ZZ ħ κ lam γ γ')
    (z := fun t => γ' t * dz ħ κ lam (γ t)) h.T_nonneg h.countable cθ cξ cZ
    (h.integrable fun t ht => continuousAt_gg (h.good t ht)) dZ (fun t ht => by
      have := (key t ht).1
      beta_reduce at this; rw [eg t ht] at this; exact this) (fun t ht => by
      have := (key t ht).2
      beta_reduce at this; rw [eg t ht, ez t ht] at this; exact this) (fun s hs t ht => by
      exact norm_exp_neg_two_mul_le (hm s hs t ht)) hE hE'
  intro t ht
  have := main t ht
  rwa [Z0, sub_zero] at this

/-- The change of the argument of the solution along a path. -/
theorem phase {m ħ κ lam T : ℝ} {f : ℂ → ℂ} {γ γ' : ℝ → ℂ} {S : Set ℝ} (hħ : ħ ≠ 0)
    (hlam : lam = (m * ħ) ^ 2) (hf : Differentiable ℂ f)
    (hode : ∀ τ, 4 * (ħ : ℂ) ^ 2 * (τ * deriv (deriv f) τ + (m + 1) * deriv f τ) =
      (κ - cexp (-τ)) * f τ) (h : Path κ lam T γ γ' S)
    (hm : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
      -(1 / 4) ≤ (ZZ ħ κ lam γ γ' t - ZZ ħ κ lam γ γ' s).re)
    {E : ℝ} (hE : ∫ t in (0 : ℝ)..T, ‖γ' t * gg ħ κ lam (γ t)‖ ≤ E) (hE' : E ≤ 1 / 1000)
    (h0 : the m ħ κ lam f γ γ' 0 ≠ 0)
    (hξ : ‖xii m ħ κ lam f γ γ' 0‖ ≤ 26 * E * ‖the m ħ κ lam f γ γ' 0‖)
    (hr : (xii m ħ κ lam f γ γ' 0 / the m ħ κ lam f γ γ' 0).im = 0)
    (hrT : (ze m ħ κ lam f (γ T) / om m κ lam f (γ T)).im = 0) :
    (∀ t ∈ Icc 0 T, f (γ t) ≠ 0) ∧
      |(∫ t in (0 : ℝ)..T, γ' t * (deriv f (γ t) / f (γ t))).im -
        ((-(∫ t in (0 : ℝ)..T, γ' t * gg ħ κ lam (γ t)) / 2).im - (ex m κ lam (γ T)).im +
          (ex m κ lam (γ 0)).im + (ZZ ħ κ lam γ γ' T).im)| ≤ 30 * E ^ 2 := by
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.T_nonneg⟩
  have hTT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have hE0 : 0 ≤ E :=
    (intervalIntegral.integral_nonneg h.T_nonneg fun t _ => norm_nonneg _).trans hE
  have cmp := compare hħ hlam hf hode h hm hE (hE'.trans (by norm_num))
  have Z0 : ZZ ħ κ lam γ γ' 0 = 0 := intervalIntegral.integral_same
  set θ := the m ħ κ lam f γ γ' with hθ
  set ξ := xii m ħ κ lam f γ γ' with hξd
  set Z := ZZ ħ κ lam γ γ' with hZd
  set W : ℝ → ℂ := fun t => om m κ lam f (γ t) * cexp (-Z t) with hW
  have hWe (t : ℝ) : W t = θ t - ξ t := by simp only [hW, hθ, hξd, the]; ring
  have n0 : 0 < ‖θ 0‖ := norm_pos_iff.2 h0
  -- everything divided by `θ 0`
  have d1 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖θ t / θ 0 - 1‖ ≤ 1 / 100 := by
    have := (cmp t ht).1
    rw [show θ t / θ 0 - 1 = (θ t - θ 0) / θ 0 by field_simp, norm_div, div_le_iff₀ n0]
    refine this.trans ?_
    nlinarith [mul_nonneg hE0 n0.le, mul_nonneg hE0 (norm_nonneg (ξ 0))]
  have d2 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖ξ t / θ 0‖ ≤ 1 / 10 := by
    have h1 := (cmp t ht).2.1
    have h2 : ‖cexp (-2 * Z t)‖ ≤ 2 := by
      have := hm 0 hT0 t ht
      rw [Z0, sub_zero] at this
      exact norm_exp_neg_two_mul_le this
    have h3 := norm_le_norm_add_norm_sub' (ξ t) (cexp (-2 * Z t) * ξ 0)
    rw [norm_mul] at h3
    have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (ξ 0))
    rw [norm_div, div_le_iff₀ n0]
    nlinarith [mul_nonneg hE0 n0.le, mul_nonneg hE0 (norm_nonneg (ξ 0))]
  have d3 : ‖θ T / θ 0 - (1 - (∫ t in (0 : ℝ)..T, γ' t * gg ħ κ lam (γ t)) / 2)‖ ≤
      29 * E ^ 2 := by
    have := (cmp T hTT).2.2
    set J := ∫ t in (0 : ℝ)..T, γ' t * gg ħ κ lam (γ t)
    rw [show θ T / θ 0 - (1 - J / 2) = (θ T - (1 - J / 2) * θ 0) / θ 0 by field_simp, norm_div,
      div_le_iff₀ n0]
    refine this.trans ?_
    have h1 : E * (2 * E * (‖θ 0‖ + 2 * ‖ξ 0‖) + ‖ξ 0‖) ≤
        E * (2 * E * (‖θ 0‖ + 2 * (26 * E * ‖θ 0‖)) + 26 * E * ‖θ 0‖) := by gcongr
    refine h1.trans ?_
    have h2 : 0 ≤ E ^ 2 * ‖θ 0‖ := by positivity
    nlinarith [mul_nonneg h2 hE0, mul_le_mul_of_nonneg_left hE' h2]
  have w1 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖W t / θ 0 - 1‖ ≤ 1 / 5 := by
    rw [hWe, show (θ t - ξ t) / θ 0 - 1 = (θ t / θ 0 - 1) - ξ t / θ 0 by ring]
    refine (norm_sub_le _ _).trans ?_
    linarith [d1 t ht, d2 t ht]
  have wsl (t : ℝ) (ht : t ∈ Icc 0 T) : W t / θ 0 ∈ slitPlane := by
    have := mem_slitPlane_of_norm_lt_one ((w1 t ht).trans_lt (by norm_num))
    rwa [add_sub_cancel] at this
  have wne (t : ℝ) (ht : t ∈ Icc 0 T) : W t ≠ 0 := by
    intro h1
    exact slitPlane_ne_zero (wsl t ht) (by rw [h1, zero_div])
  have fne (t : ℝ) (ht : t ∈ Icc 0 T) : f (γ t) ≠ 0 := by
    intro h1
    exact wne t ht (by simp only [hW, om, h1, zero_mul])
  refine ⟨fne, ?_⟩
  -- the logarithm
  have cdz (t : ℝ) (ht : t ∈ Icc 0 T) := continuousAt_dz hħ (h.good t ht)
  have cW : ContinuousOn W (Icc 0 T) := by
    refine ContinuousOn.mul (fun t ht => ?_) (h.continuousOn_integral cdz).neg.cexp
    exact (continuousAt_om hf (h.good t ht)).comp_continuousWithinAt (h.cont t ht)
  have cE : ContinuousOn (fun t => ex m κ lam (γ t)) (Icc 0 T) := fun t ht =>
    (hasDerivAt_ex m (h.good t ht)).continuousAt.comp_continuousWithinAt (h.cont t ht)
  have ftc : ∫ t in (0 : ℝ)..T, γ' t * (deriv f (γ t) / f (γ t)) =
      (log (W T / θ 0) - ex m κ lam (γ T) + Z T) -
        (log (W 0 / θ 0) - ex m κ lam (γ 0) + Z 0) := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t => log (W t / θ 0) - ex m κ lam (γ t) + Z t) _ h.T_nonneg h.countable
      (((cW.div_const _).clog wsl).sub cE |>.add (h.continuousOn_integral cdz)) (fun t ht => ?_)
      (h.integrable (F := fun τ => deriv f τ / f τ) fun t ht =>
        hf.deriv.continuous.continuousAt.div₀ hf.continuous.continuousAt (fne t ht))
    have ht' := Ioo_subset_Icc_self ht.1
    have hZ : HasDerivAt Z (γ' t * dz ħ κ lam (γ t)) t := h.hasDerivAt_integral cdz ht
    have hγ := h.deriv t ht
    have g1 := ((hf (γ t)).hasDerivAt.comp_of_eq t hγ rfl)
    have g2 := ((hasDerivAt_ex m (h.good t ht')).comp_of_eq t hγ rfl)
    have g3 : HasDerivAt W _ t := (g1.mul g2.cexp).mul hZ.neg.cexp
    refine ((((g3.div_const (θ 0)).clog_real (wsl t ht')).sub g2).add hZ).congr_deriv ?_
    have hf0 := fne t ht'
    simp only [hW, om, Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
    have := Complex.exp_ne_zero (ex m κ lam (γ t))
    have := Complex.exp_ne_zero (-Z t)
    field_simp
    ring
  have a0 : (log (W 0 / θ 0)).im = 0 := by
    have h1 : W 0 / θ 0 = ((1 - (ξ 0 / θ 0).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hWe, sub_div, div_self h0]; simp
      · rw [hWe, sub_div, div_self h0, sub_im, hr]; simp
    have h2 : 0 ≤ 1 - (ξ 0 / θ 0).re := by
      have := (abs_re_le_norm _).trans (d2 0 hT0)
      linarith [abs_le.1 this]
    rw [h1, log_im, arg_ofReal_of_nonneg h2]
  have aT : (log (W T / θ 0)).im = (log (θ T / θ 0)).im := by
    set ρ := ξ T / W T with hρ
    have e1 : ρ = ((ρ.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · have : ρ = (ħ / 2 : ℝ) * (ze m ħ κ lam f (γ T) / om m κ lam f (γ T)) := by
          simp only [hρ, hξd, xii, hW]
          have := Complex.exp_ne_zero (-Z T)
          rw [← hZd]
          push_cast
          field_simp
        rw [ofReal_im, this, im_ofReal_mul, hrT, mul_zero]
    have e2 : ‖ρ‖ ≤ 1 / 2 := by
      have h1 : ρ = (ξ T / θ 0) / (W T / θ 0) := by
        have := wne T hTT
        rw [hρ]; field_simp
      have h2 : 4 / 5 ≤ ‖W T / θ 0‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - W T / θ 0)
        rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
        linarith [w1 T hTT]
      rw [h1, norm_div, div_le_iff₀ (by linarith)]
      linarith [d2 T hTT]
    have e3 : 0 < 1 + ρ.re := by linarith [abs_le.1 ((abs_re_le_norm ρ).trans e2)]
    have e4 : θ T / θ 0 = ((1 + ρ.re : ℝ) : ℂ) * (W T / θ 0) := by
      have h1 : θ T = W T * (1 + ρ) := by
        have := wne T hTT
        rw [hρ]; field_simp; rw [hWe]; ring
      push_cast
      rw [← e1, h1]; ring
    rw [log_im, log_im, e4, arg_ofReal_mul e3]
  have main : |(log (θ T / θ 0)).im -
      (-(∫ t in (0 : ℝ)..T, γ' t * gg ħ κ lam (γ t)) / 2).im| ≤ 30 * E ^ 2 := by
    set J := ∫ t in (0 : ℝ)..T, γ' t * gg ħ κ lam (γ t) with hJ
    have hJn : ‖J‖ ≤ E :=
      (intervalIntegral.norm_integral_le_integral_norm h.T_nonneg).trans hE
    set z := θ T / θ 0 - 1 with hz
    have z1 : ‖z - (-J / 2)‖ ≤ 29 * E ^ 2 := by
      rw [show z - (-J / 2) = θ T / θ 0 - (1 - J / 2) by rw [hz]; ring]; exact d3
    have z2 : ‖z‖ ≤ E := by
      have := norm_le_norm_add_norm_sub' z (-J / 2)
      have h3 : ‖-J / 2‖ = ‖J‖ / 2 := by rw [norm_div, norm_neg]; norm_num
      nlinarith
    have z3 := norm_log_one_add_sub_self_le (z := z) (by linarith)
    have z4 : ‖log (1 + z) - z‖ ≤ E ^ 2 := by
      refine z3.trans ?_
      have h5 : (1 - ‖z‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h6 : 0 ≤ (1 - ‖z‖)⁻¹ := inv_nonneg.2 (by linarith)
      calc _ ≤ E ^ 2 * 2 / 2 := by gcongr
        _ = _ := by ring
    rw [show θ T / θ 0 = 1 + z by rw [hz]; ring, ← sub_im]
    refine (abs_im_le_norm _).trans ?_
    rw [show log (1 + z) - -J / 2 = (log (1 + z) - z) + (z - -J / 2) by ring]
    refine (norm_add_le _ _).trans ?_
    linarith
  rw [ftc]
  have : (log (W T / θ 0) - ex m κ lam (γ T) + Z T - (log (W 0 / θ 0) - ex m κ lam (γ 0) + Z 0)).im
      = (log (θ T / θ 0)).im - (ex m κ lam (γ T)).im + (ex m κ lam (γ 0)).im + (Z T).im := by
    simp only [sub_im, add_im, a0, aT, Z0, zero_im]; ring
  rw [this]
  refine le_trans (le_of_eq ?_) main
  congr 1
  ring

/-! ### The path `C_X` -/

/-- The length of the path `C_X`. -/
noncomputable def len (X : ℝ) : ℝ := 2 * Real.pi + X + 2

/-- The path `C_X`, parametrised by its length. -/
noncomputable def pth (X t : ℝ) : ℂ :=
  ((X - max 0 (min (t - Real.pi) (X + 2)) : ℝ) : ℂ) +
    ((min t Real.pi - max 0 (t - (Real.pi + X + 2)) : ℝ) : ℂ) * I

/-- The derivative of `pth`. -/
noncomputable def dpth (X t : ℝ) : ℂ :=
  if t ≤ Real.pi then I else if t ≤ Real.pi + X + 2 then -1 else -I

theorem pth_one {X t : ℝ} (hX : -2 ≤ X) (ht : t ≤ Real.pi) : pth X t = X + t * I := by
  rw [pth, max_eq_left ((min_le_left _ _).trans (by linarith)), min_eq_left ht,
    max_eq_left (by linarith)]
  simp

theorem pth_two {X t : ℝ} (ht : t ∈ Icc Real.pi (Real.pi + X + 2)) :
    pth X t = ((X + Real.pi - t : ℝ) : ℂ) + Real.pi * I := by
  rw [pth, min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1]),
    min_eq_right ht.1, max_eq_left (by linarith [ht.2])]
  push_cast; ring

theorem pth_three {X t : ℝ} (hX : -2 ≤ X) (ht : Real.pi + X + 2 ≤ t) :
    pth X t = ((-2 : ℝ) : ℂ) + ((len X - t : ℝ) : ℂ) * I := by
  rw [pth, min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith), len]
  push_cast; ring

theorem continuous_pth (X : ℝ) : Continuous (pth X) := by unfold pth; fun_prop

theorem pth_mem {X t : ℝ} (hX : -2 ≤ X) (ht : t ∈ Icc 0 (len X)) : pth X t ∈ pathSet X := by
  have hp := Real.pi_pos
  rcases le_total t Real.pi with h | h
  · rw [pth_one hX h]
    left; simp [ht.1, h]
  rcases le_total t (Real.pi + X + 2) with h' | h'
  · rw [pth_two ⟨h, h'⟩]
    right; left
    refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith
  · rw [pth_three hX h']
    right; right
    have := ht.2
    rw [len] at this
    refine ⟨by simp, ?_, ?_⟩ <;> simp [len] <;> linarith

theorem exists_pth {X : ℝ} (hX : -2 ≤ X) {τ : ℂ} (hτ : τ ∈ pathSet X) :
    ∃ t ∈ Icc 0 (len X), pth X t = τ := by
  have hp := Real.pi_pos
  have hl : len X = 2 * Real.pi + X + 2 := rfl
  rcases hτ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨τ.im, ⟨h2, by linarith⟩, ?_⟩
    rw [pth_one hX h3, ← h1, re_add_im]
  · refine ⟨X + Real.pi - τ.re, ⟨by linarith, by linarith⟩, ?_⟩
    rw [pth_two ⟨by linarith, by linarith⟩, sub_sub_cancel, ← h1, re_add_im]
  · refine ⟨len X - τ.im, ⟨by linarith, by linarith⟩, ?_⟩
    rw [pth_three hX (by linarith), sub_sub_cancel, ← h1, re_add_im]

theorem hasDerivAt_pth {X t : ℝ} (hX : -2 ≤ X) (h1 : t ≠ Real.pi) (h2 : t ≠ Real.pi + X + 2) :
    HasDerivAt (pth X) (dpth X t) t := by
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [dpth, ite_eq_left h.le]
    have : HasDerivAt (fun t : ℝ => (X : ℂ) + t * I) (1 * I) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add _
    rw [one_mul] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with u hu using pth_one hX hu.le
  rcases lt_or_gt_of_ne h2 with h' | h'
  · rw [dpth, ite_eq_right h.not_ge, ite_eq_left h'.le]
    have : HasDerivAt (fun t : ℝ => ((X + Real.pi - t : ℝ) : ℂ) + Real.pi * I) ((-1 : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).const_sub (X + Real.pi)).ofReal_comp.add_const _
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with u hu using pth_two (Ioo_subset_Icc_self hu)
  · rw [dpth, ite_eq_right h.not_ge, ite_eq_right h'.not_ge]
    have : HasDerivAt (fun t : ℝ => ((-2 : ℝ) : ℂ) + ((len X - t : ℝ) : ℂ) * I)
        (((-1 : ℝ) : ℂ) * I) t :=
      (((hasDerivAt_id t).const_sub (len X)).ofReal_comp.mul_const I).const_add _
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with u hu using pth_three hX hu.le

theorem continuousAt_dpth {X t : ℝ} (h1 : t ≠ Real.pi) (h2 : t ≠ Real.pi + X + 2) :
    ContinuousAt (dpth X) t := by
  have e1 : (fun u => decide (u ≤ Real.pi)) =ᶠ[𝓝 t] fun _ => decide (t ≤ Real.pi) := by
    rcases lt_or_gt_of_ne h1 with h | h
    · filter_upwards [Iio_mem_nhds h] with u hu
      simp only [decide_eq_decide]; exact ⟨fun _ => h.le, fun _ => (mem_Iio.1 hu).le⟩
    · filter_upwards [Ioi_mem_nhds h] with u hu
      simp only [decide_eq_decide]
      exact ⟨fun k => absurd k (mem_Ioi.1 hu).not_ge, fun k => absurd k h.not_ge⟩
  have e2 : (fun u => decide (u ≤ Real.pi + X + 2)) =ᶠ[𝓝 t]
      fun _ => decide (t ≤ Real.pi + X + 2) := by
    rcases lt_or_gt_of_ne h2 with h | h
    · filter_upwards [Iio_mem_nhds h] with u hu
      simp only [decide_eq_decide]; exact ⟨fun _ => h.le, fun _ => (mem_Iio.1 hu).le⟩
    · filter_upwards [Ioi_mem_nhds h] with u hu
      simp only [decide_eq_decide]
      exact ⟨fun k => absurd k (mem_Ioi.1 hu).not_ge, fun k => absurd k h.not_ge⟩
  have : dpth X =ᶠ[𝓝 t] fun _ => dpth X t := by
    filter_upwards [e1, e2] with u hu hu'
    rw [decide_eq_decide] at hu hu'
    simp only [dpth, hu, hu']
  exact continuousAt_const.congr this.symm

theorem norm_dpth (X t : ℝ) : ‖dpth X t‖ = 1 := by
  unfold dpth; split_ifs <;> simp

theorem intervalIntegrable_dpth (X a b : ℝ) : IntervalIntegrable (dpth X) volume a b := by
  have hm : Measurable (dpth X) := by
    unfold dpth
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simp [norm_dpth]

/-- An integral over the path is the sum of the integrals over the three sides. -/
theorem integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : ℝ} (hX : -2 ≤ X)
    {H h1 h2 h3 : ℝ → E} (hH : IntervalIntegrable H volume 0 (len X))
    (e1 : ∀ t ∈ Ioo 0 Real.pi, H t = h1 t)
    (e2 : ∀ t ∈ Ioo Real.pi (Real.pi + X + 2), H t = h2 (X + Real.pi - t))
    (e3 : ∀ t ∈ Ioo (Real.pi + X + 2) (len X), H t = h3 (len X - t)) :
    ∫ t in (0 : ℝ)..len X, H t = (∫ y in (0 : ℝ)..Real.pi, h1 y) + (∫ x in (-2 : ℝ)..X, h2 x) +
      ∫ y in (0 : ℝ)..Real.pi, h3 y := by
  have hp := Real.pi_pos
  have hl : len X = 2 * Real.pi + X + 2 := rfl
  have i1 : IntervalIntegrable H volume 0 Real.pi := hH.mono_set (by
    rw [uIcc_of_le hp.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))
  have i2 : IntervalIntegrable H volume Real.pi (Real.pi + X + 2) := hH.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) (by linarith))
  have i3 : IntervalIntegrable H volume (Real.pi + X + 2) (len X) := hH.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_left (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  · congr 1
    · exact intervalIntegral.integral_congr_Ioo_of_le hp.le e1
    · rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) e2,
        intervalIntegral.integral_comp_sub_left h2]
      congr 1 <;> ring
  · rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) e3,
      intervalIntegral.integral_comp_sub_left h3]
    congr 1 <;> rw [hl] <;> ring

theorem intervalIntegrable_pth {X : ℝ} (hX : -2 ≤ X) {F : ℂ → ℂ} (hF : ContinuousOn F (pathSet X)) :
    IntervalIntegrable (fun t => dpth X t * F (pth X t)) volume 0 (len X) := by
  have hp := Real.pi_pos
  refine (intervalIntegrable_dpth X _ _).mul_continuousOn ?_
  rw [uIcc_of_le (by rw [len]; linarith)]
  exact hF.comp (continuous_pth X).continuousOn fun t ht => pth_mem hX ht

theorem integral_pth {X : ℝ} (hX : -2 ≤ X) {F : ℂ → ℂ} (hF : ContinuousOn F (pathSet X)) :
    ∫ t in (0 : ℝ)..len X, dpth X t * F (pth X t) = side F X := by
  rw [integral_split hX (intervalIntegrable_pth hX hF)
    (h1 := fun y => I * F (X + y * I)) (h2 := fun x => -F (x + Real.pi * I))
    (h3 := fun y => -(I * F (((-2 : ℝ) : ℂ) + y * I)))]
  · simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, side]
    ring
  · intro t ht
    rw [pth_one hX ht.2.le, dpth, ite_eq_left ht.2.le]
  · intro t ht
    rw [pth_two (Ioo_subset_Icc_self ht), dpth, ite_eq_right ht.1.not_ge, ite_eq_left ht.2.le,
      neg_one_mul]
  · intro t ht
    rw [pth_three hX ht.1.le, dpth, ite_eq_right (by linarith [ht.1] : ¬ t ≤ Real.pi),
      ite_eq_right ht.1.not_ge]
    ring

theorem integral_norm_pth {X : ℝ} (hX : -2 ≤ X) {F : ℂ → ℂ} (hF : ContinuousOn F (pathSet X)) :
    ∫ t in (0 : ℝ)..len X, ‖dpth X t * F (pth X t)‖ = (∫ y in (0 : ℝ)..Real.pi, ‖F (X + y * I)‖) +
      (∫ x in (-2 : ℝ)..X, ‖F (x + Real.pi * I)‖) +
      ∫ y in (0 : ℝ)..Real.pi, ‖F (((-2 : ℝ) : ℂ) + y * I)‖ := by
  refine integral_split hX (intervalIntegrable_pth hX hF).norm
    (h1 := fun y => ‖F (X + y * I)‖) (h2 := fun x => ‖F (x + Real.pi * I)‖)
    (h3 := fun y => ‖F (((-2 : ℝ) : ℂ) + y * I)‖) ?_ ?_ ?_
  · intro t ht
    rw [norm_mul, norm_dpth, one_mul, pth_one hX ht.2.le]
  · intro t ht
    rw [norm_mul, norm_dpth, one_mul, pth_two (Ioo_subset_Icc_self ht)]
  · intro t ht
    rw [norm_mul, norm_dpth, one_mul, pth_three hX ht.1.le]

/-! ### Bounds for the residual -/

theorem xc_ge {κ lam : ℝ} (h : 0 < κ + lam) (h2 : κ + lam ≤ 2) : 10 ≤ xc κ lam := by
  have h1 : Real.log (1 / (κ + lam)) ≥ -Real.log 2 := by
    rw [one_div, Real.log_inv]
    exact neg_le_neg (Real.log_le_log h h2)
  rw [xc]
  linarith [Real.log_two_lt_d9]

/-- To the right of `xc` the exponential beats all powers. -/
theorem exp_small {κ lam x : ℝ} (h : 0 < κ + lam) (h2 : κ + lam ≤ 2) (hx : xc κ lam ≤ x) :
    Real.exp (-x) * (1 + x) ^ 3 ≤ 400 * (κ + lam) := by
  have hx10 := (xc_ge h h2).trans hx
  have h1 : Real.exp (-x / 2) ≤ κ + lam := by
    have : -x / 2 ≤ Real.log (κ + lam) := by
      rw [xc, one_div, Real.log_inv] at hx; linarith
    exact (Real.exp_le_exp.2 this).trans (Real.exp_log h).le
  have h3 : (1 + x) ^ 3 ≤ 400 * Real.exp (x / 2) := by
    have := Real.pow_div_factorial_le_exp (x := x / 2) (by linarith) 3
    norm_num [Nat.factorial] at this
    have h4 : (1 + x) ^ 3 ≤ (11 / 10 * x) ^ 3 := by gcongr; linarith
    nlinarith [pow_pos (by linarith : 0 < x) 3]
  calc Real.exp (-x) * (1 + x) ^ 3 ≤ Real.exp (-x) * (400 * Real.exp (x / 2)) := by gcongr
    _ = 400 * Real.exp (-x / 2) := by
        rw [show -x / 2 = -x + x / 2 by ring, Real.exp_add]; ring
    _ ≤ _ := by gcongr

theorem norm_qq_le {κ lam A M : ℝ} {τ : ℂ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h1 : ‖dpp κ τ‖ ≤ A * M * ‖pp κ lam τ‖) (h2 : ‖ddp κ τ‖ ≤ A * M ^ 2 * ‖pp κ lam τ‖) :
    ‖qq κ lam τ‖ ≤ (5 * A ^ 2 + 4 * A) / 16 * M ^ 2 := by
  have e1 : ‖dpp κ τ / pp κ lam τ‖ ≤ A * M := by
    rw [norm_div]; exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) h1
  have e2 : ‖ddp κ τ / pp κ lam τ‖ ≤ A * M ^ 2 := by
    rw [norm_div]; exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) h2
  rw [qq, norm_div]
  have e3 : ‖5 * (dpp κ τ / pp κ lam τ) ^ 2 - 4 * (ddp κ τ / pp κ lam τ)‖ ≤
      5 * (A * M) ^ 2 + 4 * (A * M ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat]
    gcongr
  rw [Complex.norm_ofNat]
  linarith

theorem norm_tau_le {x t : ℝ} (ht : t ∈ Icc 0 Real.pi) : ‖(x : ℂ) + t * I‖ ≤ 4 * (1 + |x|) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  linarith [ht.2, Real.pi_le_four, abs_nonneg x]

theorem norm_exp_tau (x t : ℝ) : ‖cexp (-((x : ℂ) + t * I))‖ = Real.exp (-x) := by
  rw [Complex.norm_exp]; simp

theorem norm_dpp_le {κ x t : ℝ} (hκ : 0 ≤ κ) (ht : t ∈ Icc 0 Real.pi) :
    ‖dpp κ (x + t * I)‖ ≤ 8 * (1 + |x|) * (κ + Real.exp (-x) * (5 * (1 + |x|))) := by
  have h1 := norm_tau_le (x := x) ht
  rw [dpp, norm_mul, norm_mul]
  have h2 : ‖(κ : ℂ) - cexp (-((x : ℂ) + t * I)) * (1 - (x + t * I))‖ ≤
      κ + Real.exp (-x) * (5 * (1 + |x|)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_exp_tau, norm_real, Real.norm_of_nonneg hκ]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith [abs_nonneg x]
  rw [Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) h2 (norm_nonneg _)
    (by positivity)).trans (le_of_eq (by ring))

theorem norm_ddp_le {κ x t : ℝ} (hκ : 0 ≤ κ) (ht : t ∈ Icc 0 Real.pi) :
    ‖ddp κ (x + t * I)‖ ≤ 16 * (1 + |x|) * (κ + Real.exp (-x) * (29 * (1 + |x|) ^ 2)) := by
  have h1 := norm_tau_le (x := x) ht
  rw [ddp, norm_mul, norm_mul]
  have h2 : ‖(κ : ℂ) - cexp (-((x : ℂ) + t * I)) *
      ((x + t * I) ^ 2 - 3 * (x + t * I) + 1)‖ ≤ κ + Real.exp (-x) * (29 * (1 + |x|) ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_exp_tau, norm_real, Real.norm_of_nonneg hκ]
    gcongr
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_one, norm_pow, norm_mul]
    norm_num
    have : ‖(x : ℂ) + t * I‖ ^ 2 ≤ (4 * (1 + |x|)) ^ 2 := by gcongr
    nlinarith [abs_nonneg x]
  rw [Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 four_pos.le) h2 (norm_nonneg _)
    (by positivity)).trans (le_of_eq (by ring))

/-- The residual is bounded by the square of the length of the interesting part of the path. -/
theorem qq_bound : ∃ C > 0, ∀ κ lam M : ℝ, 0 ≤ κ → κ ≤ 1 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    xc κ lam ≤ M →
    (∀ x ≥ (-2 : ℝ), ‖qq κ lam (x + Real.pi * I)‖ ≤ C * M ^ 2) ∧
    (∀ t ∈ Icc 0 Real.pi, ‖qq κ lam (((-2 : ℝ) : ℂ) + t * I)‖ ≤ C * M ^ 2) ∧
    (∀ x ≥ xc κ lam, ∀ t ∈ Icc 0 Real.pi, ‖qq κ lam (x + t * I)‖ ≤ C * M ^ 2) := by
  obtain ⟨c, hc, hp⟩ := pp_lower
  refine ⟨(5 * (200000 / c) ^ 2 + 4 * (200000 / c)) / 16, by positivity, ?_⟩
  intro κ lam M hκ hκ1 hl hl1 h hM
  obtain ⟨p1, p2, p3⟩ := hp κ lam hκ (by linarith) hl hl1 h
  have hx10 := xc_ge h (by linarith)
  have hM10 := hx10.trans hM
  have hM10' : 0 ≤ M := by linarith
  have hA : 0 ≤ 200000 / c := by positivity
  -- the bound `N ≤ A' * (P/c)` in the form that is needed
  have conv (A' P : ℝ) (n N : ℝ) (hn : 1 ≤ n) (hA' : 0 ≤ A') (hP : 0 ≤ P)
      (h1 : N ≤ A' * n * P) (h2 : A' ≤ 200000) {q : ℝ} (h3 : c * P ≤ q) :
      N ≤ 200000 / c * n * q := by
    have h4 : P ≤ q / c := by rw [le_div_iff₀ hc]; linarith
    calc N ≤ A' * n * P := h1
      _ ≤ 200000 * n * (q / c) := by gcongr
      _ = _ := by ring
  have right (x : ℝ) (hx : xc κ lam ≤ x) (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      ‖qq κ lam (x + t * I)‖ ≤ (5 * (200000 / c) ^ 2 + 4 * (200000 / c)) / 16 * M ^ 2 := by
    have hx0 : 10 ≤ x := hx10.trans hx
    have e1 := exp_small h (by linarith) hx
    have e2 := norm_dpp_le (x := x) hκ ht
    have e3 := norm_ddp_le (x := x) hκ ht
    rw [abs_of_nonneg (by linarith : 0 ≤ x)] at e2 e3
    have e4 := Real.exp_pos (-x)
    have e5 : Real.exp (-x) * (1 + x) ^ 2 ≤ Real.exp (-x) * (1 + x) ^ 3 := by
      gcongr <;> linarith
    have e6 : κ ≤ x * κ := by nlinarith
    refine norm_qq_le hA (by linarith)
      (conv 30000 _ _ _ (by linarith) (by norm_num) (by positivity) ?_ (by norm_num) (p3 x hx t ht))
      (conv 200000 _ _ _ (by nlinarith) (by norm_num) (by positivity) ?_ (by norm_num)
        (p3 x hx t ht))
    · have h7 : 0 ≤ x * κ + lam := by positivity
      have h8 : ‖dpp κ (x + t * I)‖ ≤ 16016 * (x * κ + lam) := by nlinarith
      nlinarith
    · have h7 : 0 ≤ x * κ + lam := by positivity
      have h8 : ‖ddp κ (x + t * I)‖ ≤ 185632 * (x * κ + lam) := by nlinarith
      have h9 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h9) h7]
  refine ⟨fun x hx => ?_, fun t ht => ?_, right⟩
  · have hpi : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
    rcases le_total (xc κ lam) x with h1 | h1
    · exact right x h1 _ hpi
    have hw : 1 + |x| ≤ 2 * M := by
      rcases abs_cases x with h2 | h2 <;> linarith
    have e2 := norm_dpp_le (x := x) hκ hpi
    have e3 := norm_ddp_le (x := x) hκ hpi
    have e4 := Real.exp_pos (-x)
    have e0 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    have q1 := p1 x hx
    generalize 1 + |x| = w at *
    have e5 : Real.exp (-x) * w ^ 2 ≤ Real.exp (-x) * w * (2 * M) := by
      rw [sq, ← mul_assoc]; gcongr
    have e6 : Real.exp (-x) * w ^ 3 ≤ Real.exp (-x) * w * (2 * M) ^ 2 := by
      have : w ^ 2 ≤ (2 * M) ^ 2 := by gcongr
      have h9 : 0 ≤ Real.exp (-x) * w := by positivity
      nlinarith
    refine norm_qq_le hA (by linarith)
      (conv 30000 _ _ _ (by linarith) (by norm_num) (by positivity) ?_ (by norm_num) q1)
      (conv 200000 _ _ _ (by nlinarith) (by norm_num) (by positivity) ?_ (by norm_num) q1)
    · have h7 : 0 ≤ w * κ := by positivity
      have h8 : 0 ≤ w * Real.exp (-x) := by positivity
      have h9 : 0 ≤ M * lam := by positivity
      nlinarith [mul_nonneg (by linarith : 0 ≤ M - 1) h7, mul_nonneg hM10' h8]
    · have h7 : 0 ≤ w * κ := by positivity
      have h8 : 0 ≤ w * Real.exp (-x) := by positivity
      have h9 : 0 ≤ M ^ 2 * lam := by positivity
      have h10 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h10) h7, mul_nonneg (sq_nonneg M) h8]
  · have e2 := norm_dpp_le (x := -2) hκ ht
    have e3 := norm_ddp_le (x := -2) hκ ht
    have e4 : Real.exp (-(-2 : ℝ)) ≤ 8 := by
      have h3 := Real.exp_one_lt_d9
      have h4 : Real.exp 1 ^ 2 = Real.exp (-(-2)) := by rw [← Real.exp_natCast_mul]; norm_num
      rw [← h4]; nlinarith [Real.exp_pos 1]
    norm_num at e2 e3
    norm_num at e4
    have e5 : c * 1 ≤ ‖pp κ lam (((-2 : ℝ) : ℂ) + t * I)‖ := by rw [mul_one]; exact p2 t ht
    have h10 : 1 ≤ M ^ 2 := by nlinarith
    refine norm_qq_le hA (by linarith)
      (conv 30000 1 _ _ (by linarith) (by norm_num) (by positivity) ?_ (by norm_num) e5)
      (conv 200000 1 _ _ h10 (by norm_num) (by positivity) ?_ (by norm_num) e5)
    · push_cast; linarith
    · push_cast; linarith

/-! ### The points of the path -/

theorem good_of_mem {κ lam X : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : 0 < κ + lam) (hX : xc κ lam ≤ X) {τ : ℂ} (hτ : τ ∈ pathSet X) : Good κ lam τ := by
  have hx10 := (xc_ge h (by linarith)).trans hX
  refine ⟨pp_div_mem_slitPlane hκ (by linarith) hl hl1 h hX hτ, ?_⟩
  rw [mem_slitPlane_iff]
  have e1 : (-I * τ).re = τ.im := by simp
  have e2 : (-I * τ).im = -τ.re := by simp
  rw [e1, e2]
  rcases hτ with h1 | h1 | h1
  · right; rw [h1.1]; linarith
  · left; rw [h1.1]; exact Real.pi_pos
  · right; rw [h1.1]; norm_num

theorem good_right {κ lam x t : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : 0 < κ + lam) (hx : xc κ lam ≤ x) (ht : t ∈ Icc 0 Real.pi) : Good κ lam (x + t * I) :=
  good_of_mem hκ hκ1 hl hl1 h hx (Or.inl ⟨by simp, by simpa using ht⟩)

theorem good_real {κ lam x : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : 0 < κ + lam) (hx : xc κ lam ≤ x) : Good κ lam x := by
  simpa using good_right (t := 0) hκ hκ1 hl hl1 h hx ⟨le_rfl, Real.pi_pos.le⟩

/-! ### The integral of the error -/

theorem norm_rp {κ lam : ℝ} {τ : ℂ} (h : τ ≠ 0) : ‖rp κ lam τ‖ = √‖pp κ lam τ‖ := by
  rw [← rp_sq κ lam h, norm_pow, Real.sqrt_sq (norm_nonneg _)]

theorem norm_gg_le {ħ κ lam Q r P : ℝ} {τ : ℂ} (hħ : 0 < ħ) (hq : ‖qq κ lam τ‖ ≤ Q) (hr0 : 0 < r)
    (hr : r ≤ ‖τ‖) (hP0 : 0 < P) (hP : P ≤ ‖pp κ lam τ‖) :
    ‖gg ħ κ lam τ‖ ≤ ħ * Q / (2 * r * √P) := by
  have hτ : τ ≠ 0 := norm_pos_iff.1 (hr0.trans_le hr)
  rw [gg, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_rp hτ, norm_real,
    Real.norm_of_nonneg hħ.le, Complex.norm_ofNat]
  have : 0 < √P := Real.sqrt_pos.2 hP0
  have := (norm_nonneg _).trans hq
  gcongr

/-- A power of the length makes the integral over the upper side converge. -/
theorem top_weight {κ lam w ε : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hw : 1 ≤ w) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    √(κ + lam) * (w * κ / 2) ^ ε ≤ √(w * κ + lam) := by
  have hu : 0 < w * κ / 2 := by positivity
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  have hwκ : κ ≤ w * κ := by nlinarith
  rcases le_total (w * κ / 2) 1 with h1 | h1
  · have := Real.rpow_le_one hu.le h1 (mul_nonneg hε (by norm_num) : 0 ≤ ε * ((2 : ℕ) : ℝ))
    nlinarith
  · have h2 : (w * κ / 2) ^ (ε * ((2 : ℕ) : ℝ)) ≤ (w * κ / 2) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
    rw [Real.rpow_one] at h2
    nlinarith

theorem integral_weight {ε X : ℝ} (hε : 0 < ε) (hX : 0 ≤ X) :
    IntervalIntegrable (fun x : ℝ => (1 + |x|) ^ (-1 - ε)) volume (-2) X ∧
      ∫ x in (-2 : ℝ)..X, (1 + |x|) ^ (-1 - ε) ≤ 2 + 1 / ε := by
  have hc : Continuous fun x : ℝ => (1 + |x|) ^ (-1 - ε) :=
    (continuous_const.add continuous_abs).rpow_const fun x =>
      Or.inl (by linarith [abs_nonneg x] : (0 : ℝ) < 1 + |x|).ne'
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-2) 0)
    (hc.intervalIntegrable 0 X)]
  have h1 : ∫ x in (-2 : ℝ)..0, (1 + |x|) ^ (-1 - ε) ≤ 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -2) (b := 0) (C := 1)
      (f := fun x : ℝ => (1 + |x|) ^ (-1 - ε)) fun x _ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by linarith)
    norm_num at this
    exact (le_abs_self _).trans this
  have h2 : ∫ x in (0 : ℝ)..X, (1 + |x|) ^ (-1 - ε) ≤ 1 / ε := by
    have e1 : ∫ x in (0 : ℝ)..X, (1 + |x|) ^ (-1 - ε) = ∫ x in (0 : ℝ)..X, (1 + x) ^ (-1 - ε) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hX] at hx
      simp only [abs_of_nonneg hx.1]
    rw [e1, intervalIntegral.integral_comp_add_left (fun u => u ^ (-1 - ε)), integral_rpow]
    · have h3 : (0 : ℝ) ≤ (1 + X) ^ (-ε) := by positivity
      rw [show -1 - ε + 1 = -ε by ring, add_zero, Real.one_rpow, div_neg, ← neg_div, neg_sub]
      gcongr
      linarith
    · right
      refine ⟨by linarith, ?_⟩
      rw [uIcc_of_le (by linarith)]
      intro h; linarith [h.1]
  linarith

set_option maxHeartbeats 1000000 in
/-- The two error integrals: over the path `C_X`, and over the segment `[X/4, X]`. -/
theorem err_bound : ∃ C ≥ 1, ∀ s κ lam : ℝ, 2 ≤ Real.log s → 0 < s → κ ∈ Icc (del s) 1 →
    0 ≤ lam → lam ≤ 1 →
    (∀ X ≥ xc κ lam, ∫ t in (0 : ℝ)..len X, ‖dpth X t * gg (1 / s) κ lam (pth X t)‖ ≤
      C * s⁻¹ * Real.log s ^ 3 * (√(κ + lam))⁻¹) ∧
    (∀ X, xc κ lam ≤ X / 4 → ∀ x ∈ Icc (X / 4) X, ‖gg (1 / s) κ lam x‖ ≤
      C * s⁻¹ * Real.log s ^ 3 * (√(κ + lam))⁻¹ / X) := by
  obtain ⟨c, hc, hp⟩ := pp_lower
  obtain ⟨C₀, hC₀, hq⟩ := qq_bound
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  refine ⟨9216 * C₀ / √c + 1, by linarith [show 0 < 9216 * C₀ / √c by positivity], ?_⟩
  intro s κ lam hs2 hs hκ hl hl1
  have hd : 0 < del s := Real.rpow_pos_of_pos hs _
  have hκ0 : 0 < κ := hd.trans_le hκ.1
  have hκ1 : κ ≤ 1 := hκ.2
  have h : 0 < κ + lam := by linarith
  set ℓ := Real.log s with hℓ
  have hdl : Real.log (del s) = -(8 / 5) * ℓ := by rw [del, Real.log_rpow hs]
  have hx10 := xc_ge h (by linarith)
  have hM : xc κ lam ≤ 16 * ℓ := by
    have h1 : Real.log (del s) ≤ Real.log (κ + lam) := Real.log_le_log hd (by linarith [hκ.1])
    rw [xc, one_div, Real.log_inv]
    linarith
  obtain ⟨p1, p2, p3⟩ := hp κ lam hκ0.le (by linarith) hl hl1 h
  obtain ⟨q1, q2, q3⟩ := hq κ lam (16 * ℓ) hκ0.le hκ1 hl hl1 h hM
  set Q := C₀ * (16 * ℓ) ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set σ := (√(κ + lam))⁻¹ with hσ
  have hsq : 0 < √(κ + lam) := Real.sqrt_pos.2 h
  have hσ0 : 0 < σ := inv_pos.2 hsq
  have hσ1 : 1 ≤ 2 * σ := by
    have : √(κ + lam) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [hσ, ← div_eq_mul_inv, le_div_iff₀ hsq]; linarith
  have hħ : 0 < 1 / s := by positivity
  have hscκ : √(c * (κ + lam)) = √c * √(κ + lam) := Real.sqrt_mul hc.le _
  have eC : 36 * (1 / s * Q * σ / √c * ℓ) ≤ (9216 * C₀ / √c + 1) * s⁻¹ * ℓ ^ 3 * σ := by
    have : 36 * (1 / s * Q * σ / √c * ℓ) = 9216 * C₀ / √c * s⁻¹ * ℓ ^ 3 * σ := by
      rw [hQ]; field_simp; ring
    rw [this]
    gcongr
    linarith
  -- a point to the right of `xc`
  have right (x : ℝ) (hx : xc κ lam ≤ x) (t : ℝ) (ht : t ∈ Icc 0 Real.pi) (r : ℝ) (hr : 0 < r)
      (hrx : r ≤ x) : ‖gg (1 / s) κ lam (x + t * I)‖ ≤ 1 / s * Q * σ / √c / (2 * r) := by
    have hx0 : 10 ≤ x := hx10.trans hx
    have h1 : r ≤ ‖(x : ℂ) + t * I‖ := by
      have := (le_abs_self _).trans (abs_re_le_norm ((x : ℂ) + t * I))
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at this
      linarith
    refine (norm_gg_le hħ (q3 x hx t ht) hr h1 (mul_pos hc h)
      (le_trans ?_ (p3 x hx t ht))).trans (le_of_eq ?_)
    · gcongr; nlinarith
    · rw [hscκ, hσ]; field_simp
  constructor
  · intro X hX
    have hX0 : 10 ≤ X := hx10.trans hX
    have cg : ContinuousOn (gg (1 / s) κ lam) (pathSet X) := fun τ hτ =>
      (continuousAt_gg (good_of_mem hκ0.le hκ1 hl hl1 h hX hτ)).continuousWithinAt
    rw [integral_norm_pth (by linarith) cg]
    have hpi := Real.pi_pos
    have hpi4 := Real.pi_le_four
    have hB : 0 < 1 / s * Q * σ / √c := by positivity
    have i1 : ∫ y in (0 : ℝ)..Real.pi, ‖gg (1 / s) κ lam (X + y * I)‖ ≤
        2 * (1 / s * Q * σ / √c) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
        (C := 1 / s * Q * σ / √c / (2 * 1)) (f := fun y : ℝ => ‖gg (1 / s) κ lam (X + y * I)‖)
        fun y hy => by
          rw [uIoc_of_le hpi.le] at hy
          rw [norm_norm]
          exact right X hX y (Ioc_subset_Icc_self hy) 1 one_pos (by linarith)
      refine ((le_abs_self _).trans this).trans ?_
      rw [sub_zero, abs_of_pos hpi]
      nlinarith
    have i3 : ∫ y in (0 : ℝ)..Real.pi, ‖gg (1 / s) κ lam (((-2 : ℝ) : ℂ) + y * I)‖ ≤
        2 * (1 / s * Q * σ / √c) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
        (C := 1 / s * Q * σ / √c / 2)
        (f := fun y : ℝ => ‖gg (1 / s) κ lam (((-2 : ℝ) : ℂ) + y * I)‖) fun y hy => by
          rw [uIoc_of_le hpi.le] at hy
          have hy' := Ioc_subset_Icc_self hy
          rw [norm_norm]
          have h1 : 2 ≤ ‖((-2 : ℝ) : ℂ) + y * I‖ := by
            have := abs_re_le_norm (((-2 : ℝ) : ℂ) + y * I)
            simpa using this
          refine (norm_gg_le hħ (q2 y hy') two_pos h1 hc (p2 y hy')).trans ?_
          calc 1 / s * Q / (2 * 2 * √c) = 1 / s * Q * 1 / √c / 4 := by field_simp; norm_num
            _ ≤ 1 / s * Q * (2 * σ) / √c / 4 := by gcongr
            _ = _ := by ring
      refine ((le_abs_self _).trans this).trans ?_
      rw [sub_zero, abs_of_pos hpi]
      nlinarith
    have hε : 0 < 1 / ℓ := by positivity
    have hκε : κ ^ (-(1 / ℓ)) ≤ 8 := by
      have h1 : κ ^ (-(1 / ℓ)) ≤ del s ^ (-(1 / ℓ)) :=
        Real.rpow_le_rpow_of_nonpos hd hκ.1 (by linarith)
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos hd, hdl,
        show -(8 / 5) * ℓ * -(1 / ℓ) = 8 / 5 by field_simp]
      have h3 := Real.exp_one_lt_d9
      have h4 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have h5 : Real.exp (8 / 5) ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
      nlinarith [Real.exp_pos 1]
    have i2 : ∫ x in (-2 : ℝ)..X, ‖gg (1 / s) κ lam (x + Real.pi * I)‖ ≤
        16 * (1 / s * Q * σ / √c) * (2 + ℓ) := by
      obtain ⟨w1, w2⟩ := integral_weight (X := X) hε (by linarith)
      have := intervalIntegral.norm_integral_le_of_norm_le (a := -2) (b := X)
        (f := fun x : ℝ => ‖gg (1 / s) κ lam (x + Real.pi * I)‖) (by linarith)
        (Eventually.of_forall fun x hx => ?_) (w1.const_mul (16 * (1 / s * Q * σ / √c)))
      · refine ((le_abs_self _).trans this).trans ?_
        rw [intervalIntegral.integral_const_mul]
        gcongr
        simpa using w2
      · rw [norm_norm]
        have hx' : -2 ≤ x := hx.1.le
        have hw : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
        have h1 : (1 + |x|) / 2 ≤ ‖(x : ℂ) + Real.pi * I‖ := by
          have a1 := abs_re_le_norm ((x : ℂ) + Real.pi * I)
          have a2 := (le_abs_self _).trans (abs_im_le_norm ((x : ℂ) + Real.pi * I))
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero, add_im, mul_im, zero_add] at a1 a2
          linarith [Real.pi_gt_three]
        have h2 : c * ((1 + |x|) * κ + lam) ≤ ‖pp κ lam (x + Real.pi * I)‖ := by
          refine le_trans ?_ (p1 x hx')
          have := Real.exp_pos (-x)
          gcongr
          linarith
        refine (norm_gg_le hħ (q1 x hx') (by linarith) h1 (by positivity) h2).trans ?_
        have h3 := top_weight hκ0 hκ1 hl hl1 hw hε.le
          (by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith)
        generalize 1 + |x| = w at *
        have hw0 : 0 < w := by linarith
        have h4 : (1 : ℝ) ≤ 2 * κ ^ (1 / ℓ) * 8 * 2⁻¹ := by
          rw [Real.rpow_neg hκ0.le] at hκε
          have := Real.rpow_pos_of_pos hκ0 (1 / ℓ)
          rw [inv_le_iff_one_le_mul₀ this] at hκε
          linarith
        have h5 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / ℓ) := by
          have := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
            (show 1 / ℓ ≤ 1 by rw [div_le_one (by linarith)]; linarith)
          rwa [Real.rpow_one] at this
        have h6 : √(κ + lam) * w ^ (1 / ℓ) ≤ 16 * √(w * κ + lam) := by
          have e1 : (w * κ / 2) ^ (1 / ℓ) = w ^ (1 / ℓ) * κ ^ (1 / ℓ) * (1 / 2) ^ (1 / ℓ) := by
            rw [← Real.mul_rpow hw0.le hκ0.le, ← Real.mul_rpow (by positivity) (by norm_num)]
            congr 1; ring
          rw [e1] at h3
          have a1 := Real.rpow_pos_of_pos hκ0 (1 / ℓ)
          have a2 := Real.rpow_pos_of_pos hw0 (1 / ℓ)
          have a3 : 1 / 16 ≤ κ ^ (1 / ℓ) * (1 / 2) ^ (1 / ℓ) := by nlinarith
          have a4 : 0 < √(κ + lam) * w ^ (1 / ℓ) := by positivity
          nlinarith
        have hwl : 0 < √(w * κ + lam) := Real.sqrt_pos.2 (by positivity)
        have h7 : w ^ (-1 - 1 / ℓ) = w⁻¹ * (w ^ (1 / ℓ))⁻¹ := by
          rw [Real.rpow_sub hw0, Real.rpow_neg_one, div_eq_mul_inv]
        rw [Real.sqrt_mul hc.le, h7, hσ]
        have a2 := Real.rpow_pos_of_pos hw0 (1 / ℓ)
        have h8 : 1 / √(w * κ + lam) ≤ 16 / (√(κ + lam) * w ^ (1 / ℓ)) := by
          rw [div_le_div_iff₀ hwl (by positivity)]; linarith
        calc 1 / s * Q / (2 * (w / 2) * (√c * √(w * κ + lam))) =
            1 / s * Q / √c * w⁻¹ * (1 / √(w * κ + lam)) := by field_simp
          _ ≤ 1 / s * Q / √c * w⁻¹ * (16 / (√(κ + lam) * w ^ (1 / ℓ))) := by gcongr
          _ = _ := by field_simp
    refine le_trans ?_ eC
    have : 0 ≤ 1 / s * Q * σ / √c * (ℓ - 2) := mul_nonneg hB.le (by linarith)
    nlinarith
  · intro X hX x hx
    have hX0 : 40 ≤ X := by linarith
    have h1 := right x (hX.trans hx.1) 0 ⟨le_rfl, Real.pi_pos.le⟩ (X / 4) (by linarith) hx.1
    rw [ofReal_zero, zero_mul, add_zero] at h1
    refine h1.trans ?_
    rw [le_div_iff₀ (by linarith)]
    refine le_trans ?_ eC
    have hB : 0 < 1 / s * Q * σ / √c := by positivity
    calc 1 / s * Q * σ / √c / (2 * (X / 4)) * X = 1 / s * Q * σ / √c * 2 := by field_simp; norm_num
      _ ≤ _ := by nlinarith

end NextOrder.Fourth.Gauss.G1
