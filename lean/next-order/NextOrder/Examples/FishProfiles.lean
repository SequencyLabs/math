module

public import NextOrder.Defs
public import NextOrder.Locality.CutDensity

/-!
# The radial profiles of the fish-eye and of its cut-offs (node X30)

* `profile_fish`: `W_∞ = 4/(1+|x|²)²` satisfies `|x|² W_∞(x) = 1 - tanh²(log |x|)`, so it has the
  profile `Lm = 1`, `U = artanh`, `u = 1/(1-ζ²)`, `Z = tanh`.
* `profile_fishR`: the potential `W_R = W_∞ exp(-(2/d) g(|x|²/R²))` of `ρ_R`, `R > 1`, has a profile
  with `Lm = 1` that agrees with the one of `W_∞` for `ζ ≤ y₁ = (R²-1)/(R²+1)`, is analytic for
  `ζ > y₁`, and satisfies `(1-ζ²) u(ζ) → 0` for `ζ → 1`.

*Proof of the second part.*  Let `s = e^{2t}/R²`, `w(t) = (1 - tanh² t) exp(-(2/d) g(s))`, so
`|x|² W_R(x) = w(log |x|)`.  `Z = tanh` for `t ≤ 0` and `Z = √(1-w)` for `t > 0`.  As `g = 0` on
`(-∞,1]`, `Z = tanh` for `t ≤ log R`.  For `t > 0`
`2 Z Z' = -w' = w (2 tanh t + p)`, `p(t) = (4/d) s g'(s) ≥ (4/d) g(s) ≥ 0`.  So `Z' > 0`, `Z` maps
the line onto `(-1,1)`, and with `u = U'`, `U = Z⁻¹`,
`(1-Z²) u(Z) = w/Z' = 2Z/(2 tanh t + p) → 0` for `t → ∞`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ}

namespace Ex

/-! ## The functions `tanh` and `artanh` -/

theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun t => (Real.cosh_pos t).ne'

theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have e : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine h.congr_deriv ?_
  have := (Real.cosh_pos t).ne'
  simp only [Pi.div_apply]
  field_simp

theorem one_sub_tanh_sq_pos (t : ℝ) : 0 < 1 - Real.tanh t ^ 2 := sub_pos.2 (Real.tanh_sq_lt_one t)

theorem hasDerivAt_artanh {ζ : ℝ} (hζ : ζ ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - ζ ^ 2)) ζ := by
  have h1 : 0 < 1 + ζ := by linarith [hζ.1]
  have h2 : 0 < 1 - ζ := by linarith [hζ.2]
  have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
      ((1 * (1 - ζ) - (1 + ζ) * (-1)) / (1 - ζ) ^ 2) ζ :=
    ((hasDerivAt_id ζ).const_add 1).div ((hasDerivAt_id ζ).const_sub 1) h2.ne'
  have hl := (hq.log (div_pos h1 h2).ne').const_mul (1 / 2)
  have he : Real.artanh =ᶠ[𝓝 ζ] fun y => 1 / 2 * Real.log ((1 + y) / (1 - y)) := by
    filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with y hy
    exact Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩
  refine (hl.congr_of_eventuallyEq he).congr_deriv ?_
  have h3 : 1 - ζ ^ 2 ≠ 0 := by
    have : 0 < (1 + ζ) * (1 - ζ) := mul_pos h1 h2
    nlinarith
  field_simp
  ring

theorem one_sub_tanh_log_sq {r : ℝ} (hr : 0 < r) :
    1 - Real.tanh (Real.log r) ^ 2 = r ^ 2 * (4 / (1 + r ^ 2) ^ 2) := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_log hr]
  field_simp
  ring

/-- `tanh (log R) = (R²-1)/(R²+1)`. -/
theorem tanh_log {R : ℝ} (hR : 0 < R) : Real.tanh (Real.log R) = (R ^ 2 - 1) / (R ^ 2 + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_log hR]
  field_simp

/-- X30.  The profile of the fish-eye. -/
theorem profile_fish :
    RadialProfile (fishW d) 1 Real.artanh (fun ζ => 1 / (1 - ζ ^ 2)) Real.tanh := by
  have hpos : ∀ ζ ∈ Ioo (-1 : ℝ) 1, 0 < 1 - ζ ^ 2 := fun ζ hζ => by
    nlinarith [mul_pos (by linarith [hζ.1] : 0 < 1 + ζ) (by linarith [hζ.2] : 0 < 1 - ζ)]
  refine ⟨one_pos, fun ζ hζ => hasDerivAt_artanh hζ, ?_, fun ζ hζ => ?_, fun t => ?_,
    Real.artanh_tanh, fun x hx => ?_⟩
  · exact continuousOn_const.div (by fun_prop) fun ζ hζ => (hpos ζ hζ).ne'
  · exact one_div_pos.2 (hpos ζ hζ)
  · exact ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩
  · rw [one_pow, one_sub_tanh_log_sq (norm_pos_iff.2 hx), fishW]

/-! ## A left inverse of a function with positive derivative -/

/-- A left inverse of `f` is as smooth as `f` at the points where `f' ≠ 0`. -/
theorem contDiffAt_of_leftInverse {n : WithTop ℕ∞} (hn : n ≠ 0) {f U : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ n f z) (hf' : deriv f z ≠ 0) (hU : ∀ t, U (f t) = t) :
    ContDiffAt ℝ n U (f z) := by
  have hd : HasDerivAt f (deriv f z) z := (hf.differentiableAt hn).hasDerivAt
  have hF : HasFDerivAt f (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hf') :
      ℝ →L[ℝ] ℝ) z := by
    convert hd.hasFDerivAt using 1
    ext; simp
  set e := hf.toOpenPartialHomeomorph f hF hn with he
  have hef : (e : ℝ → ℝ) = f := ContDiffAt.toOpenPartialHomeomorph_coe hf hF hn
  have hzs : z ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hf hF hn
  have hinv : ContDiffAt ℝ n e.symm (f z) := hf.to_localInverse hF hn
  refine hinv.congr_of_eventuallyEq ?_
  have ht : f z ∈ e.target := by rw [← hef]; exact e.map_source hzs
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  have h1 : f (e.symm y) = y := by rw [← hef]; exact e.right_inv hy
  have h2 := hU (e.symm y)
  rwa [h1] at h2

/-! ## The potential of `ρ_R` -/

section Cut

variable (d) (R : ℝ)

/-- `φ(t) = (2/d) g(e^{2t}/R²)`. -/
def cutPhi (t : ℝ) : ℝ := 2 / d * cutExponent (Real.exp (2 * t) / R ^ 2)

/-- `p = φ' = (4/d) s g'(s)`, `s = e^{2t}/R²`. -/
def cutSlope (t : ℝ) : ℝ :=
  4 / d * (Real.exp (2 * t) / R ^ 2 * Loc.cutDeriv 0 (Real.exp (2 * t) / R ^ 2))

/-- `w(t) = (1 - tanh² t) e^{-φ(t)}`, so that `|x|² W_R(x) = w(log |x|)`. -/
def cutW (t : ℝ) : ℝ := (1 - Real.tanh t ^ 2) * Real.exp (-cutPhi d R t)

/-- `Z`, the inverse of `U` in the profile of `W_R`. -/
def cutZ (t : ℝ) : ℝ := if t ≤ 0 then Real.tanh t else √(1 - cutW d R t)

variable {d} {R}

theorem cutW_log {x : Pos d} (hx : x ≠ 0) :
    ‖x‖ ^ 2 * fishWR d R x = cutW d R (Real.log ‖x‖) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : Real.exp (2 * Real.log ‖x‖) = ‖x‖ ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hr, pow_two]
  rw [cutW, cutPhi, e, one_sub_tanh_log_sq hr, fishWR, fishW, mul_assoc]

theorem hasDerivAt_cutPhi (t : ℝ) : HasDerivAt (cutPhi d R) (cutSlope d R t) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (2 * t) / R ^ 2)
      (Real.exp (2 * t) * (2 * 1) / R ^ 2) t :=
    (((hasDerivAt_id t).const_mul 2).exp).div_const _
  have h2 := (Loc.hasDerivAt_cutExponent (Real.exp (2 * t) / R ^ 2)).comp t h1
  refine (h2.const_mul (2 / (d : ℝ))).congr_deriv ?_
  rw [cutSlope]; ring

theorem hasDerivAt_cutW (t : ℝ) :
    HasDerivAt (cutW d R) (-(cutW d R t * (2 * Real.tanh t + cutSlope d R t))) t := by
  have h1 : HasDerivAt (fun t => 1 - Real.tanh t ^ 2)
      (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2))) t :=
    (((hasDerivAt_tanh t).pow 2).const_sub 1).congr_deriv (by norm_num)
  refine (h1.mul (hasDerivAt_cutPhi t).neg.exp).congr_deriv ?_
  simp only [cutW, Pi.neg_apply]
  ring

theorem cutPhi_nonneg (t : ℝ) : 0 ≤ cutPhi d R t :=
  mul_nonneg (by positivity) (Loc.cutExponent_nonneg (by positivity))

theorem cutExponent_le_mul_cutDeriv {s : ℝ} (hs : 0 ≤ s) :
    cutExponent s ≤ s * Loc.cutDeriv 0 s := by
  rcases le_or_gt s 1 with h | h
  · simp [cutExponent, Loc.cutDeriv, expNegInvGlue, h]
  · have hv : 0 < (s - 1)⁻¹ := inv_pos.2 (by linarith)
    rw [Loc.cutExponent_eq, Loc.cutDeriv]
    refine mul_le_mul_of_nonneg_left ?_ hs
    refine le_mul_of_one_le_left (expNegInvGlue.nonneg _) ?_
    simp only [Loc.cutPoly, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_pow]
    nlinarith

theorem le_cutSlope (t : ℝ) :
    4 / d * cutExponent (Real.exp (2 * t) / R ^ 2) ≤ cutSlope d R t :=
  mul_le_mul_of_nonneg_left (cutExponent_le_mul_cutDeriv (by positivity)) (by positivity)

theorem cutSlope_nonneg (t : ℝ) : 0 ≤ cutSlope d R t :=
  (mul_nonneg (by positivity) (Loc.cutExponent_nonneg (by positivity))).trans (le_cutSlope t)

theorem cutPhi_eq_zero (hR : 1 < R) {t : ℝ} (ht : t ≤ Real.log R) : cutPhi d R t = 0 := by
  have h0 : 0 < R := by linarith
  have h : Real.exp (2 * t) / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), two_mul, Real.exp_add, ← pow_two]
    exact pow_le_pow_left₀ (Real.exp_pos t).le ((Real.le_log_iff_exp_le h0).1 ht) 2
  simp [cutPhi, cutExponent, h]

theorem cutW_pos (t : ℝ) : 0 < cutW d R t := mul_pos (one_sub_tanh_sq_pos t) (Real.exp_pos _)

theorem cutW_le (t : ℝ) : cutW d R t ≤ 1 - Real.tanh t ^ 2 :=
  mul_le_of_le_one_right (one_sub_tanh_sq_pos t).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (cutPhi_nonneg t)))

theorem cutW_eq (hR : 1 < R) {t : ℝ} (ht : t ≤ Real.log R) :
    cutW d R t = 1 - Real.tanh t ^ 2 := by
  rw [cutW, cutPhi_eq_zero hR ht, neg_zero, Real.exp_zero, mul_one]

theorem tanh_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 ht) (Real.cosh_pos t)

theorem one_sub_cutW_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - cutW d R t := by
  have := cutW_le (d := d) (R := R) t
  have := pow_pos (tanh_pos ht) 2
  linarith

theorem cutZ_eq_tanh (hR : 1 < R) {t : ℝ} (ht : t ≤ Real.log R) :
    cutZ d R t = Real.tanh t := by
  unfold cutZ
  split_ifs with h
  · rfl
  · rw [cutW_eq hR ht, sub_sub_cancel, Real.sqrt_sq (tanh_pos (not_le.1 h)).le]

theorem cutZ_eq_sqrt {t : ℝ} (ht : 0 < t) : cutZ d R t = √(1 - cutW d R t) :=
  ite_eq_right (not_le.2 ht)

theorem cutZ_pos {t : ℝ} (ht : 0 < t) : 0 < cutZ d R t := by
  rw [cutZ_eq_sqrt ht]; exact Real.sqrt_pos.2 (one_sub_cutW_pos ht)

theorem cutZ_sq (hR : 1 < R) (t : ℝ) : cutZ d R t ^ 2 = 1 - cutW d R t := by
  rcases le_or_gt t 0 with h | h
  · have ht : t ≤ Real.log R := h.trans (Real.log_pos hR).le
    rw [cutZ_eq_tanh hR ht, cutW_eq hR ht]; ring
  · rw [cutZ_eq_sqrt h, Real.sq_sqrt (one_sub_cutW_pos h).le]

theorem tanh_le_cutZ (t : ℝ) : Real.tanh t ≤ cutZ d R t := by
  unfold cutZ
  split_ifs with h
  · exact le_rfl
  · exact Real.le_sqrt_of_sq_le (by linarith [cutW_le (d := d) (R := R) t])

theorem cutZ_mem (hR : 1 < R) (t : ℝ) : cutZ d R t ∈ Ioo (-1 : ℝ) 1 := by
  refine abs_lt.1 ?_
  rw [← sq_lt_one_iff_abs_lt_one, cutZ_sq hR]
  linarith [cutW_pos (d := d) (R := R) t]

/-! ### Smoothness and derivative of `Z` -/

theorem contDiff_cutExponent : ContDiff ℝ ∞ cutExponent := by
  rw [show cutExponent = fun s => s * expNegInvGlue (s - 1) from funext Loc.cutExponent_eq]
  exact contDiff_id.mul ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const))

theorem contDiffAt_cutZ (hR : 1 < R) {n : WithTop ℕ∞} {t : ℝ}
    (h : Real.log R ≤ t → ContDiffAt ℝ n cutExponent (Real.exp (2 * t) / R ^ 2)) :
    ContDiffAt ℝ n (cutZ d R) t := by
  rcases lt_or_ge t (Real.log R) with ht | ht
  · refine contDiff_tanh.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact cutZ_eq_tanh hR (le_of_lt hs)
  · have h0 : 0 < t := (Real.log_pos hR).trans_le ht
    have e : ContDiffAt ℝ n (fun t : ℝ => Real.exp (2 * t) / R ^ 2) t :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const _).contDiffAt
    have h1 : ContDiffAt ℝ n (cutPhi d R) t :=
      contDiffAt_const.mul (ContDiffAt.comp t (g := cutExponent) (h ht) e)
    have h2 : ContDiffAt ℝ n (cutW d R) t :=
      (contDiffAt_const.sub (contDiff_tanh.contDiffAt.pow 2)).mul h1.neg.exp
    refine ((contDiffAt_const.sub h2).sqrt (one_sub_cutW_pos h0).ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h0] with s hs
    exact cutZ_eq_sqrt hs

theorem contDiffAt_cutZ_one (hR : 1 < R) (t : ℝ) : ContDiffAt ℝ 1 (cutZ d R) t :=
  contDiffAt_cutZ hR fun _ => (contDiff_cutExponent.of_le (by exact_mod_cast le_top)).contDiffAt

/-- `Z` is analytic for `t > log R`. -/
theorem contDiffAt_cutZ_omega (hR : 1 < R) {t : ℝ} (ht : Real.log R < t) :
    ContDiffAt ℝ ω (cutZ d R) t := by
  refine contDiffAt_cutZ hR fun _ => ?_
  have h0 : 0 < R := by linarith
  have hs : 1 < Real.exp (2 * t) / R ^ 2 := by
    rw [one_lt_div (by positivity), two_mul, Real.exp_add, ← pow_two]
    exact pow_lt_pow_left₀ ((Real.log_lt_iff_lt_exp h0).1 ht) h0.le two_ne_zero
  have h1 : ContDiffAt ℝ ω (fun s : ℝ => s * Real.exp (-1 / (s - 1)))
      (Real.exp (2 * t) / R ^ 2) :=
    contDiffAt_id.mul (contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const)
      (sub_ne_zero.2 hs.ne')).exp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with s h
  rw [cutExponent, ite_eq_right (not_le.2 h)]

/-- `2 Z Z' = w (2 tanh t + p)`. -/
theorem two_mul_cutZ_mul_deriv (hR : 1 < R) (t : ℝ) :
    2 * cutZ d R t * deriv (cutZ d R) t =
      cutW d R t * (2 * Real.tanh t + cutSlope d R t) := by
  have h1 := ((contDiffAt_cutZ_one (d := d) hR t).differentiableAt one_ne_zero).hasDerivAt
  have h2 : HasDerivAt (fun s => cutZ d R s ^ 2) (2 * cutZ d R t * deriv (cutZ d R) t) t :=
    (h1.pow 2).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun s => cutZ d R s ^ 2)
      (- -(cutW d R t * (2 * Real.tanh t + cutSlope d R t))) t :=
    ((hasDerivAt_cutW t).const_sub 1).congr_of_eventuallyEq (.of_forall (cutZ_sq hR))
  rw [h2.unique h3, neg_neg]

theorem deriv_cutZ_pos (hR : 1 < R) (t : ℝ) : 0 < deriv (cutZ d R) t := by
  rcases le_or_gt t 0 with ht | ht
  · have h : cutZ d R =ᶠ[𝓝 t] Real.tanh := by
      filter_upwards [Iio_mem_nhds (ht.trans_lt (Real.log_pos hR))] with s hs
      exact cutZ_eq_tanh hR (le_of_lt hs)
    rw [h.deriv_eq, (hasDerivAt_tanh t).deriv]
    exact one_sub_tanh_sq_pos t
  · have h1 := two_mul_cutZ_mul_deriv (d := d) hR t
    have h2 : 0 < cutW d R t * (2 * Real.tanh t + cutSlope d R t) :=
      mul_pos (cutW_pos t) (by linarith [tanh_pos ht, cutSlope_nonneg (d := d) (R := R) t])
    rw [← h1] at h2
    exact (mul_pos_iff_of_pos_left (mul_pos two_pos (cutZ_pos ht))).1 h2

theorem strictMono_cutZ (hR : 1 < R) : StrictMono (cutZ d R) :=
  strictMono_of_deriv_pos (deriv_cutZ_pos hR)

theorem range_cutZ (hR : 1 < R) : range (cutZ d R) = Ioo (-1 : ℝ) 1 := by
  refine subset_antisymm (range_subset_iff.2 (cutZ_mem hR)) fun ζ hζ => ?_
  have hc : Continuous (cutZ d R) :=
    continuous_iff_continuousAt.2 fun t => (contDiffAt_cutZ_one hR t).continuousAt
  have h1 : cutZ d R (min (Real.artanh ζ) 0) ≤ ζ := by
    rw [cutZ_eq_tanh hR ((min_le_right _ _).trans (Real.log_pos hR).le)]
    refine le_trans ?_ (Real.tanh_artanh hζ).le
    exact (strictMono_of_deriv_pos fun t => by
      rw [(hasDerivAt_tanh t).deriv]; exact one_sub_tanh_sq_pos t).monotone (min_le_left _ _)
  have h2 : ζ ≤ cutZ d R (Real.artanh ζ) := (Real.tanh_artanh hζ).ge.trans (tanh_le_cutZ _)
  exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h1⟩ ⟨_, h2⟩

/-! ### The profile -/

/-- X30.  The profile of the potential of `ρ_R`. -/
theorem profile_fishR (hd : 2 ≤ d) {R : ℝ} (hR : 1 < R) : ∃ U u Z : ℝ → ℝ,
    RadialProfile (fishWR d R) 1 U u Z ∧
    (∀ ζ ∈ Ioc (-1) ((R ^ 2 - 1) / (R ^ 2 + 1)), u ζ = 1 / (1 - ζ ^ 2) ∧ U ζ = Real.artanh ζ) ∧
    (∀ ζ ∈ Ioo ((R ^ 2 - 1) / (R ^ 2 + 1)) 1, AnalyticAt ℝ u ζ) ∧
    Tendsto (fun ζ => (1 - ζ ^ 2) * u ζ) (𝓝[<] 1) (𝓝 0) := by
  have hR0 : 0 < R := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmono := strictMono_cutZ (d := d) hR
  set Z := cutZ d R with hZ
  set U : ℝ → ℝ := Function.invFun Z with hU
  have hUZ : ∀ t, U (Z t) = t := Function.leftInverse_invFun hmono.injective
  have hZU : ∀ ζ ∈ Ioo (-1 : ℝ) 1, Z (U ζ) = ζ := fun ζ hζ => by
    rw [← range_cutZ (d := d) hR] at hζ
    obtain ⟨t, rfl⟩ := hζ
    exact congrArg Z (hUZ t)
  have hUd1 : ∀ t, ContDiffAt ℝ 1 U (Z t) := fun t =>
    contDiffAt_of_leftInverse one_ne_zero (contDiffAt_cutZ_one hR t) (deriv_cutZ_pos hR t).ne' hUZ
  have hUd : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt U (deriv U ζ) ζ := fun ζ hζ => by
    have := (hUd1 (U ζ)).differentiableAt one_ne_zero
    rw [hZU ζ hζ] at this
    exact this.hasDerivAt
  have huZ : ∀ t, deriv U (Z t) * deriv Z t = 1 := fun t => by
    have e1 := (hUd (Z t) (cutZ_mem hR t)).comp t
      ((contDiffAt_cutZ_one (d := d) hR t).differentiableAt one_ne_zero).hasDerivAt
    have e2 : HasDerivAt (U ∘ Z) 1 t :=
      (hasDerivAt_id t).congr_of_eventuallyEq (.of_forall hUZ)
    exact e1.unique e2
  have hy : Z (Real.log R) = (R ^ 2 - 1) / (R ^ 2 + 1) := by
    rw [hZ, cutZ_eq_tanh hR le_rfl, tanh_log hR0]
  have hy1 : (R ^ 2 - 1) / (R ^ 2 + 1) < 1 := by rw [← hy]; exact (cutZ_mem hR _).2
  have hUe : ∀ ζ ∈ Ioc (-1) ((R ^ 2 - 1) / (R ^ 2 + 1)), U ζ = Real.artanh ζ := fun ζ hζ => by
    have h1 : ζ ∈ Ioo (-1 : ℝ) 1 := ⟨hζ.1, hζ.2.trans_lt hy1⟩
    have h2 : U ζ ≤ Real.log R := by
      rw [← hmono.le_iff_le, hZU ζ h1, hy]; exact hζ.2
    have h3 := hZU ζ h1
    rw [hZ, cutZ_eq_tanh hR h2] at h3
    rw [← h3, Real.artanh_tanh, h3]
  refine ⟨U, deriv U, Z, ⟨one_pos, hUd, ?_, fun ζ hζ => ?_, cutZ_mem hR, hUZ, fun x hx => ?_⟩,
    fun ζ hζ => ⟨?_, hUe ζ hζ⟩, fun ζ hζ => ?_, ?_⟩
  · refine ContDiffOn.continuousOn_deriv_of_isOpen (n := 1) (fun ζ hζ => ?_) isOpen_Ioo le_rfl
    have := hUd1 (U ζ)
    rw [hZU ζ hζ] at this
    exact this.contDiffWithinAt
  · have h := huZ (U ζ)
    rw [hZU ζ hζ] at h
    exact pos_of_mul_pos_left (h ▸ one_pos) (deriv_cutZ_pos hR _).le
  · rw [cutW_log hx, hZ, cutZ_sq hR]; ring
  · have h1 : ζ ∈ Ioo (-1 : ℝ) 1 := ⟨hζ.1, hζ.2.trans_lt hy1⟩
    have h2 : HasDerivWithinAt U (1 / (1 - ζ ^ 2)) (Iic ζ) ζ := by
      refine (hasDerivAt_artanh h1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hUe ζ hζ)
      filter_upwards [Ioc_mem_nhdsLE hζ.1] with y hy
      exact hUe y ⟨hy.1, hy.2.trans hζ.2⟩
    exact (uniqueDiffWithinAt_Iic ζ).eq_deriv _ (hUd ζ h1).hasDerivWithinAt h2
  · have h1 : ζ ∈ Ioo (-1 : ℝ) 1 := ⟨by
      rw [← hy] at hζ; exact (cutZ_mem hR (Real.log R)).1.trans hζ.1, hζ.2⟩
    have h2 : Real.log R < U ζ := by
      rw [← hmono.lt_iff_lt, hZU ζ h1, hy]; exact hζ.1
    have h3 : ContDiffAt ℝ ω U (Z (U ζ)) := contDiffAt_of_leftInverse (by simp)
      (contDiffAt_cutZ_omega hR h2) (deriv_cutZ_pos hR _).ne' hUZ
    rw [hZU ζ h1] at h3
    exact h3.analyticAt.deriv
  · have hT : Tendsto U (𝓝[<] 1) atTop := by
      refine tendsto_atTop.2 fun T => ?_
      filter_upwards [Ioo_mem_nhdsLT (cutZ_mem (d := d) hR T).2] with ζ hζ
      have h1 : ζ ∈ Ioo (-1 : ℝ) 1 := ⟨(cutZ_mem hR T).1.trans hζ.1, hζ.2⟩
      rw [← hmono.le_iff_le, hZU ζ h1]
      exact hζ.1.le
    have hexp : Tendsto (fun t : ℝ => 4 / d * (Real.exp (2 * t) / R ^ 2 - 2)) atTop atTop :=
      ((tendsto_atTop_add_const_right _ (-2) ((Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop two_pos)).atTop_div_const (by positivity))).const_mul_atTop
          (by positivity : (0 : ℝ) < 4 / d))
    have hlim : Tendsto (fun ζ => 2 / (4 / d * (Real.exp (2 * U ζ) / R ^ 2 - 2))) (𝓝[<] 1)
        (𝓝 0) := (hexp.comp hT).const_div_atTop 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with ζ hζ
      have h := huZ (U ζ)
      rw [hZU ζ hζ] at h
      have h2 : 0 < deriv U ζ := pos_of_mul_pos_left (h ▸ one_pos) (deriv_cutZ_pos hR _).le
      refine mul_nonneg ?_ h2.le
      nlinarith [mul_pos (by linarith [hζ.1] : 0 < 1 + ζ) (by linarith [hζ.2] : 0 < 1 - ζ)]
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1), hT.eventually_gt_atTop 0,
        (hexp.comp hT).eventually_gt_atTop 0] with ζ hζ ht hq
      have h1 := huZ (U ζ)
      have h2 := two_mul_cutZ_mul_deriv (d := d) hR (U ζ)
      have h3 := cutZ_sq (d := d) hR (U ζ)
      have h4 := le_cutSlope (d := d) (R := R) (U ζ)
      have h5 := Loc.sub_two_le_cutExponent
        (by positivity : 0 ≤ Real.exp (2 * U ζ) / R ^ 2)
      have h6 : 4 / d * (Real.exp (2 * U ζ) / R ^ 2 - 2) ≤ cutSlope d R (U ζ) :=
        (mul_le_mul_of_nonneg_left h5 (by positivity)).trans h4
      have h7 := tanh_pos ht
      rw [← hZ, hZU ζ hζ] at h2 h3
      rw [hZU ζ hζ] at h1
      simp only [Function.comp_apply] at hq
      rw [le_div_iff₀ hq]
      have h8 : (1 - ζ ^ 2) * deriv U ζ * (2 * Real.tanh (U ζ) + cutSlope d R (U ζ)) = 2 * ζ := by
        rw [h3, sub_sub_cancel, mul_right_comm, ← h2, mul_assoc, mul_comm (deriv Z _), h1, mul_one]
      have h9 : 0 < deriv U ζ := pos_of_mul_pos_left (h1 ▸ one_pos) (deriv_cutZ_pos hR _).le
      have h10 : 0 ≤ (1 - ζ ^ 2) * deriv U ζ := by
        rw [h3, sub_sub_cancel]; exact (mul_pos (cutW_pos _) h9).le
      calc (1 - ζ ^ 2) * deriv U ζ * (4 / d * (Real.exp (2 * U ζ) / R ^ 2 - 2))
          ≤ (1 - ζ ^ 2) * deriv U ζ * (2 * Real.tanh (U ζ) + cutSlope d R (U ζ)) :=
            mul_le_mul_of_nonneg_left (by linarith) h10
        _ = 2 * ζ := h8
        _ ≤ 2 := by linarith [hζ.2]

end Cut

end Ex

end NextOrder
