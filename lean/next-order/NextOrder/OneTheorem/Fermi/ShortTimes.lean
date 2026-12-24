module

public import NextOrder.OneTheorem.Stub.B4
public import NextOrder.OneTheorem.Stub.B7
public import NextOrder.Assembly.Calculus
public import NextOrder.Op.Group
public import NextOrder.Op.PointVec
public import NextOrder.Profile.Kernel
public import Kinetic.Lower.PatchBound

/-!
# Lemma 9, first part: kernels, quadratic forms, and short times (package C6)

* `exists_band`: a function `w ∈ C_c^∞(ℝ;ℂ)` with `w(-t) = conj w(t)` is the transform `f^` of a
  real function `f`; `band_sq`, `hatR_sq_eq_zero`: `Q²` is band limited, with twice the band.
* `exists_short`, `short_window`: the part `f` of `q` that belongs to the times `|t| ≤ τ` satisfies
  `|f(s)| ≤ C min(τ, 1/|s|)`; so the windows of `f²` have a sum that tends to `0` for `τ → 0`.
* `bd_inner`, `bd_wker`: `∫ |F(H/h)(x,y)|² dy ≤ sup|χ|² dens(F²(H/h))(x)`.
* `frm`, `abs_frm_le`: quadratic forms on `L²(B_R;ℝ)` and Schur's test in the form (C6.1) of
  `notes/onetheorem/LEAN-ROUTE.md`.
* `Setup`, `Setup.window`: the data of Lemma 9, and windows with a constant that depends neither on
  the window nor on the potential `V`.
* `Setup.short`: **short times do not matter.**
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Topology Set Complex
open Kinetic (Pos fourierMul)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper.C6

/-! ## 1. Functions on the line -/

theorem norm_osc (r : ℝ) : ‖cexp (I * ((r : ℝ) : ℂ))‖ = 1 := by
  rw [mul_comm, norm_exp_ofReal_mul_I]

/-- A function `w ∈ C_c^∞` with `w(-t) = conj w(t)` is the transform of a real function. -/
theorem exists_band {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : ∀ t, w (-t) = conj (w t)) : ∃ f : ℝ → ℝ,
      (∀ e : ℝ, (f e : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t, w t * cexp (I * ((t * e : ℝ) : ℂ))) ∧
      Band f ∧ Rapid f ∧ ∀ t, hatR f t = w t := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨g, hg⟩ := Op.exists_schwartz_osc hw hc
  have hr : ∀ e : ℝ, conj (∫ t, w t * cexp (I * ((t * e : ℝ) : ℂ))) =
      ∫ t, w t * cexp (I * ((t * e : ℝ) : ℂ)) := fun e => by
    rw [← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t => ?_)
    beta_reduce
    rw [map_mul, hs, conj_conj, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal]
    congr 2
    push_cast
    ring
  have hf : ∀ e : ℝ, ((((2 * Real.pi : ℂ)⁻¹ * g e).re : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t, w t * cexp (I * ((t * e : ℝ) : ℂ)) := fun e => by
    rw [← hg]
    refine conj_eq_iff_re.1 ?_
    rw [map_mul, hg, hr, map_inv₀, map_mul, conj_ofReal, map_ofNat]
  have hcont : Continuous fun e : ℝ => ((2 * Real.pi : ℂ)⁻¹ * g e).re :=
    continuous_re.comp (continuous_const.mul g.continuous)
  have hn : ∀ e : ℝ, |((2 * Real.pi : ℂ)⁻¹ * g e).re| ≤ ‖(2 * Real.pi : ℂ)⁻¹‖ * ‖g e‖ := fun e =>
    (abs_re_le_norm _).trans (norm_mul _ _).le
  have hh : ∀ t, hatR (fun e : ℝ => ((2 * Real.pi : ℂ)⁻¹ * g e).re) t = w t := by
    intro t
    let F : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hw
    have h1 : ∀ e : ℝ, ((((2 * Real.pi : ℂ)⁻¹ * g e).re : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * 𝓕⁻ (F : ℝ → ℂ) ((2 * Real.pi)⁻¹ * e) := by
      intro e
      rw [hf, Real.fourierInv_eq']
      congr 1
      refine integral_congr_ae (.of_forall fun t => ?_)
      change _ = cexp _ * w t
      dsimp only
      rw [mul_comm]
      congr 2
      change _ = ((2 * Real.pi * (((2 * Real.pi)⁻¹ * e) * t) : ℝ) : ℂ) * I
      rw [mul_comm]
      congr 2
      field_simp
    have h2 : 𝓕 (𝓕⁻ (F : ℝ → ℂ)) t = w t := by
      rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
        FourierTransform.fourier_fourierInv_eq]
      rfl
    rw [← h2, Real.fourier_real_eq_integral_exp_smul, hatR]
    have h3 := Measure.integral_comp_mul_left
      (fun u : ℝ => cexp (((-2 * Real.pi * u * t : ℝ) : ℂ) * I) • 𝓕⁻ (F : ℝ → ℂ) u) (2 * Real.pi)⁻¹
    rw [inv_inv, abs_of_pos (by positivity)] at h3
    rw [← inv_smul_smul₀ (by positivity : (2 * Real.pi) ≠ 0)
      (∫ u : ℝ, cexp (((-2 * Real.pi * u * t : ℝ) : ℂ) * I) • 𝓕⁻ (F : ℝ → ℂ) u), ← h3,
      ← integral_smul]
    refine integral_congr_ae (.of_forall fun e => ?_)
    dsimp only
    rw [h1, smul_eq_mul, Complex.real_smul]
    push_cast
    rw [show (-2 * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * e) * t) * I =
      -(I * t * e) by field_simp]
    ring
  refine ⟨fun e => ((2 * Real.pi : ℂ)⁻¹ * g e).re, hf, ⟨hcont, fun n => ?_, ?_⟩, fun n => ?_, hh⟩
  · refine ((g.integrable_pow_mul volume n).const_mul ‖(2 * Real.pi : ℂ)⁻¹‖).mono'
      ((continuous_abs.pow n).mul hcont.abs).aestronglyMeasurable (.of_forall fun e => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hn e) (by positivity)
  · rw [funext hh]; exact hc
  · obtain ⟨A, hA, h⟩ := Op.osc_decay hw hc n
    refine ⟨‖(2 * Real.pi : ℂ)⁻¹‖ * A, fun e => ?_⟩
    have h1 := h e
    rw [← hg, ← div_eq_mul_inv, le_div_iff₀' (by positivity)] at h1
    calc _ ≤ (1 + |e|) ^ n * (‖(2 * Real.pi : ℂ)⁻¹‖ * ‖g e‖) := by gcongr; exact hn e
      _ = ‖(2 * Real.pi : ℂ)⁻¹‖ * ((1 + |e|) ^ n * ‖g e‖) := by ring
      _ ≤ _ := by gcongr

theorem hatR_neg (f : ℝ → ℝ) (t : ℝ) : hatR f (-t) = conj (hatR f t) := by
  rw [hatR, hatR, ← integral_conj]
  refine integral_congr_ae (.of_forall fun e => ?_)
  beta_reduce
  rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_neg, map_mul, map_mul, conj_I, conj_ofReal,
    conj_ofReal]
  congr 2
  push_cast
  ring

/-- The transform of `Q²` is a convolution; so its support is at most twice as large. -/
theorem hatR_sq_eq_zero {Q : ℝ → ℝ} (hQ : Band Q) {T : ℝ} (h0 : ∀ t, T / 2 ≤ |t| → hatR Q t = 0)
    {t : ℝ} (ht : T ≤ |t|) : hatR (fun s => Q s ^ 2) t = 0 := by
  have h1 : ∀ e : ℝ, ((Q e ^ 2 : ℝ) : ℂ) * cexp (-(I * t * e)) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ s, hatR Q s * ((Q e : ℂ) * cexp (-(I * (t - s : ℝ) * e))) := fun e => by
    rw [sq, ofReal_mul]
    nth_rw 2 [Op.band_inversion hQ e]
    rw [show ∀ a b c d : ℂ, a * (b * c) * d = b * (a * d * c) by intros; ring,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun s => ?_)
    beta_reduce
    rw [show ∀ a b c d : ℂ, a * b * (c * d) = c * (a * (b * d)) by intros; ring,
      ← Complex.exp_add]
    congr 3
    push_cast
    ring
  have hi : Integrable (hatR Q) := hQ.continuous_hatR.integrable_of_hasCompactSupport hQ.compact
  have h2 : Integrable (Function.uncurry fun (e s : ℝ) =>
      hatR Q s * ((Q e : ℂ) * cexp (-(I * (t - s : ℝ) * e)))) (volume.prod volume) := by
    refine ((hQ.integrable.ofReal (𝕜 := ℂ)).mul_prod hi).norm.mono' ?_ (.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have h3 := hQ.continuous_hatR
      have h4 := hQ.cont
      simp only [Function.uncurry_def]
      fun_prop
    · simp only [Function.uncurry_def]
      rw [norm_mul, norm_mul, norm_mul]
      have : ‖cexp (-(I * (t - p.2 : ℝ) * p.1))‖ = 1 := by
        rw [show -(I * (t - p.2 : ℝ) * p.1) = I * ((-((t - p.2) * p.1) : ℝ) : ℂ) by push_cast; ring,
          norm_osc]
      rw [this, mul_one, mul_comm]
      rfl
  rw [hatR]
  simp_rw [h1]
  rw [integral_const_mul, integral_integral_swap h2]
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun s => ?_))
  beta_reduce
  rw [integral_const_mul]
  change hatR Q s * hatR Q (t - s) = 0
  rcases le_or_gt (T / 2) |s| with h | h
  · rw [h0 s h, zero_mul]
  · rw [h0 (t - s) ?_, mul_zero]
    have := abs_sub_abs_le_abs_sub t s
    linarith

theorem rapid_mul {f g : ℝ → ℝ} (hf : Rapid f) (hg : Rapid g) : Rapid fun s => f s * g s := by
  intro n
  obtain ⟨A, hA⟩ := hf n
  obtain ⟨B, hB⟩ := hg 0
  have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ (1 + |(0 : ℝ)|) ^ n * |f 0|).trans (hA 0)
  refine ⟨A * B, fun s => ?_⟩
  have h1 := hA s
  have h2 := hB s
  rw [pow_zero, one_mul] at h2
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul h1 h2 (abs_nonneg _) hA0

theorem rapid_sq {f : ℝ → ℝ} (hf : Rapid f) : Rapid fun s => f s ^ 2 := by
  simpa only [_root_.sq] using rapid_mul hf hf

/-- `Q²` is band limited. -/
theorem band_sq {Q : ℝ → ℝ} (hQ : Band Q) (hR : Rapid Q) {T : ℝ}
    (h0 : ∀ t, T / 2 ≤ |t| → hatR Q t = 0) : Band fun s => Q s ^ 2 where
  cont := hQ.cont.pow 2
  moments n := by
    obtain ⟨A, hA⟩ := hR 0
    refine ((hQ.moments n).mul_const A).mono'
      ((continuous_abs.pow n).mul (hQ.cont.pow 2).abs).aestronglyMeasurable (.of_forall fun e => ?_)
    have h1 := hA e
    rw [pow_zero, one_mul] at h1
    rw [Real.norm_of_nonneg (by positivity), abs_pow, _root_.sq, mul_assoc]
    gcongr
  compact := HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => by
    refine hatR_sq_eq_zero hQ h0 ?_
    by_contra h
    exact ht (abs_le.1 (not_le.1 h).le)

/-! ## 2. Short and long times -/

/-- `0` for `t ≤ 1/2`, `1` for `t ≥ 1`. -/
def th (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

/-- An even function in `C_c^∞(-1,1)`, equal to `1` near `0`. -/
def ch (t : ℝ) : ℝ := 1 - th t - th (-t)

theorem contDiff_th : ContDiff ℝ ∞ th :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_ch : ContDiff ℝ ∞ ch :=
  (contDiff_const.sub contDiff_th).sub (contDiff_th.comp contDiff_neg)

theorem th_of_le {t : ℝ} (h : t ≤ 1 / 2) : th t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem th_of_ge {t : ℝ} (h : 1 ≤ t) : th t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem ch_neg (t : ℝ) : ch (-t) = ch t := by rw [ch, ch, neg_neg]; ring

theorem ch_eq_zero {t : ℝ} (h : 1 ≤ |t|) : ch t = 0 := by
  rcases le_abs.1 h with h | h
  · rw [ch, th_of_ge h, th_of_le (by linarith)]; ring
  · rw [ch, th_of_ge h, th_of_le (by linarith)]; ring

theorem hasCompactSupport_ch : HasCompactSupport ch :=
  HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun t ht => ch_eq_zero <| by
    by_contra h
    exact ht (abs_le.1 (not_le.1 h).le)

/-- **The part of `q` that belongs to the times `|t| ≤ τ`** is at most `C min(τ, 1/|s|)`, with one
constant for all `τ ≤ 1`. -/
theorem exists_short {q : ℝ → ℝ} (hq : Band q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
    ∃ f : ℝ → ℝ, Band f ∧ Rapid f ∧ (∀ t, hatR f t = hatR q t * ch (t / τ)) ∧
      ∀ s, |f s| ≤ C * τ ∧ |s| * |f s| ≤ C := by
  set w := hatR q with hw
  have hws : ContDiff ℝ ∞ w := hq.contDiff_hatR
  have hwc : HasCompactSupport w := hq.compact
  have hw' : Continuous (deriv w) := hws.continuous_deriv (by simp)
  obtain ⟨A, hA⟩ := hwc.exists_bound_of_continuous hws.continuous
  obtain ⟨A₁, hA₁⟩ := hwc.deriv.exists_bound_of_continuous hw'
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hA10 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hc' : Continuous (deriv ch) := contDiff_ch.continuous_deriv (by simp)
  have i0 : Integrable fun t => |ch t| :=
    (contDiff_ch.continuous.integrable_of_hasCompactSupport hasCompactSupport_ch).abs
  have i1 : Integrable fun t => |deriv ch t| :=
    (hc'.integrable_of_hasCompactSupport hasCompactSupport_ch.deriv).abs
  set J₀ := ∫ t, |ch t| with hJ₀
  set J₁ := ∫ t, |deriv ch t| with hJ₁
  have hJ0 : 0 ≤ J₀ := integral_nonneg fun _ => abs_nonneg _
  have hJ1 : 0 ≤ J₁ := integral_nonneg fun _ => abs_nonneg _
  refine ⟨A * J₀ + (A₁ * J₀ + A * J₁), by positivity, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  set u : ℝ → ℂ := fun t => w t * (ch (t / τ) : ℂ) with hu
  have hcs : ContDiff ℝ ∞ fun t : ℝ => (ch (t / τ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_ch.comp (contDiff_id.div_const _))
  have hus : ContDiff ℝ ∞ u := hws.mul hcs
  have huc : HasCompactSupport u := hwc.mul_right
  obtain ⟨f, hf, hfB, hfR, hfh⟩ := exists_band hus huc fun t => by
    simp only [hu]
    rw [map_mul, conj_ofReal, ← hatR_neg, neg_div, ch_neg]
  have hpi : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have s0 : ∫ t, |ch (t / τ)| = τ * J₀ := by
    rw [Measure.integral_comp_div (fun t => |ch t|) τ, abs_of_pos hτ0, smul_eq_mul]
  have s1 : ∫ t, |deriv ch (t / τ)| = τ * J₁ := by
    rw [Measure.integral_comp_div (fun t => |deriv ch t|) τ, abs_of_pos hτ0, smul_eq_mul]
  have j0 : Integrable fun t => |ch (t / τ)| := i0.comp_div hτ0.ne'
  have j1 : Integrable fun t => |deriv ch (t / τ)| := i1.comp_div hτ0.ne'
  refine ⟨f, hfB, hfR, hfh, fun s => ⟨?_, ?_⟩⟩
  · have h1 : |f s| ≤ A * (τ * J₀) := by
      rw [← Real.norm_eq_abs, ← norm_real, hf, norm_mul, ← s0, ← integral_const_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hpi).trans
        (norm_integral_le_of_norm_le (j0.const_mul A) (.of_forall fun t => ?_))
      rw [norm_mul, norm_osc, mul_one, norm_mul, norm_real, Real.norm_eq_abs]
      gcongr
      exact hA t
    refine h1.trans ?_
    have : 0 ≤ (A₁ * J₀ + A * J₁) * τ := by positivity
    linarith
  · set u' : ℝ → ℂ := fun t =>
      deriv w t * (ch (t / τ) : ℂ) + w t * ((deriv ch (t / τ) * τ⁻¹ : ℝ) : ℂ) with hu'
    have d1 : ∀ t, HasDerivAt u (u' t) t := fun t => by
      have e0 : HasDerivAt (fun t : ℝ => t / τ) τ⁻¹ t := by
        simpa using (hasDerivAt_id' t).div_const τ
      have e2 : HasDerivAt ch (deriv ch (t / τ)) (t / τ) :=
        ((contDiff_ch.differentiable (by simp)) (t / τ)).hasDerivAt
      have e3 := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) t e2 e0
      have e1 : HasDerivAt (fun t : ℝ => ch (t / τ)) (deriv ch (t / τ) * τ⁻¹) t :=
        e3.congr_deriv (by rw [smul_eq_mul, mul_comm])
      exact (((hws.differentiable (by simp)) t).hasDerivAt).mul e1.ofReal_comp
    set v : ℝ → ℂ := fun t => cexp (I * ((t * s : ℝ) : ℂ)) with hv
    have d2 : ∀ t, HasDerivAt v (I * s * v t) t := fun t => by
      have e1 : HasDerivAt (fun t : ℝ => I * ((t * s : ℝ) : ℂ)) (I * s) t := by
        have := (((hasDerivAt_id t).mul_const s).ofReal_comp).const_mul I
        simpa using this
      have := e1.cexp
      rwa [mul_comm] at this
    have hvc : Continuous v := by fun_prop
    have hu'c : Continuous u' := by
      have := hws.continuous
      have := contDiff_ch.continuous
      fun_prop
    have hu's : HasCompactSupport u' := (hwc.deriv.mul_right).add hwc.mul_right
    have e2 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := v) (u' := u')
      (v' := fun t => I * s * v t) (fun t _ => d1 t) (fun t _ => d2 t)
      ((hus.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport huc.mul_right)
      ((hu'c.mul hvc).integrable_of_hasCompactSupport hu's.mul_right)
      ((hus.continuous.mul hvc).integrable_of_hasCompactSupport huc.mul_right)
    have e3 : ((s * f s : ℝ) : ℂ) = I * ((2 * Real.pi : ℂ)⁻¹ * ∫ t, u' t * v t) := by
      have e4 : ∫ t, u t * (I * s * v t) = I * s * ∫ t, u t * v t := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t => by beta_reduce; ring)
      rw [e4] at e2
      rw [ofReal_mul, hf]
      linear_combination (-I * (2 * Real.pi : ℂ)⁻¹) * e2 +
        ((2 * Real.pi : ℂ)⁻¹ * s * ∫ t, u t * v t) * I_sq
    have h1 : |s| * |f s| ≤ A₁ * (τ * J₀) + A * J₁ := by
      rw [← abs_mul, ← Real.norm_eq_abs, ← norm_real, e3, norm_mul, norm_I, one_mul, norm_mul]
      have e5 : A * J₁ = ∫ t, A * (|deriv ch (t / τ)| * τ⁻¹) := by
        rw [integral_const_mul, integral_mul_const, s1]; field_simp
      rw [← s0, e5, ← integral_const_mul,
        ← integral_add (j0.const_mul A₁) ((j1.mul_const _).const_mul A)]
      refine (mul_le_of_le_one_left (norm_nonneg _) hpi).trans
        (norm_integral_le_of_norm_le ((j0.const_mul A₁).add ((j1.mul_const _).const_mul A))
          (.of_forall fun t => ?_))
      rw [norm_mul, norm_osc, mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.2 hτ0)]
      gcongr
      exacts [hA₁ t, hA t]
    refine h1.trans ?_
    have h2 : τ * J₀ ≤ J₀ := mul_le_of_le_one_left hJ0 hτ.2
    have : 0 ≤ A * J₀ := by positivity
    have := mul_le_mul_of_nonneg_left h2 hA10
    linarith

theorem summable_sq_int (C : ℝ) : Summable fun n : ℤ => (C / (1 + |(n : ℝ)|)) ^ 2 := by
  have h1 : Summable fun n : ℕ => (C / (1 + |((n : ℤ) : ℝ)|)) ^ 2 := by
    have h2 := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left
      (C ^ 2)
    refine h2.congr fun n => ?_
    rw [div_pow, Int.cast_natCast, Nat.abs_cast]
    push_cast
    ring
  refine Summable.of_nat_of_neg h1 (h1.congr fun n => ?_)
  rw [Int.cast_neg, abs_neg]

/-- **Short times have small windows.** -/
theorem short_window {q : ℝ → ℝ} (hq : Band q) {η : ℝ} (hη : 0 < η) : ∃ τ ∈ Ioc (0 : ℝ) 1,
    ∃ f : ℝ → ℝ, Band f ∧ (∀ t, hatR f t = hatR q t * ch (t / τ)) ∧
      ∃ a : ℤ → ℝ, IsWindow (fun s => f s ^ 2) a ∧ ∑' n, a n ≤ η := by
  obtain ⟨C, hC, h⟩ := exists_short hq
  have hs := summable_sq_int (4 * C)
  have h1 : Tendsto (fun τ : ℝ => ∑' n : ℤ, (min (C * τ) (4 * C / (1 + |(n : ℝ)|))) ^ 2) (𝓝[>] 0)
      (𝓝 (∑' _ : ℤ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun n => ?_) ?_
    · have h2 : Tendsto (fun τ : ℝ => (min (C * τ) (4 * C / (1 + |(n : ℝ)|))) ^ 2) (𝓝 0)
          (𝓝 ((min (C * 0) (4 * C / (1 + |(n : ℝ)|))) ^ 2)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [mul_zero, min_eq_left (by positivity), zero_pow two_ne_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ n
      have h3 : 0 ≤ min (C * τ) (4 * C / (1 + |(n : ℝ)|)) :=
        le_min (mul_nonneg hC (le_of_lt hτ)) (by positivity)
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact min_le_right _ _
  rw [tsum_zero] at h1
  obtain ⟨τ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hη)).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨f, hfB, hfR, hfh, hf⟩ := h τ h3
  refine ⟨τ, h3, f, hfB, hfh, _, ⟨fun s => sq_nonneg _, rapid_sq hfR, ?_, fun n s hs => ?_⟩, h2.le⟩
  · refine hs.of_nonneg_of_le (fun n => sq_nonneg _) fun n => ?_
    have h4 : 0 ≤ min (C * τ) (4 * C / (1 + |(n : ℝ)|)) :=
      le_min (mul_nonneg hC h3.1.le) (by positivity)
    gcongr
    exact min_le_right _ _
  · rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (le_min (hf s).1 ?_) 2
    rw [le_div_iff₀ (by positivity)]
    have h5 : |(n : ℝ)| ≤ |s| + 1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self s, neg_abs_le s, hs.1, hs.2]
    have h6 : C * τ ≤ C := mul_le_of_le_one_right hC h3.2
    have h7 := (hf s).1
    have h8 := (hf s).2
    calc |f s| * (1 + |(n : ℝ)|) ≤ |f s| * (1 + (|s| + 1)) := by gcongr
      _ = 2 * |f s| + |s| * |f s| := by ring
      _ ≤ 4 * C := by linarith

/-! ## 3. Kernels of operators -/

section Kernel

variable {d : ℕ}

/-- The kernel of `χ(hD) T χ(hD)`.  For `T = F(H/h)` it is `wker`. -/
def kerT (h : ℝ) (χ : 𝓢(Pos d, ℂ)) (T : L2 d →L[ℂ] L2 d) (x y : Pos d) : ℂ :=
  ⟪pt h x χ, T (pt h y χ)⟫_ℂ

theorem wker_eq (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (F : ℝ → ℝ) (x y : Pos d) :
    wker h m U χ F x y = kerT h χ (fcal F (hamh h m U)) x y := rfl

theorem continuous_kerT (h : ℝ) (χ : 𝓢(Pos d, ℂ)) (T : L2 d →L[ℂ] L2 d) :
    Continuous fun p : Pos d × Pos d => kerT h χ T p.1 p.2 :=
  ((Op.Point.continuous_pt h χ).comp continuous_fst).inner
    (T.continuous.comp ((Op.Point.continuous_pt h χ).comp continuous_snd))

/-- The kernel is bounded, for fixed `h`. -/
theorem exists_norm_kerT_le {h : ℝ} (hh : 0 < h) (χ : 𝓢(Pos d, ℂ)) (T : L2 d →L[ℂ] L2 d) :
    ∃ A, 0 ≤ A ∧ ∀ x y, ‖kerT h χ T x y‖ ≤ A := by
  refine ⟨‖pt h 0 χ‖ * (‖T‖ * ‖pt h 0 χ‖), by positivity, fun x y => ?_⟩
  have h1 : ∀ x : Pos d, ‖pt h x χ‖ = ‖pt h 0 χ‖ := fun x => by
    rw [Op.Point.norm_pt hh, Op.Point.norm_pt hh]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h1 x]
  gcongr
  rw [← h1 y]
  exact T.le_opNorm _

theorem kerT_symm {T : L2 d →L[ℂ] L2 d} (hT : IsSelfAdjoint T) (h : ℝ) (χ : 𝓢(Pos d, ℂ))
    (x y : Pos d) : kerT h χ T x y = conj (kerT h χ T y x) := by
  rw [kerT, kerT, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]

/-- `u` is integrable, and its integral is at most `c`. -/
def Bd (u : Pos d → ℝ) (c : ℝ) : Prop := Integrable u ∧ ∫ x, u x ≤ c

theorem Bd.add {u v : Pos d → ℝ} {a b : ℝ} (hu : Bd u a) (hv : Bd v b) :
    Bd (fun x => u x + v x) (a + b) :=
  ⟨hu.1.add hv.1, by rw [integral_add hu.1 hv.1]; exact add_le_add hu.2 hv.2⟩

theorem Bd.const_mul {u : Pos d → ℝ} {a : ℝ} (hu : Bd u a) {c : ℝ} (hc : 0 ≤ c) :
    Bd (fun x => c * u x) (c * a) :=
  ⟨hu.1.const_mul c, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hu.2 hc⟩

theorem Bd.mono {u : Pos d → ℝ} {a b : ℝ} (hu : Bd u a) (h : a ≤ b) : Bd u b :=
  ⟨hu.1, hu.2.trans h⟩

/-- **Kernels in `L²`**: `∫ |⟨χ(hD)δ_x, v⟩|² dx = ‖χ(hD)v‖² ≤ sup|χ|² ‖v‖²`. -/
theorem bd_inner {h : ℝ} (hh : 0 < h) {χ : 𝓢(Pos d, ℂ)} (hχ : ∀ p, conj (χ p) = χ p) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p, ‖χ p‖ ≤ M) (v : L2 d) :
    Bd (fun x => ‖⟪pt h x χ, v⟫_ℂ‖ ^ 2) (M ^ 2 * ‖v‖ ^ 2) := by
  set w := fourierMul (fun ζ => χ ((2 * Real.pi * h) • ζ)) v with hw
  have h1 := Op.Point.fourierMul_ae_eq_inner_pt hh.ne' hχ v
  have h2 : (fun x => ‖w x‖ ^ 2) =ᵐ[volume] fun x => ‖⟪pt h x χ, v⟫_ℂ‖ ^ 2 := by
    filter_upwards [h1] with x hx
    rw [← hx]
  have h3 : ‖w‖ ≤ M * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _
    (Kinetic.norm_fourierMul_le hM0 (.of_forall fun ξ => hM _)) v
  refine ⟨(Integrable.congr ?_ h2), ?_⟩
  · exact (Kinetic.integral_norm_sq_lp w).1
  · rw [← integral_congr_ae h2, (Kinetic.integral_norm_sq_lp w).2, ← mul_pow]
    gcongr

/-- `‖F(A)u‖² = ⟨u, F²(A)u⟩`. -/
theorem norm_fcal_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : ℝ → ℝ} (hF : Continuous F) (A : E →L[ℂ] E) (u : E) :
    ‖fcal F A u‖ ^ 2 = (⟪u, fcal (fun s => F s ^ 2) A u⟫_ℂ).re := by
  have h1 : fcal (fun s => F s ^ 2) A u = fcal F A (fcal F A u) := by
    rw [← Asm.fcal_mul_apply hF hF]; simp only [sq]
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left, Asm.adjoint_fcal, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The kernel of `F(H/h)` in `L²`**, for fixed `x`, in terms of the density of `F²(H/h)`. -/
theorem bd_wker {h : ℝ} (hh : 0 < h) {χ : 𝓢(Pos d, ℂ)} (hχ : ∀ p, conj (χ p) = χ p) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p, ‖χ p‖ ≤ M) (m U : Pos d → ℝ) {F : ℝ → ℝ} (hF : Continuous F) {D : ℝ}
    {x : Pos d} (hD : h ^ (d - 1) * dens h m U χ (fun s => F s ^ 2) x ≤ D) :
    Bd (fun y => h ^ (d - 1) * ‖wker h m U χ F y x‖ ^ 2) (M ^ 2 * D) ∧
      Bd (fun y => h ^ (d - 1) * ‖wker h m U χ F x y‖ ^ 2) (M ^ 2 * D) := by
  have h1 : Bd (fun y => h ^ (d - 1) * ‖wker h m U χ F y x‖ ^ 2) (M ^ 2 * D) := by
    refine ((bd_inner hh hχ hM0 hM (fcal F (hamh h m U) (pt h x χ))).const_mul
      (by positivity : 0 ≤ h ^ (d - 1))).mono ?_
    rw [norm_fcal_sq hF, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hD (sq_nonneg M)
  refine ⟨h1, ?_⟩
  have h2 : ∀ y, ‖wker h m U χ F x y‖ = ‖wker h m U χ F y x‖ := fun y => by
    rw [wker_eq, kerT_symm (Asm.isSelfAdjoint_fcal _ _), RCLike.norm_conj]; rfl
  simp_rw [h2]
  exact h1

end Kernel

/-! ## 4. Quadratic forms on `L²(B_R)` -/

section Form

variable {d : ℕ} {R : ℝ}

/-- The quadratic form with the kernel `N` on `B_R × B_R`. -/
def frm (R : ℝ) (N : Pos d → Pos d → ℝ) (g : LR d R) : ℝ :=
  ∫ x in BR d R, ∫ y in BR d R, g x * g y * N x y

theorem integrable_LR (g : LR d R) : Integrable g (volume.restrict (BR d R)) :=
  (Lp.memLp g).integrable one_le_two

theorem integrable_sq_LR (g : LR d R) :
    Integrable (fun x => g x ^ 2) (volume.restrict (BR d R)) := (Lp.memLp g).integrable_sq

theorem integral_sq_LR (g : LR d R) : ∫ x in BR d R, g x ^ 2 = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by simp [sq])

theorem integrable_form (g : LR d R) {N : Pos d → Pos d → ℝ}
    (hN : Measurable (Function.uncurry N)) {A : ℝ} (hA : ∀ x y, |N x y| ≤ A) :
    Integrable (fun p : Pos d × Pos d => g p.1 * g p.2 * N p.1 p.2)
      ((volume.restrict (BR d R)).prod (volume.restrict (BR d R))) :=
  ((integrable_LR g).mul_prod (integrable_LR g)).mul_bdd (c := A)
    hN.aestronglyMeasurable (.of_forall fun p => hA p.1 p.2)

theorem frm_eq (g : LR d R) {N : Pos d → Pos d → ℝ}
    (hN : Measurable (Function.uncurry N)) {A : ℝ} (hA : ∀ x y, |N x y| ≤ A) :
    frm R N g = ∫ p : Pos d × Pos d, g p.1 * g p.2 * N p.1 p.2
      ∂((volume.restrict (BR d R)).prod (volume.restrict (BR d R))) :=
  (integral_prod _ (integrable_form g hN hA)).symm

theorem frm_sub (g : LR d R) {N N' : Pos d → Pos d → ℝ}
    (hN : Measurable (Function.uncurry N)) {A : ℝ} (hA : ∀ x y, |N x y| ≤ A)
    (hN' : Measurable (Function.uncurry N')) {A' : ℝ} (hA' : ∀ x y, |N' x y| ≤ A') :
    frm R N g - frm R N' g = frm R (fun x y => N x y - N' x y) g := by
  rw [frm_eq g hN hA, frm_eq g hN' hA', frm_eq g (N := fun x y => N x y - N' x y) (hN.sub hN')
    (A := A + A') fun x y => (abs_sub _ _).trans (add_le_add (hA x y) (hA' x y)),
    ← integral_sub (integrable_form g hN hA) (integrable_form g hN' hA')]
  exact integral_congr_ae (.of_forall fun p => (mul_sub _ _ _).symm)

/-- **Schur's test in the form (C6.1)**: if `|s t N(x,y)| ≤ s² p(x,y) + t² p'(x,y)`, where the
integrals of `p` over `y` and of `p'` over `x` are bounded, then the form is bounded. -/
theorem abs_frm_le (g : LR d R) {N p p' : Pos d → Pos d → ℝ} (hN : Measurable (Function.uncurry N))
    (hp : Measurable (Function.uncurry p)) (hp' : Measurable (Function.uncurry p'))
    (hp0 : ∀ x y, 0 ≤ p x y) (hp0' : ∀ x y, 0 ≤ p' x y)
    (h : ∀ x y, ∀ s t : ℝ, |s * t * N x y| ≤ s ^ 2 * p x y + t ^ 2 * p' x y) {c c' : ℝ}
    (hc : ∀ x, Bd (p x) c) (hc' : ∀ y, Bd (fun x => p' x y) c') :
    |frm R N g| ≤ (c + c') * ‖g‖ ^ 2 := by
  set μ := volume.restrict (BR d R) with hμ
  have hc0 : 0 ≤ c := (integral_nonneg (hp0 0)).trans (hc 0).2
  have hc0' : 0 ≤ c' := (integral_nonneg fun x => hp0' x 0).trans (hc' 0).2
  have hgm : AEStronglyMeasurable (fun x => g x ^ 2) μ := (integrable_sq_LR g).1
  have key : ∀ {q : Pos d → Pos d → ℝ} {c : ℝ}, Measurable (Function.uncurry q) →
      (∀ x y, 0 ≤ q x y) → (∀ x, Bd (q x) c) →
      Integrable (fun z : Pos d × Pos d => g z.1 ^ 2 * q z.1 z.2) (μ.prod μ) ∧
        ∫ z : Pos d × Pos d, g z.1 ^ 2 * q z.1 z.2 ∂(μ.prod μ) ≤ c * ‖g‖ ^ 2 := by
    intro q c hq hq0 hqc
    have h1 : ∀ x, ∫ y, q x y ∂μ ≤ c := fun x =>
      (setIntegral_le_integral (hqc x).1 (.of_forall fun y => hq0 x y)).trans (hqc x).2
    have h2 : ∀ x, 0 ≤ ∫ y, q x y ∂μ := fun x => integral_nonneg (hq0 x)
    have hm : AEStronglyMeasurable (fun z : Pos d × Pos d => g z.1 ^ 2 * q z.1 z.2) (μ.prod μ) :=
      hgm.comp_fst.mul hq.aestronglyMeasurable
    have h4 : Integrable (fun x => c * g x ^ 2) μ := (integrable_sq_LR g).const_mul c
    have h3 : Integrable (fun z : Pos d × Pos d => g z.1 ^ 2 * q z.1 z.2) (μ.prod μ) := by
      have h6 : ∀ x, Integrable (q x) μ := fun x => (hqc x).1.integrableOn
      refine (integrable_prod_iff hm).2 ⟨.of_forall fun x => (h6 x).const_mul (g x ^ 2),
        h4.mono' ?_ (.of_forall fun x => ?_)⟩
      · exact hm.norm.integral_prod_right'
      · have h5 : ∫ y, ‖g x ^ 2 * q x y‖ ∂μ = g x ^ 2 * ∫ y, q x y ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun y =>
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq0 x y)))
        rw [h5, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h2 x)), mul_comm c]
        exact mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)
    refine ⟨h3, ?_⟩
    rw [integral_prod _ h3, ← integral_sq_LR g, ← integral_const_mul]
    refine integral_mono h3.integral_prod_left h4 fun x => ?_
    change ∫ y, g x ^ 2 * q x y ∂μ ≤ _
    rw [integral_const_mul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)
  obtain ⟨i1, e1⟩ := key hp hp0 hc
  obtain ⟨i2, e2⟩ := key (q := fun y x => p' x y) (hp'.comp measurable_swap)
    (fun x y => hp0' y x) hc'
  have i2' : Integrable (fun z : Pos d × Pos d => g z.2 ^ 2 * p' z.1 z.2) (μ.prod μ) := i2.swap
  have e2' : ∫ z : Pos d × Pos d, g z.2 ^ 2 * p' z.1 z.2 ∂(μ.prod μ) ≤ c' * ‖g‖ ^ 2 := by
    rw [← integral_prod_swap]; exact e2
  have h0 : ∀ z : Pos d × Pos d, ‖g z.1 * g z.2 * N z.1 z.2‖ ≤
      g z.1 ^ 2 * p z.1 z.2 + g z.2 ^ 2 * p' z.1 z.2 := fun z => h _ _ _ _
  have hi : Integrable (fun z : Pos d × Pos d => g z.1 * g z.2 * N z.1 z.2) (μ.prod μ) :=
    (i1.add i2').mono' (((integrable_LR g).mul_prod (integrable_LR g)).1.mul
      hN.aestronglyMeasurable) (.of_forall h0)
  have e3 : frm R N g = ∫ z : Pos d × Pos d, g z.1 * g z.2 * N z.1 z.2 ∂(μ.prod μ) :=
    (integral_prod _ hi).symm
  rw [e3, ← Real.norm_eq_abs, add_mul]
  refine (norm_integral_le_of_norm_le (i1.add i2') (.of_forall h0)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i1 i2']
  exact add_le_add e1 e2'

end Form

/-! ## 5. The setting, and windows that are uniform in the potential -/

section Short

variable {d : ℕ} {R : ℝ}

/-- The data of Lemma 9 that do not depend on the test space: the potential `W`, a frame, and some
room, so that `W + hV` stays in the class of the frame for small `h`. -/
structure Setup (V₁ v₀ K t₀ : ℝ) (W m : Pos d → ℝ) (B₁ B : ℕ → ℝ) (χ : 𝓢(Pos d, ℂ))
    (κ : ℝ → ℝ) : Prop where
  hv : 0 < v₀
  hW : CbB 1 B₁ W
  lo : ∀ x, 3 * v₀ ≤ W x
  hi : ∀ x, W x ≤ V₁
  hK : V₁ + 3 ≤ K ^ 2
  hB : ∀ n, B₁ n ≤ B n
  hB1 : B₁ 1 + 1 ≤ B 1
  frame : LFrame B K v₀ t₀ m χ κ

variable {V₁ v₀ K t₀ : ℝ} {W m : Pos d → ℝ} {B₁ B : ℕ → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

theorem Setup.real (S : Setup V₁ v₀ K t₀ W m B₁ B χ κ) (p : Pos d) : conj (χ p) = χ p :=
  S.frame.frame.hχ.real p

/-- `W + hV` is in a class with the same `B 1`, for all small `h`, uniformly for `V` in a bounded
set of `C_b^∞`. -/
theorem Setup.pot (S : Setup V₁ v₀ K t₀ W m B₁ B χ κ) (b : ℕ → ℝ) : ∃ B' : ℕ → ℝ,
    LFrame B' K v₀ t₀ m χ κ ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ V, CbB 1 b V → ∀ h, 0 < h → h ≤ h₀ →
      IsPot B' K v₀ (fun x => W x + h * V x) ∧ (∀ x, 2 * v₀ ≤ W x + h * V x) ∧
        ∀ x, W x + h * V x ≤ K ^ 2 - 2 := by
  set c := 1 + |b 0| + |b 1| with hc
  have hc1 : 1 ≤ c := by have := abs_nonneg (b 0); have := abs_nonneg (b 1); linarith
  have hc0 : 0 < c := by linarith
  have hm0 : 0 < min 1 v₀ := lt_min one_pos S.hv
  refine ⟨fun n => if n = 1 then B 1 else B n + |b n|, S.frame.mono (fun n => ?_) (ite_eq_left rfl),
    min 1 v₀ / c, by positivity, ?_, fun V hV h hh hh0 => ?_⟩
  · split_ifs with h
    · rw [h]
    · exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [div_le_one hc0]; exact (min_le_left _ _).trans hc1
  have h1 : h * c ≤ min 1 v₀ := (le_div_iff₀ hc0).1 hh0
  have h2 : h * |b 0| ≤ min 1 v₀ := le_trans (by
    gcongr; have := abs_nonneg (b 1); linarith) h1
  have h3 : h * |b 1| ≤ 1 := (le_trans (by
    gcongr; have := abs_nonneg (b 0); linarith) h1).trans (min_le_left _ _)
  have h4 : h ≤ 1 := ((le_mul_of_one_le_right hh.le hc1).trans h1).trans (min_le_left _ _)
  have h5 : ∀ x, |h * V x| ≤ min 1 v₀ := fun x => by
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left ((hV.abs_le x).trans (le_abs_self _)) hh.le).trans h2
  have h6 : ∀ x, 2 * v₀ ≤ W x + h * V x := fun x => by
    have := (abs_le.1 (h5 x)).1
    have := min_le_right 1 v₀
    linarith [S.lo x]
  have h7 : ∀ x, W x + h * V x ≤ K ^ 2 - 2 := fun x => by
    have := (abs_le.1 (h5 x)).2
    have := min_le_left 1 v₀
    linarith [S.hi x, S.hK]
  refine ⟨⟨((S.hW.add zero_le_one (hV.const_mul h)).mono fun n => ?_), fun x => ?_, fun x => ?_⟩,
    h6, h7⟩
  · rw [abs_of_pos hh]
    split_ifs with hn
    · rw [hn]
      have : h * b 1 ≤ h * |b 1| := by gcongr; exact le_abs_self _
      linarith [S.hB1]
    · have h8 : h * b n ≤ 1 * |b n| :=
        mul_le_mul h4 (le_abs_self _) (hV.nonneg zero_le_one n) zero_le_one
      linarith [S.hB n]
  · linarith [h6 x, S.hv]
  · linarith [h7 x]

/-- **Windows**, uniform for `V` in a bounded set; the constant depends neither on this set nor on
the window. -/
theorem Setup.window (hd : 1 ≤ d) (S : Setup V₁ v₀ K t₀ W m B₁ B χ κ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : ℝ → ℝ) (a : ℤ → ℝ), Continuous F → IsWindow F a → ∀ b : ℕ → ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ V, CbB 1 b V → ∀ h, 0 < h → h ≤ h₀ → ∀ x,
        h ^ (d - 1) * dens h m (fun x => W x + h * V x) χ F x ≤ C * ∑' n, a n := by
  obtain ⟨C, hC, h⟩ := window_whole hd K v₀ t₀ m χ κ
  refine ⟨C, hC, fun F a hF ha b => ?_⟩
  obtain ⟨B', hB', h₁, hh₁, -, h1⟩ := S.pot b
  obtain ⟨h₀, hh₀, h2⟩ := h B' hB' F a hF ha
  refine ⟨min h₀ h₁, lt_min hh₀ hh₁, fun V hV h hh hh' x => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h1 V hV h hh (hh'.trans (min_le_right _ _))
  exact h2 _ h x hh (hh'.trans (min_le_left _ _)) e1 e2 e3

/-! ## 6. Short times -/

theorem exists_bound_χ (χ : 𝓢(Pos d, ℂ)) : ∃ M, 0 ≤ M ∧ ∀ p, ‖χ p‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := χ.decay 0 0
  exact ⟨M, hM0.le, fun p => by simpa using hM p⟩

/-- The kernel `h^{d-1} |F(H/h)(x,y)|²`. -/
def ker2 (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (F : ℝ → ℝ) (x y : Pos d) : ℝ :=
  h ^ (d - 1) * ‖wker h m U χ F x y‖ ^ 2

theorem ker2_nonneg {h : ℝ} (hh : 0 < h) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (F : ℝ → ℝ)
    (x y : Pos d) : 0 ≤ ker2 h m U χ F x y := by unfold ker2; positivity

theorem measurable_ker2 (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (F : ℝ → ℝ) :
    Measurable (Function.uncurry (ker2 h m U χ F)) :=
  (continuous_const.mul ((continuous_kerT h χ (fcal F (hamh h m U))).norm.pow 2)).measurable

theorem exists_ker2_le {h : ℝ} (hh : 0 < h) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (F : ℝ → ℝ) :
    ∃ A, ∀ x y, |ker2 h m U χ F x y| ≤ A := by
  obtain ⟨A, hA, h1⟩ := exists_norm_kerT_le hh χ (fcal F (hamh h m U))
  refine ⟨h ^ (d - 1) * A ^ 2, fun x y => ?_⟩
  rw [abs_of_nonneg (ker2_nonneg hh _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h1 x y) 2) (by positivity)

theorem wker_sub {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (h : ℝ) (m U : Pos d → ℝ)
    (χ : 𝓢(Pos d, ℂ)) (x y : Pos d) :
    wker h m U χ (fun s => F s - G s) x y = wker h m U χ F x y - wker h m U χ G x y := by
  rw [wker, wker, wker, Asm.fcal_sub_apply hF hG, inner_sub_right]

theorem point_short (a b : ℂ) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) (hε1 : ε ≤ 1) (s t : ℝ) :
    |s * t * (H * ‖a‖ ^ 2 - H * ‖a - b‖ ^ 2)| ≤
      s ^ 2 * (ε * (H * ‖a‖ ^ 2) + ε⁻¹ * (H * ‖b‖ ^ 2)) +
        t ^ 2 * (ε * (H * ‖a‖ ^ 2) + ε⁻¹ * (H * ‖b‖ ^ 2)) := by
  have h1 : |‖a‖ ^ 2 - ‖a - b‖ ^ 2| ≤ ‖b‖ * (2 * ‖a‖ + ‖b‖) := by
    have e1 : |‖a‖ - ‖a - b‖| ≤ ‖b‖ := by simpa using abs_norm_sub_norm_le a (a - b)
    have e2 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
    rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖a - b‖)]
    exact mul_le_mul e1 (by linarith) (by positivity) (norm_nonneg _)
  have h2 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have h3 : 2 * ‖a‖ * ‖b‖ ≤ ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2 := by
    have e1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have e2 : 0 ≤ ε⁻¹ * (ε * ‖a‖ - ‖b‖) ^ 2 := by positivity
    have e3 : ε⁻¹ * (ε * ‖a‖ - ‖b‖) ^ 2 = (ε * ε⁻¹) * (ε * ‖a‖ ^ 2) -
      (ε * ε⁻¹) * (2 * ‖a‖ * ‖b‖) + ε⁻¹ * ‖b‖ ^ 2 := by ring
    rw [e1] at e3
    linarith
  have h4 : ‖b‖ * (2 * ‖a‖ + ‖b‖) ≤ 2 * (ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2) := by
    have e1 : ‖b‖ ^ 2 ≤ ε⁻¹ * ‖b‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h2
    have e2 : 0 ≤ ε * ‖a‖ ^ 2 := by positivity
    linarith
  have h5 : 2 * |s * t| ≤ s ^ 2 + t ^ 2 := by
    rw [abs_mul, ← sq_abs s, ← sq_abs t]
    linarith [sq_nonneg (|s| - |t|), show (|s| - |t|) ^ 2 = |s| ^ 2 - 2 * (|s| * |t|) + |t| ^ 2 by
      ring]
  rw [← mul_sub, abs_mul, abs_mul H, abs_of_nonneg hH]
  calc |s * t| * (H * |‖a‖ ^ 2 - ‖a - b‖ ^ 2|)
      ≤ |s * t| * (H * (2 * (ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2))) := by
        gcongr; exact h1.trans h4
    _ = 2 * |s * t| * (H * (ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2)) := by ring
    _ ≤ (s ^ 2 + t ^ 2) * (H * (ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The forms for `q` and `q - f` are close if the window of `f²` is small. -/
theorem frm_short {h : ℝ} (hh : 0 < h) (hχ : ∀ p, conj (χ p) = χ p) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p, ‖χ p‖ ≤ M) (m U : Pos d → ℝ) {q f : ℝ → ℝ} (hq : Continuous q)
    (hf : Continuous f) {D ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hD : ∀ x, h ^ (d - 1) * dens h m U χ (fun s => q s ^ 2) x ≤ D)
    (hE : ∀ x, h ^ (d - 1) * dens h m U χ (fun s => f s ^ 2) x ≤ ε ^ 2) (g : LR d R) :
    |frm R (ker2 h m U χ q) g - frm R (ker2 h m U χ fun s => q s - f s) g| ≤
      2 * M ^ 2 * (D + 1) * ε * ‖g‖ ^ 2 := by
  obtain ⟨A, hA⟩ := exists_ker2_le hh m U χ q
  obtain ⟨A', hA'⟩ := exists_ker2_le hh m U χ fun s => q s - f s
  rw [frm_sub g (measurable_ker2 h m U χ q) hA (measurable_ker2 h m U χ _) hA']
  set p : Pos d → Pos d → ℝ := fun x y => ε * ker2 h m U χ q x y + ε⁻¹ * ker2 h m U χ f x y with hp
  have hpm : Measurable (Function.uncurry p) :=
    ((measurable_ker2 h m U χ q).const_mul ε).add ((measurable_ker2 h m U χ f).const_mul ε⁻¹)
  have hp0 : ∀ x y, 0 ≤ p x y := fun x y => add_nonneg
    (mul_nonneg hε.le (ker2_nonneg hh _ _ _ _ _ _))
    (mul_nonneg (inv_pos.2 hε).le (ker2_nonneg hh _ _ _ _ _ _))
  have hc : ε * (M ^ 2 * D) + ε⁻¹ * (M ^ 2 * ε ^ 2) = M ^ 2 * (D + 1) * ε := by field_simp
  have h1 := abs_frm_le (c := M ^ 2 * (D + 1) * ε) (c' := M ^ 2 * (D + 1) * ε) g
    (N := fun x y => ker2 h m U χ q x y - ker2 h m U χ (fun s => q s - f s) x y)
    ((measurable_ker2 h m U χ q).sub (measurable_ker2 h m U χ fun s => q s - f s)) hpm hpm hp0 hp0
    (fun x y s t => ?_) (fun x => ?_) (fun y => ?_)
  · refine h1.trans (le_of_eq (by ring))
  · simp only [hp, ker2]
    rw [wker_sub hq hf]
    exact point_short _ _ (by positivity) hε hε1 s t
  · rw [← hc]
    exact ((bd_wker hh hχ hM0 hM m U hq (hD x)).2.const_mul hε.le).add
      ((bd_wker hh hχ hM0 hM m U hf (hE x)).2.const_mul (inv_pos.2 hε).le)
  · rw [← hc]
    exact ((bd_wker hh hχ hM0 hM m U hq (hD y)).1.const_mul hε.le).add
      ((bd_wker hh hχ hM0 hM m U hf (hE y)).1.const_mul (inv_pos.2 hε).le)

/-- **Short times do not matter**: for every `ε` there is a `τ` such that the forms for `q` and for
its part `q - f` that belongs to the times `|t| ≥ τ/2` differ by at most `ε ‖g‖²`, if `h` is small.
`τ` and `f` do not depend on the potential `V`. -/
theorem Setup.short (hd : 1 ≤ d) (S : Setup V₁ v₀ K t₀ W m B₁ B χ κ) {q : ℝ → ℝ} (hq : Band q)
    (hqR : Rapid q) {ε : ℝ} (hε : 0 < ε) : ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ f : ℝ → ℝ, Band f ∧
      (∀ t, hatR f t = hatR q t * ch (t / τ)) ∧ ∀ b : ℕ → ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
        ∀ V, CbB 1 b V → ∀ h, 0 < h → h ≤ h₀ → ∀ g : LR d R,
          |frm R (ker2 h m (fun x => W x + h * V x) χ q) g -
            frm R (ker2 h m (fun x => W x + h * V x) χ fun s => q s - f s) g| ≤ ε * ‖g‖ ^ 2 := by
  obtain ⟨C, hC, hw⟩ := S.window hd
  obtain ⟨M, hM0, hM⟩ := exists_bound_χ χ
  obtain ⟨a, ha⟩ := (rapid_sq hqR).exists_window fun s => sq_nonneg (q s)
  have ha0 : 0 ≤ ∑' n, a n := tsum_nonneg fun n =>
    (sq_nonneg (q n)).trans (ha.le n n ⟨le_rfl, by linarith⟩)
  set D := C * ∑' n, a n with hD
  have hD0 : 0 ≤ D := by positivity
  set A := 2 * M ^ 2 * (D + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set ε' := min 1 (ε / (A + 1)) with hε'
  have hε0 : 0 < ε' := lt_min one_pos (by positivity)
  obtain ⟨τ, hτ, f, hf, hfh, a', ha', ha'η⟩ := short_window hq (η := ε' ^ 2 / (C + 1))
    (by positivity)
  refine ⟨τ, hτ, f, hf, hfh, fun b => ?_⟩
  obtain ⟨h₁, hh₁, h1⟩ := hw _ a (hq.cont.pow 2) ha b
  obtain ⟨h₂, hh₂, h2⟩ := hw _ a' (hf.cont.pow 2) ha' b
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun V hV h hh hh' g => ?_⟩
  refine (frm_short hh S.real hM0 hM m _ hq.cont hf.cont hε0 (min_le_left _ _)
    (h1 V hV h hh (hh'.trans (min_le_left _ _))) (fun x =>
      (h2 V hV h hh (hh'.trans (min_le_right _ _)) x).trans ?_) g).trans ?_
  · calc C * ∑' n, a' n ≤ C * (ε' ^ 2 / (C + 1)) := by gcongr
      _ ≤ (C + 1) * (ε' ^ 2 / (C + 1)) := by gcongr; linarith
      _ = ε' ^ 2 := by field_simp
  · gcongr
    calc A * ε' ≤ (A + 1) * (ε / (A + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hε0.le (by positivity)
      _ = ε := by field_simp

end Short

end NextOrder.OneTheorem.Upper.C6
