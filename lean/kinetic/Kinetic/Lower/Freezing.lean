/-
Kinetic energy at prescribed density: freezing the potential in the negative part.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Expansion
public import Kinetic.Core.Symmetrise
public import Kinetic.Lower.Certificate

/-!
# Freezing the potential (`notes/proof/LOWER.md`, Proposition 13)

Let `φ` be a patch symbol for the unit vector `n`, `u` measurable with `|u| ≤ b`, `0 ≤ w ≤ 1`
integrable, with gradient constants `A_u`, `A_w`.  Then (`freezing`)
`|∫ w(x) (⟨φ^x, (D_u)_- φ^x⟩ - frozen Λ n φ (u x)) dx| ≤ C₁₃ Q(φ)² (A_w + A_u)`,
and `lintegral_freezing_le` is the consequence in `[0,∞]` that Lemma 15 uses.  `C₁₃ = constC13 d`
does not depend on `n`, `φ`, `u`, `w`.

The proof: `hasSum_opNeg_sub` with `M = 9` for `D_u` and `D_s`, `s = u(x)`, writes the bracket as a
series over discrete times.  `freezing_one_time` bounds one time with `expansion_const` and
`symmetrise'`, uniformly in the time; `freezing_linear` bounds the linear term with
`symmetrise_zero`; `hasSum_integral_of_summable_integral_norm` exchanges the sum and the integral.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {d : ℕ}

/-- The constant for one time: `¼ C₉ W₀ W₂ + π C₈ W₂ (¼ + π/2)`. -/
def constC13a (d : ℕ) : ℝ := 1 / 4 * constC9 d * constW0 d * constW2 d +
  Real.pi * constC8 d * constW2 d * (1 / 4 + Real.pi / 2)

/-- `C₁₃ = 15/4 (¼ C₉ W₀ W₂ + π C₈ W₂ (¼ + π/2)) + 1/8`. -/
def constC13 (d : ℕ) : ℝ := 15 / 4 * constC13a d + 1 / 8

theorem constC13a_nonneg (d : ℕ) : 0 ≤ constC13a d := by
  have := constC9_nonneg d
  have := constC8_nonneg d
  have := constW0_nonneg d
  have := constW2_nonneg d
  unfold constC13a
  positivity

theorem constC13_nonneg (d : ℕ) : 0 ≤ constC13 d := by
  have := constC13a_nonneg d
  unfold constC13
  positivity

variable {n : Pos d} {φ : 𝓢(Pos d, ℂ)} {u w : Pos d → ℝ} {Aw Au : ℝ≥0∞}

/-- `M_t(x) = ⟨φ^x, (U_u(t) - U_{u(x)}(t)) φ^x⟩`. -/
def frozenDiff (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (t : ℝ) (x : Pos d) : ℂ :=
  ⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t -
    evol (patchD (fermiLam d) n fun _ => u x) t) (shift x (checkLp φ))⟫_ℂ

/-- `M_t` is measurable, although the operator `D_{u(x)}` depends on `x`. -/
theorem measurable_frozenDiff (hφ : IsPatchSymbol (fermiLam d) n φ) (hu : Measurable u) (t : ℝ) :
    Measurable (frozenDiff n φ u t) := by
  have hc : Continuous fun x : Pos d => shift x (checkLp φ) := continuous_shift _
  have h1 : Continuous fun x : Pos d => ⟪shift x (checkLp φ),
      evol (patchD (fermiLam d) n u) t (shift x (checkLp φ))⟫_ℂ := by fun_prop
  have h2 : Continuous fun x : Pos d => ⟪shift x (checkLp φ),
      evol (patchD (fermiLam d) n fun _ => 0) t (shift x (checkLp φ))⟫_ℂ := by fun_prop
  have h3 : frozenDiff n φ u t = fun x => ⟪shift x (checkLp φ),
      evol (patchD (fermiLam d) n u) t (shift x (checkLp φ))⟫_ℂ -
        (Real.fourierChar (t * u x) : ℂ) * ⟪shift x (checkLp φ),
          evol (patchD (fermiLam d) n fun _ => 0) t (shift x (checkLp φ))⟫_ℂ := by
    funext x
    rw [frozenDiff, _root_.sub_apply, inner_sub_right,
      evol_patchD_const_eq_smul (hφ.fourier_shift_eq_zero x), inner_smul_right]
  rw [h3]
  exact h1.measurable.sub ((measurable_fourierChar_comp hu t).mul h2.measurable)

/-- `|M_t| ≤ 2 ‖φ‖²`. -/
theorem norm_frozenDiff_le (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (t : ℝ) (x : Pos d) :
    ‖frozenDiff n φ u t x‖ ≤ 2 * ‖checkLp φ‖ ^ 2 := by
  rw [frozenDiff, _root_.sub_apply, inner_sub_right]
  have h : ∀ v : Pos d → ℝ, ‖⟪shift x (checkLp φ),
      evol (patchD (fermiLam d) n v) t (shift x (checkLp φ))⟫_ℂ‖ ≤ ‖checkLp φ‖ ^ 2 := fun v => by
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_evol_apply (isSelfAdjoint_patchD _ _ _), LinearIsometryEquiv.norm_map, sq]
  refine (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans (le_of_eq ?_))
  ring

theorem integrable_mul_frozenDiff (hφ : IsPatchSymbol (fermiLam d) n φ) (hu : Measurable u)
    (hwi : Integrable w) (t : ℝ) : Integrable fun x => w x * (frozenDiff n φ u t x).re := by
  refine hwi.mul_bdd (c := 2 * ‖checkLp φ‖ ^ 2)
    (Complex.measurable_re.comp (measurable_frozenDiff hφ hu t)).aestronglyMeasurable
      (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_frozenDiff_le n φ u t x)

/-- `t (1+t²)^{-2} ≤ ½` and `t² (1+t²)^{-2} ≤ ¼`. -/
theorem time_factor_le (t : ℝ) :
    t * ((1 + t ^ 2) ^ 2)⁻¹ ≤ 1 / 2 ∧ t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹ ≤ 1 / 4 := by
  have h : 0 < (1 + t ^ 2) ^ 2 := by positivity
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ h]
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2), sq_nonneg t]
  · rw [← div_eq_mul_inv, div_le_iff₀ h]
    nlinarith [sq_nonneg (t ^ 2 - 1)]

/-- The remainder of the expansion, integrated: `∫ I_x(u - u(x))² dx ≤ W₀ W₂ A_u`. -/
theorem lintegral_avgW_sq_le (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d)
    (hAu : IsGradConst u Au) :
    ∫⁻ x, ENNReal.ofReal (avgW (fun y => u y - u x) x ^ 2) ≤
      ENNReal.ofReal (constW0 d * constW2 d) * Au := by
  have h := lintegral_sq_lintegral_weight_diff_le hAu hu.aestronglyMeasurable
    (k := fun z => ENNReal.ofReal (vecW (expM d) z))
    (continuous_vecW _).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_vecW, lintegral_enorm_sq_mul_vecW, ← mul_assoc,
    ← ENNReal.ofReal_mul (constW0_nonneg d)] at h
  refine le_of_eq_of_le (lintegral_congr fun x => ?_) h
  rw [ENNReal.ofReal_pow (avgW_nonneg _ x), ofReal_avgW (hu.sub_const _) (C := potB d + potB d)
    fun y => (abs_sub _ _).trans (add_le_add (hub y) (hub x))]

/-- **One time** (Proposition 13, Step 3), uniformly in `t ≥ 0`. -/
theorem freezing_one_time (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwi : Integrable w) (hAw : IsGradConst w Aw) (hAu : IsGradConst u Au)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ x, w x * (frozenDiff n φ u t x).re‖ₑ ≤
      ENNReal.ofReal (constC13a d * wNorm (checkLp φ) ^ 2) * (Aw + Au) := by
  set Q := wNorm (checkLp φ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have hC8 := constC8_nonneg d
  have hC9 := constC9_nonneg d
  have hW0 := constW0_nonneg d
  have hW2 := constW2_nonneg d
  have hpi := Real.pi_pos
  have hk := integrable_waveKer hn hφ ht
  set J : Pos d → ℂ := fun x => (w x : ℂ) * Real.fourierChar (t * u x) *
    ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u x : ℝ) : ℂ) with hJ
  have hJi : Integrable J := symmetrise_integrable' hwi hu hub hk
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  set R : Pos d → ℝ := fun x => w x * (frozenDiff n φ u t x).re - (c * J x).re with hR
  have hMi := integrable_mul_frozenDiff hφ hu hwi t
  have hcJ : Integrable fun x => (c * J x).re := (hJi.const_mul c).re
  have h1 : ∫ x, w x * (frozenDiff n φ u t x).re = (∫ x, (c * J x).re) + ∫ x, R x := by
    have hRi : Integrable R := hMi.sub hcJ
    rw [← integral_add hcJ hRi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hR]
    ring
  -- the first-order term
  have h2 : ‖∫ x, (c * J x).re‖ₑ ≤
      ENNReal.ofReal (Real.pi * constC8 d * constW2 d * (1 / 4 + Real.pi / 2) * Q) * (Aw + Au) := by
    have h3 : ‖∫ x, (c * J x).re‖ₑ ≤ ENNReal.ofReal Real.pi * (2 * ‖∫ x, J x‖ₑ) := by
      have e : ∫ x, (c * J x).re = (c * ∫ x, J x).re := by
        rw [← integral_const_mul]
        exact integral_re (hJi.const_mul c)
      have e' : ENNReal.ofReal Real.pi * (2 * ‖∫ x, J x‖ₑ) =
          ENNReal.ofReal (Real.pi * (2 * ‖∫ x, J x‖)) := by
        rw [ENNReal.ofReal_mul hpi.le, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
          ofReal_norm]
      rw [e, e', ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((Complex.abs_re_le_norm _).trans (le_of_eq ?_))
      have e'' : ‖c‖ = 2 * Real.pi := by simp [hc, abs_of_pos hpi]
      rw [norm_mul, e'']
      ring
    have h4 := symmetrise' (B := t) hwi hwm hu hub hk (waveKer_neg _ n φ t)
      (fun x => by
        rw [abs_of_nonneg ht, abs_of_nonneg (hw0 x)]
        exact mul_le_of_le_one_right ht (hw1 x)) hAw hAu
    refine h3.trans ((mul_le_mul_right (h4.trans (mul_le_mul_left
      (lintegral_waveKer_sq_le hn hφ ht) _)) _).trans ?_)
    set X := constC8 d * Q * (t * ((1 + t ^ 2) ^ 2)⁻¹) * constW2 d with hX
    have hX0 : 0 ≤ X := by positivity
    have e1 : (Aw + Au) / 2 = ENNReal.ofReal (1 / 2) * (Aw + Au) := by
      rw [ENNReal.div_eq_inv_mul, one_div, ENNReal.ofReal_inv_of_pos two_pos]
      simp
    have e2 : (Aw + Au) / 2 + ENNReal.ofReal (2 * Real.pi * t) * Au ≤
        ENNReal.ofReal (1 / 2 + 2 * Real.pi * t) * (Aw + Au) := by
      rw [e1, ENNReal.ofReal_add (by norm_num) (by positivity), add_mul]
      gcongr
      exact le_add_self
    refine (mul_le_mul_right (mul_le_mul_right e2 _) _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hpi.le, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h5 := (time_factor_le t).1
    have h6 := (time_factor_le t).2
    calc Real.pi * X * (1 / 2 + 2 * Real.pi * t) = Real.pi * constC8 d * constW2 d * Q *
          (1 / 2 * (t * ((1 + t ^ 2) ^ 2)⁻¹) +
            2 * Real.pi * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹)) := by rw [hX]; ring
      _ ≤ Real.pi * constC8 d * constW2 d * Q * (1 / 2 * (1 / 2) + 2 * Real.pi * (1 / 4)) := by
          gcongr
      _ = _ := by ring
  -- the remainder
  have h7 : ‖∫ x, R x‖ₑ ≤
      ENNReal.ofReal (1 / 4 * constC9 d * constW0 d * constW2 d * Q) * (Aw + Au) := by
    have h8 : ∀ x, ‖R x‖ₑ ≤ ENNReal.ofReal (constC9 d * Q * (1 / 4)) *
        ENNReal.ofReal (avgW (fun y => u y - u x) x ^ 2) := fun x => by
      have h9 := expansion_const hn hφ hu hub (hub x) ht x
      have e : R x = w x * (frozenDiff n φ u t x - c * ((Real.fourierChar (t * u x) : ℂ) *
          ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u x : ℝ) : ℂ))).re := by
        have e' : c * J x = (w x : ℂ) * (c * ((Real.fourierChar (t * u x) : ℂ) *
            ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u x : ℝ) : ℂ))) := by
          rw [hJ]
          ring
        rw [hR]
        simp only
        rw [e', Complex.re_ofReal_mul, Complex.sub_re, mul_sub]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw1 x)).trans
        ((Complex.abs_re_le_norm _).trans (h9.trans ?_))
      have h6 := (time_factor_le t).2
      gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono h8).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_avgW_sq_le hu hub hAu) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_add_self
    ring
  rw [h1]
  refine (eNorm_add_le _ _).trans ((add_le_add h2 h7).trans (le_of_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  rw [constC13a]
  ring

/-- `⟨φ^x, (D_u - D_s) φ^x⟩ = -∫ |φ(z)|² (u(x+z) - s) dz`. -/
theorem inner_patchD_sub_const (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) {s : ℝ} (hs : |s| ≤ potB d) (x : Pos d) :
    (⟪shift x (checkLp φ), (patchD (fermiLam d) n u - patchD (fermiLam d) n fun _ => s)
      (shift x (checkLp φ))⟫_ℂ).re = -∫ z, ‖(𝓕⁻ φ) z‖ ^ 2 * (u (x + z) - s) := by
  have hΛ := (fermiLam_pos d).ne'
  have hf := hφ.fourier_shift_eq_zero x
  obtain ⟨-, i1, e1⟩ := mul_inner_patchD_self hΛ hn hu hub hf
  obtain ⟨-, i2, e2⟩ := mul_inner_patchD_self hΛ hn (measurable_const (a := s)) (fun _ => hs) hf
  have h1 : ∫ z, ‖(𝓕⁻ φ) z‖ ^ 2 * (u (x + z) - s) =
      (∫ y, u y * ‖shift x (checkLp φ) y‖ ^ 2) - ∫ y, s * ‖shift x (checkLp φ) y‖ ^ 2 := by
    rw [← integral_sub i1 i2, ← integral_add_left_eq_self
      (fun y => u y * ‖shift x (checkLp φ) y‖ ^ 2 - s * ‖shift x (checkLp φ) y‖ ^ 2) x]
    have h2 := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae
      (shift_checkLp_ae φ x)
    refine integral_congr_ae (h2.mono fun z hz => ?_)
    simp only at hz ⊢
    rw [hz, add_sub_cancel_left]
    ring
  have h3 : ∀ {A : ℂ} {r : ℝ}, (fermiLam d : ℂ) * A = (r : ℂ) → A.re = (fermiLam d)⁻¹ * r := by
    intro A r h
    have h4 := congrArg Complex.re h
    rw [Complex.re_ofReal_mul, Complex.ofReal_re] at h4
    rw [← h4, inv_mul_cancel_left₀ hΛ]
  rw [_root_.sub_apply, inner_sub_right, Complex.sub_re, h3 e1, h3 e2, h1]
  field_simp
  ring

/-- **The linear term** (Proposition 13, Step 4). -/
theorem freezing_linear (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) (hwm : Measurable w)
    (hwi : Integrable w) (hAw : IsGradConst w Aw) (hAu : IsGradConst u Au) :
    Integrable (fun x => w x * (⟪shift x (checkLp φ), (patchD (fermiLam d) n u -
        patchD (fermiLam d) n fun _ => u x) (shift x (checkLp φ))⟫_ℂ).re) ∧
      4 * ‖∫ x, w x * (⟪shift x (checkLp φ), (patchD (fermiLam d) n u -
        patchD (fermiLam d) n fun _ => u x) (shift x (checkLp φ))⟫_ℂ).re‖ₑ ≤
          ENNReal.ofReal (wNorm (checkLp φ) ^ 2) * (Aw + Au) := by
  have hk : Integrable fun z => ‖(𝓕⁻ φ) z‖ ^ 2 :=
    ((𝓕⁻ φ).memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have he : ∀ z, ‖(𝓕⁻ φ) (-z)‖ ^ 2 = ‖(𝓕⁻ φ) z‖ ^ 2 := fun z => by
    rw [fourierInv_neg_eq_conj hφ.conj_eq, RCLike.norm_conj]
  obtain ⟨h1, h2⟩ := symmetrise_zero hwi hwm hu hub hk he hAw hAu
  have e : ∀ x, w x * (⟪shift x (checkLp φ), (patchD (fermiLam d) n u -
      patchD (fermiLam d) n fun _ => u x) (shift x (checkLp φ))⟫_ℂ).re =
        -(w x * ∫ z, ‖(𝓕⁻ φ) z‖ ^ 2 * (u (x + z) - u x)) := fun x => by
    rw [inner_patchD_sub_const hn hφ hu hub (hub x) x, mul_neg]
  simp_rw [e]
  constructor
  · refine h1.integral_prod_left.neg.congr (.of_forall fun x => ?_)
    simp only [Pi.neg_apply, integral_const_mul]
  · rw [integral_neg, eNorm_neg]
    refine h2.trans ?_
    gcongr
    rw [ofReal_wNorm_sq (wSq_checkLp_ne_top φ)]
    refine le_of_eq_of_le (lintegral_congr_ae ((checkLp_ae φ).mono fun z hz => ?_))
      (lintegral_enorm_sq_mul_le_wSq _)
    simp only
    rw [hz, mul_comm, Real.eNorm_eq_ofReal (sq_nonneg _), ofReal_norm_sq]

/-- `x ↦ w(x) ⟨φ^x, N φ^x⟩` is integrable for a bounded operator `N`. -/
theorem integrable_mul_form (hwi : Integrable w) (φ : 𝓢(Pos d, ℂ))
    (N : Lp ℂ 2 (volume : Measure (Pos d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos d))) :
    Integrable fun x => w x * (⟪shift x (checkLp φ), N (shift x (checkLp φ))⟫_ℂ).re := by
  have hc : Continuous fun x : Pos d => shift x (checkLp φ) := continuous_shift _
  have h1 : Continuous fun x : Pos d => (⟪shift x (checkLp φ), N (shift x (checkLp φ))⟫_ℂ).re := by
    fun_prop
  refine hwi.mul_bdd (c := ‖checkLp φ‖ * (‖N‖ * ‖checkLp φ‖)) h1.aestronglyMeasurable
    (.of_forall fun x => (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
  rw [LinearIsometryEquiv.norm_map]
  gcongr
  exact (N.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- `x ↦ w(x) frozen(u(x))` is integrable. -/
theorem integrable_mul_frozen (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d)
    (hwi : Integrable w) (n : Pos d) (φ : 𝓢(Pos d, ℂ)) :
    Integrable fun x => w x * frozen (fermiLam d) n φ (u x) := by
  have hc := continuous_frozen (fermiLam d) n φ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -potB d) (b := potB d)).exists_bound_of_continuousOn
    hc.continuousOn
  exact hwi.mul_bdd (c := C) (hc.measurable.comp hu).aestronglyMeasurable
    (.of_forall fun x => hC (u x) (abs_le.1 (hub x)))

/-- **Proposition 13 (freezing the potential).** -/
theorem freezing (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwi : Integrable w) (hAw : IsGradConst w Aw)
    (hAu : IsGradConst u Au) :
    ‖∫ x, w x * ((⟪shift x (checkLp φ), opNeg (patchD (fermiLam d) n u)
        (shift x (checkLp φ))⟫_ℂ).re - frozen (fermiLam d) n φ (u x))‖ₑ ≤
      ENNReal.ofReal (constC13 d * wNorm (checkLp φ) ^ 2) * (Aw + Au) := by
  set Q := wNorm (checkLp φ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have hC := constC13a_nonneg d
  set A := Aw + Au with hA
  set K := ENNReal.ofReal (constC13a d * Q) * A with hK
  -- the term with the index `k` of the series
  set τ : ℕ → ℝ := fun k => (k + 1) * (1 / (2 * 9)) with hτ
  set τ' : ℕ → ℝ := fun k => 2 * (k + 1) * (1 / (2 * 9)) with hτ'
  have hτ0 : ∀ k, 0 ≤ τ k := fun k => by positivity
  have hτ0' : ∀ k, 0 ≤ τ' k := fun k => by positivity
  set G : ℕ → Pos d → ℝ := fun k x => 9 * cosCoef k * (-(w x * (frozenDiff n φ u (τ k) x).re) +
    1 / 4 * (w x * (frozenDiff n φ u (τ' k) x).re)) with hG
  have hMi := integrable_mul_frozenDiff hφ hu hwi
  have hGi : ∀ k, Integrable (G k) := fun k =>
    ((hMi _).neg.add ((hMi _).const_mul _)).const_mul _
  set N := 2 * ‖checkLp φ‖ ^ 2 with hN
  have hGb : ∀ k x, ‖G k x‖ ≤ 9 * cosCoef k * (5 / 4 * N) * w x := fun k x => by
    have h1 : ∀ t, |(frozenDiff n φ u t x).re| ≤ N := fun t =>
      (Complex.abs_re_le_norm _).trans (norm_frozenDiff_le n φ u t x)
    have hc := cosCoef_nonneg k
    have h2 := abs_le.1 (h1 (τ k))
    have h3 := abs_le.1 (h1 (τ' k))
    have h4 : |-(frozenDiff n φ u (τ k) x).re + 1 / 4 * (frozenDiff n φ u (τ' k) x).re| ≤
        5 / 4 * N := abs_le.2 ⟨by linarith, by linarith⟩
    have e : G k x = 9 * cosCoef k * (-(frozenDiff n φ u (τ k) x).re +
        1 / 4 * (frozenDiff n φ u (τ' k) x).re) * w x := by
      simp only [hG]
      ring
    rw [e, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hw0 x), abs_of_nonneg (by positivity : 0 ≤ 9 * cosCoef k)]
    gcongr
    exact hw0 x
  have hGs : Summable fun k => ∫ x, ‖G k x‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => integral_mono (hGi k).norm (hwi.const_mul _) (hGb k)) ?_
    simp_rw [integral_const_mul]
    exact ((hasSum_cosCoef.summable.mul_left 9).mul_right _).mul_right _
  have hsum := hasSum_integral_of_summable_integral_norm hGi hGs
  -- the pointwise identity
  have hpt : ∀ x, w x * ((⟪shift x (checkLp φ), opNeg (patchD (fermiLam d) n u)
      (shift x (checkLp φ))⟫_ℂ).re - frozen (fermiLam d) n φ (u x)) = (∑' k, G k x) -
        1 / 2 * (w x * (⟪shift x (checkLp φ), (patchD (fermiLam d) n u -
          patchD (fermiLam d) n fun _ => u x) (shift x (checkLp φ))⟫_ℂ).re) := fun x => by
    have hb1 : potB d ≤ 1 := (potB_le_half d).trans (by norm_num)
    have h1 := (hasSum_opNeg_sub (isSelfAdjoint_patchD (fermiLam d) n u)
      (isSelfAdjoint_patchD (fermiLam d) n fun _ => u x) (M := 9) (by norm_num)
      (norm_patchD_le (one_le_fermiLam d) hn hub hb1)
      (norm_patchD_le (one_le_fermiLam d) hn (fun _ => hub x) hb1)
      (shift x (checkLp φ))).mul_left (w x)
    rw [inner_opNeg_const hφ] at h1
    have h2 := (tsum_congr (f := fun k => G k x) fun k => by
      simp only [hG, frozenDiff, hτ, hτ']
      ring).trans h1.tsum_eq
    rw [h2]
    ring
  obtain ⟨hLi, hL⟩ := freezing_linear hn hφ hu hub hwm hwi hAw hAu
  have hLi' := hLi.const_mul (1 / 2)
  have hSi : Integrable fun x => ∑' k, G k x := by
    have h1 := ((integrable_mul_form hwi φ (opNeg (patchD (fermiLam d) n u))).sub
      (integrable_mul_frozen hu hub hwi n φ)).add hLi'
    refine h1.congr (.of_forall fun x => ?_)
    have h2 := hpt x
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  simp_rw [hpt]
  rw [integral_sub hSi hLi', ← hsum.tsum_eq, integral_const_mul]
  -- the two bounds
  have b1 : ∀ k, ‖∫ x, G k x‖ₑ ≤ ENNReal.ofReal (45 / 4 * cosCoef k) * K := fun k => by
    have hc := cosCoef_nonneg k
    have h1 := freezing_one_time hn hφ hu hub hwm hw0 hw1 hwi hAw hAu (hτ0 k)
    have h2 := freezing_one_time hn hφ hu hub hwm hw0 hw1 hwi hAw hAu (hτ0' k)
    have e : ∫ x, G k x = 9 * cosCoef k * (-(∫ x, w x * (frozenDiff n φ u (τ k) x).re) +
        1 / 4 * ∫ x, w x * (frozenDiff n φ u (τ' k) x).re) := by
      have hn : Integrable fun x => -(w x * (frozenDiff n φ u (τ k) x).re) := (hMi _).neg
      simp only [hG]
      rw [integral_const_mul, integral_add hn ((hMi _).const_mul _), integral_const_mul,
        integral_neg]
    rw [e, eNorm_mul]
    calc _ ≤ ENNReal.ofReal (9 * cosCoef k) * (K + ENNReal.ofReal (1 / 4) * K) := by
          refine mul_le_mul' (le_of_eq (Real.eNorm_eq_ofReal (by positivity)))
            ((eNorm_add_le _ _).trans (add_le_add ?_ ?_))
          · rw [eNorm_neg]
            exact h1
          · rw [eNorm_mul, Real.eNorm_eq_ofReal (by norm_num)]
            gcongr
      _ = ENNReal.ofReal (9 * cosCoef k) * (ENNReal.ofReal (5 / 4) * K) := by
          rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, ENNReal.ofReal_add zero_le_one
            (by norm_num), ENNReal.ofReal_one, add_mul, one_mul]
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have b2 : ‖∑' k, ∫ x, G k x‖ₑ ≤ ENNReal.ofReal (15 / 4) * K := by
    refine eNorm_tsum_le_tsum_eNorm.trans ((_root_.tsum_le_tsum b1).trans ?_)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (by norm_num) (cosCoef_nonneg k)) (hasSum_cosCoef.summable.mul_left _),
      tsum_mul_left, hasSum_cosCoef.tsum_eq]
    norm_num
  have b3 : ‖1 / 2 * ∫ x, w x * (⟪shift x (checkLp φ), (patchD (fermiLam d) n u -
      patchD (fermiLam d) n fun _ => u x) (shift x (checkLp φ))⟫_ℂ).re‖ₑ ≤
        ENNReal.ofReal (1 / 8 * Q) * A := by
    rw [eNorm_mul, Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_mul (by norm_num), mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hL _)
    rw [← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine eNorm_sub_le.trans ((add_le_add b2 b3).trans (le_of_eq ?_))
  rw [hK, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  rw [constC13]
  ring

/-- **Proposition 13 in `[0,∞]`**, as it is used in the patch inequality. -/
theorem lintegral_freezing_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwi : Integrable w) (hAw : IsGradConst w Aw)
    (hAu : IsGradConst u Au) :
    ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (⟪shift x (checkLp φ),
        opNeg (patchD (fermiLam d) n u) (shift x (checkLp φ))⟫_ℂ).re ≤
      (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (frozen (fermiLam d) n φ (u x))) +
        ENNReal.ofReal (constC13 d * wNorm (checkLp φ) ^ 2) * (Aw + Au) := by
  have h := freezing hn hφ hu hub hwm hw0 hw1 hwi hAw hAu
  have i1 := integrable_mul_form hwi φ (opNeg (patchD (fermiLam d) n u))
  have i2 := integrable_mul_frozen hu hub hwi n φ
  have p1 : ∀ x, 0 ≤ w x * (⟪shift x (checkLp φ), opNeg (patchD (fermiLam d) n u)
      (shift x (checkLp φ))⟫_ℂ).re := fun x =>
    mul_nonneg (hw0 x) (form_nonneg (opNeg_nonneg (isSelfAdjoint_patchD _ _ _)) _)
  have p2 : ∀ x, 0 ≤ w x * frozen (fermiLam d) n φ (u x) := fun x =>
    mul_nonneg (hw0 x) (frozen_nonneg _ _ _ _)
  simp_rw [← ENNReal.ofReal_mul (hw0 _)]
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall p1),
    ← ofReal_integral_eq_lintegral_ofReal i2 (.of_forall p2)]
  simp_rw [mul_sub] at h
  rw [integral_sub i1 i2] at h
  set X := ∫ x, w x * (⟪shift x (checkLp φ), opNeg (patchD (fermiLam d) n u)
      (shift x (checkLp φ))⟫_ℂ).re with hX
  set Y := ∫ x, w x * frozen (fermiLam d) n φ (u x) with hY
  calc ENNReal.ofReal X ≤ ENNReal.ofReal (Y + |X - Y|) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (X - Y)])
    _ = ENNReal.ofReal Y + ‖X - Y‖ₑ := by
        rw [ENNReal.ofReal_add (integral_nonneg p2) (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    _ ≤ _ := by gcongr

end Kinetic
