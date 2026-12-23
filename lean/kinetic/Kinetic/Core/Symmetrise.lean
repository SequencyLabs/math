/-
Kinetic energy at prescribed density: symmetrisation of a double integral with a frozen phase.
Everything in this file is proved.
-/
module

public import Kinetic.Core.Difference
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetrisation (`notes/proof/LOWER.md`, Lemma 12)

Let `w`, `u` be real functions on `ℝ^d` with gradient constants `A_w`, `A_u`, `w` integrable, `u`
bounded, and let `k` be integrable and even.  Then the double integral of
`w(x) e(t u(x)) k(z) (u(x+z) - u(x))`, `e(t) = e^{2πit}`, converges absolutely
(`symmetrise_integrable`) and is at most `½ ∫ |z|² |k(z)| dz · ((A_w + A_u)/2 + 2π B A_u)` if
`|t| |w| ≤ B`.  `symmetrise` is the order `∫ dz ∫ dx`, and `symmetrise'` is the order `∫ dx ∫ dz`.
For `t = 0` one takes `B = 0`, and `w` need not be bounded: `symmetrise_zero`, for real `k`.

The proof is the substitution `(x, z) ↦ (x + z, -z)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Kinetic

variable {d : ℕ}

/-- `|e(s) - e(t)| ≤ 2π |s - t|` for `e(t) = e^{2πit}`. -/
theorem norm_fourierChar_sub_le (s t : ℝ) :
    ‖(Real.fourierChar s : ℂ) - Real.fourierChar t‖ ≤ 2 * Real.pi * |s - t| := by
  have h : (Real.fourierChar s : ℂ) - Real.fourierChar t =
      Real.fourierChar t * ((Real.fourierChar (s - t) : ℂ) - 1) := by
    rw [mul_sub, mul_one, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [h, norm_mul, Circle.norm_coe, one_mul]
  exact norm_fourierChar_sub_one_le _

theorem measurable_fourierChar_comp {X : Type*} [MeasurableSpace X] {u : X → ℝ}
    (hu : Measurable u) (t : ℝ) : Measurable fun x => (Real.fourierChar (t * u x) : ℂ) := by
  have h : Continuous fun s : ℝ => (Real.fourierChar s : ℂ) := by
    have := Real.continuous_fourierChar
    fun_prop
  exact h.measurable.comp (hu.const_mul t)

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lintegral_const_mul_half_add {p q : E → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (c M : ℝ≥0∞) : ∫⁻ x, c * ((p x + q x) / 2 + M * q x) =
      c * (((∫⁻ x, p x) + ∫⁻ x, q x) / 2 + M * ∫⁻ x, q x) := by
  simp only [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_add_left hp]

/-- **Absolute convergence** of the double integral that is bounded in `symmetrise`. -/
theorem symmetrise_integrable {w u : E → ℝ} {k : E → ℂ} {t Bu : ℝ}
    (hw : Integrable w) (hu : Measurable u) (hub : ∀ x, |u x| ≤ Bu) (hk : Integrable k) :
    Integrable (Function.uncurry fun z x : E =>
      (w x : ℂ) * Real.fourierChar (t * u x) * k z * ((u (x + z) - u x : ℝ) : ℂ))
        (volume.prod volume) := by
  have he := measurable_fourierChar_comp hu t
  have h2 : Integrable (fun p : E × E => k p.1 * (w p.2 : ℂ)) := hk.mul_prod hw.ofReal
  have hm : AEStronglyMeasurable (fun p : E × E =>
      (Real.fourierChar (t * u p.2) : ℂ) * ((u (p.2 + p.1) - u p.2 : ℝ) : ℂ))
        (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable
      ((he.comp measurable_snd).mul (Complex.measurable_ofReal.comp ?_))
    exact (hu.comp (measurable_snd.add measurable_fst)).sub (hu.comp measurable_snd)
  refine (h2.mul_bdd (c := Bu + Bu) hm (.of_forall fun p => ?_)).congr
    (.of_forall fun p => by simp only [Function.uncurry]; ring)
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
  exact (norm_sub_le _ _).trans (add_le_add (hub _) (hub _))

/-- `symmetrise` on any finite-dimensional space. -/
theorem symmetrise_aux {w u : E → ℝ} {k : E → ℂ} {t Bu B : ℝ} {Aw Au : ℝ≥0∞}
    (hw : Integrable w) (hwm : Measurable w) (hu : Measurable u) (hub : ∀ x, |u x| ≤ Bu)
    (hk : Integrable k) (heven : ∀ z, k (-z) = k z) (hB : ∀ x, |t| * |w x| ≤ B)
    (hAw : ∀ z, ∫⁻ x, ‖w (x + z) - w x‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 * Aw)
    (hAu : ∀ z, ∫⁻ x, ‖u (x + z) - u x‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 * Au) :
    2 * ‖∫ z, ∫ x, (w x : ℂ) * Real.fourierChar (t * u x) * k z *
        ((u (x + z) - u x : ℝ) : ℂ)‖ₑ ≤
      (∫⁻ z, ‖k z‖ₑ * ‖z‖ₑ ^ 2) *
        ((Aw + Au) / 2 + ENNReal.ofReal (2 * Real.pi * B) * Au) := by
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ |t| * |w 0|).trans (hB 0)
  have he := measurable_fourierChar_comp hu t
  set f : E → E → ℂ := fun z x =>
    (w x : ℂ) * Real.fourierChar (t * u x) * k z * ((u (x + z) - u x : ℝ) : ℂ) with hf
  have hint : ∀ z, Integrable (f z) := fun z => by
    have h2 : AEStronglyMeasurable (fun x => (Real.fourierChar (t * u x) : ℂ) * k z *
        ((u (x + z) - u x : ℝ) : ℂ)) volume := by
      refine Measurable.aestronglyMeasurable ?_
      have : Measurable fun x => u (x + z) - u x := (hu.comp (measurable_add_const z)).sub hu
      exact (he.mul_const _).mul (Complex.measurable_ofReal.comp this)
    have h1 : Integrable fun x => (w x : ℂ) := hw.ofReal
    refine (h1.mul_bdd (c := ‖k z‖ * (Bu + Bu)) h2 (.of_forall fun x => ?_)).congr
      (.of_forall fun x => by simp only [hf]; ring)
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hub _) (hub _))
  set J : E → ℂ := fun z => ∫ x, f z x with hJ
  -- change of variables `x ↦ x + z`
  have hrefl : ∀ z, J (-z) = ∫ x, f (-z) (x + z) := fun z =>
    (integral_add_right_eq_self (fun x => f (-z) x) z).symm
  have hsum : ∀ z, ‖J z + J (-z)‖ₑ ≤ ‖k z‖ₑ * ‖z‖ₑ ^ 2 *
      ((Aw + Au) / 2 + ENNReal.ofReal (2 * Real.pi * B) * Au) := by
    intro z
    rw [hrefl, hJ]
    simp only
    rw [← integral_add (hint z) ((hint (-z)).comp_add_right z)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have pt : ∀ x, ‖f z x + f (-z) (x + z)‖ₑ ≤
        ‖k z‖ₑ * ((‖w (x + z) - w x‖ₑ ^ 2 + ‖u (x + z) - u x‖ₑ ^ 2) / 2 +
          ENNReal.ofReal (2 * Real.pi * B) * ‖u (x + z) - u x‖ₑ ^ 2) := by
      intro x
      set c₁ : ℂ := (Real.fourierChar (t * u (x + z)) : ℂ) with hc₁
      set c₀ : ℂ := (Real.fourierChar (t * u x) : ℂ) with hc₀
      have e1 : f z x + f (-z) (x + z) = -(k z * (((w (x + z) - w x : ℝ) : ℂ) * c₁ +
          (w x : ℂ) * (c₁ - c₀)) * ((u (x + z) - u x : ℝ) : ℂ)) := by
        simp only [hf, heven, add_neg_cancel_right]
        push_cast
        ring
      have e2 : ∀ a : ℝ, ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := fun a => by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      rw [e1, e2, e2, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm (k z),
        ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      set p := w (x + z) - w x
      set r := u (x + z) - u x with hr
      have h1 : ‖(w x : ℂ) * (c₁ - c₀)‖ ≤ 2 * Real.pi * B * |r| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h3 : |t * u (x + z) - t * u x| = |t| * |r| := by rw [← mul_sub, abs_mul]
        calc |w x| * ‖c₁ - c₀‖ ≤ |w x| * (2 * Real.pi * (|t| * |r|)) := by
              rw [← h3]
              gcongr
              exact norm_fourierChar_sub_le _ _
          _ = 2 * Real.pi * (|t| * |w x|) * |r| := by ring
          _ ≤ _ := by gcongr; exact hB x
      have h2 : ‖(p : ℂ) * c₁ + (w x : ℂ) * (c₁ - c₀)‖ ≤ |p| + 2 * Real.pi * B * |r| := by
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) h1)
        rw [norm_mul, hc₁, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      gcongr
      calc _ ≤ (|p| + 2 * Real.pi * B * |r|) * |r| := by gcongr
        _ ≤ _ := by
          have := two_mul_le_add_sq |p| |r|
          rw [sq_abs, sq_abs] at this
          rw [add_mul, mul_assoc _ |r| |r|, abs_mul_abs_self]
          nlinarith
    refine (lintegral_mono pt).trans ?_
    have m1 : Measurable fun x => ‖w (x + z) - w x‖ₑ ^ 2 :=
      (((hwm.comp (measurable_add_const z)).sub hwm).eNorm).pow_const 2
    have m2 : Measurable fun x => ‖u (x + z) - u x‖ₑ ^ 2 :=
      (((hu.comp (measurable_add_const z)).sub hu).eNorm).pow_const 2
    rw [lintegral_const_mul_half_add m1 m2, mul_assoc ‖k z‖ₑ]
    gcongr
    calc _ ≤ (‖z‖ₑ ^ 2 * Aw + ‖z‖ₑ ^ 2 * Au) / 2 +
          ENNReal.ofReal (2 * Real.pi * B) * (‖z‖ₑ ^ 2 * Au) := by
          gcongr
          exacts [hAw z, hAu z, hAu z]
      _ = _ := by simp only [ENNReal.div_eq_inv_mul]; ring
  -- `J` is integrable, `∫ J(-z) = ∫ J(z)`
  have hJi : Integrable J := (symmetrise_integrable hw hu hub hk).integral_prod_left
  have h4 : 2 * ∫ z, J z = ∫ z, (J z + J (-z)) := by
    rw [integral_add hJi hJi.comp_neg, integral_neg_eq_self]
    ring
  have h5 : 2 * ‖∫ z, J z‖ₑ = ‖2 * ∫ z, J z‖ₑ := by
    rw [eNorm_mul]
    congr 1
    rw [← ofReal_norm]
    simp
  rw [h5, h4]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono hsum).trans (le_of_eq ?_))
  have h6 : AEMeasurable (fun z => ‖k z‖ₑ * ‖z‖ₑ ^ 2) volume :=
    hk.aestronglyMeasurable.eNorm.mul (by fun_prop)
  exact lintegral_mul_const'' _ h6

end General

/-- **Symmetrisation**, with the phase `e(t u(x))` frozen at `x`, in the order `∫ dz ∫ dx`.  For
`t = 0` one may take `B = 0`, and no bound on `w` is needed. -/
theorem symmetrise {w u : Pos d → ℝ} {k : Pos d → ℂ} {t Bu B : ℝ} {Aw Au : ℝ≥0∞}
    (hw : Integrable w) (hwm : Measurable w) (hu : Measurable u) (hub : ∀ x, |u x| ≤ Bu)
    (hk : Integrable k) (heven : ∀ z, k (-z) = k z) (hB : ∀ x, |t| * |w x| ≤ B)
    (hAw : IsGradConst w Aw) (hAu : IsGradConst u Au) :
    2 * ‖∫ z, ∫ x, (w x : ℂ) * Real.fourierChar (t * u x) * k z *
        ((u (x + z) - u x : ℝ) : ℂ)‖ₑ ≤
      (∫⁻ z, ‖k z‖ₑ * ‖z‖ₑ ^ 2) *
        ((Aw + Au) / 2 + ENNReal.ofReal (2 * Real.pi * B) * Au) :=
  symmetrise_aux hw hwm hu hub hk heven hB hAw hAu

/-- **Symmetrisation in the order `∫ dx ∫ dz`**, as it is used for freezing the potential. -/
theorem symmetrise' {w u : Pos d → ℝ} {k : Pos d → ℂ} {t Bu B : ℝ} {Aw Au : ℝ≥0∞}
    (hw : Integrable w) (hwm : Measurable w) (hu : Measurable u) (hub : ∀ x, |u x| ≤ Bu)
    (hk : Integrable k) (heven : ∀ z, k (-z) = k z) (hB : ∀ x, |t| * |w x| ≤ B)
    (hAw : IsGradConst w Aw) (hAu : IsGradConst u Au) :
    2 * ‖∫ x, (w x : ℂ) * Real.fourierChar (t * u x) *
        ∫ z, k z * ((u (x + z) - u x : ℝ) : ℂ)‖ₑ ≤
      (∫⁻ z, ‖k z‖ₑ * ‖z‖ₑ ^ 2) *
        ((Aw + Au) / 2 + ENNReal.ofReal (2 * Real.pi * B) * Au) := by
  refine le_of_eq_of_le ?_ (symmetrise hw hwm hu hub hk heven hB hAw hAu)
  rw [integral_integral_swap (symmetrise_integrable (t := t) hw hu hub hk)]
  simp_rw [mul_assoc, integral_const_mul]

/-- The function of `x` that is integrated in `symmetrise'` is integrable. -/
theorem symmetrise_integrable' {w u : Pos d → ℝ} {k : Pos d → ℂ} {t Bu : ℝ}
    (hw : Integrable w) (hu : Measurable u) (hub : ∀ x, |u x| ≤ Bu) (hk : Integrable k) :
    Integrable fun x => (w x : ℂ) * Real.fourierChar (t * u x) *
      ∫ z, k z * ((u (x + z) - u x : ℝ) : ℂ) := by
  refine (symmetrise_integrable (t := t) hw hu hub hk).integral_prod_right.congr
    (.of_forall fun x => ?_)
  simp only [Function.uncurry]
  simp_rw [mul_assoc, integral_const_mul]

/-- **Symmetrisation without a phase**, for a real even kernel `k`; `w` need not be bounded:
`|∫ w(x) ∫ k(z) (u(x+z) - u(x)) dz dx| ≤ ¼ ∫ |z|² |k(z)| dz (A_w + A_u)`.  The double integral
converges absolutely. -/
theorem symmetrise_zero {w u k : Pos d → ℝ} {Bu : ℝ} {Aw Au : ℝ≥0∞}
    (hw : Integrable w) (hwm : Measurable w) (hu : Measurable u) (hub : ∀ x, |u x| ≤ Bu)
    (hk : Integrable k) (heven : ∀ z, k (-z) = k z)
    (hAw : IsGradConst w Aw) (hAu : IsGradConst u Au) :
    Integrable (fun p : Pos d × Pos d => w p.1 * (k p.2 * (u (p.1 + p.2) - u p.1)))
        (volume.prod volume) ∧
      4 * ‖∫ x, w x * ∫ z, k z * (u (x + z) - u x)‖ₑ ≤
        (∫⁻ z, ‖k z‖ₑ * ‖z‖ₑ ^ 2) * (Aw + Au) := by
  have hk' : Integrable fun z => (k z : ℂ) := hk.ofReal
  constructor
  · have h1 := (symmetrise_integrable (t := 0) hw hu hub hk').swap.re
    refine h1.congr (.of_forall fun p => ?_)
    simp only [Function.uncurry, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, zero_mul,
      AddChar.map_zero_eq_one, Circle.coe_one, mul_one, RCLike.re_to_complex]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]
  · have h1 := symmetrise' (t := 0) (B := 0) hw hwm hu hub hk'
      (fun z => by rw [heven]) (fun x => by simp) hAw hAu
    have e : ∫ x, (w x : ℂ) * Real.fourierChar (0 * u x) *
        ∫ z, (k z : ℂ) * ((u (x + z) - u x : ℝ) : ℂ) =
          ((∫ x, w x * ∫ z, k z * (u (x + z) - u x) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [zero_mul, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
      rw [Complex.ofReal_mul, ← integral_complex_ofReal]
      simp only [Complex.ofReal_mul]
    rw [e, mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero] at h1
    have h2 : ∀ a : ℝ, ‖(a : ℂ)‖ₑ = ‖a‖ₑ := fun a => by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    simp only [h2] at h1
    calc 4 * ‖∫ x, w x * ∫ z, k z * (u (x + z) - u x)‖ₑ
        = 2 * (2 * ‖∫ x, w x * ∫ z, k z * (u (x + z) - u x)‖ₑ) := by ring
      _ ≤ 2 * ((∫⁻ z, ‖k z‖ₑ * ‖z‖ₑ ^ 2) * ((Aw + Au) / 2)) := by gcongr
      _ = (∫⁻ z, ‖k z‖ₑ * ‖z‖ₑ ^ 2) * (2 * ((Aw + Au) / 2)) := by ring
      _ = _ := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

end Kinetic
