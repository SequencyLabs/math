/-
Kinetic energy at prescribed density: the bound of one matrix element of the propagator.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Transport
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# One step (`notes/proof/LOWER.md`, Lemma 6)

`one_step`: for `f₂` in the range of `E_n` with `Q(f₁), Q(f₂) < ∞`, `|u| ≤ b` and `t ≥ 0`
`|⟨f₁(· - x), U_u(t) f₂(· - y)⟩| ≤ C₆ Q(f₁) Q(f₂) (1 + X²)^{-N}`,
`X = max(0, t - n·(x-y), |x-y| - 3t)`.  The constant `C₆ = constC6 d` does not depend on `n`, `u`,
`x`, `y`, `t`.

`one_step_direction` is (4.2), the same bound for one direction `e` and one speed `ν`; it follows
from `transport` and Cauchy–Schwarz with the weight `T(z - x)`.  `one_step` takes `e = n`, `ν = 1`,
or `e = -(x-y)/|x-y|`, `ν = -3`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {d : ℕ}

/-- `C₆ = 1 + (π/G(0))^{1/2}`. -/
def constC6 (d : ℕ) : ℝ := 1 + √(Real.pi / slowG (expK d) 0)

theorem one_le_constC6 (d : ℕ) : 1 ≤ constC6 d := le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem constC6_nonneg (d : ℕ) : 0 ≤ constC6 d := zero_le_one.trans (one_le_constC6 d)

/-- `Q(f)² = ∫ T(z - x) |f(z - x)|² dz`. -/
theorem lintegral_shift_wSq (f : Lp ℂ 2 (volume : Measure (Pos d))) (x : Pos d) :
    ∫⁻ z, ENNReal.ofReal (polyT (expK d) (z - x)) * ‖shift x f z‖ₑ ^ 2 = wSq f := by
  rw [wSq, ← lintegral_sub_right_eq_self
    (fun z => ENNReal.ofReal (polyT (expK d) z) * ‖f z‖ₑ ^ 2) x]
  exact lintegral_congr_ae ((shift_ae x f).mono fun z hz => by simp only [hz])

/-- Cauchy–Schwarz with a positive weight: `|⟨f, h⟩|² ≤ ∫ p |f|² ∫ p⁻¹ |h|²`. -/
theorem enorm_inner_sq_le_weight (f h : Lp ℂ 2 (volume : Measure (Pos d))) {p : Pos d → ℝ}
    (hp : Measurable p) (hp0 : ∀ z, 0 < p z) :
    ‖⟪f, h⟫_ℂ‖ₑ ^ 2 ≤ (∫⁻ z, ENNReal.ofReal (p z) * ‖f z‖ₑ ^ 2) *
      ∫⁻ z, ENNReal.ofReal (p z)⁻¹ * ‖h z‖ₑ ^ 2 := by
  have hf : AEMeasurable (fun z => ‖f z‖ₑ) := (Lp.aestronglyMeasurable f).eNorm
  have hh : AEMeasurable (fun z => ‖h z‖ₑ) := (Lp.aestronglyMeasurable h).eNorm
  have hq : AEMeasurable fun z => ENNReal.ofReal √(p z) := hp.sqrt.ennreal_ofReal.aemeasurable
  have hq' : AEMeasurable fun z => ENNReal.ofReal (√(p z))⁻¹ :=
    hp.sqrt.inv.ennreal_ofReal.aemeasurable
  have h1 : ‖⟪f, h⟫_ℂ‖ₑ ≤ ∫⁻ z, ((fun z => ENNReal.ofReal √(p z) * ‖f z‖ₑ) *
      fun z => ENNReal.ofReal (√(p z))⁻¹ * ‖h z‖ₑ) z := by
    rw [L2.inner_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
    have h2 : ENNReal.ofReal √(p z) * ENNReal.ofReal (√(p z))⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        mul_inv_cancel₀ (Real.sqrt_pos.2 (hp0 z)).ne', ENNReal.ofReal_one]
    calc ‖⟪f z, h z⟫_ℂ‖ₑ ≤ ‖f z‖ₑ * ‖h z‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ = (ENNReal.ofReal √(p z) * ENNReal.ofReal (√(p z))⁻¹) * (‖f z‖ₑ * ‖h z‖ₑ) := by
          rw [h2, one_mul]
      _ = _ := by rw [Pi.mul_apply]; ring
  have h3 := h1.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (hq.mul hf) (hq'.mul hh))
  have h4 : ∀ c : ℝ≥0∞, (c ^ (1 / 2 : ℝ)) ^ 2 = c := fun c => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (pow_le_pow_left h3 2).trans (le_of_eq ?_)
  rw [mul_pow, h4, h4]
  congr 1 <;> refine lintegral_congr fun z => ?_
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, mul_pow,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hp0 z).le]
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, mul_pow,
      ← ENNReal.ofReal_pow (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (hp0 z).le]

variable {n : Pos d} {u : Pos d → ℝ}

/-- **(4.2)**: the bound for one direction `e`, `|e| ≤ 1`, and one speed `ν ≤ 2 e·n - 1`. -/
theorem one_step_direction (hn : ‖n‖ = 1) (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d)
    {e : Pos d} (he : ‖e‖ ≤ 1) {ν : ℝ} (hν : ν ≤ 2 * inner ℝ e n - 1)
    {f₁ f₂ : Lp ℂ 2 (volume : Measure (Pos d))} (h₁ : wSq f₁ ≠ ⊤) (h₂ : wSq f₂ ≠ ⊤)
    (hf₂ : patchProj (fermiLam d) n f₂ = f₂) (x y : Pos d) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪shift x f₁, evol (patchD (fermiLam d) n u) t (shift y f₂)⟫_ℂ‖ ^ 2 ≤
      (slowG (expK d) 0)⁻¹ * (wNorm f₁ * wNorm f₂) ^ 2 *
        slowG (expK d) (ν * t - inner ℝ e (x - y)) := by
  have hκ := one_le_expK d
  have hG0 : 0 < slowG (expK d) 0 := slowG_pos hκ 0
  set ψ := evol (patchD (fermiLam d) n u) t (shift y f₂) with hψ
  -- transport with `ϱ = ν t - e·x`
  have h3 := transport hn hu hub he hν (ν * t - inner ℝ e x) (patchProj_shift hf₂ y) ht
  have h4 := (inner_gOp_self hκ e (ν * t - inner ℝ e x - ν * t) ψ).1
  have h5 := (inner_gOp_self hκ e (ν * t - inner ℝ e x) (shift y f₂)).1
  have hG : ∀ r, 0 ≤ slowG (expK d) r := fun r => (slowG_pos hκ r).le
  have h6 : ∫⁻ z, ENNReal.ofReal (polyT (expK d) (z - x))⁻¹ * ‖ψ z‖ₑ ^ 2 ≤
      ENNReal.ofReal (slowG (expK d) 0)⁻¹ * ENNReal.ofReal (∫ z, slowG (expK d)
        (inner ℝ e z + (ν * t - inner ℝ e x - ν * t)) * ‖ψ z‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal h4
      (.of_forall fun z => mul_nonneg (hG _) (sq_nonneg _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [ENNReal.ofReal_mul (hG _), ofReal_norm_sq, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hG0.le)]
    gcongr
    have h7 := slowG_le_polyT_mul hκ he (r := 0)
      (s := inner ℝ e z + (ν * t - inner ℝ e x - ν * t)) (z := x - z)
      (by rw [inner_sub_right]; ring)
    rw [← neg_sub, polyT_neg] at h7
    have h8 := polyT_pos (expK d) (z - x)
    rw [inv_mul_eq_div, le_div_iff₀ hG0, inv_mul_le_iff₀ h8]
    exact h7
  have h7 : ENNReal.ofReal (∫ z, slowG (expK d) (inner ℝ e z + (ν * t - inner ℝ e x)) *
      ‖shift y f₂ z‖ ^ 2) ≤
        ENNReal.ofReal (slowG (expK d) (ν * t - inner ℝ e (x - y))) * wSq f₂ := by
    rw [ofReal_integral_eq_lintegral_ofReal h5
      (.of_forall fun z => mul_nonneg (hG _) (sq_nonneg _)), ← lintegral_shift_wSq f₂ y,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [ENNReal.ofReal_mul (hG _), ofReal_norm_sq, ← mul_assoc, ← ENNReal.ofReal_mul (hG _)]
    gcongr
    refine (slowG_le_polyT_mul hκ he (s := ν * t - inner ℝ e (x - y)) (z := z - y) ?_).trans_eq
      (mul_comm _ _)
    simp only [inner_sub_right]
    ring
  have h8 : ‖⟪shift x f₁, ψ⟫_ℂ‖ₑ ^ 2 ≤ wSq f₁ * (ENNReal.ofReal (slowG (expK d) 0)⁻¹ *
      (ENNReal.ofReal (slowG (expK d) (ν * t - inner ℝ e (x - y))) * wSq f₂)) := by
    refine (enorm_inner_sq_le_weight (shift x f₁) ψ
      ((continuous_polyT (expK d)).measurable.comp (measurable_sub_const x))
        fun z => polyT_pos (expK d) (z - x)).trans ?_
    simp only [Function.comp_apply]
    rw [lintegral_shift_wSq]
    gcongr
    exact h6.trans (by gcongr; exact (ENNReal.ofReal_le_ofReal h3).trans h7)
  rw [← ofReal_wNorm_sq h₁, ← ofReal_wNorm_sq h₂, ← ofReal_norm_sq, ← ENNReal.ofReal_mul (hG _),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hG0.le), ← ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 hG0.le)
      (mul_nonneg (hG _) (sq_nonneg _))))] at h8
  refine h8.trans (le_of_eq ?_)
  ring

/-- **Lemma 6 (one step).** -/
theorem one_step (hn : ‖n‖ = 1) (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d)
    {f₁ f₂ : Lp ℂ 2 (volume : Measure (Pos d))} (h₁ : wSq f₁ ≠ ⊤) (h₂ : wSq f₂ ≠ ⊤)
    (hf₂ : patchProj (fermiLam d) n f₂ = f₂) (x y : Pos d) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪shift x f₁, evol (patchD (fermiLam d) n u) t (shift y f₂)⟫_ℂ‖ ≤
      constC6 d * wNorm f₁ * wNorm f₂ * linkW (expN d) n (x - y) t := by
  have hG0 : 0 < slowG (expK d) 0 := slowG_pos (one_le_expK d) 0
  have hQ1 := wNorm_nonneg f₁
  have hQ2 := wNorm_nonneg f₂
  have hW := linkW_pos (expN d) n (x - y) t
  have hC6 := constC6_nonneg d
  -- the case of a positive `X`, reached with a direction `e` and a speed `ν`
  have key : ∀ (e : Pos d) (ν : ℝ), ‖e‖ ≤ 1 → ν ≤ 2 * inner ℝ e n - 1 →
      ν * t - inner ℝ e (x - y) = linkX n (x - y) t →
      ‖⟪shift x f₁, evol (patchD (fermiLam d) n u) t (shift y f₂)⟫_ℂ‖ ≤
        constC6 d * wNorm f₁ * wNorm f₂ * linkW (expN d) n (x - y) t := by
    intro e ν he hν hX
    have h3 := one_step_direction hn hu hub he hν h₁ h₂ hf₂ x y ht
    rw [hX] at h3
    have h4 : slowG (expK d) (linkX n (x - y) t) ≤
        Real.pi * linkW (expN d) n (x - y) t ^ 2 := by
      refine (slowG_succ_le (j := 2 * expN d) (linkX_nonneg n (x - y) t)).trans (le_of_eq ?_)
      rw [linkW, inv_pow, ← pow_mul, mul_comm (expN d)]
    have h5 : ‖⟪shift x f₁, evol (patchD (fermiLam d) n u) t (shift y f₂)⟫_ℂ‖ ^ 2 ≤
        (√(Real.pi / slowG (expK d) 0) * wNorm f₁ * wNorm f₂ *
          linkW (expN d) n (x - y) t) ^ 2 := by
      refine h3.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_))
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg Real.pi_pos.le hG0.le)]
      field_simp
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    refine h5.trans ?_
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  rcases le_or_gt (linkX n (x - y) t) 0 with h0 | h0
  · have h3 : linkW (expN d) n (x - y) t = 1 := by
      rw [linkW, le_antisymm h0 (linkX_nonneg n (x - y) t)]
      simp
    rw [h3, mul_one]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_evol_apply (isSelfAdjoint_patchD _ _ _), LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    calc ‖f₁‖ * ‖f₂‖ ≤ wNorm f₁ * wNorm f₂ :=
          mul_le_mul (norm_le_wNorm h₁) (norm_le_wNorm h₂) (norm_nonneg _) hQ1
      _ ≤ constC6 d * (wNorm f₁ * wNorm f₂) :=
          le_mul_of_one_le_left (mul_nonneg hQ1 hQ2) (one_le_constC6 d)
      _ = _ := by ring
  · have h1 : linkX n (x - y) t = max (t - inner ℝ n (x - y)) (‖x - y‖ - 3 * t) := by
      have h2 : linkX n (x - y) t =
        max 0 (max (t - inner ℝ n (x - y)) (‖x - y‖ - 3 * t)) := rfl
      rw [h2] at h0 ⊢
      exact max_eq_right_of_lt ((lt_max_iff.1 h0).resolve_left (lt_irrefl _))
    rcases le_total (‖x - y‖ - 3 * t) (t - inner ℝ n (x - y)) with h2 | h2
    · refine key n 1 hn.le ?_ ?_
      · rw [real_inner_self_eq_norm_sq, hn]
        norm_num
      · rw [h1, max_eq_left h2, one_mul]
    · rw [max_eq_right h2] at h1
      have h3 : 0 < ‖x - y‖ := by linarith
      have he : ‖-(‖x - y‖⁻¹ • (x - y))‖ = 1 := by
        rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']
      refine key (-(‖x - y‖⁻¹ • (x - y))) (-3) he.le ?_ ?_
      · have h4 := abs_real_inner_le_norm (-(‖x - y‖⁻¹ • (x - y))) n
        rw [he, hn, one_mul] at h4
        linarith [(abs_le.1 h4).1]
      · rw [h1, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ h3.ne']
        ring

end Kinetic
