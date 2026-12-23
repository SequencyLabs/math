/-
Kinetic energy at prescribed density: the inequality on one patch in momentum space.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Lower.Freezing

/-!
# The patch inequality (`notes/proof/LOWER.md`, Lemmas 14 and 15)

Lemma 14 is `IsBessel.tsum_form_fourierMul_le` in `Kinetic/Core/Patch.lean`.

* `IsLocalData χ u A_χ A_u g f` collects the hypotheses of the local theorem.
* For a centre `c ∈ ℝ^d`: `patchKin c f = ∫ |ξ|² R_c² |f̂|²`,
  `patchPot u c f = Λ ∫ (b - u) |R_c(p) f|²` and
  `patchCl χ u c = ∫ χ(x)² ∫ R_c(ξ)² (Λ² + Λ u(x) - |ξ|²)₊ dξ dx`, all in `[0,∞]`, with
  `Λ = fermiLam d`, `b = potB d`.
* `patch_inequality` is (7.1):
  `(Λ² + Λ b) ∑_j ‖R_c(p) f_j‖² ≤ ∑_j (patchKin c f_j + patchPot u c f_j) + patchCl χ u c
     + C₁₅ 1_{|c| ≤ Λ + 3/4} (A_χ + A_u)`.

The three cases are `patch_outside` (one function at a time, no error), `patch_shell` (Lemma 14 with
the negative part of the patch operator, then `lintegral_freezing_le`) and `patch_inside` (Lemma 14
with `N = m₁(p) + Λ (u + b)`, then `symmetrise_zero`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {d : ℕ} {ι : Type*}

/-- The hypotheses of the local lower bound: a cutoff `0 ≤ χ ≤ 1` in `L²`, a potential `|u| ≤ b`,
their gradient constants, a Bessel family `g` and the family `f_j = χ g_j`. -/
structure IsLocalData (χ u : Pos d → ℝ) (Aχ Au : ℝ≥0∞)
    (g f : ι → Lp ℂ 2 (volume : Measure (Pos d))) : Prop where
  measurable_chi : Measurable χ
  chi_nonneg : ∀ x, 0 ≤ χ x
  chi_le_one : ∀ x, χ x ≤ 1
  memLp_chi : MemLp χ 2 volume
  measurable_pot : Measurable u
  abs_pot_le : ∀ x, |u x| ≤ potB d
  gradConst_chi : IsGradConst χ Aχ
  gradConst_pot : IsGradConst u Au
  isBessel : IsBessel g
  ae_eq : ∀ j, f j =ᵐ[volume] fun x => (χ x : ℂ) * g j x

/-- `∫ |ξ|² R_c(ξ)² |f̂(ξ)|² dξ`. -/
def patchKin (c : Pos d) (f : Lp ℂ 2 (volume : Measure (Pos d))) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖ξ‖ₑ ^ 2 * (‖patchR c ξ‖ₑ ^ 2 * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2)

/-- `Λ ∫ (b - u) |R_c(p) f|² dx`. -/
def patchPot (u : Pos d → ℝ) (c : Pos d) (f : Lp ℂ 2 (volume : Measure (Pos d))) : ℝ≥0∞ :=
  ENNReal.ofReal (fermiLam d) *
    ∫⁻ x, ENNReal.ofReal (potB d - u x) * ‖fourierMul (patchR c) f x‖ₑ ^ 2

/-- `∫ χ(x)² ∫ R_c(ξ)² (Λ² + Λ u(x) - |ξ|²)₊ dξ dx`. -/
def patchCl (χ u : Pos d → ℝ) (c : Pos d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * ∫⁻ ξ, ‖patchR c ξ‖ₑ ^ 2 *
    ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2)

/-- `C₁₅ = 4 Λ q₁² max(C₁₃, ¼)`. -/
def constC15 (d : ℕ) : ℝ := 4 * fermiLam d * constQ1 d ^ 2 * max (constC13 d) (1 / 4)

theorem constC15_nonneg (d : ℕ) : 0 ≤ constC15 d := by
  have := fermiLam_pos d
  have := (constC13_nonneg d).trans (le_max_left _ (1 / 4 : ℝ))
  unfold constC15
  positivity

/-- `‖R_c(p) f‖² = ∫ R_c² |f̂|²`. -/
theorem enorm_fourierMul_patchR_sq (c : Pos d) (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    ‖fourierMul (patchR c) f‖ₑ ^ 2 =
      ∫⁻ ξ, ‖patchR c ξ‖ₑ ^ 2 * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2 := by
  have h1 : ‖fourierMul (patchR c) f‖ₑ = ‖(𝓕 (fourierMul (patchR c) f) :
      Lp ℂ 2 (volume : Measure (Pos d)))‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [h1, lp_enorm_sq]
  refine lintegral_congr_ae ((fourier_fourierMul_ae (memLp_top_schwartz (patchR c)) f).mono
    fun ξ hξ => ?_)
  simp only
  rw [hξ, eNorm_smul, mul_pow]

/-! ## Real form of the terms -/

/-- `∫ |f|² = ‖f‖²`, with integrability. -/
theorem integral_norm_sq_lp (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    Integrable (fun x => ‖f x‖ ^ 2) ∧ ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : Integrable fun x => ‖f x‖ ^ 2 := (Lp.memLp f).integrable_norm_pow two_ne_zero
  refine ⟨h1, ?_⟩
  have h2 := ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun x => sq_nonneg _)
  simp_rw [ofReal_norm_sq] at h2
  rw [← lp_enorm_sq, ← ofReal_norm_sq] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).1 h2

/-- `∫ |f̂|² = ‖f‖²`, with integrability. -/
theorem integral_norm_sq_fourier (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    Integrable (fun ξ => ‖(𝓕 f : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) ∧
      ∫ ξ, ‖(𝓕 f : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := integral_norm_sq_lp (𝓕 f : Lp ℂ 2 (volume : Measure (Pos d)))
  rwa [Lp.norm_fourier_eq] at h

/-- The transform of `R_c(p) f` vanishes on `|ξ - c| ≥ 1/4`. -/
theorem fourier_patchR_eq_zero (c : Pos d) (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    ∀ᵐ ξ, ξ ∉ Metric.ball c (1 / 4) →
      (𝓕 (fourierMul (patchR c) f) : Lp ℂ 2 (volume : Measure (Pos d))) ξ = 0 :=
  fourier_fourierMul_eq_zero (fun ξ hξ => patchR_eq_zero (by
    rw [mem_ball_iff_norm, not_lt] at hξ
    exact hξ)) f

/-- `patchKin + patchPot` as a real number. -/
theorem patchKin_add_patchPot {u : Pos d → ℝ} (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d)
    (c : Pos d) (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    Integrable (fun ξ => ‖ξ‖ ^ 2 *
        ‖(𝓕 (fourierMul (patchR c) f) : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) ∧
      Integrable (fun x => u x * ‖fourierMul (patchR c) f x‖ ^ 2) ∧
        patchKin c f + patchPot u c f = ENNReal.ofReal ((∫ ξ, ‖ξ‖ ^ 2 *
          ‖(𝓕 (fourierMul (patchR c) f) : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) +
            fermiLam d * (potB d * ‖fourierMul (patchR c) f‖ ^ 2 -
              ∫ x, u x * ‖fourierMul (patchR c) f x‖ ^ 2)) := by
  have hG : ∀ G : Lp ℂ 2 (volume : Measure (Pos d)), G = fourierMul (patchR c) f →
      Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) ∧
      Integrable (fun x => u x * ‖G x‖ ^ 2) ∧
        patchKin c f + patchPot u c f = ENNReal.ofReal
          ((∫ ξ, ‖ξ‖ ^ 2 * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) +
            fermiLam d * (potB d * ‖G‖ ^ 2 - ∫ x, u x * ‖G x‖ ^ 2)) := by
    intro G hG
    have hΛ := fermiLam_pos d
    obtain ⟨n1, n2⟩ := integral_norm_sq_lp G
    obtain ⟨f1, -⟩ := integral_norm_sq_fourier G
    have h0 : ∀ᵐ ξ, ξ ∉ Metric.ball c (1 / 4) →
        (𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ = 0 := by
      rw [hG]
      exact fourier_patchR_eq_zero c f
    have i1 : Integrable fun ξ => ‖ξ‖ ^ 2 *
        ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2 := by
      refine (f1.const_mul ((‖c‖ + 1 / 4) ^ 2)).mono' (AEStronglyMeasurable.mul (by fun_prop)
        f1.aestronglyMeasurable) (h0.mono fun ξ hξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hm : ξ ∈ Metric.ball c (1 / 4)
      · gcongr
        have h1 : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by simpa using norm_add_le (ξ - c) c
        have h2 : ‖ξ - c‖ < 1 / 4 := mem_ball_iff_norm.1 hm
        linarith
      · rw [hξ hm]
        simp
    have i2 : Integrable fun x => u x * ‖G x‖ ^ 2 :=
      n1.bdd_mul (c := potB d) hu.aestronglyMeasurable
        (.of_forall fun x => by simpa [Real.norm_eq_abs] using hub x)
    refine ⟨i1, i2, ?_⟩
    have i3 : Integrable fun x => (potB d - u x) * ‖G x‖ ^ 2 := by
      refine ((n1.const_mul (potB d)).sub i2).congr (.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    have p3 : ∀ x, 0 ≤ (potB d - u x) * ‖G x‖ ^ 2 := fun x =>
      mul_nonneg (by linarith [(abs_le.1 (hub x)).2]) (sq_nonneg _)
    have e3 : ∫ x, (potB d - u x) * ‖G x‖ ^ 2 =
        potB d * ‖G‖ ^ 2 - ∫ x, u x * ‖G x‖ ^ 2 := by
      rw [← n2, ← integral_const_mul, ← integral_sub (n1.const_mul _) i2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      ring
    have k1 : patchKin c f = ENNReal.ofReal
        (∫ ξ, ‖ξ‖ ^ 2 * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun _ => by positivity), patchKin]
      refine lintegral_congr_ae ((fourier_fourierMul_ae (memLp_top_schwartz (patchR c)) f).mono
        fun ξ hξ => ?_)
      simp only
      rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm_sq, ofReal_norm_sq, hG, hξ, eNorm_smul,
        mul_pow]
    have k2 : patchPot u c f = ENNReal.ofReal (fermiLam d *
        (potB d * ‖G‖ ^ 2 - ∫ x, u x * ‖G x‖ ^ 2)) := by
      rw [ENNReal.ofReal_mul hΛ.le, ← e3,
        ofReal_integral_eq_lintegral_ofReal i3 (.of_forall p3), patchPot, ← hG]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul (by linarith [(abs_le.1 (hub x)).2]), ofReal_norm_sq]
    rw [k1, k2, ← ENNReal.ofReal_add (integral_nonneg fun _ => by positivity)
      (mul_nonneg hΛ.le (e3 ▸ integral_nonneg p3))]
  exact hG _ rfl

/-- The error terms of the two cases, with the gradient constant `4 A_χ` of `χ²`. -/
theorem error_le_constC15 {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ max (constC13 d) (1 / 4))
    (Aχ Au : ℝ≥0∞) : ENNReal.ofReal (fermiLam d) * (ENNReal.ofReal (C * constQ1 d ^ 2) *
      (4 * Aχ + Au)) ≤ ENNReal.ofReal (constC15 d) * (Aχ + Au) := by
  have hΛ := fermiLam_pos d
  have h1 : 4 * Aχ + Au ≤ ENNReal.ofReal 4 * (Aχ + Au) := by
    rw [ENNReal.ofReal_ofNat, mul_add]
    gcongr
    exact le_mul_of_one_le_left' (by norm_num)
  refine (mul_le_mul_right (mul_le_mul_right h1 _) _).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hΛ.le, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc _ = 4 * fermiLam d * constQ1 d ^ 2 * C := by ring
    _ ≤ _ := by
      rw [constC15]
      gcongr

/-- `χ²` as a weight. -/
theorem IsLocalData.chi_sq {χ u : Pos d → ℝ} {Aχ Au : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f) :
    Measurable (fun x => χ x ^ 2) ∧ (∀ x, 0 ≤ χ x ^ 2) ∧ (∀ x, χ x ^ 2 ≤ 1) ∧
      Integrable (fun x => χ x ^ 2) ∧ IsGradConst (fun x => χ x ^ 2) (4 * Aχ) := by
  refine ⟨h.measurable_chi.pow_const 2, fun x => sq_nonneg _,
    fun x => pow_le_one₀ (h.chi_nonneg x) (h.chi_le_one x), h.memLp_chi.integrable_sq, ?_⟩
  have h1 := h.gradConst_chi.sq (M := 1) (.of_forall fun x => by
    rw [abs_of_nonneg (h.chi_nonneg x)]
    exact h.chi_le_one x)
  simpa using h1

theorem fourierMul_nonneg {m : Pos d → ℝ} (h0 : ∀ ξ, 0 ≤ m ξ)
    (hm : MemLp (fun ξ => (m ξ : ℂ)) ∞ (volume : Measure (Pos d))) :
    0 ≤ (fourierMul (fun ξ => (m ξ : ℂ)) :
      Lp ℂ 2 (volume : Measure (Pos d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos d))) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨(isSelfAdjoint_fourierMul _).isSymmetric, fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re,
    (inner_fourierMul_self hm f).2]
  exact integral_nonneg fun _ => mul_nonneg (h0 _) (sq_nonneg _)

theorem mulFn_nonneg {a : Pos d → ℝ} (h0 : ∀ x, 0 ≤ a x)
    (ha : MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure (Pos d))) :
    0 ≤ (mulFn (fun x => (a x : ℂ)) :
      Lp ℂ 2 (volume : Measure (Pos d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos d))) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨(isSelfAdjoint_mulFn _).isSymmetric, fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re,
    (inner_mulFn_self ha f).2]
  exact integral_nonneg fun _ => mul_nonneg (h0 _) (sq_nonneg _)

/-! ## The three cases -/

/-- **Outside**: `|c| > Λ + 3/4`. -/
theorem patch_outside {c : Pos d} (hc : fermiLam d + 3 / 4 < ‖c‖) (u : Pos d → ℝ)
    (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) * ‖fourierMul (patchR c) f‖ₑ ^ 2 ≤
      patchKin c f + patchPot u c f := by
  have hΛ := one_le_fermiLam d
  have hb := potB_pos d
  have hb' := potB_le_half d
  refine le_trans ?_ le_self_add
  rw [enorm_fourierMul_patchR_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, patchKin]
  refine lintegral_mono fun ξ => ?_
  rcases le_or_gt (1 / 4) ‖ξ - c‖ with h | h
  · rw [patchR_eq_zero h]
    simp
  · refine mul_le_mul_left ?_ _
    rw [← ofReal_norm_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖c‖ ≤ ‖ξ - c‖ + ‖ξ‖ := by
      rw [← norm_neg (ξ - c), neg_sub]
      simpa using norm_add_le (c - ξ) ξ
    nlinarith

/-- **Shell**: `| |c| - Λ | ≤ 3/4`. -/
theorem patch_shell {χ u : Pos d → ℝ} {Aχ Au : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f) {c : Pos d}
    (hc : |‖c‖ - fermiLam d| ≤ 3 / 4) :
    ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) *
        ∑' j, ‖fourierMul (patchR c) (f j)‖ₑ ^ 2 ≤
      ∑' j, (patchKin c (f j) + patchPot u c (f j)) + patchCl χ u c +
        ENNReal.ofReal (constC15 d) * (Aχ + Au) := by
  have hΛ := one_le_fermiLam d
  have hΛ0 := fermiLam_pos d
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_sub, abs_neg, abs_of_pos hΛ0] at hc
    linarith
  set n := ‖c‖⁻¹ • c with hndef
  have hn : ‖n‖ = 1 := by
    rw [hndef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0)]
  have hφ : IsPatchSymbol (fermiLam d) n (patchR c) := isPatchSymbol_patchR hc0 hc
  have hu := h.measurable_pot
  have hub := h.abs_pot_le
  obtain ⟨w1, w2, w3, w4, w5⟩ := h.chi_sq
  have hD := isSelfAdjoint_patchD (fermiLam d) n u
  -- one function: `(Λ² + Λ b) ‖G‖² = T - Λ ⟨G, D G⟩`
  have key : ∀ j, (fermiLam d ^ 2 + fermiLam d * potB d) *
      ‖fourierMul (patchR c) (f j)‖ ^ 2 ≤ ((∫ ξ, ‖ξ‖ ^ 2 *
          ‖(𝓕 (fourierMul (patchR c) (f j)) : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) +
            fermiLam d * (potB d * ‖fourierMul (patchR c) (f j)‖ ^ 2 -
              ∫ x, u x * ‖fourierMul (patchR c) (f j) x‖ ^ 2)) -
        fermiLam d * (⟪fourierMul (patchR c) (f j),
          patchD (fermiLam d) n u (fourierMul (patchR c) (f j))⟫_ℂ).re := by
    intro j
    obtain ⟨i1, i2, -⟩ := patchKin_add_patchPot hu hub c (f j)
    obtain ⟨n1, n2⟩ := integral_norm_sq_fourier (fourierMul (patchR c) (f j))
    set G := fourierMul (patchR c) (f j) with hG
    have hsupp : ∀ᵐ ξ, ξ ∉ Metric.closedBall (fermiLam d • n) 1 →
        (𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ = 0 :=
      fourier_fourierMul_eq_zero (fun ξ hξ => hφ.eq_zero ξ (by
        rw [mem_closedBall_iff_norm, not_le] at hξ
        exact hξ.le)) (f j)
    obtain ⟨-, -, e⟩ := mul_inner_patchD_self hΛ0.ne' hn hu hub hsupp
    have e1 := congrArg Complex.re e
    rw [Complex.re_ofReal_mul, Complex.ofReal_re] at e1
    have e2 : ∫ ξ, (‖ξ‖ ^ 2 - fermiLam d ^ 2) *
        ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2 =
          (∫ ξ, ‖ξ‖ ^ 2 * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) -
            fermiLam d ^ 2 * ‖G‖ ^ 2 := by
      rw [← n2, ← integral_const_mul, ← integral_sub i1 (n1.const_mul _)]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only
      ring
    rw [e1, e2]
    linarith
  have s1 := tsum_ofReal_le_add_form (opNeg_add_nonneg hD)
    (fun j => fourierMul (patchR c) (f j)) hΛ0.le key
  have s2 := h.isBessel.tsum_form_fourierMul_le (conj_patchR c) h.measurable_chi (C := 1)
    (fun x => by
      rw [abs_of_nonneg (h.chi_nonneg x)]
      exact h.chi_le_one x) h.ae_eq (opNeg_nonneg hD)
  have s3 := lintegral_freezing_le hn hφ hu hub w1 w2 w3 w4 w5 h.gradConst_pot
  rw [wNorm_checkLp_patchR] at s3
  have s4 : ENNReal.ofReal (fermiLam d) * ∫⁻ x, ENNReal.ofReal (χ x ^ 2) *
      ENNReal.ofReal (frozen (fermiLam d) n (patchR c) (u x)) = patchCl χ u c := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, patchCl]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_mul_frozen hφ hΛ0 hn (u x), ENNReal.ofReal_mul hΛ0.le]
    ring
  have hb0 : 0 ≤ fermiLam d ^ 2 + fermiLam d * potB d := by
    have := potB_pos d
    positivity
  simp_rw [ENNReal.ofReal_mul hb0, ofReal_norm_sq] at s1
  rw [ENNReal.tsum_mul_left] at s1
  refine s1.trans ?_
  rw [add_assoc]
  refine add_le_add (le_of_eq (tsum_congr fun j =>
    (patchKin_add_patchPot hu hub c (f j)).2.2.symm)) ?_
  refine (mul_le_mul_right (s2.trans s3) _).trans ?_
  rw [mul_add, s4]
  exact add_le_add le_rfl (error_le_constC15 (constC13_nonneg d) (le_max_left _ _) Aχ Au)

/-- **Inside**: `|c| < Λ - 3/4`. -/
theorem patch_inside {χ u : Pos d → ℝ} {Aχ Au : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f) {c : Pos d}
    (hc : ‖c‖ < fermiLam d - 3 / 4) :
    ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) *
        ∑' j, ‖fourierMul (patchR c) (f j)‖ₑ ^ 2 ≤
      ∑' j, (patchKin c (f j) + patchPot u c (f j)) + patchCl χ u c +
        ENNReal.ofReal (constC15 d) * (Aχ + Au) := by
  have hΛ := one_le_fermiLam d
  have hΛ0 := fermiLam_pos d
  have hb := potB_pos d
  have hb2 := potB_le_half d
  have hu := h.measurable_pot
  have hub := h.abs_pot_le
  obtain ⟨w1, w2, w3, w4, w5⟩ := h.chi_sq
  -- the operator `N = m₁(p) + Λ (u + b)`
  set m : Pos d → ℝ := (Metric.closedBall (0 : Pos d) (fermiLam d - 1 / 2)).indicator
    fun ξ => fermiLam d ^ 2 - fermiLam d * potB d - ‖ξ‖ ^ 2 with hm
  have hmb : ∀ ξ, ‖ξ - c‖ < 1 / 4 → m ξ = fermiLam d ^ 2 - fermiLam d * potB d - ‖ξ‖ ^ 2 :=
    fun ξ hξ => Set.indicator_of_mem (by
      have h1 : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by simpa using norm_add_le (ξ - c) c
      rw [mem_closedBall_zero_iff]
      linarith) _
  have hpos : ∀ ξ : Pos d, ‖ξ‖ ≤ fermiLam d - 1 / 2 →
      0 ≤ fermiLam d ^ 2 - fermiLam d * potB d - ‖ξ‖ ^ 2 := fun ξ hξ => by
    have h1 := norm_nonneg ξ
    nlinarith
  have hm0 : ∀ ξ, 0 ≤ m ξ := Set.indicator_nonneg fun ξ hξ =>
    hpos ξ (mem_closedBall_zero_iff.1 hξ)
  have hmm : Measurable m := Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hmL : MemLp (fun ξ => (m ξ : ℂ)) ∞ (volume : Measure (Pos d)) :=
    memLp_top_ofReal hmm (C := fermiLam d ^ 2) fun ξ => by
      rw [abs_of_nonneg (hm0 ξ)]
      by_cases hξ : ξ ∈ Metric.closedBall (0 : Pos d) (fermiLam d - 1 / 2)
      · rw [hm, Set.indicator_of_mem hξ]
        have : 0 ≤ fermiLam d * potB d := by positivity
        linarith [sq_nonneg ‖ξ‖]
      · rw [hm, Set.indicator_of_notMem hξ]
        positivity
  set a : Pos d → ℝ := fun x => fermiLam d * (u x + potB d) with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => mul_nonneg hΛ0.le (by linarith [(abs_le.1 (hub x)).1])
  have haL : MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure (Pos d)) :=
    memLp_top_ofReal ((hu.add_const _).const_mul _) (C := fermiLam d * (potB d + potB d))
      fun x => by
        rw [abs_of_nonneg (ha0 x)]
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hub x)).2]) hΛ0.le
  set N : Lp ℂ 2 (volume : Measure (Pos d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos d)) :=
    fourierMul (fun ξ => (m ξ : ℂ)) + mulFn (fun x => (a x : ℂ)) with hN
  have hN0 : 0 ≤ N := add_nonneg (fourierMul_nonneg hm0 hmL) (mulFn_nonneg ha0 haL)
  -- the form of `N` on functions whose transform lives on `|ξ - c| < 1/4`
  have form : ∀ G : Lp ℂ 2 (volume : Measure (Pos d)),
      (∀ᵐ ξ, ξ ∉ Metric.ball c (1 / 4) → (𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ = 0) →
      Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) →
      Integrable (fun x => u x * ‖G x‖ ^ 2) →
      (⟪G, N G⟫_ℂ).re = fermiLam d ^ 2 * ‖G‖ ^ 2 -
        (∫ ξ, ‖ξ‖ ^ 2 * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2) +
          fermiLam d * ∫ x, u x * ‖G x‖ ^ 2 := by
    intro G hG i1 i2
    obtain ⟨n1, n2⟩ := integral_norm_sq_fourier G
    obtain ⟨g1, g2⟩ := integral_norm_sq_lp G
    have e1 : ∫ ξ, m ξ * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2 =
        (fermiLam d ^ 2 - fermiLam d * potB d) * ‖G‖ ^ 2 -
          ∫ ξ, ‖ξ‖ ^ 2 * ‖(𝓕 G : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2 := by
      rw [← n2, ← integral_const_mul, ← integral_sub (n1.const_mul _) i1]
      refine integral_congr_ae (hG.mono fun ξ hξ => ?_)
      simp only
      by_cases h1 : ξ ∈ Metric.ball c (1 / 4)
      · rw [hmb ξ (mem_ball_iff_norm.1 h1)]
        ring
      · rw [hξ h1]
        simp
    have e2 : ∫ x, a x * ‖G x‖ ^ 2 =
        fermiLam d * (∫ x, u x * ‖G x‖ ^ 2) + fermiLam d * potB d * ‖G‖ ^ 2 := by
      rw [← g2, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i2.const_mul _) (g1.const_mul _)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [ha]
      ring
    rw [hN, _root_.add_apply, inner_add_right, Complex.add_re, (inner_fourierMul_self hmL G).2,
      (inner_mulFn_self haL G).2, Complex.ofReal_re, Complex.ofReal_re, e1, e2]
    ring
  -- one function
  have hb0 : 0 ≤ fermiLam d ^ 2 + fermiLam d * potB d := by positivity
  have key : ∀ j, ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) *
      ‖fourierMul (patchR c) (f j)‖ₑ ^ 2 ≤ (patchKin c (f j) + patchPot u c (f j)) +
        ENNReal.ofReal (⟪fourierMul (patchR c) (f j), N (fourierMul (patchR c) (f j))⟫_ℂ).re := by
    intro j
    obtain ⟨i1, i2, e⟩ := patchKin_add_patchPot hu hub c (f j)
    rw [e, ← ofReal_norm_sq, ← ENNReal.ofReal_mul hb0,
      form _ (fourier_patchR_eq_zero c (f j)) i1 i2]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
    ring
  have s1 : ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) *
      ∑' j, ‖fourierMul (patchR c) (f j)‖ₑ ^ 2 ≤
        ∑' j, (patchKin c (f j) + patchPot u c (f j)) + ∑' j, ENNReal.ofReal
          (⟪fourierMul (patchR c) (f j), N (fourierMul (patchR c) (f j))⟫_ℂ).re := by
    rw [← ENNReal.tsum_mul_left, ← _root_.tsum_add]
    exact _root_.tsum_le_tsum key
  have s2 := h.isBessel.tsum_form_fourierMul_le (conj_patchR c) h.measurable_chi (C := 1)
    (fun x => by
      rw [abs_of_nonneg (h.chi_nonneg x)]
      exact h.chi_le_one x) h.ae_eq hN0
  -- the right side: the frozen term `P` and the linear term `S`
  set P : Pos d → ℝ := fun x => ∫ ξ, ‖patchR c ξ‖ ^ 2 *
    (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) with hP
  set S : Pos d → ℝ := fun x => ∫ z, ‖(𝓕⁻ (patchR c)) z‖ ^ 2 * (u (x + z) - u x) with hS
  have r0 : Integrable fun ξ => ‖patchR c ξ‖ ^ 2 :=
    ((patchR c).memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have r1 : ∫ ξ, ‖patchR c ξ‖ ^ 2 = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal r0 (.of_forall fun _ => sq_nonneg _)
    simp_rw [ofReal_norm_sq] at h1
    rwa [lintegral_enorm_patchR, ENNReal.ofReal_eq_one] at h1
  have r2 : Integrable fun ξ => ‖ξ‖ ^ 2 * ‖patchR c ξ‖ ^ 2 := by
    refine (r0.const_mul ((‖c‖ + 1 / 4) ^ 2)).mono'
      (by fun_prop) (.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases le_or_gt (1 / 4) ‖ξ - c‖ with h1 | h1
    · rw [patchR_eq_zero h1]
      simp
    · gcongr
      have h2 : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by simpa using norm_add_le (ξ - c) c
      linarith
  have hPi : ∀ x, Integrable fun ξ => ‖patchR c ξ‖ ^ 2 *
      (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) := fun x => by
    refine ((r0.const_mul (fermiLam d ^ 2 + fermiLam d * u x)).sub r2).congr
      (.of_forall fun ξ => ?_)
    simp only [Pi.sub_apply]
    ring
  have hPx : ∀ x, P x = fermiLam d ^ 2 + fermiLam d * u x - ∫ ξ, ‖ξ‖ ^ 2 * ‖patchR c ξ‖ ^ 2 :=
    fun x => by
    have h1 : P x = ∫ ξ, ((fermiLam d ^ 2 + fermiLam d * u x) * ‖patchR c ξ‖ ^ 2 -
        ‖ξ‖ ^ 2 * ‖patchR c ξ‖ ^ 2) :=
      integral_congr_ae (.of_forall fun ξ => by simp only; ring)
    rw [h1, integral_sub (r0.const_mul _) r2, integral_const_mul, r1, mul_one]
  have hPnn : ∀ x ξ, 0 ≤ ‖patchR c ξ‖ ^ 2 *
      (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) := fun x ξ => by
    rcases le_or_gt (1 / 4) ‖ξ - c‖ with h1 | h1
    · rw [patchR_eq_zero h1]
      simp
    · refine mul_nonneg (sq_nonneg _) ?_
      have h2 : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by simpa using norm_add_le (ξ - c) c
      have h3 := hpos ξ (by linarith)
      have h4 := mul_le_mul_of_nonneg_left (abs_le.1 (hub x)).1 hΛ0.le
      linarith
  have hPe : ∀ x, ENNReal.ofReal (P x) = ∫⁻ ξ, ‖patchR c ξ‖ₑ ^ 2 *
      ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * u x - ‖ξ‖ ^ 2) := fun x => by
    rw [hP, ofReal_integral_eq_lintegral_ofReal (hPi x) (.of_forall (hPnn x))]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm_sq]
  have hform : ∀ x, (⟪shift x (checkLp (patchR c)), N (shift x (checkLp (patchR c)))⟫_ℂ).re =
      P x + fermiLam d * S x := by
    intro x
    have a1 := norm_fourier_shift_checkLp (patchR c) x
    have a2 := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae
      (shift_checkLp_ae (patchR c) x)
    generalize hv : shift x (checkLp (patchR c)) = v at a1 a2 ⊢
    have b1 : ∫ ξ, ‖ξ‖ ^ 2 * ‖(𝓕 v : Lp ℂ 2 (volume : Measure (Pos d))) ξ‖ ^ 2 =
        ∫ ξ, ‖ξ‖ ^ 2 * ‖patchR c ξ‖ ^ 2 :=
      integral_congr_ae (a1.mono fun ξ hξ => by simp only [hξ])
    have b2 : ‖v‖ ^ 2 = 1 := by
      rw [← (integral_norm_sq_fourier v).2, ← r1]
      exact integral_congr_ae (a1.mono fun ξ hξ => by simp only [hξ])
    have b3 : Integrable fun x => u x * ‖v x‖ ^ 2 :=
      (integral_norm_sq_lp v).1.bdd_mul (c := potB d) hu.aestronglyMeasurable
        (.of_forall fun x => by simpa [Real.norm_eq_abs] using hub x)
    have b4 : S x = (∫ y, u y * ‖v y‖ ^ 2) - u x := by
      have h1 : S x = ∫ z, (u (x + z) * ‖v (x + z)‖ ^ 2 - u x * ‖v (x + z)‖ ^ 2) :=
        integral_congr_ae (a2.mono fun z hz => by
          simp only at hz ⊢
          rw [hz, add_sub_cancel_left]
          ring)
      rw [h1, integral_add_left_eq_self (fun y => u y * ‖v y‖ ^ 2 - u x * ‖v y‖ ^ 2) x,
        integral_sub b3 ((integral_norm_sq_lp v).1.const_mul _), integral_const_mul,
        (integral_norm_sq_lp v).2, b2, mul_one]
    rw [form v (a1.mono fun ξ hξ hm => ?_) (r2.congr (a1.mono fun ξ hξ => by simp only [hξ])) b3,
      b1, b2, hPx, b4]
    · ring
    · rw [← norm_eq_zero, hξ, patchR_eq_zero (by
        rw [mem_ball_iff_norm, not_lt] at hm
        exact hm), norm_zero]
  have hk : Integrable fun z => ‖(𝓕⁻ (patchR c)) z‖ ^ 2 :=
    ((𝓕⁻ (patchR c)).memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have he : ∀ z, ‖(𝓕⁻ (patchR c)) (-z)‖ ^ 2 = ‖(𝓕⁻ (patchR c)) z‖ ^ 2 := fun z => by
    rw [fourierInv_neg_eq_conj (conj_patchR c), RCLike.norm_conj]
  obtain ⟨t1, t2⟩ := symmetrise_zero w4 w1 hu hub hk he w5 h.gradConst_pot
  have t3 : Integrable fun x => χ x ^ 2 * S x := by
    refine t1.integral_prod_left.congr (.of_forall fun x => ?_)
    simp only [hS, integral_const_mul]
  have t4 : Integrable fun x => χ x ^ 2 * P x := by
    refine ((integrable_mul_form w4 (patchR c) N).sub (t3.const_mul (fermiLam d))).congr
      (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hform]
    ring
  have t5 : ‖∫ x, χ x ^ 2 * S x‖ₑ ≤ ENNReal.ofReal (1 / 4 * constQ1 d ^ 2) * (4 * Aχ + Au) := by
    have h1 : ∫⁻ z, ‖‖(𝓕⁻ (patchR c)) z‖ ^ 2‖ₑ * ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (constQ1 d ^ 2) := by
      rw [← wNorm_checkLp_patchR c, ofReal_wNorm_sq (wSq_checkLp_ne_top _)]
      refine le_of_eq_of_le (lintegral_congr_ae ((checkLp_ae (patchR c)).mono fun z hz => ?_))
        (lintegral_enorm_sq_mul_le_wSq _)
      simp only
      rw [hz, mul_comm, Real.eNorm_eq_ofReal (sq_nonneg _), ofReal_norm_sq]
    have h2 := t2.trans (mul_le_mul_left h1 _)
    rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 _)
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num [hS]
  refine s1.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (s2.trans ?_)
  have p1 : ∀ x, 0 ≤ χ x ^ 2 * P x := fun x =>
    mul_nonneg (w2 x) (integral_nonneg (hPnn x))
  calc _ = ∫⁻ x, ENNReal.ofReal (χ x ^ 2 * P x + fermiLam d * (χ x ^ 2 * S x)) := by
        refine lintegral_congr fun x => ?_
        rw [hform, ← ENNReal.ofReal_mul (w2 x)]
        congr 1
        ring
    _ = ENNReal.ofReal (∫ x, (χ x ^ 2 * P x + fermiLam d * (χ x ^ 2 * S x))) := by
        refine (ofReal_integral_eq_lintegral_ofReal (t4.add (t3.const_mul _))
          (.of_forall fun x => ?_)).symm
        have h1 := mul_nonneg (w2 x) (form_nonneg hN0 (shift x (checkLp (patchR c))))
        rw [hform] at h1
        change 0 ≤ χ x ^ 2 * P x + fermiLam d * (χ x ^ 2 * S x)
        linarith
    _ ≤ ENNReal.ofReal (∫ x, χ x ^ 2 * P x) +
        ENNReal.ofReal (fermiLam d * |∫ x, χ x ^ 2 * S x|) := by
        rw [integral_add t4 (t3.const_mul _), integral_const_mul]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        gcongr
        exact le_abs_self _
    _ ≤ _ := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [ofReal_integral_eq_lintegral_ofReal t4 (.of_forall p1), patchCl]
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul (w2 x), hPe]
        · rw [ENNReal.ofReal_mul hΛ0.le, ← Real.norm_eq_abs, ofReal_norm]
          exact (mul_le_mul_right t5 _).trans
            (error_le_constC15 (by norm_num) (le_max_right _ _) Aχ Au)

/-- **Lemma 15 (patch inequality)**, (7.1), for every centre `c`. -/
theorem patch_inequality {χ u : Pos d → ℝ} {Aχ Au : ℝ≥0∞}
    {g f : ι → Lp ℂ 2 (volume : Measure (Pos d))} (h : IsLocalData χ u Aχ Au g f) (c : Pos d) :
    ENNReal.ofReal (fermiLam d ^ 2 + fermiLam d * potB d) *
        ∑' j, ‖fourierMul (patchR c) (f j)‖ₑ ^ 2 ≤
      ∑' j, (patchKin c (f j) + patchPot u c (f j)) + patchCl χ u c +
        (Metric.closedBall 0 (fermiLam d + 3 / 4)).indicator
          (fun _ => ENNReal.ofReal (constC15 d) * (Aχ + Au)) c := by
  rcases lt_or_ge (fermiLam d + 3 / 4) ‖c‖ with h1 | h1
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    rw [← ENNReal.tsum_mul_left]
    exact _root_.tsum_le_tsum fun j => patch_outside h1 u (f j)
  · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 h1)]
    rcases lt_or_ge ‖c‖ (fermiLam d - 3 / 4) with h2 | h2
    · exact patch_inside h h2
    · exact patch_shell h (abs_le.2 ⟨by linarith, by linarith⟩)

end Kinetic
