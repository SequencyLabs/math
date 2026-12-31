import Results.Wall.Defs

/-! Package A35, helper: polarisation of bounds on the diagonal. -/

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Results.Wall.MovedPot

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The diagonal of `B(u + cv)`. -/
theorem diag_add_smul (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (u v : V) (c : ℂ) :
    B (u + c • v) (u + c • v)
      = B u u + c * B u v + conj c * B v u + conj c * c * B v v := by
  simp only [map_add, ContinuousLinearMap.map_smulₛₗ, add_apply, smul_apply, RingHom.id_apply,
    smul_eq_mul]
  ring

/-- The polarisation identity for sesquilinear forms. -/
theorem polarise (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (u v : V) :
    4 * B u v = B (u + (1 : ℂ) • v) (u + (1 : ℂ) • v) - B (u + (-1 : ℂ) • v) (u + (-1 : ℂ) • v)
      - Complex.I * B (u + Complex.I • v) (u + Complex.I • v)
      + Complex.I * B (u + (-Complex.I) • v) (u + (-Complex.I) • v) := by
  simp only [diag_add_smul, map_one, map_neg, Complex.conj_I]
  linear_combination (2 * B u v - 2 * B v u) * Complex.I_mul_I

/-- A bound on the diagonal by a quadratic form gives the Cauchy-Schwarz bound. -/
theorem polar_bound (B₁ B₀ Q : V →L⋆[ℂ] V →L[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ w, w ≠ 0 → 0 < (Q w w).re)
    (hd : ∀ w, ‖B₁ w w - B₀ w w‖ ≤ M * (Q w w).re) (u v : V) :
    ‖B₁ u v - B₀ u v‖ ≤ 2 * M * Real.sqrt (Q u u).re * Real.sqrt (Q v v).re := by
  have hsum : ∀ u v : V, ‖B₁ u v - B₀ u v‖ ≤ M * ((Q u u).re + (Q v v).re) := fun u v => by
    set q : ℂ → ℝ := fun c => (Q (u + c • v) (u + c • v)).re with hq
    set d : ℂ → ℂ := fun c => B₁ (u + c • v) (u + c • v) - B₀ (u + c • v) (u + c • v) with hdd
    have h4 : 4 * (B₁ u v - B₀ u v)
        = d 1 - d (-1) - Complex.I * d Complex.I + Complex.I * d (-Complex.I) := by
      rw [mul_sub, polarise B₁, polarise B₀]
      simp only [hdd]
      ring
    have hq4 : q 1 + q (-1) + q Complex.I + q (-Complex.I)
        = 4 * ((Q u u).re + (Q v v).re) := by
      have : Q (u + (1 : ℂ) • v) (u + (1 : ℂ) • v) + Q (u + (-1 : ℂ) • v) (u + (-1 : ℂ) • v)
          + Q (u + Complex.I • v) (u + Complex.I • v)
          + Q (u + (-Complex.I) • v) (u + (-Complex.I) • v) = 4 * (Q u u + Q v v) := by
        simp only [diag_add_smul, map_one, map_neg, Complex.conj_I]
        linear_combination (-2 * Q v v) * Complex.I_mul_I
      have := congrArg Complex.re this
      simpa [hq, Complex.add_re, Complex.mul_re] using this
    have hdq : ∀ c : ℂ, ‖d c‖ ≤ M * q c := fun c => hd _
    have hI : ∀ c : ℂ, ‖Complex.I * d c‖ = ‖d c‖ := fun c => by
      rw [norm_mul, Complex.norm_I, one_mul]
    have h5 : ‖4 * (B₁ u v - B₀ u v)‖ ≤ M * (q 1 + q (-1) + q Complex.I + q (-Complex.I)) := by
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
        le_rfl).trans ?_
      rw [hI, hI]
      linarith [hdq 1, hdq (-1), hdq Complex.I, hdq (-Complex.I)]
    rw [hq4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at h5
    linarith
  by_cases hu : u = 0
  · subst hu
    simp only [map_zero, zero_apply, sub_self, norm_zero]
    positivity
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, sub_self, norm_zero]
    positivity
  set a := Real.sqrt (Q u u).re with ha
  set b := Real.sqrt (Q v v).re with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (hpos u hu)
  have hb0 : 0 < b := Real.sqrt_pos.2 (hpos v hv)
  set l : ℝ := Real.sqrt (b / a) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (div_pos hb0 ha0)
  have hl2 : l ^ 2 = b / a := Real.sq_sqrt (div_pos hb0 ha0).le
  have hl0' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
  have hscale : ∀ B : V →L⋆[ℂ] V →L[ℂ] ℂ,
      B ((l : ℂ) • u) ((l : ℂ)⁻¹ • v) = B u v := fun B => by
    simp only [ContinuousLinearMap.map_smulₛₗ, smul_apply, RingHom.id_apply, smul_eq_mul,
      Complex.conj_ofReal]
    rw [← mul_assoc, mul_inv_cancel₀ hl0', one_mul]
  have hQ : ∀ (r : ℝ) (w : V), (Q ((r : ℂ) • w) ((r : ℂ) • w)).re = r ^ 2 * (Q w w).re :=
    fun r w => by
    simp only [ContinuousLinearMap.map_smulₛₗ, smul_apply, RingHom.id_apply, smul_eq_mul,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring
  have h := hsum ((l : ℂ) • u) ((l : ℂ)⁻¹ • v)
  rw [hscale, hscale, ← Complex.ofReal_inv, hQ, hQ] at h
  have e1 : (Q u u).re = a ^ 2 := (Real.sq_sqrt (hpos u hu).le).symm
  have e2 : (Q v v).re = b ^ 2 := (Real.sq_sqrt (hpos v hv).le).symm
  have e3 : l ^ 2 * (Q u u).re + l⁻¹ ^ 2 * (Q v v).re = 2 * a * b := by
    rw [inv_pow, hl2, e1, e2]
    field_simp
    ring
  rw [e3] at h
  linarith

section Shift

variable (a : V →L⋆[ℂ] V →L[ℂ] ℂ) (J : V →L[ℂ] H) (κ : ℂ)

/-- `a(u, v) + κ ⟪J u, J v⟫`. -/
def shiftForm : V →L⋆[ℂ] V →L[ℂ] ℂ := a + κ • (innerSL ℂ).bilinearComp J J

/-- The values of the shifted form. -/
theorem shiftForm_apply (u v : V) :
    shiftForm a J κ u v = a u v + κ * inner ℂ (J u) (J v) := rfl

end Shift

/-- A holomorphic family of forms has holomorphic values. -/
theorem differentiableOn_apply₂ {A : ℂ → V →L⋆[ℂ] V →L[ℂ] ℂ} {U : Set ℂ}
    (hA : DifferentiableOn ℂ A U) (u v : V) : DifferentiableOn ℂ (fun t => A t u v) U := by
  have hL : Differentiable ℂ fun B : V →L⋆[ℂ] V →L[ℂ] ℂ => B u v := by
    change Differentiable ℂ fun B => ContinuousLinearMap.apply ℂ ℂ v
      (ContinuousLinearMap.apply' (V →L[ℂ] ℂ) (starRingEnd ℂ) u B)
    fun_prop
  exact hL.comp_differentiableOn hA

end Results.Wall.MovedPot
