import Results.Wall.Defs

/-! Package A18, helpers: facts on `exp (s M)` for a bounded self-adjoint `M`, the supremum
argument, and the low-energy space being invariant under `A - e`. -/

set_option autoImplicit false

open D69N (E3)

noncomputable section

namespace Results.Wall.LowBandAux

section Exp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `exp (s M)`. -/
def ex (M : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H := NormedSpace.exp ((s : ℂ) • M)

/-- `exp (s M)` through the functional calculus. -/
theorem ex_eq_cfc {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (s : ℝ) :
    ex M s = cfc (fun x : ℝ => Real.exp (s * x)) M := by
  have hs : IsSelfAdjoint (s • M) := (IsSelfAdjoint.all s).smul hM
  rw [cfc_comp_const_mul s Real.exp M, CFC.real_exp_eq_normedSpace_exp hs, ex, Complex.coe_smul]

/-- `exp (s M)` is self-adjoint. -/
theorem ex_sa {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (s : ℝ) : IsSelfAdjoint (ex M s) := by
  rw [ex_eq_cfc hM]
  exact cfc_predicate _ M

/-- `exp (s M) exp (u M) = exp ((s + u) M)`. -/
theorem ex_apply_ex {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (s u : ℝ) (f : H) :
    ex M s (ex M u f) = ex M (s + u) f := by
  have h : ex M s * ex M u = ex M (s + u) := by
    rw [ex_eq_cfc hM, ex_eq_cfc hM, ex_eq_cfc hM,
      ← cfc_mul (fun x : ℝ => Real.exp (s * x)) (fun x : ℝ => Real.exp (u * x)) M]
    exact cfc_congr fun x _ => by rw [add_mul, Real.exp_add]
  rw [← h]
  rfl

/-- `exp (0 M) = 1`. -/
theorem ex_zero_apply (M : H →L[ℂ] H) (f : H) : ex M 0 f = f := by
  simp [ex, NormedSpace.exp_zero]

/-- A self-adjoint operator moves to the other side of the inner product. -/
theorem inner_sa {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) :
    inner ℂ (T x) y = inner ℂ x (T y) :=
  hT.isSymmetric x y

/-- A nonnegative function of a self-adjoint operator has nonnegative expectations. -/
theorem re_inner_cfc_nonneg {M : H →L[ℂ] H} (h : ℝ → ℝ) (hc : Continuous h)
    (h0 : ∀ x ∈ spectrum ℝ M, 0 ≤ h x) (f : H) :
    0 ≤ (inner ℂ f (cfc h M f) : ℂ).re := by
  set r : ℝ → ℝ := fun x => Real.sqrt (h x) with hr
  have hrc : Continuous r := hc.sqrt
  have h1 : cfc h M = cfc r M * cfc r M := by
    rw [← cfc_mul r r M]
    exact cfc_congr fun x hx => (Real.mul_self_sqrt (h0 x hx)).symm
  have h2 : IsSelfAdjoint (cfc r M) := cfc_predicate _ M
  have h3 : (inner ℂ f (cfc h M f) : ℂ) = inner ℂ (cfc r M f) (cfc r M f) := by
    rw [h1, inner_sa h2]
    rfl
  rw [h3]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- The scalar inequality `x e^{-2tx} ≤ A e^{-2tx} + B e^{-2tA}` in operator form. -/
theorem re_inner_le {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) {t A B : ℝ} (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hMB : ‖M‖ ≤ B) (f : H) :
    (inner ℂ (ex M (-t) f) (M (ex M (-t) f)) : ℂ).re
      ≤ A * ‖ex M (-t) f‖ ^ 2 + B * Real.exp (-(2 * t * A)) * ‖f‖ ^ 2 := by
  set r : ℝ → ℝ := fun x => Real.exp (-t * x) with hr
  have hrc : Continuous r := by fun_prop
  set c : ℝ := B * Real.exp (-(2 * t * A)) with hc
  have hc0 : 0 ≤ c := mul_nonneg hB (Real.exp_pos _).le
  set h : ℝ → ℝ := fun x => A * (r x * r x) + c - r x * x * r x with hh
  have hhc : Continuous h := by fun_prop
  have h0 : ∀ x ∈ spectrum ℝ M, 0 ≤ h x := by
    intro x hx
    have hxB : x ≤ B := by
      exact (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hMB)
    have hrr : 0 ≤ r x * r x := mul_self_nonneg _
    have e : h x = (A - x) * (r x * r x) + c := by simp only [hh]; ring
    rw [e]
    rcases le_or_gt x A with hxA | hxA
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hxA) hrr) hc0
    · have h1 : r x * r x ≤ Real.exp (-(2 * t * A)) := by
        simp only [hr]
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hxA.le ht]
      have h2 : (x - A) * (r x * r x) ≤ (x - A) * Real.exp (-(2 * t * A)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : (x - A) * Real.exp (-(2 * t * A)) ≤ c :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      nlinarith
  have key := re_inner_cfc_nonneg h hhc h0 f
  have hE : cfc r M = ex M (-t) := (ex_eq_cfc hM (-t)).symm
  have hop : cfc h M = (A : ℂ) • (ex M (-t) * ex M (-t)) + (c : ℂ) • 1
      - ex M (-t) * M * ex M (-t) := by
    have e1 : cfc (fun x => r x * x * r x) M = ex M (-t) * M * ex M (-t) := by
      rw [cfc_mul (fun x => r x * x) r M, cfc_mul r (fun x => x) M, cfc_id' ℝ M, hE]
    have e2 : cfc (fun x => A * (r x * r x) + c) M
        = A • (ex M (-t) * ex M (-t)) + c • (1 : H →L[ℂ] H) := by
      rw [cfc_add_const c (fun x => A * (r x * r x)) M, cfc_const_mul A (fun x => r x * r x) M,
        cfc_mul r r M, hE, Algebra.algebraMap_eq_smul_one]
    rw [hh, cfc_sub (fun x => A * (r x * r x) + c) (fun x => r x * x * r x) M, e1, e2,
      Complex.coe_smul, Complex.coe_smul]
  have hEs := ex_sa hM (-t)
  set E := ex M (-t) with hEdef
  have i1 : inner ℂ f (E (E f)) = inner ℂ (E f) (E f) := (inner_sa hEs _ _).symm
  have i2 : inner ℂ f (E (M (E f))) = inner ℂ (E f) (M (E f)) := (inner_sa hEs _ _).symm
  have hself : ∀ y : H, (inner ℂ y y : ℂ).re = ‖y‖ ^ 2 := fun y => inner_self_eq_norm_sq (𝕜 := ℂ) y
  have e3 : (inner ℂ f (cfc h M f) : ℂ)
      = (A : ℂ) * inner ℂ (E f) (E f) + (c : ℂ) * inner ℂ f f - inner ℂ (E f) (M (E f)) := by
    rw [hop, ← i1, ← i2, ← inner_smul_right, ← inner_smul_right, ← inner_add_right,
      ← inner_sub_right]
    rfl
  rw [e3, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hself, hself] at key
  linarith

end Exp

/-- If every bound `Z` of `E` on `V` gives `‖E f‖² ≤ (Z²/2 + q) ‖f‖²`, then `‖E f‖² ≤ 2q ‖f‖²`. -/
theorem sq_le_of_self_improve {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (E : H →L[ℂ] H) (V : Submodule ℂ H) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ Z : ℝ, 0 ≤ Z → (∀ f ∈ V, ‖E f‖ ≤ Z * ‖f‖) →
      ∀ f ∈ V, ‖E f‖ ^ 2 ≤ (Z ^ 2 / 2 + q) * ‖f‖ ^ 2) :
    ∀ f ∈ V, ‖E f‖ ^ 2 ≤ 2 * q * ‖f‖ ^ 2 := by
  set L : V →L[ℂ] H := E.comp V.subtypeL with hL
  set Z : ℝ := ‖L‖ with hZ
  have hZ0 : 0 ≤ Z := L.opNorm_nonneg
  have hZb : ∀ f ∈ V, ‖E f‖ ≤ Z * ‖f‖ := fun f hf => L.le_opNorm ⟨f, hf⟩
  have h1 := h Z hZ0 hZb
  have hs0 : 0 ≤ Z ^ 2 / 2 + q := by positivity
  have h2 : Z ≤ Real.sqrt (Z ^ 2 / 2 + q) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h3 := h1 x x.2
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hs0]
    exact h3
  have h3 : Z ^ 2 ≤ Z ^ 2 / 2 + q := by
    have := pow_le_pow_left₀ hZ0 h2 2
    rwa [Real.sq_sqrt hs0] at this
  have h4 : Z ^ 2 ≤ 2 * q := by linarith
  intro f hf
  have h5 := pow_le_pow_left₀ (norm_nonneg _) (hZb f hf) 2
  rw [mul_pow] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))

/-- `A - e` maps the low-energy space into itself. -/
theorem sub_mem_lowEnergySpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} {e Λ : ℝ} {f : H} (hf : f ∈ lowEnergySpace A e Λ) (h : f ∈ A.domain) :
    A ⟨f, h⟩ - (e : ℂ) • f ∈ lowEnergySpace A e Λ := by
  obtain ⟨v, hv, C, hC⟩ := hf
  obtain ⟨h0, e0⟩ := hv.succ 0
  obtain rfl := hv.zero
  refine ⟨fun k => v (k + 1), ⟨e0, fun k => hv.succ (k + 1)⟩, C * Λ, fun k => ?_⟩
  refine (hC (k + 1)).trans_eq ?_
  rw [pow_succ']
  ring

end Results.Wall.LowBandAux
