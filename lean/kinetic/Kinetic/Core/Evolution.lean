/-
Kinetic energy at prescribed density: the group `exp (-2πi t A)` of a bounded operator.
Everything in this file is proved.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.ZetaValues

/-!
# The group `U_A(t) = exp (-2πi t A)`

`evol A t` is `exp (-2πi t A)`, for an element `A` of a complex Banach algebra and real `t`.

1. **Group and equation** (Banach algebra): `evol_zero`, `evol_add`, `hasDerivAt_evol`,
   `continuous_evol_comp` (jointly in `A` and `t`, known to `fun_prop`), `commute_evol_right`,
   `eq_evol_of_hasDerivAt`, and `evol_mul_of_mul_eq`: if `A X = X B` then `U_A(t) X = X U_B(t)`.
2. **Operators**: uniqueness for vectors `eq_evol_apply_of_hasDerivAt`, and intertwining between
   different spaces `evol_apply_of_intertwine`, which contains conjugation by a unitary map.
3. **Self-adjoint `A`**: `star_evol`, `evol_mem_unitary`, `inner_evol_left`, `norm_evol_apply`.
4. **Duhamel's formula**: `evol_sub_evol`, `evol_sub_evol'`, and the expansion to second order
   around a third operator `evol_sub_evol_expansion`.  For matrix elements: `inner_evol_sub_evol`,
   `inner_evol_sub_evol_expansion`, and the bound of the remainder
   `norm_inner_evol_sub_evol_sub_le`.  Integrands: `intervalIntegrable_evol_mul_evol`,
   `intervalIntegrable_inner_evol`, `continuous_integral_evol`, `continuous_integral_inner_evol`.
5. **Expectations** `⟪U f, G(t) U f⟫`: `hasDerivAt_inner_evol`,
   `hasDerivAt_re_inner_evol`, `antitone_re_inner_evol`.
6. `hasSum_one_sub_cos`: the series `∑ (1 - cos 2πnx)/n² = π² x (1 - x)` on `[0,1]`.
7. Links with the functional calculus: `evol_eq_cfc`, `evol_add_evol_neg_eq_cfc`,
   `re_inner_evol_eq_cfc`, `exists_eq_adjoint_comp_self`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Complex
open scoped Real InnerProductSpace

namespace Kinetic

/-! ### 1. Banach algebras -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The group `U_A(t) = exp (-2πi t A)`. -/
noncomputable def evol (A : 𝔸) (t : ℝ) : 𝔸 :=
  NormedSpace.exp ((-(2 * π * t * I) : ℂ) • A)

@[simp] lemma evol_zero (A : 𝔸) : evol A 0 = 1 := by simp [evol]

@[simp] lemma evol_zero_left (t : ℝ) : evol (0 : 𝔸) t = 1 := by simp [evol]

/-- Rescaling the generator rescales the time. -/
lemma evol_smul (c : ℝ) (A : 𝔸) (t : ℝ) : evol ((c : ℂ) • A) t = evol A (c * t) := by
  simp only [evol, smul_smul]
  congr 2
  push_cast
  ring

lemma evol_neg (A : 𝔸) (t : ℝ) : evol (-A) t = evol A (-t) := by
  have := evol_smul (-1) A t
  simpa using this

/-- What commutes with `A` commutes with `U_A(t)`. -/
lemma commute_evol_right {X A : 𝔸} (h : Commute X A) (t : ℝ) : Commute X (evol A t) :=
  (h.smul_right _).exp_right

lemma commute_evol_left {A X : 𝔸} (h : Commute A X) (t : ℝ) : Commute (evol A t) X :=
  (commute_evol_right h.symm t).symm

lemma commute_evol_self (A : 𝔸) (t : ℝ) : Commute A (evol A t) :=
  commute_evol_right (Commute.refl A) t

lemma commute_evol_evol (A : 𝔸) (s t : ℝ) : Commute (evol A s) (evol A t) :=
  commute_evol_left (commute_evol_self A t) s

variable [CompleteSpace 𝔸]

/-- `U_{A+B}(t) = U_A(t) U_B(t)` for commuting `A`, `B`. -/
lemma evol_add_left {A B : 𝔸} (h : Commute A B) (t : ℝ) :
    evol (A + B) t = evol A t * evol B t := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [evol, smul_add, NormedSpace.exp_add_of_commute ((h.smul_left _).smul_right _)]
  rfl

/-- The group law `U_A(s+t) = U_A(s) U_A(t)`. -/
lemma evol_add (A : 𝔸) (s t : ℝ) : evol A (s + t) = evol A s * evol A t := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [evol, evol, evol, ← NormedSpace.exp_add_of_commute
    (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
  congr 2
  push_cast
  ring

@[simp] lemma evol_neg_mul_evol (A : 𝔸) (t : ℝ) : evol A (-t) * evol A t = 1 := by
  rw [← evol_add, neg_add_cancel, evol_zero]

@[simp] lemma evol_mul_evol_neg (A : 𝔸) (t : ℝ) : evol A t * evol A (-t) = 1 := by
  rw [← evol_add, add_neg_cancel, evol_zero]

/-- A constant `c` added to the generator gives the scalar factor `exp (-2πi t c)`. -/
lemma evol_add_smul_one (A : 𝔸) (c : ℂ) (t : ℝ) :
    evol (A + c • 1) t = Complex.exp (-(2 * π * t * I) * c) • evol A t := by
  have h1 : evol (c • (1 : 𝔸)) t = Complex.exp (-(2 * π * t * I) * c) • 1 := by
    rw [evol, smul_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      Complex.exp_eq_exp_ℂ, NormedSpace.algebraMap_exp_comm]
  rw [evol_add_left ((Commute.one_right A).smul_right c), h1, mul_smul_comm, mul_one]

/-- `U_A(t)` is jointly continuous in `A` and `t`, in norm. -/
@[fun_prop]
lemma continuous_evol_comp {α : Type*} [TopologicalSpace α] {A : α → 𝔸} {t : α → ℝ}
    (hA : Continuous A) (ht : Continuous t) : Continuous fun x => evol (A x) (t x) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  exact NormedSpace.exp_continuous.comp (by fun_prop)

lemma continuous_evol (A : 𝔸) : Continuous (evol A) := by fun_prop

/-- `U_A' = -2πi A U_A` in norm. -/
lemma hasDerivAt_evol (A : 𝔸) (t : ℝ) :
    HasDerivAt (evol A) ((-(2 * π * I) : ℂ) • (A * evol A t)) t := by
  have h2 : HasDerivAt (fun t : ℝ => (-(2 * π * t * I) : ℂ)) (-(2 * π * I)) t := by
    have := (((ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π : ℂ)).mul_const I).neg
    simp only [ofRealCLM_apply, ofReal_one, mul_one] at this
    exact this
  exact (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (-(2 * π * t * I))).scomp t h2

/-- `U_A' = -2πi U_A A` in norm. -/
lemma hasDerivAt_evol' (A : 𝔸) (t : ℝ) :
    HasDerivAt (evol A) ((-(2 * π * I) : ℂ) • (evol A t * A)) t := by
  rw [← (commute_evol_self A t).eq]
  exact hasDerivAt_evol A t

lemma hasDerivAt_evol_neg (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s => evol A (-s)) ((2 * π * I : ℂ) • (evol A (-t) * A)) t := by
  refine ((hasDerivAt_evol' A (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
  rw [neg_one_smul, neg_smul, neg_neg]

/-- The solutions of `B' = -2πi A B` are `B(t) = U_A(t) B(0)`. -/
theorem eq_evol_mul_of_hasDerivAt {A : 𝔸} {B : ℝ → 𝔸}
    (hB : ∀ t, HasDerivAt B ((-(2 * π * I) : ℂ) • (A * B t)) t) (t : ℝ) :
    B t = evol A t * B 0 := by
  have h : ∀ s, HasDerivAt (fun s => evol A (-s) * B s) 0 s := fun s => by
    refine ((hasDerivAt_evol_neg A s).mul (hB s)).congr_deriv ?_
    rw [smul_mul_assoc, mul_smul_comm, neg_smul, mul_assoc (evol A (-s)), add_neg_cancel]
  have := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [neg_zero, evol_zero, one_mul] at this
  rw [← this, ← mul_assoc, evol_mul_evol_neg, one_mul]

/-- Uniqueness: `B' = -2πi A B`, `B(0) = 1` has only the solution `U_A`. -/
theorem eq_evol_of_hasDerivAt {A : 𝔸} {B : ℝ → 𝔸} (h0 : B 0 = 1)
    (hB : ∀ t, HasDerivAt B ((-(2 * π * I) : ℂ) • (A * B t)) t) : B = evol A := by
  funext t
  rw [eq_evol_mul_of_hasDerivAt hB t, h0, mul_one]

/-- Intertwining: `A X = X B` implies `U_A(t) X = X U_B(t)`. -/
theorem evol_mul_of_mul_eq {A B X : 𝔸} (h : A * X = X * B) (t : ℝ) :
    evol A t * X = X * evol B t := by
  have := eq_evol_mul_of_hasDerivAt (A := A) (B := fun t => X * evol B t) (fun s => by
    refine ((hasDerivAt_evol B s).const_mul X).congr_deriv ?_
    rw [mul_smul_comm, ← mul_assoc X, ← h, mul_assoc A]) t
  simpa using this.symm

/-- Conjugation: if `W V = 1 = V W` and `W A V = B`, then `W U_A(t) V = U_B(t)`. -/
theorem conj_evol {A B V W : 𝔸} (hWV : W * V = 1) (hVW : V * W = 1) (h : W * A * V = B) (t : ℝ) :
    W * evol A t * V = evol B t := by
  have h1 : A * V = V * B := by
    rw [← h, ← mul_assoc, ← mul_assoc, hVW, one_mul]
  rw [mul_assoc, evol_mul_of_mul_eq h1, ← mul_assoc, hWV, one_mul]

/-! ### Duhamel's formula in a Banach algebra -/

/-- **Duhamel's formula**:
`U_A(t) - U_B(t) = 2πi ∫₀ᵗ U_B(t-r) (B - A) U_A(r) dr`, an integral in norm. -/
theorem evol_sub_evol (A B : 𝔸) (t : ℝ) :
    evol A t - evol B t =
      (2 * π * I : ℂ) • ∫ r in (0 : ℝ)..t, evol B (t - r) * (B - A) * evol A r := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => evol B (t - r) * evol A r)
      ((2 * π * I : ℂ) • (evol B (t - r) * (B - A) * evol A r)) r := by
    intro r
    have h1 : HasDerivAt (fun r => evol B (t - r)) ((2 * π * I : ℂ) • (evol B (t - r) * B)) r := by
      refine ((hasDerivAt_evol' B (t - r)).scomp r ((hasDerivAt_id r).const_sub t)).congr_deriv ?_
      rw [neg_one_smul, neg_smul, neg_neg]
    refine (h1.mul (hasDerivAt_evol A r)).congr_deriv ?_
    rw [smul_mul_assoc, mul_smul_comm, neg_smul, ← sub_eq_add_neg, ← smul_sub, mul_sub, sub_mul,
      mul_assoc _ A]
  have hc : Continuous fun r => (2 * π * I : ℂ) • (evol B (t - r) * (B - A) * evol A r) := by
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun r _ => hd r)
    (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at this
  simp [this]

/-- **Duhamel's formula**, the other order:
`U_A(t) - U_B(t) = 2πi ∫₀ᵗ U_A(t-r) (B - A) U_B(r) dr`. -/
theorem evol_sub_evol' (A B : 𝔸) (t : ℝ) :
    evol A t - evol B t =
      (2 * π * I : ℂ) • ∫ r in (0 : ℝ)..t, evol A (t - r) * (B - A) * evol B r := by
  rw [← neg_sub (evol B t), evol_sub_evol B A, ← smul_neg, ← intervalIntegral.integral_neg]
  congr 2 with r
  rw [← neg_sub B A, mul_neg, neg_mul, neg_neg]

/-- Left and right multiplication under an interval integral of a continuous family. -/
lemma mul_intervalIntegral_mul {F : ℝ → 𝔸} (hF : Continuous F) (X Y : 𝔸) (a b : ℝ) :
    X * (∫ r in a..b, F r) * Y = ∫ r in a..b, X * F r * Y := by
  have h := (((ContinuousLinearMap.mul ℂ 𝔸).flip Y).comp
    (ContinuousLinearMap.mul ℂ 𝔸 X)).intervalIntegral_comp_comm (μ := volume)
    (hF.intervalIntegrable a b)
  simpa using h.symm

/-- The first order integrand of Duhamel's formula is integrable in norm. -/
lemma intervalIntegrable_evol_mul_evol (A B Y : 𝔸) (t a b : ℝ) :
    IntervalIntegrable (fun r => evol B (t - r) * Y * evol A r) volume a b :=
  (by fun_prop : Continuous _).intervalIntegrable _ _

/-- The inner integrals of second order depend continuously on the outer variable, in norm.  (Their
integrands are jointly continuous by `fun_prop`.) -/
lemma continuous_integral_evol (A B C Y Z : 𝔸) {s t u : ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hs : Continuous fun p : ℝ × ℝ => s p.1 p.2) (ht : Continuous fun p : ℝ × ℝ => t p.1 p.2)
    (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2) (hσ : Continuous σ) :
    Continuous fun r => ∫ r' in (0 : ℝ)..σ r,
      evol C (s r r') * Y * evol A (t r r') * Z * evol B (u r r') :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun r r' => evol C (s r r') * Y * evol A (t r r') * Z * evol B (u r r'))
    (by fun_prop) hσ

/-- **Expansion to second order around a third operator `C`.**  With `V = B - A`:
`U_A(t) - U_B(t)` is the sum of
`2πi ∫₀ᵗ U_C(t-r) V U_C(r) dr`,
`-4π² ∫₀ᵗ ∫₀^{t-r} U_C(t-r-r') (C-A) U_A(r') V U_B(r) dr' dr` and
`-4π² ∫₀ᵗ ∫₀^r U_C(t-r) V U_B(r-r') (C-B) U_C(r') dr' dr`.
All integrands are continuous in norm. -/
theorem evol_sub_evol_expansion (A B C : 𝔸) (t : ℝ) :
    evol A t - evol B t =
      (2 * π * I : ℂ) • (∫ r in (0 : ℝ)..t, evol C (t - r) * (B - A) * evol C r)
      - (4 * π ^ 2 : ℂ) • (∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..(t - r),
          evol C (t - r - r') * (C - A) * evol A r' * (B - A) * evol B r)
      - (4 * π ^ 2 : ℂ) • (∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..r,
          evol C (t - r) * (B - A) * evol B (r - r') * (C - B) * evol C r') := by
  have e : ∀ r : ℝ, evol A (t - r) * (B - A) * evol B r =
      evol C (t - r) * (B - A) * evol C r
      + (2 * π * I : ℂ) • (∫ r' in (0 : ℝ)..(t - r),
          evol C (t - r - r') * (C - A) * evol A r' * (B - A) * evol B r)
      + (2 * π * I : ℂ) • (∫ r' in (0 : ℝ)..r,
          evol C (t - r) * (B - A) * evol B (r - r') * (C - B) * evol C r') := by
    intro r
    have h1 := mul_intervalIntegral_mul (𝔸 := 𝔸)
      (F := fun r' => evol C (t - r - r') * (C - A) * evol A r') (by fun_prop)
      1 ((B - A) * evol B r) 0 (t - r)
    have h2 := mul_intervalIntegral_mul (𝔸 := 𝔸)
      (F := fun r' => evol B (r - r') * (C - B) * evol C r') (by fun_prop)
      (evol C (t - r) * (B - A)) 1 0 r
    simp only [one_mul, mul_one, ← mul_assoc] at h1 h2
    rw [← h1, ← h2, ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← evol_sub_evol A C,
      ← evol_sub_evol' B C]
    noncomm_ring
  have c1 : Continuous fun r => evol C (t - r) * (B - A) * evol C r := by fun_prop
  have c2 : Continuous fun r => (2 * π * I : ℂ) • (∫ r' in (0 : ℝ)..(t - r),
      evol C (t - r - r') * (C - A) * evol A r' * (B - A) * evol B r) :=
    (continuous_integral_evol A B C _ _ (s := fun r r' => t - r - r') (t := fun _ r' => r')
      (u := fun r _ => r) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).const_smul _
  have c3 : Continuous fun r => (2 * π * I : ℂ) • (∫ r' in (0 : ℝ)..r,
      evol C (t - r) * (B - A) * evol B (r - r') * (C - B) * evol C r') :=
    (continuous_integral_evol B C C _ _ (s := fun r _ => t - r) (t := fun r r' => r - r')
      (u := fun _ r' => r') (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).const_smul _
  have c12 : Continuous fun r => evol C (t - r) * (B - A) * evol C r
      + (2 * π * I : ℂ) • (∫ r' in (0 : ℝ)..(t - r),
        evol C (t - r - r') * (C - A) * evol A r' * (B - A) * evol B r) := c1.add c2
  have hI : (2 * π * I : ℂ) * (2 * π * I) = -(4 * π ^ 2) := by
    linear_combination (4 * π ^ 2 : ℂ) * I_mul_I
  rw [evol_sub_evol' A B, intervalIntegral.integral_congr fun r _ => e r,
    intervalIntegral.integral_add (c12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, smul_add, smul_add, smul_smul,
    smul_smul, hI, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- **Duhamel's formula to second order**:
`U_A(t) - U_B(t) = 2πi ∫₀ᵗ U_B(t-r) V U_B(r) dr`
`- 4π² ∫₀ᵗ ∫₀^{t-r} U_B(t-r-r') V U_A(r') V U_B(r) dr' dr` with `V = B - A`. -/
theorem evol_sub_evol_two (A B : 𝔸) (t : ℝ) :
    evol A t - evol B t =
      (2 * π * I : ℂ) • (∫ r in (0 : ℝ)..t, evol B (t - r) * (B - A) * evol B r)
      - (4 * π ^ 2 : ℂ) • (∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..(t - r),
          evol B (t - r - r') * (B - A) * evol A r' * (B - A) * evol B r) := by
  simpa using evol_sub_evol_expansion A B B t

end Algebra

/-! ### 2. Operators on a Banach space -/

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Product rule for a norm-differentiable family of complex linear operators, real time. -/
lemma hasDerivAt_clm_apply {G : ℝ → E →L[ℂ] F} {G' : E →L[ℂ] F} {ψ : ℝ → E} {ψ' : E} {t : ℝ}
    (hG : HasDerivAt G G' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s => G s (ψ s)) (G' (ψ t) + G t ψ') t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hG).clm_apply hψ

variable [CompleteSpace E] [CompleteSpace F]

/-- `d/dt U_A(t) f = -2πi A U_A(t) f`. -/
lemma hasDerivAt_evol_apply (A : E →L[ℂ] E) (f : E) (t : ℝ) :
    HasDerivAt (fun t => evol A t f) ((-(2 * π * I) : ℂ) • A (evol A t f)) t := by
  simpa using hasDerivAt_clm_apply (hasDerivAt_evol A t) (hasDerivAt_const t f)

/-- Uniqueness for vectors: `ψ' = -2πi A ψ` has only the solutions `ψ(t) = U_A(t) ψ(0)`. -/
theorem eq_evol_apply_of_hasDerivAt {A : E →L[ℂ] E} {ψ : ℝ → E}
    (hψ : ∀ t, HasDerivAt ψ ((-(2 * π * I) : ℂ) • A (ψ t)) t) (t : ℝ) :
    ψ t = evol A t (ψ 0) := by
  have h : ∀ s, HasDerivAt (fun s => evol A (-s) (ψ s)) 0 s := fun s => by
    refine (hasDerivAt_clm_apply (hasDerivAt_evol_neg A s) (hψ s)).congr_deriv ?_
    rw [map_smul, neg_smul]
    exact add_neg_cancel _
  have := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [neg_zero, evol_zero, one_apply_eq_self] at this
  rw [← this, ← mul_apply_eq_comp, evol_mul_evol_neg, one_apply_eq_self]

/-- Intertwining between two spaces: if `A V = V B` for a bounded `V : E → F`, then
`U_A(t) V = V U_B(t)`. -/
theorem evol_apply_of_intertwine {A : F →L[ℂ] F} {B : E →L[ℂ] E} {V : E →L[ℂ] F}
    (h : ∀ f, A (V f) = V (B f)) (t : ℝ) (f : E) : evol A t (V f) = V (evol B t f) := by
  have := eq_evol_apply_of_hasDerivAt (A := A) (ψ := fun t => V (evol B t f)) (fun s => by
    refine ((V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_evol_apply B f s)).congr_deriv ?_
    change V ((-(2 * π * I) : ℂ) • B (evol B s f)) = _
    rw [map_smul, h]) t
  simpa using this.symm

/-- If `A f = c f` then `U_A(t) f = exp (-2πi t c) f`. -/
lemma evol_apply_of_apply_eq_smul {A : E →L[ℂ] E} {f : E} {c : ℂ} (h : A f = c • f) (t : ℝ) :
    evol A t f = Complex.exp (-(2 * π * t * I) * c) • f := by
  have h1 := evol_apply_of_intertwine (A := A) (B := c • (1 : ℂ →L[ℂ] ℂ))
    (V := ContinuousLinearMap.toSpanSingleton ℂ f) (fun z => by simp [h, smul_smul, mul_comm]) t 1
  have h2 := evol_add_smul_one (0 : ℂ →L[ℂ] ℂ) c t
  rw [zero_add, evol_zero_left] at h2
  rw [h2] at h1
  simpa using h1

end Banach

/-! ### 3. Self-adjoint generators -/

section Star

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸]
  [StarModule ℂ 𝔸]

lemma star_evol (A : 𝔸) (t : ℝ) : star (evol A t) = evol (star A) (-t) := by
  rw [evol, NormedSpace.star_exp, star_smul, evol]
  congr 2
  simp

/-- `U_A(t)* = U_A(-t)` for `A = A*`. -/
lemma star_evol_of_isSelfAdjoint {A : 𝔸} (hA : IsSelfAdjoint A) (t : ℝ) :
    star (evol A t) = evol A (-t) := by
  rw [star_evol, hA.star_eq]

/-- `U_A(t)` is unitary for `A = A*`. -/
lemma evol_mem_unitary [CompleteSpace 𝔸] {A : 𝔸} (hA : IsSelfAdjoint A)
    (t : ℝ) : evol A t ∈ unitary 𝔸 := by
  rw [Unitary.mem_iff, star_evol_of_isSelfAdjoint hA]
  exact ⟨evol_neg_mul_evol A t, evol_mul_evol_neg A t⟩

end Star

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

lemma adjoint_evol {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) :
    ContinuousLinearMap.adjoint (evol A t) = evol A (-t) :=
  star_evol_of_isSelfAdjoint hA t

/-- `⟪U_A(t) f, g⟫ = ⟪f, U_A(-t) g⟫`. -/
lemma inner_evol_left {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) (f g : H) :
    ⟪evol A t f, g⟫_ℂ = ⟪f, evol A (-t) g⟫_ℂ := by
  rw [← adjoint_evol hA, ContinuousLinearMap.adjoint_inner_right]

/-- `⟪f, U_A(t) g⟫ = ⟪U_A(-t) f, g⟫`. -/
lemma inner_evol_right {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) (f g : H) :
    ⟪f, evol A t g⟫_ℂ = ⟪evol A (-t) f, g⟫_ℂ := by
  rw [inner_evol_left hA, neg_neg]

lemma inner_evol_evol {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) (f g : H) :
    ⟪evol A t f, evol A t g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [inner_evol_left hA, ← mul_apply_eq_comp, evol_neg_mul_evol, one_apply_eq_self]

/-- `U_A(t)` preserves the norm. -/
lemma norm_evol_apply {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) (f : H) :
    ‖evol A t f‖ = ‖f‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_evol_evol hA, ← @norm_eq_sqrt_re_inner ℂ]

lemma norm_evol_le_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) : ‖evol A t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [norm_evol_apply hA, one_mul]

/-- Conjugation by a unitary map `V : H → H'`: if `V* A V = B` then `V* U_A(t) V = U_B(t)`. -/
theorem evol_conj_unitary (V : H ≃ₗᵢ[ℂ] H') {A : H' →L[ℂ] H'} {B : H →L[ℂ] H}
    (h : ∀ f, V.symm (A (V f)) = B f) (t : ℝ) (f : H) :
    V.symm (evol A t (V f)) = evol B t f := by
  have := evol_apply_of_intertwine (A := A) (B := B) (V := (V : H →L[ℂ] H'))
    (fun f => by simp [← h f]) t f
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact this

/-! ### 4. Duhamel's formula for matrix elements -/

omit [CompleteSpace H] in
/-- Matrix elements of an operator-valued integral. -/
lemma inner_intervalIntegral_apply {F : ℝ → H →L[ℂ] H'} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (f : H') (g : H) :
    ⟪f, (∫ r in a..b, F r) g⟫_ℂ = ∫ r in a..b, ⟪f, F r g⟫_ℂ :=
  (((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ H' g)).intervalIntegral_comp_comm hF).symm

/-- Matrix elements of a product with one factor in the middle are continuous in all times and
all operators. -/
lemma continuous_inner_evol {α : Type*} [TopologicalSpace α] {A B Y : α → H →L[ℂ] H}
    {s t : α → ℝ} {f g : α → H} (hA : Continuous A) (hB : Continuous B) (hY : Continuous Y)
    (hs : Continuous s) (ht : Continuous t) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => ⟪f x, evol (A x) (s x) (Y x (evol (B x) (t x) (g x)))⟫_ℂ := by
  fun_prop

/-- The integrand of Duhamel's formula is integrable. -/
lemma intervalIntegrable_inner_evol (A B Y : H →L[ℂ] H) (f g : H) (t a b : ℝ) :
    IntervalIntegrable (fun r => ⟪f, evol B (t - r) (Y (evol A r g))⟫_ℂ) volume a b :=
  (by fun_prop : Continuous _).intervalIntegrable _ _

/-- The inner integrals of second order of matrix elements depend continuously on the outer
variable.  (Their integrands are jointly continuous by `fun_prop`.) -/
lemma continuous_integral_inner_evol (A B C Y Z : H →L[ℂ] H) (f g : H) {s t u : ℝ → ℝ → ℝ}
    {σ : ℝ → ℝ} (hs : Continuous fun p : ℝ × ℝ => s p.1 p.2)
    (ht : Continuous fun p : ℝ × ℝ => t p.1 p.2) (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2)
    (hσ : Continuous σ) :
    Continuous fun r => ∫ r' in (0 : ℝ)..σ r,
      ⟪f, evol C (s r r') (Y (evol A (t r r') (Z (evol B (u r r') g))))⟫_ℂ :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun r r' => ⟪f, evol C (s r r') (Y (evol A (t r r') (Z (evol B (u r r') g))))⟫_ℂ)
    (by fun_prop) hσ

/-- **Duhamel's formula for matrix elements**:
`⟪f, (U_A(t) - U_B(t)) g⟫ = 2πi ∫₀ᵗ ⟪f, U_B(t-r) (B - A) U_A(r) g⟫ dr`. -/
theorem inner_evol_sub_evol (A B : H →L[ℂ] H) (t : ℝ) (f g : H) :
    ⟪f, (evol A t - evol B t) g⟫_ℂ =
      (2 * π * I : ℂ) * ∫ r in (0 : ℝ)..t, ⟪f, evol B (t - r) ((B - A) (evol A r g))⟫_ℂ := by
  rw [evol_sub_evol, smul_apply, inner_smul_right,
    inner_intervalIntegral_apply ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  rfl

/-- **Duhamel's formula for matrix elements**, the other order. -/
theorem inner_evol_sub_evol' (A B : H →L[ℂ] H) (t : ℝ) (f g : H) :
    ⟪f, (evol A t - evol B t) g⟫_ℂ =
      (2 * π * I : ℂ) * ∫ r in (0 : ℝ)..t, ⟪f, evol A (t - r) ((B - A) (evol B r g))⟫_ℂ := by
  rw [evol_sub_evol', smul_apply, inner_smul_right,
    inner_intervalIntegral_apply ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  rfl

/-- `‖U_A(t) - U_B(t)‖ ≤ 2π |t| ‖B - A‖` for self-adjoint `A`, `B`. -/
theorem norm_evol_sub_evol_le {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (t : ℝ) : ‖evol A t - evol B t‖ ≤ 2 * π * |t| * ‖B - A‖ := by
  have h : ‖∫ r in (0 : ℝ)..t, evol B (t - r) * (B - A) * evol A r‖ ≤ ‖B - A‖ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r _ =>
      calc ‖evol B (t - r) * (B - A) * evol A r‖
          ≤ ‖evol B (t - r)‖ * ‖B - A‖ * ‖evol A r‖ :=
            (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ 1 * ‖B - A‖ * 1 := by
            gcongr
            exacts [norm_evol_le_one hB _, norm_evol_le_one hA _]
        _ = ‖B - A‖ := by ring
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [evol_sub_evol, norm_smul, h2]
  calc _ ≤ 2 * π * (‖B - A‖ * |t - 0|) := by gcongr
    _ = _ := by rw [sub_zero]; ring

/-- **Matrix elements of the expansion to second order around `C`** (`evol_sub_evol_expansion`).
The inner integrands are jointly continuous, the outer ones continuous. -/
theorem inner_evol_sub_evol_expansion (A B C : H →L[ℂ] H) (t : ℝ) (f g : H) :
    ⟪f, (evol A t - evol B t) g⟫_ℂ =
      (2 * π * I : ℂ) * (∫ r in (0 : ℝ)..t, ⟪f, evol C (t - r) ((B - A) (evol C r g))⟫_ℂ)
      - (4 * π ^ 2 : ℂ) * (∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..(t - r),
          ⟪f, evol C (t - r - r') ((C - A) (evol A r' ((B - A) (evol B r g))))⟫_ℂ)
      - (4 * π ^ 2 : ℂ) * (∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..r,
          ⟪f, evol C (t - r) ((B - A) (evol B (r - r') ((C - B) (evol C r' g))))⟫_ℂ) := by
  have c2 : Continuous fun r => ∫ r' in (0 : ℝ)..(t - r),
      evol C (t - r - r') * (C - A) * evol A r' * (B - A) * evol B r :=
    continuous_integral_evol A B C _ _ (s := fun r r' => t - r - r') (t := fun _ r' => r')
      (u := fun r _ => r) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c3 : Continuous fun r => ∫ r' in (0 : ℝ)..r,
      evol C (t - r) * (B - A) * evol B (r - r') * (C - B) * evol C r' :=
    continuous_integral_evol B C C _ _ (s := fun r _ => t - r) (t := fun r r' => r - r')
      (u := fun _ r' => r') (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 : ⟪f, (∫ r in (0 : ℝ)..t, evol C (t - r) * (B - A) * evol C r) g⟫_ℂ =
      ∫ r in (0 : ℝ)..t, ⟪f, evol C (t - r) ((B - A) (evol C r g))⟫_ℂ :=
    inner_intervalIntegral_apply ((by fun_prop : Continuous _).intervalIntegrable _ _) f g
  have h2 : ⟪f, (∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..(t - r),
      evol C (t - r - r') * (C - A) * evol A r' * (B - A) * evol B r) g⟫_ℂ =
      ∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..(t - r),
        ⟪f, evol C (t - r - r') ((C - A) (evol A r' ((B - A) (evol B r g))))⟫_ℂ := by
    rw [inner_intervalIntegral_apply (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    exact inner_intervalIntegral_apply ((by fun_prop : Continuous _).intervalIntegrable _ _) f g
  have h3 : ⟪f, (∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..r,
      evol C (t - r) * (B - A) * evol B (r - r') * (C - B) * evol C r') g⟫_ℂ =
      ∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..r,
        ⟪f, evol C (t - r) ((B - A) (evol B (r - r') ((C - B) (evol C r' g))))⟫_ℂ := by
    rw [inner_intervalIntegral_apply (c3.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    exact inner_intervalIntegral_apply ((by fun_prop : Continuous _).intervalIntegrable _ _) f g
  rw [evol_sub_evol_expansion A B C t, ← h1, ← h2, ← h3]
  simp only [sub_apply, smul_apply, inner_sub_right,
    inner_smul_right]

/-- A double integral over a triangle of area `t²/2`. -/
lemma norm_integral_integral_le {φ : ℝ → ℝ → ℂ} {σ : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hσ : ∀ r, 0 ≤ r → r ≤ t → 0 ≤ σ r) (hσc : Continuous σ)
    (hσi : ∫ r in (0 : ℝ)..t, σ r = t ^ 2 / 2)
    (h : ∀ r r', 0 ≤ r → r ≤ t → 0 ≤ r' → r' ≤ σ r → ‖φ r r'‖ ≤ M) :
    ‖∫ r in (0 : ℝ)..t, ∫ r' in (0 : ℝ)..σ r, φ r r'‖ ≤ M * (t ^ 2 / 2) := by
  rw [← hσi, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun r hr => ?_)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have h0 := hσ r hr.1.le hr.2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun r' hr' => ?_).trans_eq ?_
  · rw [Set.uIoc_of_le h0] at hr'
    exact h r r' hr.1.le hr.2 hr'.1.le hr'.2
  · rw [sub_zero, abs_of_nonneg h0]

/-- **The remainder after the first order.**  If the two matrix elements of second order are at most
`M₁`, `M₂` at all admissible times, then `⟪f, (U_A(t) - U_B(t)) g⟫` differs from its first order
around `C` by at most `2π² t² (M₁ + M₂)`. -/
theorem norm_inner_evol_sub_evol_sub_le (A B C : H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t) (f g : H)
    {M₁ M₂ : ℝ}
    (h₁ : ∀ r r', 0 ≤ r → 0 ≤ r' → r + r' ≤ t →
      ‖⟪f, evol C (t - r - r') ((C - A) (evol A r' ((B - A) (evol B r g))))⟫_ℂ‖ ≤ M₁)
    (h₂ : ∀ r r', 0 ≤ r' → r' ≤ r → r ≤ t →
      ‖⟪f, evol C (t - r) ((B - A) (evol B (r - r') ((C - B) (evol C r' g))))⟫_ℂ‖ ≤ M₂) :
    ‖⟪f, (evol A t - evol B t) g⟫_ℂ -
      (2 * π * I : ℂ) * ∫ r in (0 : ℝ)..t, ⟪f, evol C (t - r) ((B - A) (evol C r g))⟫_ℂ‖
      ≤ 2 * π ^ 2 * t ^ 2 * (M₁ + M₂) := by
  have b₁ := norm_integral_integral_le (σ := fun r => t - r) (M := M₁) ht
    (φ := fun r r' => ⟪f, evol C (t - r - r') ((C - A) (evol A r' ((B - A) (evol B r g))))⟫_ℂ)
    (fun r _ h => sub_nonneg.2 h) (by fun_prop)
    (by
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_id]
      simp
      ring)
    (fun r r' h0 _ h0' h => h₁ r r' h0 h0' (by linarith))
  have b₂ := norm_integral_integral_le (σ := fun r => r) (M := M₂) ht
    (φ := fun r r' => ⟪f, evol C (t - r) ((B - A) (evol B (r - r') ((C - B) (evol C r' g))))⟫_ℂ)
    (fun r h _ => h) continuous_id (by simp [integral_id])
    (fun r r' _ hr h0' h => h₂ r r' h0' h hr)
  have hn : ‖(4 * π ^ 2 : ℂ)‖ = 4 * π ^ 2 := by simp [abs_of_pos Real.pi_pos]
  have hs : ∀ a b c : ℂ, a - b - c - a = -(b + c) := fun _ _ _ => by ring
  rw [inner_evol_sub_evol_expansion A B C t f g, hs, norm_neg, ← mul_add, norm_mul, hn]
  calc _ ≤ 4 * π ^ 2 * (M₁ * (t ^ 2 / 2) + M₂ * (t ^ 2 / 2)) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add b₁ b₂)
    _ = _ := by ring

/-! ### 5. Expectations along the group -/

/-- For a norm-differentiable family `G`, with `ψ = U_A f`, `φ = U_A g`:
`d/dt ⟪ψ, G φ⟫ = ⟪ψ, G' φ⟫ + 2πi (⟪A ψ, G φ⟫ - ⟪ψ, G A φ⟫)`. -/
theorem hasDerivAt_inner_evol (A : H →L[ℂ] H) {G : ℝ → H →L[ℂ] H} {G' : H →L[ℂ] H} {t : ℝ}
    (hG : HasDerivAt G G' t) (f g : H) :
    HasDerivAt (fun s => ⟪evol A s f, G s (evol A s g)⟫_ℂ)
      (⟪evol A t f, G' (evol A t g)⟫_ℂ + (2 * π * I : ℂ) *
        (⟪A (evol A t f), G t (evol A t g)⟫_ℂ - ⟪evol A t f, G t (A (evol A t g))⟫_ℂ)) t := by
  refine ((hasDerivAt_evol_apply A f t).inner ℂ
    (hasDerivAt_clm_apply hG (hasDerivAt_evol_apply A g t))).congr_deriv ?_
  rw [map_smul, inner_add_right, inner_smul_right, inner_smul_left]
  simp only [map_neg, map_mul, conj_I, conj_ofReal, map_ofNat]
  ring

/-- For self-adjoint `G(t)`, with `ψ = U_A f`:
`d/dt Re ⟪ψ, G ψ⟫ = Re ⟪ψ, G' ψ⟫ + 4π Im ⟪ψ, G A ψ⟫`. -/
theorem hasDerivAt_re_inner_evol (A : H →L[ℂ] H) {G : ℝ → H →L[ℂ] H} {G' : H →L[ℂ] H} {t : ℝ}
    (hG : HasDerivAt G G' t) (hs : IsSelfAdjoint (G t)) (f : H) :
    HasDerivAt (fun s => (⟪evol A s f, G s (evol A s f)⟫_ℂ).re)
      ((⟪evol A t f, G' (evol A t f)⟫_ℂ).re
        + 4 * π * (⟪evol A t f, G t (A (evol A t f))⟫_ℂ).im) t := by
  refine (reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_inner_evol A hG f f)).congr_deriv ?_
  have h : ⟪A (evol A t f), G t (evol A t f)⟫_ℂ =
      (starRingEnd ℂ) ⟪evol A t f, G t (A (evol A t f))⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right (G t),
      ContinuousLinearMap.isSelfAdjoint_iff'.1 hs]
  rw [h]
  generalize ⟪evol A t f, G t (A (evol A t f))⟫_ℂ = z
  simp
  ring

/-- If the derivative in `hasDerivAt_re_inner_evol` is nowhere positive, the expectation of `G(t)`
does not increase. -/
theorem antitone_re_inner_evol (A : H →L[ℂ] H) {G G' : ℝ → H →L[ℂ] H}
    (hG : ∀ t, HasDerivAt G (G' t) t) (hs : ∀ t, IsSelfAdjoint (G t)) (f : H)
    (h : ∀ t, (⟪evol A t f, G' t (evol A t f)⟫_ℂ).re
        + 4 * π * (⟪evol A t f, G t (A (evol A t f))⟫_ℂ).im ≤ 0) :
    Antitone fun t => (⟪evol A t f, G t (evol A t f)⟫_ℂ).re :=
  antitone_of_hasDerivAt_nonpos (fun t => hasDerivAt_re_inner_evol A (hG t) (hs t) f) h

end Hilbert

/-! ### 6. The cosine series -/

/-- `∑_{n ≥ 1} (1 - cos 2πnx)/n² = π² x (1 - x)` for `0 ≤ x ≤ 1`; here `n` is written `n + 1`. -/
theorem hasSum_one_sub_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (1 - Real.cos (2 * π * (n + 1 : ℝ) * x)) / (n + 1 : ℝ) ^ 2)
      (π ^ 2 * (x * (1 - x))) := by
  have h1 := hasSum_zeta_two.sub (hasSum_one_div_nat_pow_mul_cos one_ne_zero hx)
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  convert h2 using 1
  · funext n
    push_cast
    ring_nf
  · simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_two]
    ring

/-! ### 7. Links with the functional calculus -/

section CFC

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

/-- `U_A(t)` is the function `z ↦ exp (-2πi t z)` of the normal element `A`. -/
theorem evol_eq_cfc (A : 𝔸) [hA : IsStarNormal A] (t : ℝ) :
    evol A t = cfc (fun z : ℂ => Complex.exp (-(2 * π * t * I) * z)) A := by
  have h : IsStarNormal ((-(2 * π * t * I) : ℂ) • A) := inferInstance
  rw [evol, ← CFC.complex_exp_eq_normedSpace_exp h,
    ← cfc_comp_smul (-(2 * π * t * I) : ℂ) Complex.exp A]
  rfl

/-- `U_A(t) + U_A(-t)` is twice the function `x ↦ cos (2π t x)` of the self-adjoint element `A`. -/
theorem evol_add_evol_neg_eq_cfc {A : 𝔸} (hA : IsSelfAdjoint A) (t : ℝ) :
    evol A t + evol A (-t) = (2 : ℂ) • cfc (fun x : ℝ => Real.cos (2 * π * t * x)) A := by
  have hn : IsStarNormal A := hA.isStarNormal
  rw [evol_eq_cfc, evol_eq_cfc, ← cfc_add A _ _, cfc_real_eq_complex _ hA, ← cfc_smul (2 : ℂ) _ A]
  refine cfc_congr fun z hz => ?_
  have hz' : z = (z.re : ℂ) := hA.mem_spectrum_eq_re hz
  rw [hz', smul_eq_mul, ofReal_re, ofReal_cos, Complex.two_cos]
  push_cast
  rw [add_comm]
  congr 2 <;> ring

end CFC

section HilbertCFC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `Re ⟪v, U_A(t) v⟫ = Re ⟪v, cos (2π t A) v⟫` for self-adjoint `A`. -/
theorem re_inner_evol_eq_cfc {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) (v : H) :
    (⟪v, evol A t v⟫_ℂ).re = (⟪v, cfc (fun x : ℝ => Real.cos (2 * π * t * x)) A v⟫_ℂ).re := by
  have h1 := congrArg (fun T : H →L[ℂ] H => (⟪v, T v⟫_ℂ).re) (evol_add_evol_neg_eq_cfc hA t)
  have h2 : (⟪v, evol A (-t) v⟫_ℂ).re = (⟪v, evol A t v⟫_ℂ).re := by
    rw [← inner_evol_left hA, ← inner_conj_symm, conj_re]
  simp only [add_apply, smul_apply, inner_add_right,
    inner_smul_right, add_re, h2] at h1
  simp at h1
  linarith

/-- A bounded operator `N ≥ 0` is `B* B` for a bounded `B`, so `⟪f, N g⟫ = ⟪B f, B g⟫`. -/
theorem exists_eq_adjoint_comp_self {N : H →L[ℂ] H} (hN : 0 ≤ N) :
    ∃ B : H →L[ℂ] H, N = (ContinuousLinearMap.adjoint B).comp B ∧
      ∀ f g, ⟪f, N g⟫_ℂ = ⟪B f, B g⟫_ℂ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN
  refine ⟨B, hB, fun f g => ?_⟩
  rw [hB]
  exact ContinuousLinearMap.adjoint_inner_right B f (B g)

end HilbertCFC

end Kinetic
