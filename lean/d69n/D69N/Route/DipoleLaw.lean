/-
D69N formalization, node C10 (`C10_DipoleLaw`): the dipole that a dimer with quadrupole moment `q`
induces in a hydrogen atom at distance `R` is `(27/2) q R⁻⁴`, to leading order.  Inputs, as visible
hypotheses: C9 (part (b)), K5, T1.  Used and proved: H7 (through `D69N/Route/CertTable.lean`).
-/
module

public import D69N.Route.AtomProjectionsAux
public import D69N.Route.DipoleLawAuxExpansion
public import D69N.Route.DipoleLawAuxDimer

/-!
# C10: the dipole law

By C9 (b) the dipole is `2 Re ⟨k_X + k_D ⊗ φ, 𝒱 u₀⟩ + O(b² R⁻⁶)`, `𝒱 = polInt b L R`, `R = b⁸`.  The
function `F = conj(k_X + k_D ⊗ φ) u₀` is a sum of two products `α(x₁, x₂) β(X)`:

* `α = |f|²`, `β = (1 + |X|/2) X₃ φ²` (`wtX`);
* `α = conj(k_D) f`, `β = φ²`.

All moments exist: those of `|f|²` by T1, those of `φ²` by H7.  By `C10.tendsto_polInt` it is enough
to compute `∫ F D3 = 0` and `∫ F D4`, where `D3/R³ + D4/R⁴` are the first terms of the interaction
(K5).  These are finite sums of products of an integral over `(x₁, x₂)` and an integral over `X`
(`C10.integral_D3`, `C10.integral_D4`).  By the symmetry of `φ²` all integrals over `X` vanish but
one, `∫ (1 + |X|/2) X₃² φ² = 9/4`; it is multiplied by the dipole of the dimer, which is `0`, in
`∫ F D3`, and by `-3 ∫ (𝒯(x₁) + 𝒯(x₂) - L²) |f|² = 3 q` in `∫ F D4`.  Hence
`R⁴ p₃ → 2 · 3 q · 9/4 = (27/2) q`.

Newton's theorem (K8) is not used: for the second product the integrals over `X` in `D3` and `D4`
vanish by symmetry, and the remainder is `O(R⁻⁵)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace D69N

namespace C10

/-! ## Integrals over the hydrogen atom -/

/-- The weight `(1 + |X|/2) X₃ φ(X)²`. -/
noncomputable def wtX (X : E3) : ℝ := (1 + ‖X‖ / 2) * X 2 * hyd X ^ 2

/-- The density `φ(X)²`. -/
noncomputable def wt0 (X : E3) : ℝ := hyd X ^ 2

theorem continuous_wtX : Continuous wtX := by
  unfold wtX hyd
  fun_prop

theorem continuous_wt0 : Continuous wt0 := by
  unfold wt0 hyd
  fun_prop

/-- `(1 + |X|)^n φ²` is integrable. -/
theorem integrable_hyd_pow (n : ℕ) : Integrable fun X : E3 => (1 + ‖X‖) ^ n * hyd X ^ 2 := by
  refine (((H7_Moments_holds.1 0).1.add (H7_Moments_holds.1 n).1).const_mul (2 ^ n)).mono'
    (by unfold hyd; exact Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul, ← mul_assoc, pow_zero]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (add_pow_le zero_le_one (norm_nonneg X) n).trans ?_
  rw [one_pow]
  gcongr
  · norm_num
  · omega

theorem integrable_wt0 (n : ℕ) : Integrable fun X : E3 => (1 + ‖X‖) ^ n * |wt0 X| := by
  simpa only [wt0, abs_sq] using integrable_hyd_pow n

theorem integrable_wtX (n : ℕ) : Integrable fun X : E3 => (1 + ‖X‖) ^ n * |wtX X| := by
  refine (integrable_hyd_pow (n + 2)).mono' (Continuous.aestronglyMeasurable
    (by have := continuous_wtX; fun_prop)) (ae_of_all _ fun X => ?_)
  have h0 := norm_nonneg X
  have h1 : |wtX X| ≤ (1 + ‖X‖) ^ 2 * hyd X ^ 2 := by
    rw [wtX, abs_mul, abs_mul, abs_sq, sq (1 + ‖X‖), abs_of_nonneg (by positivity)]
    gcongr
    · linarith
    · linarith [abs_apply_le X 2]
  rw [Real.norm_of_nonneg (by positivity), pow_add, mul_assoc]
  gcongr

/-- The integral of a function that is odd in one coordinate vanishes. -/
theorem zero_of_odd {h : E3 → ℝ} (j : Fin 3) (hf : ∀ z, h (OddCoulomb.reflIsom j z) = -h z) :
    ∫ z, h z = 0 := CertTable.integral_eq_zero_of_odd j hf

theorem wt0_refl (j : Fin 3) (z : E3) : wt0 (OddCoulomb.reflIsom j z) = wt0 z := by
  rw [wt0, wt0, CertTable.hyd_reflIsom]

theorem wtX_refl {j : Fin 3} (hj : (2 : Fin 3) ≠ j) (z : E3) :
    wtX (OddCoulomb.reflIsom j z) = wtX z := by
  rw [wtX, wtX, CertTable.hyd_reflIsom, LinearIsometryEquiv.norm_map, CertTable.reflIsom_of_ne hj]

theorem wtX_refl_two (z : E3) : wtX (OddCoulomb.reflIsom 2 z) = -wtX z := by
  rw [wtX, wtX, CertTable.hyd_reflIsom, LinearIsometryEquiv.norm_map, CertTable.reflIsom_self]
  ring

/-- The symmetry of a weight `β` on `ℝ³` that is needed: five integrals vanish; the sixth is `t`. -/
structure Sym (β : E3 → ℝ) (t : ℝ) : Prop where
  cont : Continuous β
  int : ∀ n : ℕ, Integrable fun X => (1 + ‖X‖) ^ n * |β X|
  x0 : ∫ X, X 0 * β X = 0
  x1 : ∫ X, X 1 * β X = 0
  x2 : ∫ X, X 2 * β X = t
  q : ∫ X, quad X * β X = 0
  x20 : ∫ X, X 2 * X 0 * β X = 0
  x21 : ∫ X, X 2 * X 1 * β X = 0

theorem sym_wt0 : Sym wt0 0 where
  cont := continuous_wt0
  int := integrable_wt0
  x0 := zero_of_odd 0 fun z => by rw [wt0_refl, CertTable.reflIsom_self]; ring
  x1 := zero_of_odd 1 fun z => by rw [wt0_refl, CertTable.reflIsom_self]; ring
  x2 := zero_of_odd 2 fun z => by rw [wt0_refl, CertTable.reflIsom_self]; ring
  x20 := zero_of_odd 0 fun z => by
    rw [wt0_refl, CertTable.reflIsom_self, CertTable.reflIsom_of_ne (by decide)]; ring
  x21 := zero_of_odd 1 fun z => by
    rw [wt0_refl, CertTable.reflIsom_self, CertTable.reflIsom_of_ne (by decide)]; ring
  q := by
    have h2 := CertTable.integral_val (m := ⟨0, 0, 2, 0, 0⟩) (by decide)
    have h1 := CertTable.integral_val (m := ⟨0, 2, 0, 0, 0⟩) (by decide)
    have h0 := CertTable.integral_val (m := ⟨2, 0, 0, 0, 0⟩) (by decide)
    have i2 := CertTable.integrable_val (m := ⟨0, 0, 2, 0, 0⟩) (by decide)
    have i1 := CertTable.integrable_val (m := ⟨0, 2, 0, 0, 0⟩) (by decide)
    have i0 := CertTable.integrable_val (m := ⟨2, 0, 0, 0, 0⟩) (by decide)
    have e : ∀ X : E3, quad X * wt0 X = CertTable.Mono.val ⟨0, 0, 2, 0, 0⟩ X * hyd X ^ 2
        - 1 / 2 * (CertTable.Mono.val ⟨2, 0, 0, 0, 0⟩ X * hyd X ^ 2
          + CertTable.Mono.val ⟨0, 2, 0, 0, 0⟩ X * hyd X ^ 2) := fun X => by
      simp [quad, wt0, CertTable.Mono.val]
      ring
    have i01 : Integrable fun X : E3 => CertTable.Mono.val ⟨2, 0, 0, 0, 0⟩ X * hyd X ^ 2
        + CertTable.Mono.val ⟨0, 2, 0, 0, 0⟩ X * hyd X ^ 2 := i0.add i1
    simp only [e]
    rw [integral_sub i2 (i01.const_mul _), integral_const_mul, integral_add i0 i1, h0, h1, h2]
    norm_num [CertTable.Mono.int]

theorem sym_wtX : Sym wtX (9 / 4) where
  cont := continuous_wtX
  int := integrable_wtX
  x0 := zero_of_odd 0 fun z => by rw [wtX_refl (by decide), CertTable.reflIsom_self]; ring
  x1 := zero_of_odd 1 fun z => by rw [wtX_refl (by decide), CertTable.reflIsom_self]; ring
  q := zero_of_odd 2 fun z => by
    rw [wtX_refl_two, quad, quad, CertTable.reflIsom_self, CertTable.reflIsom_of_ne (by decide),
      CertTable.reflIsom_of_ne (by decide)]
    ring
  x20 := zero_of_odd 0 fun z => by
    rw [wtX_refl (by decide), CertTable.reflIsom_self, CertTable.reflIsom_of_ne (by decide)]; ring
  x21 := zero_of_odd 1 fun z => by
    rw [wtX_refl (by decide), CertTable.reflIsom_self, CertTable.reflIsom_of_ne (by decide)]; ring
  x2 := by
    have h0 := CertTable.integral_val (m := ⟨0, 0, 2, 0, 0⟩) (by decide)
    have h1 := CertTable.integral_val (m := ⟨0, 0, 2, 1, 0⟩) (by decide)
    have i0 := CertTable.integrable_val (m := ⟨0, 0, 2, 0, 0⟩) (by decide)
    have i1 := CertTable.integrable_val (m := ⟨0, 0, 2, 1, 0⟩) (by decide)
    have e : ∀ X : E3, X 2 * wtX X = CertTable.Mono.val ⟨0, 0, 2, 0, 0⟩ X * hyd X ^ 2
        + 1 / 2 * (CertTable.Mono.val ⟨0, 0, 2, 1, 0⟩ X * hyd X ^ 2) := fun X => by
      simp [wtX, CertTable.Mono.val]
      ring
    simp only [e]
    rw [integral_add i0 (i1.const_mul _), integral_const_mul, h0, h1]
    norm_num [CertTable.Mono.int, Nat.doubleFactorial, Nat.factorial]

/-! ## Products -/

/-- The two electrons at the dimer. -/
def el (x : Pos 3) : Pos 2 := ![x 0, x 1]

theorem msplit_two (x : Pos 3) : msplit 2 x = (x 2, el x) := by
  refine Prod.ext (by simp [msplit]) ?_
  rw [msplit_snd]
  funext j
  fin_cases j <;> rfl

theorem integrable_prod {A : Pos 2 → ℂ} {B : E3 → ℂ} (hA : Integrable A) (hB : Integrable B) :
    Integrable fun x : Pos 3 => A (el x) * B (x 2) := by
  have h := (hsplit (n := 2) 2).integrable_comp_emb (msplit 2).measurableEmbedding
    (g := fun p : E3 × Pos 2 => B p.1 * A p.2)
  refine (h.2 (hB.mul_prod hA)).congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp, msplit_two, mul_comm]

theorem integral_prod3 (A : Pos 2 → ℂ) (B : E3 → ℂ) :
    ∫ x : Pos 3, A (el x) * B (x 2) = (∫ y, A y) * ∫ X, B X := by
  have h := (hsplit (n := 2) 2).integral_comp' fun p : E3 × Pos 2 => B p.1 * A p.2
  rw [integral_prod_mul B A] at h
  simp only [msplit_two] at h
  rw [mul_comm, ← h]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- A density on the dimer with all moments. -/
structure Mom (α : Pos 2 → ℂ) : Prop where
  meas : AEStronglyMeasurable α volume
  int : ∀ n : ℕ, Integrable fun y => wt2 y ^ n * ‖α y‖

theorem Mom.mul {α : Pos 2 → ℂ} (h : Mom α) {G : Pos 2 → ℝ} (hG : Continuous G) {K : ℝ} {n : ℕ}
    (hK : ∀ y, |G y| ≤ K * wt2 y ^ n) : Integrable fun y => α y * (G y : ℂ) := by
  refine ((h.int n).const_mul K).mono' (h.meas.mul
    (Complex.continuous_ofReal.comp hG).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)

theorem Sym.mul {β : E3 → ℝ} {t : ℝ} (h : Sym β t) {G : E3 → ℝ} (hG : Continuous G) {K : ℝ} {n : ℕ}
    (hK : ∀ X, |G X| ≤ K * (1 + ‖X‖) ^ n) : Integrable fun X => ((G X * β X : ℝ) : ℂ) := by
  have h1 : Integrable fun X => G X * β X := by
    refine ((h.int n).const_mul K).mono' (hG.mul h.cont).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK X) (abs_nonneg _)
  exact h1.ofReal

/-- The product function `α(x₁, x₂) β(X)`. -/
noncomputable def prodF (α : Pos 2 → ℂ) (β : E3 → ℝ) (x : Pos 3) : ℂ := α (el x) * (β (x 2) : ℂ)

/-- One term of the expansion against a product. -/
theorem term {α : Pos 2 → ℂ} {β : E3 → ℝ} {A : Pos 2 → ℝ} {B : E3 → ℝ}
    (hA : Integrable fun y => α y * (A y : ℂ)) (hB : Integrable fun X => ((B X * β X : ℝ) : ℂ)) :
    Integrable (fun x => prodF α β x * ((A (el x) * B (x 2) : ℝ) : ℂ)) ∧
      ∫ x, prodF α β x * ((A (el x) * B (x 2) : ℝ) : ℂ)
        = (∫ y, α y * (A y : ℂ)) * ((∫ X, B X * β X : ℝ) : ℂ) := by
  have e : ∀ x : Pos 3, prodF α β x * ((A (el x) * B (x 2) : ℝ) : ℂ)
      = (fun y => α y * (A y : ℂ)) (el x) * (fun X => ((B X * β X : ℝ) : ℂ)) (x 2) := fun x => by
    simp only [prodF]
    push_cast
    ring
  constructor
  · exact (integrable_prod hA hB).congr (ae_of_all _ fun x => (e x).symm)
  · simp only [e]
    rw [integral_prod3 (fun y => α y * (A y : ℂ)) (fun X => ((B X * β X : ℝ) : ℂ)),
      integral_complex_ofReal]

theorem continuous_el : Continuous el := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_apply 0
  · exact continuous_apply 1

theorem quasi_el : QuasiMeasurePreserving el (volume : Measure (Pos 3)) volume := by
  refine (removeNth_qmp (n := 2) 2).congr (ae_of_all _ fun x => ?_)
  funext j
  fin_cases j <;> rfl

theorem aesm_prodF {α : Pos 2 → ℂ} {β : E3 → ℝ} (hα : AEStronglyMeasurable α volume)
    (hβ : Continuous β) : AEStronglyMeasurable (prodF α β) volume := by
  refine (hα.comp_quasiMeasurePreserving quasi_el).mul ?_
  exact (Complex.continuous_ofReal.comp (hβ.comp (continuous_apply 2))).aestronglyMeasurable

/-- A product has all moments. -/
theorem moments_prodF {α : Pos 2 → ℂ} {β : E3 → ℝ} {t : ℝ} (hα : Mom α) (hβ : Sym β t) (n : ℕ) :
    Integrable fun x => ‖prodF α β x‖ * wt x ^ n := by
  have h1 := integrable_prod (hα.int n).ofReal (hβ.int n).ofReal
  have h2 := h1.norm
  refine h2.mono' ((aesm_prodF hα.meas hβ.cont).norm.mul
    (continuous_wt.pow n).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have hw := one_le_wt x
  have hw2 := one_le_wt2 (el x)
  have h0 := norm_nonneg (x 2)
  have h3 : wt x ≤ wt2 (el x) * (1 + ‖x 2‖) := by
    have e1 : wt2 (el x) = 1 + ‖x 0‖ + ‖x 1‖ := rfl
    rw [wt]
    nlinarith
  rw [Real.norm_of_nonneg (by positivity), norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), prodF, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  calc ‖α (el x)‖ * |β (x 2)| * wt x ^ n
      ≤ ‖α (el x)‖ * |β (x 2)| * (wt2 (el x) * (1 + ‖x 2‖)) ^ n := by gcongr
    _ = wt2 (el x) ^ n * ‖α (el x)‖ * ((1 + ‖x 2‖) ^ n * |β (x 2)|) := by
      rw [mul_pow]
      ring

/-! ## The two integrals -/

section
variable {α : Pos 2 → ℂ} {β : E3 → ℝ} {t : ℝ}

theorem integrable_coord (hβ : Sym β t) (i : Fin 3) :
    Integrable fun X => ((X i * β X : ℝ) : ℂ) :=
  hβ.mul (G := fun X => X i) (by fun_prop) (K := 1) (n := 1) fun X => by
    rw [one_mul, pow_one]
    linarith [abs_apply_le X i]

theorem integrable_coord_mul (hβ : Sym β t) (i : Fin 3) :
    Integrable fun X => ((X 2 * X i * β X : ℝ) : ℂ) :=
  hβ.mul (G := fun X => X 2 * X i) (by fun_prop) (K := 1) (n := 2) fun X => by
    rw [one_mul, sq, abs_mul]
    exact mul_le_mul (by linarith [abs_apply_le X 2]) (by linarith [abs_apply_le X i])
      (abs_nonneg _) (by positivity)

theorem integrable_quad (hβ : Sym β t) : Integrable fun X => ((quad X * β X : ℝ) : ℂ) :=
  hβ.mul (G := quad) (by unfold quad; fun_prop) (K := 2) (n := 2) fun X => by
    refine (abs_quad_le X).trans ?_
    gcongr
    linarith

/-- `y₁ᵢ + y₂ᵢ`. -/
noncomputable def sumC (i : Fin 3) (y : Pos 2) : ℝ := y 0 i + y 1 i

/-- `(y₁)₃ (y₁)ᵢ + (y₂)₃ (y₂)ᵢ`. -/
noncomputable def sumQ (i : Fin 3) (y : Pos 2) : ℝ := y 0 2 * y 0 i + y 1 2 * y 1 i

/-- The dipole `(y₁)₃ + (y₂)₃ - L`. -/
noncomputable def dipD (L : ℝ) (y : Pos 2) : ℝ := y 0 2 + y 1 2 - L

theorem integrable_sumC (hα : Mom α) (i : Fin 3) : Integrable fun y => α y * (sumC i y : ℂ) :=
  hα.mul (by unfold sumC; fun_prop) (K := 2) (n := 1) fun y => by
    have h0 := abs_le.1 (abs_coord_le y 0 i)
    have h1 := abs_le.1 (abs_coord_le y 1 i)
    rw [pow_one, sumC, abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

theorem integrable_sumQ (hα : Mom α) (i : Fin 3) : Integrable fun y => α y * (sumQ i y : ℂ) :=
  hα.mul (by unfold sumQ; fun_prop) (K := 2) (n := 2) fun y => by
    have h0 := abs_le.1 (abs_coord_mul_le y 0 2 i)
    have h1 := abs_le.1 (abs_coord_mul_le y 1 2 i)
    rw [sumQ, abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

theorem integrable_dipD (hα : Mom α) (L : ℝ) : Integrable fun y => α y * (dipD L y : ℂ) :=
  hα.mul (by unfold dipD; fun_prop) (K := 2 + |L|) (n := 1) fun y => by
    have h0 := abs_le.1 (abs_coord_le y 0 2)
    have h1 := abs_le.1 (abs_coord_le y 1 2)
    have hw := one_le_wt2 y
    have hL := abs_nonneg L
    have hL1 := neg_abs_le L
    have hL2 := le_abs_self L
    rw [pow_one, dipD, abs_le]
    constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]

theorem integrable_quadD (hα : Mom α) (L : ℝ) : Integrable fun y => α y * (quadD L y : ℂ) :=
  hα.mul (continuous_quadD L) (abs_quadD_le L)

/-- The dipole–dipole term is a sum of products. -/
theorem D3_eq (L : ℝ) (x : Pos 3) : D3 L x
    = sumC 0 (el x) * x 2 0 + sumC 1 (el x) * x 2 1 + -2 * (dipD L (el x) * x 2 2) := by
  simp [D3, dd, sumC, dipD, el, ax]
  ring

/-- The quadrupole–dipole terms are a sum of products. -/
theorem D4_eq (L : ℝ) (x : Pos 3) : D4 L x
    = -3 * (quadD L (el x) * x 2 2) + 3 * (sumQ 0 (el x) * x 2 0) + 3 * (sumQ 1 (el x) * x 2 1)
      + 3 * (dipD L (el x) * quad (x 2)) + -3 * (sumC 0 (el x) * (x 2 2 * x 2 0))
      + -3 * (sumC 1 (el x) * (x 2 2 * x 2 1)) := by
  simp [D4, qd, quadD, sumQ, sumC, dipD, quad, el, ax]
  ring

/-- `∫ F D3` for a product `F = α ⊗ β`. -/
theorem integral_D3 (hα : Mom α) (hβ : Sym β t) (L : ℝ) :
    Integrable (fun x => prodF α β x * (D3 L x : ℂ)) ∧
    ∫ x, prodF α β x * (D3 L x : ℂ) = -2 * ((∫ y, α y * (dipD L y : ℂ)) * (t : ℂ)) := by
  obtain ⟨i0, e0⟩ := term (integrable_sumC hα 0) (integrable_coord hβ 0)
  obtain ⟨i1, e1⟩ := term (integrable_sumC hα 1) (integrable_coord hβ 1)
  obtain ⟨i2, e2⟩ := term (integrable_dipD hα L) (integrable_coord hβ 2)
  rw [hβ.x0, Complex.ofReal_zero, mul_zero] at e0
  rw [hβ.x1, Complex.ofReal_zero, mul_zero] at e1
  rw [hβ.x2] at e2
  have e : ∀ x, prodF α β x * (D3 L x : ℂ)
      = prodF α β x * ((sumC 0 (el x) * x 2 0 : ℝ) : ℂ)
        + prodF α β x * ((sumC 1 (el x) * x 2 1 : ℝ) : ℂ)
        + -2 * (prodF α β x * ((dipD L (el x) * x 2 2 : ℝ) : ℂ)) := fun x => by
    rw [D3_eq]
    push_cast
    ring
  have i01 : Integrable fun x => prodF α β x * ((sumC 0 (el x) * x 2 0 : ℝ) : ℂ)
        + prodF α β x * ((sumC 1 (el x) * x 2 1 : ℝ) : ℂ) := i0.add i1
  simp only [e]
  refine ⟨i01.add (i2.const_mul _), ?_⟩
  rw [integral_add i01 (i2.const_mul _), integral_add i0 i1, integral_const_mul, e0, e1, e2]
  ring

/-- `∫ F D4` for a product `F = α ⊗ β`. -/
theorem integral_D4 (hα : Mom α) (hβ : Sym β t) (L : ℝ) :
    Integrable (fun x => prodF α β x * (D4 L x : ℂ)) ∧
    ∫ x, prodF α β x * (D4 L x : ℂ) = -3 * ((∫ y, α y * (quadD L y : ℂ)) * (t : ℂ)) := by
  obtain ⟨i0, e0⟩ := term (integrable_quadD hα L) (integrable_coord hβ 2)
  obtain ⟨i1, e1⟩ := term (integrable_sumQ hα 0) (integrable_coord hβ 0)
  obtain ⟨i2, e2⟩ := term (integrable_sumQ hα 1) (integrable_coord hβ 1)
  obtain ⟨i3, e3⟩ := term (integrable_dipD hα L) (integrable_quad hβ)
  obtain ⟨i4, e4⟩ := term (integrable_sumC hα 0) (integrable_coord_mul hβ 0)
  obtain ⟨i5, e5⟩ := term (integrable_sumC hα 1) (integrable_coord_mul hβ 1)
  rw [hβ.x2] at e0
  rw [hβ.x0, Complex.ofReal_zero, mul_zero] at e1
  rw [hβ.x1, Complex.ofReal_zero, mul_zero] at e2
  rw [hβ.q, Complex.ofReal_zero, mul_zero] at e3
  rw [hβ.x20, Complex.ofReal_zero, mul_zero] at e4
  rw [hβ.x21, Complex.ofReal_zero, mul_zero] at e5
  have e : ∀ x, prodF α β x * (D4 L x : ℂ)
      = -3 * (prodF α β x * ((quadD L (el x) * x 2 2 : ℝ) : ℂ))
        + 3 * (prodF α β x * ((sumQ 0 (el x) * x 2 0 : ℝ) : ℂ))
        + 3 * (prodF α β x * ((sumQ 1 (el x) * x 2 1 : ℝ) : ℂ))
        + 3 * (prodF α β x * ((dipD L (el x) * quad (x 2) : ℝ) : ℂ))
        + -3 * (prodF α β x * ((sumC 0 (el x) * (x 2 2 * x 2 0) : ℝ) : ℂ))
        + -3 * (prodF α β x * ((sumC 1 (el x) * (x 2 2 * x 2 1) : ℝ) : ℂ)) := fun x => by
    rw [D4_eq]
    push_cast
    ring
  have j1 := (i0.const_mul (-3)).add (i1.const_mul 3)
  have j2 := j1.add (i2.const_mul 3)
  have j3 := j2.add (i3.const_mul 3)
  have j4 := j3.add (i4.const_mul (-3))
  simp only [e]
  refine ⟨j4.add (i5.const_mul (-3)), ?_⟩
  refine (integral_add j4 (i5.const_mul (-3))).trans ?_
  refine (congrArg (· + _) (integral_add j3 (i4.const_mul (-3)))).trans ?_
  refine (congrArg (· + _ + _) (integral_add j2 (i3.const_mul 3))).trans ?_
  refine (congrArg (· + _ + _ + _) (integral_add j1 (i2.const_mul 3))).trans ?_
  refine (congrArg (· + _ + _ + _ + _) (integral_add (i0.const_mul (-3)) (i1.const_mul 3))).trans ?_
  simp only [integral_const_mul, e0, e1, e2, e3, e4, e5]
  ring

end

/-! ## The dipole of the trimer -/

variable {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}

/-- The density `|f|²` as a complex function. -/
noncomputable def dens (f : H1Fun 2) (y : Pos 2) : ℂ := ((‖f.ψ y‖ ^ 2 : ℝ) : ℂ)

/-- The transition density `conj(k) f`. -/
noncomputable def trans (k f : H1Fun 2) (y : Pos 2) : ℂ := conj (k.ψ y) * f.ψ y

theorem mom_dens (hT : T1_Tails) (hD : IsDimerUnit L g c u f) : Mom (dens f) where
  meas := (Complex.continuous_ofReal.comp_aestronglyMeasurable (integrable_sq f).1)
  int := fun n => (integrable_wt2 hT hD n).congr (ae_of_all _ fun y => by
    simp only [dens]
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)])

theorem mom_trans (hT : T1_Tails) (hD : IsDimerUnit L g c u f) (k : H1Fun 2) :
    Mom (trans k f) where
  meas := (Complex.continuous_conj.comp_aestronglyMeasurable k.ψ_memLp.aestronglyMeasurable).mul
    f.ψ_memLp.aestronglyMeasurable
  int := fun n => by
    refine ((integrable_sq k).add (integrable_wt2 hT hD (2 * n))).mono'
      ((continuous_wt2.pow n).aestronglyMeasurable.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable
          k.ψ_memLp.aestronglyMeasurable).mul f.ψ_memLp.aestronglyMeasurable).norm)
      (ae_of_all _ fun y => ?_)
    have hw : 0 ≤ wt2 y ^ n := pow_nonneg (zero_le_one.trans (one_le_wt2 y)) n
    rw [Real.norm_of_nonneg (by positivity), trans, norm_mul, RCLike.norm_conj, Pi.add_apply,
      pow_mul']
    nlinarith [sq_nonneg (‖k.ψ y‖ - wt2 y ^ n * ‖f.ψ y‖), norm_nonneg (k.ψ y),
      norm_nonneg (f.ψ y), mul_nonneg hw (norm_nonneg (f.ψ y)), sq_nonneg (‖k.ψ y‖)]

/-- The function `conj(k_X + k_D ⊗ φ) u₀` is a sum of two products. -/
theorem integrand_eq (k f : H1Fun 2) (v : ℝ) (x : Pos 3) :
    conj (polResp f x + k.ψ ![x 0, x 1] * (hyd (x 2) : ℂ)) * ((v : ℂ) * polGs f x)
      = (prodF (dens f) wtX x + prodF (trans k f) wt0 x) * (v : ℂ) := by
  have h : ((‖f.ψ ![x 0, x 1]‖ ^ 2 : ℝ) : ℂ) = conj (f.ψ ![x 0, x 1]) * f.ψ ![x 0, x 1] := by
    rw [Complex.conj_mul']
    push_cast
    rfl
  simp only [prodF, dens, trans, el, h, polResp, polGs, wtX, wt0, map_add, map_mul,
    Complex.conj_ofReal]
  push_cast
  ring

/-- `R⁴ ⟨k_X + k_D ⊗ φ, 𝒱 u₀⟩ → (27/4) q(L)`. -/
theorem tendsto_response (hK : K5_Multipole) (hT : T1_Tails) (hD : IsDimerUnit L g c u f)
    (k : H1Fun 2) :
    Tendsto (fun b : ℕ => ((((b : ℝ) ^ 8) ^ 4 : ℝ) : ℂ)
      * ∫ x, conj (polResp f x + k.ψ ![x 0, x 1] * (hyd (x 2) : ℂ))
        * ((polInt b L ((b : ℝ) ^ 8) x : ℂ) * polGs f x)) atTop
      (𝓝 ((27 / 4 * qDim L (u 0).ψ : ℝ) : ℂ)) := by
  have m1 := mom_dens hT hD
  have m2 := mom_trans hT hD k
  obtain ⟨i3, e3⟩ := integral_D3 m1 sym_wtX L
  obtain ⟨j3, f3⟩ := integral_D3 m2 sym_wt0 L
  obtain ⟨i4, e4⟩ := integral_D4 m1 sym_wtX L
  obtain ⟨j4, f4⟩ := integral_D4 m2 sym_wt0 L
  have hdip : ∫ y, dens f y * (dipD L y : ℂ) = 0 := by
    have h : ∀ y, dens f y * (dipD L y : ℂ)
        = (((y 0 2 + y 1 2 - L) * ‖f.ψ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
      rw [dens, dipD]
      push_cast
      ring
    simp only [h]
    rw [integral_complex_ofReal, integral_dipole hD, Complex.ofReal_zero]
  have hquad : ∫ y, dens f y * (quadD L y : ℂ) = ((-qDim L (u 0).ψ : ℝ) : ℂ) := by
    have h : ∀ y, dens f y * (quadD L y : ℂ) = ((quadD L y * ‖f.ψ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
      rw [dens]
      push_cast
      ring
    simp only [h]
    rw [integral_complex_ofReal, qDim_eq hT hD, neg_neg]
  rw [hdip, zero_mul, mul_zero] at e3
  rw [Complex.ofReal_zero, mul_zero, mul_zero] at f3 f4
  rw [hquad] at e4
  have h3 : ∫ x, (prodF (dens f) wtX x + prodF (trans k f) wt0 x) * (D3 L x : ℂ) = 0 := by
    simp only [add_mul]
    rw [integral_add i3 j3, e3, f3, add_zero]
  have h4 : ∫ x, (prodF (dens f) wtX x + prodF (trans k f) wt0 x) * (D4 L x : ℂ)
      = ((27 / 4 * qDim L (u 0).ψ : ℝ) : ℂ) := by
    simp only [add_mul]
    rw [integral_add i4 j4, e4, f4]
    push_cast
    ring
  have hF : AEStronglyMeasurable (fun x => prodF (dens f) wtX x + prodF (trans k f) wt0 x)
      volume := (aesm_prodF m1.meas continuous_wtX).add (aesm_prodF m2.meas continuous_wt0)
  have hm : Integrable fun x => ‖prodF (dens f) wtX x + prodF (trans k f) wt0 x‖ * wt x ^ 11 := by
    refine ((moments_prodF m1 sym_wtX 11).add (moments_prodF m2 sym_wt0 11)).mono'
      (hF.norm.mul (continuous_wt.pow 11).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hw : 0 ≤ wt x := zero_le_one.trans (one_le_wt x)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul]
    gcongr
    exact norm_add_le _ _
  have h := tendsto_polInt hK hD.pos hF hm h3
  rw [h4] at h
  simpa only [integrand_eq] using h

/-- The dipole law from C9 (b), K5 and T1. -/
theorem dipole_law (h9 : C9b_PolarDipole) (hK : K5_Multipole) (hT : T1_Tails) :
    C10_DipoleLaw := by
  intro L g c u f hD ε hε
  obtain ⟨k, -, -, C, hC, h9⟩ := h9 L g c u f hD
  have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_response hK hT hD k)
  have h2 : Tendsto (fun b : ℕ => C / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have h3 := (Metric.tendsto_atTop.1 h1) (ε / 4) (by positivity)
  have h4 := (Metric.tendsto_atTop.1 h2) (ε / 2) (by positivity)
  obtain ⟨n1, h3⟩ := h3
  obtain ⟨n2, h4⟩ := h4
  refine ⟨max (max n1 n2) (max 1 ⌈C⌉₊), fun b hb Φ hΦ => ?_⟩
  have hb1 : n1 ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb2 : n2 ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb3 : (1 : ℝ) ≤ b := by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbC : C ≤ b := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hb0 : (0 : ℝ) < b := by linarith
  have a1 := h3 b hb1
  have a2 := h4 b hb2
  have a3 := h9 b hbC Φ hΦ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at a2
  rw [Real.dist_eq, Function.comp, Complex.ofReal_re, Complex.re_ofReal_mul] at a1
  set I : ℝ := (∫ x, conj (polResp f x + k.ψ ![x 0, x 1] * (hyd (x 2) : ℂ))
    * ((polInt b L ((b : ℝ) ^ 8) x : ℂ) * polGs f x)).re
  set p : ℝ := dip (trimer L ((b : ℝ) ^ 8)) Φ.ψ 2
  have a4 : |((b : ℝ) ^ 8) ^ 4 * p - 2 * (((b : ℝ) ^ 8) ^ 4 * I)| ≤ C / b := by
    have e : ((b : ℝ) ^ 8) ^ 4 * p - 2 * (((b : ℝ) ^ 8) ^ 4 * I)
        = ((b : ℝ) ^ 8) ^ 4 * (p - 2 * I) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ((b : ℝ) ^ 8) ^ 4)]
    calc ((b : ℝ) ^ 8) ^ 4 * |p - 2 * I|
        ≤ ((b : ℝ) ^ 8) ^ 4 * (C * (b : ℝ) ^ 2 / ((b : ℝ) ^ 8) ^ 6) := by gcongr
      _ = C / (b : ℝ) ^ 14 := by field_simp
      _ ≤ C / b := by
        gcongr
        exact le_self_pow₀ hb3 (by norm_num)
  have b1 := abs_lt.1 a1
  have b4 := abs_le.1 a4
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b4.1, b4.2]

end C10

/-- **C10, the dipole law**, from C9 (only part (b)), K5 and T1.  For every dimer unit
`D = {0, L e₃}` with quadrupole moment `q(L)`, the third component `p₃` of the dipole moment of any
normalised ground state of the neutral trimer `P = {0, L e₃, R e₃}` satisfies
`R⁴ p₃ → (27/2) q(L)` along `R = b⁸`, `b → ∞`. -/
theorem C10_DipoleLaw_of (h9 : C9_PolarReduction) (hK : K5_Multipole) (hT : T1_Tails) :
    C10_DipoleLaw := C10.dipole_law h9.2 hK hT

end D69N
