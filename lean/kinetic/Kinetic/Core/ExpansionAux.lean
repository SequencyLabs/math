/-
Kinetic energy at prescribed density: the first-order kernel and the bounds of chains.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.OneStep
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The first-order kernel and chains of matrix elements

This file follows `notes/proof/LOWER.md`, Lemma 8 and Step 3 of the proof of Theorem 9.  The free
wave `α_t(z) = freeWave Λ n φ t z` and its matrix elements are in `Kinetic/Core/Patch.lean`.

* `waveKer Λ n φ t z = k_t(z) = ∫_0^t α_{t-r}(-z) α_r(z) dr` is the first-order kernel: jointly
  continuous, even in `z`, and `|k_t(z)| ≤ C₈ Q(φ)² t (1+t²)^{-2} W(z)` (`norm_waveKer_le`).
* `avgW h x = I_x(h) = ∫ W(z) |h(x+z)| dz`.
* `norm_chain_two_le` bounds the matrix element of second order
  `⟨φ^x, U₃(t₃) (D_{a'} - D_a) U₂(t₂) (D_{c'} - D_c) U₁(t₁) φ^x⟩` for any three potentials in the
  propagators.

All bounds follow from `one_step` and the closed chains `linkW_chain`, `linkW_chain_two`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Set
open scoped ENNReal NNReal InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {d : ℕ}

/-! ## Averages with the weight `W` -/

/-- `I_x(h) = ∫ W(z) |h(x+z)| dz`. -/
def avgW (h : Pos d → ℝ) (x : Pos d) : ℝ := ∫ z, vecW (expM d) z * |h (x + z)|

theorem avgW_nonneg (h : Pos d → ℝ) (x : Pos d) : 0 ≤ avgW h x :=
  integral_nonneg fun z => mul_nonneg (vecW_pos _ z).le (abs_nonneg _)

theorem avgW_zero (x : Pos d) : avgW (fun _ => 0) x = 0 := by simp [avgW]

theorem integrable_avgW {h : Pos d → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C)
    (x : Pos d) : Integrable fun z => vecW (expM d) z * |h (x + z)| := by
  refine (integrable_vecW d).mul_bdd (c := C)
    (continuous_abs.measurable.comp (hh.comp (measurable_const_add x))).aestronglyMeasurable
      (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact hC _

/-- `I_x(h)` as an integral in `[0,∞]`. -/
theorem ofReal_avgW {h : Pos d → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C)
    (x : Pos d) : ENNReal.ofReal (avgW h x) =
      ∫⁻ z, ENNReal.ofReal (vecW (expM d) z) * ‖h (x + z)‖ₑ := by
  rw [avgW, ofReal_integral_eq_lintegral_ofReal (integrable_avgW hh hC x)
    (.of_forall fun z => mul_nonneg (vecW_pos _ z).le (abs_nonneg _))]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (vecW_pos _ z).le, ← Real.norm_eq_abs, ofReal_norm]

/-- `I_x(h) = ∫ |h(y)| W(y - x) dy`. -/
theorem lintegral_vecW_sub {h : Pos d → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C)
    (x : Pos d) : ∫⁻ y, ENNReal.ofReal (vecW (expM d) (y - x)) * ‖h y‖ₑ =
      ENNReal.ofReal (avgW h x) := by
  rw [ofReal_avgW hh hC, ← lintegral_add_left_eq_self
    (fun y => ENNReal.ofReal (vecW (expM d) (y - x)) * ‖h y‖ₑ) x]
  simp only [add_sub_cancel_left]

theorem measurable_avgW {h : Pos d → ℝ} (hh : Measurable h) : Measurable (avgW h) := by
  have h1 : Measurable fun p : Pos d × Pos d => vecW (expM d) p.2 * |h (p.1 + p.2)| :=
    ((continuous_vecW _).measurable.comp measurable_snd).mul
      (continuous_abs.measurable.comp (hh.comp (measurable_fst.add measurable_snd)))
  exact h1.stronglyMeasurable.integral_prod_right.measurable

/-! ## The first-order kernel -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `k_t(z) = ∫_0^t α_{t-r}(-z) α_r(z) dr`. -/
def waveKer (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (t : ℝ) (z : E) : ℂ :=
  ∫ r in (0 : ℝ)..t, freeWave Λ n φ (t - r) (-z) * freeWave Λ n φ r z

/-- Lemma 8 (a): `(t, z) ↦ k_t(z)` is continuous. -/
theorem continuous_waveKer (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) :
    Continuous fun p : ℝ × E => waveKer Λ n φ p.1 p.2 := by
  have h := continuous_freeWave Λ n φ
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × E) r => freeWave Λ n φ (p.1 - r) (-p.2) * freeWave Λ n φ r p.2) ?_
      continuous_fst
  exact (h.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
    (continuous_snd.comp continuous_fst).neg)).mul
      (h.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

theorem continuous_waveKer_right (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (t : ℝ) :
    Continuous (waveKer Λ n φ t) :=
  (continuous_waveKer Λ n φ).comp (continuous_const.prodMk continuous_id)

/-- Lemma 8 (b): `k_t` is even. -/
theorem waveKer_neg (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (t : ℝ) (z : E) :
    waveKer Λ n φ t (-z) = waveKer Λ n φ t z := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun r => freeWave Λ n φ (t - r) (-z) * freeWave Λ n φ r z) t
  rw [sub_self, sub_zero] at h
  rw [waveKer, waveKer, ← h]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [neg_neg, sub_sub_cancel]
  ring

end Kernel

/-! ## Bounds -/

/-- `C₈ = 100^N C₆² q₀²`. -/
def constC8 (d : ℕ) : ℝ := 100 ^ expN d * constC6 d ^ 2 * constQ0 d ^ 2

theorem constC8_nonneg (d : ℕ) : 0 ≤ constC8 d := by
  have := constC6_nonneg d
  have := constQ0_nonneg d
  unfold constC8
  positivity

/-- `|0| ≤ b`: the potential `0` is admissible. -/
theorem abs_zero_le_potB (x : Pos d) : |(fun _ : Pos d => (0 : ℝ)) x| ≤ potB d := by
  simpa using (potB_pos d).le

variable {n : Pos d} {φ : 𝓢(Pos d, ℂ)}

/-- Lemma 8 (c), first part. -/
theorem norm_freeWave_mul_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) (z : Pos d)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    ‖freeWave (fermiLam d) n φ (t - r) (-z) * freeWave (fermiLam d) n φ r z‖ ≤
      constC8 d * wNorm (checkLp φ) ^ 2 * (((1 + t ^ 2) ^ 2)⁻¹ * vecW (expM d) z) := by
  have hQ := wNorm_nonneg (checkLp φ : Pos d → ℂ)
  have hq := constQ0_nonneg d
  have hC := constC6_nonneg d
  have h0 : Measurable fun _ : Pos d => (0 : ℝ) := measurable_const
  have hσ := wSq_patchSigma_ne_top (fermiLam d) n
  have h1 := one_step hn h0 abs_zero_le_potB hσ (wSq_checkLp_ne_top φ)
    (by simpa only [shift_zero] using hφ.patchProj_shift 0) z 0 hr
  have h2 := one_step hn h0 abs_zero_le_potB (wSq_checkLp_ne_top φ) hσ
    (by simpa only [shift_zero] using patchProj_shift_patchSigma (fermiLam d) n 0) 0 z
      (sub_nonneg.2 hrt)
  rw [inner_patchSigma_evol_const hφ, wNorm_patchSigma, sub_zero, mul_zero,
    AddChar.map_zero_eq_one, Circle.coe_one, one_mul] at h1
  rw [inner_evol_const_patchSigma hφ, wNorm_patchSigma, zero_sub, mul_zero,
    AddChar.map_zero_eq_one, Circle.coe_one, one_mul] at h2
  have h3 : linkW (expN d) n z r * linkW (expN d) n (-z) (t - r) ≤
      100 ^ expN d * (((1 + t ^ 2) ^ 2)⁻¹ * vecW (expM d) z) :=
    linkW_chain_two n (expM d) hr (sub_nonneg.2 hrt) (add_sub_cancel r t)
  have hw := (linkW_pos (expN d) n z r).le
  have hw' := (linkW_pos (expN d) n (-z) (t - r)).le
  rw [norm_mul]
  calc _ ≤ (constC6 d * wNorm (checkLp φ) * constQ0 d * linkW (expN d) n (-z) (t - r)) *
        (constC6 d * constQ0 d * wNorm (checkLp φ) * linkW (expN d) n z r) := by gcongr
    _ = constC6 d ^ 2 * constQ0 d ^ 2 * wNorm (checkLp φ) ^ 2 *
        (linkW (expN d) n z r * linkW (expN d) n (-z) (t - r)) := by ring
    _ ≤ constC6 d ^ 2 * constQ0 d ^ 2 * wNorm (checkLp φ) ^ 2 *
        (100 ^ expN d * (((1 + t ^ 2) ^ 2)⁻¹ * vecW (expM d) z)) := by
          gcongr
    _ = _ := by rw [constC8]; ring

/-- **Lemma 8 (c)**: `|k_t(z)| ≤ C₈ Q(φ)² t (1+t²)^{-2} W(z)` for `t ≥ 0`. -/
theorem norm_waveKer_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) {t : ℝ}
    (ht : 0 ≤ t) (z : Pos d) : ‖waveKer (fermiLam d) n φ t z‖ ≤
      constC8 d * wNorm (checkLp φ) ^ 2 * (t * ((1 + t ^ 2) ^ 2)⁻¹) * vecW (expM d) z := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun r => freeWave (fermiLam d) n φ (t - r) (-z) * freeWave (fermiLam d) n φ r z)
      (C := constC8 d * wNorm (checkLp φ) ^ 2 * (((1 + t ^ 2) ^ 2)⁻¹ * vecW (expM d) z))
        fun r hr => by
          rw [uIoc_of_le ht] at hr
          exact norm_freeWave_mul_le hn hφ z hr.1.le hr.2
  rw [sub_zero, abs_of_nonneg ht] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem integrable_waveKer (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (waveKer (fermiLam d) n φ t) :=
  ((integrable_vecW d).const_mul _).mono'
    (continuous_waveKer_right _ n φ t).aestronglyMeasurable
      (.of_forall fun z => norm_waveKer_le hn hφ ht z)

/-- `∫ |z|² |k_t(z)| dz ≤ C₈ Q(φ)² t (1+t²)^{-2} W₂`. -/
theorem lintegral_waveKer_sq_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) {t : ℝ}
    (ht : 0 ≤ t) : ∫⁻ z, ‖waveKer (fermiLam d) n φ t z‖ₑ * ‖z‖ₑ ^ 2 ≤
      ENNReal.ofReal (constC8 d * wNorm (checkLp φ) ^ 2 * (t * ((1 + t ^ 2) ^ 2)⁻¹) *
        constW2 d) := by
  have h0 : 0 ≤ constC8 d * wNorm (checkLp φ) ^ 2 * (t * ((1 + t ^ 2) ^ 2)⁻¹) := by
    have := constC8_nonneg d
    positivity
  rw [ENNReal.ofReal_mul h0, ← lintegral_enorm_sq_mul_vecW,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [mul_comm (‖z‖ₑ ^ 2), ← mul_assoc, ← ENNReal.ofReal_mul h0, ← ofReal_norm]
  gcongr
  exact norm_waveKer_le hn hφ ht z

/-- The constant of one second-order term: `100^N C₆³ q₀⁴`. -/
def constC9a (d : ℕ) : ℝ := 100 ^ expN d * constC6 d ^ 3 * constQ0 d ^ 4

theorem constC9a_nonneg (d : ℕ) : 0 ≤ constC9a d := by
  have := constC6_nonneg d
  unfold constC9a
  positivity

/-- The product of three matrix elements along the closed chain `x → z₁ → z₂ → x`. -/
theorem norm_chain_mul_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    {v₁ v₂ v₃ : Pos d → ℝ} (h₁ : Measurable v₁) (h₂ : Measurable v₂) (h₃ : Measurable v₃)
    (hb₁ : ∀ x, |v₁ x| ≤ potB d) (hb₂ : ∀ x, |v₂ x| ≤ potB d) (hb₃ : ∀ x, |v₃ x| ≤ potB d)
    {t₁ t₂ t₃ τ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (hτ : t₁ + t₂ + t₃ = τ)
    (x z₁ z₂ : Pos d) :
    ‖⟪shift x (checkLp φ), evol (patchD (fermiLam d) n v₃) t₃
        (shift z₂ (patchSigma (fermiLam d) n))⟫_ℂ‖ *
      (‖⟪shift z₂ (patchSigma (fermiLam d) n), evol (patchD (fermiLam d) n v₂) t₂
        (shift z₁ (patchSigma (fermiLam d) n))⟫_ℂ‖ *
      ‖⟪shift z₁ (patchSigma (fermiLam d) n), evol (patchD (fermiLam d) n v₁) t₁
        (shift x (checkLp φ))⟫_ℂ‖) ≤
      constC9a d * wNorm (checkLp φ) ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ *
        (vecW (expM d) (z₁ - x) * vecW (expM d) (z₂ - x)) := by
  have hQ := wNorm_nonneg (checkLp φ : Pos d → ℂ)
  have hq := constQ0_nonneg d
  have hC := constC6_nonneg d
  have hσ := wSq_patchSigma_ne_top (fermiLam d) n
  have hσE : patchProj (fermiLam d) n (patchSigma (fermiLam d) n) = patchSigma (fermiLam d) n := by
    simpa only [shift_zero] using patchProj_shift_patchSigma (fermiLam d) n 0
  have hφE : patchProj (fermiLam d) n (checkLp φ) = checkLp φ := by
    simpa only [shift_zero] using hφ.patchProj_shift 0
  have e1 := one_step hn h₁ hb₁ hσ (wSq_checkLp_ne_top φ) hφE z₁ x ht₁
  have e2 := one_step hn h₂ hb₂ hσ hσ hσE z₂ z₁ ht₂
  have e3 := one_step hn h₃ hb₃ (wSq_checkLp_ne_top φ) hσ hσE x z₂ ht₃
  rw [wNorm_patchSigma] at e1 e2 e3
  have h4 : linkW (expN d) n (z₁ - x) t₁ * linkW (expN d) n (z₂ - z₁) t₂ *
      linkW (expN d) n (x - z₂) t₃ ≤ 100 ^ expN d *
        (((1 + τ ^ 2) ^ 2)⁻¹ * (vecW (expM d) (z₁ - x) * vecW (expM d) (z₂ - x))) := by
    rw [← vecW_neg _ (z₂ - x), neg_sub]
    exact linkW_chain n (expM d) ht₁ ht₂ ht₃ hτ (by abel)
  have w1 := (linkW_pos (expN d) n (z₁ - x) t₁).le
  have w2 := (linkW_pos (expN d) n (z₂ - z₁) t₂).le
  have w3 := (linkW_pos (expN d) n (x - z₂) t₃).le
  calc _ ≤ (constC6 d * wNorm (checkLp φ) * constQ0 d * linkW (expN d) n (x - z₂) t₃) *
        ((constC6 d * constQ0 d * constQ0 d * linkW (expN d) n (z₂ - z₁) t₂) *
          (constC6 d * constQ0 d * wNorm (checkLp φ) * linkW (expN d) n (z₁ - x) t₁)) := by
          gcongr
    _ = constC6 d ^ 3 * constQ0 d ^ 4 * wNorm (checkLp φ) ^ 2 * (linkW (expN d) n (z₁ - x) t₁ *
          linkW (expN d) n (z₂ - z₁) t₂ * linkW (expN d) n (x - z₂) t₃) := by ring
    _ ≤ constC6 d ^ 3 * constQ0 d ^ 4 * wNorm (checkLp φ) ^ 2 * (100 ^ expN d *
          (((1 + τ ^ 2) ^ 2)⁻¹ * (vecW (expM d) (z₁ - x) * vecW (expM d) (z₂ - x)))) := by
          gcongr
    _ = _ := by rw [constC9a]; ring

/-- The matrix element of `D_{a'} - D_a` between two vectors, in absolute value. -/
theorem enorm_inner_patchD_sub_le {a a' : Pos d → ℝ} (ha : Measurable a) (ha' : Measurable a')
    {b : ℝ} (hab : ∀ x, |a x| ≤ b) (hab' : ∀ x, |a' x| ≤ b) (Λ : ℝ) (n : Pos d)
    (f h : Lp ℂ 2 (volume : Measure (Pos d))) :
    ‖⟪f, (patchD Λ n a' - patchD Λ n a) h⟫_ℂ‖ₑ ≤ ∫⁻ z, ‖a z - a' z‖ₑ *
      (‖⟪f, shift z (patchSigma Λ n)⟫_ℂ‖ₑ * ‖⟪shift z (patchSigma Λ n), h⟫_ℂ‖ₑ) := by
  rw [(inner_patchD_sub_patchD Λ n ha ha' hab hab' f h).2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
  rw [eNorm_mul, eNorm_mul, mul_assoc]
  congr 1
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- **The matrix elements of second order** (Theorem 9, Step 3), for any three potentials `v₁`,
`v₂`, `v₃` in the propagators. -/
theorem norm_chain_two_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    {v₁ v₂ v₃ : Pos d → ℝ} (h₁ : Measurable v₁) (h₂ : Measurable v₂) (h₃ : Measurable v₃)
    (hb₁ : ∀ x, |v₁ x| ≤ potB d) (hb₂ : ∀ x, |v₂ x| ≤ potB d) (hb₃ : ∀ x, |v₃ x| ≤ potB d)
    {a a' c c' : Pos d → ℝ} (ha : Measurable a) (ha' : Measurable a') (hc : Measurable c)
    (hc' : Measurable c') (hab : ∀ x, |a x| ≤ potB d) (hab' : ∀ x, |a' x| ≤ potB d)
    (hcb : ∀ x, |c x| ≤ potB d) (hcb' : ∀ x, |c' x| ≤ potB d)
    {t₁ t₂ t₃ τ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (hτ : t₁ + t₂ + t₃ = τ)
    (x : Pos d) :
    ‖⟪shift x (checkLp φ), evol (patchD (fermiLam d) n v₃) t₃
      ((patchD (fermiLam d) n a' - patchD (fermiLam d) n a) (evol (patchD (fermiLam d) n v₂) t₂
        ((patchD (fermiLam d) n c' - patchD (fermiLam d) n c)
          (evol (patchD (fermiLam d) n v₁) t₁ (shift x (checkLp φ))))))⟫_ℂ‖ ≤
      constC9a d * wNorm (checkLp φ) ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ *
        (avgW (fun y => a y - a' y) x * avgW (fun y => c y - c' y) x) := by
  have hbd : ∀ {a a' : Pos d → ℝ}, (∀ x, |a x| ≤ potB d) → (∀ x, |a' x| ≤ potB d) →
      ∀ x, |a x - a' x| ≤ potB d + potB d := fun h h' x =>
    (abs_sub _ _).trans (add_le_add (h x) (h' x))
  set K := constC9a d * wNorm (checkLp φ) ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ with hK
  have hK0 : 0 ≤ K := by
    have := constC9a_nonneg d
    positivity
  set σ := fun z : Pos d => shift z (patchSigma (fermiLam d) n) with hσ
  set D₁ := patchD (fermiLam d) n v₁ with hD₁
  set D₂ := patchD (fermiLam d) n v₂ with hD₂
  set D₃ := patchD (fermiLam d) n v₃ with hD₃
  have wa : ∫⁻ y, ENNReal.ofReal (vecW (expM d) (y - x)) * ‖a y - a' y‖ₑ =
      ENNReal.ofReal (avgW (fun y => a y - a' y) x) :=
    lintegral_vecW_sub (ha.sub ha') (hbd hab hab') x
  have wc : ∫⁻ y, ENNReal.ofReal (vecW (expM d) (y - x)) * ‖c y - c' y‖ₑ =
      ENNReal.ofReal (avgW (fun y => c y - c' y) x) :=
    lintegral_vecW_sub (hc.sub hc') (hbd hcb hcb') x
  have s₂ : IsSelfAdjoint D₂ := isSelfAdjoint_patchD _ _ _
  have s₃ : IsSelfAdjoint D₃ := isSelfAdjoint_patchD _ _ _
  set f := shift x (checkLp φ) with hf
  set h := evol D₁ t₁ f with hh
  -- the inner matrix element
  have i1 : ∀ z₂, ‖⟪σ z₂, evol D₂ t₂ ((patchD (fermiLam d) n c' - patchD (fermiLam d) n c) h)⟫_ℂ‖ₑ
      ≤ ∫⁻ z₁, ‖c z₁ - c' z₁‖ₑ * (‖⟪σ z₂, evol D₂ t₂ (σ z₁)⟫_ℂ‖ₑ * ‖⟪σ z₁, h⟫_ℂ‖ₑ) :=
    fun z₂ => by
    rw [inner_evol_right s₂]
    refine (enorm_inner_patchD_sub_le hc hc' hcb hcb' _ n _ h).trans (le_of_eq ?_)
    refine lintegral_congr fun z₁ => ?_
    rw [← inner_evol_right s₂]
  have i2 : ‖⟪f, evol D₃ t₃ ((patchD (fermiLam d) n a' - patchD (fermiLam d) n a) (evol D₂ t₂
      ((patchD (fermiLam d) n c' - patchD (fermiLam d) n c) h)))⟫_ℂ‖ₑ ≤
      ∫⁻ z₂, ‖a z₂ - a' z₂‖ₑ * (‖⟪f, evol D₃ t₃ (σ z₂)⟫_ℂ‖ₑ *
        ∫⁻ z₁, ‖c z₁ - c' z₁‖ₑ * (‖⟪σ z₂, evol D₂ t₂ (σ z₁)⟫_ℂ‖ₑ * ‖⟪σ z₁, h⟫_ℂ‖ₑ)) := by
    rw [inner_evol_right s₃]
    refine (enorm_inner_patchD_sub_le ha ha' hab hab' _ n _ _).trans (lintegral_mono fun z₂ => ?_)
    rw [← inner_evol_right s₃]
    gcongr
    exact i1 z₂
  have i3 : ∀ z₂, ‖⟪f, evol D₃ t₃ (σ z₂)⟫_ℂ‖ₑ *
      ∫⁻ z₁, ‖c z₁ - c' z₁‖ₑ * (‖⟪σ z₂, evol D₂ t₂ (σ z₁)⟫_ℂ‖ₑ * ‖⟪σ z₁, h⟫_ℂ‖ₑ) ≤
        ENNReal.ofReal K * ENNReal.ofReal (vecW (expM d) (z₂ - x)) *
          ENNReal.ofReal (avgW (fun y => c y - c' y) x) := fun z₂ => by
    rw [← lintegral_const_mul' _ _ eNorm_ne_top, ← wc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun z₁ => ?_
    have j := norm_chain_mul_le hn hφ h₁ h₂ h₃ hb₁ hb₂ hb₃ ht₁ ht₂ ht₃ hτ x z₁ z₂
    have j' := ENNReal.ofReal_le_ofReal j
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ofReal_norm, ofReal_norm, ← hK, ENNReal.ofReal_mul hK0,
      ENNReal.ofReal_mul (vecW_pos _ _).le] at j'
    calc _ = ‖⟪f, evol D₃ t₃ (σ z₂)⟫_ℂ‖ₑ * (‖⟪σ z₂, evol D₂ t₂ (σ z₁)⟫_ℂ‖ₑ *
          ‖⟪σ z₁, h⟫_ℂ‖ₑ) * ‖c z₁ - c' z₁‖ₑ := by ring
      _ ≤ _ := mul_le_mul_left j' _
      _ = _ := by ring
  have i4 : ‖⟪f, evol D₃ t₃ ((patchD (fermiLam d) n a' - patchD (fermiLam d) n a) (evol D₂ t₂
      ((patchD (fermiLam d) n c' - patchD (fermiLam d) n c) h)))⟫_ℂ‖ₑ ≤
      ENNReal.ofReal (K * (avgW (fun y => a y - a' y) x * avgW (fun y => c y - c' y) x)) := by
    refine i2.trans ((lintegral_mono fun z₂ => mul_le_mul_right (i3 z₂) _).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul (avgW_nonneg _ x), ← wa]
    have e : ∀ z₂ : Pos d, ‖a z₂ - a' z₂‖ₑ * (ENNReal.ofReal K *
        ENNReal.ofReal (vecW (expM d) (z₂ - x)) * ENNReal.ofReal (avgW (fun y => c y - c' y) x)) =
          (ENNReal.ofReal K * ENNReal.ofReal (avgW (fun y => c y - c' y) x)) *
            (ENNReal.ofReal (vecW (expM d) (z₂ - x)) * ‖a z₂ - a' z₂‖ₑ) := fun z₂ => by ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    ring
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0
    (mul_nonneg (avgW_nonneg _ x) (avgW_nonneg _ x)))] at i4

end Kinetic
