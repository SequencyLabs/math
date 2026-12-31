/-
D69N formalization, foundations: the Coulomb uncertainty inequality for `C¹` functions.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.StatementSanity0
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Coulomb uncertainty inequality, classical version

For a `C¹` function `u : (ℝ³)^N → ℂ` such that `u` and the three partial derivatives
`∂_{j,a} u` (`a = 1, 2, 3`) of electron `j` are square integrable,

`∫ |u(x)|² / |x_j − c| dx ≤ ‖u‖₂ · ‖∇_j u‖₂ = (∫ |u|²)^{1/2} · (Σ_a ∫ |∂_{j,a} u|²)^{1/2}`,

and the left-hand side is the integral of an integrable function.  Here the centre `c` is a fixed
point `y ∈ ℝ³` (`coulomb_le_of_contDiff`), the position `x_k` of another electron `k ≠ j`
(`coulomb_pair_le_of_contDiff`), or any differentiable function of `x` that does not depend on
`x_j` (`coulomb_le_of_contDiff_of_centre`).  The constant `1` is sharp (hydrogen ground state),
and no compact support and no decay beyond square integrability is assumed.  Only the derivatives
with respect to the three coordinates of electron `j` enter.

## Proof

Fix `ε > 0`, write `r(x) = x_j − c(x)` and `q(x) = √(|r(x)|² + ε²)`, and consider the bounded
smooth vector field `e_a = r_a / q` (`CoulombSmooth.regField`).  It satisfies `Σ_a e_a² ≤ 1`,
and `∂_{j,a} e_a = 1/q − r_a²/q³` (`CoulombSmooth.regFieldDeriv`) is bounded with
`Σ_a ∂_{j,a} e_a = (2|r|² + 3ε²)/q³ ≥ 2/q`.  Integration by parts in the direction `(j, a)`
(Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, which needs integrability only)
gives `∫ |u|² ∂_{j,a} e_a = − ∫ 2 Re(ū ∂_{j,a} u) e_a`.  Summing over `a` and using
`−2 t Re(ū ∂_{j,a} u) e_a ≤ t² |u|² e_a² + |∂_{j,a} u|²` for every real `t`,

`t · J ≤ t² ∫ |u|² + Σ_a ∫ |∂_{j,a} u|²`  for all `t ∈ ℝ`,  where  `J = ∫ |u|² Σ_a ∂_{j,a} e_a`,

so the discriminant of this quadratic polynomial in `t` is nonpositive:
`2 ∫ |u|²/q ≤ J ≤ 2 ‖u‖₂ ‖∇_j u‖₂` (`CoulombSmooth.integral_norm_sq_div_regNorm_le`).
Finally `ε = 1/(n+1) ↓ 0` and Fatou's lemma (`integrable_and_integral_le_of_ae_tendsto`, stated
for Bochner integrals of nonnegative functions on any measure space) give the inequality and the
integrability (`coulomb_le_of_contDiff_of_fderiv`).  Where `r(x) = 0`, Lean's `a / 0 = 0` makes
the integrand `0`, which is below every regularised integrand, so no null set has to be discussed.

The auxiliary declarations about the regularised field live in the namespace
`D69N.CoulombSmooth`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## Fatou's lemma for Bochner integrals of nonnegative functions -/

/-- **Fatou's lemma for Bochner integrals of nonnegative functions.**  Let `F n ≥ 0` be
integrable with `∫ F n ≤ K` for every `n`, and let `f ≥ 0` be almost everywhere strongly
measurable such that for almost every `x` either `f x = 0` or `F n x → f x` as `n → ∞`.  Then `f`
is integrable and `∫ f ≤ K`. -/
theorem integrable_and_integral_le_of_ae_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f : α → ℝ} {K : ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hF0 : ∀ n, 0 ≤ᵐ[μ] F n) (hFK : ∀ n, ∫ x, F n x ∂μ ≤ K)
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hlim : ∀ᵐ x ∂μ, f x = 0 ∨ Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (f x))) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ K := by
  have hK0 : 0 ≤ K := (integral_nonneg_of_ae (hF0 0)).trans (hFK 0)
  have hreg : ∀ n, ∫⁻ x, ENNReal.ofReal (F n x) ∂μ ≤ ENNReal.ofReal K := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (hF0 n)]
    exact ENNReal.ofReal_le_ofReal (hFK n)
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (f x)
      ≤ Filter.liminf (fun n => ENNReal.ofReal (F n x)) Filter.atTop := by
    filter_upwards [hlim] with x hx
    rcases hx with h0 | ht
    · simp only [h0, ENNReal.ofReal_zero, zero_le]
    · exact (ENNReal.tendsto_ofReal ht).liminf_eq.ge
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal K :=
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
        ≤ ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (F n x)) Filter.atTop ∂μ :=
          lintegral_mono_ae hpt
      _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) Filter.atTop :=
          lintegral_liminf_le' fun n => (hF n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal K :=
          Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hreg)
  refine ⟨⟨hf, (hasFiniteIntegral_iff_ofReal hf0).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hf]
  exact ENNReal.toReal_le_of_le_ofReal hK0 hlin

namespace CoulombSmooth

/-! ## The regularised distance and the regularised unit vector field on `ℝ³` -/

/-- The regularised distance `√(|z|² + ε²)` on `ℝ³`. -/
noncomputable def regNorm (ε : ℝ) (z : E3) : ℝ := Real.sqrt (‖z‖ ^ 2 + ε ^ 2)

/-- The `a`-th component `z_a / √(|z|² + ε²)` of the regularised unit vector field on `ℝ³`. -/
noncomputable def regField (ε : ℝ) (a : Fin 3) (z : E3) : ℝ := z a / regNorm ε z

/-- The derivative `∂_a (z_a / √(|z|² + ε²)) = 1 / √(|z|² + ε²) − z_a² / (|z|² + ε²)^{3/2}` of
the `a`-th component of the regularised unit vector field in the `a`-th coordinate direction
(see `fderiv_regField_single`). -/
noncomputable def regFieldDeriv (ε : ℝ) (a : Fin 3) (z : E3) : ℝ :=
  (regNorm ε z)⁻¹ - z a ^ 2 / regNorm ε z ^ 3

theorem regNorm_sq (ε : ℝ) (z : E3) : regNorm ε z ^ 2 = ‖z‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem regNorm_pos {ε : ℝ} (hε : 0 < ε) (z : E3) : 0 < regNorm ε z :=
  Real.sqrt_pos.2 (by positivity)

theorem continuous_regNorm (ε : ℝ) : Continuous (regNorm ε) :=
  ((continuous_norm.pow 2).add continuous_const).sqrt

theorem le_regNorm (ε : ℝ) (z : E3) : ε ≤ regNorm ε z := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg ‖z‖]

/-- Without regularisation the regularised distance is the Euclidean norm. -/
theorem regNorm_zero (z : E3) : regNorm 0 z = ‖z‖ := by
  simp only [regNorm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    norm_nonneg, Real.sqrt_sq]

/-- `Σ_a z_a² = |z|²` on `ℝ³`. -/
theorem sum_sq_coord (z : E3) : ∑ a : Fin 3, z a ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem sq_coord_le (z : E3) (a : Fin 3) : z a ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sum_sq_coord]
  exact Finset.single_le_sum (f := fun a => z a ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)

/-- The regularised unit vector field has length at most `1`. -/
theorem sum_sq_regField_le_one {ε : ℝ} (hε : 0 < ε) (z : E3) :
    ∑ a : Fin 3, regField ε a z ^ 2 ≤ 1 := by
  have hq := regNorm_pos hε z
  have h : ∑ a : Fin 3, regField ε a z ^ 2 = ‖z‖ ^ 2 / regNorm ε z ^ 2 := by
    simp only [regField, div_pow, ← Finset.sum_div, sum_sq_coord]
  rw [h, div_le_one (by positivity), regNorm_sq]
  nlinarith [sq_nonneg ε]

theorem abs_regField_le_one {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    |regField ε a z| ≤ 1 := by
  have h1 : regField ε a z ^ 2 ≤ ∑ b : Fin 3, regField ε b z ^ 2 :=
    Finset.single_le_sum (f := fun b => regField ε b z ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ a)
  have h2 : regField ε a z ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow]
    exact h1.trans (sum_sq_regField_le_one hε z)
  exact abs_le_of_sq_le_sq h2 zero_le_one

theorem continuous_regField {ε : ℝ} (hε : 0 < ε) (a : Fin 3) : Continuous (regField ε a) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).continuous).div (continuous_regNorm ε)
    fun z => (regNorm_pos hε z).ne'

theorem continuous_regFieldDeriv {ε : ℝ} (hε : 0 < ε) (a : Fin 3) :
    Continuous (regFieldDeriv ε a) :=
  ((continuous_regNorm ε).inv₀ fun z => (regNorm_pos hε z).ne').sub
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).continuous).pow 2).div
      ((continuous_regNorm ε).pow 3) fun z => (pow_pos (regNorm_pos hε z) 3).ne')

theorem regFieldDeriv_nonneg {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    0 ≤ regFieldDeriv ε a z := by
  have hq := regNorm_pos hε z
  have h : z a ^ 2 / regNorm ε z ^ 3 ≤ (regNorm ε z)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have e : (regNorm ε z)⁻¹ * regNorm ε z ^ 3 = regNorm ε z ^ 2 := by
      field_simp
    rw [e, regNorm_sq]
    nlinarith [sq_coord_le z a, sq_nonneg ε]
  exact sub_nonneg.2 h

theorem regFieldDeriv_le {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    regFieldDeriv ε a z ≤ ε⁻¹ := by
  have hq := regNorm_pos hε z
  have h1 : (regNorm ε z)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (le_regNorm ε z)
  have h2 : 0 ≤ z a ^ 2 / regNorm ε z ^ 3 := by positivity
  simp only [regFieldDeriv]
  linarith

theorem abs_regFieldDeriv_le {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    |regFieldDeriv ε a z| ≤ ε⁻¹ := by
  rw [abs_of_nonneg (regFieldDeriv_nonneg hε a z)]
  exact regFieldDeriv_le hε a z

/-- The divergence of the regularised unit vector field is at least `2 / √(|z|² + ε²)`:
`Σ_a ∂_a (z_a / √(|z|² + ε²)) = (2|z|² + 3ε²) / (|z|² + ε²)^{3/2} ≥ 2 / √(|z|² + ε²)`. -/
theorem two_div_regNorm_le_sum {ε : ℝ} (hε : 0 < ε) (z : E3) :
    2 / regNorm ε z ≤ ∑ a : Fin 3, regFieldDeriv ε a z := by
  have hq := regNorm_pos hε z
  have h : ‖z‖ ^ 2 / regNorm ε z ^ 3 ≤ (regNorm ε z)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have e : (regNorm ε z)⁻¹ * regNorm ε z ^ 3 = regNorm ε z ^ 2 := by
      field_simp
    rw [e, regNorm_sq]
    nlinarith [sq_nonneg ε]
  have e : ∑ a : Fin 3, regFieldDeriv ε a z
      = 3 * (regNorm ε z)⁻¹ - ‖z‖ ^ 2 / regNorm ε z ^ 3 := by
    simp only [regFieldDeriv, Finset.sum_sub_distrib, ← Finset.sum_div, sum_sq_coord]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  rw [e, div_eq_mul_inv]
  linarith

/-- The regularised unit vector field is differentiable, and its derivative in its own coordinate
direction is `regFieldDeriv`. -/
theorem hasFDerivAt_regField {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (regField ε a) D z ∧
      D (EuclideanSpace.single a 1) = regFieldDeriv ε a z := by
  have hs : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hq : Real.sqrt (‖z‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h1 : HasFDerivAt (fun w : E3 => ‖w‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const _
  have h2 := h1.sqrt hs.ne'
  have h3 := (hasDerivAt_inv hq).comp_hasFDerivAt z h2
  have h4 : HasFDerivAt (fun w : E3 => w a) (EuclideanSpace.proj (𝕜 := ℝ) a) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).hasFDerivAt
  refine ⟨_, h4.mul h3, ?_⟩
  simp only [one_div, mul_inv_rev, neg_smul, smul_neg, regNorm, add_apply, neg_apply,
    smul_apply, coe_innerSL_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, PiLp.proj_apply, PiLp.single_eq_same, mul_one,
    regFieldDeriv]
  field_simp
  ring

theorem differentiable_regField {ε : ℝ} (hε : 0 < ε) (a : Fin 3) :
    Differentiable ℝ (regField ε a) := fun z => by
  obtain ⟨D, hD, -⟩ := hasFDerivAt_regField hε a z
  exact hD.differentiableAt

/-- `∂_a (z_a / √(|z|² + ε²)) = 1 / √(|z|² + ε²) − z_a² / (|z|² + ε²)^{3/2}`. -/
theorem fderiv_regField_single {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    fderiv ℝ (regField ε a) z (EuclideanSpace.single a 1) = regFieldDeriv ε a z := by
  obtain ⟨D, hD, h⟩ := hasFDerivAt_regField hε a z
  rw [hD.fderiv, h]

/-- As `ε = 1/(n+1) ↓ 0`, the regularised Coulomb factor `c / √(|z|² + ε²)` tends to `c / |z|`,
for `z ≠ 0`. -/
theorem tendsto_div_regNorm {z : E3} (hz : z ≠ 0) (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => c / regNorm (1 / ((n : ℝ) + 1)) z) Filter.atTop
      (nhds (c / ‖z‖)) := by
  have hc : ContinuousAt (fun ε : ℝ => c / regNorm ε z) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · unfold regNorm
      fun_prop
    · rw [regNorm_zero]
      exact norm_ne_zero_iff.2 hz
  have h := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [regNorm_zero] at h
  exact h

/-- The pointwise Young inequality behind the quadratic bound: for real `t`, `g` and complex
`w`, `d`, `−2 t g Re(w̄ d) ≤ t² |w|² g² + |d|²`. -/
theorem neg_two_mul_inner_mul_le (t : ℝ) (w d : ℂ) (g : ℝ) :
    -(t * (2 * inner ℝ w d * g)) ≤ t ^ 2 * ‖w‖ ^ 2 * g ^ 2 + ‖d‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm w d
  have h2 : -(t * (2 * inner ℝ w d * g)) ≤ 2 * (|t * g| * ‖w‖) * ‖d‖ := by
    have e : -(t * (2 * inner ℝ w d * g)) = 2 * (-(t * g) * inner ℝ w d) := by ring
    rw [e]
    have h3 : -(t * g) * inner ℝ w d ≤ |t * g| * |inner ℝ w d| := by
      rw [← abs_neg (t * g), ← abs_mul]
      exact le_abs_self _
    have h4 : |t * g| * |inner ℝ w d| ≤ |t * g| * (‖w‖ * ‖d‖) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith
  have h5 : 2 * (|t * g| * ‖w‖) * ‖d‖ ≤ (|t * g| * ‖w‖) ^ 2 + ‖d‖ ^ 2 := by
    nlinarith [sq_nonneg (|t * g| * ‖w‖ - ‖d‖)]
  have h6 : (|t * g| * ‖w‖) ^ 2 = t ^ 2 * ‖w‖ ^ 2 * g ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  linarith

/-! ## Integration by parts on `(ℝ³)^N` against the regularised field -/

section PosN

variable {N : ℕ}

/-- The partial derivatives of a `C¹` function are continuous. -/
theorem continuous_partialDeriv {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N) (a : Fin 3) :
    Continuous (partialDeriv u j a) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `∂_{j,a} |u|² = 2 Re(ū ∂_{j,a} u)`, written with the real inner product of `ℂ`. -/
theorem fderiv_norm_sq_single {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N) (a : Fin 3)
    (x : Pos N) :
    fderiv ℝ (fun x => ‖u x‖ ^ 2) x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      = 2 * inner ℝ (u x) (partialDeriv u j a x) := by
  have h := ((hu.differentiable one_ne_zero x).hasFDerivAt).norm_sq
  rw [h.fderiv]
  simp only [partialDeriv, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat]

/-- Chain rule: if `∂_{j,a} r = e_a` at `x`, then
`∂_{j,a} (r_a / √(|r|² + ε²)) = 1 / √(|r|² + ε²) − r_a² / (|r|² + ε²)^{3/2}` at `x`. -/
theorem fderiv_regField_comp_single {r : Pos N → E3} (hr : Differentiable ℝ r) {j : Fin N}
    {a : Fin 3} {ε : ℝ} (hε : 0 < ε) {x : Pos N}
    (hrv : fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      = EuclideanSpace.single a 1) :
    fderiv ℝ (fun x => regField ε a (r x)) x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      = regFieldDeriv ε a (r x) := by
  have h := fderiv_comp x (differentiable_regField hε a (r x)) (hr x)
  have e : (fun x => regField ε a (r x)) = regField ε a ∘ r := rfl
  rw [e, h, ContinuousLinearMap.comp_apply, hrv, fderiv_regField_single hε]

/-- `|u|²` times a bounded continuous function is integrable, for `u ∈ L²`. -/
theorem integrable_norm_sq_mul_of_bdd {u : Pos N → ℂ} (hu2 : MemLp u 2 volume) {g : Pos N → ℝ}
    (hg : Continuous g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => ‖u x‖ ^ 2 * g x) :=
  ((memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).1 hu2).mul_bdd
    hg.aestronglyMeasurable (Filter.Eventually.of_forall hgC)

/-- `2 Re(ū ∂_{j,a} u) g` is integrable when `u, ∂_{j,a} u ∈ L²` and `g` is continuous with
`|g| ≤ 1`. -/
theorem integrable_inner_partialDeriv_mul {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N)
    (a : Fin 3) (hu2 : MemLp u 2 volume) (hdu : MemLp (partialDeriv u j a) 2 volume)
    {g : Pos N → ℝ} (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => 2 * inner ℝ (u x) (partialDeriv u j a x) * g x) := by
  have h : Integrable (fun x => 2 * (‖u x‖ * ‖partialDeriv u j a x‖)) := by
    have h0 := (hu2.integrable_mul hdu).norm.const_mul 2
    simpa only [Pi.mul_apply, norm_mul] using h0
  refine h.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_const.mul
      (hu.continuous.inner (continuous_partialDeriv hu j a))).mul hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have h1 := abs_real_inner_le_norm (u x) (partialDeriv u j a x)
    have h2 := hg1 x
    have h3 : 0 ≤ ‖u x‖ * ‖partialDeriv u j a x‖ := by positivity
    nlinarith [abs_nonneg (inner ℝ (u x) (partialDeriv u j a x)), abs_nonneg (g x)]

/-- Integration by parts in the direction `(j, a)` against the `a`-th component of the regularised
unit vector field evaluated at `r(x)`, where `∂_{j,a} r = e_a`:
`∫ |u|² (1/q − r_a²/q³) = − ∫ 2 Re(ū ∂_{j,a} u) r_a/q` with `q = √(|r|² + ε²)`. -/
theorem integral_norm_sq_mul_regFieldDeriv {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N)
    (a : Fin 3) (hu2 : MemLp u 2 volume) (hdu : MemLp (partialDeriv u j a) 2 volume)
    {r : Pos N → E3} (hr : Differentiable ℝ r)
    (hrv : ∀ x : Pos N, fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      = EuclideanSpace.single a 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ‖u x‖ ^ 2 * regFieldDeriv ε a (r x)
      = -∫ x, 2 * inner ℝ (u x) (partialDeriv u j a x) * regField ε a (r x) := by
  have hgc : Continuous fun x => regField ε a (r x) :=
    (continuous_regField hε a).comp hr.continuous
  have hg'c : Continuous fun x => regFieldDeriv ε a (r x) :=
    (continuous_regFieldDeriv hε a).comp hr.continuous
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Pos N)))
    (f := fun x => ‖u x‖ ^ 2) (g := fun x => regField ε a (r x))
    (v := Pi.single j (EuclideanSpace.single a (1 : ℝ))) ?_ ?_ ?_ ?_ ?_
  · simpa only [fderiv_norm_sq_single hu, fderiv_regField_comp_single hr hε (hrv _)] using key
  · simp only [fderiv_norm_sq_single hu]
    exact integrable_inner_partialDeriv_mul hu j a hu2 hdu hgc fun x => abs_regField_le_one hε a _
  · simp only [fderiv_regField_comp_single hr hε (hrv _)]
    exact integrable_norm_sq_mul_of_bdd hu2 hg'c fun x => abs_regFieldDeriv_le hε a _
  · exact integrable_norm_sq_mul_of_bdd hu2 hgc fun x => abs_regField_le_one hε a _
  · intro x _
    exact ((hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq).differentiableAt
  · intro x _
    exact ((differentiable_regField hε a).comp hr) x

/-- **Regularised Coulomb uncertainty inequality.**  Let `u : (ℝ³)^N → ℂ` be `C¹` with `u` and
the three derivatives `∂_{j,a} u` in `L²`, and let `r : (ℝ³)^N → ℝ³` be differentiable with
`∂_{j,a} r = e_a` for `a = 1, 2, 3`.  Then for every `ε > 0` the function
`|u|² / √(|r|² + ε²)` is integrable and
`∫ |u(x)|² / √(|r(x)|² + ε²) dx ≤ ‖u‖₂ · ‖∇_j u‖₂`. -/
theorem integral_norm_sq_div_regNorm_le {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N)
    (hu2 : MemLp u 2 volume) (hdu : ∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume)
    {r : Pos N → E3} (hr : Differentiable ℝ r)
    (hrv : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => ‖u x‖ ^ 2 / regNorm ε (r x)) ∧
      ∫ x, ‖u x‖ ^ 2 / regNorm ε (r x) ≤
        Real.sqrt (∫ x, ‖u x‖ ^ 2) *
          Real.sqrt (∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ x, ‖u x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA0 : 0 ≤ A := hA ▸ integral_nonneg fun x => by positivity
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun a _ => integral_nonneg fun x => by positivity
  have hu2i : Integrable (fun x => ‖u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).1 hu2
  have hdui : ∀ a, Integrable (fun x => ‖partialDeriv u j a x‖ ^ 2) := fun a =>
    (memLp_two_iff_integrable_sq_norm (hdu a).aestronglyMeasurable).1 (hdu a)
  have hgc : ∀ a, Continuous fun x => regField ε a (r x) := fun a =>
    (continuous_regField hε a).comp hr.continuous
  have hg'c : ∀ a, Continuous fun x => regFieldDeriv ε a (r x) := fun a =>
    (continuous_regFieldDeriv hε a).comp hr.continuous
  have hI1 : ∀ a, Integrable (fun x => ‖u x‖ ^ 2 * regFieldDeriv ε a (r x)) := fun a =>
    integrable_norm_sq_mul_of_bdd hu2 (hg'c a) fun x => abs_regFieldDeriv_le hε a _
  have hI2 : ∀ a, Integrable
      (fun x => 2 * inner ℝ (u x) (partialDeriv u j a x) * regField ε a (r x)) := fun a =>
    integrable_inner_partialDeriv_mul hu j a hu2 (hdu a) (hgc a) fun x =>
      abs_regField_le_one hε a _
  have hqc : Continuous fun x => (regNorm ε (r x))⁻¹ :=
    ((continuous_regNorm ε).comp hr.continuous).inv₀ fun x => (regNorm_pos hε _).ne'
  have hI0 : Integrable (fun x => ‖u x‖ ^ 2 / regNorm ε (r x)) := by
    have h := integrable_norm_sq_mul_of_bdd hu2 hqc (C := ε⁻¹) fun x => by
      rw [abs_of_nonneg (inv_nonneg.2 (regNorm_pos hε _).le)]
      exact inv_anti₀ hε (le_regNorm ε _)
    simpa only [div_eq_mul_inv] using h
  refine ⟨hI0, ?_⟩
  -- `J = ∫ |u|² Σ_a ∂_{j,a} e_a`, rewritten by integration by parts
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ x, ‖u x‖ ^ 2 * ∑ a : Fin 3, regFieldDeriv ε a (r x) :=
    ⟨_, rfl⟩
  have hJint : Integrable (fun x => ‖u x‖ ^ 2 * ∑ a : Fin 3, regFieldDeriv ε a (r x)) := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => hI1 a
  have hJ1 : J = ∫ x, -∑ a : Fin 3,
      2 * inner ℝ (u x) (partialDeriv u j a x) * regField ε a (r x) := by
    rw [hJ]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => hI1 a, integral_neg,
      integral_finsetSum _ fun a _ => hI2 a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ =>
      integral_norm_sq_mul_regFieldDeriv hu j a hu2 (hdu a) hr (fun x => hrv x a) hε
  -- the divergence bound: `2 ∫ |u|² / q ≤ J`
  have hlow : 2 * ∫ x, ‖u x‖ ^ 2 / regNorm ε (r x) ≤ J := by
    rw [← integral_const_mul, hJ]
    refine integral_mono (hI0.const_mul 2) hJint fun x => ?_
    have h := two_div_regNorm_le_sum hε (r x)
    have h0 : 0 ≤ ‖u x‖ ^ 2 := by positivity
    calc 2 * (‖u x‖ ^ 2 / regNorm ε (r x)) = ‖u x‖ ^ 2 * (2 / regNorm ε (r x)) := by ring
      _ ≤ ‖u x‖ ^ 2 * ∑ a : Fin 3, regFieldDeriv ε a (r x) := mul_le_mul_of_nonneg_left h h0
  -- the quadratic bound: `t J ≤ t² A + B` for every real `t`
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + -J * t + B := by
    intro t
    have hint1 : Integrable (fun x => -(t * ∑ a : Fin 3,
        2 * inner ℝ (u x) (partialDeriv u j a x) * regField ε a (r x))) :=
      ((integrable_finsetSum _ fun a _ => hI2 a).const_mul t).neg
    have hint2 : Integrable
        (fun x => t ^ 2 * ‖u x‖ ^ 2 + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2) :=
      (hu2i.const_mul _).add (integrable_finsetSum _ fun a _ => hdui a)
    have h1 : t * J = ∫ x, -(t * ∑ a : Fin 3,
        2 * inner ℝ (u x) (partialDeriv u j a x) * regField ε a (r x)) := by
      rw [hJ1, integral_neg, integral_neg, integral_const_mul]
      ring
    have h2 : t ^ 2 * A + B
        = ∫ x, (t ^ 2 * ‖u x‖ ^ 2 + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2) := by
      rw [integral_add (hu2i.const_mul _) (integrable_finsetSum _ fun a _ => hdui a),
        integral_const_mul, integral_finsetSum _ fun a _ => hdui a, hA, hB]
    have h3 : t * J ≤ t ^ 2 * A + B := by
      rw [h1, h2]
      refine integral_mono hint1 hint2 fun x => ?_
      have hs := sum_sq_regField_le_one hε (r x)
      have h0 : 0 ≤ t ^ 2 * ‖u x‖ ^ 2 := by positivity
      calc -(t * ∑ a : Fin 3, 2 * inner ℝ (u x) (partialDeriv u j a x) * regField ε a (r x))
          = ∑ a : Fin 3,
              -(t * (2 * inner ℝ (u x) (partialDeriv u j a x) * regField ε a (r x))) := by
            rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ a : Fin 3, (t ^ 2 * ‖u x‖ ^ 2 * regField ε a (r x) ^ 2
              + ‖partialDeriv u j a x‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => neg_two_mul_inner_mul_le t _ _ _
        _ = t ^ 2 * ‖u x‖ ^ 2 * ∑ a : Fin 3, regField ε a (r x) ^ 2
              + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ t ^ 2 * ‖u x‖ ^ 2 + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2 := by
            nlinarith
    nlinarith
  -- nonpositive discriminant: `J² ≤ 4 A B`
  have hdisc := discrim_le_zero hquad
  rw [discrim, neg_sq] at hdisc
  have hK2 : (2 * (Real.sqrt A * Real.sqrt B)) ^ 2 = 4 * A * B := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    ring
  have hJ2 : J ^ 2 ≤ (2 * (Real.sqrt A * Real.sqrt B)) ^ 2 := by
    rw [hK2]
    linarith
  have hJle : J ≤ 2 * (Real.sqrt A * Real.sqrt B) :=
    (le_abs_self J).trans (abs_le_of_sq_le_sq hJ2 (by positivity))
  linarith

end PosN

end CoulombSmooth

open CoulombSmooth

/-! ## The Coulomb uncertainty inequality -/

/-- **Coulomb uncertainty inequality, general form.**  Let `u : (ℝ³)^N → ℂ` be `C¹` with `u` and
the three derivatives `∂_{j,a} u` (`a = 1, 2, 3`) of electron `j` in `L²`, and let
`r : (ℝ³)^N → ℝ³` be differentiable with `∂_{j,a} r = e_a` for `a = 1, 2, 3` (for instance
`r(x) = x_j − c(x)` where the centre `c(x)` does not depend on `x_j`).  Then `|u|² / |r|` is
integrable and

`∫ |u(x)|² / |r(x)| dx ≤ ‖u‖₂ · ‖∇_j u‖₂ = (∫ |u|²)^{1/2} · (Σ_a ∫ |∂_{j,a} u|²)^{1/2}`.

No compact support is assumed.  (Where `r(x) = 0` the integrand is `0` by Lean's `a / 0 = 0`.) -/
theorem coulomb_le_of_contDiff_of_fderiv {N : ℕ} (u : Pos N → ℂ) (hu : ContDiff ℝ 1 u)
    (j : Fin N) (hu2 : MemLp u 2 volume)
    (hdu : ∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume)
    (r : Pos N → E3) (hr : Differentiable ℝ r)
    (hrv : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    Integrable (fun x : Pos N => ‖u x‖ ^ 2 / ‖r x‖) ∧
      ∫ x, ‖u x‖ ^ 2 / ‖r x‖ ≤
        Real.sqrt (∫ x, ‖u x‖ ^ 2) *
          Real.sqrt (∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2) := by
  have hεpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  -- the regularised inequality for `ε = 1 / (n + 1)`
  have hreg := fun n : ℕ => integral_norm_sq_div_regNorm_le hu j hu2 hdu hr hrv (hεpos n)
  -- Fatou's lemma; where `r x = 0` the integrand is `0`, elsewhere the integrands converge
  refine integrable_and_integral_le_of_ae_tendsto
    (F := fun n x => ‖u x‖ ^ 2 / regNorm (1 / ((n : ℝ) + 1)) (r x))
    (fun n => (hreg n).1)
    (fun n => Filter.Eventually.of_forall fun x =>
      div_nonneg (by positivity) (regNorm_pos (hεpos n) _).le)
    (fun n => (hreg n).2)
    ((hu.continuous.norm.pow 2).measurable.div
      hr.continuous.norm.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by positivity)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : r x = 0
  · left
    simp only [hx, norm_zero, div_zero]
  · exact Or.inr (tendsto_div_regNorm hx _)

/-- **Coulomb uncertainty inequality, general centre.**  Let `u : (ℝ³)^N → ℂ` be `C¹` with `u`
and the three derivatives `∂_{j,a} u` (`a = 1, 2, 3`) of electron `j` in `L²`, and let the centre
`c : (ℝ³)^N → ℝ³` be differentiable and independent of `x_j` (`∂_{j,a} c = 0` for `a = 1, 2, 3`).
Then `|u|² / |x_j − c(x)|` is integrable and

`∫ |u(x)|² / |x_j − c(x)| dx ≤ ‖u‖₂ · ‖∇_j u‖₂ = (∫ |u|²)^{1/2} · (Σ_a ∫ |∂_{j,a} u|²)^{1/2}`. -/
theorem coulomb_le_of_contDiff_of_centre {N : ℕ} (u : Pos N → ℂ) (hu : ContDiff ℝ 1 u)
    (j : Fin N) (hu2 : MemLp u 2 volume)
    (hdu : ∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume)
    (c : Pos N → E3) (hc : Differentiable ℝ c)
    (hcj : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ c x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = 0) :
    Integrable (fun x : Pos N => ‖u x‖ ^ 2 / ‖x j - c x‖) ∧
      ∫ x, ‖u x‖ ^ 2 / ‖x j - c x‖ ≤
        Real.sqrt (∫ x, ‖u x‖ ^ 2) *
          Real.sqrt (∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2) := by
  refine coulomb_le_of_contDiff_of_fderiv u hu j hu2 hdu (fun x => x j - c x)
    ((differentiable_apply j).sub hc) fun x a => ?_
  have h : HasFDerivAt (fun x : Pos N => x j - c x)
      (ContinuousLinearMap.proj j - fderiv ℝ c x) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) j x).sub (hc x).hasFDerivAt
  rw [h.fderiv]
  simp only [sub_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, hcj, sub_zero]

/-- **Coulomb uncertainty inequality, one centre.**  Let `u : (ℝ³)^N → ℂ` be `C¹` (compact
support is not assumed) with `u` and the three derivatives `∂_{j,a} u` (`a = 1, 2, 3`) of
electron `j` in `L²`.  Then for every `y ∈ ℝ³` the function `|u|² / |x_j − y|` is integrable and

`∫ |u(x)|² / |x_j − y| dx ≤ ‖u‖₂ · ‖∇_j u‖₂ = (∫ |u|²)^{1/2} · (Σ_a ∫ |∂_{j,a} u|²)^{1/2}`.

The constant `1` is sharp (hydrogen ground state). -/
theorem coulomb_le_of_contDiff {N : ℕ} (u : Pos N → ℂ) (hu : ContDiff ℝ 1 u) (j : Fin N)
    (hu2 : MemLp u 2 volume) (hdu : ∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume) (y : E3) :
    Integrable (fun x : Pos N => ‖u x‖ ^ 2 / ‖x j - y‖) ∧
      ∫ x, ‖u x‖ ^ 2 / ‖x j - y‖ ≤
        Real.sqrt (∫ x, ‖u x‖ ^ 2) *
          Real.sqrt (∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2) :=
  coulomb_le_of_contDiff_of_centre u hu j hu2 hdu (fun _ => y) (differentiable_const y)
    fun x a => by simp only [fderiv_fun_const, zero_apply]

/-- **Coulomb uncertainty inequality, electron–electron.**  Let `u : (ℝ³)^N → ℂ` be `C¹`
(compact support is not assumed) with `u` and the three derivatives `∂_{j,a} u` (`a = 1, 2, 3`)
of electron `j` in `L²`.  Then for every electron `k ≠ j` the function `|u|² / |x_j − x_k|` is
integrable and

`∫ |u(x)|² / |x_j − x_k| dx ≤ ‖u‖₂ · ‖∇_j u‖₂ = (∫ |u|²)^{1/2} · (Σ_a ∫ |∂_{j,a} u|²)^{1/2}`.

Only the derivatives in the three coordinates of electron `j` are used. -/
theorem coulomb_pair_le_of_contDiff {N : ℕ} (u : Pos N → ℂ) (hu : ContDiff ℝ 1 u)
    (j k : Fin N) (hjk : j ≠ k)
    (hu2 : MemLp u 2 volume) (hdu : ∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume) :
    Integrable (fun x : Pos N => ‖u x‖ ^ 2 / ‖x j - x k‖) ∧
      ∫ x, ‖u x‖ ^ 2 / ‖x j - x k‖ ≤
        Real.sqrt (∫ x, ‖u x‖ ^ 2) *
          Real.sqrt (∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2) :=
  coulomb_le_of_contDiff_of_centre u hu j hu2 hdu (fun x => x k) (differentiable_apply k)
    fun x a => by
      rw [(hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv]
      simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hjk.symm]

end D69N
