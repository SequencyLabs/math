/-
D69N formalization, the route to `WitnessHartree`: node H2 of `BLUEPRINT.md`, a Bochner identity
for the one-electron operator: the identity for the regularised unit field.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.CoulombSmooth
public import D69N.Foundations.Cutoff
public import D69N.Foundations.StateOps
public import D69N.Spectrum.HamiltonianAux
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Node H2, first part: the Bochner identity for a regularised field

Let `e_a = x_a/√(|x|² + ε²)`, `ε > 0`, a smooth field with symmetric gradient `H_{ab} = ∂_b e_a`.
For a test function `u ∈ C_c^∞(ℝ³)` let `F = ∇u + e u`, again in `C_c^∞`, and `G = -div F + e·F`.
Then

* `‖G‖² = ‖∇F‖² - ∫ (div e) |F|² + ∫ |e|² |F|² + 2 ∫ ⟨F, H F⟩` (`null_defect₁`),
* `‖F‖² = ⟨u, G⟩` (`null_defect₂`).

Proof of the first: `|G|²` minus the integrand of the right side is, at every point, a sum of terms
`∂_b (conj(f) g)` with test functions `f`, `g` (`bochner_algebra`).  The only facts used are the
symmetry of `H` and `∂_a F_b - ∂_b F_a = e_b F_a - e_a F_b` (`fldGrad_swap`).

The limit `ε → 0` is in `D69N/Route/Bochner.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

namespace Bochner

open CoulombSmooth

/-! ## The regularised unit field, general derivative -/

/-- `∂_b (z_a / √(|z|² + ε²)) = δ_{ab}/√(|z|² + ε²) − z_a z_b / (|z|² + ε²)^{3/2}`, the full
first-order derivative of the regularised unit field (both the diagonal `b = a` and the
off-diagonal `b ≠ a` cases). -/
noncomputable def regFieldDeriv2 (ε : ℝ) (a b : Fin 3) (z : E3) : ℝ :=
  (if a = b then (1 : ℝ) else 0) / regNorm ε z - z a * z b / regNorm ε z ^ 3

/-- The regularised unit field has an explicit Fréchet derivative everywhere. -/
theorem hasFDerivAt_regField' {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    HasFDerivAt (regField ε a)
      ((regNorm ε z)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a
        - ((z a) / regNorm ε z ^ 3) • innerSL ℝ z) z := by
  have hs : (0 : ℝ) < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hqpos := regNorm_pos hε z
  have hq0 : regNorm ε z ≠ 0 := hqpos.ne'
  have h1 : HasFDerivAt (fun w : E3 => ‖w‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const _
  have h2 := h1.sqrt hs.ne'
  have hqinv := (hasDerivAt_inv hq0).comp_hasFDerivAt z h2
  have hp : HasFDerivAt (fun w : E3 => w a) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).hasFDerivAt
  have hmul := hp.mul hqinv
  refine hmul.congr_fderiv ?_
  ext v
  have hsq : Real.sqrt (‖z‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  simp only [add_apply, sub_apply, smul_apply, coe_innerSL_apply, smul_eq_mul,
    PiLp.proj_apply, Function.comp_apply, nsmul_eq_mul, Nat.cast_ofNat, regNorm]
  field_simp
  ring

/-- `∂_b` of the regularised unit field in the `b`-coordinate direction equals `regFieldDeriv2`. -/
theorem fderiv_regField'_single {ε : ℝ} (hε : 0 < ε) (a b : Fin 3) (z : E3) :
    fderiv ℝ (regField ε a) z (EuclideanSpace.single b (1 : ℝ)) = regFieldDeriv2 ε a b z := by
  have hq0 : regNorm ε z ≠ 0 := (regNorm_pos hε z).ne'
  rw [(hasFDerivAt_regField' hε a z).fderiv, regFieldDeriv2]
  simp only [sub_apply, smul_apply, coe_innerSL_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
  field_simp

/-- The regularised unit field is smooth (its denominator is bounded below by `ε > 0`). -/
theorem contDiff_regField {ε : ℝ} (hε : 0 < ε) (a : Fin 3) : ContDiff ℝ ∞ (regField ε a) := by
  have hden : ContDiff ℝ ∞ fun z : E3 => ‖z‖ ^ 2 + ε ^ 2 :=
    (contDiff_norm_sq ℝ).add contDiff_const
  have hsqrt : ContDiff ℝ ∞ (regNorm ε) :=
    contDiff_iff_contDiffAt.2 fun z =>
      (Real.contDiffAt_sqrt (by positivity)).comp z hden.contDiffAt
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).contDiff.div hsqrt
    fun z => (regNorm_pos hε z).ne'

/-- The regularised unit field as a complex function of `x ∈ Pos 1`. -/
noncomputable def cfield (ε : ℝ) (a : Fin 3) (x : Pos 1) : ℂ := (regField ε a (x 0) : ℂ)

theorem contDiff_cfield {ε : ℝ} (hε : 0 < ε) (a : Fin 3) : ContDiff ℝ ∞ (cfield ε a) := by
  have h0 : ContDiff ℝ ∞ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0)) :=
    ContinuousLinearMap.contDiff _
  show ContDiff ℝ ∞ (fun x : Pos 1 => ((regField ε a (x 0) : ℝ) : ℂ))
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_regField hε a).comp h0)

/-- The classical partial derivative of `cfield` is the full first-order derivative
`regFieldDeriv2`. -/
theorem partialDeriv_cfield {ε : ℝ} (hε : 0 < ε) (a b : Fin 3) (x : Pos 1) :
    partialDeriv (cfield ε a) 0 b x = (regFieldDeriv2 ε a b (x 0) : ℂ) := by
  have hg : Differentiable ℝ (fun x : Pos 1 => regField ε a (x 0)) :=
    ((contDiff_regField hε a).differentiable (by simp)).comp (differentiable_apply 0)
  show partialDeriv (fun x : Pos 1 => ((regField ε a (x 0) : ℝ) : ℂ)) 0 b x = _
  rw [partialDeriv_ofReal hg 0 b x]
  norm_cast
  rw [show (fun x : Pos 1 => regField ε a (x 0)) = regField ε a ∘ fun x => x 0 from rfl,
    fderiv_comp x ((contDiff_regField hε a).differentiable (by simp) (x 0))
      (differentiable_apply 0 x), ContinuousLinearMap.comp_apply,
    (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    fderiv_regField'_single hε a b (x 0)]

/-- The full first-order derivative of the regularised unit field is bounded by `2/|z|`. -/
theorem abs_regFieldDeriv2_le {ε : ℝ} (hε : 0 < ε) (a b : Fin 3) {z : E3} (hz : z ≠ 0) :
    |regFieldDeriv2 ε a b z| ≤ 2 / ‖z‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hq := regNorm_pos hε z
  have hqz : ‖z‖ ≤ regNorm ε z := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have hqz2 : ‖z‖ ^ 2 ≤ regNorm ε z ^ 2 := by rw [regNorm_sq]; nlinarith [sq_nonneg ε]
  have hza2 : z a ^ 2 ≤ ‖z‖ ^ 2 := sq_coord_le z a
  have hzb2 : z b ^ 2 ≤ ‖z‖ ^ 2 := sq_coord_le z b
  have hδ : (0 : ℝ) ≤ (if a = b then (1 : ℝ) else 0) ∧ (if a = b then (1 : ℝ) else 0) ≤ 1 := by
    constructor <;> split_ifs <;> norm_num
  rw [le_div_iff₀ hz0]
  have hrw : regFieldDeriv2 ε a b z
      = ((if a = b then (1 : ℝ) else 0) * regNorm ε z ^ 2 - z a * z b) / regNorm ε z ^ 3 := by
    rw [regFieldDeriv2]; field_simp
  have hqabs : |regNorm ε z ^ 3| = regNorm ε z ^ 3 := abs_of_nonneg (by positivity)
  rw [hrw, abs_div, hqabs, div_mul_eq_mul_div, div_le_iff₀ (show (0 : ℝ) < regNorm ε z ^ 3 by
    positivity)]
  have h1 : |(if a = b then (1 : ℝ) else 0) * regNorm ε z ^ 2 - z a * z b|
      ≤ 2 * regNorm ε z ^ 2 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;>
      nlinarith [hδ.1, hδ.2, hza2, hzb2, hqz2, sq_nonneg (z a + z b), sq_nonneg (z a - z b),
        hq.le, sq_nonneg (regNorm ε z)]
  have hstep : |(if a = b then (1 : ℝ) else 0) * regNorm ε z ^ 2 - z a * z b| * ‖z‖
      ≤ 2 * regNorm ε z ^ 2 * ‖z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
  nlinarith [hstep, hqz, hz0, hq.le, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * regNorm ε z ^ 2)
    (sub_nonneg.2 hqz)]

theorem continuous_regFieldDeriv2 {ε : ℝ} (hε : 0 < ε) (a b : Fin 3) :
    Continuous (regFieldDeriv2 ε a b) :=
  (continuous_const.div (continuous_regNorm ε) fun z => (regNorm_pos hε z).ne').sub
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) b).continuous)).div
      ((continuous_regNorm ε).pow 3) fun z => (pow_pos (regNorm_pos hε z) 3).ne')

/-! ## Algebra, symmetry of second derivatives, integration by parts -/

/-- The algebra behind the Bochner identity, at one point.  `F`, `P` stand for the field and its
gradient, `F'`, `P'` for their complex conjugates, `e` for the unit field, `H` for its gradient. -/
theorem bochner_algebra (P P' H : Fin 3 → Fin 3 → ℂ) (F F' e : Fin 3 → ℂ)
    (hH : ∀ a b, H b a = H a b) (hP : ∀ a b, P b a = P a b + (e b * F a - e a * F b))
    (hP' : ∀ a b, P' b a = P' a b + (e b * F' a - e a * F' b)) :
    (∑ a, (-P' a a + e a * F' a)) * (∑ a, (-P a a + e a * F a))
        - ∑ a, ∑ b, (P' a b * P a b - H b b * (F' a * F a) + e b * e b * (F' a * F a)
          + 2 * (H a b * (F' a * F b)))
      = ∑ a, ∑ b, ((P' a a * P b b - P' a b * P b a)
          - (P' b b * (e a * F a) + F' b * (e a * P a b + H a b * F a))
          - (P b b * (e a * F' a) + F b * (e a * P' a b + H a b * F' a))
          + (P' a b * (e b * F a) + F' a * (e b * P a b + H b b * F a))) := by
  simp only [Fin.sum_univ_three]
  rw [hP 0 1, hP 0 2, hP 1 2, hP' 0 1, hP' 0 2, hP' 1 2, hH 0 1, hH 0 2, hH 1 2]
  ring

/-- Second partial derivatives of a test function commute. -/
theorem partialDeriv_comm {f : Pos 1 → ℂ} (hf : IsTestFunction f) (a b : Fin 3) (x : Pos 1) :
    partialDeriv (partialDeriv f 0 b) 0 a x = partialDeriv (partialDeriv f 0 a) 0 b x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs : IsSymmSndFDerivAt ℝ f x :=
    hf.1.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have h : ∀ c d : Fin 3, partialDeriv (partialDeriv f 0 c) 0 d x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single 0 (EuclideanSpace.single d (1 : ℝ)))
        (Pi.single 0 (EuclideanSpace.single c (1 : ℝ))) := fun c d => by
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 0 (EuclideanSpace.single c (1 : ℝ)))) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h, hs]

/-- `f` is integrable with integral `0`. -/
def Null (f : Pos 1 → ℂ) : Prop := Integrable f ∧ ∫ x, f x = 0

theorem Null.add {f g : Pos 1 → ℂ} (hf : Null f) (hg : Null g) : Null fun x => f x + g x :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

theorem Null.sub {f g : Pos 1 → ℂ} (hf : Null f) (hg : Null g) : Null fun x => f x - g x :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2, sub_zero]⟩

theorem Null.sum {f : Fin 3 → Pos 1 → ℂ} (hf : ∀ a, Null (f a)) : Null fun x => ∑ a, f a x :=
  ⟨integrable_finsetSum _ fun a _ => (hf a).1, by
    rw [integral_finsetSum _ fun a _ => (hf a).1, Finset.sum_eq_zero fun a _ => (hf a).2]⟩

theorem Null.conj {f : Pos 1 → ℂ} (hf : Null f) : Null fun x => conj (f x) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1, by
    rw [integral_conj, hf.2, map_zero]⟩

/-- Integration by parts for test functions: `∂_b (conj(f) g)` has integral `0`. -/
theorem null_byParts {f g : Pos 1 → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g)
    (b : Fin 3) :
    Null fun x => conj (partialDeriv f 0 b x) * g x + conj (f x) * partialDeriv g 0 b x := by
  have h := hasWeakPartial_of_contDiff (hg.1.of_le (by norm_cast)) 0 b _ hf.conj
  simp only [partialDeriv_conj hf, mul_comm (g _), mul_comm (partialDeriv g 0 b _)] at h
  have i1 := StateOps.integrable_mul_of_memLp_two hg.memLp_two
    (hf.partialDeriv 0 b).conj.1.continuous (hf.partialDeriv 0 b).conj.2
  have i2 := StateOps.integrable_mul_of_memLp_two (hg.partialDeriv 0 b).memLp_two
    hf.conj.1.continuous hf.conj.2
  simp only [mul_comm (g _), mul_comm (partialDeriv g 0 b _)] at i1 i2
  exact ⟨i1.add i2, by rw [integral_add i1 i2, h, neg_add_cancel]⟩

/-! ## The field `∇u + e u` -/

/-- `F_a = ∂_a u + e_a u`. -/
noncomputable def fld (u : Pos 1 → ℂ) (e : Fin 3 → Pos 1 → ℂ) (a : Fin 3) (x : Pos 1) : ℂ :=
  partialDeriv u 0 a x + e a x * u x

/-- `∂_b F_a = ∂_b ∂_a u + e_a ∂_b u + H_{ab} u`, where `H_{ab} = ∂_b e_a`. -/
noncomputable def fldGrad (u : Pos 1 → ℂ) (e : Fin 3 → Pos 1 → ℂ) (H : Fin 3 → Fin 3 → Pos 1 → ℂ)
    (a b : Fin 3) (x : Pos 1) : ℂ :=
  partialDeriv (partialDeriv u 0 a) 0 b x + (e a x * partialDeriv u 0 b x + H a b x * u x)

/-- `-div F + e · F`; for `e = x̂` this is `(2h + 1) u`. -/
noncomputable def src (u : Pos 1 → ℂ) (e : Fin 3 → Pos 1 → ℂ) (H : Fin 3 → Fin 3 → Pos 1 → ℂ)
    (x : Pos 1) : ℂ :=
  ∑ a, (-fldGrad u e H a a x + e a x * fld u e a x)

/-- The integrand of the first identity:
`|-div F + e·F|² - |∇F|² + (div e)|F|² - |e|²|F|² - 2 ⟨F, H F⟩`. -/
noncomputable def defect₁ (u : Pos 1 → ℂ) (e : Fin 3 → Pos 1 → ℂ)
    (H : Fin 3 → Fin 3 → Pos 1 → ℂ) (x : Pos 1) : ℂ :=
  conj (src u e H x) * src u e H x
    - ∑ a, ∑ b, (conj (fldGrad u e H a b x) * fldGrad u e H a b x
      - H b b x * (conj (fld u e a x) * fld u e a x)
      + e b x * e b x * (conj (fld u e a x) * fld u e a x)
      + 2 * (H a b x * (conj (fld u e a x) * fld u e b x)))

/-- The integrand of the second identity: `|F|² - conj(u) (-div F + e·F)`. -/
noncomputable def defect₂ (u : Pos 1 → ℂ) (e : Fin 3 → Pos 1 → ℂ)
    (H : Fin 3 → Fin 3 → Pos 1 → ℂ) (x : Pos 1) : ℂ :=
  ∑ a, conj (fld u e a x) * fld u e a x - conj (u x) * src u e H x

/-- The Hessian of `√(|x|² + ε²)` as a complex function on `Pos 1`. -/
noncomputable def cder (ε : ℝ) (a b : Fin 3) (x : Pos 1) : ℂ := (regFieldDeriv2 ε a b (x 0) : ℂ)

theorem cder_symm (ε : ℝ) (a b : Fin 3) (x : Pos 1) : cder ε b a x = cder ε a b x := by
  simp only [cder, regFieldDeriv2, eq_comm (a := b), mul_comm (x 0 b)]

section Regularised

variable {u : Pos 1 → ℂ} {ε : ℝ}

theorem isTestFunction_cfield_mul (hε : 0 < ε) (hu : IsTestFunction u) (a : Fin 3) :
    IsTestFunction fun x => cfield ε a x * u x :=
  ⟨(contDiff_cfield hε a).mul hu.1, hu.2.mul_left⟩

theorem partialDeriv_cfield_mul (hε : 0 < ε) (hu : IsTestFunction u) (a b : Fin 3) (x : Pos 1) :
    partialDeriv (fun x => cfield ε a x * u x) 0 b x
      = cfield ε a x * partialDeriv u 0 b x + cder ε a b x * u x := by
  rw [partialDeriv_mul ((contDiff_cfield hε a).differentiable (by simp) x)
    (hu.1.differentiable (by simp) x), partialDeriv_cfield hε, cder]

theorem isTestFunction_fld (hε : 0 < ε) (hu : IsTestFunction u) (a : Fin 3) :
    IsTestFunction (fld u (cfield ε) a) :=
  ⟨(hu.partialDeriv 0 a).1.add (isTestFunction_cfield_mul hε hu a).1,
    (hu.partialDeriv 0 a).2.add (isTestFunction_cfield_mul hε hu a).2⟩

theorem partialDeriv_fld (hε : 0 < ε) (hu : IsTestFunction u) (a b : Fin 3) (x : Pos 1) :
    partialDeriv (fld u (cfield ε) a) 0 b x = fldGrad u (cfield ε) (cder ε) a b x := by
  rw [fldGrad, ← partialDeriv_cfield_mul hε hu]
  have h := fderiv_fun_add ((hu.partialDeriv 0 a).1.differentiable (by simp) x)
    ((isTestFunction_cfield_mul hε hu a).1.differentiable (by simp) x)
  exact congrArg (fun L => L (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))) h

theorem conj_cfield (a : Fin 3) (x : Pos 1) : conj (cfield ε a x) = cfield ε a x :=
  Complex.conj_ofReal _

theorem conj_cder (a b : Fin 3) (x : Pos 1) : conj (cder ε a b x) = cder ε a b x :=
  Complex.conj_ofReal _

/-- The curl of `F = ∇u + e u` for a gradient field `e`. -/
theorem fldGrad_swap (hu : IsTestFunction u) (a b : Fin 3) (x : Pos 1) :
    fldGrad u (cfield ε) (cder ε) b a x = fldGrad u (cfield ε) (cder ε) a b x
      + (cfield ε b x * fld u (cfield ε) a x - cfield ε a x * fld u (cfield ε) b x) := by
  simp only [fldGrad, fld]
  rw [partialDeriv_comm hu a b, cder_symm]
  ring

/-- **The Bochner identity for the regularised field.** -/
theorem null_defect₁ (hε : 0 < ε) (hu : IsTestFunction u) :
    Null (defect₁ u (cfield ε) (cder ε)) := by
  set F := fld u (cfield ε) with hF
  set P := fldGrad u (cfield ε) (cder ε) with hP
  have tF : ∀ a, IsTestFunction (F a) := isTestFunction_fld hε hu
  have dF : ∀ a b x, partialDeriv (F a) 0 b x = P a b x := partialDeriv_fld hε hu
  have n1 : ∀ a b, Null fun x => conj (P a a x) * P b b x - conj (P a b x) * P b a x := by
    intro a b
    have h := (null_byParts (tF a) ((tF b).partialDeriv 0 b) a).sub
      (null_byParts (tF a) ((tF b).partialDeriv 0 a) b)
    simpa only [partialDeriv_comm (tF b) a b, dF, add_sub_add_right_eq_sub] using h
  have n2 : ∀ a b, Null fun x => conj (P b b x) * (cfield ε a x * F a x)
      + conj (F b x) * (cfield ε a x * P a b x + cder ε a b x * F a x) := by
    intro a b
    have h := null_byParts (tF b) (isTestFunction_cfield_mul hε (tF a) a) b
    simpa only [partialDeriv_cfield_mul hε (tF a), dF] using h
  have n3 : ∀ a b, Null fun x => conj (P a b x) * (cfield ε b x * F a x)
      + conj (F a x) * (cfield ε b x * P a b x + cder ε b b x * F a x) := by
    intro a b
    have h := null_byParts (tF a) (isTestFunction_cfield_mul hε (tF a) b) b
    simpa only [partialDeriv_cfield_mul hε (tF a), dF] using h
  have h := Null.sum fun a => Null.sum fun b => (((n1 a b).sub (n2 a b)).sub (n2 a b).conj).add
    (n3 a b)
  simp only [map_add, map_mul, conj_cfield, conj_cder, Complex.conj_conj] at h
  refine (congrArg Null (funext fun x => ?_)).mpr h
  rw [defect₁, src, map_sum]
  simp only [map_add, map_neg, map_mul, conj_cfield, ← hF, ← hP]
  exact bochner_algebra (fun a b => P a b x) (fun a b => conj (P a b x)) (fun a b => cder ε a b x)
    (fun a => F a x) (fun a => conj (F a x)) (fun a => cfield ε a x)
    (fun a b => cder_symm ε a b x) (fun a b => fldGrad_swap hu a b x) fun a b => by
      simp only [hP, fldGrad_swap hu a b x, map_add, map_sub, map_mul, conj_cfield, ← hF]

/-- The form identity `‖F‖² = ⟨u, (-div F + e·F)⟩` for the regularised field. -/
theorem null_defect₂ (hε : 0 < ε) (hu : IsTestFunction u) :
    Null (defect₂ u (cfield ε) (cder ε)) := by
  have h := Null.sum fun a => null_byParts hu (isTestFunction_fld hε hu a) a
  simp only [partialDeriv_fld hε hu] at h
  refine (congrArg Null (funext fun x => ?_)).mpr h
  rw [defect₂, src, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : conj (fld u (cfield ε) a x)
      = conj (partialDeriv u 0 a x) + cfield ε a x * conj (u x) := by
    rw [fld, map_add, map_mul, conj_cfield]
  rw [e]
  ring

end Regularised

end Bochner

end D69N
