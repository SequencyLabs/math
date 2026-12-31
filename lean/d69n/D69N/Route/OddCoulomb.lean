/-
D69N formalization, the route to `WitnessHartree`: node H1 of `BLUEPRINT.md`, the Coulomb
inequality for functions that are odd in one coordinate.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.Core
public import D69N.Foundations.CoulombWeak
public import D69N.Route.Statements
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The Coulomb inequality for odd functions

`H1_OddCoulomb_holds`: for `f ∈ H¹(ℝ³)` with `f(refl_a x) = -f(x)` for almost every `x`,

`½ ‖∇f‖² - ∫ |f|²/|x| ≥ -⅛ ‖f‖²`.

## Proof

1. **Functions vanishing on a plane** (`OddCoulomb.two_mul_integral_norm_sq_div_le`).  Let `u` be
   of class `C¹` with compact support in `(ℝ³)^N`, with `u = 0` where `t := x_{j,a} = 0`.  Then
   `2 ∫ |u|²/|x_j| ≤ Σ_b ∫ |∂_{j,b}u|² + ¼ ∫ |u|²`.  With `ϱ = √(|x_j|² + ε²)` and the real vector
   field `W = ½ x_j/ϱ - (t/(t² + ε²)) e_a` (`OddCoulomb.field`), integration by parts gives
   `0 ≤ ∫ |∇_j u + W u|² = ∫ |∇_j u|² + ∫ (|W|² - div W) |u|²`, and
   `|W|² - div W ≤ ¼ - 2/ϱ + ε²/(t² + ε²)² + ε²/((t² + ε²) ϱ)` (`OddCoulomb.majorant`).
   As `ε → 0` the right side tends to `¼ - 2/|x_j|` where `t ≠ 0`; since `|u| ≤ C |t|`, the
   integrals converge (dominated convergence).
2. **Reflections.**  `refl a` is linear, isometric in every electron and measure preserving.
   Mollification and the cutoff keep the parity (`OddCoulomb.mollify_refl`).
3. **Density.**  `f` defines a state of one electron (`OddCoulomb.toState`) with energy
   `2 · sform atomPot f`.  The test functions `ρ_m ⋆ (χ_n f)` of `D69N/Foundations/Core.lean` are
   odd and converge to `f` in the energy.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

namespace OddCoulomb

open CoulombSmooth

variable {N : ℕ}

/-! ## The regularised field -/

/-- `t/(t² + ε²)`, the regularisation of `1/t`. -/
noncomputable def recip (ε t : ℝ) : ℝ := t / (t ^ 2 + ε ^ 2)

/-- `(ε² - t²)/(t² + ε²)²`, the derivative of `recip ε`. -/
noncomputable def recipDeriv (ε t : ℝ) : ℝ := (ε ^ 2 - t ^ 2) / (t ^ 2 + ε ^ 2) ^ 2

theorem hasDerivAt_recip {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (recip ε) (recipDeriv ε t) t := by
  have h0 : t ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id t).div (((hasDerivAt_id t).pow 2).add_const (ε ^ 2)) h0
  refine h.congr_deriv ?_
  simp only [recipDeriv, id_eq]
  congr 1
  norm_num
  ring

theorem continuous_recipDeriv {ε : ℝ} (hε : 0 < ε) : Continuous (recipDeriv ε) := by
  unfold recipDeriv
  exact (by fun_prop : Continuous fun t : ℝ => ε ^ 2 - t ^ 2).div (by fun_prop)
    fun t => by positivity

/-- The component `b` of the field `W = ½ x_j/√(|x_j|² + ε²) - (t/(t² + ε²)) e_a`, `t = x_{j,a}`. -/
noncomputable def field (ε : ℝ) (j : Fin N) (a b : Fin 3) (x : Pos N) : ℝ :=
  1 / 2 * regField ε b (x j) - (if b = a then 1 else 0) * recip ε (x j a)

/-- The derivative of `field ε j a b` in the coordinate `b` of electron `j`. -/
noncomputable def fieldDeriv (ε : ℝ) (j : Fin N) (a b : Fin 3) (x : Pos N) : ℝ :=
  1 / 2 * regFieldDeriv ε b (x j) - (if b = a then 1 else 0) * recipDeriv ε (x j a)

/-- The coordinate `x ↦ x_{j,a}` has the derivative `v ↦ v_{j,a}`. -/
theorem hasFDerivAt_coord (j : Fin N) (a : Fin 3) (x : Pos N) :
    HasFDerivAt (fun x : Pos N => x j a)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j)) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j)).hasFDerivAt

theorem continuous_coord (j : Fin N) (a : Fin 3) : Continuous fun x : Pos N => x j a :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j)).continuous

theorem differentiable_field {ε : ℝ} (hε : 0 < ε) (j : Fin N) (a b : Fin 3) :
    Differentiable ℝ (field ε j a b) := fun x =>
  (((differentiable_regField hε b).comp (differentiable_apply j)) x |>.const_mul (1 / 2)).sub
    (((hasDerivAt_recip hε (x j a)).comp_hasFDerivAt x
      (hasFDerivAt_coord j a x)).differentiableAt.const_mul _)

theorem fderiv_field_single {ε : ℝ} (hε : 0 < ε) (j : Fin N) (a b : Fin 3) (x : Pos N) :
    fderiv ℝ (field ε j a b) x (Pi.single j (EuclideanSpace.single b (1 : ℝ)))
      = fieldDeriv ε j a b x := by
  have h1 : HasFDerivAt (fun x : Pos N => regField ε b (x j))
      ((fderiv ℝ (regField ε b) (x j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j)) x :=
    HasFDerivAt.comp x (g := regField ε b) (f := fun x : Pos N => x j)
      (differentiable_regField hε b (x j)).hasFDerivAt (hasFDerivAt_apply j x)
  have h2 := (hasDerivAt_recip hε (x j a)).comp_hasFDerivAt x (hasFDerivAt_coord j a x)
  have h : HasFDerivAt (field ε j a b) _ x :=
    (h1.const_mul (1 / 2)).sub (h2.const_mul (if b = a then 1 else 0))
  rw [h.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, fderiv_regField_single hε,
    PiLp.proj_apply, smul_eq_mul, fieldDeriv]
  by_cases hba : b = a
  · simp [hba]
  · simp [hba]

theorem continuous_fieldDeriv {ε : ℝ} (hε : 0 < ε) (j : Fin N) (a b : Fin 3) :
    Continuous (fieldDeriv ε j a b) :=
  (continuous_const.mul ((continuous_regFieldDeriv hε b).comp (continuous_apply j))).sub
    (continuous_const.mul ((continuous_recipDeriv hε).comp (continuous_coord j a)))

/-- The bound `¼ - 2/ϱ + ε²/(t² + ε²)² + ε²/((t² + ε²) ϱ)` for `|W|² - div W`, with
`t = z_a`, `ϱ = √(|z|² + ε²)`. -/
noncomputable def majorant (ε : ℝ) (a : Fin 3) (z : E3) : ℝ :=
  1 / 4 - 2 / regNorm ε z + ε ^ 2 / (z a ^ 2 + ε ^ 2) ^ 2
    + ε ^ 2 / ((z a ^ 2 + ε ^ 2) * regNorm ε z)

/-- `|W|² - div W ≤ majorant`. -/
theorem sum_field_sq_sub_le {ε : ℝ} (hε : 0 < ε) (j : Fin N) (a : Fin 3) (x : Pos N) :
    ∑ b, (field ε j a b x ^ 2 - fieldDeriv ε j a b x) ≤ majorant ε a (x j) := by
  have hq := regNorm_pos hε (x j)
  have hs : 0 < x j a ^ 2 + ε ^ 2 := by positivity
  have h1 := sum_sq_regField_le_one hε (x j)
  have h2 := two_div_regNorm_le_sum hε (x j)
  have e1 : ∑ b, (field ε j a b x ^ 2 - fieldDeriv ε j a b x)
      = 1 / 4 * ∑ b, regField ε b (x j) ^ 2 - 1 / 2 * ∑ b, regFieldDeriv ε b (x j)
        + (recip ε (x j a) ^ 2 + recipDeriv ε (x j a)
          - regField ε a (x j) * recip ε (x j a)) := by
    have : ∀ b, field ε j a b x ^ 2 - fieldDeriv ε j a b x
        = 1 / 4 * regField ε b (x j) ^ 2 - 1 / 2 * regFieldDeriv ε b (x j)
          + if b = a then (recip ε (x j a) ^ 2 + recipDeriv ε (x j a)
            - regField ε b (x j) * recip ε (x j a)) else 0 := fun b => by
      unfold field fieldDeriv
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : recip ε (x j a) ^ 2 + recipDeriv ε (x j a) = ε ^ 2 / (x j a ^ 2 + ε ^ 2) ^ 2 := by
    unfold recip recipDeriv
    rw [div_pow, ← add_div]
    congr 1
    ring
  have e3 : regField ε a (x j) * recip ε (x j a)
      = 1 / regNorm ε (x j) - ε ^ 2 / ((x j a ^ 2 + ε ^ 2) * regNorm ε (x j)) := by
    unfold recip regField
    field_simp
    ring
  have e4 : 2 / regNorm ε (x j) = 2 * (1 / regNorm ε (x j)) := by ring
  rw [e1, e2, e3, majorant]
  rw [e4] at h2 ⊢
  linarith

/-! ## Integration by parts and the regularised inequality -/

/-- Integration by parts: `∫ |u|² ∂_{j,b} g = -∫ 2 Re(ū ∂_{j,b}u) g` for `u ∈ C_c¹` and a real
function `g` of class `C¹` in the direction `(j, b)`. -/
theorem integral_norm_sq_mul_deriv {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (j : Fin N) (b : Fin 3) {g g' : Pos N → ℝ} (hg : Differentiable ℝ g) (hg' : Continuous g')
    (hgg : ∀ x, fderiv ℝ g x (Pi.single j (EuclideanSpace.single b (1 : ℝ))) = g' x) :
    ∫ x, ‖u x‖ ^ 2 * g' x = -∫ x, 2 * inner ℝ (u x) (partialDeriv u j b x) * g x := by
  have hs : HasCompactSupport fun x => ‖u x‖ ^ 2 :=
    hc.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hi : HasCompactSupport fun x => 2 * inner ℝ (u x) (partialDeriv u j b x) :=
    hc.mono fun x hx h0 => hx (by simp only [h0, inner_zero_left, mul_zero])
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Pos N))) (f := fun x => ‖u x‖ ^ 2) (g := g)
    (v := Pi.single j (EuclideanSpace.single b (1 : ℝ))) ?_ ?_ ?_ ?_ ?_
  · simpa only [fderiv_norm_sq_single hu, hgg] using key
  · simp only [fderiv_norm_sq_single hu]
    exact ((continuous_const.mul (hu.continuous.inner (continuous_partialDeriv hu j b))).mul
      hg.continuous).integrable_of_hasCompactSupport hi.mul_right
  · simp only [hgg]
    exact ((hu.continuous.norm.pow 2).mul hg').integrable_of_hasCompactSupport hs.mul_right
  · exact ((hu.continuous.norm.pow 2).mul hg.continuous).integrable_of_hasCompactSupport
      hs.mul_right
  · intro x _
    exact ((hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq).differentiableAt
  · intro x _
    exact hg x

theorem continuous_majorant {ε : ℝ} (hε : 0 < ε) (a : Fin 3) : Continuous (majorant ε a) := by
  have hq := continuous_regNorm ε
  have hz : Continuous fun z : E3 => z a := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).continuous
  have h1 : ∀ z : E3, regNorm ε z ≠ 0 := fun z => (regNorm_pos hε z).ne'
  have h2 : ∀ z : E3, z a ^ 2 + ε ^ 2 ≠ 0 := fun z => by positivity
  unfold majorant
  exact ((continuous_const.sub (continuous_const.div hq h1)).add
    (continuous_const.div (((hz.pow 2).add continuous_const).pow 2)
      fun z => pow_ne_zero 2 (h2 z))).add
        (continuous_const.div (((hz.pow 2).add continuous_const).mul hq)
          fun z => mul_ne_zero (h2 z) (h1 z))

/-- The square `0 ≤ ∫ |∇_j u + W u|²`, expanded and integrated by parts:
`0 ≤ Σ_b ∫ |∂_{j,b}u|² + ∫ |u|² · majorant`. -/
theorem regularised_le {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (j : Fin N) (a : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (∑ b, ∫ x, ‖partialDeriv u j b x‖ ^ 2) + ∫ x, ‖u x‖ ^ 2 * majorant ε a (x j) := by
  have hs : HasCompactSupport fun x => ‖u x‖ ^ 2 :=
    hc.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hsc := hu.continuous.norm.pow 2
  have hdc := fun b => continuous_partialDeriv hu j b
  have hds : ∀ b, HasCompactSupport (partialDeriv u j b) := fun b => hc.fderiv_apply ℝ _
  have hi : ∀ b, HasCompactSupport fun x => 2 * inner ℝ (u x) (partialDeriv u j b x) := fun b =>
    hc.mono fun x hx h0 => hx (by simp only [h0, inner_zero_left, mul_zero])
  have hW := fun b => (differentiable_field (N := N) hε j a b).continuous
  have hW' := fun b => continuous_fieldDeriv (N := N) hε j a b
  have i1 : ∀ b, Integrable fun x => ‖partialDeriv u j b x‖ ^ 2 := fun b =>
    (memLp_two_iff_integrable_sq_norm (hdc b).aestronglyMeasurable).1
      ((hdc b).memLp_of_hasCompactSupport (hds b))
  have i2 : ∀ b, Integrable fun x =>
      2 * inner ℝ (u x) (partialDeriv u j b x) * field ε j a b x := fun b =>
    ((continuous_const.mul (hu.continuous.inner (hdc b))).mul
      (hW b)).integrable_of_hasCompactSupport (hi b).mul_right
  have i3 : ∀ b, Integrable fun x => ‖u x‖ ^ 2 * field ε j a b x ^ 2 := fun b =>
    (hsc.mul ((hW b).pow 2)).integrable_of_hasCompactSupport hs.mul_right
  have i4 : ∀ b, Integrable fun x => ‖u x‖ ^ 2 * fieldDeriv ε j a b x := fun b =>
    (hsc.mul (hW' b)).integrable_of_hasCompactSupport hs.mul_right
  have hb : ∀ b, 0 ≤ (∫ x, ‖partialDeriv u j b x‖ ^ 2)
      + ∫ x, ‖u x‖ ^ 2 * (field ε j a b x ^ 2 - fieldDeriv ε j a b x) := fun b => by
    have h0 : 0 ≤ ∫ x, ‖partialDeriv u j b x + (field ε j a b x : ℂ) * u x‖ ^ 2 :=
      integral_nonneg fun x => by positivity
    have e : ∀ x, ‖partialDeriv u j b x + (field ε j a b x : ℂ) * u x‖ ^ 2
        = ‖partialDeriv u j b x‖ ^ 2
          + 2 * inner ℝ (u x) (partialDeriv u j b x) * field ε j a b x
          + ‖u x‖ ^ 2 * field ε j a b x ^ 2 := fun x => by
      rw [← Complex.real_smul, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_comm]
      ring
    have hp := integral_norm_sq_mul_deriv hu hc j b (differentiable_field hε j a b) (hW' b)
      (fderiv_field_single hε j a b)
    simp only [e] at h0
    have e2 := integral_add ((i1 b).add (i2 b)) (i3 b)
    have e1 := integral_add (i1 b) (i2 b)
    simp only [Pi.add_apply] at e2
    rw [e2, e1] at h0
    simp only [mul_sub]
    rw [integral_sub (i3 b) (i4 b), hp]
    linarith
  have hsum := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hb b
  have i5 : ∀ b, Integrable fun x =>
      ‖u x‖ ^ 2 * (field ε j a b x ^ 2 - fieldDeriv ε j a b x) := fun b => by
    simp only [mul_sub]
    exact (i3 b).sub (i4 b)
  rw [Finset.sum_add_distrib, ← integral_finsetSum _ fun b _ => i5 b] at hsum
  refine hsum.trans (add_le_add le_rfl (integral_mono (integrable_finsetSum _ fun b _ => i5 b)
    ((hsc.mul ((continuous_majorant hε a).comp
      (continuous_apply j))).integrable_of_hasCompactSupport hs.mul_right) fun x => ?_))
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_field_sq_sub_le hε j a x) (by positivity)

/-! ## The limit `ε → 0` -/

/-- A `C_c¹` function that vanishes where `x_{j,a} = 0` is `O(|x_{j,a}|)`. -/
theorem exists_norm_le_mul_abs_coord {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (j : Fin N) (a : Fin 3) (h0 : ∀ x : Pos N, x j a = 0 → u x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u x‖ ≤ C * |x j a| := by
  obtain ⟨C, hC⟩ := hu.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  refine ⟨C, C.2, fun x => ?_⟩
  have h1 : u (x - Pi.single j (EuclideanSpace.single a (x j a))) = 0 := h0 _ (by simp)
  have h := hC.dist_le_mul x (x - Pi.single j (EuclideanSpace.single a (x j a)))
  rw [h1, dist_zero_right, dist_eq_norm, sub_sub_cancel, Pi.norm_single,
    PiLp.norm_single, Real.norm_eq_abs] at h
  exact h

/-- Pointwise bound for the regularised integrand, uniform in `ε`. -/
theorem abs_mul_majorant_le {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) {w : ℝ}
    (hw : 0 ≤ w) (hw0 : z a = 0 → w = 0) :
    |w * majorant ε a z| ≤ w + 3 * (w / ‖z‖) + w / z a ^ 2 := by
  by_cases hz : z a = 0
  · simp [hw0 hz]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hz (by simp [h])
  have hz2 : 0 < z a ^ 2 := by positivity
  have hq := regNorm_pos hε z
  have hqz : ‖z‖ ≤ regNorm ε z := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have b1 : 2 / regNorm ε z ≤ 2 / ‖z‖ := div_le_div_of_nonneg_left zero_le_two hz0 hqz
  have b1' : 0 ≤ 2 / regNorm ε z := by positivity
  have b2 : ε ^ 2 / (z a ^ 2 + ε ^ 2) ^ 2 ≤ 1 / z a ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hz2]
    nlinarith [sq_nonneg (z a ^ 2), sq_nonneg (ε ^ 2), mul_pos hz2 (pow_pos hε 2)]
  have b2' : 0 ≤ ε ^ 2 / (z a ^ 2 + ε ^ 2) ^ 2 := by positivity
  have b3 : ε ^ 2 / ((z a ^ 2 + ε ^ 2) * regNorm ε z) ≤ 1 / ‖z‖ := by
    rw [div_le_div_iff₀ (by positivity) hz0, one_mul]
    exact mul_le_mul (by linarith) hqz hz0.le (by positivity)
  have b3' : 0 ≤ ε ^ 2 / ((z a ^ 2 + ε ^ 2) * regNorm ε z) := by positivity
  have hb : |majorant ε a z| ≤ 1 + 3 * (1 / ‖z‖) + 1 / z a ^ 2 := by
    have e : 2 / ‖z‖ = 2 * (1 / ‖z‖) := by ring
    have h1 : 0 ≤ 1 / ‖z‖ := by positivity
    have h2 : 0 ≤ 1 / z a ^ 2 := by positivity
    rw [majorant, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hw]
  calc w * |majorant ε a z| ≤ w * (1 + 3 * (1 / ‖z‖) + 1 / z a ^ 2) :=
        mul_le_mul_of_nonneg_left hb hw
    _ = w + 3 * (w / ‖z‖) + w / z a ^ 2 := by ring

/-- Pointwise limit of the regularised integrand. -/
theorem tendsto_majorant {a : Fin 3} {z : E3} (hz : z a ≠ 0) :
    Filter.Tendsto (fun n : ℕ => majorant (1 / ((n : ℝ) + 1)) a z) Filter.atTop
      (nhds (1 / 4 - 2 / ‖z‖)) := by
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hz (by simp [h])
  have hc : ContinuousAt (fun ε : ℝ => majorant ε a z) 0 := by
    have hq : ContinuousAt (fun ε : ℝ => regNorm ε z) 0 := by
      unfold regNorm
      fun_prop
    have h0 : regNorm 0 z ≠ 0 := by rwa [regNorm_zero]
    have h1 : z a ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using hz
    unfold majorant
    refine ((continuousAt_const.sub (continuousAt_const.div hq h0)).add ?_).add ?_
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 h1)
    · exact ContinuousAt.div (by fun_prop)
        ((by fun_prop : ContinuousAt (fun ε : ℝ => z a ^ 2 + ε ^ 2) 0).mul hq)
        (mul_ne_zero h1 h0)
  have h := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have e : majorant 0 a z = 1 / 4 - 2 / ‖z‖ := by simp [majorant, regNorm_zero]
  rw [e] at h
  exact h

/-- **The Coulomb inequality for functions vanishing on a plane.**  Let `u : (ℝ³)^N → ℂ` be of
class `C¹` with compact support and `u(x) = 0` where `x_{j,a} = 0`.  Then

`2 ∫ |u|²/|x_j| ≤ Σ_b ∫ |∂_{j,b}u|² + ¼ ∫ |u|²`. -/
theorem two_mul_integral_norm_sq_div_le {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (j : Fin N) (a : Fin 3) (h0 : ∀ x : Pos N, x j a = 0 → u x = 0) :
    2 * ∫ x, ‖u x‖ ^ 2 / ‖x j‖
      ≤ (∑ b, ∫ x, ‖partialDeriv u j b x‖ ^ 2) + 1 / 4 * ∫ x, ‖u x‖ ^ 2 := by
  have hu2 : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hc
  have i1 : Integrable fun x => ‖u x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).1 hu2
  have i2 : Integrable fun x : Pos N => ‖u x‖ ^ 2 / ‖x j‖ := by
    have h := (coulomb_le_of_contDiff u hu j hu2 (fun b =>
      (continuous_partialDeriv hu j b).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)) 0).1
    simpa only [sub_zero] using h
  -- `|u|²/x_{j,a}²` is bounded with compact support
  have i3 : Integrable fun x : Pos N => ‖u x‖ ^ 2 / x j a ^ 2 := by
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_abs_coord hu hc j a h0
    have hK : Integrable ((tsupport u).indicator fun _ : Pos N => C ^ 2) :=
      (integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet
    refine hK.mono' ((hu.continuous.norm.pow 2).measurable.div
      ((continuous_coord j a).pow 2).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : x ∈ tsupport u
    · rw [Set.indicator_of_mem hx]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      rw [← sq_abs (x j a), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      simp
  have hεpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : Filter.Tendsto
      (fun n : ℕ => ∫ x, ‖u x‖ ^ 2 * majorant (1 / ((n : ℝ) + 1)) a (x j)) Filter.atTop
      (nhds (∫ x, ‖u x‖ ^ 2 * (1 / 4 - 2 / ‖x j‖))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖u x‖ ^ 2 + 3 * (‖u x‖ ^ 2 / ‖x j‖) + ‖u x‖ ^ 2 / x j a ^ 2)
      (fun n => ((hu.continuous.norm.pow 2).mul ((continuous_majorant (hεpos n) a).comp
        (continuous_apply j))).aestronglyMeasurable) ((i1.add (i2.const_mul 3)).add i3)
      (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · exact abs_mul_majorant_le (hεpos n) a (x j) (by positivity) fun h => by simp [h0 x h]
    · by_cases hx : x j a = 0
      · simp [h0 x hx]
      · exact (tendsto_majorant hx).const_mul _
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.const_add _)
    fun n => regularised_le hu hc j a (hεpos n)
  have e : ∫ x, ‖u x‖ ^ 2 * (1 / 4 - 2 / ‖x j‖)
      = 1 / 4 * (∫ x, ‖u x‖ ^ 2) - 2 * ∫ x, ‖u x‖ ^ 2 / ‖x j‖ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [e] at h
  linarith

/-! ## Reflections -/

/-- The reflection `y_a ↦ -y_a` of `ℝ³` as a linear isometry. -/
noncomputable def reflIsom (a : Fin 3) : Isom3 :=
  (Submodule.span ℝ {(EuclideanSpace.single a (1 : ℝ) : E3)})ᗮ.reflection

theorem reflIsom_apply (a : Fin 3) (y : E3) :
    reflIsom a y = y - (2 * y a) • EuclideanSpace.single a (1 : ℝ) := by
  rw [reflIsom, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [EuclideanSpace.inner_single_left, mul_smul, two_smul]

/-- `refl a` acts on every electron by the linear isometry `reflIsom a`. -/
theorem refl_apply (a : Fin 3) (x : Pos N) (j : Fin N) : refl a x j = reflIsom a (x j) :=
  (reflIsom_apply a (x j)).symm

theorem norm_refl_apply (a : Fin 3) (x : Pos N) (j : Fin N) : ‖refl a x j‖ = ‖x j‖ := by
  rw [refl_apply, LinearIsometryEquiv.norm_map]

theorem refl_sub (a : Fin 3) (x y : Pos N) : refl a (x - y) = refl a x - refl a y := by
  funext j
  simp only [refl_apply, Pi.sub_apply, map_sub]

/-- `refl a` preserves the Lebesgue measure of `(ℝ³)^N`. -/
theorem measurePreserving_refl (a : Fin 3) :
    MeasurePreserving (refl a : Pos N → Pos N) volume volume := by
  have h := volume_preserving_pi fun _ : Fin N => (reflIsom a).measurePreserving
  have e : (refl a : Pos N → Pos N) = fun x j => reflIsom a (x j) :=
    funext fun x => funext fun j => refl_apply a x j
  rw [e]
  exact h

/-- `refl a` does not change integrals. -/
theorem integral_comp_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Fin 3)
    (F : Pos N → E) : ∫ x, F (refl a x) = ∫ x, F x := by
  let e : Pos N ≃ᵐ Pos N := MeasurableEquiv.piCongrRight fun _ => (reflIsom a).toMeasurableEquiv
  have e1 : ∀ x, e x = refl a x := fun x => funext fun j => (refl_apply a x j).symm
  have h : MeasurePreserving e volume volume := by
    rw [show (e : Pos N → Pos N) = refl a from funext e1]
    exact measurePreserving_refl a
  simpa only [e1] using h.integral_comp' F

/-- The points with `x_{j,a} = 0` for all `j` are fixed by `refl a`. -/
theorem refl_eq_self {a : Fin 3} {x : Pos N} (h : ∀ j, x j a = 0) : refl a x = x := by
  funext j
  simp [refl, h j]

/-- Mollification commutes with reflections: `ρ_n ⋆ (f ∘ refl_a) = (ρ_n ⋆ f) ∘ refl_a`.  No
integrability is needed. -/
theorem mollify_comp_refl (n : ℕ) (a : Fin 3) (f : Pos N → ℂ) :
    mollify n (fun x => f (refl a x)) = fun x => mollify n f (refl a x) := by
  funext x
  simp only [mollify]
  rw [← integral_comp_refl a fun t => (mollifier N n (refl a x - t) : ℂ) * f t]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [← refl_sub, mollifier_eq_of_norm_eq N n (norm_refl_apply a (x - t))]

/-- Mollification keeps functions that are odd in the coordinate `a`: if `f(refl_a x) = -f(x)`
for almost every `x`, then `(ρ_n ⋆ f)(refl_a x) = -(ρ_n ⋆ f)(x)` for every `x`. -/
theorem mollify_refl_of_odd (n : ℕ) {f : Pos N → ℂ} {a : Fin 3}
    (hf : ∀ᵐ x, f (refl a x) = -f x) (x : Pos N) :
    mollify n f (refl a x) = -mollify n f x := by
  have h1 := congrFun (mollify_comp_refl n a f) x
  have h2 := congrFun (mollify_smul n (-1) f) x
  have e : (fun x => f (refl a x)) =ᵐ[volume] fun x => -1 * f x := by
    filter_upwards [hf] with t ht
    rw [ht, neg_one_mul]
  rw [mollify_congr_ae n e, h2, neg_one_mul] at h1
  exact h1.symm

/-- The cutoff is even in every coordinate. -/
theorem cutoff_refl (R : ℝ) (a : Fin 3) (x : Pos N) : cutoff N R (refl a x) = cutoff N R x := by
  simp only [cutoff_eq_prod_smoothTransition, norm_refl_apply]

/-! ## One-electron functions as states -/

/-- A function `f ∈ H¹(ℝ³)` as a state of one electron, with the same component for the two values
of the spin. -/
noncomputable def toState (f : H1Fun 1) : H1State 1 :=
  H1State.mk' (fun _ => f.ψ) (fun j a _ => f.grad j a) (fun _ => f.ψ_memLp)
    (fun j a _ => f.grad_memLp j a) (fun j a _ => f.weak j a) fun π s x => by
      have h : π = 1 := Subsingleton.elim _ _
      simp [h]

/-- The energy of a one-electron state in the field of a proton at `0`, in hartree units. -/
theorem energy_atom_zero (Φ : H1State 1) :
    energy (1 / 2) 1 (Molecule.atom 0 1) Φ
      = ∑ s, (1 / 2 * (∑ a, ∫ x, ‖Φ.grad 0 a s x‖ ^ 2) - ∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x 0‖) := by
  have h : ∀ s, ∫ x, coulomb (Molecule.atom 0 1) 1 x * ‖Φ.ψ s x‖ ^ 2
      = -∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x 0‖ := fun s => by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [coulomb_atom_one, sub_zero, Nat.cast_one]
    ring
  simp only [energy, H1State.kinetic, H1State.potential, h, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum]
  ring

theorem energy_toState (f : H1Fun 1) :
    energy (1 / 2) 1 (Molecule.atom 0 1) (toState f) = 2 * sform atomPot f := by
  rw [energy_atom_zero]
  have e : ∫ x, atomPot x * ‖f.ψ x‖ ^ 2 = -∫ x, ‖f.ψ x‖ ^ 2 / ‖x 0‖ := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [atomPot]
    ring
  simp only [toState, H1State.mk'_ψ, H1State.mk'_grad, sform, e, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  norm_num
  ring

theorem normSq_toState (f : H1Fun 1) : (toState f).normSq = 2 * f.nSq := by
  simp [toState, H1State.mk'_ψ, H1State.normSq, H1Fun.nSq]

/-- The inequality for a one-electron state whose components are odd test functions. -/
theorem neg_normSq_le_energy_of_odd (ψ : Wavefn 1) (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin 1)) (s : Spin 1) (x : Pos 1),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) (a : Fin 3)
    (hodd : ∀ s x, ψ s (refl a x) = -ψ s x) :
    -(1 / 8) * (H1State.ofTestFunction ψ hψ hanti).normSq
      ≤ energy (1 / 2) 1 (Molecule.atom 0 1) (H1State.ofTestFunction ψ hψ hanti) := by
  rw [energy_atom_zero, H1State.normSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  simp only [H1State.ofTestFunction_ψ, H1State.ofTestFunction_grad]
  have h := two_mul_integral_norm_sq_div_le ((hψ s).1.of_le (by norm_cast)) (hψ s).2 0 a
    fun x hx => by
      have h1 := hodd s x
      rw [refl_eq_self fun j => by rwa [Subsingleton.elim j 0]] at h1
      exact self_eq_neg.1 h1
  linarith

end OddCoulomb

open OddCoulomb in
/-- **Node H1, the Coulomb inequality for odd functions.**  If `f ∈ H¹(ℝ³)` satisfies
`f(refl_a x) = -f(x)` for almost every `x`, where `refl_a` changes the sign of the coordinate `a`,
then `½ ‖∇f‖² - ∫ |f|²/|x| ≥ -⅛ ‖f‖²`. -/
theorem H1_OddCoulomb_holds : H1_OddCoulomb := by
  intro f a hf
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = toState f := ⟨_, rfl⟩
  have hΦψ : ∀ s, Φ.ψ s = f.ψ := fun s => by rw [hΦ, toState, H1State.mk'_ψ]
  -- the approximating test functions are odd
  choose m hm1 hm2 using Core.exists_mollify_close Φ
  have hloc : ∀ n s, LocallyIntegrable (Core.cutψ Φ n s) volume := fun n s =>
    (Core.cutψ_memLp Φ n s).locallyIntegrable one_le_two
  have hψ : ∀ n s, IsTestFunction (mollify (m n) (Core.cutψ Φ n s)) := fun n s =>
    isTestFunction_mollify _ (hloc n s) (Core.cutψ_hasCompactSupport Φ n s)
  have hanti := fun n => Core.mollify_cutψ_antisymm Φ (m n) n
  have hodd : ∀ n s x, mollify (m n) (Core.cutψ Φ n s) (refl a x)
      = -mollify (m n) (Core.cutψ Φ n s) x := fun n s x => by
    refine mollify_refl_of_odd (m n) ?_ x
    filter_upwards [hf] with y hy
    rw [Core.cutψ, Core.cutψ, hΦψ, hy, cutoff_refl, mul_neg]
  have h1 : ∀ s, Filter.Tendsto
      (fun n => eLpNorm (mollify (m n) (Core.cutψ Φ n s) - Φ.ψ s) 2 volume)
      Filter.atTop (nhds 0) := fun s =>
    Core.tendsto_mollify_diag (Core.tendsto_cutψ Φ s) fun n => hm1 n s
  have h2 : ∀ j b s, Filter.Tendsto
      (fun n => eLpNorm (partialDeriv (mollify (m n) (Core.cutψ Φ n s)) j b - Φ.grad j b s) 2
        volume) Filter.atTop (nhds 0) := fun j b s => by
    simp only [partialDeriv_mollify_of_hasWeakPartial _ (hloc _ s)
      (Core.cutψ_hasWeakPartial Φ _ j b s)]
    exact Core.tendsto_mollify_diag (Core.tendsto_cutGrad Φ j b s) fun n => hm2 n j b s
  -- pass to the limit in the inequality for odd test functions
  have hlim := le_of_tendsto_of_tendsto'
    ((Core.tendsto_normSq (Ψ := fun n => H1State.ofTestFunction _ (hψ n) (hanti n))
      h1).const_mul (-(1 / 8)))
    (Core.tendsto_energy (Ψ := fun n => H1State.ofTestFunction _ (hψ n) (hanti n)) h1 h2
      (1 / 2) 1 (Molecule.atom 0 1))
    fun n => neg_normSq_le_energy_of_odd _ (hψ n) (hanti n) a (hodd n)
  rw [hΦ, energy_toState, normSq_toState] at hlim
  linarith

end D69N
