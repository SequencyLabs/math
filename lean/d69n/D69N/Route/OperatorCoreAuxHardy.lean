/-
D69N formalization, the route to `WitnessHartree`: Hardy's inequality, the first part of node H3
of `BLUEPRINT.md` (`D69N/Route/OperatorCore.lean`).
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import D69N.Foundations.CoulombWeak
public import D69N.Foundations.Cutoff

/-!
# Hardy's inequality

`H3_hardy`: for every `u ∈ H¹(ℝ³)` the function `|u|²/|x|²` is integrable and
`∫ |u|²/|x|² ≤ 4 Σ_a ∫ |∂_a u|²`.  (The single electron lives in `ℝ³`; `x 0` is its position.)
The version for one electron of `(ℝ³)^N` and a moving centre is
`integral_norm_sq_div_norm_sq_le_of_hasWeakPartial`.

## Proof

The method is the one of `D69N/Foundations/CoulombSmooth.lean` for the Coulomb inequality, with the
regularised field of the kernel `1/r²` in place of `1/r`.  For `ε > 0` let `s(z) = |z|² + ε²` and
let `V_ε(z) = z / s(z)` be the regularised version of `z / |z|²`.  Its divergence is
`Σ_a ∂_a (z_a / s) = (|z|² + 3ε²)/s² ≥ 1/s`, and `|V_ε|² = |z|²/s² ≤ 1/s`.  Integration by parts
against `V_ε` (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) gives, for smooth `u` with `u`
and `∇u` in `L²`, writing `A = ∫ |u|²/s` and `B = Σ_a ∫ |∂_a u|²`:

* `A ≤ J := ∫ |u|² Σ_a ∂_a (V_ε)_a` (divergence bound), and
* `t J ≤ t² A + B` for every real `t` (integration by parts and the pointwise Young inequality).

At `t = 1/2` these give `A ≤ 4 B`, uniformly in `ε`.  Fatou's lemma (`ε ↓ 0`) upgrades this to the
kernel `1/|z|²`, and the mollification argument of `CoulombWeak` to functions whose derivatives are
weak (`H1Fun`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace Hardy

/-! ## The regularised field of the kernel `1/r²` on `ℝ³` -/

/-- The regularised denominator `s(z) = |z|² + ε²`. -/
noncomputable def sq (ε : ℝ) (z : E3) : ℝ := ‖z‖ ^ 2 + ε ^ 2

/-- The `a`-th component `z_a / (|z|² + ε²)` of the regularised field `z / |z|²`. -/
noncomputable def field (ε : ℝ) (a : Fin 3) (z : E3) : ℝ := z a / sq ε z

/-- The derivative `∂_a (z_a / (|z|² + ε²)) = 1/(|z|² + ε²) − 2 z_a² / (|z|² + ε²)²`. -/
noncomputable def fieldDeriv (ε : ℝ) (a : Fin 3) (z : E3) : ℝ :=
  (sq ε z)⁻¹ - 2 * z a ^ 2 / sq ε z ^ 2

theorem sq_pos {ε : ℝ} (hε : 0 < ε) (z : E3) : 0 < sq ε z := by
  have : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have : 0 < ε ^ 2 := by positivity
  simp only [sq]; positivity

theorem norm_sq_le_sq (ε : ℝ) (z : E3) : ‖z‖ ^ 2 ≤ sq ε z := by
  have : 0 ≤ ε ^ 2 := sq_nonneg _
  simp only [sq]; linarith

/-- `Σ_a z_a² = |z|²` on `ℝ³`. -/
theorem sum_sq_coord (z : E3) : ∑ a : Fin 3, z a ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem sq_coord_le (z : E3) (a : Fin 3) : z a ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sum_sq_coord]
  exact Finset.single_le_sum (f := fun a => z a ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)

theorem continuous_sq (ε : ℝ) : Continuous (sq ε) :=
  (continuous_norm.pow 2).add continuous_const

theorem continuous_field {ε : ℝ} (hε : 0 < ε) (a : Fin 3) : Continuous (field ε a) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).continuous).div (continuous_sq ε)
    fun z => (sq_pos hε z).ne'

theorem continuous_fieldDeriv {ε : ℝ} (hε : 0 < ε) (a : Fin 3) : Continuous (fieldDeriv ε a) :=
  ((continuous_sq ε).inv₀ fun z => (sq_pos hε z).ne').sub
    ((continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).continuous).pow 2)).div
      ((continuous_sq ε).pow 2) fun z => (pow_pos (sq_pos hε z) 2).ne')

/-- The regularised field has length at most `1/√s`: `Σ_a (z_a/s)² = |z|²/s² ≤ 1/s`. -/
theorem sum_sq_field_le {ε : ℝ} (hε : 0 < ε) (z : E3) :
    ∑ a : Fin 3, field ε a z ^ 2 ≤ (sq ε z)⁻¹ := by
  have hs := sq_pos hε z
  have h : ∑ a : Fin 3, field ε a z ^ 2 = ‖z‖ ^ 2 / sq ε z ^ 2 := by
    simp only [field, div_pow, ← Finset.sum_div, sum_sq_coord]
  rw [h, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hs]
  have := norm_sq_le_sq ε z
  nlinarith [sq_pos hε z]

/-- The divergence of the regularised field is at least `1/s`:
`Σ_a ∂_a (z_a/s) = (|z|² + 3ε²)/s² ≥ 1/s`. -/
theorem inv_sq_le_sum_fieldDeriv {ε : ℝ} (hε : 0 < ε) (z : E3) :
    (sq ε z)⁻¹ ≤ ∑ a : Fin 3, fieldDeriv ε a z := by
  have hs := sq_pos hε z
  have hsval : sq ε z = ‖z‖ ^ 2 + ε ^ 2 := rfl
  have e : ∑ a : Fin 3, fieldDeriv ε a z = 3 * (sq ε z)⁻¹ - 2 * ‖z‖ ^ 2 / sq ε z ^ 2 := by
    simp only [fieldDeriv, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, sum_sq_coord,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hdiff : (∑ a : Fin 3, fieldDeriv ε a z) - (sq ε z)⁻¹ = 2 * ε ^ 2 / sq ε z ^ 2 := by
    rw [e, hsval]; field_simp; ring
  have hnn : 0 ≤ 2 * ε ^ 2 / sq ε z ^ 2 := by positivity
  linarith [hdiff]

theorem abs_coord_le (z : E3) (a : Fin 3) : |z a| ≤ ‖z‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt (sq_coord_le z a)

theorem abs_field_le {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) : |field ε a z| ≤ ε⁻¹ := by
  have hs := sq_pos hε z
  rw [field, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have key : ε * ‖z‖ ≤ sq ε z := by
    simp only [sq]; nlinarith [sq_nonneg (‖z‖ - ε), norm_nonneg z, hε.le]
  have h2 : ‖z‖ ≤ ε⁻¹ * sq ε z := by
    rw [← inv_mul_cancel_left₀ hε.ne' ‖z‖]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  exact (abs_coord_le z a).trans h2

/-- `∂_a (z_a/s) = (s − 2 z_a²)/s²` as a single fraction. -/
theorem fieldDeriv_eq (ε : ℝ) (a : Fin 3) (z : E3) :
    fieldDeriv ε a z = (sq ε z - 2 * z a ^ 2) / sq ε z ^ 2 := by
  simp only [fieldDeriv]
  by_cases hz : sq ε z = 0
  · simp only [hz, inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero, zero_sub]
  · field_simp

theorem abs_fieldDeriv_le {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    |fieldDeriv ε a z| ≤ (ε ^ 2)⁻¹ := by
  have hs := sq_pos hε z
  have hsval : sq ε z = ‖z‖ ^ 2 + ε ^ 2 := rfl
  rw [fieldDeriv_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < sq ε z ^ 2),
    div_le_iff₀ (by positivity)]
  have hb : |sq ε z - 2 * z a ^ 2| ≤ sq ε z := by
    rw [abs_le]
    constructor <;> nlinarith [sq_coord_le z a, norm_sq_le_sq ε z, sq_pos hε z]
  have hle : sq ε z ≤ (ε ^ 2)⁻¹ * sq ε z ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_pos hε z, sq_nonneg ‖z‖]
  linarith

/-! ## Differentiability of the regularised field -/

/-- The regularised field is differentiable, and its derivative in its own coordinate direction
is `fieldDeriv`. -/
theorem hasFDerivAt_field {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (field ε a) D z ∧
      D (EuclideanSpace.single a 1) = fieldDeriv ε a z := by
  have hs : (0 : ℝ) < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : HasFDerivAt (fun w : E3 => ‖w‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const _
  have h3 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt z h1
  have h4 : HasFDerivAt (fun w : E3 => w a) (EuclideanSpace.proj (𝕜 := ℝ) a) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).hasFDerivAt
  refine ⟨_, h4.mul h3, ?_⟩
  simp only [neg_smul, smul_neg, add_apply, neg_apply, smul_apply,
    coe_innerSL_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, PiLp.proj_apply, PiLp.single_eq_same, mul_one, fieldDeriv, sq]
  field_simp
  ring

theorem differentiable_field {ε : ℝ} (hε : 0 < ε) (a : Fin 3) : Differentiable ℝ (field ε a) :=
  fun z => by obtain ⟨D, hD, -⟩ := hasFDerivAt_field hε a z; exact hD.differentiableAt

theorem fderiv_field_single {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (z : E3) :
    fderiv ℝ (field ε a) z (EuclideanSpace.single a 1) = fieldDeriv ε a z := by
  obtain ⟨D, hD, h⟩ := hasFDerivAt_field hε a z
  rw [hD.fderiv, h]

/-- Chain rule: if `∂_{j,a} r = e_a` at `x`, then `∂_{j,a} (r_a/(|r|²+ε²)) = fieldDeriv` at `x`. -/
theorem fderiv_field_comp_single {N : ℕ} {r : Pos N → E3} (hr : Differentiable ℝ r) {j : Fin N}
    {a : Fin 3} {ε : ℝ} (hε : 0 < ε) {x : Pos N}
    (hrv : fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      = EuclideanSpace.single a 1) :
    fderiv ℝ (fun x => field ε a (r x)) x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      = fieldDeriv ε a (r x) := by
  have h := fderiv_comp x (differentiable_field hε a (r x)) (hr x)
  have e : (fun x => field ε a (r x)) = field ε a ∘ r := rfl
  rw [e, h, ContinuousLinearMap.comp_apply, hrv, fderiv_field_single hε]

/-! ## Integration by parts against the regularised field -/

open CoulombSmooth in
/-- `2 Re(ū ∂_{j,a} u) g` is integrable for `u, ∂_{j,a} u ∈ L²` and `g` continuous bounded. -/
theorem integrable_inner_mul_bdd {N : ℕ} {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N)
    (a : Fin 3) (hu2 : MemLp u 2 volume) (hdu : MemLp (partialDeriv u j a) 2 volume)
    {g : Pos N → ℝ} (hg : Continuous g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => 2 * inner ℝ (u x) (partialDeriv u j a x) * g x) := by
  have h : Integrable (fun x => 2 * C * (‖u x‖ * ‖partialDeriv u j a x‖)) := by
    have h0 := (hu2.integrable_mul hdu).norm.const_mul (2 * C)
    simpa only [Pi.mul_apply, norm_mul] using h0
  refine h.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((continuous_const.mul
      (hu.continuous.inner (CoulombSmooth.continuous_partialDeriv hu j a))).mul
      hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have h1 := abs_real_inner_le_norm (u x) (partialDeriv u j a x)
    have h2 := hgC x
    have hkey : |inner ℝ (u x) (partialDeriv u j a x)| * |g x|
        ≤ (‖u x‖ * ‖partialDeriv u j a x‖) * C :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    nlinarith [hkey]

open CoulombSmooth in
/-- Integration by parts in the direction `(j, a)` against the regularised field at `r(x)`:
`∫ |u|² fieldDeriv = − ∫ 2 Re(ū ∂_{j,a} u) field`. -/
theorem integral_norm_sq_mul_fieldDeriv {N : ℕ} {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N)
    (a : Fin 3) (hu2 : MemLp u 2 volume) (hdu : MemLp (partialDeriv u j a) 2 volume)
    {r : Pos N → E3} (hr : Differentiable ℝ r)
    (hrv : ∀ x : Pos N, fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      = EuclideanSpace.single a 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ‖u x‖ ^ 2 * fieldDeriv ε a (r x)
      = -∫ x, 2 * inner ℝ (u x) (partialDeriv u j a x) * field ε a (r x) := by
  have hgc : Continuous fun x => field ε a (r x) := (continuous_field hε a).comp hr.continuous
  have hg'c : Continuous fun x => fieldDeriv ε a (r x) :=
    (continuous_fieldDeriv hε a).comp hr.continuous
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Pos N)))
    (f := fun x => ‖u x‖ ^ 2) (g := fun x => field ε a (r x))
    (v := Pi.single j (EuclideanSpace.single a (1 : ℝ))) ?_ ?_ ?_ ?_ ?_
  · simpa only [fderiv_norm_sq_single hu, fderiv_field_comp_single hr hε (hrv _)] using key
  · simp only [fderiv_norm_sq_single hu]
    exact integrable_inner_mul_bdd hu j a hu2 hdu hgc fun x => abs_field_le hε a _
  · simp only [fderiv_field_comp_single hr hε (hrv _)]
    exact integrable_norm_sq_mul_of_bdd hu2 hg'c fun x => abs_fieldDeriv_le hε a _
  · exact integrable_norm_sq_mul_of_bdd hu2 hgc fun x => abs_field_le hε a _
  · intro x _
    exact ((hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq).differentiableAt
  · intro x _
    exact ((differentiable_field hε a).comp hr) x

end Hardy

open Hardy CoulombSmooth

/-! ## The smooth regularised Hardy inequality -/

/-- **Regularised Hardy inequality.**  For `u : (ℝ³)^N → ℂ` of class `C¹` with `u` and `∂_{j,a} u`
in `L²`, and `r` differentiable with `∂_{j,a} r = e_a`, the function `|u|²/(|r|²+ε²)` is integrable
and `∫ |u|²/(|r|²+ε²) ≤ 4 Σ_a ∫ |∂_{j,a} u|²`, uniformly in `ε > 0`. -/
theorem integral_norm_sq_div_sq_le {N : ℕ} {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N)
    (hu2 : MemLp u 2 volume) (hdu : ∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume)
    {r : Pos N → E3} (hr : Differentiable ℝ r)
    (hrv : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => ‖u x‖ ^ 2 / sq ε (r x)) ∧
      ∫ x, ‖u x‖ ^ 2 / sq ε (r x) ≤ 4 * ∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2 := by
  have hdui : ∀ a, Integrable (fun x => ‖partialDeriv u j a x‖ ^ 2) := fun a =>
    (memLp_two_iff_integrable_sq_norm (hdu a).aestronglyMeasurable).1 (hdu a)
  have hqc : Continuous fun x => (sq ε (r x))⁻¹ :=
    ((continuous_sq ε).comp hr.continuous).inv₀ fun x => (sq_pos hε _).ne'
  have hfieldc : ∀ a, Continuous fun x => field ε a (r x) := fun a =>
    (continuous_field hε a).comp hr.continuous
  have hderivc : ∀ a, Continuous fun x => fieldDeriv ε a (r x) := fun a =>
    (continuous_fieldDeriv hε a).comp hr.continuous
  have hI0 : Integrable (fun x => ‖u x‖ ^ 2 / sq ε (r x)) := by
    have hbd : ∀ x : Pos N, |(sq ε (r x))⁻¹| ≤ (ε ^ 2)⁻¹ := fun x => by
      rw [abs_of_nonneg (inv_nonneg.2 (sq_pos hε _).le)]
      refine inv_anti₀ (by positivity) ?_
      have he : sq ε (r x) = ‖r x‖ ^ 2 + ε ^ 2 := rfl
      rw [he]; nlinarith [sq_nonneg ‖r x‖]
    have h := integrable_norm_sq_mul_of_bdd hu2 hqc hbd
    simpa only [div_eq_mul_inv] using h
  have hIderiv : ∀ a, Integrable (fun x => ‖u x‖ ^ 2 * fieldDeriv ε a (r x)) := fun a =>
    integrable_norm_sq_mul_of_bdd hu2 (hderivc a) fun x => abs_fieldDeriv_le hε a _
  have hIinner : ∀ a, Integrable
      (fun x => 2 * inner ℝ (u x) (partialDeriv u j a x) * field ε a (r x)) := fun a =>
    integrable_inner_mul_bdd hu j a hu2 (hdu a) (hfieldc a) fun x => abs_field_le hε a _
  refine ⟨hI0, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ, J = ∫ x, ‖u x‖ ^ 2 * ∑ a : Fin 3, fieldDeriv ε a (r x) := ⟨_, rfl⟩
  have hJint : Integrable (fun x => ‖u x‖ ^ 2 * ∑ a : Fin 3, fieldDeriv ε a (r x)) := by
    simp only [Finset.mul_sum]; exact integrable_finsetSum _ fun a _ => hIderiv a
  -- the divergence bound `A ≤ J`
  have hAJ : (∫ x, ‖u x‖ ^ 2 / sq ε (r x)) ≤ J := by
    rw [hJdef]
    refine integral_mono hI0 hJint fun x => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_sq_le_sum_fieldDeriv hε (r x)) (by positivity)
  -- integration by parts `J = -∫ Σ 2 Re(ū ∂u) field`
  have hJ1 : J = ∫ x, -∑ a : Fin 3, 2 * inner ℝ (u x) (partialDeriv u j a x) * field ε a (r x) := by
    rw [hJdef]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => hIderiv a, integral_neg,
      integral_finsetSum _ fun a _ => hIinner a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ =>
      integral_norm_sq_mul_fieldDeriv hu j a hu2 (hdu a) hr (fun x => hrv x a) hε
  -- the quadratic bound `t J ≤ t² A + B`
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, ‖u x‖ ^ 2 / sq ε (r x)) * (t * t) + -J * t + B := by
    intro t
    have hint1 : Integrable (fun x => -(t * ∑ a : Fin 3,
        2 * inner ℝ (u x) (partialDeriv u j a x) * field ε a (r x))) :=
      ((integrable_finsetSum _ fun a _ => hIinner a).const_mul t).neg
    have hint2 : Integrable (fun x =>
        t ^ 2 * (‖u x‖ ^ 2 / sq ε (r x)) + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2) :=
      (hI0.const_mul _).add (integrable_finsetSum _ fun a _ => hdui a)
    have h1 : t * J = ∫ x, -(t * ∑ a : Fin 3,
        2 * inner ℝ (u x) (partialDeriv u j a x) * field ε a (r x)) := by
      rw [hJ1, integral_neg, integral_neg, integral_const_mul]; ring
    have h2 : t ^ 2 * (∫ x, ‖u x‖ ^ 2 / sq ε (r x)) + B
        = ∫ x, (t ^ 2 * (‖u x‖ ^ 2 / sq ε (r x)) + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2) := by
      rw [integral_add (hI0.const_mul _) (integrable_finsetSum _ fun a _ => hdui a),
        integral_const_mul, integral_finsetSum _ fun a _ => hdui a, hB]
    have h3 : t * J ≤ t ^ 2 * (∫ x, ‖u x‖ ^ 2 / sq ε (r x)) + B := by
      rw [h1, h2]
      refine integral_mono hint1 hint2 fun x => ?_
      have hs := sum_sq_field_le hε (r x)
      have h0 : 0 ≤ t ^ 2 * ‖u x‖ ^ 2 := by positivity
      calc -(t * ∑ a : Fin 3, 2 * inner ℝ (u x) (partialDeriv u j a x) * field ε a (r x))
          = ∑ a : Fin 3,
              -(t * (2 * inner ℝ (u x) (partialDeriv u j a x) * field ε a (r x))) := by
            rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ a : Fin 3, (t ^ 2 * ‖u x‖ ^ 2 * field ε a (r x) ^ 2
              + ‖partialDeriv u j a x‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => neg_two_mul_inner_mul_le t _ _ _
        _ = t ^ 2 * ‖u x‖ ^ 2 * (∑ a : Fin 3, field ε a (r x) ^ 2)
              + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ t ^ 2 * (‖u x‖ ^ 2 / sq ε (r x)) + ∑ a : Fin 3, ‖partialDeriv u j a x‖ ^ 2 := by
            have hle : t ^ 2 * ‖u x‖ ^ 2 * (∑ a : Fin 3, field ε a (r x) ^ 2)
                ≤ t ^ 2 * (‖u x‖ ^ 2 / sq ε (r x)) := by
              rw [div_eq_mul_inv, ← mul_assoc]
              exact mul_le_mul_of_nonneg_left hs h0
            linarith
    nlinarith [h3]
  have h12 := hquad (1 / 2)
  rw [← hB]
  nlinarith [hAJ, h12]

/-- **Hardy's inequality for smooth functions.**  For `u : (ℝ³)^N → ℂ` of class `C¹` with `u` and
`∂_{j,a} u` in `L²`, and `r` differentiable with `∂_{j,a} r = e_a`, the function `|u|²/|r|²` is
integrable and `∫ |u|²/|r|² ≤ 4 Σ_a ∫ |∂_{j,a} u|²`. -/
theorem integral_norm_sq_div_norm_sq_le {N : ℕ} {u : Pos N → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin N)
    (hu2 : MemLp u 2 volume) (hdu : ∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume)
    {r : Pos N → E3} (hr : Differentiable ℝ r)
    (hrv : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    Integrable (fun x => ‖u x‖ ^ 2 / ‖r x‖ ^ 2) ∧
      ∫ x, ‖u x‖ ^ 2 / ‖r x‖ ^ 2 ≤ 4 * ∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2 := by
  have hεpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hreg := fun n : ℕ => integral_norm_sq_div_sq_le hu j hu2 hdu hr hrv (hεpos n)
  refine integrable_and_integral_le_of_ae_tendsto
    (F := fun n x => ‖u x‖ ^ 2 / sq (1 / ((n : ℝ) + 1)) (r x))
    (fun n => (hreg n).1)
    (fun n => ae_of_all _ fun x => div_nonneg (by positivity) (sq_pos (hεpos n) _).le)
    (fun n => (hreg n).2)
    ((hu.continuous.norm.pow 2).measurable.div
      (hr.continuous.norm.pow 2).measurable).aestronglyMeasurable
    (ae_of_all _ fun x => by positivity)
    (ae_of_all _ fun x => ?_)
  by_cases hx : r x = 0
  · left; simp [hx]
  · refine Or.inr ?_
    have hz2 : ‖r x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
    have hcont : ContinuousAt (fun ε : ℝ => ‖u x‖ ^ 2 / sq ε (r x)) 0 := by
      refine continuousAt_const.div ?_ ?_
      · have hc : Continuous (fun ε : ℝ => sq ε (r x)) := by unfold Hardy.sq; fun_prop
        exact hc.continuousAt
      · have he : sq (0 : ℝ) (r x) = ‖r x‖ ^ 2 := by simp [Hardy.sq]
        rw [he]; exact hz2
    have h := hcont.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have he : sq (0 : ℝ) (r x) = ‖r x‖ ^ 2 := by simp [Hardy.sq]
    simpa only [Function.comp_def, he] using h

/-- **Hardy's inequality.**  For a function `ψ : (ℝ³)^N → ℂ` in `L²` with weak partial derivatives
`∂_{j,a}ψ = grad a` in `L²`, and `r` differentiable with `∂_{j,a} r = e_a`, the function `|ψ|²/|r|²`
is integrable and `∫ |ψ|²/|r|² ≤ 4 Σ_a ∫ |grad a|²`. -/
theorem integral_norm_sq_div_norm_sq_le_of_hasWeakPartial {N : ℕ} (ψ : Pos N → ℂ)
    (grad : Fin 3 → Pos N → ℂ) (j : Fin N) (hψ : MemLp ψ 2 volume)
    (hg : ∀ a, MemLp (grad a) 2 volume) (hw : ∀ a, HasWeakPartial ψ (grad a) j a)
    {r : Pos N → E3} (hr : Differentiable ℝ r)
    (hrv : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    Integrable (fun x => ‖ψ x‖ ^ 2 / ‖r x‖ ^ 2) ∧
      ∫ x, ‖ψ x‖ ^ 2 / ‖r x‖ ^ 2 ≤ 4 * ∑ a : Fin 3, ∫ x, ‖grad a x‖ ^ 2 := by
  have hloc : LocallyIntegrable ψ volume := hψ.locallyIntegrable one_le_two
  have hpd : ∀ (n : ℕ) (a : Fin 3), partialDeriv (mollify n ψ) j a = mollify n (grad a) :=
    fun n a => partialDeriv_mollify n hloc ((hg a).locallyIntegrable one_le_two) (hw a)
  have hreg := fun n : ℕ => integral_norm_sq_div_norm_sq_le
    (u := mollify n ψ) ((mollify_contDiff n hloc).of_le (by simp)) j (mollify_memLp n hψ)
    (fun a => by rw [hpd n a]; exact mollify_memLp n (hg a)) hr hrv
  obtain ⟨φ, -, hφ⟩ := exists_subseq_ae_tendsto_mollify hψ
  refine integrable_and_integral_le_of_ae_tendsto
    (F := fun n x => ‖mollify (φ n) ψ x‖ ^ 2 / ‖r x‖ ^ 2) (fun n => (hreg (φ n)).1)
    (fun n => ae_of_all _ fun x => div_nonneg (by positivity) (by positivity))
    (fun n => (hreg (φ n)).2.trans ?_)
    ((hψ.aestronglyMeasurable.norm.pow 2).div₀
      (hr.continuous.norm.pow 2).aestronglyMeasurable)
    (ae_of_all _ fun x => by positivity) ?_
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
    rw [hpd (φ n) a]
    exact integral_norm_mollify_sq_le (φ n) (hg a)
  · filter_upwards [hφ] with x hx
    by_cases hx0 : r x = 0
    · left; simp [hx0]
    · exact Or.inr ((hx.norm.pow 2).div_const (‖r x‖ ^ 2))

/-- `fderiv (x ↦ x 0) x` applied to `e_a` in electron `0` is `e_a`. -/
theorem fderiv_apply_zero_single (x : Pos 1) (a : Fin 3) :
    fderiv ℝ (fun x : Pos 1 => x 0) x (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))
      = EuclideanSpace.single a 1 := by
  rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same]

/-! ## Hardy's inequality on `H¹(ℝ³)` -/

/-- **Hardy's inequality on `H¹(ℝ³)`** (the first conjunct of `H3_OperatorCore`).  For every
`u ∈ H¹((ℝ³))` the function `|u|²/|x|²` is integrable and `∫ |u|²/|x|² ≤ 4 Σ_a ∫ |∂_a u|²`. -/
theorem H3_hardy : ∀ u : H1Fun 1, Integrable (fun x => ‖u.ψ x‖ ^ 2 / ‖x 0‖ ^ 2) ∧
    ∫ x, ‖u.ψ x‖ ^ 2 / ‖x 0‖ ^ 2 ≤ 4 * ∑ a, ∫ x, ‖u.grad 0 a x‖ ^ 2 := fun u =>
  integral_norm_sq_div_norm_sq_le_of_hasWeakPartial u.ψ (fun a => u.grad 0 a) 0
    u.ψ_memLp (fun a => u.grad_memLp 0 a) (fun a => u.weak 0 a)
    (differentiable_apply 0) fderiv_apply_zero_single

end D69N
