/-
D69N formalization, the route to `WitnessHartree`: node H2 of `BLUEPRINT.md`, a Bochner identity
for the one-electron operator.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.BochnerAux
public import D69N.Route.Statements
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Node H2: a Bochner identity

For a test function `u ∈ C_c^∞(ℝ³)` let `F = ∇u + x̂ u` (`x̂ = x/|x|`), a field in `H¹`.  Then

`½ ‖(2h + 1) u‖² = ½ ‖∇F‖² + ½ ‖F‖² − ∫ |x̂·F|²/|x|`,   `‖F‖² = 2 Re ⟨u, (h + ½) u⟩`,

where `h = −½Δ − 1/|x|`.  This is `H2_Bochner`, proved in `H2_Bochner_holds`.

## Method

The two identities hold with `x_a/√(|x|² + ε²)` in place of `x̂_a` (`D69N/Route/BochnerAux.lean`).
As `ε → 0` this field tends to `x̂` and its gradient to the Hessian of `|x|`,
`δ_{ab}/|x| − x_a x_b/|x|³`; they are bounded by `1` and `2/|x|`.  Hence all integrands are bounded
by a constant times `w² (1 + 1/|x|)²`, where `w` is continuous with compact support, and dominated
convergence applies.  The predicate `Dom` keeps track of convergence and bound together.  At `ε = 0`
the trace of the Hessian is `2/|x|` and `|x̂| = 1`, which gives the stated integrands.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

namespace Bochner

open CoulombSmooth

/-! ## Pointwise limits of the regularised field and its gradient -/

/-- Pointwise limit of the regularised unit field as `ε = 1/(n+1) → 0`. -/
theorem tendsto_regField {a : Fin 3} {z : E3} (hz : z ≠ 0) :
    Filter.Tendsto (fun n : ℕ => regField (1 / ((n : ℝ) + 1)) a z) Filter.atTop
      (nhds (z a / ‖z‖)) := tendsto_div_regNorm hz (z a)

/-- Pointwise limit of the full first-order derivative of the regularised unit field. -/
theorem tendsto_regFieldDeriv2 {a b : Fin 3} {z : E3} (hz : z ≠ 0) :
    Filter.Tendsto (fun n : ℕ => regFieldDeriv2 (1 / ((n : ℝ) + 1)) a b z) Filter.atTop
      (nhds ((if a = b then (1 : ℝ) else 0) / ‖z‖ - z a * z b / ‖z‖ ^ 3)) := by
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hc : ContinuousAt (fun ε : ℝ => regFieldDeriv2 ε a b z) 0 := by
    have hq : ContinuousAt (fun ε : ℝ => regNorm ε z) 0 := by unfold regNorm; fun_prop
    have h0 : regNorm 0 z ≠ 0 := by rwa [regNorm_zero]
    unfold regFieldDeriv2
    exact (continuousAt_const.div hq h0).sub
      (continuousAt_const.div (hq.pow 3) (pow_ne_zero 3 h0))
  have h := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have e : regFieldDeriv2 0 a b z = (if a = b then (1 : ℝ) else 0) / ‖z‖ - z a * z b / ‖z‖ ^ 3 := by
    simp [regFieldDeriv2, regNorm_zero]
  rw [e] at h
  exact h

/-! ## Local integrability of `g / |x₀|ᵖ` for test weights -/

/-- For `g` continuous with compact support and `p ≤ 2`, the function `g / |x₀|ᵖ` is integrable on
`Pos 1`: in `ℝ³` the singularity `|z|^{-p}` at the origin is integrable for `p < 3`. -/
theorem integrable_div_norm_pow {g : Pos 1 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {p : ℕ} (hp : p ≤ 2) : Integrable (fun x : Pos 1 => g x / ‖x 0‖ ^ p) := by
  have hfin3 : Module.finrank ℝ (Pos 1) = 3 := by rw [Module.finrank_pi_fintype ℝ]; simp
  have hα : (p : ℝ) < Module.finrank ℝ (Pos 1) := by rw [hfin3]; exact_mod_cast (by omega : p < 3)
  have hdim : 1 ≤ Module.finrank ℝ (Pos 1) := by rw [hfin3]; norm_num
  have hnx : ∀ x : Pos 1, ‖x‖ = ‖x 0‖ := fun x =>
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => by fin_cases i; rfl))
      (norm_le_pi_norm x 0)
  have hw : LocallyIntegrable (fun x : Pos 1 => 1 / ‖x 0‖ ^ p) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) hdim hα (Filter.Eventually.of_forall
      fun x => ?_) (((measurable_const.div
      (((continuous_apply 0).norm.measurable).pow_const p)).aestronglyMeasurable))
    refine le_of_eq ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, hnx,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, one_div]
  have h := hw.integrable_smul_left_of_hasCompactSupport hg hgc
  simpa only [smul_eq_mul, mul_one_div] using h

/-! ## The unit field and its weak gradient -/

/-- The `a`-th component `x_a/|x|` of the unit field `x̂` (one electron). -/
noncomputable def uhat (a : Fin 3) (x : Pos 1) : ℂ := ((x 0 a / ‖x 0‖ : ℝ) : ℂ)

/-- The weak partial `∂_b x̂_a = δ_{ab}/|x| − x_a x_b/|x|³`, the Hessian of `|x|`. -/
noncomputable def hatGrad (a b : Fin 3) (x : Pos 1) : ℂ :=
  (((if a = b then (1 : ℝ) else 0) / ‖x 0‖ - x 0 a * x 0 b / ‖x 0‖ ^ 3 : ℝ) : ℂ)

/-! ## Dominated convergence off the nucleus -/

/-- `f_n → g` off the nucleus, and `|f_n| ≤ M B` there with a constant `M`. -/
structure Dom (B : Pos 1 → ℝ) (f : ℕ → Pos 1 → ℂ) (g : Pos 1 → ℂ) : Prop where
  /-- All `f_n` are measurable. -/
  meas : ∀ n, AEStronglyMeasurable (f n) volume
  /-- The common bound. -/
  bound : ∃ M, ∀ n x, x 0 ≠ 0 → ‖f n x‖ ≤ M * B x
  /-- Convergence at every point outside the nucleus. -/
  lim : ∀ x, x 0 ≠ 0 → Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))

namespace Dom

variable {A B : Pos 1 → ℝ} {f f' : ℕ → Pos 1 → ℂ} {g g' : Pos 1 → ℂ}

theorem add (h : Dom B f g) (h' : Dom B f' g') :
    Dom B (fun n x => f n x + f' n x) fun x => g x + g' x := by
  obtain ⟨M, hM⟩ := h.bound
  obtain ⟨M', hM'⟩ := h'.bound
  refine ⟨fun n => (h.meas n).add (h'.meas n), ⟨M + M', fun n x hx => ?_⟩,
    fun x hx => (h.lim x hx).add (h'.lim x hx)⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hM n x hx) (hM' n x hx))

theorem neg (h : Dom B f g) : Dom B (fun n x => -f n x) fun x => -g x := by
  obtain ⟨M, hM⟩ := h.bound
  exact ⟨fun n => (h.meas n).neg, ⟨M, fun n x hx => by rw [norm_neg]; exact hM n x hx⟩,
    fun x hx => (h.lim x hx).neg⟩

theorem sub (h : Dom B f g) (h' : Dom B f' g') :
    Dom B (fun n x => f n x - f' n x) fun x => g x - g' x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem conjugate (h : Dom B f g) : Dom B (fun n x => conj (f n x)) fun x => conj (g x) := by
  obtain ⟨M, hM⟩ := h.bound
  exact ⟨fun n => Complex.continuous_conj.comp_aestronglyMeasurable (h.meas n),
    ⟨M, fun n x hx => by rw [RCLike.norm_conj]; exact hM n x hx⟩,
    fun x hx => (Complex.continuous_conj.tendsto _).comp (h.lim x hx)⟩

theorem mul (h : Dom A f g) (h' : Dom B f' g') :
    Dom (fun x => A x * B x) (fun n x => f n x * f' n x) fun x => g x * g' x := by
  obtain ⟨M, hM⟩ := h.bound
  obtain ⟨M', hM'⟩ := h'.bound
  refine ⟨fun n => (h.meas n).mul (h'.meas n), ⟨M * M', fun n x hx => ?_⟩,
    fun x hx => (h.lim x hx).mul (h'.lim x hx)⟩
  rw [norm_mul, mul_mul_mul_comm]
  exact mul_le_mul (hM n x hx) (hM' n x hx) (norm_nonneg _) ((norm_nonneg _).trans (hM n x hx))

theorem sum {f : Fin 3 → ℕ → Pos 1 → ℂ} {g : Fin 3 → Pos 1 → ℂ} (h : ∀ a, Dom B (f a) (g a)) :
    Dom B (fun n x => ∑ a, f a n x) fun x => ∑ a, g a x := by
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

theorem mono (h : Dom A f g) (hA : ∀ x, 0 ≤ A x) (hAB : ∀ x, x 0 ≠ 0 → A x ≤ B x) :
    Dom B f g := by
  obtain ⟨M, hM⟩ := h.bound
  refine ⟨h.meas, ⟨|M|, fun n x hx => (hM n x hx).trans ?_⟩, h.lim⟩
  exact mul_le_mul (le_abs_self M) (hAB x hx) (hA x) (abs_nonneg M)

theorem const_two : Dom (fun _ => 1) (fun _ _ => 2) fun _ => 2 :=
  ⟨fun _ => aestronglyMeasurable_const, ⟨2, fun _ _ _ => by norm_num⟩,
    fun _ _ => tendsto_const_nhds⟩

theorem of_continuous {f : Pos 1 → ℂ} (hf : Continuous f) (M : ℝ) (hB : ∀ x, ‖f x‖ ≤ M * B x) :
    Dom B (fun _ => f) f :=
  ⟨fun _ => hf.aestronglyMeasurable, ⟨M, fun _ x _ => hB x⟩, fun _ _ => tendsto_const_nhds⟩

theorem ae_ne : ∀ᵐ x : Pos 1, x 0 ≠ 0 := compl_mem_ae_iff.2 (volume_electron_at 1 0 0)

theorem meas_lim (h : Dom B f g) : AEStronglyMeasurable g volume :=
  aestronglyMeasurable_of_tendsto_ae Filter.atTop h.meas (by
    filter_upwards [ae_ne] with x hx using h.lim x hx)

theorem integrable (h : Dom B f g) (hB : Integrable B) : Integrable g := by
  obtain ⟨M, hM⟩ := h.bound
  refine (hB.const_mul M).mono' h.meas_lim ?_
  filter_upwards [ae_ne] with x hx
  exact le_of_tendsto (h.lim x hx).norm (Filter.Eventually.of_forall fun n => hM n x hx)

theorem tendsto_integral (h : Dom B f g) (hB : Integrable B) :
    Filter.Tendsto (fun n => ∫ x, f n x) Filter.atTop (nhds (∫ x, g x)) := by
  obtain ⟨M, hM⟩ := h.bound
  refine tendsto_integral_of_dominated_convergence (fun x => M * B x) h.meas (hB.const_mul M)
    (fun n => ?_) ?_
  · filter_upwards [ae_ne] with x hx using hM n x hx
  · filter_upwards [ae_ne] with x hx using h.lim x hx

theorem null (h : Dom B f g) (hB : Integrable B) (hf : ∀ n, Null (f n)) : Null g :=
  ⟨h.integrable hB, tendsto_nhds_unique (h.tendsto_integral hB) (by
    simp only [(hf _).2]; exact tendsto_const_nhds)⟩

/-- The limit is square integrable if the bound is. -/
theorem memLp (h : Dom B f g) (hB : Integrable fun x => B x * B x) : MemLp g 2 volume :=
  (memLp_two_iff_integrable_sq_norm h.meas_lim).2 <| by
    refine ((h.conjugate.mul h).integrable hB).norm.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [norm_mul, RCLike.norm_conj, sq]

end Dom

/-! ### The bounds for the field and its gradient -/

/-- The weight `w (1 + 1/|x|)`, which bounds everything built from two derivatives of `u`. -/
noncomputable def maj (w : Pos 1 → ℝ) (x : Pos 1) : ℝ := w x * (1 + 1 / ‖x 0‖)

theorem maj_nonneg {w : Pos 1 → ℝ} (hw : ∀ x, 0 ≤ w x) (x : Pos 1) : 0 ≤ maj w x :=
  mul_nonneg (hw x) (by positivity)

theorem le_maj {w : Pos 1 → ℝ} (hw : ∀ x, 0 ≤ w x) (x : Pos 1) : w x ≤ maj w x :=
  le_mul_of_one_le_right (hw x) (le_add_of_nonneg_right (by positivity))

theorem div_le_maj {w : Pos 1 → ℝ} (hw : ∀ x, 0 ≤ w x) (x : Pos 1) :
    1 / ‖x 0‖ * w x ≤ maj w x := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hw x)

theorem integrable_maj {w : Pos 1 → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    Integrable (maj w) := by
  refine ((hw.integrable_of_hasCompactSupport hc).add
    (integrable_div_norm_pow hw hc (p := 1) (by norm_num))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [maj, Pi.add_apply, pow_one]
  ring

theorem integrable_maj_mul_maj {w : Pos 1 → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    Integrable fun x => maj w x * maj w x := by
  have hw2 : Continuous fun x => w x * w x := hw.mul hw
  have hc2 : HasCompactSupport fun x => w x * w x := hc.mul_left
  refine (((hw2.integrable_of_hasCompactSupport hc2).add
    ((integrable_div_norm_pow hw2 hc2 (p := 1) (by norm_num)).const_mul 2)).add
    (integrable_div_norm_pow hw2 hc2 (p := 2) le_rfl)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [maj, Pi.add_apply, pow_one, div_eq_mul_inv, ← inv_pow]
  ring

/-- `ε_n = 1/(n+1)`. -/
noncomputable def epsSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem epsSeq_pos (n : ℕ) : 0 < epsSeq n := by unfold epsSeq; positivity

theorem dom_uhat (a : Fin 3) : Dom (fun _ => 1) (fun n => cfield (epsSeq n) a) (uhat a) := by
  refine ⟨fun n => (contDiff_cfield (epsSeq_pos n) a).continuous.aestronglyMeasurable,
    ⟨1, fun n x _ => ?_⟩, fun x hx => (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_regField hx)⟩
  rw [cfield, Complex.norm_real, Real.norm_eq_abs, mul_one]
  exact abs_regField_le_one (epsSeq_pos n) a (x 0)

theorem dom_hatGrad (a b : Fin 3) :
    Dom (fun x => 1 / ‖x 0‖) (fun n => cder (epsSeq n) a b) (hatGrad a b) := by
  refine ⟨fun n => (Complex.continuous_ofReal.comp ((continuous_regFieldDeriv2 (epsSeq_pos n) a
    b).comp (continuous_apply 0))).aestronglyMeasurable, ⟨2, fun n x hx => ?_⟩,
    fun x hx => (Complex.continuous_ofReal.tendsto _).comp (tendsto_regFieldDeriv2 hx)⟩
  rw [cder, Complex.norm_real, Real.norm_eq_abs, mul_one_div]
  exact abs_regFieldDeriv2_le (epsSeq_pos n) a b hx

/-- `w` is a continuous weight with compact support that bounds `u`, `∇u` and `∇²u`. -/
structure Weight (u : Pos 1 → ℂ) (w : Pos 1 → ℝ) : Prop where
  /-- `w` is continuous. -/
  cont : Continuous w
  /-- `w` has compact support. -/
  supp : HasCompactSupport w
  /-- `|u| ≤ w`. -/
  le0 : ∀ x, ‖u x‖ ≤ w x
  /-- `|∂_a u| ≤ w`. -/
  le1 : ∀ a x, ‖partialDeriv u 0 a x‖ ≤ w x
  /-- `|∂_b ∂_a u| ≤ w`. -/
  le2 : ∀ a b x, ‖partialDeriv (partialDeriv u 0 a) 0 b x‖ ≤ w x

theorem exists_weight {u : Pos 1 → ℂ} (hu : IsTestFunction u) : ∃ w, Weight u w := by
  have h1 := fun a => hu.partialDeriv 0 a
  have h2 := fun a b => (h1 a).partialDeriv 0 b
  have p1 : ∀ x, 0 ≤ ∑ a, ‖partialDeriv u 0 a x‖ := fun x => by positivity
  have p2 : ∀ x, 0 ≤ ∑ a, ∑ b, ‖partialDeriv (partialDeriv u 0 a) 0 b x‖ := fun x => by positivity
  have hcs : ∀ {f : Fin 3 → Pos 1 → ℝ}, (∀ a, HasCompactSupport (f a)) →
      HasCompactSupport fun x => ∑ a, f a x := fun h => by
    simp only [Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  refine ⟨fun x => ‖u x‖ + ∑ a, ‖partialDeriv u 0 a x‖
    + ∑ a, ∑ b, ‖partialDeriv (partialDeriv u 0 a) 0 b x‖, ?_, ?_, fun x => ?_, fun a x => ?_,
    fun a b x => ?_⟩
  · exact (hu.1.continuous.norm.add
      (continuous_finsetSum _ fun a _ => (h1 a).1.continuous.norm)).add
      (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (h2 a b).1.continuous.norm)
  · exact (hu.2.norm.add (hcs fun a => (h1 a).2.norm)).add
      (hcs fun a => hcs fun b => (h2 a b).2.norm)
  · linarith [p1 x, p2 x]
  · have := Finset.single_le_sum (f := fun a => ‖partialDeriv u 0 a x‖)
      (fun a _ => norm_nonneg _) (Finset.mem_univ a)
    linarith [p2 x, norm_nonneg (u x)]
  · have h := Finset.single_le_sum
      (f := fun a => ∑ b, ‖partialDeriv (partialDeriv u 0 a) 0 b x‖)
      (fun a _ => by positivity) (Finset.mem_univ a)
    have h' := Finset.single_le_sum (f := fun b => ‖partialDeriv (partialDeriv u 0 a) 0 b x‖)
      (fun b _ => norm_nonneg _) (Finset.mem_univ b)
    linarith [p1 x, norm_nonneg (u x)]

namespace Weight

variable {u : Pos 1 → ℂ} {w : Pos 1 → ℝ}

theorem nonneg (hw : Weight u w) (x : Pos 1) : 0 ≤ w x := (norm_nonneg _).trans (hw.le0 x)

theorem dom_fld (hu : IsTestFunction u) (hw : Weight u w) (a : Fin 3) :
    Dom w (fun n => fld u (cfield (epsSeq n)) a) (fld u uhat a) :=
  (Dom.of_continuous (hu.partialDeriv 0 a).1.continuous 1 (by simpa using hw.le1 a)).add
    (((dom_uhat a).mul (Dom.of_continuous (B := w) hu.1.continuous 1
      (by simpa using hw.le0))).mono (by simpa using hw.nonneg) (by simp))

theorem dom_fldGrad (hu : IsTestFunction u) (hw : Weight u w) (a b : Fin 3) :
    Dom (maj w) (fun n => fldGrad u (cfield (epsSeq n)) (cder (epsSeq n)) a b)
      (fldGrad u uhat hatGrad a b) := by
  have d0 : Dom w (fun _ => u) u := Dom.of_continuous hu.1.continuous 1 (by simpa using hw.le0)
  have d1 : Dom w (fun _ => partialDeriv u 0 b) (partialDeriv u 0 b) :=
    Dom.of_continuous (hu.partialDeriv 0 b).1.continuous 1 (by simpa using hw.le1 b)
  have d2 : Dom w (fun _ => partialDeriv (partialDeriv u 0 a) 0 b)
      (partialDeriv (partialDeriv u 0 a) 0 b) :=
    Dom.of_continuous ((hu.partialDeriv 0 a).partialDeriv 0 b).1.continuous 1
      (by simpa using hw.le2 a b)
  exact (d2.mono hw.nonneg fun x _ => le_maj hw.nonneg x).add
    ((((dom_uhat a).mul d1).mono (by simpa using hw.nonneg)
      (by simpa using fun x _ => le_maj hw.nonneg x)).add
    (((dom_hatGrad a b).mul d0).mono (fun x => mul_nonneg (by positivity) (hw.nonneg x))
      fun x _ => div_le_maj hw.nonneg x))

theorem dom_src (hu : IsTestFunction u) (hw : Weight u w) :
    Dom (maj w) (fun n => src u (cfield (epsSeq n)) (cder (epsSeq n))) (src u uhat hatGrad) :=
  Dom.sum fun a => (dom_fldGrad hu hw a a).neg.add
    (((dom_uhat a).mul (dom_fld hu hw a)).mono (by simpa using hw.nonneg)
      (by simpa using fun x _ => le_maj hw.nonneg x))

/-- `|w|²` and `|w|²/|x|` are bounded by the square of the weight. -/
theorem sq_le_maj (hw : Weight u w) (x : Pos 1) : w x * w x ≤ maj w x * maj w x :=
  mul_self_le_mul_self (hw.nonneg x) (le_maj hw.nonneg x)

theorem div_sq_le_maj (hw : Weight u w) (x : Pos 1) :
    1 / ‖x 0‖ * (w x * w x) ≤ maj w x * maj w x := by
  rw [← mul_assoc]
  exact mul_le_mul (div_le_maj hw.nonneg x) (le_maj hw.nonneg x) (hw.nonneg x)
    (maj_nonneg hw.nonneg x)

theorem dom_defect₁ (hu : IsTestFunction u) (hw : Weight u w) :
    Dom (fun x => maj w x * maj w x)
      (fun n => defect₁ u (cfield (epsSeq n)) (cder (epsSeq n))) (defect₁ u uhat hatGrad) := by
  have dF := dom_fld hu hw
  have dP := dom_fldGrad hu hw
  have dFF := fun a b => (dF a).conjugate.mul (dF b)
  have n2 : ∀ x, 0 ≤ w x * w x := fun x => mul_self_nonneg _
  have n3 : ∀ x : Pos 1, 0 ≤ 1 / ‖x 0‖ * (w x * w x) := fun x =>
    mul_nonneg (by positivity) (n2 x)
  refine ((dom_src hu hw).conjugate.mul (dom_src hu hw)).sub
    (Dom.sum fun a => Dom.sum fun b => ((((dP a b).conjugate.mul (dP a b)).sub ?_).add ?_).add ?_)
  · exact ((dom_hatGrad b b).mul (dFF a a)).mono n3 fun x _ => hw.div_sq_le_maj x
  · exact (((dom_uhat b).mul (dom_uhat b)).mul (dFF a a)).mono (by simpa using n2)
      (by simpa using fun x _ => hw.sq_le_maj x)
  · exact (Dom.const_two.mul ((dom_hatGrad a b).mul (dFF a b))).mono (by simpa using n3)
      (by simpa using fun x _ => hw.div_sq_le_maj x)

theorem dom_defect₂ (hu : IsTestFunction u) (hw : Weight u w) :
    Dom (fun x => maj w x * maj w x)
      (fun n => defect₂ u (cfield (epsSeq n)) (cder (epsSeq n))) (defect₂ u uhat hatGrad) := by
  have dF := dom_fld hu hw
  have d0 : Dom w (fun _ => u) u := Dom.of_continuous hu.1.continuous 1 (by simpa using hw.le0)
  exact (Dom.sum fun a => ((dF a).conjugate.mul (dF a)).mono (fun x => mul_self_nonneg _)
      fun x _ => hw.sq_le_maj x).sub
    ((d0.conjugate.mul (dom_src hu hw)).mono
      (fun x => mul_nonneg (hw.nonneg x) (maj_nonneg hw.nonneg x))
      fun x _ => mul_le_mul_of_nonneg_right (le_maj hw.nonneg x) (maj_nonneg hw.nonneg x))

theorem integrable_conj_mul_src (hu : IsTestFunction u) (hw : Weight u w) :
    Integrable fun x => conj (u x) * src u uhat hatGrad x := by
  have d0 : Dom w (fun _ => u) u := Dom.of_continuous hu.1.continuous 1 (by simpa using hw.le0)
  exact ((d0.conjugate.mul (dom_src hu hw)).mono
    (fun x => mul_nonneg (hw.nonneg x) (maj_nonneg hw.nonneg x)) fun x _ =>
      mul_le_mul_of_nonneg_right (le_maj hw.nonneg x) (maj_nonneg hw.nonneg x)).integrable
    (integrable_maj_mul_maj hw.cont hw.supp)

/-- `∫ |x̂·F|²/|x| < ∞`. -/
theorem integrable_radial (hu : IsTestFunction u) (hw : Weight u w) :
    Integrable fun x => ‖∑ a, uhat a x * fld u uhat a x‖ ^ 2 / ‖x 0‖ := by
  have dS := Dom.sum fun a => (dom_uhat a).mul (dom_fld hu hw a)
  have dr : Dom (fun x => 1 / ‖x 0‖) (fun _ x => ((1 / ‖x 0‖ : ℝ) : ℂ))
      fun x => ((1 / ‖x 0‖ : ℝ) : ℂ) :=
    ⟨fun _ => (Complex.measurable_ofReal.comp (measurable_const.div
      (continuous_apply 0).norm.measurable)).aestronglyMeasurable, ⟨1, fun _ x _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]⟩,
      fun _ _ => tendsto_const_nhds⟩
  have h := ((dr.mul (dS.conjugate.mul dS)).mono
    (fun x => mul_nonneg (by positivity) (mul_self_nonneg _))
    (by simpa using fun x _ => hw.div_sq_le_maj x)).integrable
    (integrable_maj_mul_maj hw.cont hw.supp)
  refine h.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_one_div,
    abs_norm]
  ring

/-- `fldGrad` is the weak gradient of `F = ∇u + x̂ u`. -/
theorem hasWeakPartial_fld (hu : IsTestFunction u) (hw : Weight u w) (a b : Fin 3) :
    HasWeakPartial (fld u uhat a) (fldGrad u uhat hatGrad a b) 0 b := by
  intro φ hφ
  have dφ : ∀ {f : Pos 1 → ℂ}, IsTestFunction f → Dom (fun _ => 1) (fun _ => f) f := fun hf => by
    obtain ⟨M, hM⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
    exact Dom.of_continuous hf.1.continuous M (by simpa using hM)
  have hB := integrable_maj hw.cont hw.supp
  have l1 := (((dom_fld hu hw a).mul (dφ (hφ.partialDeriv 0 b))).mono (by simpa using hw.nonneg)
    (by simpa using fun x _ => le_maj hw.nonneg x)).tendsto_integral hB
  have l2 := (((dom_fldGrad hu hw a b).mul (dφ hφ)).mono (by simpa using maj_nonneg hw.nonneg)
    (by simp)).tendsto_integral hB
  refine tendsto_nhds_unique l1 (l2.neg.congr fun n => ?_)
  have h := hasWeakPartial_of_contDiff
    ((isTestFunction_fld (epsSeq_pos n) hu a).1.of_le (by norm_cast)) 0 b φ hφ
  simpa only [partialDeriv_fld (epsSeq_pos n) hu] using h.symm

/-- The field `F_a = ∂_a u + x̂_a u` as an element of `H¹(ℝ³)`. -/
noncomputable def toH1 (hu : IsTestFunction u) (hw : Weight u w) (a : Fin 3) : H1Fun 1 where
  ψ := fld u uhat a
  grad _ b := fldGrad u uhat hatGrad a b
  ψ_memLp := (dom_fld hu hw a).memLp ((hw.cont.mul hw.cont).integrable_of_hasCompactSupport
    hw.supp.mul_left)
  grad_memLp _ b := (dom_fldGrad hu hw a b).memLp (integrable_maj_mul_maj hw.cont hw.supp)
  weak j b := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hasWeakPartial_fld hu hw a b

end Weight


/-! ## The identities at `ε = 0` -/

theorem hatGrad_eq (a b : Fin 3) (x : Pos 1) :
    hatGrad a b x = (1 / ‖x 0‖ : ℝ) * ((if a = b then 1 else 0) - uhat a x * uhat b x) := by
  have h : (if a = b then (1 : ℝ) else 0) / ‖x 0‖ - x 0 a * x 0 b / ‖x 0‖ ^ 3
      = 1 / ‖x 0‖ * ((if a = b then 1 else 0) - x 0 a / ‖x 0‖ * (x 0 b / ‖x 0‖)) := by ring
  rw [hatGrad, h, uhat, uhat]
  push_cast
  split_ifs <;> simp

theorem sum_uhat_sq {x : Pos 1} (hx : x 0 ≠ 0) : ∑ a, uhat a x * uhat a x = 1 := by
  have h : ∑ a, x 0 a / ‖x 0‖ * (x 0 a / ‖x 0‖) = 1 := by
    simp only [← sq, div_pow, ← Finset.sum_div, sum_sq_coord]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  simp only [uhat]
  exact_mod_cast h

theorem conj_uhat (a : Fin 3) (x : Pos 1) : conj (uhat a x) = uhat a x := Complex.conj_ofReal _

/-- Off the nucleus `-div F + x̂·F = (2h + 1) u`. -/
theorem src_eq (u : Pos 1 → ℂ) {x : Pos 1} (hx : x 0 ≠ 0) :
    src u uhat hatGrad x = 2 * hOp u x + u x := by
  have h := sum_uhat_sq hx
  simp only [src, fld, fldGrad, hatGrad_eq, hOp, atomPot, Fin.sum_univ_three, ite_true] at h ⊢
  push_cast
  linear_combination ((1 / ‖x 0‖ : ℂ) + 1) * u x * h

/-- Off the nucleus the first integrand is `|(2h+1)u|² - |∇F|² - |F|² + 2 |x̂·F|²/|x|`. -/
theorem defect₁_eq (u : Pos 1 → ℂ) {x : Pos 1} (hx : x 0 ≠ 0) :
    defect₁ u uhat hatGrad x = ((‖2 * hOp u x + u x‖ ^ 2
      - ∑ a, ∑ b, ‖fldGrad u uhat hatGrad a b x‖ ^ 2 - ∑ a, ‖fld u uhat a x‖ ^ 2
      + 2 * (‖∑ a, uhat a x * fld u uhat a x‖ ^ 2 / ‖x 0‖) : ℝ) : ℂ) := by
  have h := sum_uhat_sq hx
  rw [defect₁, src_eq u hx]
  push_cast
  simp only [← Complex.conj_mul', map_sum, map_mul, conj_uhat, hatGrad_eq]
  have ne : ∀ {a b : Fin 3}, a ≠ b → (if a = b then (1 : ℂ) else 0) = 0 := fun h => ite_eq_right h
  simp only [Fin.sum_univ_three, ite_true, ne (by decide : (0 : Fin 3) ≠ 1),
    ne (by decide : (0 : Fin 3) ≠ 2), ne (by decide : (1 : Fin 3) ≠ 0),
    ne (by decide : (1 : Fin 3) ≠ 2), ne (by decide : (2 : Fin 3) ≠ 0),
    ne (by decide : (2 : Fin 3) ≠ 1)] at h ⊢
  push_cast
  linear_combination -((1 / ‖x 0‖ : ℂ) + 1) * (conj (fld u uhat 0 x) * fld u uhat 0 x
    + conj (fld u uhat 1 x) * fld u uhat 1 x + conj (fld u uhat 2 x) * fld u uhat 2 x) * h

/-- Off the nucleus the second integrand is `|F|² - conj(u) (2h + 1) u`. -/
theorem defect₂_eq (u : Pos 1 → ℂ) {x : Pos 1} (hx : x 0 ≠ 0) :
    defect₂ u uhat hatGrad x = ((∑ a, ‖fld u uhat a x‖ ^ 2 : ℝ) : ℂ)
      - 2 * (conj (u x) * (hOp u x + 1 / 2 * u x)) := by
  rw [defect₂, src_eq u hx]
  push_cast
  simp only [← Complex.conj_mul']
  ring

end Bochner

open Bochner

/-- **H2, a Bochner identity for the one-electron operator.**  For `u ∈ C_c^∞(ℝ³)` the field
`F = ∇u + x̂ u` (`x̂ = x/|x|`) is in `H¹`, and with `h = -½Δ - 1/|x|`

`½ ‖(2h + 1) u‖² = ½ ‖∇F‖² + ½ ‖F‖² - ∫ |x̂·F|²/|x|`,   `‖F‖² = 2 Re ⟨u, (h + ½) u⟩`. -/
theorem H2_Bochner_holds : H2_Bochner := by
  intro u hu
  obtain ⟨w, hw⟩ := exists_weight hu
  have hB := integrable_maj_mul_maj hw.cont hw.supp
  have n1 := (hw.dom_defect₁ hu).null hB fun n => null_defect₁ (epsSeq_pos n) hu
  have n2 := (hw.dom_defect₂ hu).null hB fun n => null_defect₂ (epsSeq_pos n) hu
  have ae := Dom.ae_ne
  have iF : ∀ a, Integrable fun x => ‖fld u uhat a x‖ ^ 2 := fun a =>
    (memLp_two_iff_integrable_sq_norm (hw.toH1 hu a).ψ_memLp.aestronglyMeasurable).1
      (hw.toH1 hu a).ψ_memLp
  have iP : ∀ a b, Integrable fun x => ‖fldGrad u uhat hatGrad a b x‖ ^ 2 := fun a b =>
    (memLp_two_iff_integrable_sq_norm ((hw.toH1 hu a).grad_memLp 0 b).aestronglyMeasurable).1
      ((hw.toH1 hu a).grad_memLp 0 b)
  have mG := (hw.dom_src hu).memLp hB
  have iG : Integrable fun x => ‖2 * hOp u x + u x‖ ^ 2 :=
    ((memLp_two_iff_integrable_sq_norm mG.aestronglyMeasurable).1 mG).congr (by
      filter_upwards [ae] with x hx
      rw [src_eq u hx])
  have iS := hw.integrable_radial hu
  refine ⟨hw.toH1 hu, fun a x => rfl, ?_, ?_⟩
  · have h : ∫ x, (‖2 * hOp u x + u x‖ ^ 2
        - ∑ a, ∑ b, ‖fldGrad u uhat hatGrad a b x‖ ^ 2 - ∑ a, ‖fld u uhat a x‖ ^ 2
        + 2 * (‖∑ a, uhat a x * fld u uhat a x‖ ^ 2 / ‖x 0‖)) = 0 := by
      have h := n1.2
      rw [integral_congr_ae (ae.mono fun x hx => defect₁_eq u hx), integral_complex_ofReal] at h
      exact_mod_cast h
    have iPP := integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => iP a b
    have iFF := integrable_finsetSum Finset.univ fun a _ => iF a
    have i1 : Integrable fun x => ‖2 * hOp u x + u x‖ ^ 2
        - ∑ a, ∑ b, ‖fldGrad u uhat hatGrad a b x‖ ^ 2 := iG.sub iPP
    have i2 : Integrable fun x => ‖2 * hOp u x + u x‖ ^ 2
        - ∑ a, ∑ b, ‖fldGrad u uhat hatGrad a b x‖ ^ 2 - ∑ a, ‖fld u uhat a x‖ ^ 2 := i1.sub iFF
    rw [integral_add i2 (iS.const_mul 2), integral_sub i1 iFF,
      integral_sub iG iPP, integral_const_mul, integral_finsetSum _ fun a _ => iF a,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => iP a b] at h
    simp only [integral_finsetSum _ fun b _ => iP _ b] at h
    show 1 / 2 * _ = 1 / 2 * (∑ a, ∑ b, ∫ x, ‖fldGrad u uhat hatGrad a b x‖ ^ 2)
      + 1 / 2 * (∑ a, ∫ x, ‖fld u uhat a x‖ ^ 2)
      - ∫ x, ‖∑ a, uhat a x * fld u uhat a x‖ ^ 2 / ‖x 0‖
    linarith
  · have h := n2.2
    have iU : Integrable fun x => conj (u x) * (hOp u x + 1 / 2 * u x) := by
      refine ((hw.integrable_conj_mul_src hu).const_mul (1 / 2)).congr ?_
      filter_upwards [ae] with x hx
      rw [src_eq u hx]
      ring
    have iFF : Integrable fun x => ((∑ a, ‖fld u uhat a x‖ ^ 2 : ℝ) : ℂ) :=
      (integrable_finsetSum Finset.univ fun a _ => iF a).ofReal
    rw [integral_congr_ae (ae.mono fun x hx => defect₂_eq u hx), integral_sub iFF
      (iU.const_mul 2), integral_complex_ofReal, integral_const_mul,
      integral_finsetSum _ fun a _ => iF a, sub_eq_zero] at h
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at h'
    exact h'

end D69N
