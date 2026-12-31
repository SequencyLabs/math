import Results.Wall.Defs
import Results.Wall.Fields
import Results.Wall.Coercive
import Results.Wall.Locality
import Results.Wall.Moved
import Results.Wall.Motions
import Results.Wall.UltraProd
import Results.Wall.Dense
import Results.Wall.Tight

/-! Package A51 "Ultra": the cut-off of orbitals and the vectors `out_J two(f,g) Ψ_a`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall

namespace UltraAux

/-! ### Cut-off of an orbital -/

/-- The orbital `1_J f`. -/
def cut {J : Set E3} (hJ : MeasurableSet J) (f : Orbital) : Orbital :=
  ((Lp.memLp f).indicator hJ.nullMeasurableSet).toLp (J.indicator f)

/-- `1_J f` as a function. -/
lemma cut_ae {J : Set E3} (hJ : MeasurableSet J) (f : Orbital) :
    ∀ᵐ x, cut hJ f x = J.indicator f x :=
  ((Lp.memLp f).indicator hJ.nullMeasurableSet).coeFn_toLp

/-- The cut-off is additive. -/
lemma cut_add {J : Set E3} (hJ : MeasurableSet J) (f g : Orbital) :
    cut hJ (f + g) = cut hJ f + cut hJ g := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hJ (f + g), cut_ae hJ f, cut_ae hJ g, Lp.coeFn_add f g,
    Lp.coeFn_add (cut hJ f) (cut hJ g)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3]
  by_cases hx : x ∈ J
  · simp only [Set.indicator_of_mem hx, h4, Pi.add_apply]
  · simp only [Set.indicator_of_notMem hx, add_zero]

/-- The cut-off commutes with scalars. -/
lemma cut_smul {J : Set E3} (hJ : MeasurableSet J) (c : ℂ) (f : Orbital) :
    cut hJ (c • f) = c • cut hJ f := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hJ (c • f), cut_ae hJ f, Lp.coeFn_smul c f,
    Lp.coeFn_smul c (cut hJ f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2]
  by_cases hx : x ∈ J
  · simp only [Set.indicator_of_mem hx, h3, Pi.smul_apply]
  · simp only [Set.indicator_of_notMem hx, smul_zero]

/-- The cut-off does not increase the norm. -/
lemma norm_cut_le {J : Set E3} (hJ : MeasurableSet J) (f : Orbital) : ‖cut hJ f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cut_ae hJ f] with x h
  rw [h]
  exact norm_indicator_le_norm_self _ _

/-- The cut-off does nothing to an orbital supported in `J`. -/
lemma cut_of_suppIn {J : Set E3} (hJ : MeasurableSet J) {f : Orbital} (hf : SuppIn J f) :
    cut hJ f = f := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hJ f, hf] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ J
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h2 hx]

/-! ### Norms of `out` and `two` -/

/-- `out J` does not increase the norm. -/
lemma norm_out_apply_le {J : Set E3} (hJ : MeasurableSet J) {n : ℕ} (a : Sec n) :
    ‖out J n a‖ ≤ ‖a‖ := by
  have hm : MeasurableSet {x : Pos n | ∀ i, x i ∉ J} := by
    have e : {x : Pos n | ∀ i, x i ∉ J} = ⋂ i, (fun x : Pos n => x i) ⁻¹' Jᶜ := by
      ext x; simp
    rw [e]
    exact MeasurableSet.iInter fun i => hJ.compl.preimage (measurable_pi_apply i)
  have h := (isMul_mulOp (n := n)
    (F := {x : Pos n | ∀ i, x i ∉ J}.indicator fun _ => (1 : ℂ))
    (measurable_const.indicator hm) (C := 1)
    (fun x => (norm_indicator_le_norm_self _ _).trans (by simp))
    (fun π x => by
      have e : (x ∘ π ∈ {x : Pos n | ∀ i, x i ∉ J}) ↔ x ∈ {x : Pos n | ∀ i, x i ∉ J} :=
        ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
      classical
      simp only [Set.indicator_apply, e])).2
  calc ‖out J n a‖ ≤ ‖out J n‖ * ‖a‖ := (out J n).le_opNorm a
    _ ≤ 1 * ‖a‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact h.trans (by simp)
    _ = ‖a‖ := one_mul _

/-- `‖a(g) a(f) a‖ ≤ ‖f‖ ‖g‖ ‖a‖`. -/
lemma norm_two_apply_le (f g : Orbital) {n : ℕ} (a : Sec (n + 2)) :
    ‖two f g a‖ ≤ ‖f‖ * ‖g‖ * ‖a‖ := by
  have h1 : ‖ann f a‖ ≤ ‖f‖ * ‖a‖ := norm_ann_apply_le f a
  calc ‖two f g a‖ = ‖ann g (ann f a)‖ := rfl
    _ ≤ ‖g‖ * ‖ann f a‖ := norm_ann_apply_le g _
    _ ≤ ‖g‖ * (‖f‖ * ‖a‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖f‖ * ‖g‖ * ‖a‖ := by ring

/-! ### The vector `(out_J two(f,g) Ψ_a)_a` -/

/-- `(out_J two(f,g) Ψ_a)_a`. -/
def vec (J : Set E3) {r n : ℕ} (f g : Orbital) (Ψ : Fin r → Sec (n + 2)) :
    PiLp 2 (fun _ : Fin r => Sec n) :=
  WithLp.toLp 2 fun a => out J n (two f g (Ψ a))

/-- The components of `vec`. -/
lemma vec_apply (J : Set E3) {r n : ℕ} (f g : Orbital) (Ψ : Fin r → Sec (n + 2)) (a : Fin r) :
    vec J f g Ψ a = out J n (two f g (Ψ a)) := rfl

/-- The norm of `vec`. -/
lemma norm_vec_sq (J : Set E3) {r n : ℕ} (f g : Orbital) (Ψ : Fin r → Sec (n + 2)) :
    ‖vec J f g Ψ‖ ^ 2 = ∑ a, ‖out J n (two f g (Ψ a))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- `vec` is bounded by `‖f‖ ‖g‖` times the norm of the states. -/
lemma norm_vec_le {J : Set E3} (hJ : MeasurableSet J) {r n : ℕ} (f g : Orbital)
    (Ψ : Fin r → Sec (n + 2)) {B : ℝ} (hB : 0 ≤ B) (hΨ : ∑ a, ‖Ψ a‖ ^ 2 ≤ B ^ 2) :
    ‖vec J f g Ψ‖ ≤ ‖f‖ * ‖g‖ * B := by
  have h0 : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h0 hB)).1 ?_
  rw [norm_vec_sq, mul_pow]
  calc ∑ a, ‖out J n (two f g (Ψ a))‖ ^ 2 ≤ ∑ a, (‖f‖ * ‖g‖) ^ 2 * ‖Ψ a‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_out_apply_le hJ _).trans (norm_two_apply_le f g _)) 2
    _ = (‖f‖ * ‖g‖) ^ 2 * ∑ a, ‖Ψ a‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (‖f‖ * ‖g‖) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hΨ (sq_nonneg _)

/-- `a(f)` is antilinear in `f`. -/
lemma ann_add_smul_apply (c : ℂ) (f g : Orbital) {n : ℕ} (a : Sec (n + 1)) :
    ann (c • f + g) a = (starRingEnd ℂ c) • ann f a + ann g a := by
  rw [ann_add_smul, add_apply, smul_apply]

/-- `vec` is antilinear in `f`. -/
lemma vec_left (J : Set E3) {r n : ℕ} (c : ℂ) (f f' g : Orbital) (Ψ : Fin r → Sec (n + 2)) :
    vec J (c • f + f') g Ψ = (starRingEnd ℂ c) • vec J f g Ψ + vec J f' g Ψ := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.add_apply, PiLp.smul_apply, vec_apply, vec_apply, vec_apply]
  unfold two
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ann_add_smul_apply, map_add, map_smul, map_add, map_smul]

/-- `vec` is antilinear in `g`. -/
lemma vec_right (J : Set E3) {r n : ℕ} (c : ℂ) (f g g' : Orbital) (Ψ : Fin r → Sec (n + 2)) :
    vec J f (c • g + g') Ψ = (starRingEnd ℂ c) • vec J f g Ψ + vec J f g' Ψ := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.add_apply, PiLp.smul_apply, vec_apply, vec_apply, vec_apply]
  unfold two
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ann_add_smul_apply, map_add, map_smul]

/-- `vec` is antisymmetric. -/
lemma vec_anti (J : Set E3) {r n : ℕ} (f g : Orbital) (Ψ : Fin r → Sec (n + 2)) :
    vec J f g Ψ = (-1 : ℂ) • vec J g f Ψ := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.smul_apply, vec_apply, vec_apply, two_anti f g, neg_apply, map_neg,
    neg_one_smul]

/-- `Ψ ↦ vec J f g Ψ` as a bounded linear map of one state. -/
def outTwo (J : Set E3) (f g : Orbital) (n : ℕ) : Sec (n + 2) →L[ℂ] Sec n :=
  out J n ∘L two f g

/-- `vec` is additive in the states. -/
lemma vec_sub_state (J : Set E3) {r n : ℕ} (f g : Orbital) (Ψ Ψ' : Fin r → Sec (n + 2)) :
    vec J f g Ψ - vec J f g Ψ' = vec J f g (fun a => Ψ a - Ψ' a) := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.sub_apply, vec_apply, vec_apply, vec_apply, map_sub, map_sub]

/-- `vec` of holomorphic states is holomorphic. -/
lemma differentiableOn_vec (J : Set E3) {r n : ℕ} (f g : Orbital) {Φ : ℂ → Fin r → Sec (n + 2)}
    {s : Set ℂ} (h : ∀ a, DifferentiableOn ℂ (fun t => Φ t a) s) :
    DifferentiableOn ℂ (fun t => vec J f g (Φ t)) s := by
  have h1 : DifferentiableOn ℂ (fun t => fun a => outTwo J f g n (Φ t a)) s :=
    differentiableOn_pi.2 fun a => (outTwo J f g n).differentiable.comp_differentiableOn (h a)
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin r => Sec n)).symm.differentiable
    |>.comp_differentiableOn h1

end UltraAux

end Results.Wall
