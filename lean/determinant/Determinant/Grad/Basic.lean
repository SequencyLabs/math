/-
Gradients in L² as limits of difference quotients: definition and linear operations.
-/
module

public import Determinant.Energy.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Gradients in `L²`

`HasGrad V G` says that `V : ℝ^d → E` and the `G j` are in `L²` and that the difference quotients
`t⁻¹ (V(x + t e_j) - V(x))` converge to `G j` in `L²` as `t → 0`, `t ≠ 0`.

This file has the rules that need no analysis: uniqueness, null sets, continuous linear maps, sums,
components and pairs, and a dominated convergence lemma for the norm of `L²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

/-- `‖f‖₂² = ∫ |f|²` in `[0, ∞]`. -/
theorem eLpNorm_two_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {f : X → E} (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- **Dominated convergence for the norm of `L²`.** -/
theorem tendsto_eLpNorm_two_of_dominated {X ι E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → E} {b : X → ℝ} (hb : MemLp b 2 μ)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hfb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ∫⁻ x, ‖f i x‖ₑ ^ 2 ∂μ) l (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖b x‖ₑ ^ 2) ?_ ?_ ?_ ?_
    · filter_upwards [hf] with i hi using hi.eNorm.pow_const 2
    · filter_upwards [hfb] with i hi
      filter_upwards [hi] with x hx
      gcongr
      rw [eNorm_le_iff_norm_le]
      exact hx.trans (le_abs_self _)
    · rw [← eLpNorm_two_sq hb.aestronglyMeasurable]
      exact ENNReal.pow_ne_top hb.eLpNorm_ne_top
    · filter_upwards [hlim] with x hx
      have := ((ENNReal.continuous_pow 2).tendsto _).comp hx.eNorm
      simpa [Function.comp_def] using this
  rw [lintegral_zero] at h1
  have h2 := h1.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr' ?_
  filter_upwards [hf] with i hi
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hi]
  simp

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The difference quotient `x ↦ t⁻¹ (V(x + t e_j) - V(x))`. -/
abbrev dq (V : Rd d → E) (j : Fin d) (t : ℝ) (x : Rd d) : E := t⁻¹ • (V (x + t • ev j) - V x)

/-- `G` is the gradient of `V` in `L²`: `V` and all `G j` are in `L²`, and the difference quotients
`t⁻¹ (V(x + t e_j) - V(x))` converge to `G j` in `L²` as `t → 0`, `t ≠ 0`. -/
structure HasGrad (V : Rd d → E) (G : Fin d → Rd d → E) : Prop where
  /-- `V ∈ L²`. -/
  memLp : MemLp V 2 volume
  /-- `G j ∈ L²`. -/
  grad_memLp : ∀ j, MemLp (G j) 2 volume
  /-- The difference quotients converge in `L²`. -/
  tendsto : ∀ j, Tendsto (fun t : ℝ =>
    eLpNorm (fun x => t⁻¹ • (V (x + t • ev j) - V x) - G j x) 2 volume) (𝓝[≠] 0) (𝓝 0)

/-- Difference quotients of measurable functions are measurable. -/
theorem aestronglyMeasurable_dq {V : Rd d → E} (hV : AEStronglyMeasurable V) (j : Fin d) (t : ℝ) :
    AEStronglyMeasurable (dq V j t) :=
  ((Kinetic.aestronglyMeasurable_shift hV _).sub hV).const_smul _

namespace HasGrad

variable {V W : Rd d → E} {G H : Fin d → Rd d → E}

/-- Convergence of the difference quotients, written with `dq`. -/
theorem tendsto_dq (h : HasGrad V G) (j : Fin d) :
    Tendsto (fun t => eLpNorm (dq V j t - G j) 2 volume) (𝓝[≠] 0) (𝓝 0) := h.tendsto j

/-- Changes on null sets. -/
theorem congr (h : HasGrad V G) (hV : V =ᵐ[volume] W) (hG : ∀ j, G j =ᵐ[volume] H j) :
    HasGrad W H where
  memLp := (memLp_congr_ae hV).1 h.memLp
  grad_memLp j := (memLp_congr_ae (hG j)).1 (h.grad_memLp j)
  tendsto j := by
    refine (h.tendsto j).congr fun t => eLpNorm_congr_ae ?_
    filter_upwards [Kinetic.ae_shift_and hV (t • ev j), hG j] with x h1 h2
    rw [h1.1, h1.2, h2]

/-- **Uniqueness**: two gradients of the same function agree almost everywhere. -/
theorem unique (h : HasGrad V G) (h' : HasGrad V H) (j : Fin d) : G j =ᵐ[volume] H j := by
  have h1 : Tendsto (fun t => eLpNorm (dq V j t - H j) 2 volume + eLpNorm (dq V j t - G j) 2 volume)
      (𝓝[≠] 0) (𝓝 0) := by simpa using (h'.tendsto_dq j).add (h.tendsto_dq j)
  have h2 : eLpNorm (G j - H j) 2 volume ≤ 0 := by
    refine ge_of_tendsto h1 (Eventually.of_forall fun t => ?_)
    have h3 : G j - H j = (dq V j t - H j) - (dq V j t - G j) := by abel
    rw [h3]
    exact eLpNorm_sub_le (by norm_num)
  have h4 := (eLpNorm_eq_zero_iff two_ne_zero).1 (nonpos_iff_eq_zero.1 h2)
  filter_upwards [h4] with x hx
  exact sub_eq_zero.1 hx

/-- The gradient can be chosen strongly measurable. -/
theorem exists_stronglyMeasurable (h : HasGrad V G) :
    ∃ G' : Fin d → Rd d → E, (∀ j, StronglyMeasurable (G' j)) ∧ (∀ j, G j =ᵐ[volume] G' j) ∧
      HasGrad V G' :=
  ⟨fun j => (h.grad_memLp j).aestronglyMeasurable.mk _,
    fun j => (h.grad_memLp j).aestronglyMeasurable.stronglyMeasurable_mk,
    fun j => (h.grad_memLp j).aestronglyMeasurable.ae_eq_mk,
    h.congr ae_eq_rfl fun j => (h.grad_memLp j).aestronglyMeasurable.ae_eq_mk⟩

/-- Along a sequence `t_n → 0` the difference quotients converge almost everywhere.  The filter `l`
is `𝓝[≠] 0`, or `𝓝[>] 0`, or the filter of a sequence. -/
theorem exists_seq_tendsto_ae (h : HasGrad V G) (j : Fin d) {l : Filter ℝ} [l.NeBot]
    [l.IsCountablyGenerated] (hl : l ≤ 𝓝[≠] 0) : ∃ t : ℕ → ℝ, Tendsto t atTop l ∧
      ∀ᵐ x, Tendsto (fun n => dq V j (t n) x) atTop (𝓝 (G j x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((h.tendsto_dq j).mono_left hl)).exists_seq_tendsto_ae'

/-! ## Linear operations -/

/-- **Continuous linear maps**: `∇(L ∘ V) = L ∘ ∇V`. -/
theorem clm_apply (h : HasGrad V G) (L : E →L[ℝ] F) :
    HasGrad (fun x => L (V x)) fun j x => L (G j x) where
  memLp := L.comp_memLp' h.memLp
  grad_memLp j := L.comp_memLp' (h.grad_memLp j)
  tendsto j := by
    have h1 : Tendsto (fun t => ENNReal.ofReal ‖L‖ * eLpNorm (dq V j t - G j) 2 volume)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (h.tendsto_dq j) (.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun t => ?_
    have h2 : (fun x => t⁻¹ • (L (V (x + t • ev j)) - L (V x)) - L (G j x)) =
        fun x => L ((dq V j t - G j) x) := by
      ext x
      simp [dq]
    dsimp only
    rw [h2]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (.of_forall fun x => L.le_opNorm _) 2
    exact L.continuous.comp_aestronglyMeasurable
      ((aestronglyMeasurable_dq h.memLp.aestronglyMeasurable j t).sub
        (h.grad_memLp j).aestronglyMeasurable)

/-- Sums. -/
theorem add (h : HasGrad V G) (h' : HasGrad W H) :
    HasGrad (fun x => V x + W x) fun j x => G j x + H j x where
  memLp := h.memLp.add h'.memLp
  grad_memLp j := (h.grad_memLp j).add (h'.grad_memLp j)
  tendsto j := by
    have h1 : Tendsto (fun t => eLpNorm (dq V j t - G j) 2 volume +
        eLpNorm (dq W j t - H j) 2 volume) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (h.tendsto_dq j).add (h'.tendsto_dq j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun t => ?_
    have h2 : (fun x => t⁻¹ • (V (x + t • ev j) + W (x + t • ev j) - (V x + W x)) -
        (G j x + H j x)) = (dq V j t - G j) + (dq W j t - H j) := by
      ext x
      simp only [dq, Pi.add_apply, Pi.sub_apply, add_sub_add_comm, smul_add]
    dsimp only
    rw [h2]
    exact eLpNorm_add_le (by norm_num)

/-- Real multiples. -/
theorem const_smul (h : HasGrad V G) (c : ℝ) : HasGrad (fun x => c • V x) fun j x => c • G j x :=
  h.clm_apply (c • ContinuousLinearMap.id ℝ E)

/-- The negative. -/
theorem neg (h : HasGrad V G) : HasGrad (fun x => -V x) fun j x => -G j x := by
  simpa using h.const_smul (-1)

/-- Differences. -/
theorem sub (h : HasGrad V G) (h' : HasGrad W H) :
    HasGrad (fun x => V x - W x) fun j x => G j x - H j x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Multiples of a real function by a fixed vector. -/
theorem smul_const {f : Rd d → ℝ} {g : Fin d → Rd d → ℝ} (h : HasGrad f g) (e : E) :
    HasGrad (fun x => f x • e) fun j x => g j x • e :=
  h.clm_apply (ContinuousLinearMap.toSpanSingleton ℝ e)

/-- The function `0`. -/
protected theorem zero : HasGrad (fun _ : Rd d => (0 : E)) fun _ _ => 0 where
  memLp := MemLp.zero'
  grad_memLp _ := MemLp.zero'
  tendsto _ := by simp

/-- Finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {V : ι → Rd d → E} {G : ι → Fin d → Rd d → E}
    (h : ∀ i ∈ s, HasGrad (V i) (G i)) :
    HasGrad (fun x => ∑ i ∈ s, V i x) fun j x => ∑ i ∈ s, G i j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasGrad.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## Components and pairs -/

/-- The components of a vector valued function. -/
theorem component {ι : Type*} [Fintype ι] {V : Rd d → EuclideanSpace ℝ ι}
    {G : Fin d → Rd d → EuclideanSpace ℝ ι} (h : HasGrad V G) (k : ι) :
    HasGrad (fun x => V x k) fun j x => G j x k :=
  h.clm_apply (EuclideanSpace.proj (𝕜 := ℝ) k)

/-- If all components have gradients, then the vector valued function has. -/
theorem of_component {ι : Type*} [Fintype ι] {V : Rd d → EuclideanSpace ℝ ι}
    {G : Fin d → Rd d → EuclideanSpace ℝ ι}
    (h : ∀ k, HasGrad (fun x => V x k) fun j x => G j x k) : HasGrad V G := by
  classical
  have h1 := HasGrad.sum Finset.univ fun k _ => (h k).smul_const (EuclideanSpace.single k (1 : ℝ))
  have h2 (v : EuclideanSpace ℝ ι) : ∑ k, v k • EuclideanSpace.single k (1 : ℝ) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [h2] using h1

/-- `V` has the gradient `G` if and only if this holds for all components. -/
theorem component_iff {ι : Type*} [Fintype ι] {V : Rd d → EuclideanSpace ℝ ι}
    {G : Fin d → Rd d → EuclideanSpace ℝ ι} :
    HasGrad V G ↔ ∀ k, HasGrad (fun x => V x k) fun j x => G j x k :=
  ⟨component, of_component⟩

/-- Pairs, with the Euclidean norm on the product. -/
theorem pair {W : Rd d → F} {H : Fin d → Rd d → F} (h : HasGrad V G) (h' : HasGrad W H) :
    HasGrad (fun x => WithLp.toLp 2 (V x, W x)) fun j x => WithLp.toLp 2 (G j x, H j x) := by
  have h1 := (h.clm_apply ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ E F)).add (h'.clm_apply
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ E F))
  simpa [← WithLp.toLp_add] using h1

/-- First component of a pair. -/
theorem fst {V : Rd d → WithLp 2 (E × F)} {G : Fin d → Rd d → WithLp 2 (E × F)}
    (h : HasGrad V G) : HasGrad (fun x => (V x).fst) fun j x => (G j x).fst :=
  h.clm_apply (ContinuousLinearMap.fst ℝ E F ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F : WithLp 2 (E × F) →L[ℝ] E × F))

/-- Second component of a pair. -/
theorem snd {V : Rd d → WithLp 2 (E × F)} {G : Fin d → Rd d → WithLp 2 (E × F)}
    (h : HasGrad V G) : HasGrad (fun x => (V x).snd) fun j x => (G j x).snd :=
  h.clm_apply (ContinuousLinearMap.snd ℝ E F ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F : WithLp 2 (E × F) →L[ℝ] E × F))

/-- A pair has a gradient if and only if both components have. -/
theorem pair_iff {W : Rd d → F} {H : Fin d → Rd d → F} :
    HasGrad (fun x => WithLp.toLp 2 (V x, W x)) (fun j x => WithLp.toLp 2 (G j x, H j x)) ↔
      HasGrad V G ∧ HasGrad W H :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.pair h.2⟩

end HasGrad

end Determinant
