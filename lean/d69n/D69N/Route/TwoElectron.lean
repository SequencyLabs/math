/-
D69N formalization, the route to `WitnessHartree`: node F5 of `BLUEPRINT.md`, uniqueness of the
scalar two-electron minimiser.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.TwoElectronAux
public import D69N.Route.StrongPositivity
public import D69N.Route.ResponsePropsAux
public import D69N.Route.Tensor
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Node F5: scalar minimisers of the two-electron form

Let `V = coulOn Y` for two electrons, spin and symmetry ignored, and `form_V(f) ≥ e ‖f‖²` on `H¹`.
If `f ≠ 0` and `g` attain equality, then `g` is a multiple of `f`, and `f` is a constant phase times
a function that is `> 0` almost everywhere (`F5_TwoElectronUniqueness_holds`).

## Method

Replacing `V` by `V - e` we may take `e = 0`; the functions with `form_V(f) = 0` form a linear space
`𝒵`, which is closed under complex conjugation (`ResponseProps.conjH`) and under `f ↦ |f|`
(`F5.exists_abs`).

* For `f ∈ 𝒵` the form `a(f, ·)` vanishes on `H¹`.  Tested with a `C²` function `β ≥ 0` of compact
  support, and after an integration by parts between `H¹` functions (`F5.integral_mul_grad`),
  this gives `∫ |f| Δβ = 2 ∫ V |f| β` (`F5.integral_mul_lapR`).
* `V` is locally bounded above on `{x₁ ≠ x₂}`, an open connected set of full measure.  By F4 every
  `f ∈ 𝒵` is zero a.e. or nonzero a.e. (`F5.ae_ne_zero`).
* If `G ∈ 𝒵` is real, then `|G| + G ∈ 𝒵`, so `G ≤ 0` a.e. or `G > 0` a.e.  Applied to
  `G = F - c H` with `H > 0`, `H ∈ 𝒵`, and `c` such that `∫ G H = 0`, this gives `F = c H`
  (`F5.real_eq_mul`).  So all elements of `𝒵` are complex multiples of `H = |f|`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff ComplexConjugate Topology

namespace D69N

namespace F5

variable {N : ℕ}

/-! ## Integration by parts in `H¹` -/

/-- A `C¹` function of compact support as an element of `H¹`. -/
noncomputable def ofC1 (φ : Pos N → ℂ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    H1Fun N where
  ψ := φ
  grad := partialDeriv φ
  ψ_memLp := hφ.continuous.memLp_of_hasCompactSupport hc
  grad_memLp := fun _ _ => ((hφ.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  weak := fun j a => hasWeakPartial_of_contDiff hφ j a

/-- `∫ ∂g f = - ∫ g ∂f` for `f, g ∈ H¹`. -/
theorem integral_mul_grad (f g : H1Fun N) (j : Fin N) (a : Fin 3) :
    ∫ x, g.grad j a x * f.ψ x = -∫ x, g.ψ x * f.grad j a x := by
  have key : ∀ g : H1Fun N,
      (∫ x, (g.toS : ScalarGraph N).snd (j, a) x * f.ψ x
        = -∫ x, (g.toS : ScalarGraph N).fst x * f.grad j a x) ↔
      ∫ x, g.grad j a x * f.ψ x = -∫ x, g.ψ x * f.grad j a x := fun g => by
    have e1 : ∫ x, (g.toS : ScalarGraph N).snd (j, a) x * f.ψ x
        = ∫ x, g.grad j a x * f.ψ x :=
      integral_congr_ae ((g.grad_memLp j a).coeFn_toLp.mono fun x hx =>
        congrArg (· * f.ψ x) hx)
    have e2 : ∫ x, (g.toS : ScalarGraph N).fst x * f.grad j a x
        = ∫ x, g.ψ x * f.grad j a x :=
      integral_congr_ae (g.ψ_memLp.coeFn_toLp.mono fun x hx =>
        congrArg (· * f.grad j a x) hx)
    rw [e1, e2]
  refine (key g).1 ?_
  refine (dense_testFunctions_scalarSpace N).induction (P := fun v : ScalarSpace N =>
    ∫ x, (v : ScalarGraph N).snd (j, a) x * f.ψ x
      = -∫ x, (v : ScalarGraph N).fst x * f.grad j a x) ?_ ?_ g.toS
  · rintro _ ⟨g, hg, hgrad, rfl⟩
    refine (key g).2 ?_
    have h := f.weak j a g.ψ hg
    simp only [hgrad]
    simpa only [mul_comm] using h
  · have h1 : Continuous fun u : ScalarSpace N => (u : ScalarGraph N).fst :=
      (WithLp.continuous_fst 2 _ _).comp continuous_subtypeVal
    have h2 : Continuous fun u : ScalarSpace N => (u : ScalarGraph N).snd :=
      (WithLp.continuous_snd 2 _ _).comp continuous_subtypeVal
    refine isClosed_eq ?_ ?_
    · exact (continuous_integral_mul f.ψ_memLp).comp ((PiLp.continuous_apply 2 _ (j, a)).comp h2)
    · exact ((continuous_integral_mul (f.grad_memLp j a)).comp h1).neg

/-! ## Zeros of the form -/

section Zeros

variable {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c : ℝ}

/-- If `form_V ≥ 0` and `form_V(f) = 0`, then `a(f, v) = 0` for all `v ∈ H¹`. -/
theorem labForm_eq_zero (h0 : ∀ f : H1Fun N, 0 ≤ sform (labPot C R c) f) {f : H1Fun N}
    (hf : sform (labPot C R c) f = 0) (v : ScalarSpace N) :
    ScalarSpace.labForm C R c f.toS v = 0 := by
  have h1 : ∀ g : H1Fun N, (ScalarSpace.labForm C R c g.toS g.toS).re
      = sform (labPot C R c) g := fun g => by
    rw [ScalarSpace.labForm_self, Complex.ofReal_re]
  have h2 : ∀ u, 0 ≤ (ScalarSpace.labForm C R c u u).re := fun u => by
    obtain ⟨g, rfl⟩ := ScalarSpace.exists_h1Fun u
    rw [h1]
    exact h0 g
  have h3 := ScalarSpace.labForm_hermitian C R c
  have h4 := (h1 f).trans hf
  have h5 := FormGap.apply_eq_zero h3 h2 h4 v
  exact h5

theorem comb_toS (a b : ℂ) (f g : H1Fun N) :
    (H1Fun.comb a b f g).toS = a • f.toS + b • g.toS :=
  scalarIncl_injective N (by
    rw [map_add, map_smul, map_smul]
    rfl)

/-- The zeros of the form are closed under linear combinations. -/
theorem sform_comb (h0 : ∀ f : H1Fun N, 0 ≤ sform (labPot C R c) f) {f g : H1Fun N}
    (hf : sform (labPot C R c) f = 0) (hg : sform (labPot C R c) g = 0) (a b : ℂ) :
    sform (labPot C R c) (H1Fun.comb a b f g) = 0 := by
  have h := ScalarSpace.labForm_self C R c (H1Fun.comb a b f g)
  have e : ∀ v, ScalarSpace.labForm C R c (a • f.toS + b • g.toS) v = 0 := fun v => by
    rw [map_add, add_apply, map_smulₛₗ, map_smulₛₗ, smul_apply, smul_apply,
      labForm_eq_zero h0 hf, labForm_eq_zero h0 hg, smul_zero, smul_zero, add_zero]
  rw [comb_toS, e] at h
  exact_mod_cast h.symm

/-- The form does not change under complex conjugation. -/
theorem sform_conjH (V : Pos N → ℝ) (f : H1Fun N) :
    sform V (ResponseProps.conjH f) = sform V f := by
  simp only [sform, ResponseProps.conjH, RCLike.norm_conj]

/-! ## The equation tested with `C²` functions -/

/-- The second derivative as an iterated partial derivative. -/
theorem partialDeriv_partialDeriv {β : Pos N → ℝ} (hβ : ContDiff ℝ 2 β) (j : Fin N) (a : Fin 3)
    (x : Pos N) :
    partialDeriv (partialDeriv (fun x => (β x : ℂ)) j a) j a x
      = ((iteratedFDeriv ℝ 2 β x fun _ => Pi.single j (EuclideanSpace.single a (1 : ℝ)) : ℝ)
        : ℂ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ β) := hβ.fderiv_right (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ β) := h1.differentiable one_ne_zero
  have e : partialDeriv (fun x => (β x : ℂ)) j a = fun x =>
      ((fderiv ℝ β x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℝ) : ℂ) :=
    funext fun x => partialDeriv_ofReal (hβ.differentiable two_ne_zero) j a x
  rw [e, partialDeriv_ofReal (h2.clm_apply (differentiable_const _)), iteratedFDeriv_two_apply,
    fderiv_clm_apply (h2 x) (differentiableAt_const _)]
  simp

/-- If `form_V ≥ 0`, `form_V(h) = 0` and `h = H` is real, then `∫ H Δβ = 2 ∫ V H β` for every `C²`
function `β` of compact support. -/
theorem integral_mul_lapR (h0 : ∀ f : H1Fun N, 0 ≤ sform (labPot C R c) f) {h : H1Fun N}
    (hh : sform (labPot C R c) h = 0) {H : Pos N → ℝ} (hH : ∀ x, h.ψ x = (H x : ℂ))
    {β : Pos N → ℝ} (hβ : ContDiff ℝ 2 β) (hc : HasCompactSupport β) :
    Integrable (fun x => labPot C R c x * (H x * β x)) ∧
      ∫ x, H x * lapR β x = 2 * ∫ x, labPot C R c x * (H x * β x) := by
  have hβ' : ContDiff ℝ 2 fun x => (β x : ℂ) := Complex.ofRealCLM.contDiff.comp hβ
  have hc' : HasCompactSupport fun x => (β x : ℂ) := hc.comp_left Complex.ofReal_zero
  let b : H1Fun N := ofC1 _ (hβ'.of_le (by norm_num)) hc'
  have hd : ∀ j a, ContDiff ℝ 1 (partialDeriv (fun x => (β x : ℂ)) j a) := fun j a =>
    (hβ'.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let d : Fin N → Fin 3 → H1Fun N := fun j a =>
    ofC1 _ (hd j a) (hc'.fderiv_apply ℝ _)
  have hbψ : ∀ x, b.ψ x = (β x : ℂ) := fun _ => rfl
  have hbg : ∀ j a x, b.grad j a x = ((fderiv ℝ β x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
      : ℝ) : ℂ) := fun j a x => partialDeriv_ofReal (hβ.differentiable two_ne_zero) j a x
  let D : Fin N → Fin 3 → Pos N → ℝ := fun j a x =>
    iteratedFDeriv ℝ 2 β x fun _ => Pi.single j (EuclideanSpace.single a (1 : ℝ))
  have hdg : ∀ j a x, (d j a).grad j a x * h.ψ x = ((H x * D j a x : ℝ) : ℂ) := fun j a x => by
    rw [hH, mul_comm, Complex.ofReal_mul]
    exact congrArg _ (partialDeriv_partialDeriv hβ j a x)
  have hI : ∀ j a, Integrable fun x => H x * D j a x := fun j a => by
    have h1 := ((d j a).grad_memLp j a).integrable_mul h.ψ_memLp
    simp only [Pi.mul_def, hdg] at h1
    exact h1.re.congr (.of_forall fun x => Complex.ofReal_re _)
  -- the kinetic term
  have hK : ∀ j a, ∫ x, conj (b.grad j a x) * h.grad j a x
      = ((-∫ x, H x * D j a x : ℝ) : ℂ) := fun j a => by
    have h1 := integral_mul_grad h (d j a) j a
    simp only [hdg, integral_complex_ofReal] at h1
    rw [Complex.ofReal_neg, h1, neg_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h2 : (d j a).ψ x = b.grad j a x := rfl
    simp only [h2, hbg, Complex.conj_ofReal]
  -- the potential term
  have hP : ∀ x, (labPot C R c x : ℂ) * (conj (b.ψ x) * h.ψ x)
      = ((labPot C R c x * (H x * β x) : ℝ) : ℂ) := fun x => by
    rw [hbψ, hH, Complex.conj_ofReal]
    push_cast
    ring
  have h1 := labForm_eq_zero h0 hh b.toS
  rw [ScalarSpace.labForm_hermitian, map_eq_zero, ScalarSpace.labForm_toS] at h1
  simp only [hK, hP, integral_complex_ofReal] at h1
  have h2 : 1 / 2 * (∑ j, ∑ a, -∫ x, H x * D j a x) + ∫ x, labPot C R c x * (H x * β x) = 0 := by
    rw [← Complex.ofReal_inj]
    push_cast at h1 ⊢
    exact h1
  refine ⟨?_, ?_⟩
  · have h3 := ((ScalarSpace.isWeight_repul R).integrable_conj_mul b h).sub
      ((ScalarSpace.isWeight_attr C).integrable_conj_mul b h)
    have h4 := h3.add ((integrable_conj_mul b.ψ_memLp h.ψ_memLp).const_mul (c : ℂ))
    have h5 : Integrable fun x => ((labPot C R c x * (H x * β x) : ℝ) : ℂ) := by
      refine h4.congr (.of_forall fun x => ?_)
      refine Eq.trans ?_ (hP x)
      simp only [labPot, ScalarSpace.repul, ScalarSpace.attr, Pi.add_apply, Pi.sub_apply]
      push_cast
      ring
    exact h5.re.congr (.of_forall fun x => Complex.ofReal_re _)
  · have h3 : ∫ x, H x * lapR β x = ∑ j, ∑ a, ∫ x, H x * D j a x := by
      simp only [lapR, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hI j a]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun a _ => hI j a
    simp only [Finset.sum_neg_distrib] at h2
    rw [h3]
    linarith

end Zeros

/-! ## The potential of two electrons -/

theorem coulOn_eq_labPot (Y : Finset E3) (x : Pos N) :
    coulOn Y Finset.univ x = labPot (fun _ => Y) (allPairs N) (nucRep Y) x := by
  simp only [coulOn, labPot, allPairs, Finset.sum_filter, Fintype.sum_prod_type]

theorem sform_labPot_sub (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c e : ℝ)
    (f : H1Fun N) : sform (labPot C R (c - e)) f = sform (labPot C R c) f - e * f.nSq := by
  have h1 := integrable_labPot C R c f
  have h2 := (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp
  have h3 : ∀ x, labPot C R (c - e) x * ‖f.ψ x‖ ^ 2
      = labPot C R c x * ‖f.ψ x‖ ^ 2 - e * ‖f.ψ x‖ ^ 2 := fun x => by
    simp only [labPot]
    ring
  simp only [sform, h3]
  rw [integral_sub h1 (h2.const_mul e), integral_const_mul, H1Fun.nSq]
  ring

/-- The configurations of two electrons at different points. -/
def apart : Set (Pos 2) := {x | x 0 ≠ x 1}

theorem isOpen_apart : IsOpen apart :=
  isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)

theorem isConnected_apart : IsConnected apart := by
  let L : Pos 2 →ₗ[ℝ] E3 :=
    (LinearMap.proj 0 : (Fin 2 → E3) →ₗ[ℝ] E3) - (LinearMap.proj 1 : (Fin 2 → E3) →ₗ[ℝ] E3)
  have hL : Function.Surjective L := fun v => ⟨Pi.single 0 v, by simp [L]⟩
  have hset : apart = ((LinearMap.ker L : Set (Pos 2)))ᶜ := by
    ext x
    simp [L, apart, sub_eq_zero]
  rw [hset]
  refine isConnected_compl_of_one_lt_codim ?_
  rw [(L.quotKerEquivOfSurjective hL).rank_eq]
  exact Module.lt_rank_of_lt_finrank (by simp)

theorem ae_mem_apart : ∀ᵐ x : Pos 2, x ∈ apart := by
  have h : volume {x : Pos 2 | x 0 = x 1} = 0 := volume_electrons_coincide 2 (by decide)
  exact measure_eq_zero_iff_ae_notMem.1 h

theorem restrict_apart : (volume : Measure (Pos 2)).restrict apart = volume :=
  Measure.restrict_eq_self_of_ae_mem ae_mem_apart

/-- The potential is locally bounded above where the electrons are apart. -/
theorem exists_labPot_le (Y : Finset E3) (c : ℝ) {x : Pos 2} (hx : x ∈ apart) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ z ∈ Metric.ball x r,
      labPot (fun _ => Y) (allPairs 2) c z ≤ M := by
  have h1 : ContinuousAt (fun z : Pos 2 => 1 / ‖z 0 - z 1‖) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.eventually_le_const (lt_add_one (1 / ‖x 0 - x 1‖)))
  refine ⟨r, hr, 1 / ‖x 0 - x 1‖ + 1 + c, fun z hz => ?_⟩
  have h2 : allPairs 2 = {(0, 1)} := by decide
  have h3 : 0 ≤ ∑ j : Fin 2, ∑ a ∈ Y, 1 / ‖z j - a‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h4 := h z hz
  rw [labPot, h2, Finset.sum_singleton]
  linarith

/-! ## Zeros of the two-electron form -/

section Two

variable {Y : Finset E3} {c : ℝ}

/-- A zero of the two-electron form is `0` a.e. or nonzero a.e. -/
theorem ae_ne_zero (h0 : ∀ f : H1Fun 2, 0 ≤ sform (labPot (fun _ => Y) (allPairs 2) c) f)
    {f : H1Fun 2} (hf : sform (labPot (fun _ => Y) (allPairs 2) c) f = 0) :
    (∀ᵐ x, f.ψ x = 0) ∨ ∀ᵐ x, f.ψ x ≠ 0 := by
  obtain ⟨h, hh, hh0⟩ := exists_abs h0 hf
  have key := F4_StrongPositivity_holds 2 apart (fun x => ‖f.ψ x‖) isOpen_apart isConnected_apart
    ((f.ψ_memLp.norm.locallyIntegrable one_le_two).locallyIntegrableOn _)
    (fun _ => norm_nonneg _) (fun x hx => ?_)
  · rw [restrict_apart] at key
    simpa only [norm_eq_zero, norm_pos_iff] using key
  obtain ⟨r, hr, M, hM⟩ := exists_labPot_le Y c hx
  refine ⟨r, hr, 2 * M, fun β hβ hs hβ0 => ?_⟩
  have hc : HasCompactSupport β :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport β)
      (hs.trans Metric.ball_subset_closedBall)
  obtain ⟨i1, e1⟩ := integral_mul_lapR h0 hh0 hh hβ hc
  have hβ2 : MemLp β 2 volume := hβ.continuous.memLp_of_hasCompactSupport hc
  have i2 : Integrable fun x => ‖f.ψ x‖ * β x := f.ψ_memLp.norm.integrable_mul hβ2
  rw [e1, mul_assoc, ← integral_const_mul M]
  refine mul_le_mul_of_nonneg_left (integral_mono i1 (i2.const_mul M) fun z => ?_) two_pos.le
  by_cases hz : β z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (hM z (hs (subset_tsupport β hz)))
      (mul_nonneg (norm_nonneg _) (hβ0 z))

/-- A real zero `F` of the form is a real multiple of a zero `H > 0`. -/
theorem real_eq_mul (h0 : ∀ f : H1Fun 2, 0 ≤ sform (labPot (fun _ => Y) (allPairs 2) c) f)
    {f h : H1Fun 2} (hf : sform (labPot (fun _ => Y) (allPairs 2) c) f = 0)
    (hh : sform (labPot (fun _ => Y) (allPairs 2) c) h = 0) {F H : Pos 2 → ℝ}
    (hF : ∀ x, f.ψ x = (F x : ℂ)) (hH : ∀ x, h.ψ x = (H x : ℂ)) (hH0 : ∀ᵐ x, 0 < H x)
    (hn : 0 < ∫ x, H x * H x) : ∃ t : ℝ, ∀ᵐ x, F x = t * H x := by
  have mF : MemLp F 2 volume :=
    f.ψ_memLp.re.ae_eq (.of_forall fun x => congrArg Complex.re (hF x))
  have mH : MemLp H 2 volume :=
    h.ψ_memLp.re.ae_eq (.of_forall fun x => congrArg Complex.re (hH x))
  have iFH : Integrable fun x => F x * H x := mF.integrable_mul mH
  have iHH : Integrable fun x => H x * H x := mH.integrable_mul mH
  set t := (∫ x, F x * H x) / ∫ x, H x * H x with ht
  refine ⟨t, ?_⟩
  -- `G = F - t H` is a zero, orthogonal to `H`
  let k : H1Fun 2 := H1Fun.comb 1 (-t : ℂ) f h
  have hk0 := sform_comb h0 hf hh 1 (-t : ℂ)
  have hk : ∀ x, k.ψ x = ((F x - t * H x : ℝ) : ℂ) := fun x => by
    simp only [k, H1Fun.comb, hF, hH]
    push_cast
    ring
  have iG : Integrable fun x => (F x - t * H x) * H x := by
    refine (iFH.sub (iHH.const_mul t)).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have hG : ∫ x, (F x - t * H x) * H x = 0 := by
    have e : ∀ x, (F x - t * H x) * H x = F x * H x - t * (H x * H x) := fun x => by ring
    simp only [e]
    rw [integral_sub iFH (iHH.const_mul t), integral_const_mul, ht, div_mul_cancel₀ _ hn.ne',
      sub_self]
  -- it has constant sign
  obtain ⟨m, hm, hm0⟩ := exists_abs h0 hk0
  have hp := ae_ne_zero h0 (sform_comb h0 hm0 hk0 1 1)
  have hpe : ∀ x, (H1Fun.comb 1 1 m k).ψ x = ((|F x - t * H x| + (F x - t * H x) : ℝ) : ℂ) :=
    fun x => by
      have h1 : m.ψ x = (‖k.ψ x‖ : ℂ) := hm x
      simp only [H1Fun.comb, one_mul]
      rw [h1, hk, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_add]
  have hz : (fun x => (F x - t * H x) * H x) =ᵐ[volume] 0 := by
    rcases hp with hp | hp
    · refine (integral_eq_zero_iff_of_nonneg_ae (f := fun x => -((F x - t * H x) * H x)) ?_
        iG.neg).1 (by rw [integral_neg, hG, neg_zero]) |>.mono fun x hx => neg_eq_zero.1 hx
      filter_upwards [hp, hH0] with x hx hx0
      rw [hpe, Complex.ofReal_eq_zero] at hx
      have h1 : F x - t * H x ≤ 0 := by linarith [abs_nonneg (F x - t * H x)]
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h1 hx0.le)
    · refine (integral_eq_zero_iff_of_nonneg_ae ?_ iG).1 hG
      filter_upwards [hp, hH0] with x hx hx0
      rw [hpe, Complex.ofReal_ne_zero] at hx
      have h1 : 0 ≤ F x - t * H x := by
        by_contra hneg
        rw [abs_of_neg (not_le.1 hneg)] at hx
        exact hx (neg_add_cancel _)
      exact mul_nonneg h1 hx0.le
  filter_upwards [hz, hH0] with x hx hx0
  exact sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right hx0.ne')

/-- Every zero of the form is a complex multiple of a zero `H > 0`. -/
theorem complex_eq_mul (h0 : ∀ f : H1Fun 2, 0 ≤ sform (labPot (fun _ => Y) (allPairs 2) c) f)
    {f h : H1Fun 2} (hf : sform (labPot (fun _ => Y) (allPairs 2) c) f = 0)
    (hh : sform (labPot (fun _ => Y) (allPairs 2) c) h = 0) {H : Pos 2 → ℝ}
    (hH : ∀ x, h.ψ x = (H x : ℂ)) (hH0 : ∀ᵐ x, 0 < H x)
    (hn : 0 < ∫ x, H x * H x) : ∃ z : ℂ, ∀ᵐ x, f.ψ x = z * H x := by
  have hf' := (sform_conjH (labPot (fun _ => Y) (allPairs 2) c) f).trans hf
  obtain ⟨s, hs⟩ := real_eq_mul h0 (sform_comb h0 hf hf' (1 / 2) (1 / 2)) hh
    (F := fun x => (f.ψ x).re) (fun x => by
      simp only [H1Fun.comb, ResponseProps.conjH, Complex.re_eq_add_conj]
      ring) hH hH0 hn
  obtain ⟨t, ht⟩ := real_eq_mul h0 (sform_comb h0 hf hf' (-Complex.I / 2) (Complex.I / 2)) hh
    (F := fun x => (f.ψ x).im) (fun x => by
      simp only [H1Fun.comb, ResponseProps.conjH, Complex.im_eq_sub_conj]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring) hH hH0 hn
  refine ⟨s + t * Complex.I, ?_⟩
  filter_upwards [hs, ht] with x hx1 hx2
  rw [← Complex.re_add_im (f.ψ x), hx1, hx2]
  push_cast
  ring

end Two

end F5

/-- **F5, uniqueness for two electrons.**  Let `V = coulOn Y` for two electrons, spin and symmetry
ignored, and suppose `form_V(f) ≥ e ‖f‖²` for all scalar `f ∈ H¹`.  If `f ≠ 0` and `g` attain
equality, then `g` is a multiple of `f`, and `f` is a constant phase times a function that is `> 0`
almost everywhere. -/
theorem F5_TwoElectronUniqueness_holds : F5_TwoElectronUniqueness := by
  intro Y e hE f g hf hg hn
  have eV : (coulOn Y Finset.univ : Pos 2 → ℝ) = labPot (fun _ => Y) (allPairs 2) (nucRep Y) :=
    funext fun x => F5.coulOn_eq_labPot Y x
  have eS : ∀ k : H1Fun 2, sform (labPot (fun _ => Y) (allPairs 2) (nucRep Y - e)) k
      = sform (coulOn Y Finset.univ) k - e * k.nSq := fun k => by
    rw [eV, F5.sform_labPot_sub]
  have h0 : ∀ k : H1Fun 2, 0 ≤ sform (labPot (fun _ => Y) (allPairs 2) (nucRep Y - e)) k :=
    fun k => by
      rw [eS]
      exact sub_nonneg.2 (hE k)
  have hf0 := (eS f).trans (sub_eq_zero.2 hf)
  have hg0 := (eS g).trans (sub_eq_zero.2 hg)
  have hn' : 0 < ∫ x, ‖f.ψ x‖ * ‖f.ψ x‖ := by simpa only [H1Fun.nSq, sq] using hn
  obtain ⟨h, hh, hh0⟩ := F5.exists_abs h0 hf0
  have hpos : ∀ᵐ x, 0 < ‖f.ψ x‖ := by
    rcases F5.ae_ne_zero h0 hf0 with h1 | h1
    · refine absurd hn' (not_lt.2 (le_of_eq ?_))
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1] with x hx
      simp [hx]
    · exact h1.mono fun x hx => norm_pos_iff.2 hx
  obtain ⟨z, hz⟩ := F5.complex_eq_mul h0 hf0 hh0 hh hpos hn'
  obtain ⟨w, hw⟩ := F5.complex_eq_mul h0 hg0 hh0 hh hpos hn'
  have hz1 : ‖z‖ = 1 := by
    obtain ⟨x, hx1, hx2⟩ := (hz.and hpos).exists
    have h1 := congrArg norm hx1
    rw [norm_mul, Complex.norm_real, norm_norm] at h1
    exact mul_right_cancel₀ hx2.ne' (by rw [← h1, one_mul])
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero)
  refine ⟨⟨w / z, ?_⟩, z, hz1, ?_⟩
  · filter_upwards [hz, hw] with x hx1 hx2
    rw [hx2, div_mul_eq_mul_div, eq_div_iff hz0]
    nth_rewrite 2 [hx1]
    ring
  · filter_upwards [hz, hpos] with x hx1 hx2
    exact ⟨norm_pos_iff.1 hx2, hx1⟩

end D69N
