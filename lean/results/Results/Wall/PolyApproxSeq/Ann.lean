import Results.Wall.PolyApproxSeq.Tensor
import Results.Wall.PolyApproxSeq.Cube
import Results.Wall.Fields

/-! Package A55: the annihilation operators as integrals of the wavefunction. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin Wavefn AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.PolyApx

variable {n : ℕ}

/-- `(x, y) ↦ (x, y₁, …, yₙ)`. -/
def cns (n : ℕ) : (E3 × Pos n) ≃L[ℝ] Pos (n + 1) := Fin.consEquivL ℝ fun _ : Fin (n + 1) => E3

/-- `cns` is `Fin.cons`. -/
theorem cns_apply (x : E3) (y : Pos n) : cns n (x, y) = Fin.cons x y := rfl

/-- `cns` preserves the measure. -/
theorem mp_cns (n : ℕ) : MeasurePreserving (cns n) (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have e : ⇑(cns n) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm := by
    funext p
    change Fin.cons p.1 p.2
      = Fin.insertNth (α := fun _ : Fin (n + 1) => E3) 0 p.1 p.2
    rw [Fin.insertNth_zero']
  rw [e]
  exact h

/-- An almost everywhere property, slice by slice. -/
theorem ae_ae_cns {p : Pos (n + 1) → Prop} (h : ∀ᵐ z, p z) :
    ∀ᵐ y : Pos n, ∀ᵐ x : E3, p (Fin.cons x y) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    ((mp_cns n).quasiMeasurePreserving.ae h))

/-- The components of a vector are in `L²`. -/
theorem memLp_wf (Ψ : Sec n) (s : Spin n) : MemLp (wf Ψ s) 2 volume :=
  Lp.memLp ((Ψ : L2Spin n) s)

/-- `a(f) Ψ` as an integral. -/
theorem ann_wf (f : Orbital) (Ψ : Sec (n + 1)) (s : Spin n) :
    ∀ᵐ y : Pos n, wf (ann f Ψ) s y = (Real.sqrt ((n : ℝ) + 1) : ℂ) *
      ∑ σ : Fin 2, ∫ x : E3, conj ((f x) σ) * wf Ψ (Fin.cons σ s) (Fin.cons x y) := by
  set c : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ) with hc
  set U : Fin 2 → E3 × Pos n → ℂ := fun σ p => wf Ψ (Fin.cons σ s) (Fin.cons p.1 p.2) with hU
  have mU : ∀ σ, MemLp (U σ) 2 (volume.prod volume) := fun σ =>
    (memLp_wf Ψ (Fin.cons σ s)).comp_measurePreserving (mp_cns n)
  have mf : ∀ σ : Fin 2, MemLp (fun x => (f x) σ) 2 volume := fun σ => memLp_component f σ
  set H : Fin 2 → Pos n → ℂ := fun σ y => ∫ x, conj ((f x) σ) * U σ (x, y) with hH
  have mH : ∀ σ, MemLp (H σ) 2 volume := fun σ => by
    have h := memLp_coef ((mf σ).toLp _) (mU σ)
    have e : coef volume ((mf σ).toLp _) (U σ) = H σ := by
      funext y
      refine integral_congr_ae ?_
      filter_upwards [(mf σ).coeFn_toLp] with x hx
      rw [hx]
    rwa [e] at h
  have mT : MemLp (fun y => c * ∑ σ, H σ y) 2 volume :=
    (memLp_finsetSum _ fun σ _ => mH σ).const_mul c
  have hF : IsFld Ψ (fld Ψ) := isFld_fld Ψ
  have main : ((ann f Ψ : Sec n) : L2Spin n) s = mT.toLp _ := by
    refine ext_inner_left ℂ fun φ => ?_
    set Λ : Sec n →L[ℂ] ℂ := (innerSL ℂ φ).comp
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s).comp
        (AntisymL2 n).subtypeL) with hΛ
    have Λa : ∀ v : Sec n, Λ v = inner ℂ φ ((v : L2Spin n) s) := fun v => rfl
    have ii : ∀ σ : Fin 2, Integrable (fun x => conj ((f x) σ) • fld Ψ x σ) volume := fun σ => by
      have h1 : Integrable (fun x => ‖conj ((f x) σ)‖ * ‖fld Ψ x σ‖) volume :=
        MemLp.integrable_mul (p := 2) (q := 2) (mf σ).star.norm (hF.memLp σ).norm
      refine h1.mono' ((mf σ).star.aestronglyMeasurable.smul
        (hF.memLp σ).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      exact (norm_smul _ _).le
    have v1 : Λ (ann f Ψ) = ∑ σ, ∫ x, conj ((f x) σ) * Λ (fld Ψ x σ) := by
      rw [hF.ann_eq f, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Λ.integral_comp_comm (ii σ)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact Λ.map_smul _ _
    have v2 : ∀ σ : Fin 2, ∫ x, conj ((f x) σ) * Λ (fld Ψ x σ)
        = c * ∫ y, conj (φ y) * H σ y := by
      intro σ
      have a : ∀ᵐ x : E3, conj ((f x) σ) * Λ (fld Ψ x σ)
          = c * ∫ y, conj ((f x) σ) * conj (φ y) * U σ (x, y) := by
        filter_upwards [fld_ae Ψ σ s] with x hx
        have b : Λ (fld Ψ x σ) = ∫ y, c * (conj (φ y) * U σ (x, y)) := by
          rw [Λa, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hx] with y hy
          rw [RCLike.inner_apply]
          change wf (fld Ψ x σ) s y * conj (φ y) = _
          rw [hy, hU, hc]
          ring
        rw [b, integral_const_mul, mul_left_comm, ← integral_const_mul]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      have t : MemLp (fun p : E3 × Pos n => conj ((f p.1) σ) * conj (φ p.2)) 2
          (volume.prod volume) :=
        memLp_tensor (f := fun x => conj ((f x) σ)) (g := fun y => conj (φ y))
          (mf σ).star (Lp.memLp φ).star
      have i : Integrable (Function.uncurry fun x y =>
          conj ((f x) σ) * conj (φ y) * U σ (x, y)) (volume.prod volume) :=
        MemLp.integrable_mul (p := 2) (q := 2) t (mU σ)
      rw [integral_congr_ae a, integral_const_mul, integral_integral_swap i]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show _ = conj (φ y) * ∫ x, conj ((f x) σ) * U σ (x, y)
      dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have r : (inner ℂ φ (mT.toLp _) : ℂ) = ∑ σ, c * ∫ y, conj (φ y) * H σ y := by
      have i : ∀ σ, Integrable (fun y => conj (φ y) * H σ y) volume := fun σ =>
        MemLp.integrable_mul (p := 2) (q := 2) (Lp.memLp φ).star (mH σ)
      rw [← Finset.mul_sum, ← integral_finsetSum _ fun σ _ => i σ, ← integral_const_mul,
        L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [mT.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, ← Finset.mul_sum]
      ring
    rw [← Λa, v1, r]
    exact Finset.sum_congr rfl fun σ _ => v2 σ
  have h : wf (ann f Ψ) s =ᵐ[volume] fun y => c * ∑ σ, H σ y := by
    have h1 := mT.coeFn_toLp
    rw [← main] at h1
    exact h1
  exact h

/-- The function of `orbQ` is in `L²`. -/
theorem memLp_orbQ {s : ℝ} {q : E3} (σ : Fin 2) (φ : Lp ℂ 2 (muc s q)) :
    MemLp (fun x => EuclideanSpace.single σ ((cell s q).indicator φ x)) 2 volume := by
  have h : MemLp ((cell s q).indicator φ) 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_cube s q).nullMeasurableSet).2 (Lp.memLp φ)
  have h2 := ((ContinuousLinearMap.id ℂ ℂ).smulRight
    (EuclideanSpace.single σ (1 : ℂ))).comp_memLp' h
  refine h2.ae_eq (Eventually.of_forall fun x => ?_)
  ext i
  simp [PiLp.single_apply]

/-- The orbital `1_Q φ` with spin `σ`. -/
def orbQ {s : ℝ} {q : E3} (σ : Fin 2) (φ : Lp ℂ 2 (muc s q)) : Orbital :=
  (memLp_orbQ σ φ).toLp _

/-- The values of `orbQ`. -/
theorem orbQ_ae {s : ℝ} {q : E3} (σ : Fin 2) (φ : Lp ℂ 2 (muc s q)) :
    orbQ σ φ =ᵐ[volume] fun x => EuclideanSpace.single σ ((cell s q).indicator φ x) :=
  MemLp.coeFn_toLp _

/-- `orbQ` is supported in the cube. -/
theorem suppIn_orbQ {s : ℝ} {q : E3} {U : Set E3} (hU : cell s q ⊆ U) (σ : Fin 2)
    (φ : Lp ℂ 2 (muc s q)) : SuppIn U (orbQ σ φ) := by
  filter_upwards [orbQ_ae σ φ] with x hx h
  rw [hx, Set.indicator_of_notMem fun c => h (hU c)]
  simp

/-- `orbQ` is isometric. -/
theorem norm_orbQ {s : ℝ} {q : E3} (σ : Fin 2) (φ : Lp ℂ 2 (muc s q)) : ‖orbQ σ φ‖ = ‖φ‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (orbQ_ae σ φ)]
  congr 1
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_cube s q).nullMeasurableSet]
  refine eLpNorm_congr_norm_ae (memLp_orbQ σ φ).aestronglyMeasurable
    ((memLp_indicator_iff_restrict (measurableSet_cube s q).nullMeasurableSet).2
      (Lp.memLp φ) : MemLp ((cell s q).indicator φ) 2 volume).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [PiLp.norm_single]

/-- Integrals against a component of `orbQ`. -/
theorem integral_orbQ {s : ℝ} {q : E3} (σ τ : Fin 2) (φ : Lp ℂ 2 (muc s q)) (G : E3 → ℂ) :
    ∫ x, conj ((orbQ σ φ x) τ) * G x
      = if τ = σ then ∫ x, conj (φ x) * G x ∂muc s q else 0 := by
  have e : (fun x => conj ((orbQ σ φ x) τ) * G x) =ᵐ[volume]
      fun x => if τ = σ then (cell s q).indicator (fun x => conj (φ x) * G x) x else 0 := by
    filter_upwards [orbQ_ae σ φ] with x hx
    rw [hx, PiLp.single_apply]
    split_ifs
    · by_cases h : x ∈ cell s q
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero, zero_mul]
    · rw [map_zero, zero_mul]
  rw [integral_congr_ae e]
  split_ifs
  · rw [integral_indicator (measurableSet_cube s q)]
  · exact integral_zero _ _

/-- Annihilation of an orbital with one spin component. -/
theorem ann_orbQ {s : ℝ} {q : E3} (σ : Fin 2) (φ : Lp ℂ 2 (muc s q)) (Ψ : Sec (n + 1))
    (t : Spin n) :
    ∀ᵐ y : Pos n, wf (ann (orbQ σ φ) Ψ) t y = (Real.sqrt ((n : ℝ) + 1) : ℂ) *
      ∫ x, conj (φ x) * wf Ψ (Fin.cons σ t) (Fin.cons x y) ∂muc s q := by
  filter_upwards [ann_wf (orbQ σ φ) Ψ t] with y hy
  rw [hy, Finset.sum_eq_single σ]
  · rw [integral_orbQ σ σ φ, ite_eq_left rfl]
  · intro τ _ hτ
    rw [integral_orbQ σ τ φ, ite_eq_right hτ]
  · exact fun h => absurd (Finset.mem_univ σ) h

/-- Annihilation of two orbitals with one spin component each. -/
theorem two_orbQ {s : ℝ} {q : E3} (σ τ : Fin 2) (φ χ : Lp ℂ 2 (muc s q)) (Ψ : Sec (n + 2))
    (t : Spin n) :
    ∀ᵐ y : Pos n, wf (two (orbQ σ φ) (orbQ τ χ) Ψ) t y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
        ∫ x₂, conj (χ x₂) * (∫ x₁, conj (φ x₁)
          * wf Ψ (Fin.cons σ (Fin.cons τ t)) (Fin.cons x₁ (Fin.cons x₂ y)) ∂muc s q) ∂muc s q := by
  have h1 := ann_orbQ (n := n + 1) σ φ Ψ (Fin.cons τ t)
  filter_upwards [ann_orbQ (n := n) τ χ (ann (orbQ σ φ) Ψ) t, ae_ae_cns h1] with y hy hy1
  change wf (ann (orbQ τ χ) (ann (orbQ σ φ) Ψ)) t y = _
  rw [hy, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hy1] with x hx
  rw [hx]
  ring

/-- No electron of `y` in `U`. -/
def outs (U : Set E3) (n : ℕ) : Set (Pos n) := {y | ∀ i, y i ∉ U}

/-- The set of configurations without an electron in `U` is measurable. -/
theorem measurableSet_outs {U : Set E3} (hU : MeasurableSet U) (n : ℕ) :
    MeasurableSet (outs U n) := by
  have : outs U n = ⋂ i, (fun y : Pos n => y i) ⁻¹' Uᶜ := by
    ext y
    simp [outs]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hU.compl

/-- The norm of a vector by components. -/
theorem norm_sq_sec (v : Sec n) : ‖v‖ ^ 2 = ∑ t, sq volume (wf v t) := by
  rw [← avg_one v]
  unfold avg sq
  simp only [one_mul]

/-- The norm after `out`. -/
theorem norm_sq_out {U : Set E3} (hU : MeasurableSet U) (v : Sec n) :
    ‖out U n v‖ ^ 2 = ∑ t, sq (volume.restrict (outs U n)) (wf v t) := by
  have hm := measurableSet_outs hU n
  have h := (isMul_mulOp (n := n) (F := (outs U n).indicator fun _ => (1 : ℂ))
    (measurable_const.indicator hm) (C := 1)
    (fun x => (norm_indicator_le_norm_self _ x).trans (by simp))
    (fun π x => by
      have : x ∘ π ∈ outs U n ↔ x ∈ outs U n :=
        ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
      by_cases hx : x ∈ outs U n
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (this.2 hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt this.1 hx)])).1
  rw [norm_sq_sec]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : wf (out U n v) t =ᵐ[volume] (outs U n).indicator (wf v t) := by
    filter_upwards [h v t] with x hx
    change ((mulOp ((outs U n).indicator fun _ => (1 : ℂ)) v : Sec n) : L2Spin n) t x = _
    rw [hx]
    by_cases hxm : x ∈ outs U n
    · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxm, one_mul]
      rfl
    · rw [Set.indicator_of_notMem hxm, Set.indicator_of_notMem hxm, zero_mul]
  unfold sq
  rw [← integral_indicator hm]
  refine integral_congr_ae ?_
  filter_upwards [e] with x hx
  rw [hx]
  by_cases hxm : x ∈ outs U n
  · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxm]
  · rw [Set.indicator_of_notMem hxm, Set.indicator_of_notMem hxm]
    simp

/-- Coefficients depend on the class only. -/
theorem coef_congr {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {μ : Measure X}
    {ν : Measure W} [SFinite μ] [SFinite ν] (e : Lp ℂ 2 μ) {F G : X × W → ℂ}
    (h : F =ᵐ[μ.prod ν] G) : coef μ e F =ᵐ[ν] coef μ e G := by
  have h1 : ∀ᵐ w ∂ν, ∀ᵐ x ∂μ, F (x, w) = G (x, w) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  filter_upwards [h1] with w hw
  exact integral_congr_ae (by filter_upwards [hw] with x hx; rw [hx])

/-- `‖out two(f, g) Ψ‖²` in terms of the coefficients of the wavefunction. -/
theorem norm_sq_out_two {s : ℝ} {q : E3} {U : Set E3} (hU : MeasurableSet U) (σ τ : Fin 2)
    (φ χ : Lp ℂ 2 (muc s q)) (Ψ : Sec (n + 2))
    (F : Spin n → E3 × E3 × Pos n → ℂ)
    (c : ℝ) (hc : ∀ t, (fun z : E3 × E3 × Pos n => (c : ℂ) * wf Ψ (Fin.cons σ (Fin.cons τ t))
        (Fin.cons z.1 (Fin.cons z.2.1 z.2.2)))
      =ᵐ[(muc s q).prod ((muc s q).prod (volume.restrict (outs U n)))] F t)
    (hc2 : c ^ 2 = ((n : ℝ) + 2) * ((n : ℝ) + 1)) :
    ‖out U n (two (orbQ σ φ) (orbQ τ χ) Ψ)‖ ^ 2
      = ∑ t, sq (volume.restrict (outs U n)) (dcoef (muc s q) φ χ (F t)) := by
  rw [norm_sq_out hU]
  refine Finset.sum_congr rfl fun t _ => ?_
  set ν := volume.restrict (outs U n) with hν
  set κ : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ) with hκ
  set G : E3 × E3 × Pos n → ℂ := fun z => wf Ψ (Fin.cons σ (Fin.cons τ t))
    (Fin.cons z.1 (Fin.cons z.2.1 z.2.2)) with hG
  have mG : MemLp G 2 ((muc s q).prod ((muc s q).prod ν)) := by
    have h1 := ((memLp_wf Ψ (Fin.cons σ (Fin.cons τ t))).comp_measurePreserving
      (mp_cns (n + 1))).comp_measurePreserving
        ((MeasurePreserving.id (volume : Measure E3)).prod (mp_cns n))
    refine h1.mono_measure ?_
    rw [hν, muc, Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have e1 : wf (two (orbQ σ φ) (orbQ τ χ) Ψ) t =ᵐ[ν]
      fun y => κ * dcoef (muc s q) φ χ G y := by
    filter_upwards [ae_restrict_of_ae (two_orbQ σ τ φ χ Ψ t),
      ae_coef_coef (ν := ν) φ χ mG] with y h1 h2
    rw [h1, ← h2]
    rfl
  have e2 : (fun y => (c : ℂ) * dcoef (muc s q) φ χ G y) =ᵐ[ν] dcoef (muc s q) φ χ (F t) := by
    have a : (fun w => (c : ℂ) * G (swpE w))
        =ᵐ[(muc s q).prod ((muc s q).prod ν)] fun w => F t (swpE w) :=
      mp_swp.quasiMeasurePreserving.ae (hc t)
    have a1 := coef_congr χ a
    have a2 := coef_congr φ a1
    refine Filter.EventuallyEq.trans (Eventually.of_forall fun y => ?_) a2
    unfold dcoef coef
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x₁ => ?_)
    dsimp only
    rw [mul_left_comm, ← integral_const_mul (c : ℂ)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x₂ => by ring)
  have hn : ‖κ‖ = ‖(c : ℂ)‖ := by
    have h1 : ‖κ‖ ^ 2 = c ^ 2 := by
      rw [hκ, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), hc2]
      push_cast
      ring
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by rw [h1, sq_abs])
  unfold sq
  refine integral_congr_ae ?_
  filter_upwards [e1, e2] with y h1 h2
  rw [h1, ← h2, norm_mul κ, hn, norm_mul (c : ℂ)]

end Results.Wall.PolyApx
