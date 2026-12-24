module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.Det.Periodic.Characters
public import NextOrder.Short.CellEnergy

/-!
# Fourier series on the cell `[0,ℓ)^d` (part of node N3)

The torus of side `ℓ` is described by periodic functions on `ℝ^d`.  The map `x ↦ x/ℓ mod 1` takes
the measure of the cell to `ℓ^d` times the normalised measure of Mathlib's `UnitAddTorus`
(`A1.mp_toTorus`, `A1.mp_ofTorus`); so the coefficients `fco` are those of Mathlib (`A1.fco_eq`).

* `fco_hasSum`, `fco_hasSum_sq`, `integral_pw_mul`: Parseval's identity, orthogonality;
* `fco_fderiv`, `fco_lapl`, `integral_lapl_mul`: derivatives, Green's formula on the cell;
* `fco_rapid`, `contDiff_fser`, `hasSum_fser`, `ae_eq_fser`: smooth periodic functions are the
  series of plane waves with rapidly decreasing coefficients.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ : ℝ}

namespace A1

/-- The Haar measure on `ℝ/ℤ`, as in `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ## 1. The cell and the torus of Mathlib -/

/-- The measure on the cell. -/
noncomputable abbrev cm (d : ℕ) (ℓ : ℝ) : Measure (Pos d) := volume.restrict (tcell d ℓ)

/-- The measure of mass `ℓ^d` on the torus. -/
noncomputable abbrev tm (d : ℕ) (ℓ : ℝ) : Measure (UnitAddTorus (Fin d)) :=
  ENNReal.ofReal (ℓ ^ d) • volume

theorem map_mk (hℓ : 0 < ℓ) :
    (volume.restrict (Ico 0 ℓ)).map (fun t : ℝ => ((t / ℓ : ℝ) : UnitAddCircle)) =
      ENNReal.ofReal ℓ • (volume : Measure UnitAddCircle) := by
  have h1 : (volume.restrict (Ico 0 ℓ)).map (fun t : ℝ => t / ℓ) =
      ENNReal.ofReal ℓ • volume.restrict (Ico (0 : ℝ) 1) := by
    have e : (fun t : ℝ => t / ℓ) ⁻¹' Ico 0 1 = Ico 0 ℓ := by
      ext t; simp [le_div_iff₀ hℓ, div_lt_iff₀ hℓ]
    rw [← e, ← Measure.restrict_map (by fun_prop) measurableSet_Ico]
    simp_rw [div_eq_mul_inv]
    rw [Real.map_volume_mul_right (inv_ne_zero hℓ.ne'), inv_inv, abs_of_pos hℓ,
      Measure.restrict_smul]
  have h2 : (fun t : ℝ => ((t / ℓ : ℝ) : UnitAddCircle)) =
      (fun t : ℝ => (t : UnitAddCircle)) ∘ fun t : ℝ => t / ℓ := rfl
  rw [h2, ← Measure.map_map AddCircle.measurable_mk' (by fun_prop), h1, Measure.map_smul _
    AddCircle.measurable_mk'.aemeasurable, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  congr 1
  have := (AddCircle.measurePreserving_mk 1 0).map_eq
  rw [zero_add] at this
  rw [this]
  simp [volume, AddCircle.haarAddCircle]

theorem mp_toTorus (hℓ : 0 < ℓ) :
    MeasurePreserving (PerDet.toTorus (d := d) ℓ) (cm d ℓ) (tm d ℓ) := by
  have h1 : MeasurePreserving (fun x : Fin d → ℝ => fun i => ((x i / ℓ : ℝ) : UnitAddCircle))
      (Measure.pi fun _ => volume.restrict (Ico 0 ℓ))
      (Measure.pi fun _ => ENNReal.ofReal ℓ • (volume : Measure UnitAddCircle)) := by
    have : SigmaFinite (ENNReal.ofReal ℓ • (volume : Measure UnitAddCircle)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top |>.toSigmaFinite
    refine measurePreserving_pi _ _ fun i => ⟨?_, map_mk hℓ⟩
    exact AddCircle.measurable_mk'.comp (by fun_prop)
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (cm d ℓ)
      (Measure.pi fun _ => volume.restrict (Ico 0 ℓ)) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    have := (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage
      (s := univ.pi fun _ => Ico 0 ℓ) (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    convert this using 2
    ext x; simp [Geom.cell]
  have h3 : (Measure.pi fun _ : Fin d => ENNReal.ofReal ℓ • (volume : Measure UnitAddCircle)) =
      tm d ℓ := by
    have : SigmaFinite (ENNReal.ofReal ℓ • (volume : Measure UnitAddCircle)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top |>.toSigmaFinite
    refine Measure.pi_eq fun s hs => ?_
    simp [volume_pi_pi, Finset.prod_mul_distrib, ENNReal.ofReal_pow hℓ.le]
  rw [← h3]
  exact h1.comp h2

theorem ofTorus_toTorus_cell (hℓ : 0 < ℓ) {x : Pos d} (hx : x ∈ tcell d ℓ) :
    PerDet.ofTorus ℓ (PerDet.toTorus ℓ x) = x := by
  ext i
  change ℓ * ((AddCircle.equivIco (1 : ℝ) 0 (((x i / ℓ : ℝ) : UnitAddCircle)) :
      Ico (0 : ℝ) (0 + 1)) : ℝ) = x i
  rw [AddCircle.coe_equivIco_mk_apply]
  have h1 := hx i
  have : Int.fract (x i / ℓ) = x i / ℓ :=
    Int.fract_eq_self.2 ⟨div_nonneg h1.1 hℓ.le, (div_lt_one hℓ).2 h1.2⟩
  simp only [div_one, mul_one, this]
  field_simp

theorem toTorus_ofTorus (hℓ : 0 < ℓ) (y : UnitAddTorus (Fin d)) :
    PerDet.toTorus ℓ (PerDet.ofTorus ℓ y) = y := by
  funext i
  change (((ℓ * ((AddCircle.equivIco (1 : ℝ) 0 (y i) : Ico (0 : ℝ) (0 + 1)) : ℝ)) / ℓ : ℝ) :
    UnitAddCircle) = y i
  rw [mul_div_cancel_left₀ _ hℓ.ne']
  exact AddCircle.coe_equivIco

theorem measurableSet_tcell (hℓ : 0 < ℓ) : MeasurableSet (tcell d ℓ) :=
  (isTiling_statementCell hℓ).measurableSet

theorem mp_ofTorus (hℓ : 0 < ℓ) :
    MeasurePreserving (PerDet.ofTorus (d := d) ℓ) (tm d ℓ) (cm d ℓ) := by
  refine ⟨PerDet.measurable_ofTorus ℓ, ?_⟩
  rw [← (mp_toTorus hℓ).map_eq, Measure.map_map (PerDet.measurable_ofTorus ℓ)
    (PerDet.continuous_toTorus ℓ).measurable]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  exact (ae_restrict_iff' (measurableSet_tcell hℓ)).2
    (.of_forall fun x hx => ofTorus_toTorus_cell hℓ hx)

theorem ofReal_ne (hℓ : 0 < ℓ) : ENNReal.ofReal (ℓ ^ d) ≠ 0 := by
  simpa using pow_pos hℓ d

/-- Integrals over the cell are integrals over the torus. -/
theorem integral_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hℓ : 0 < ℓ)
    {F : Pos d → E} (hF : AEStronglyMeasurable F (cm d ℓ)) :
    ∫ x in tcell d ℓ, F x = (ℓ ^ d) • ∫ y : UnitAddTorus (Fin d), F (PerDet.ofTorus ℓ y) := by
  have h1 := mp_ofTorus (d := d) hℓ
  rw [← h1.map_eq] at hF
  change ∫ x, F x ∂(cm d ℓ) = _
  rw [← h1.map_eq, integral_map h1.aemeasurable hF, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem memLp_torus (hℓ : 0 < ℓ) {f : Pos d → ℂ} (hf : MemLp f 2 (cm d ℓ)) :
    MemLp (fun y => f (PerDet.ofTorus ℓ y)) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 := (hf.comp_measurePreserving (mp_ofTorus hℓ)).smul_measure
    (c := (ENNReal.ofReal (ℓ ^ d))⁻¹) (ENNReal.inv_ne_top.2 (ofReal_ne hℓ))
  rwa [smul_smul, ENNReal.inv_mul_cancel (ofReal_ne hℓ) ENNReal.ofReal_ne_top, one_smul] at h1

theorem continuous_pw (ℓ : ℝ) (n : Fin d → ℤ) : Continuous (pw ℓ n) := PerDet.continuous_chr ℓ n

theorem norm_pw (ℓ : ℝ) (n : Fin d → ℤ) (x : Pos d) : ‖pw ℓ n x‖ = 1 := PerDet.norm_chr ℓ n x

theorem mFourier_eq (hℓ : 0 < ℓ) (n : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier n y = pw ℓ n (PerDet.ofTorus ℓ y) := by
  have := PerDet.mFourier_toTorus ℓ n (PerDet.ofTorus ℓ y)
  rwa [toTorus_ofTorus hℓ] at this

/-- The coefficients are those of Mathlib. -/
theorem fco_eq (hℓ : 0 < ℓ) {f : Pos d → ℂ} (hf : AEStronglyMeasurable f (cm d ℓ))
    (n : Fin d → ℤ) :
    fco ℓ f n = UnitAddTorus.mFourierCoeff (fun y => f (PerDet.ofTorus ℓ y)) n := by
  have h1 : AEStronglyMeasurable (fun x => conj (pw ℓ n x) * f x) (cm d ℓ) :=
    (continuous_conj.comp (continuous_pw ℓ n)).aestronglyMeasurable.mul hf
  rw [fco, integral_cell hℓ h1, UnitAddTorus.mFourierCoeff]
  simp_rw [UnitAddTorus.mFourier_neg, mFourier_eq hℓ, smul_eq_mul, real_smul]
  rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (pow_pos hℓ d).ne', ofReal_one, one_mul]

end A1

/-- Parseval's identity for plane waves, for two functions in `L²` of the cell. -/
theorem fco_hasSum (hℓ : 0 < ℓ) {f g : Pos d → ℂ} (hf : MemLp f 2 (volume.restrict (tcell d ℓ)))
    (hg : MemLp g 2 (volume.restrict (tcell d ℓ))) :
    HasSum (fun n => conj (fco ℓ f n) * fco ℓ g n)
      (((ℓ ^ d)⁻¹ : ℝ) * ∫ x in tcell d ℓ, conj (f x) * g x) := by
  have hf' := A1.memLp_torus hℓ hf
  have hg' := A1.memLp_torus hℓ hg
  have h1 := UnitAddTorus.hasSum_prod_mFourierCoeff (hf'.toLp _) (hg'.toLp _)
  have hco : ∀ {u : Pos d → ℂ} (hu : MemLp u 2 (volume.restrict (tcell d ℓ))) (n),
      UnitAddTorus.mFourierCoeff ((A1.memLp_torus hℓ hu).toLp _) n = fco ℓ u n := fun hu n => by
    rw [A1.fco_eq hℓ hu.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [(A1.memLp_torus hℓ hu).coeFn_toLp] with y hy
    rw [hy]
  simp only [hco hf, hco hg] at h1
  convert h1 using 1
  have h4 : AEStronglyMeasurable (fun x => conj (f x) * g x) (A1.cm d ℓ) :=
    (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul hg.aestronglyMeasurable
  rw [A1.integral_cell hℓ h4, real_smul,
    ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (pow_pos hℓ d).ne', ofReal_one, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with y h2 h3
  rw [h2, h3]

/-- Parseval's identity for the norms. -/
theorem fco_hasSum_sq (hℓ : 0 < ℓ) {f : Pos d → ℂ}
    (hf : MemLp f 2 (volume.restrict (tcell d ℓ))) :
    HasSum (fun n => ‖fco ℓ f n‖ ^ 2) ((ℓ ^ d)⁻¹ * ∫ x in tcell d ℓ, ‖f x‖ ^ 2) := by
  have h1 := fco_hasSum hℓ hf hf
  have h2 : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h2] at h1
  rw [integral_complex_ofReal, ← ofReal_mul] at h1
  exact_mod_cast h1

/-- The plane waves are orthogonal: `∫_cell conj(e_n) e_m = ℓ^d δ_{nm}`. -/
theorem integral_pw_mul (hℓ : 0 < ℓ) (n m : Fin d → ℤ) :
    ∫ x in tcell d ℓ, conj (pw ℓ n x) * pw ℓ m x = if n = m then ((ℓ ^ d : ℝ) : ℂ) else 0 := by
  have h1 : Continuous fun x : Pos d => conj (pw ℓ n x) * pw ℓ m x :=
    (continuous_conj.comp (A1.continuous_pw ℓ n)).mul (A1.continuous_pw ℓ m)
  have h2 := orthonormal_iff_ite.1 (UnitAddTorus.orthonormal_mFourier (d := Fin d)) n m
  simp only [ContinuousMap.inner_toLp] at h2
  rw [A1.integral_cell hℓ h1.aestronglyMeasurable]
  simp_rw [← A1.mFourier_eq hℓ, real_smul, mul_comm (conj _)]
  rw [h2]
  split_ifs <;> simp

namespace A1

/-! ## 2. Continuous functions, derivatives and integration by parts -/

section Tools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isFiniteMeasure_cm (d : ℕ) (ℓ : ℝ) : IsFiniteMeasure (cm d ℓ) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (Loc.isBounded_geomCell ℓ).measure_lt_top⟩

omit [NormedSpace ℝ E] in
theorem exists_bound {f : Pos d → E} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ tcell d ℓ, ‖f x‖ ≤ C := by
  have h1 := (Loc.isBounded_geomCell (d := d) ℓ).isCompact_closure
  obtain ⟨C, hC⟩ := h1.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x (subset_closure hx)).trans (le_max_left _ _)⟩

omit [NormedSpace ℝ E] in
theorem memLp_cont (hℓ : 0 < ℓ) {f : Pos d → E} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (cm d ℓ) := by
  have := isFiniteMeasure_cm d ℓ
  obtain ⟨C, -, hC⟩ := exists_bound (ℓ := ℓ) hf
  exact .of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_tcell hℓ)).2 (.of_forall hC))

omit [NormedSpace ℝ E] in
theorem intg (hℓ : 0 < ℓ) {f : Pos d → E} (hf : Continuous f) : Integrable f (cm d ℓ) :=
  memLp_one_iff_integrable.1 (memLp_cont hℓ hf 1)

/-- The derivatives of a periodic function are periodic. -/
theorem per_fderiv {f : Pos d → E} (hp : Geom.Invariant f (.periodic ℓ)) (e : Pos d) :
    Geom.Invariant (fun x => fderiv ℝ f x e) (.periodic ℓ) := fun k x => by
  have h1 : fderiv ℝ f (x + latticeVec ℓ k) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right]
    congr 1; funext y; exact hp k y
  simp only [h1]

theorem contDiff_dir {f : Pos d → E} {m : ℕ} (hf : ContDiff ℝ (m + 1) f) (e : Pos d) :
    ContDiff ℝ m fun x => fderiv ℝ f x e :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem contDiff_dir_top {f : Pos d → E} (hf : ContDiff ℝ ∞ f) (e : Pos d) :
    ContDiff ℝ ∞ fun x => fderiv ℝ f x e :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- `∫_cell ∂_e F = 0` for periodic `C¹` functions with complex values. -/
theorem integral_dir (hℓ : 0 < ℓ) {F : Pos d → ℂ} (hF : ContDiff ℝ 1 F)
    (hp : Geom.Invariant F (.periodic ℓ)) (e : Pos d) :
    ∫ x in tcell d ℓ, fderiv ℝ F x e = 0 := by
  have hQ := isTiling_statementCell (d := d) hℓ
  have hb := Loc.isBounded_geomCell (d := d) ℓ
  have hi : Integrable (fun x => fderiv ℝ F x e) (cm d ℓ) :=
    intg hℓ ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hd : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    (hF.differentiable (by simp) x).hasFDerivAt
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (∫ x in tcell d ℓ, fderiv ℝ F x e) = 0 := fun L => by
    have h1 := Op.Cell.integral_fderiv_eq_zero hQ hb (F := fun x => L (F x))
      (fun a x => congrArg L (hp a x)) (L.contDiff.comp hF) e
    have h2 : ∀ x, fderiv ℝ (fun x => L (F x)) x e = L (fderiv ℝ F x e) := fun x => by
      have h3 : HasFDerivAt (fun x => L (F x)) (L.comp (fderiv ℝ F x)) x :=
        L.hasFDerivAt.comp x (hd x)
      rw [h3.fderiv]; rfl
    simp_rw [h2] at h1
    rwa [L.integral_comp_comm hi] at h1
  exact Complex.ext (key reCLM) (key imCLM)

theorem laplacian_eq {f : Pos d → ℂ} (hf : ContDiff ℝ 2 f) (x : Pos d) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (eb i)) x (eb i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

theorem continuous_laplacian {f : Pos d → ℂ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have h1 : Δ f = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (eb i)) x (eb i) :=
    funext (laplacian_eq hf)
  rw [h1]
  exact continuous_finsetSum _ fun i _ =>
    (contDiff_dir (m := 0) (contDiff_dir (m := 1) hf (eb i)) (eb i)).continuous

end Tools

/-! ### The plane waves -/

/-- The linear function `2πi n·x/ℓ`. -/
noncomputable def lin (ℓ : ℝ) (n : Fin d → ℤ) : Pos d →L[ℝ] ℂ :=
  ∑ i, ((2 * Real.pi * (n i / ℓ) : ℝ) : ℂ) • I • (ofRealCLM.comp (EuclideanSpace.proj i))

theorem lin_apply (ℓ : ℝ) (n : Fin d → ℤ) (x : Pos d) :
    lin ℓ n x = 2 * Real.pi * I * ((∑ i, (n i : ℝ) * (x i / ℓ) : ℝ) : ℂ) := by
  simp only [lin, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * (I * ((x i : ℝ) : ℂ)) = _
  push_cast; ring

theorem lin_eb (ℓ : ℝ) (n : Fin d → ℤ) (i : Fin d) :
    lin ℓ n (eb i) = 2 * Real.pi * I * (n i / ℓ : ℝ) := by
  rw [lin_apply]
  simp [div_eq_mul_inv]

theorem pw_eq (ℓ : ℝ) (n : Fin d → ℤ) (x : Pos d) : pw ℓ n x = cexp (lin ℓ n x) := by
  rw [lin_apply, pw]

theorem hasFDerivAt_pw (ℓ : ℝ) (n : Fin d → ℤ) (x : Pos d) :
    HasFDerivAt (pw ℓ n) (pw ℓ n x • lin ℓ n) x := by
  have h1 : pw (d := d) ℓ n = fun x => cexp (lin ℓ n x) := funext (pw_eq ℓ n)
  rw [h1]
  exact (lin ℓ n).hasFDerivAt.cexp

theorem contDiff_pw (ℓ : ℝ) (n : Fin d → ℤ) {m : ℕ∞} : ContDiff ℝ m (pw (d := d) ℓ n) := by
  have h1 : pw (d := d) ℓ n = fun x => cexp (lin ℓ n x) := funext (pw_eq ℓ n)
  rw [h1]
  exact (lin ℓ n).contDiff.cexp

theorem conj_pw (ℓ : ℝ) (n : Fin d → ℤ) (x : Pos d) : conj (pw ℓ n x) = pw ℓ (-n) x := by
  simp only [pw, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal, map_ofNat]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ofReal_neg]
  ring

theorem pw_add (ℓ : ℝ) (n m : Fin d → ℤ) (x : Pos d) :
    pw ℓ (n + m) x = pw ℓ n x * pw ℓ m x := by
  simp only [pw, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, ofReal_add]
  ring

theorem per_pw (hℓ : 0 < ℓ) (n : Fin d → ℤ) : Geom.Invariant (pw ℓ n) (.periodic ℓ) := fun k x => by
  have h1 : PerDet.toTorus ℓ (x + latticeVec ℓ k) = PerDet.toTorus ℓ x := by
    funext i
    change (((x i + ℓ * (k i : ℝ)) / ℓ : ℝ) : UnitAddCircle) = ((x i / ℓ : ℝ) : UnitAddCircle)
    rw [add_div, mul_div_cancel_left₀ _ hℓ.ne', AddCircle.coe_add]
    have : ((k i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨k i, by simp⟩
    rw [this, add_zero]
  have h2 := PerDet.mFourier_toTorus ℓ n
  change PerDet.chr ℓ n _ = PerDet.chr ℓ n x
  rw [← h2, ← h2, h1]

end A1

/-- The coefficients of a derivative of a periodic `C¹` function (integration by parts). -/
theorem fco_fderiv (hℓ : 0 < ℓ) {f : Pos d → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Geom.Invariant f (.periodic ℓ)) (i : Fin d) (n : Fin d → ℤ) :
    fco ℓ (fun x => fderiv ℝ f x (eb i)) n = 2 * Real.pi * I * (n i / ℓ : ℝ) * fco ℓ f n := by
  have h1 : ∀ x, fderiv ℝ (fun x => pw ℓ (-n) x * f x) x (eb i) =
      pw ℓ (-n) x * fderiv ℝ f x (eb i) - 2 * Real.pi * I * (n i / ℓ : ℝ) * (pw ℓ (-n) x * f x) :=
    fun x => by
      have h2 := (A1.hasFDerivAt_pw ℓ (-n) x).mul (hf.differentiable (by simp) x).hasFDerivAt
      rw [show (fun x => pw ℓ (-n) x * f x) = pw ℓ (-n) * f from rfl, h2.fderiv]
      simp only [add_apply, smul_apply, A1.lin_eb, smul_eq_mul, Pi.neg_apply, Int.cast_neg]
      push_cast; ring
  have h2 := A1.integral_dir hℓ ((A1.contDiff_pw ℓ (-n)).mul hf)
    (fun k x => by simp only [A1.per_pw hℓ (-n) k x, hp k x]) (eb i)
  simp_rw [h1] at h2
  have c1 := A1.continuous_pw (d := d) ℓ (-n)
  rw [integral_sub, integral_const_mul, sub_eq_zero] at h2
  · simp only [fco, A1.conj_pw]
    rw [h2]; ring
  · exact A1.intg hℓ (c1.mul (A1.contDiff_dir (m := 0) (by simpa using hf) _).continuous)
  · exact A1.intg hℓ (continuous_const.mul (c1.mul hf.continuous))

/-- The coefficients of the Laplacian. -/
theorem fco_lapl (hℓ : 0 < ℓ) {f : Pos d → ℂ} (hf : ContDiff ℝ 2 f)
    (hp : Geom.Invariant f (.periodic ℓ)) (n : Fin d → ℤ) :
    fco ℓ (Δ f) n = -(nsq ℓ n : ℂ) * fco ℓ f n := by
  have c1 : ∀ i : Fin d, ContDiff ℝ 1 fun x => fderiv ℝ f x (eb i) := fun i =>
    A1.contDiff_dir (m := 1) hf _
  have h1 : fco ℓ (Δ f) n =
      ∑ i, fco ℓ (fun x => fderiv ℝ (fun y => fderiv ℝ f y (eb i)) x (eb i)) n := by
    simp only [fco, A1.laplacian_eq hf, Finset.mul_sum]
    rw [integral_finsetSum, Finset.mul_sum]
    intro i _
    exact A1.intg hℓ ((continuous_conj.comp (A1.continuous_pw ℓ n)).mul
      (A1.contDiff_dir (m := 0) (c1 i) _).continuous)
  rw [h1]
  have h2 : ∀ i : Fin d, fco ℓ (fun x => fderiv ℝ (fun y => fderiv ℝ f y (eb i)) x (eb i)) n =
      -(((2 * Real.pi / ℓ) ^ 2 * (n i : ℝ) ^ 2 : ℝ) : ℂ) * fco ℓ f n := fun i => by
    rw [fco_fderiv hℓ (c1 i) (A1.per_fderiv hp _), fco_fderiv hℓ (hf.of_le (by norm_num)) hp]
    push_cast
    linear_combination (norm := ring_nf) (2 * Real.pi / ℓ * n i : ℂ) ^ 2 * fco ℓ f n * I_sq
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, Finset.sum_neg_distrib, nsq,
    Finset.mul_sum, ofReal_sum]

/-- Green's formula on the cell. -/
theorem integral_lapl_mul (hℓ : 0 < ℓ) {f g : Pos d → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hfp : Geom.Invariant f (.periodic ℓ))
    (hgp : Geom.Invariant g (.periodic ℓ)) :
    ∫ x in tcell d ℓ, conj (Δ f x) * g x = ∫ x in tcell d ℓ, conj (f x) * Δ g x ∧
    ∫ x in tcell d ℓ, conj (f x) * Δ g x =
      -∫ x in tcell d ℓ, ∑ a, conj (fderiv ℝ f x (eb a)) * fderiv ℝ g x (eb a) := by
  have ml {u : Pos d → ℂ} (hu : Continuous u) := A1.memLp_cont hℓ hu 2
  have hc : (((ℓ ^ d)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.2 (pow_pos hℓ d)).ne'
  have c1 : ∀ i : Fin d, Continuous fun x => fderiv ℝ f x (eb i) := fun i =>
    (A1.contDiff_dir (m := 1) hf _).continuous
  have c2 : ∀ i : Fin d, Continuous fun x => fderiv ℝ g x (eb i) := fun i =>
    (A1.contDiff_dir (m := 1) hg _).continuous
  have h1 := fco_hasSum hℓ (ml (A1.continuous_laplacian hf)) (ml hg.continuous)
  have h2 := fco_hasSum hℓ (ml hf.continuous) (ml (A1.continuous_laplacian hg))
  have h3 := hasSum_sum (s := Finset.univ) fun (i : Fin d) _ =>
    fco_hasSum hℓ (ml (c1 i)) (ml (c2 i))
  simp_rw [fco_lapl hℓ hf hfp, fco_lapl hℓ hg hgp, map_mul, map_neg, conj_ofReal] at h1 h2
  simp_rw [fco_fderiv hℓ (hf.of_le (by norm_num)) hfp, fco_fderiv hℓ (hg.of_le (by norm_num)) hgp]
    at h3
  constructor
  · refine mul_left_cancel₀ hc (h1.unique (h2.congr_fun fun n => ?_))
    ring
  · refine mul_left_cancel₀ hc (h2.unique ?_)
    have c3 : ∀ i : Fin d, Continuous fun x =>
        conj (fderiv ℝ f x (eb i)) * fderiv ℝ g x (eb i) := fun i =>
      (continuous_conj.comp (c1 i)).mul (c2 i)
    rw [integral_finsetSum _ fun i _ => A1.intg hℓ (c3 i), mul_neg, Finset.mul_sum]
    refine h3.neg.congr_fun fun n => ?_
    simp only [nsq, map_mul, conj_I, conj_ofReal, map_ofNat, Finset.mul_sum, ofReal_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    linear_combination (norm := ring_nf)
      -(2 * Real.pi / ℓ * n i : ℂ) ^ 2 * conj (fco ℓ f n) * fco ℓ g n * I_sq

namespace A1

/-! ## 3. Weights and series -/

theorem one_le_wn (n : Fin d → ℤ) : 1 ≤ wn n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem wn_pos (n : Fin d → ℤ) : 0 < wn n := one_pos.trans_le (one_le_wn n)

theorem wn_neg (n : Fin d → ℤ) : wn (-n) = wn n := by simp [wn]

theorem wn_add_le (n m : Fin d → ℤ) : wn (n + m) ≤ wn n * wn m := by
  have h1 : ∑ i, |((n + m) i : ℝ)| ≤ ∑ i, |(n i : ℝ)| + ∑ i, |(m i : ℝ)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    exact abs_add_le _ _
  have h2 : 0 ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ ∑ i, |(m i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [wn]
  nlinarith [mul_nonneg h2 h3]

/-- The sum over `ℤ^d` of a product. -/
theorem tsum_prod_pow (g : ℤ → ℝ≥0∞) :
    ∀ d : ℕ, ∑' n : Fin d → ℤ, ∏ i, g (n i) = (∑' k, g k) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).tsum_eq, tsum_prod', pow_succ',
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [← tsum_prod_pow g d, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- `∑_n (1+∑|n_i|)^{-2d}` is finite. -/
theorem tsum_wn_lt_top (d : ℕ) :
    ∑' n : Fin d → ℤ, ENNReal.ofReal ((wn n ^ (2 * d))⁻¹) < ⊤ := by
  have h1 : ∑' k : ℤ, ENNReal.ofReal (((1 + |(k : ℝ)|) ^ 2)⁻¹) < ⊤ := by
    have h2 : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
      have h3 : Summable fun k : ℤ => |(k : ℝ)| ^ (-2 : ℝ) :=
        Real.summable_abs_int_rpow (by norm_num)
      refine Summable.of_norm_bounded_eventually h3 ?_
      have : ({0} : Set ℤ)ᶜ ∈ (cofinite : Filter ℤ) := (finite_singleton 0).compl_mem_cofinite
      filter_upwards [this] with k hk
      have hk' : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _), Real.rpow_two]
      gcongr
      linarith
    exact h2.tsum_ofReal_lt_top
  refine lt_of_le_of_lt (tsum_le_tsum fun n => ?_)
    ((tsum_prod_pow _ d).trans_lt (ENNReal.pow_lt_top h1))
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.prod_inv_distrib, Finset.prod_pow, pow_mul']
  refine inv_anti₀ (pow_pos (Finset.prod_pos fun i _ => by positivity) 2) ?_
  gcongr
  calc ∏ i, (1 + |(n i : ℝ)|) ≤ ∏ _i : Fin d, wn n := by
        gcongr with i _
        exact (add_le_add_iff_left 1).2
          (Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i))
    _ = wn n ^ d := by simp

theorem summable_wn (d : ℕ) : Summable fun n : Fin d → ℤ => (wn n ^ (2 * d))⁻¹ := by
  have h1 := ENNReal.summable_toReal (tsum_wn_lt_top d).ne
  refine h1.congr fun n => ?_
  exact ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (wn_pos n).le _))

theorem summable_of_rapid {c : (Fin d → ℤ) → ℂ} (hc : RapidCo c) (N : ℕ) :
    Summable fun n => wn n ^ N * ‖c n‖ := by
  obtain ⟨C, hC⟩ := hc (N + 2 * d)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (wn_pos n).le _) (norm_nonneg _)) (fun n => ?_)
    ((summable_wn d).mul_left C)
  have h1 : 0 < wn n ^ (2 * d) := pow_pos (wn_pos n) _
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  calc _ = wn n ^ (N + 2 * d) * ‖c n‖ := by ring
    _ ≤ C := hC n

theorem norm_lin_le (hℓ : 0 < ℓ) (n : Fin d → ℤ) : ‖lin ℓ n‖ ≤ 2 * Real.pi / ℓ * wn n := by
  have h0 : 0 ≤ 2 * Real.pi / ℓ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h0 (wn_pos n).le) fun x => ?_
  have h1 : |∑ i, (n i : ℝ) * (x i / ℓ)| ≤ (∑ i, |(n i : ℝ)|) * (‖x‖ / ℓ) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_div, abs_of_pos hℓ]
    gcongr
    exact PiLp.norm_apply_le x i
  rw [lin_apply, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs]
  calc 2 * Real.pi * |∑ i, (n i : ℝ) * (x i / ℓ)|
      ≤ 2 * Real.pi * ((∑ i, |(n i : ℝ)|) * (‖x‖ / ℓ)) := by gcongr
    _ ≤ 2 * Real.pi * (wn n * (‖x‖ / ℓ)) := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
    _ = 2 * Real.pi / ℓ * wn n * ‖x‖ := by ring

/-- `|D^k e^{2πi n·x/ℓ}| ≤ (2π(1+∑|n_i|)/ℓ)^k`. -/
theorem norm_iteratedFDeriv_pw_le (hℓ : 0 < ℓ) (n : Fin d → ℤ) :
    ∀ (k : ℕ) (x : Pos d), ‖iteratedFDeriv ℝ k (pw ℓ n) x‖ ≤ (2 * Real.pi / ℓ * wn n) ^ k
  | 0, x => by rw [norm_iteratedFDeriv_zero, norm_pw, pow_zero]
  | k + 1, x => by
    have h1 : fderiv ℝ (pw ℓ n) =
        (ContinuousLinearMap.toSpanSingleton ℂ (lin (d := d) ℓ n)).restrictScalars ℝ ∘ pw ℓ n := by
      funext y; exact (hasFDerivAt_pw ℓ n y).fderiv
    have h2 : ‖(ContinuousLinearMap.toSpanSingleton ℂ (lin (d := d) ℓ n)).restrictScalars ℝ‖ ≤
        2 * Real.pi / ℓ * wn n := by
      rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
      exact norm_lin_le hℓ n
    rw [← norm_iteratedFDeriv_fderiv, h1, pow_succ']
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
      (contDiff_pw ℓ n (m := k)).contDiffAt le_rfl).trans ?_
    have h0 : 0 ≤ 2 * Real.pi / ℓ * wn n := mul_nonneg (by positivity) (wn_pos n).le
    gcongr
    exact norm_iteratedFDeriv_pw_le hℓ n k x

/-- The bound for the derivatives of one term. -/
theorem norm_iteratedFDeriv_term_le (hℓ : 0 < ℓ) (c : (Fin d → ℤ) → ℂ) (k : ℕ) (n : Fin d → ℤ)
    (x : Pos d) : ‖iteratedFDeriv ℝ k (fun x => c n * pw ℓ n x) x‖ ≤
      (2 * Real.pi / ℓ) ^ k * (wn n ^ k * ‖c n‖) := by
  have h1 : (fun x => c n * pw ℓ n x) = c n • pw ℓ n := rfl
  rw [h1, iteratedFDeriv_const_smul_apply (contDiff_pw ℓ n (m := k)).contDiffAt, norm_smul]
  calc ‖c n‖ * _ ≤ ‖c n‖ * (2 * Real.pi / ℓ * wn n) ^ k := by
        gcongr; exact norm_iteratedFDeriv_pw_le hℓ n k x
    _ = _ := by rw [mul_pow]; ring

theorem contDiff_term (c : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    ContDiff ℝ ∞ (fun x => c n * pw ℓ n x) := contDiff_const.mul (contDiff_pw ℓ n)

/-- Termwise differentiation. -/
theorem iteratedFDeriv_fser (hℓ : 0 < ℓ) {c : (Fin d → ℤ) → ℂ} (hc : RapidCo c) (k : ℕ)
    (x : Pos d) : iteratedFDeriv ℝ k (fun x => ∑' n, c n * pw ℓ n x) x =
      ∑' n, iteratedFDeriv ℝ k (fun x => c n * pw ℓ n x) x :=
  iteratedFDeriv_tsum_apply (N := ⊤) (contDiff_term c)
    (fun k _ => (summable_of_rapid hc k).mul_left ((2 * Real.pi / ℓ) ^ k))
    (fun k n x _ => norm_iteratedFDeriv_term_le hℓ c k n x) le_top x

theorem norm_fco_le (hℓ : 0 < ℓ) (f : Pos d → ℂ) :
    ∃ C, ∀ n, ‖fco ℓ f n‖ ≤ C := by
  refine ⟨(ℓ ^ d)⁻¹ * ∫ x in tcell d ℓ, ‖f x‖, fun n => ?_⟩
  rw [fco, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [norm_pw]

theorem fco_rapid_aux (hℓ : 0 < ℓ) (N : ℕ) : ∀ {f : Pos d → ℂ}, ContDiff ℝ ∞ f →
    Geom.Invariant f (.periodic ℓ) → ∃ C, ∀ n, wn n ^ N * ‖fco ℓ f n‖ ≤ C := by
  induction N with
  | zero =>
    intro f _ _
    obtain ⟨C, hC⟩ := norm_fco_le hℓ f
    exact ⟨C, fun n => by simpa using hC n⟩
  | succ N ih =>
    intro f hf hp
    obtain ⟨C, hC⟩ := ih hf hp
    choose D hD using fun i : Fin d => ih (contDiff_dir_top hf (eb i)) (per_fderiv hp (eb i))
    refine ⟨C + ∑ i, ℓ / (2 * Real.pi) * D i, fun n => ?_⟩
    have h1 : ∀ i, |(n i : ℝ)| * ‖fco ℓ f n‖ =
        ℓ / (2 * Real.pi) * ‖fco ℓ (fun x => fderiv ℝ f x (eb i)) n‖ := fun i => by
      rw [fco_fderiv hℓ (hf.of_le (by simp)) hp, norm_mul, norm_mul, norm_mul, norm_mul, norm_I,
        Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, abs_div, abs_of_pos hℓ]
      have := Real.pi_pos
      field_simp
    calc wn n ^ (N + 1) * ‖fco ℓ f n‖
        = wn n ^ N * ‖fco ℓ f n‖ + ∑ i, wn n ^ N * (|(n i : ℝ)| * ‖fco ℓ f n‖) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, pow_succ]
          nth_rw 2 [wn]
          ring
      _ ≤ _ := by
          refine add_le_add (hC n) (Finset.sum_le_sum fun i _ => ?_)
          rw [h1 i]
          calc _ = ℓ / (2 * Real.pi) *
                (wn n ^ N * ‖fco ℓ (fun x => fderiv ℝ f x (eb i)) n‖) := by ring
            _ ≤ _ := by
                have := Real.pi_pos
                gcongr; exact hD i n

theorem intg_pw_mul {f : Pos d → ℂ} (hf : MemLp f 2 (cm d ℓ)) (n : Fin d → ℤ) :
    Integrable (fun x => conj (pw ℓ n x) * f x) (cm d ℓ) := by
  have := isFiniteMeasure_cm d ℓ
  refine (hf.integrable (by norm_num)).bdd_mul (c := 1)
    (continuous_conj.comp (continuous_pw ℓ n)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [RCLike.norm_conj, norm_pw]

theorem fco_sub {f g : Pos d → ℂ} (hf : MemLp f 2 (cm d ℓ)) (hg : MemLp g 2 (cm d ℓ))
    (n : Fin d → ℤ) : fco ℓ (f - g) n = fco ℓ f n - fco ℓ g n := by
  simp only [fco, Pi.sub_apply, mul_sub]
  rw [integral_sub (intg_pw_mul hf n) (intg_pw_mul hg n), mul_sub]

/-- Continuous periodic functions that agree almost everywhere on the cell are equal. -/
theorem eq_of_ae (hℓ : 0 < ℓ) {f g : Pos d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfp : Geom.Invariant f (.periodic ℓ)) (hgp : Geom.Invariant g (.periodic ℓ))
    (h : f =ᵐ[cm d ℓ] g) : f = g := by
  have hQ := isTiling_iff_loc.1 (isTiling_statementCell (d := d) hℓ)
  refine (Continuous.ae_eq_iff_eq volume hf hg).1 ?_
  have h1 : ∫⁻ x, ‖f x - g x‖ₑ = 0 := by
    rw [hQ.lintegral_eq]
    simp only [tsum_eq_zero_iff]
    intro a
    have h2 : ∀ x, ‖f (x + latt ℓ a) - g (x + latt ℓ a)‖ₑ = ‖f x - g x‖ₑ := fun x => by
      have e1 : f (x + latt ℓ a) = f x := hfp a x
      have e2 : g (x + latt ℓ a) = g x := hgp a x
      rw [e1, e2]
    simp only [h2]
    refine (lintegral_eq_zero_iff (hf.sub hg).measurable.eNorm).2 ?_
    filter_upwards [h] with x hx
    simp [hx]
  filter_upwards [(lintegral_eq_zero_iff (hf.sub hg).measurable.eNorm).1 h1] with x hx
  simpa [sub_eq_zero] using hx

end A1

/-- The coefficients of a smooth periodic function decrease rapidly. -/
theorem fco_rapid (hℓ : 0 < ℓ) {f : Pos d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Geom.Invariant f (.periodic ℓ)) : RapidCo (fco ℓ f) :=
  fun N => A1.fco_rapid_aux hℓ N hf hp

/-- A series of plane waves with rapidly decreasing coefficients is a smooth periodic function with
these coefficients; it can be differentiated term by term. -/
theorem contDiff_fser (hℓ : 0 < ℓ) {c : (Fin d → ℤ) → ℂ} (hc : RapidCo c) :
    ContDiff ℝ ∞ (fun x : Pos d => ∑' n, c n * pw ℓ n x) ∧
    Geom.Invariant (fun x : Pos d => ∑' n, c n * pw ℓ n x) (.periodic ℓ) ∧
    (∀ x : Pos d, Summable fun n => c n * pw ℓ n x) ∧
    ∀ n, fco ℓ (fun x : Pos d => ∑' m, c m * pw ℓ m x) n = c n := by
  have s0 : Summable fun n => ‖c n‖ := by simpa using A1.summable_of_rapid hc 0
  have hn : ∀ (m) (x : Pos d), ‖c m * pw ℓ m x‖ = ‖c m‖ := fun m x => by
    rw [norm_mul, A1.norm_pw, mul_one]
  refine ⟨?_, fun k x => ?_, fun x => ?_, fun n => ?_⟩
  · exact contDiff_tsum (N := ⊤) (A1.contDiff_term c)
      (fun k _ => (A1.summable_of_rapid hc k).mul_left ((2 * Real.pi / ℓ) ^ k))
      fun k n x _ => A1.norm_iteratedFDeriv_term_le hℓ c k n x
  · exact tsum_congr fun n => by rw [A1.per_pw hℓ n k x]
  · exact .of_norm (by simpa only [hn] using s0)
  · have := A1.isFiniteMeasure_cm d ℓ
    have h1 := hasSum_integral_of_summable_integral_norm (μ := A1.cm d ℓ)
      (F := fun m x => conj (pw ℓ n x) * (c m * pw ℓ m x)) (fun m =>
        A1.intg hℓ ((continuous_conj.comp (A1.continuous_pw ℓ n)).mul
          (continuous_const.mul (A1.continuous_pw ℓ m)))) (by
        simp only [norm_mul, RCLike.norm_conj, A1.norm_pw, one_mul, mul_one, integral_const]
        exact s0.const_smul _)
    have h2 : ∀ m, ∫ x in tcell d ℓ, conj (pw ℓ n x) * (c m * pw ℓ m x) =
        if m = n then ((ℓ ^ d : ℝ) : ℂ) * c n else 0 := fun m => by
      simp_rw [mul_left_comm (conj _)]
      rw [integral_const_mul, integral_pw_mul hℓ]
      split_ifs with h3 h4 h4
      · rw [h4, mul_comm]
      · exact absurd h3.symm h4
      · exact absurd h4.symm h3
      · rw [mul_zero]
    simp only [h2, tsum_mul_left] at h1
    rw [fco, h1.unique (hasSum_ite_eq n _), ← mul_assoc, ← ofReal_mul,
      inv_mul_cancel₀ (pow_pos hℓ d).ne', ofReal_one, one_mul]

/-- A function in `L²` of the cell with rapidly decreasing coefficients is almost everywhere equal
to the smooth sum of its Fourier series. -/
theorem ae_eq_fser (hℓ : 0 < ℓ) {f : Pos d → ℂ} (hf : MemLp f 2 (volume.restrict (tcell d ℓ)))
    (hc : RapidCo (fco ℓ f)) :
    f =ᵐ[volume.restrict (tcell d ℓ)] fun x => ∑' n, fco ℓ f n * pw ℓ n x := by
  obtain ⟨h1, -, -, h2⟩ := contDiff_fser hℓ hc
  set g : Pos d → ℂ := fun x => ∑' n, fco ℓ f n * pw ℓ n x with hg
  have hg2 : MemLp g 2 (volume.restrict (tcell d ℓ)) := A1.memLp_cont hℓ h1.continuous 2
  have h3 := fco_hasSum_sq hℓ (hf.sub hg2)
  have h4 : ∀ n, fco ℓ (f - g) n = 0 := fun n => by
    rw [A1.fco_sub hf hg2, h2, sub_self]
  simp only [h4, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
  have h5 := (mul_eq_zero.1 (h3.unique hasSum_zero)).resolve_left (inv_pos.2 (pow_pos hℓ d)).ne'
  have h6 : Integrable (fun x => ‖(f - g) x‖ ^ 2) (volume.restrict (tcell d ℓ)) :=
    (hf.sub hg2).integrable_norm_pow (by norm_num)
  have h7 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) h6).1 h5
  filter_upwards [h7] with x hx
  simpa [sub_eq_zero] using hx

/-- A smooth periodic function is the sum of its Fourier series. -/
theorem hasSum_fser (hℓ : 0 < ℓ) {f : Pos d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Geom.Invariant f (.periodic ℓ)) (x : Pos d) :
    HasSum (fun n => fco ℓ f n * pw ℓ n x) (f x) := by
  have hc := fco_rapid hℓ hf hp
  obtain ⟨h1, h2, h3, -⟩ := contDiff_fser hℓ hc
  have h4 := ae_eq_fser hℓ (A1.memLp_cont hℓ hf.continuous 2) hc
  have h5 := A1.eq_of_ae hℓ hf.continuous h1.continuous hp h2 h4
  rw [congrFun h5 x]
  exact (h3 x).hasSum

end NextOrder.OneTheorem.Upper
