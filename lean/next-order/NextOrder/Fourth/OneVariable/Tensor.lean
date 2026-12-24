module

public import NextOrder.Assembly.Calculus
public import Kinetic.Upper.Facts

/-!
# Tensor products `f(x_i) w(x')` on `ℝ^{n+1}`

The product `tensL i f w` in `L²`, its Fourier transform, and Fourier multipliers that act on the
two factors.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform
open Kinetic (Pos fourierMul mulFn)
open scoped InnerProductSpace ComplexConjugate Real ENNReal SchwartzMap

namespace NextOrder.Fourth.OV

variable {n : ℕ}

/-- `x = (x_i, x')`. -/
def spl (i : Fin (n+1)) (x : Pos (n+1)) : ℝ × Pos n :=
  (x i, WithLp.toLp 2 fun j => x (i.succAbove j))

theorem measurePreserving_spl (i : Fin (n+1)) :
    MeasurePreserving (spl i) (volume : Measure (Pos (n+1))) (volume : Measure (ℝ × Pos n)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (n+1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have h3 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2 : (Fin n → ℝ) → Pos n))
      volume volume := (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin n))
  exact h3.comp (h2.comp h1)

theorem measurable_spl (i : Fin (n+1)) : Measurable (spl i) := (measurePreserving_spl i).measurable

/-- The inverse of `spl`. -/
def unspl (i : Fin (n+1)) (y : ℝ × Pos n) : Pos (n+1) := WithLp.toLp 2 (i.insertNth y.1 y.2)

theorem spl_unspl (i : Fin (n+1)) (y : ℝ × Pos n) : spl i (unspl i y) = y := by
  refine Prod.ext ?_ ?_
  · simp [spl, unspl]
  · ext j; simp [spl, unspl]

theorem unspl_spl (i : Fin (n+1)) (x : Pos (n+1)) : unspl i (spl i x) = x := by
  ext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [spl, unspl]

theorem measurableEmbedding_spl (i : Fin (n+1)) : MeasurableEmbedding (spl i) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := unspl i) (measurable_spl i) ?_ ?_
    (unspl_spl i)
  · rw [Function.Surjective.range_eq fun y => ⟨_, spl_unspl i y⟩]; exact .univ
  · have h1 : Measurable fun y : ℝ × Pos n =>
        (i.insertNth y.1 (y.2 : Fin n → ℝ) : Fin (n+1) → ℝ) := by
      refine measurable_pi_iff.2 fun j => ?_
      refine Fin.succAboveCases i ?_ (fun j => ?_) j
      · simpa using measurable_fst
      · simpa using (by fun_prop : Continuous fun y : ℝ × Pos n => y.2 j).measurable
    exact (PiLp.volume_preserving_toLp (Fin (n+1))).measurable.comp h1

/-- `f(x_i) w(x')`. -/
def tens (i : Fin (n+1)) (f : ℝ → ℂ) (w : Pos n → ℂ) (x : Pos (n+1)) : ℂ :=
  f (spl i x).1 * w (spl i x).2

theorem integral_tens (i : Fin (n+1)) (f : ℝ → ℂ) (w : Pos n → ℂ) :
    ∫ x, tens i f w x = (∫ t, f t) * ∫ y, w y := by
  rw [← integral_prod_mul]
  exact (measurePreserving_spl i).integral_comp (measurableEmbedding_spl i)
    fun y : ℝ × Pos n => f y.1 * w y.2

theorem integrable_tens (i : Fin (n+1)) {f : ℝ → ℂ} {w : Pos n → ℂ} (hf : Integrable f)
    (hw : Integrable w) : Integrable (tens i f w) :=
  (measurePreserving_spl i).integrable_comp_of_integrable (hf.mul_prod hw)

theorem memLp_tens (i : Fin (n+1)) {f : ℝ → ℂ} {w : Pos n → ℂ} (hf : MemLp f 2) (hw : MemLp w 2) :
    MemLp (tens i f w) 2 := by
  have h1 : AEStronglyMeasurable (fun y : ℝ × Pos n => f y.1 * w y.2) volume :=
    hf.aestronglyMeasurable.comp_fst.mul hw.aestronglyMeasurable.comp_snd
  have h2 := h1.comp_measurePreserving (measurePreserving_spl i)
  refine (memLp_two_iff_integrable_sq_norm h2).2 ?_
  have h3 := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).mul_prod
    ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw)
  refine ((measurePreserving_spl i).integrable_comp_of_integrable h3).congr
    (.of_forall fun x => ?_)
  simp [mul_pow]

/-- `f ⊗ w` in `L²`. -/
def tensL (i : Fin (n+1)) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) :
    Lp ℂ 2 (volume : Measure (Pos (n+1))) := (memLp_tens i (Lp.memLp f) (Lp.memLp w)).toLp

theorem tensL_ae (i : Fin (n+1)) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) : tensL i f w =ᵐ[volume] tens i f w :=
  MemLp.coeFn_toLp _

theorem tens_congr (i : Fin (n+1)) {f f' : ℝ → ℂ} {w w' : Pos n → ℂ} (h1 : f =ᵐ[volume] f')
    (h2 : w =ᵐ[volume] w') : tens i f w =ᵐ[volume] tens i f' w' := by
  have h3 : ∀ᵐ y : ℝ × Pos n, f y.1 * w y.2 = f' y.1 * w' y.2 := by
    have a1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Pos n))) |>.ae_eq_comp h1
    have a2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Pos n))) |>.ae_eq_comp h2
    filter_upwards [a1, a2] with y e1 e2
    simp only [Function.comp_apply] at e1 e2
    rw [e1, e2]
  exact (measurePreserving_spl i).quasiMeasurePreserving.ae h3

theorem inner_tensL (i : Fin (n+1)) (f f' : Lp ℂ 2 (volume : Measure ℝ))
    (w w' : Lp ℂ 2 (volume : Measure (Pos n))) :
    ⟪tensL i f w, tensL i f' w'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪w, w'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_tens i]
  refine integral_congr_ae ?_
  filter_upwards [tensL_ae i f w, tensL_ae i f' w'] with x h1 h2
  rw [h1, h2, tens, tens, tens]
  simp only [RCLike.inner_apply, map_mul]; ring

theorem norm_tensL (i : Fin (n+1)) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) : ‖tensL i f w‖ = ‖f‖ * ‖w‖ := by
  have h := inner_tensL i f f w w
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖tensL i f w‖^2 = (‖f‖ * ‖w‖)^2 := by rw [mul_pow]; exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem tensL_congr (i : Fin (n+1)) {f : ℝ → ℂ} {w : Pos n → ℂ} (hf : MemLp f 2) (hw : MemLp w 2) :
    tensL i hf.toLp hw.toLp = (memLp_tens i hf hw).toLp := by
  refine Lp.ext ?_
  refine (tensL_ae i _ _).trans ((tens_congr i hf.coeFn_toLp hw.coeFn_toLp).trans ?_)
  exact (MemLp.coeFn_toLp _).symm

theorem tensL_add_left (i : Fin (n+1)) (f f' : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) :
    tensL i (f + f') w = tensL i f w + tensL i f' w := by
  refine Lp.ext ?_
  filter_upwards [tensL_ae i (f + f') w, tens_congr i (Lp.coeFn_add f f') (ae_eq_refl w),
    Lp.coeFn_add (tensL i f w) (tensL i f' w), tensL_ae i f w, tensL_ae i f' w]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, h4, h5]; simp only [tens, Pi.add_apply]; ring

theorem tensL_add_right (i : Fin (n+1)) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w w' : Lp ℂ 2 (volume : Measure (Pos n))) :
    tensL i f (w + w') = tensL i f w + tensL i f w' := by
  refine Lp.ext ?_
  filter_upwards [tensL_ae i f (w + w'), tens_congr i (ae_eq_refl f) (Lp.coeFn_add w w'),
    Lp.coeFn_add (tensL i f w) (tensL i f w'), tensL_ae i f w, tensL_ae i f w']
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, h4, h5]; simp only [tens, Pi.add_apply]; ring

theorem tensL_smul_left (i : Fin (n+1)) (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) : tensL i (c • f) w = c • tensL i f w := by
  refine Lp.ext ?_
  filter_upwards [tensL_ae i (c • f) w, tens_congr i (Lp.coeFn_smul c f) (ae_eq_refl w),
    Lp.coeFn_smul c (tensL i f w), tensL_ae i f w] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4]; simp only [tens, Pi.smul_apply, smul_eq_mul]; ring

theorem tensL_smul_right (i : Fin (n+1)) (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) : tensL i f (c • w) = c • tensL i f w := by
  refine Lp.ext ?_
  filter_upwards [tensL_ae i f (c • w), tens_congr i (ae_eq_refl f) (Lp.coeFn_smul c w),
    Lp.coeFn_smul c (tensL i f w), tensL_ae i f w] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4]; simp only [tens, Pi.smul_apply, smul_eq_mul]; ring

/-- `(f,w) ↦ f ⊗ w` as a continuous bilinear map. -/
def tensB (i : Fin (n+1)) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
    Lp ℂ 2 (volume : Measure (Pos n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos (n+1))) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (tensL i) (tensL_add_left i) (tensL_smul_left i)
    (tensL_add_right i) (tensL_smul_right i)) 1 fun f w => by
      rw [one_mul]; exact (norm_tensL i f w).le

@[simp] theorem tensB_apply (i : Fin (n+1)) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) : tensB i f w = tensL i f w := rfl

/-! ## The Fourier transform -/

theorem fourier_tens (i : Fin (n+1)) (f : ℝ → ℂ) (w : Pos n → ℂ) :
    𝓕 (tens i f w) = tens i (𝓕 f) (𝓕 w) := by
  funext ζ
  rw [tens, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_tens i]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 : ⟪x, ζ⟫_ℝ = ⟪(spl i x).1, (spl i ζ).1⟫_ℝ + ⟪(spl i x).2, (spl i ζ).2⟫_ℝ := by
    simp only [PiLp.inner_apply, spl]
    rw [Fin.sum_univ_succAbove _ i]
  simp only [tens, h1, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    smul_eq_mul]
  ring

/-- **The Fourier transform of `f ⊗ w` in `L²`.** -/
theorem fourier_tensL (i : Fin (n+1)) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : Lp ℂ 2 (volume : Measure (Pos n))) :
    (𝓕 (tensL i f w) : Lp ℂ 2 (volume : Measure (Pos (n+1)))) = tensL i (𝓕 f) (𝓕 w) := by
  have c1 : Continuous fun p : Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure (Pos n)) =>
      tensL i p.1 p.2 := (tensB i).continuous₂
  have c2 : Continuous fun p : Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure (Pos n)) =>
      (𝓕 (tensL i p.1 p.2) : Lp ℂ 2 (volume : Measure (Pos (n+1)))) :=
    (Lp.fourierTransformₗᵢ (Pos (n+1)) ℂ).continuous.comp c1
  have c3 : Continuous fun p : Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure (Pos n)) =>
      tensL i (𝓕 p.1) (𝓕 p.2) := c1.comp
    (((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp continuous_fst).prodMk
      ((Lp.fourierTransformₗᵢ (Pos n) ℂ).continuous.comp continuous_snd))
  have d1 := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  have d2 := SchwartzMap.denseRange_toLpCLM (E := Pos n) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  refine congrFun ((d1.prodMap d2).equalizer c2 c3 (funext fun p => ?_)) (f, w)
  obtain ⟨φ, ψ⟩ := p
  change (𝓕 (tensL i (φ.toLp 2) (ψ.toLp 2)) : Lp ℂ 2 (volume : Measure (Pos (n+1)))) =
    tensL i (𝓕 (φ.toLp 2)) (𝓕 (ψ.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  have m1 := φ.memLp 2 two_ne_zero (volume : Measure ℝ)
  have m2 := ψ.memLp 2 two_ne_zero (volume : Measure (Pos n))
  have e1 : tensL i (φ.toLp 2) (ψ.toLp 2) = (memLp_tens i m1 m2).toLp := by
    rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero, SchwartzMap.toLp_of_ne_zero _ two_ne_zero]
    exact tensL_congr i m1 m2
  rw [e1]
  refine Lp.ext ?_
  refine (Kinetic.fourier_toLp_ae (integrable_tens i φ.integrable ψ.integrable)
    (memLp_tens i m1 m2)).trans ?_
  rw [fourier_tens]
  refine EventuallyEq.symm ((tensL_ae i _ _).trans (tens_congr i ?_ ?_))
  · rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.coeFn_toLp _ two_ne_zero _
  · rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.coeFn_toLp _ two_ne_zero _

/-! ## Operators that act on one coordinate -/

/-- Fourier multipliers that depend on `ζ_i` or on `ζ'` act on one factor. -/
theorem fourierMul_tensL (i : Fin (n+1)) {m1 : ℝ → ℂ} {m2 : Pos n → ℂ} (hm1 : Measurable m1)
    (hm2 : Measurable m2) {C1 C2 : ℝ} (hC1 : ∀ t, ‖m1 t‖ ≤ C1) (hC2 : ∀ y, ‖m2 y‖ ≤ C2)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (w : Lp ℂ 2 (volume : Measure (Pos n))) :
    fourierMul (tens i m1 m2) (tensL i f w) = tensL i (fourierMul m1 f) (fourierMul m2 w) := by
  have h1 : MemLp m1 ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hm1.aestronglyMeasurable C1 (.of_forall hC1)
  have h2 : MemLp m2 ∞ (volume : Measure (Pos n)) :=
    memLp_top_of_bound hm2.aestronglyMeasurable C2 (.of_forall hC2)
  have h3 : MemLp (tens i m1 m2) ∞ (volume : Measure (Pos (n+1))) := by
    refine memLp_top_of_bound ((hm1.comp (measurable_spl i).fst).mul
      (hm2.comp (measurable_spl i).snd)).aestronglyMeasurable (C1 * C2) (.of_forall fun x => ?_)
    rw [tens, norm_mul]
    exact mul_le_mul (hC1 _) (hC2 _) (norm_nonneg _) ((norm_nonneg _).trans (hC1 0))
  refine (Lp.fourierTransformₗᵢ (Pos (n+1)) ℂ).injective (Lp.ext ?_)
  change (𝓕 (fourierMul (tens i m1 m2) (tensL i f w)) : Lp ℂ 2 (volume : Measure (Pos (n+1))))
    =ᵐ[volume] (𝓕 (tensL i (fourierMul m1 f) (fourierMul m2 w)) : Lp ℂ 2 _)
  rw [fourier_tensL]
  refine (Kinetic.fourier_fourierMul_ae h3 _).trans ?_
  refine EventuallyEq.trans ?_ ((tens_congr i (Kinetic.fourier_fourierMul_ae h1 f)
    (Kinetic.fourier_fourierMul_ae h2 w)).symm.trans (tensL_ae i _ _).symm)
  rw [fourier_tensL]
  filter_upwards [tensL_ae i (𝓕 f) (𝓕 w)] with ζ hζ
  rw [hζ]; simp only [tens, smul_eq_mul]; ring

end NextOrder.Fourth.OV
