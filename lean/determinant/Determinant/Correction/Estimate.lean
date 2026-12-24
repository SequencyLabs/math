/-
`L²` estimates for the corrected unit field.
-/
module

public import Determinant.Spread
public import Determinant.Correction.L2
public import Determinant.Correction.Pointwise
public import Determinant.Correction.Gram

/-!
# `L²` estimates for the corrected field

`corr u v H T = z / ‖z‖` with `z = u + H u + T v`.  All bounds are for the scalar functions
`x ↦ ⟪a, f x⟫`, in terms of a single small parameter `r`; the scale of the spread-out field is
`α = r²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Determinant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
  {u v : Ω → Vec N} {r : ℝ}

/-- The corrected unit field `z / ‖z‖`, `z = u + H u + T v`. -/
def corr (u v : Ω → Vec N) (H T : Vec N →L[ℝ] Vec N) (x : Ω) : Vec N :=
  ‖u x + H (u x) + T (v x)‖⁻¹ • (u x + H (u x) + T (v x))

/-- The hypotheses on the unit field `u` and the field `v`, `|v| ≤ 1`, with `α = r²` and `r`
small. -/
structure Fields (μ : Measure Ω) (u v : Ω → Vec N) (r : ℝ) : Prop where
  hu : AEStronglyMeasurable u μ
  hv : AEStronglyMeasurable v μ
  nu : ∀ᵐ x ∂μ, ‖u x‖ = 1
  nv : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1
  spread : Spread μ u v (r ^ 2)
  lower : ∀ b : Vec N, 1 / 2 * ‖b‖ ^ 2 ≤ ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ
  upper : ∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2
  pos : 0 < r
  small : r ≤ 1 / 4000

namespace Fields

/-- `u` as a bounded field. -/
theorem bu (F : Fields μ u v r) : UnitBdd μ u := ⟨F.hu, F.nu.mono fun _ h => h.le⟩

/-- `v` as a bounded field. -/
theorem bv (F : Fields μ u v r) : UnitBdd μ v := ⟨F.hv, F.nv⟩

/-- Measurability of `H u + T v`. -/
theorem meas_xi (F : Fields μ u v r) (H T : Vec N →L[ℝ] Vec N) :
    AEStronglyMeasurable (fun x => H (u x) + T (v x)) μ :=
  (H.continuous.comp_aestronglyMeasurable F.hu).add (T.continuous.comp_aestronglyMeasurable F.hv)

/-- Measurability of `z = u + H u + T v`. -/
theorem meas_z (F : Fields μ u v r) (H T : Vec N →L[ℝ] Vec N) :
    AEStronglyMeasurable (fun x => u x + H (u x) + T (v x)) μ :=
  (F.hu.add (H.continuous.comp_aestronglyMeasurable F.hu)).add
    (T.continuous.comp_aestronglyMeasurable F.hv)

/-- Measurability of the length `k = ‖z‖⁻¹`. -/
theorem meas_k (F : Fields μ u v r) (H T : Vec N →L[ℝ] Vec N) :
    AEStronglyMeasurable (fun x => ‖u x + H (u x) + T (v x)‖⁻¹) μ :=
  (F.meas_z H T).norm.aemeasurable.inv.aestronglyMeasurable

/-- Measurability of the corrected field. -/
theorem meas_corr (F : Fields μ u v r) (H T : Vec N →L[ℝ] Vec N) :
    AEStronglyMeasurable (corr u v H T) μ := (F.meas_k H T).smul (F.meas_z H T)

/-- Measurability of a scalar product with a constant vector. -/
theorem _root_.Determinant.meas_inner {f : Ω → Vec N} (hf : AEStronglyMeasurable f μ)
    (a : Vec N) : AEStronglyMeasurable (fun x => ⟪a, f x⟫_ℝ) μ :=
  aestronglyMeasurable_const.inner hf

/-- The corrected field is bounded by one. -/
theorem bcorr (F : Fields μ u v r) (H T : Vec N →L[ℝ] Vec N) : UnitBdd μ (corr u v H T) := by
  refine ⟨F.meas_corr H T, .of_forall fun x => ?_⟩
  rw [corr, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- Pointwise size of `H u + T v`. -/
theorem norm_xi_le (F : Fields μ u v r) {H T : Vec N →L[ℝ] Vec N} {e : ℝ} (hH : ‖H‖ ≤ e)
    (hT : ‖T‖ ≤ e) : ∀ᵐ x ∂μ, ‖H (u x) + T (v x)‖ ≤ 2 * e := by
  have he : 0 ≤ e := (norm_nonneg H).trans hH
  filter_upwards [F.nu, F.nv] with x h1 h2
  have a1 := H.le_of_opNorm_le hH (u x)
  have a2 := (T.le_of_opNorm_le hT (v x)).trans (mul_le_of_le_one_right he h2)
  rw [h1] at a1
  exact (norm_add_le _ _).trans (by linarith)

/-- The corrected field has length one. -/
theorem norm_corr (F : Fields μ u v r) {H T : Vec N →L[ℝ] Vec N} (hH : ‖H‖ ≤ r)
    (hT : ‖T‖ ≤ r) : ∀ᵐ x ∂μ, ‖corr u v H T x‖ = 1 := by
  filter_upwards [F.nu, F.norm_xi_le hH hT] with x h1 h2
  have h := abs_le.1 (abs_norm_add_sub_one_le h1 h2)
  have hz : ‖u x + H (u x) + T (v x)‖ ≠ 0 := by
    rw [add_assoc]
    have := F.small
    intro h0
    linarith [h.1]
  rw [corr, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]

variable [IsFiniteMeasure μ]

/-- A scalar product with a bounded field is square integrable. -/
theorem _root_.Determinant.UnitBdd.memLp {f : Ω → Vec N} (hf : UnitBdd μ f) (a : Vec N) :
    MemLp (fun x => ⟪a, f x⟫_ℝ) 2 μ := by
  refine MemLp.of_bound (meas_inner hf.meas a) ‖a‖ ?_
  filter_upwards [hf.norm_le] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

/-- The `L²` bound of `a · u`. -/
theorem sb_u (F : Fields μ u v r) (a : Vec N) : SqBound μ (fun x => ⟪a, u x⟫_ℝ) (2 * ‖a‖) := by
  refine ⟨by positivity, F.bu.memLp a, ?_⟩
  have h := (abs_le.1 (F.spread.gram a)).2
  have h2 : r ^ 2 ≤ 1 := by nlinarith [F.pos, F.small]
  nlinarith [sq_nonneg ‖a‖]

/-- The `L²` bound of `a · v`. -/
theorem sb_v (F : Fields μ u v r) (a : Vec N) : SqBound μ (fun x => ⟪a, v x⟫_ℝ) (2 * ‖a‖) := by
  refine ⟨by positivity, F.bv.memLp a, ?_⟩
  nlinarith [F.upper a, sq_nonneg ‖a‖]

/-- Moving the operators to the constant vector. -/
theorem _root_.Determinant.inner_xi (H T : Vec N →L[ℝ] Vec N) (a p q : Vec N) :
    ⟪a, H p + T q⟫_ℝ = ⟪ContinuousLinearMap.adjoint H a, p⟫_ℝ
      + ⟪ContinuousLinearMap.adjoint T a, q⟫_ℝ := by
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- The norm of the adjoint applied to a vector. -/
theorem _root_.Determinant.norm_adjoint_apply_le {H : Vec N →L[ℝ] Vec N} {e : ℝ} (hH : ‖H‖ ≤ e)
    (a : Vec N) : ‖ContinuousLinearMap.adjoint H a‖ ≤ e * ‖a‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (by rwa [LinearIsometryEquiv.norm_map]) a

/-- The `L²` bound of `a · (H u + T v)`. -/
theorem sb_xi (F : Fields μ u v r) {H T : Vec N →L[ℝ] Vec N} {e : ℝ} (hH : ‖H‖ ≤ e)
    (hT : ‖T‖ ≤ e) (a : Vec N) :
    SqBound μ (fun x => ⟪a, H (u x) + T (v x)⟫_ℝ) (4 * e * ‖a‖) := by
  simp only [inner_xi]
  refine ((F.sb_u _).add (F.sb_v _)).mono ?_
  linarith [norm_adjoint_apply_le hH a, norm_adjoint_apply_le hT a]

omit [MeasurableSpace Ω] in
/-- `a · y` in terms of `k = ‖z‖⁻¹`. -/
theorem _root_.Determinant.inner_corr (H T : Vec N →L[ℝ] Vec N) (a : Vec N) (x : Ω) :
    ⟪a, corr u v H T x⟫_ℝ = ‖u x + (H (u x) + T (v x))‖⁻¹ *
      (⟪a, u x⟫_ℝ + ⟪a, H (u x) + T (v x)⟫_ℝ) := by
  rw [corr, inner_smul_right, add_assoc, inner_add_right]

/-- The `L²` distance of `a · y` and `a · u`. -/
theorem sb_corr_sub (F : Fields μ u v r) {H T : Vec N →L[ℝ] Vec N} (hH : ‖H‖ ≤ r)
    (hT : ‖T‖ ≤ r) (a : Vec N) :
    SqBound μ (fun x => ⟪a, corr u v H T x⟫_ℝ - ⟪a, u x⟫_ℝ) (16 * r * ‖a‖) := by
  have hr := F.pos
  have hs := F.small
  have hk : AEStronglyMeasurable (fun x => ‖u x + (H (u x) + T (v x))‖⁻¹) μ := by
    simpa only [add_assoc] using F.meas_k H T
  have hb : ∀ᵐ x ∂μ, |‖u x + (H (u x) + T (v x))‖⁻¹ - 1| ≤ 4 * r := by
    filter_upwards [F.nu, F.norm_xi_le hH hT] with x h1 h2
    exact (abs_inv_norm_sub_one_le h1 h2 (by linarith)).trans (by linarith)
  have hb' : ∀ᵐ x ∂μ, |‖u x + (H (u x) + T (v x))‖⁻¹| ≤ 2 := by
    filter_upwards [hb] with x hx
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have h1 := (F.sb_u a).bdd_mul (by linarith) (hk.sub aestronglyMeasurable_const) hb
  have h2 := (F.sb_xi hH hT a).bdd_mul (by norm_num) hk hb'
  refine ((h1.add h2).mono (by linarith)).congr (.of_forall fun x => ?_)
  simp only [inner_corr, Pi.sub_apply]
  ring

/-- The `L²` bound of `(u · ξ) (a · u)` for `ξ = H u + T v`, from the smallness of the quadratic
forms. -/
theorem sb_quad (F : Fields μ u v r) {H T : Vec N →L[ℝ] Vec N} {e : ℝ} (hH : ‖H‖ ≤ e)
    (hT : ‖T‖ ≤ e) (hs : ∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ)
    (ht : LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0) (a : Vec N) :
    SqBound μ (fun x => ⟪u x, H (u x) + T (v x)⟫_ℝ * ⟪a, u x⟫_ℝ) (2 * r * e * ‖a‖) := by
  have hr := F.pos
  have he : 0 ≤ e := (norm_nonneg H).trans hH
  have hc : AEStronglyMeasurable (fun x => ⟪u x, H (u x) + T (v x)⟫_ℝ) μ :=
    F.hu.inner (F.meas_xi H T)
  have hcb : ∀ᵐ x ∂μ, |⟪u x, H (u x) + T (v x)⟫_ℝ| ≤ 2 * e := by
    filter_upwards [F.nu, F.norm_xi_le hH hT] with x h1 h2
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [h1, one_mul]
  have hm := ((F.sb_u a).bdd_mul (by linarith) hc hcb).memLp
  refine ⟨by positivity, hm, ?_⟩
  have m1 : AEStronglyMeasurable (fun x => ⟪u x, H (u x)⟫_ℝ) μ :=
    F.hu.inner (H.continuous.comp_aestronglyMeasurable F.hu)
  have m2 : AEStronglyMeasurable (fun x => ⟪u x, T (v x)⟫_ℝ) μ :=
    F.hu.inner (T.continuous.comp_aestronglyMeasurable F.hv)
  have hsq := (F.sb_u a).memLp.integrable_sq
  have i1 : Integrable (fun x => ⟪a, u x⟫_ℝ ^ 2 * |⟪u x, H (u x)⟫_ℝ|) μ := by
    refine hsq.mul_bdd (c := e) m1.norm ?_
    filter_upwards [F.nu] with x h1
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := H.le_of_opNorm_le hH (u x)
    rw [h1, mul_one] at this
    rwa [h1, one_mul]
  have i2 : Integrable (fun x => ⟪a, u x⟫_ℝ ^ 2 * |⟪u x, T (v x)⟫_ℝ|) μ := by
    refine hsq.mul_bdd (c := e) m2.norm ?_
    filter_upwards [F.nu, F.nv] with x h1 h2
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (T.le_of_opNorm_le hT (v x)).trans (mul_le_of_le_one_right he h2)
    rwa [h1, one_mul]
  have q1 := F.spread.quad a H hs ht
  have q2 := F.spread.bilin a T
  have q1' : r ^ 2 * (‖H‖ * ‖a‖ ^ 2) ≤ r ^ 2 * (e * ‖a‖ ^ 2) := by gcongr
  have q2' : r ^ 2 * (‖T‖ * ‖a‖ ^ 2) ≤ r ^ 2 * (e * ‖a‖ ^ 2) := by gcongr
  calc ∫ x, (⟪u x, H (u x) + T (v x)⟫_ℝ * ⟪a, u x⟫_ℝ) ^ 2 ∂μ
      ≤ ∫ x, 2 * e * (⟪a, u x⟫_ℝ ^ 2 * |⟪u x, H (u x)⟫_ℝ|
          + ⟪a, u x⟫_ℝ ^ 2 * |⟪u x, T (v x)⟫_ℝ|) ∂μ := by
        refine integral_mono_ae hm.integrable_sq ((i1.add i2).const_mul _) ?_
        filter_upwards [hcb] with x hx
        have h3 : |⟪u x, H (u x) + T (v x)⟫_ℝ| ≤ |⟪u x, H (u x)⟫_ℝ| + |⟪u x, T (v x)⟫_ℝ| := by
          rw [inner_add_right]; exact abs_add_le _ _
        rw [mul_pow, ← sq_abs ⟪u x, H (u x) + T (v x)⟫_ℝ, ← mul_add, sq]
        have h4 := mul_le_mul hx h3 (abs_nonneg _) (by linarith)
        have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ⟪a, u x⟫_ℝ)
        linarith
    _ = 2 * e * (∫ x, ⟪a, u x⟫_ℝ ^ 2 * |⟪u x, H (u x)⟫_ℝ| ∂μ
          + ∫ x, ⟪a, u x⟫_ℝ ^ 2 * |⟪u x, T (v x)⟫_ℝ| ∂μ) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ 2 * e * (r ^ 2 * (e * ‖a‖ ^ 2) + r ^ 2 * (e * ‖a‖ ^ 2)) := by gcongr <;> linarith
    _ = (2 * r * e * ‖a‖) ^ 2 := by ring

/-- **Main estimate.**  Up to a term of size `r ‖p - p'‖`, the scalar product `a · (y - y')` is
`a · ((H - H') u + (T - T') v)`. -/
theorem sb_main (F : Fields μ u v r) {H T H' T' : Vec N →L[ℝ] Vec N} {e : ℝ} (hH : ‖H‖ ≤ r)
    (hT : ‖T‖ ≤ r) (hH' : ‖H'‖ ≤ r) (hT' : ‖T'‖ ≤ r) (hHe : ‖H - H'‖ ≤ e) (hTe : ‖T - T'‖ ≤ e)
    (hs : ∀ x y, ⟪(H - H') x, y⟫_ℝ = ⟪x, (H - H') y⟫_ℝ)
    (ht : LinearMap.trace ℝ (Vec N) ((H - H' : Vec N →L[ℝ] Vec N) : Vec N →ₗ[ℝ] Vec N) = 0)
    (a : Vec N) :
    SqBound μ (fun x => ⟪a, corr u v H T x⟫_ℝ - ⟪a, corr u v H' T' x⟫_ℝ
      - ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ) (74 * r * e * ‖a‖) := by
  have hr := F.pos
  have hr1 := F.small
  have he : 0 ≤ e := (norm_nonneg _).trans hHe
  have hk : ∀ H T : Vec N →L[ℝ] Vec N,
      AEStronglyMeasurable (fun x => ‖u x + (H (u x) + T (v x))‖⁻¹) μ := fun H T => by
    simpa only [add_assoc] using F.meas_k H T
  have hd : ∀ x, H (u x) + T (v x) - (H' (u x) + T' (v x))
      = (H - H') (u x) + (T - T') (v x) := fun x => by
    simp only [sub_apply]; abel
  have hw : AEStronglyMeasurable (fun x => ⟪u x, (H - H') (u x) + (T - T') (v x)⟫_ℝ) μ :=
    F.hu.inner (F.meas_xi _ _)
  have b1 : ∀ᵐ x ∂μ, |‖u x + (H (u x) + T (v x))‖⁻¹ - ‖u x + (H' (u x) + T' (v x))‖⁻¹
      + ⟪u x, (H - H') (u x) + (T - T') (v x)⟫_ℝ| ≤ 20 * r * e := by
    filter_upwards [F.nu, F.norm_xi_le hH hT, F.norm_xi_le hH' hT', F.norm_xi_le hHe hTe]
      with x h1 h2 h3 h4
    have := abs_inv_norm_sub_add_inner_le h1 h2 h3 (by linarith)
    rw [hd] at this
    refine this.trans ?_
    nlinarith
  have b2 : ∀ᵐ x ∂μ, |‖u x + (H (u x) + T (v x))‖⁻¹ - ‖u x + (H' (u x) + T' (v x))‖⁻¹|
      ≤ 4 * e := by
    filter_upwards [F.nu, F.norm_xi_le hH hT, F.norm_xi_le hH' hT', F.norm_xi_le hHe hTe]
      with x h1 h2 h3 h4
    have := abs_inv_norm_sub_le h1 h2 h3 (by linarith)
    rw [hd] at this
    linarith
  have b3 : ∀ᵐ x ∂μ, |‖u x + (H' (u x) + T' (v x))‖⁻¹ - 1| ≤ 4 * r := by
    filter_upwards [F.nu, F.norm_xi_le hH' hT'] with x h1 h2
    exact (abs_inv_norm_sub_one_le h1 h2 (by linarith)).trans (by linarith)
  have s1 := (F.sb_u a).bdd_mul (by positivity) (((hk H T).sub (hk H' T')).add hw) b1
  have s2 := (F.sb_quad hHe hTe hs ht a).neg
  have s3 := (F.sb_xi hH hT a).bdd_mul (by positivity) ((hk H T).sub (hk H' T')) b2
  have s4 := (F.sb_xi hHe hTe a).bdd_mul (by positivity)
    ((hk H' T').sub aestronglyMeasurable_const) b3
  refine (((s1.add s2).add (s3.add s4)).mono (by linarith)).congr (.of_forall fun x => ?_)
  simp only [inner_corr, Pi.sub_apply, Pi.add_apply]
  have e1 : ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ
      = ⟪a, H (u x) + T (v x)⟫_ℝ - ⟪a, H' (u x) + T' (v x)⟫_ℝ := by
    rw [← hd, inner_sub_right]
  rw [e1]
  ring

end Fields

end Determinant
