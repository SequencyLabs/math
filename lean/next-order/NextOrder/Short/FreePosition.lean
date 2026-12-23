module

public import NextOrder.Short.Defs
public import NextOrder.Stub.O1

/-!
# Positions along the free evolution, and Taylor's formula for the potential

`pt h x f = f(hD)δ_x`.  Fix `x` and let `H₀ = m(hD) - U(x)`, with the constant `U(x)`, and
`E_s = e^{isH₀}`.

* `Free.ptLin`, `Free.norm_pt_le`, `Free.opP_pt`, `Free.rel_pt`: the map `f ↦ pt h x f` is linear,
  `‖pt h x f‖ ≤ h^{-d/2}‖f‖`, `G(hD) pt f = pt (Gf)`, and `((y_j-x_j)/h) pt f = pt (i∂_jf)`.
* `rel_free`: `((y_j-x_j)/h) E_s pt f = E_s pt (Y_j(s)f)` with `Y_j(s) = i∂_j - s ∂_jm`.
* `free_one`, `free_two`, `free_three`: Taylor's formula of order 1, 2, 3 for `U(y) - U(x)` on
  the vectors `E_s pt f`.  The error of order `n` is `h^n` times the norms of
  `E_s pt (Y_{j₁}(s)⋯Y_{j_n}(s)f)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos fourierMul checkLp)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder

variable {d : ℕ}

namespace Op

namespace Free

/-! ## The vectors `f(hD)δ_x` -/

theorem ptS_apply {h : ℝ} (hh : h ≠ 0) (f : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    ptS h f ζ = f ((2 * Real.pi * h) • ζ) := by
  rw [ptS, dite_eq_left hh]; rfl

theorem ptS_add (h : ℝ) (f g : 𝓢(Pos d, ℂ)) : ptS h (f + g) = ptS h f + ptS h g := by
  unfold ptS
  split_ifs
  · exact map_add _ _ _
  · simp

theorem ptS_smul (h : ℝ) (c : ℂ) (f : 𝓢(Pos d, ℂ)) : ptS h (c • f) = c • ptS h f := by
  unfold ptS
  split_ifs
  · exact map_smul _ _ _
  · simp

/-- `f ↦ f(hD)δ_x` as a linear map. -/
def ptLin (h : ℝ) (x : Pos d) : 𝓢(Pos d, ℂ) →ₗ[ℂ] L2 d where
  toFun := pt h x
  map_add' f g := by
    rw [pt, ptS_add, checkLp, FourierTransform.fourierInv_add, toLp_add, map_add]; rfl
  map_smul' c f := by
    rw [pt, ptS_smul, checkLp, FourierTransform.fourierInv_smul, toLp_smul, map_smul]; rfl

@[simp] theorem ptLin_apply (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) : ptLin h x f = pt h x f := rfl

/-- `f(hD)δ_x` is the class of the Schwartz function `y ↦ (𝓕⁻(f(2πh·)))(y - x)`. -/
theorem pt_eq_toLp (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    pt h x f = (SchwartzMap.compSubConstCLM ℂ x (𝓕⁻ (ptS h f))).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [Kinetic.shift_checkLp_ae (ptS h f) x,
    (SchwartzMap.compSubConstCLM ℂ x (𝓕⁻ (ptS h f))).coeFn_toLp two_ne_zero volume] with y h1 h2
  rw [pt, h1, h2, SchwartzMap.compSubConstCLM_apply]

/-- `‖f‖² = ∫ |f|²` for a Schwartz function. -/
theorem norm_toLp_sq (f : 𝓢(Pos d, ℂ)) :
    ‖f.toLp 2 (volume : Measure (Pos d))‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f.toLp 2 (volume : Measure (Pos d)))
  rw [inner_toLp] at h1
  have h2 : (∫ p, conj (f p) * f p) = ((∫ p, ‖f p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [conj_mul', ofReal_pow]
  rw [h2] at h1
  refine ofReal_injective ?_
  rw [ofReal_pow]
  exact h1.symm

/-- `‖f(hD)δ_x‖ ≤ h^{-d/2} ‖f‖`. -/
theorem norm_pt_le {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    ‖pt h x f‖ ≤ h ^ (-(d / 2 : ℝ)) * ‖f.toLp 2 (volume : Measure (Pos d))‖ := by
  have hpi := Real.pi_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [pt, LinearIsometryEquiv.norm_map, Kinetic.norm_checkLp_sq, mul_pow, norm_toLp_sq]
  simp only [ptS_apply hh.ne']
  rw [Measure.integral_comp_smul volume (fun p => ‖f p‖ ^ 2), finrank_euclideanSpace_fin,
    smul_eq_mul, ← Real.rpow_natCast (h ^ (-(d / 2 : ℝ))) 2, ← Real.rpow_mul hh.le]
  have e : (-(d / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -(d : ℝ) := by push_cast; ring
  rw [e, Real.rpow_neg hh.le, Real.rpow_natCast, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun p => by positivity)
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hh.le ?_ d)
  have : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- `G(hD) f(hD)δ_x = (Gf)(hD)δ_x`. -/
theorem opP_pt {h : ℝ} (hh : h ≠ 0) (x : Pos d) (f : 𝓢(Pos d, ℂ)) {G : Pos d → ℝ} {B : ℕ → ℝ}
    (hG : CbB 1 B G) :
    opP h G (pt h x f) = pt h x (SchwartzMap.smulLeftCLM ℂ (fun p => (G p : ℂ)) f) := by
  rw [opP, pt, ← Kinetic.shift_fourierMul, pt]
  congr 1
  refine Kinetic.fourier_injective (Lp.ext ?_)
  filter_upwards [Kinetic.fourier_fourierMul_ae (hG.memLp_smul (2 * Real.pi * h))
      (checkLp (ptS h f)), Kinetic.fourier_checkLp_ae (ptS h f),
    Kinetic.fourier_checkLp_ae (ptS h (SchwartzMap.smulLeftCLM ℂ (fun p => (G p : ℂ)) f))]
    with ζ h1 h2 h3
  rw [h1, h2, h3, ptS_apply hh, ptS_apply hh,
    SchwartzMap.smulLeftCLM_apply_apply (hG.temperate one_pos)]

theorem lineDeriv_ptS {h : ℝ} (hh : h ≠ 0) (j : Fin d) (f : 𝓢(Pos d, ℂ)) :
    ∂_{eb j} (ptS h f) = (2 * Real.pi * h : ℂ) • ptS h (Dj j f) := by
  ext ζ
  rw [smul_apply, ptS_apply hh]
  change (∂_{eb j} (ptS h f) : 𝓢(Pos d, ℂ)) ζ = _ • (∂_{eb j} f : 𝓢(Pos d, ℂ)) _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have e : (ptS h f : Pos d → ℂ) = fun ζ => f ((2 * Real.pi * h) • ζ) := funext (ptS_apply hh f)
  have h1 : HasFDerivAt (fun ζ => f ((2 * Real.pi * h) • ζ))
      ((fderiv ℝ f ((2 * Real.pi * h) • ζ)).comp
        ((2 * Real.pi * h) • ContinuousLinearMap.id ℝ _)) ζ :=
    (f.hasFDerivAt _).comp ζ ((hasFDerivAt_id ζ).const_smul (2 * Real.pi * h))
  rw [e, h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [← Complex.coe_smul]
  push_cast
  rfl

/-- `((y_j-x_j)/h) f(hD)δ_x = (i∂_jf)(hD)δ_x`. -/
theorem rel_pt {h : ℝ} (hh : 0 < h) (x : Pos d) (j : Fin d) (f : 𝓢(Pos d, ℂ)) :
    (Cen.mk x 0 h 1).Rel (.inl j) (pt h x f) (pt h x (I • Dj j f)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e : SchwartzMap.compSubConstCLM ℂ x (𝓕⁻ (ptS h (I • Dj j f))) =
      (Cen.mk x 0 h 1).op (.inl j) (SchwartzMap.compSubConstCLM ℂ x (𝓕⁻ (ptS h f))) := by
    have h1 : ptS h (I • Dj j f) = (I * (2 * Real.pi * h : ℂ)⁻¹) • ∂_{eb j} (ptS h f) := by
      rw [lineDeriv_ptS hh.ne', smul_smul, ptS_smul, mul_assoc, inv_mul_cancel₀, mul_one]
      simp [hpi, hh']
    ext y
    rw [h1, FourierTransform.fourierInv_smul, SchwartzMap.fourierInv_lineDerivOp_eq, op_inl_apply,
      SchwartzMap.compSubConstCLM_apply, SchwartzMap.compSubConstCLM_apply, smul_apply, smul_apply,
      smulLeft_inner_apply, smul_eq_mul, smul_eq_mul, PiLp.sub_apply]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [pt_eq_toLp, pt_eq_toLp, e]
  exact rel_toLp _ _ _

end Free

open Free

/-! ## The free evolution -/

variable {B B' : ℕ → ℝ} {m U : Pos d → ℝ}

/-- **Positions along the free evolution**: `((y_j-x_j)/h) E_s pt f = E_s pt (Y_j(s)f)`, where
`E_s = e^{is(m(hD)-u₀)}` and `Y_j(s) = i∂_j - s ∂_jm`. -/
theorem rel_free {h : ℝ} (hh : 0 < h) (hm : CbB 1 B m) (u₀ s : ℝ) (x : Pos d) (j : Fin d)
    (f : 𝓢(Pos d, ℂ)) :
    (Cen.mk x 0 h 1).Rel (.inl j) (prop (ham h m fun _ => u₀) s (pt h x f))
      (prop (ham h m fun _ => u₀) s (pt h x (Yj m s j f))) := by
  set c : Cen d := ⟨x, 0, h, 1⟩
  set A := ham h m fun _ => u₀
  have hc : c.a * c.b = h := mul_one h
  have hcomm : Commute (opP h (pd j m)) A := by
    have e : A = opP h m - (u₀ : ℂ) • (1 : L2 d →L[ℂ] L2 d) := by rw [← opX_const]; rfl
    rw [e]
    exact (opP_commute h h _ _).sub_right ((Commute.one_right _).smul_right _)
  have h1 := duhamel_mem (u := pt h x f) (v := pt h x (I • Dj j f))
    (isClosed_relSub c (.inl j)) (A := A) (B := I • opP h (pd j m))
    (fun u v huv => by
      have h2 := rel_ham_inl (c := c) (m := m) hh one_pos hm (.const h u₀) (mem_relSub.1 huv)
      rw [hc] at h2
      have e : I * (c.b : ℂ) = I := by simp [c]
      rw [e] at h2
      exact h2) s (mem_relSub.2 (rel_pt hh x j f))
  have h3 := mem_relSub.1 h1
  have e2 : ∀ r : ℝ, prop A (s - r) ((I • opP h (pd j m)) (prop A r (pt h x f))) =
      I • prop A s (pt h x (Mj m j f)) := by
    intro r
    have h4 : opP h (pd j m) (prop A r (pt h x f)) = prop A r (pt h x (Mj m j f)) := by
      have h5 := congrArg (fun T : L2 d →L[ℂ] L2 d => T (pt h x f)) (commute_prop hcomm r).eq
      exact h5.trans (congrArg (prop A r) (opP_pt hh.ne' x f (hm.pd_one j)))
    rw [smul_apply, map_smul, h4, ← prop_add_apply, sub_add_cancel]
  have e3 : pt h x (Yj m s j f) = pt h x (I • Dj j f) - (s : ℂ) • pt h x (Mj m j f) := by
    simp only [← ptLin_apply]
    rw [Yj, map_sub, map_smul _ (s : ℂ)]
  simp only [e2, intervalIntegral.integral_const, sub_zero] at h3
  rw [e3, map_sub, map_smul]
  have e4 : prop A s (pt h x (I • Dj j f)) - (s : ℂ) • prop A s (pt h x (Mj m j f)) =
      prop A s (pt h x (I • Dj j f)) + I • s • I • prop A s (pt h x (Mj m j f)) := by
    generalize prop A s (pt h x (Mj m j f)) = w
    have e5 : s • I • w = (s : ℂ) • I • w := (Complex.coe_smul s (I • w)).symm
    rw [e5, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [mul_right_comm, I_mul_I]; ring
  rw [e4]
  exact h3

theorem rel_free_ae {h : ℝ} (hh : 0 < h) (hm : CbB 1 B m) (u₀ s : ℝ) (x : Pos d) (j : Fin d)
    (f : 𝓢(Pos d, ℂ)) : ∀ᵐ y, prop (ham h m fun _ => u₀) s (pt h x (Yj m s j f)) y =
      (((y j - x j) / h : ℝ) : ℂ) * prop (ham h m fun _ => u₀) s (pt h x f) y :=
  (rel_free hh hm u₀ s x j f).ae_inl

namespace Free

/-! ## Taylor's formula -/

/-- The triangle inequality in `L²` for a pointwise bound by a sum. -/
theorem norm_le_sum_of_ae {ι : Type*} [Fintype ι] {v : L2 d} {w : ι → L2 d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ y, ‖v y‖ ≤ c * ∑ i, ‖w i y‖) : ‖v‖ ≤ c * ∑ i, ‖w i‖ := by
  let n : ι → Lp ℝ 2 (volume : Measure (Pos d)) := fun i => (Lp.memLp (w i)).norm.toLp _
  have hn : ∀ i, ‖n i‖ = ‖w i‖ := fun i => by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  have h1 : ‖v‖ ≤ ‖c • ∑ i, n i‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_smul c (∑ i, n i), Lp.coeFn_finsetSum Finset.univ n,
      ae_all_iff.2 fun i => (Lp.memLp (w i)).norm.coeFn_toLp] with y h1 h2 h3 h4
    rw [h2, Pi.smul_apply, h3, Finset.sum_apply, smul_eq_mul, Real.norm_eq_abs]
    refine h1.trans (le_trans (le_of_eq ?_) (le_abs_self _))
    congr 1
    exact Finset.sum_congr rfl fun i _ => (h4 i).symm
  refine h1.trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hc
  exact Finset.sum_congr rfl fun i _ => hn i

/-- Coordinates in units of `h`. -/
theorem sub_coord {h : ℝ} (hh : 0 < h) (x y : Pos d) (j : Fin d) :
    (y - x) j = h * ((y j - x j) / h) := by
  rw [mul_div_cancel₀ _ hh.ne']; rfl

theorem norm_sub_le {h : ℝ} (hh : 0 < h) (x y : Pos d) :
    ‖y - x‖ ≤ h * ∑ j, |(y j - x j) / h| := by
  refine (norm_le_sum_abs _).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [sub_coord hh, abs_mul, abs_of_pos hh]

theorem norm_sub_sq {h : ℝ} (hh : 0 < h) (x y : Pos d) :
    ‖y - x‖ ^ 2 = h ^ 2 * ∑ j, |(y j - x j) / h| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [sub_coord hh, Real.norm_eq_abs, abs_mul, abs_of_pos hh, mul_pow]

end Free

/-- Taylor's formula of order 1 along the free evolution:
`‖(U(y)-U(x)) E_s pt f‖ ≤ B₁ h Σ_j ‖pt (Y_jf)‖`. -/
theorem free_one {h : ℝ} (hh : 0 < h) (hm : CbB 1 B m) (hU : CbB 1 B' U) (s : ℝ) (x : Pos d)
    (f : 𝓢(Pos d, ℂ)) :
    ‖opX (fun y => U y - U x) (prop (ham h m fun _ => U x) s (pt h x f))‖ ≤
      B' 1 * h * ∑ j, ‖pt h x (Yj m s j f)‖ := by
  have hE := norm_prop_apply (isSelfAdjoint_ham h m fun _ => U x) s
  simp only [← hE (pt h x (Yj _ _ _ _))]
  refine norm_le_sum_of_ae (mul_nonneg (hU.nonneg zero_le_one 1) hh.le) ?_
  filter_upwards [opX_ae (hU.sub_const zero_le_one (U x))
      (prop (ham h m fun _ => U x) s (pt h x f)),
    ae_all_iff.2 fun j => rel_free_ae hh hm (U x) s x j f] with y h1 h2
  have h3 := hU.norm_sub_le y x
  have h4 := hU.nonneg zero_le_one 1
  simp only [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h3.trans ?_) (norm_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sub_le hh x y) h4

/-- Taylor's formula of order 2 along the free evolution. -/
theorem free_two {h : ℝ} (hh : 0 < h) (hm : CbB 1 B m) (hU : CbB 1 B' U) (s : ℝ) (x : Pos d)
    (f : 𝓢(Pos d, ℂ)) :
    ‖opX (fun y => U y - U x) (prop (ham h m fun _ => U x) s (pt h x f)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • prop (ham h m fun _ => U x) s (pt h x (Yj m s j f))‖ ≤
      B' 2 * h ^ 2 * ∑ j, ‖pt h x (Yj m s j (Yj m s j f))‖ := by
  have hE := norm_prop_apply (isSelfAdjoint_ham h m fun _ => U x) s
  simp only [← hE (pt h x (Yj _ _ _ (Yj _ _ _ _)))]
  have h4 := hU.nonneg zero_le_one 2
  refine norm_le_sum_of_ae (by positivity) ?_
  set E := prop (ham h m fun _ => U x) s
  filter_upwards [opX_ae (hU.sub_const zero_le_one (U x)) (E (pt h x f)),
    ae_all_iff.2 fun j => rel_free_ae hh hm (U x) s x j f,
    ae_all_iff.2 fun j => rel_free_ae hh hm (U x) s x j (Yj m s j f),
    Lp.coeFn_sub (opX (fun y => U y - U x) (E (pt h x f)))
      ((h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j f))),
    Lp.coeFn_smul (h : ℂ) (∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j f))),
    Lp.coeFn_finsetSum Finset.univ (fun j => (pd j U x : ℂ) • E (pt h x (Yj m s j f))),
    ae_all_iff.2 fun j => Lp.coeFn_smul (pd j U x : ℂ) (E (pt h x (Yj m s j f)))]
    with y h1 h2 h3 a1 a2 a3 a4
  have h5 := hU.taylor_two x (y - x)
  rw [add_sub_cancel, norm_sub_sq hh] at h5
  simp only [sub_coord hh] at h5
  have h2' : ∀ j, E (pt h x (Yj m s j f)) y =
    (((y j - x j) / h : ℝ) : ℂ) * E (pt h x f) y := h2
  have h3' : ∀ j, ‖E (pt h x (Yj m s j (Yj m s j f))) y‖ =
      |(y j - x j) / h| ^ 2 * ‖E (pt h x f) y‖ := fun j => by
    rw [h3 j, h2 j, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq, mul_assoc]
  have e : (opX (fun y => U y - U x) (E (pt h x f)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j f)) : L2 d) y =
      ((U y - U x - ∑ j, pd j U x * (h * ((y j - x j) / h)) : ℝ) : ℂ) * E (pt h x f) y := by
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, Finset.sum_apply]
    simp only [a4, Pi.smul_apply, smul_eq_mul, h2', h1, ofReal_sub, ofReal_sum, ofReal_mul,
      sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.sum_congr rfl fun j _ => h3' j,
    ← Finset.sum_mul, ← mul_assoc, mul_assoc (B' 2)]
  exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

/-- Taylor's formula of order 3 along the free evolution. -/
theorem free_three {h : ℝ} (hh : 0 < h) (hm : CbB 1 B m) (hU : CbB 1 B' U) (s : ℝ) (x : Pos d)
    (f : 𝓢(Pos d, ℂ)) :
    ‖opX (fun y => U y - U x) (prop (ham h m fun _ => U x) s (pt h x f)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • prop (ham h m fun _ => U x) s (pt h x (Yj m s j f)) -
      (h ^ 2 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) •
        prop (ham h m fun _ => U x) s (pt h x (Yj m s j (Yj m s l f)))‖ ≤
      B' 3 * h ^ 3 * ∑ j, ∑ l, ‖pt h x (Yj m s j (Yj m s l (Yj m s l f)))‖ := by
  have hE := norm_prop_apply (isSelfAdjoint_ham h m fun _ => U x) s
  simp only [← hE (pt h x (Yj _ _ _ (Yj _ _ _ (Yj _ _ _ _))))]
  have h4 := hU.nonneg zero_le_one 3
  rw [← Fintype.sum_prod_type' (f := fun j l =>
    ‖prop (ham h m fun _ => U x) s (pt h x (Yj m s j (Yj m s l (Yj m s l f))))‖)]
  refine norm_le_sum_of_ae (by positivity) ?_
  set E := prop (ham h m fun _ => U x) s
  filter_upwards [opX_ae (hU.sub_const zero_le_one (U x)) (E (pt h x f)),
    ae_all_iff.2 fun j => rel_free_ae hh hm (U x) s x j f,
    ae_all_iff.2 fun p : Fin d × Fin d => rel_free_ae hh hm (U x) s x p.1 (Yj m s p.2 f),
    ae_all_iff.2 fun p : Fin d × Fin d => rel_free_ae hh hm (U x) s x p.1
      (Yj m s p.2 (Yj m s p.2 f)),
    Lp.coeFn_sub (opX (fun y => U y - U x) (E (pt h x f)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j f)))
      ((h ^ 2 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l f)))),
    Lp.coeFn_sub (opX (fun y => U y - U x) (E (pt h x f)))
      ((h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j f))),
    Lp.coeFn_smul (h : ℂ) (∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j f))),
    Lp.coeFn_finsetSum Finset.univ (fun j => (pd j U x : ℂ) • E (pt h x (Yj m s j f))),
    ae_all_iff.2 fun j => Lp.coeFn_smul (pd j U x : ℂ) (E (pt h x (Yj m s j f))),
    Lp.coeFn_smul (h ^ 2 / 2 : ℂ)
      (∑ j, ∑ l, (pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l f)))),
    Lp.coeFn_finsetSum Finset.univ
      (fun j => ∑ l, (pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l f)))),
    ae_all_iff.2 fun j => Lp.coeFn_finsetSum Finset.univ
      (fun l => (pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l f)))),
    ae_all_iff.2 fun p : Fin d × Fin d =>
      Lp.coeFn_smul (pd p.1 (pd p.2 U) x : ℂ) (E (pt h x (Yj m s p.1 (Yj m s p.2 f))))]
    with y h1 h2 h3 h3' a0 a1 a2 a3 a4 a5 a6 a7 a8
  have h5 := hU.taylor_three x (y - x)
  rw [add_sub_cancel] at h5
  simp only [sub_coord hh] at h5
  have h2' : ∀ j, E (pt h x (Yj m s j f)) y =
    (((y j - x j) / h : ℝ) : ℂ) * E (pt h x f) y := h2
  have h6 : ∀ j l, E (pt h x (Yj m s j (Yj m s l f))) y =
      (((y j - x j) / h : ℝ) : ℂ) * ((((y l - x l) / h : ℝ) : ℂ) * E (pt h x f) y) :=
    fun j l => (h3 (j, l)).trans (congrArg _ (h2 l))
  have h7 : ∀ j l, ‖E (pt h x (Yj m s j (Yj m s l (Yj m s l f)))) y‖ =
      |(y j - x j) / h| * |(y l - x l) / h| ^ 2 * ‖E (pt h x f) y‖ := fun j l => by
    have h8 : E (pt h x (Yj m s j (Yj m s l (Yj m s l f)))) y =
      (((y j - x j) / h : ℝ) : ℂ) * E (pt h x (Yj m s l (Yj m s l f))) y := h3' (j, l)
    rw [h8, h6 l l, norm_mul, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    ring
  have a8' : ∀ j l, ((pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l f))) : L2 d) y =
    (pd j (pd l U) x : ℂ) * E (pt h x (Yj m s j (Yj m s l f))) y := fun j l => a8 (j, l)
  have e : (opX (fun y => U y - U x) (E (pt h x f)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j f)) -
      (h ^ 2 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l f))) :
        L2 d) y =
      ((U y - U x - ∑ j, pd j U x * (h * ((y j - x j) / h)) - 1 / 2 * ∑ j, ∑ l,
        pd j (pd l U) x * (h * ((y j - x j) / h)) * (h * ((y l - x l) / h)) : ℝ) : ℂ) *
          E (pt h x f) y := by
    rw [a0, Pi.sub_apply, a1, Pi.sub_apply, a2, Pi.smul_apply, a3, Finset.sum_apply, a5,
      Pi.smul_apply, a6, Finset.sum_apply]
    simp only [a7, Finset.sum_apply]
    simp only [a4, a8', Pi.smul_apply, smul_eq_mul, h2', h6, h1, ofReal_sub, ofReal_sum,
      ofReal_mul, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      push_cast
      ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, Fintype.sum_prod_type]
  have h9 : ∑ j, ∑ l, ‖E (pt h x (Yj m s j (Yj m s l (Yj m s l f)))) y‖ =
      (∑ j, |(y j - x j) / h|) * (∑ l, |(y l - x l) / h| ^ 2) * ‖E (pt h x f) y‖ := by
    rw [Finset.sum_mul_sum]
    simp only [h7, Finset.sum_mul]
  rw [h9, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h5.trans ?_) (norm_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h4
  have h8 : ‖y - x‖ ^ 3 = ‖y - x‖ * ‖y - x‖ ^ 2 := by ring
  rw [h8, norm_sub_sq hh]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le hh x y) (by positivity)).trans (le_of_eq ?_)
  ring

end Op

end NextOrder
