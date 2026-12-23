module

public import NextOrder.Op.Multiplier

/-!
# The vectors `f(hD) δ_x`

`pt h x f` is the element of `L²` whose Fourier transform is `ζ ↦ e^{-2πi x·ζ} f(2πhζ)`.

* `fourier_pt_ae`, `inner_pt_eq_integral`: the definition in Fourier space.
* `ptL`: `f ↦ pt h x f` as a continuous linear map.
* `ptF`: `pt h x f` as a Schwartz function (`toLp_ptF`).
* `inner_pt_pt`, `norm_pt`: `(2πh)^d ⟨f(hD)δ_x, g(hD)δ_x⟩ = ∫ f̄ g`.
* `opP_pt`: `G(hD) f(hD) δ_x = (Gf)(hD) δ_x`; `inner_pt_opP`.
* `op_ptF_inl`, `op_ptF_inr`: the centred operators at an arbitrary centre `c`, with `h = ab`:

      (y_j-q_j)/a · f(hD)δ_x = (x_j-q_j)/a · f(hD)δ_x + ib (∂_jf)(hD)δ_x,
      (hD_j-ξ_j)/b · f(hD)δ_x = (1/b) ((p_j-ξ_j)f)(hD)δ_x.

* `hasFDerivAt_pt`: the derivative with respect to `x` is `v ↦ -(i/h) ((v·p)f)(hD)δ_x`.
* `fourierMul_ae_eq_inner_pt`: `(χ(hD)w)(x) = ⟨χ(hD)δ_x, w⟩` for real `χ`.

The tools are in the namespace `Op.Point`; `inner_pt_opP` and `hasFDerivAt_pt` are in `Op`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos fourierMul checkLp mulFn_ae fourier_injective fourier_shift_ae
  fourier_checkLp_ae fourier_fourierMul_ae)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder

variable {d : ℕ}

namespace Op

namespace Point

/-! ## The symbol -/

theorem ptS_apply {h : ℝ} (hh : h ≠ 0) (f : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    ptS h f ζ = f ((2 * Real.pi * h) • ζ) := by
  rw [ptS, dite_eq_left hh]; rfl

/-- `f ↦ ptS h f` as a continuous linear map. -/
def ptSL (d : ℕ) (h : ℝ) : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ) :=
  if hh : h ≠ 0 then SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi * h) (by positivity)) :
      Pos d ≃L[ℝ] Pos d) else 0

theorem ptSL_apply (h : ℝ) (f : 𝓢(Pos d, ℂ)) : ptSL d h f = ptS h f := by
  unfold ptSL ptS; split_ifs <;> rfl

/-- `f ↦ f(hD)δ_x` as a continuous linear map from `𝓢` to `L²`. -/
def ptL (h : ℝ) (x : Pos d) : 𝓢(Pos d, ℂ) →L[ℂ] L2 d :=
  (Kinetic.shift x : L2 d ≃ₗᵢ[ℂ] L2 d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    sL d ∘L fourierInvCLM ℂ 𝓢(Pos d, ℂ) ∘L ptSL d h

theorem ptL_apply (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) : ptL h x f = pt h x f := by
  simp only [ptL, ContinuousLinearMap.comp_apply, ptSL_apply]; rfl

section Linear

variable (h : ℝ) (x : Pos d) (f g : 𝓢(Pos d, ℂ))

theorem pt_add : pt h x (f + g) = pt h x f + pt h x g := by simp only [← ptL_apply, map_add]

theorem pt_sub : pt h x (f - g) = pt h x f - pt h x g := by simp only [← ptL_apply, map_sub]

theorem pt_neg : pt h x (-f) = -pt h x f := by simp only [← ptL_apply, map_neg]

theorem pt_zero : pt h x (0 : 𝓢(Pos d, ℂ)) = 0 := by simp only [← ptL_apply, map_zero]

theorem pt_smul (z : ℂ) : pt h x (z • f) = z • pt h x f := by simp only [← ptL_apply, map_smul]

theorem pt_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Pos d, ℂ)) :
    pt h x (∑ i ∈ s, f i) = ∑ i ∈ s, pt h x (f i) := by simp only [← ptL_apply, map_sum]

end Linear

theorem shift_pt (h : ℝ) (y x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    Kinetic.shift y (pt h x f) = pt h (y + x) f := Kinetic.shift_shift _ _ _

theorem continuous_pt (h : ℝ) (f : 𝓢(Pos d, ℂ)) : Continuous fun x : Pos d => pt h x f :=
  Kinetic.continuous_shift _

/-! ## The Fourier transform -/

/-- The character `e^{-2πi x·ζ}`. -/
def chr (x ζ : Pos d) : ℂ := cexp (((-(2 * Real.pi * ⟪x, ζ⟫_ℝ) : ℝ) : ℂ) * I)

theorem norm_chr (x ζ : Pos d) : ‖chr x ζ‖ = 1 := norm_exp_ofReal_mul_I _

theorem conj_chr_mul (x ζ : Pos d) : conj (chr x ζ) * chr x ζ = 1 := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_chr]; norm_num

theorem chr_add (x y ζ : Pos d) : chr (x + y) ζ = chr x ζ * chr y ζ := by
  rw [chr, chr, chr, ← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring

theorem fourierChar_eq_chr (x ζ : Pos d) : (Real.fourierChar (-inner ℝ x ζ) : ℂ) = chr x ζ := by
  rw [Real.fourierChar_apply, chr]; congr 1; push_cast; ring

/-- `𝓕(f(hD)δ_x)(ζ) = e^{-2πi x·ζ} f(2πhζ)`. -/
theorem fourier_pt_ae {h : ℝ} (hh : h ≠ 0) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    ∀ᵐ ζ, (𝓕 (pt h x f) : L2 d) ζ = chr x ζ * f ((2 * Real.pi * h) • ζ) := by
  filter_upwards [fourier_shift_ae x (checkLp (ptS h f)), fourier_checkLp_ae (ptS h f)] with ζ h1 h2
  rw [pt, h1, h2, fourierChar_eq_chr, smul_eq_mul, ptS_apply hh]

/-- `⟨f(hD)δ_x, u⟩ = ∫ conj(e^{-2πi x·ζ} f(2πhζ)) û(ζ) dζ`. -/
theorem inner_pt_eq_integral {h : ℝ} (hh : h ≠ 0) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (u : L2 d) :
    ⟪pt h x f, u⟫_ℂ =
      ∫ ζ, conj (chr x ζ * f ((2 * Real.pi * h) • ζ)) * (𝓕 u : L2 d) ζ := by
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_pt_ae hh x f] with ζ h1
  rw [h1, RCLike.inner_apply, mul_comm]

/-- `(2πh)^d ⟨f(hD)δ_x, g(hD)δ_x⟩ = ∫ f̄ g`. -/
theorem inner_pt_pt {h : ℝ} (hh : 0 < h) (x : Pos d) (f g : 𝓢(Pos d, ℂ)) :
    ((2 * Real.pi * h) ^ d : ℝ) * ⟪pt h x f, pt h x g⟫_ℂ = ∫ p, conj (f p) * g p := by
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < 2 * Real.pi * h := by positivity
  have h1 : ⟪pt h x f, pt h x g⟫_ℂ =
      ∫ ζ, (fun p => conj (f p) * g p) ((2 * Real.pi * h) • ζ) := by
    rw [inner_pt_eq_integral hh.ne']
    refine integral_congr_ae ?_
    filter_upwards [fourier_pt_ae hh.ne' x g] with ζ h1
    rw [h1, map_mul]
    linear_combination (conj (f ((2 * Real.pi * h) • ζ)) * g ((2 * Real.pi * h) • ζ)) *
      conj_chr_mul x ζ
  have h2 := Measure.integral_comp_smul_of_nonneg volume (fun p : Pos d => conj (f p) * g p)
    (2 * Real.pi * h) (hR := hs.le)
  rw [h1, h2, finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul, ← mul_assoc,
    ← ofReal_mul, mul_inv_cancel₀ (by positivity), ofReal_one, one_mul]

theorem norm_pt_sq {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    (2 * Real.pi * h) ^ d * ‖pt h x f‖ ^ 2 = ‖f.toLp 2 (volume : Measure (Pos d))‖ ^ 2 := by
  have h1 := inner_pt_pt hh x f f
  rw [← inner_toLp, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  simp only [coe_algebraMap] at h1
  rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul] at h1
  exact ofReal_injective h1

/-- `‖f(hD)δ_x‖ = (2πh)^{-d/2} ‖f‖`. -/
theorem norm_pt {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    ‖pt h x f‖ = (2 * Real.pi * h) ^ (-(d / 2 : ℝ)) * ‖f.toLp 2 (volume : Measure (Pos d))‖ := by
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < 2 * Real.pi * h := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, ← norm_pt_sq hh x f, ← Real.rpow_natCast (_ ^ (-(d / 2 : ℝ))), ← Real.rpow_mul hs.le,
    ← mul_assoc, ← Real.rpow_natCast _ d, ← Real.rpow_add hs]
  have e : -(d / 2 : ℝ) * (2 : ℕ) + (d : ℝ) = 0 := by push_cast; ring
  rw [e, Real.rpow_zero, one_mul]

/-! ## Functions of `hD` -/

/-- `G(hD) f(hD) δ_x = (Gf)(hD) δ_x`. -/
theorem opP_pt {h a : ℝ} (hh : h ≠ 0) (ha : 0 < a) {B : ℕ → ℝ} {G : Pos d → ℝ} (hG : CbB a B G)
    (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    opP h G (pt h x f) = pt h x (SchwartzMap.smulLeftCLM ℂ (fun p => (G p : ℂ)) f) := by
  refine fourier_injective (Lp.ext ?_)
  filter_upwards [fourier_fourierMul_ae (hG.memLp_smul (2 * Real.pi * h)) (pt h x f),
    fourier_pt_ae hh x f, fourier_pt_ae hh x (SchwartzMap.smulLeftCLM ℂ (fun p => (G p : ℂ)) f)]
    with ζ h1 h2 h3
  rw [opP, h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply (hG.temperate ha), smul_eq_mul,
    smul_eq_mul]
  ring

/-- For real `χ` the function `x ↦ ⟨χ(hD)δ_x, w⟩` is the continuous representative of `χ(hD)w`. -/
theorem fourierMul_ae_eq_inner_pt {h : ℝ} (hh : h ≠ 0) {χ : 𝓢(Pos d, ℂ)}
    (hχ : ∀ p, conj (χ p) = χ p) (w : L2 d) :
    fourierMul (fun ζ => χ ((2 * Real.pi * h) • ζ)) w =ᵐ[volume] fun x => ⟪pt h x χ, w⟫_ℂ := by
  have e : (fun ζ => χ ((2 * Real.pi * h) • ζ)) = ptS h χ := by ext ζ; rw [ptS_apply hh]
  rw [e]
  exact Kinetic.fourierMul_ae_eq_inner (fun ζ => by rw [ptS_apply hh, hχ]) w

/-! ## The Schwartz representative and the centred operators -/

theorem chr_temperate (x : Pos d) : (chr x).HasTemperateGrowth := by
  refine Complex.hasTemperateGrowth_exp_mul_I.comp
    (f := fun ζ : Pos d => -(2 * Real.pi * ⟪x, ζ⟫_ℝ)) ?_
  exact ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
    (innerSL ℝ x).hasTemperateGrowth).neg

/-- The Schwartz function `ζ ↦ e^{-2πi x·ζ} f(2πhζ)`. -/
def ptH (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (chr x) (ptS h f)

theorem ptH_apply {h : ℝ} (hh : h ≠ 0) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    ptH h x f ζ = chr x ζ * f ((2 * Real.pi * h) • ζ) := by
  rw [ptH, SchwartzMap.smulLeftCLM_apply_apply (chr_temperate x), ptS_apply hh, smul_eq_mul]

/-- The Schwartz function `f(hD)δ_x`. -/
def ptF (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) := 𝓕⁻ (ptH h x f)

theorem fourier_ptF (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) : 𝓕 (ptF h x f) = ptH h x f := by
  rw [ptF, FourierTransform.fourier_fourierInv_eq]

theorem toLp_ptF {h : ℝ} (hh : h ≠ 0) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    (ptF h x f).toLp 2 = pt h x f := by
  refine fourier_injective (Lp.ext ?_)
  rw [SchwartzMap.toLp_fourier_eq, fourier_ptF]
  filter_upwards [(ptH h x f).coeFn_toLp two_ne_zero volume, fourier_pt_ae hh x f] with ζ h1 h2
  rw [h1, h2, ptH_apply hh]

theorem mulp_apply (j : Fin d) (f : 𝓢(Pos d, ℂ)) (p : Pos d) : mulp j f p = (p j : ℂ) * f p := by
  rw [mulp, SchwartzMap.smulLeftCLM_apply_apply, smul_eq_mul]
  exact Complex.hasTemperateGrowth_ofReal.comp
    (EuclideanSpace.proj (𝕜 := ℝ) j : Pos d →L[ℝ] ℝ).hasTemperateGrowth

theorem hasFDerivAt_chr (x ζ : Pos d) : HasFDerivAt (chr x)
    ((-(2 * Real.pi * I) * chr x ζ) • Complex.ofRealCLM.comp (innerSL ℝ x)) ζ := by
  have h1 : HasFDerivAt (fun ζ : Pos d => (((-(2 * Real.pi * ⟪x, ζ⟫_ℝ) : ℝ) : ℂ) * I))
      ((-(2 * Real.pi * I) : ℂ) • Complex.ofRealCLM.comp (innerSL ℝ x)) ζ := by
    have h2 := (Complex.ofRealCLM.comp (innerSL ℝ x)).hasFDerivAt (x := ζ)
    refine (h2.const_mul (-(2 * Real.pi * I) : ℂ)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, innerSL_apply_apply]
    push_cast; ring
  have h3 := h1.cexp
  rw [smul_smul, mul_comm (cexp _)] at h3
  exact h3

theorem fderiv_ptH {h : ℝ} (hh : h ≠ 0) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (ζ : Pos d) (j : Fin d) :
    fderiv ℝ (ptH h x f) ζ (eb j) = -(2 * Real.pi * I) * x j * ptH h x f ζ +
      (2 * Real.pi * h : ℝ) * ptH h x (∂_{eb j} f) ζ := by
  have e : (ptH h x f : Pos d → ℂ) = fun ζ => chr x ζ * f ((2 * Real.pi * h) • ζ) :=
    funext (ptH_apply hh x f)
  have h1 : HasFDerivAt (fun ζ : Pos d => f ((2 * Real.pi * h) • ζ))
      ((fderiv ℝ f ((2 * Real.pi * h) • ζ)).comp
        ((2 * Real.pi * h) • ContinuousLinearMap.id ℝ (Pos d))) ζ :=
    (f.hasFDerivAt _).comp ζ ((hasFDerivAt_id ζ).const_smul (2 * Real.pi * h))
  have h2 : HasFDerivAt (fun ζ : Pos d => chr x ζ * f ((2 * Real.pi * h) • ζ)) _ ζ :=
    (hasFDerivAt_chr x ζ).mul h1
  rw [ptH_apply hh, ptH_apply hh, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [e, h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    innerSL_apply_apply, inner_eb, smul_eq_mul, ContinuousLinearMap.id_apply, map_smul,
    Complex.real_smul]
  ring

section Centred

variable (c : Cen d)

/-- `(y_j-q_j)/a · f(hD)δ_x = (x_j-q_j)/a · f(hD)δ_x + ib (∂_jf)(hD)δ_x`. -/
theorem op_ptF_inl (ha : 0 < c.a) (hb : 0 < c.b) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (j : Fin d) :
    c.op (.inl j) (ptF (c.a * c.b) x f) =
      (((x j - c.q j) / c.a : ℝ) : ℂ) • ptF (c.a * c.b) x f +
        (I * c.b) • ptF (c.a * c.b) x (∂_{eb j} f) := by
  have hab : c.a * c.b ≠ 0 := (mul_pos ha hb).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (c.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have key : 𝓕 (c.op (.inl j) (ptF (c.a * c.b) x f)) =
      𝓕 ((((x j - c.q j) / c.a : ℝ) : ℂ) • ptF (c.a * c.b) x f +
        (I * c.b) • ptF (c.a * c.b) x (∂_{eb j} f)) := by
    rw [fourier_op_inl c ha, FourierTransform.fourier_add, FourierTransform.fourier_smul,
      FourierTransform.fourier_smul, fourier_ptF, fourier_ptF]
    ext ζ
    rw [neg_apply, op_inr_apply, fderiv_ptH hab]
    simp only [add_apply, smul_apply, smul_eq_mul, Cen.dual, PiLp.neg_apply, PiLp.smul_apply]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have h1 := congrArg (fun φ : 𝓢(Pos d, ℂ) => 𝓕⁻ φ) key
  simpa only [FourierTransform.fourierInv_fourier_eq] using h1

/-- `(hD_j-ξ_j)/b · f(hD)δ_x = (1/b) ((p_j-ξ_j)f)(hD)δ_x`. -/
theorem op_ptF_inr (ha : 0 < c.a) (hb : 0 < c.b) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (j : Fin d) :
    c.op (.inr j) (ptF (c.a * c.b) x f) =
      ((c.b⁻¹ : ℝ) : ℂ) • (ptF (c.a * c.b) x (mulp j f) - (c.ξ j : ℂ) • ptF (c.a * c.b) x f) := by
  have hab : c.a * c.b ≠ 0 := (mul_pos ha hb).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (c.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (c.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have key : 𝓕 (c.op (.inr j) (ptF (c.a * c.b) x f)) =
      𝓕 (((c.b⁻¹ : ℝ) : ℂ) •
        (ptF (c.a * c.b) x (mulp j f) - (c.ξ j : ℂ) • ptF (c.a * c.b) x f)) := by
    rw [fourier_op_inr c ha hb, FourierTransform.fourier_smul, FourierTransform.fourier_sub,
      FourierTransform.fourier_smul, fourier_ptF, fourier_ptF]
    ext ζ
    rw [op_inl_apply]
    simp only [sub_apply, smul_apply, smul_eq_mul, Cen.dual, PiLp.smul_apply, ptH_apply hab,
      mulp_apply]
    push_cast
    field_simp
  have h1 := congrArg (fun φ : 𝓢(Pos d, ℂ) => 𝓕⁻ φ) key
  simpa only [FourierTransform.fourierInv_fourier_eq] using h1

variable {c}

/-- The point vectors are in the domain of the centred position operators. -/
theorem rel_pt_inl (ha : 0 < c.a) (hb : 0 < c.b) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (j : Fin d) :
    c.Rel (.inl j) (pt (c.a * c.b) x f) ((((x j - c.q j) / c.a : ℝ) : ℂ) • pt (c.a * c.b) x f +
        (I * c.b) • pt (c.a * c.b) x (∂_{eb j} f)) := by
  have h1 := rel_toLp c (.inl j) (ptF (c.a * c.b) x f)
  rwa [op_ptF_inl c ha hb, toLp_add, toLp_smul, toLp_smul, toLp_ptF (mul_pos ha hb).ne',
    toLp_ptF (mul_pos ha hb).ne'] at h1

/-- The point vectors are in the domain of the centred momentum operators. -/
theorem rel_pt_inr (ha : 0 < c.a) (hb : 0 < c.b) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (j : Fin d) :
    c.Rel (.inr j) (pt (c.a * c.b) x f) (((c.b⁻¹ : ℝ) : ℂ) •
      (pt (c.a * c.b) x (mulp j f) - (c.ξ j : ℂ) • pt (c.a * c.b) x f)) := by
  have h1 := rel_toLp c (.inr j) (ptF (c.a * c.b) x f)
  rwa [op_ptF_inr c ha hb, toLp_smul, toLp_sub, toLp_smul, toLp_ptF (mul_pos ha hb).ne',
    toLp_ptF (mul_pos ha hb).ne'] at h1

/-- `((x_j-q_j)/a) ⟨pt β, u⟩ = ⟨pt β, A_{inl j}u⟩ + ib ⟨pt (∂_jβ), u⟩`. -/
theorem mul_inner_pt_inl (ha : 0 < c.a) (hb : 0 < c.b) (x : Pos d) (β : 𝓢(Pos d, ℂ)) {j : Fin d}
    {u v : L2 d} (h : c.Rel (.inl j) u v) :
    (((x j - c.q j) / c.a : ℝ) : ℂ) * ⟪pt (c.a * c.b) x β, u⟫_ℂ =
      ⟪pt (c.a * c.b) x β, v⟫_ℂ + (I * c.b) * ⟪pt (c.a * c.b) x (∂_{eb j} β), u⟫_ℂ := by
  have h1 := h (ptF (c.a * c.b) x β)
  rw [op_ptF_inl c ha hb, toLp_add, toLp_smul, toLp_smul, toLp_ptF (mul_pos ha hb).ne',
    toLp_ptF (mul_pos ha hb).ne', inner_add_left, inner_smul_left, inner_smul_left, conj_ofReal,
    map_mul, conj_I, conj_ofReal] at h1
  rw [← h1]; ring

/-- `ξ_j ⟨pt β, u⟩ = ⟨pt (p_jβ), u⟩ - b ⟨pt β, A_{inr j}u⟩`. -/
theorem mul_inner_pt_inr (ha : 0 < c.a) (hb : 0 < c.b) (x : Pos d) (β : 𝓢(Pos d, ℂ)) {j : Fin d}
    {u v : L2 d} (h : c.Rel (.inr j) u v) :
    (c.ξ j : ℂ) * ⟪pt (c.a * c.b) x β, u⟫_ℂ =
      ⟪pt (c.a * c.b) x (mulp j β), u⟫_ℂ - c.b * ⟪pt (c.a * c.b) x β, v⟫_ℂ := by
  have hb' : (c.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 := h (ptF (c.a * c.b) x β)
  rw [op_ptF_inr c ha hb, toLp_smul, toLp_sub, toLp_smul, toLp_ptF (mul_pos ha hb).ne',
    toLp_ptF (mul_pos ha hb).ne', inner_smul_left, inner_sub_left, inner_smul_left, conj_ofReal,
    conj_ofReal, ofReal_inv] at h1
  rw [← h1]; field_simp; ring

end Centred

/-! ## The derivative with respect to the point -/

theorem norm_exp_sub_le (θ : ℝ) : ‖cexp (θ * I) - 1 - θ * I‖ ≤ 3 * θ ^ 2 := by
  have hn : ‖(θ * I : ℂ)‖ = |θ| := by simp
  rcases le_total |θ| 1 with h | h
  · have h1 := norm_exp_sub_one_sub_id_le (x := θ * I) (by rwa [hn])
    rw [hn, sq_abs] at h1
    nlinarith [sq_nonneg θ]
  · have h1 : ‖cexp (θ * I) - 1 - θ * I‖ ≤ 1 + 1 + |θ| := by
      refine (norm_sub_le _ _).trans ?_
      rw [hn]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp_ofReal_mul_I, norm_one]
    nlinarith [sq_abs θ]

/-- `|p|² f(p)` as a Schwartz function. -/
def nsqS (f : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) := ∑ j, mulp j (mulp j f)

theorem nsqS_apply (f : 𝓢(Pos d, ℂ)) (p : Pos d) : nsqS f p = ((‖p‖ ^ 2 : ℝ) : ℂ) * f p := by
  rw [nsqS, sum_apply, EuclideanSpace.norm_sq_eq, ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulp_apply, mulp_apply, Real.norm_eq_abs, sq_abs]
  push_cast; ring

/-- The derivative `v ↦ -(i/h) ((v·p)f)(hD)δ_x`. -/
def ptD (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) : Pos d →L[ℝ] L2 d :=
  ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j : Pos d →L[ℝ] ℝ).smulRight (-(I / h) • pt h x (mulp j f))

theorem ptD_apply (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) (v : Pos d) :
    ptD h x f v = pt h x (∑ j, ((v j : ℂ) * -(I / h)) • mulp j f) := by
  rw [ptD, sum_apply, pt_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pt_smul, ContinuousLinearMap.smulRight_apply, mul_smul]
  rfl

/-- Taylor's formula for `x ↦ f(hD)δ_x`. -/
theorem norm_pt_add_sub_le {h : ℝ} (hh : 0 < h) (x v : Pos d) (f : 𝓢(Pos d, ℂ)) :
    ‖pt h (x + v) f - pt h x f - ptD h x f v‖ ≤ 3 / h ^ 2 * ‖v‖ ^ 2 * ‖pt h x (nsqS f)‖ := by
  rw [ptD_apply]
  set g := ∑ j, ((v j : ℂ) * -(I / h)) • mulp j f with hg
  have hpi := Real.pi_pos
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq (pt h x (nsqS f)), FourierTransform.fourier_sub,
    FourierTransform.fourier_sub]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fourier_pt_ae hh.ne' (x + v) f, fourier_pt_ae hh.ne' x f,
    fourier_pt_ae hh.ne' x g, fourier_pt_ae hh.ne' x (nsqS f),
    Lp.coeFn_sub (𝓕 (pt h (x + v) f) - 𝓕 (pt h x f) : L2 d) (𝓕 (pt h x g)),
    Lp.coeFn_sub (𝓕 (pt h (x + v) f) : L2 d) (𝓕 (pt h x f))] with ζ h1 h2 h3 h4 h5 h6
  rw [h5, Pi.sub_apply, h6, Pi.sub_apply, h1, h2, h3, h4, nsqS_apply, chr_add]
  set p := (2 * Real.pi * h) • ζ with hp
  have e1 : g p = (((-(2 * Real.pi * ⟪v, ζ⟫_ℝ) : ℝ) : ℂ) * I) * f p := by
    have e2 : ⟪v, ζ⟫_ℝ = ∑ j, v j * ζ j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [RCLike.inner_apply, mul_comm]; rfl
    rw [hg, sum_apply, e2]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, mulp_apply, hp, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
  have e3 : chr x ζ * chr v ζ * f p - chr x ζ * f p - chr x ζ * g p =
      chr x ζ * (cexp (((-(2 * Real.pi * ⟪v, ζ⟫_ℝ) : ℝ) : ℂ) * I) - 1 -
        ((-(2 * Real.pi * ⟪v, ζ⟫_ℝ) : ℝ) : ℂ) * I) * f p := by
    rw [e1]
    change _ = chr x ζ * (chr v ζ - 1 - _) * f p
    ring
  rw [e3, norm_mul, norm_mul, norm_mul, norm_mul, norm_chr, one_mul, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg ‖p‖), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_exp_sub_le _).trans ?_) (norm_nonneg _)
  have h7 : (2 * Real.pi * ⟪v, ζ⟫_ℝ) ^ 2 ≤ (2 * Real.pi) ^ 2 * (‖v‖ * ‖ζ‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm v ζ))
      (real_inner_le_norm v ζ)) (sq_nonneg _)
  have h8 : ‖p‖ = 2 * Real.pi * h * ‖ζ‖ := by
    rw [hp, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h9 : 3 / h ^ 2 * ‖v‖ ^ 2 * ‖p‖ ^ 2 = 3 * ((2 * Real.pi) ^ 2 * (‖v‖ * ‖ζ‖) ^ 2) := by
    rw [h8]; field_simp
  rw [h9, neg_sq]
  linarith

end Point

open Point

/-! ## The interface -/

/-- P06 (2).  Matrix elements of functions of `hD` between point vectors. -/
theorem inner_pt_opP {h : ℝ} (hh : 0 < h) (x : Pos d) (f g : 𝓢(Pos d, ℂ)) {G : Pos d → ℝ}
    {B : ℕ → ℝ} (hG : CbB 1 B G) : ((2 * Real.pi * h) ^ d : ℝ) * ⟪pt h x f, opP h G (pt h x g)⟫_ℂ =
      ∫ p, conj (f p) * G p * g p := by
  rw [opP_pt hh.ne' zero_lt_one hG, inner_pt_pt hh]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hG.temperate zero_lt_one), smul_eq_mul]
  ring

/-- P06, A13. -/
theorem hasFDerivAt_pt {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    HasFDerivAt (fun x => pt h x f)
      (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j : Pos d →L[ℝ] ℝ).smulRight
        (-(I / h) • pt h x (mulp j f))) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (3 / h ^ 2 * ‖pt h x (nsqS f)‖) (.of_forall fun v => ?_)
  refine (norm_pt_add_sub_le hh x v f).trans (le_of_eq ?_)
  rw [norm_pow, norm_norm]; ring

end Op

end NextOrder
