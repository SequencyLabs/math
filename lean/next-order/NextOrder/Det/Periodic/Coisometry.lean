module

public import NextOrder.Det.Periodic.Momenta

/-!
# The coisometry `W` (Step 3)

`W` acts on the Fourier side by `f̂ ↦ q^{1/2} f̂ ∘ σ`, `σ = sig i₀ ε q`.  It is the adjoint of an
isometry, `W W* = 1` (`exists_coisometry`), because it is isometric on the functions `f` with
`f̂ = 0` outside of the slab, and maps them onto `L²`.

The first part of the file translates `Characters.lean` to the Fourier side:
`fourierMul_comm_of_shift`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate SchwartzMap

namespace NextOrder.PerDet

open Loc (L2 latt)

variable {d : ℕ}

theorem memLp_char' (c : Pos d) :
    MemLp (fun x : Pos d => (Real.fourierChar (inner ℝ c x) : ℂ)) ∞ (volume : Measure (Pos d)) :=
  memLp_top_of_bound (by
    have := Real.continuous_fourierChar
    exact (by fun_prop : Continuous _).aestronglyMeasurable) 1 (.of_forall fun ξ => by simp)

/-- The Fourier transform of `e^{2πi c·x} f` is the translate of `f̂` by `c`. -/
theorem fourier_char_mul (c : Pos d) (f : L2 d) :
    (𝓕 (mulFn (fun x => (Real.fourierChar (inner ℝ c x) : ℂ)) f) : L2 d) =
      Kinetic.shift c (𝓕 f : L2 d) := by
  -- the same statement for the inverse transform
  have key : ∀ g : L2 d, (𝓕⁻ (Kinetic.shift c g) : L2 d) =
      mulFn (fun x => (Real.fourierChar (inner ℝ c x) : ℂ)) (𝓕⁻ g) := by
    have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := Pos d) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    intro g
    refine DenseRange.induction_on (p := fun g : L2 d => (𝓕⁻ (Kinetic.shift c g) : L2 d) =
      mulFn (fun x => (Real.fourierChar (inner ℝ c x) : ℂ)) (𝓕⁻ g)) hd g ?_ ?_
    · exact isClosed_eq
        ((Lp.fourierTransformₗᵢ (Pos d) ℂ).symm.continuous.comp (Kinetic.shift c).continuous)
        ((mulFn _).continuous.comp (Lp.fourierTransformₗᵢ (Pos d) ℂ).symm.continuous)
    · intro φ
      have h1 : Kinetic.shift c (φ.toLp 2 : L2 d) = (φ.compSubConstCLM ℂ c).toLp 2 := by
        refine Lp.ext ?_
        filter_upwards [shift_ae c (φ.toLp 2 : L2 d),
          (φ.compSubConstCLM ℂ c).coeFn_toLp two_ne_zero,
          (measurePreserving_sub_right volume c).quasiMeasurePreserving.ae_eq_comp
            (φ.coeFn_toLp two_ne_zero)] with x h1 h2 h3
        rw [h1, h2]
        simpa using h3
      rw [SchwartzMap.toLpCLM_apply, h1, SchwartzMap.toLp_fourierInv_eq,
        SchwartzMap.toLp_fourierInv_eq]
      refine Lp.ext ?_
      filter_upwards [(𝓕⁻ (φ.compSubConstCLM ℂ c)).coeFn_toLp two_ne_zero volume,
        mulFn_ae (memLp_char' c) ((𝓕⁻ φ).toLp 2 : L2 d),
        (𝓕⁻ φ).coeFn_toLp two_ne_zero volume] with x h1 h2 h3
      rw [h1, h2, h3, smul_eq_mul]
      exact fourierInv_of_translate (fun ξ => by simp) x
  have h := key (𝓕 f)
  rw [FourierTransform.fourierInv_fourier_eq] at h
  rw [← h, FourierTransform.fourier_fourierInv_eq]

theorem chr_eq (L : ℝ) (k : Fin d → ℤ) (x : Pos d) :
    chr L k x = (Real.fourierChar (inner ℝ (latt (1 / L) k) x) : ℂ) := by
  rw [chr, Real.fourierChar_apply]
  congr 1
  have : inner ℝ (latt (1 / L) k) x = ∑ i, (k i : ℝ) * (x i / L) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RCLike.inner_apply, conj_trivial]
    ring
  rw [this]; push_cast; ring

/-- The Fourier transform of `e^{2πi k·x/L} f` is the translate of `f̂` by `k/L`. -/
theorem fourier_chr_mul (L : ℝ) (k : Fin d → ℤ) (f : L2 d) :
    (𝓕 (mulFn (chr L k) f) : L2 d) = Kinetic.shift (latt (1 / L) k) (𝓕 f : L2 d) := by
  rw [← fourier_char_mul]
  congr 3
  funext x
  exact chr_eq L k x

/-- An operator that commutes with the translations by `Λℤ^d` commutes with the functions of the
momentum of period `1/Λ`. -/
theorem fourierMul_comm_of_shift {Λ : ℝ} (hΛ : 0 < Λ) {X : L2 d →L[ℂ] L2 d}
    (hX : CommLatt Λ X) {n : Pos d → ℂ}
    (hn : Measurable n) {C : ℝ} (hb : ∀ x, ‖n x‖ ≤ C) (hp : ∀ k x, n (x + latt (1 / Λ) k) = n x)
    (f : L2 d) : X (fourierMul n f) = fourierMul n (X f) := by
  let U := Lp.fourierTransformₗᵢ (Pos d) ℂ
  let Y : L2 d →L[ℂ] L2 d := (U : L2 d →L[ℂ] L2 d) ∘L X ∘L (U.symm : L2 d →L[ℂ] L2 d)
  have hY : ∀ g : L2 d, Y (𝓕 g) = 𝓕 (X g) := fun g => by
    change U (X (U.symm (U g))) = U (X g)
    rw [U.symm_apply_apply]
  have hYc : ∀ k g, Y (mulFn (chr (1 / Λ) k) g) = mulFn (chr (1 / Λ) k) (Y g) := fun k g => by
    obtain ⟨g, rfl⟩ : ∃ g', (𝓕 g' : L2 d) = g := ⟨𝓕⁻ g, FourierTransform.fourier_fourierInv_eq g⟩
    have e : chr (d := d) (1 / Λ) k =
        fun ξ => (Real.fourierChar (-inner ℝ (latt Λ (-k)) ξ) : ℂ) := by
      funext ξ
      have h1 : -inner ℝ (latt Λ (-k)) ξ = inner ℝ (latt (1 / (1 / Λ)) k) ξ := by
        rw [map_neg (latt Λ) k, inner_neg_left (𝕜 := ℝ) (latt Λ k) ξ, neg_neg, one_div_one_div]
      rw [h1, chr_eq]
    have e2 : ∀ g' : L2 d, mulFn (chr (1 / Λ) k) (𝓕 g') = 𝓕 (Kinetic.shift (latt Λ (-k)) g') :=
      fun g' => by rw [fourier_shift, e]
    rw [e2, hY, hX, hY, e2]
  have h := mulFn_comm_of_chr (one_div_pos.2 hΛ) hYc hn hb hp (𝓕 f)
  rw [← fourier_fourierMul, hY, hY, ← fourier_fourierMul] at h
  exact fourier_injective h

variable (i₀ : Fin d) {ε q : ℝ}

/-- A left inverse of `sig`. -/
def tau (i₀ : Fin d) (ε q : ℝ) (ζ : Pos d) : Pos d :=
  WithLp.toLp 2 (Function.update ζ.ofLp i₀
    (ε * (⌊ζ i₀ / ε⌋ + (Int.fract (ζ i₀ / ε) - q) / q)))

theorem measurable_tau (ε q : ℝ) : Measurable (tau i₀ ε q) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  by_cases hi : i = i₀
  · subst hi
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne hi]
    fun_prop

theorem tau_sig (hε : 0 < ε) (hq0 : 0 < q) (hq : q ≤ 1 / 2) (ζ : Pos d) :
    tau i₀ ε q (sig i₀ ε q ζ) = ζ := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    have h0 := Int.fract_nonneg (ζ i / ε)
    have h1 := Int.fract_lt_one (ζ i / ε)
    have e : sig i ε q ζ i / ε = sg q (ζ i / ε) := by rw [sig_same]; field_simp
    have fl : ⌊sg q (ζ i / ε)⌋ = ⌊ζ i / ε⌋ := by
      rw [Int.floor_eq_iff, sg]
      constructor <;> nlinarith
    simp only [tau, Function.update_self]
    rw [e, Int.fract, fl, sg]
    have h2 := Int.floor_add_fract (ζ i / ε)
    field_simp
    have h3 : ε * (⌊ζ i / ε⌋ + Int.fract (ζ i / ε)) = ζ i := by rw [h2]; field_simp
    linear_combination q * h3
  · simp only [tau, Function.update_of_ne hi]
    exact sig_ne _ _ _ _ hi

theorem sig_mem_slab (hε : 0 < ε) (hq0 : 0 < q) (hq : q ≤ 1 / 2) (ζ : Pos d) :
    sig i₀ ε q ζ ∈ slab i₀ ε q := by
  have h0 := Int.fract_nonneg (ζ i₀ / ε)
  have h1 := Int.fract_lt_one (ζ i₀ / ε)
  have e : sig i₀ ε q ζ i₀ / ε = sg q (ζ i₀ / ε) := by rw [sig_same]; field_simp
  have fl : ⌊sg q (ζ i₀ / ε)⌋ = ⌊ζ i₀ / ε⌋ := by
    rw [Int.floor_eq_iff, sg]
    constructor <;> nlinarith
  change Int.fract (sig i₀ ε q ζ i₀ / ε) ∈ Ico q (2 * q)
  rw [e, Int.fract, fl, sg, mem_Ico]
  constructor <;> nlinarith

/-- The preimage of a null set under `sig` is a null set. -/
theorem qmp_sig (hε : 0 < ε) (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    QuasiMeasurePreserving (sig (d := d) i₀ ε q) volume volume := by
  refine ⟨(measurable_sig i₀ ε q).aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply (measurable_sig i₀ ε q) hN]
  have h := lintegral_sig i₀ hε hq0 hq (F := N.indicator 1) (measurable_one.indicator hN)
  have h1 : ∫⁻ ζ in slab i₀ ε q, N.indicator 1 ζ = 0 := by
    refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) bot_le
    rw [lintegral_indicator_one hN, h0]
  have h2 : ∫⁻ ζ, N.indicator (1 : Pos d → ℝ≥0∞) (sig i₀ ε q ζ) = volume (sig i₀ ε q ⁻¹' N) := by
    rw [← lintegral_indicator_one ((measurable_sig i₀ ε q) hN)]
    rfl
  rw [h1, h2, mul_eq_zero] at h
  exact h.resolve_left (by simpa using hq0)

/-- `W` acts on the Fourier side by `f̂ ↦ q^{1/2} f̂ ∘ σ`, `σ = sig i₀ ε q`, and its adjoint is an
isometry. -/
structure IsCoisometry (i₀ : Fin d) (ε q : ℝ) (W : L2 d →L[ℂ] L2 d) : Prop where
  /-- `(W f)^ = q^{1/2} f^ ∘ σ`. -/
  fourier_ae : ∀ f, (𝓕 (W f) : L2 d) =ᵐ[volume]
    fun ζ => ((√q : ℝ) : ℂ) * (𝓕 f : L2 d) (sig i₀ ε q ζ)
  /-- `W W* = 1`. -/
  apply_adjoint : ∀ g, W (ContinuousLinearMap.adjoint W g) = g

/-- **The coisometry `W` exists.** -/
theorem exists_coisometry (hε : 0 < ε) (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    ∃ W : L2 d →L[ℂ] L2 d, IsCoisometry i₀ ε q W := by
  have hsm := qmp_sig (d := d) i₀ hε hq0 hq
  have sq : ‖((√q : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal q := enorm_sqrt_sq hq0.le
  -- norms
  have nrm : ∀ φ : L2 d, ∫⁻ ζ, ‖((√q : ℝ) : ℂ) * φ (sig i₀ ε q ζ)‖ₑ ^ 2 =
      ∫⁻ ζ in slab i₀ ε q, ‖φ ζ‖ₑ ^ 2 := fun φ => by
    have m1 : Measurable fun ζ => ‖φ ζ‖ₑ ^ 2 :=
      (Lp.stronglyMeasurable φ).measurable.eNorm.pow_const 2
    have m2 : Measurable fun ζ => ‖φ (sig i₀ ε q ζ)‖ₑ ^ 2 := m1.comp (measurable_sig i₀ ε q)
    rw [← lintegral_sig i₀ hε hq0 hq m1, ← lintegral_const_mul _ m2]
    refine lintegral_congr fun ζ => ?_
    rw [eNorm_mul, mul_pow, sq]
  have mem : ∀ φ : L2 d, MemLp (fun ζ => ((√q : ℝ) : ℂ) * φ (sig i₀ ε q ζ)) 2 volume := fun φ =>
    Loc.memLp_two_of_lintegral ((((Lp.stronglyMeasurable φ).comp_measurable
      (measurable_sig i₀ ε q)).const_mul _).aestronglyMeasurable) (by
        rw [nrm]
        refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
        rw [← lp_enorm_sq]; finiteness)
  let C₀ : L2 d →ₗ[ℂ] L2 d :=
    { toFun := fun φ => (mem φ).toLp
      map_add' := fun φ ψ => by
        refine Lp.ext ?_
        filter_upwards [(mem (φ + ψ)).coeFn_toLp, (mem φ).coeFn_toLp, (mem ψ).coeFn_toLp,
          Lp.coeFn_add (mem φ).toLp (mem ψ).toLp, hsm.ae_eq_comp (Lp.coeFn_add φ ψ)]
          with ζ a1 a2 a3 a4 a5
        have a5' : (φ + ψ : L2 d) (sig i₀ ε q ζ) = φ (sig i₀ ε q ζ) + ψ (sig i₀ ε q ζ) := a5
        rw [a1, a4, Pi.add_apply, a2, a3, a5']; ring
      map_smul' := fun c φ => by
        refine Lp.ext ?_
        filter_upwards [(mem (c • φ)).coeFn_toLp, (mem φ).coeFn_toLp,
          Lp.coeFn_smul c ((mem φ).toLp : L2 d), hsm.ae_eq_comp (Lp.coeFn_smul c φ)]
          with ζ a1 a2 a3 a4
        have a4' : (c • φ : L2 d) (sig i₀ ε q ζ) = c • φ (sig i₀ ε q ζ) := a4
        rw [a1, RingHom.id_apply, a3, Pi.smul_apply, a2, a4', smul_eq_mul, smul_eq_mul]; ring }
  have hC₀ : ∀ φ, C₀ φ =ᵐ[volume] fun ζ => ((√q : ℝ) : ℂ) * φ (sig i₀ ε q ζ) := fun φ =>
    (mem φ).coeFn_toLp
  have nC₀ : ∀ φ, ‖C₀ φ‖ₑ ^ 2 = ∫⁻ ζ in slab i₀ ε q, ‖φ ζ‖ₑ ^ 2 := fun φ => by
    rw [← nrm, lp_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [hC₀ φ] with ζ h
    rw [h]
  have bC₀ : ∀ φ, ‖C₀ φ‖ ≤ 1 * ‖φ‖ := fun φ => by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_sq, ofReal_norm_sq, nC₀,
      lp_enorm_sq]
    exact setLIntegral_le_lintegral _ _
  let C : L2 d →L[ℂ] L2 d := C₀.mkContinuous 1 bC₀
  let U := Lp.fourierTransformₗᵢ (Pos d) ℂ
  let W : L2 d →L[ℂ] L2 d := (U.symm : L2 d →L[ℂ] L2 d) ∘L C ∘L (U : L2 d →L[ℂ] L2 d)
  have hW : ∀ f, (𝓕 (W f) : L2 d) = C₀ (𝓕 f) := fun f => by
    change U (U.symm (C₀ (U f))) = _
    rw [U.apply_symm_apply]; rfl
  have nW : ∀ f, ‖W f‖ ≤ ‖f‖ := fun f => by
    rw [← Lp.norm_fourier_eq (W f), hW, ← Lp.norm_fourier_eq f]
    exact (bC₀ _).trans (one_mul _).le
  refine ⟨W, fun f => by rw [hW]; exact hC₀ _, fun g => ?_⟩
  -- a preimage of `g` with the same norm
  set γ : L2 d := 𝓕 g with hγ
  set F : Pos d → ℂ := (slab i₀ ε q).indicator fun ζ => ((√q : ℝ) : ℂ)⁻¹ * γ (tau i₀ ε q ζ) with hF
  have mF : StronglyMeasurable F := (((Lp.stronglyMeasurable γ).comp_measurable
    (measurable_tau i₀ ε q)).const_mul _).indicator (measurableSet_slab i₀ ε q)
  have Fs : ∀ ζ, ((√q : ℝ) : ℂ) * F (sig i₀ ε q ζ) = γ ζ := fun ζ => by
    rw [hF, indicator_of_mem (sig_mem_slab i₀ hε hq0 hq ζ), tau_sig i₀ hε hq0 hq, ← mul_assoc,
      mul_inv_cancel₀ (by simpa using (Real.sqrt_pos.2 hq0).ne'), one_mul]
  have nF : ∫⁻ ζ, ‖F ζ‖ₑ ^ 2 = ‖γ‖ₑ ^ 2 := by
    have h1 : ∫⁻ ζ, ‖F ζ‖ₑ ^ 2 = ∫⁻ ζ in slab i₀ ε q, ‖F ζ‖ₑ ^ 2 := by
      rw [← lintegral_indicator (measurableSet_slab i₀ ε q)]
      refine lintegral_congr fun ζ => ?_
      by_cases h : ζ ∈ slab i₀ ε q
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hF, indicator_of_notMem h]; simp
    have m1 : Measurable fun ζ => ‖F ζ‖ₑ ^ 2 := mF.measurable.eNorm.pow_const 2
    have m2 : Measurable fun ζ => ‖F (sig i₀ ε q ζ)‖ₑ ^ 2 := m1.comp (measurable_sig i₀ ε q)
    rw [h1, ← lintegral_sig i₀ hε hq0 hq m1, ← lintegral_const_mul _ m2, lp_enorm_sq]
    refine lintegral_congr fun ζ => ?_
    rw [← Fs ζ, eNorm_mul, mul_pow, sq]
  have FL : MemLp F 2 volume := Loc.memLp_two_of_lintegral mF.aestronglyMeasurable (by
    rw [nF]; finiteness)
  set f : L2 d := 𝓕⁻ (FL.toLp F : L2 d) with hf
  have ff : (𝓕 f : L2 d) = FL.toLp F := FourierTransform.fourier_fourierInv_eq _
  have Wf : W f = g := by
    refine fourier_injective (Lp.ext ?_)
    rw [hW, ff]
    filter_upwards [hC₀ (FL.toLp F), hsm.ae_eq_comp FL.coeFn_toLp] with ζ h1 h2
    have h2' : (FL.toLp F : L2 d) (sig i₀ ε q ζ) = F (sig i₀ ε q ζ) := h2
    rw [h1, h2', Fs]
  have nf : ‖f‖ = ‖g‖ := by
    rw [← Lp.norm_fourier_eq f, ff, ← Lp.norm_fourier_eq g]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    refine (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 ?_
    rw [ofReal_norm_sq, ofReal_norm_sq, ← hγ, ← nF, lp_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [FL.coeFn_toLp] with ζ h
    rw [h]
  -- so it is `W* g`
  have nA : ‖ContinuousLinearMap.adjoint W g‖ ≤ ‖g‖ := by
    have h1 : ‖ContinuousLinearMap.adjoint W‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact W.opNorm_le_bound zero_le_one fun f => (nW f).trans (one_mul _).ge
    exact ((ContinuousLinearMap.adjoint W).le_opNorm g).trans
      (mul_le_of_le_one_left (norm_nonneg _) h1)
  have e : ContinuousLinearMap.adjoint W g = f := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    have h1 := norm_sub_sq (𝕜 := ℂ) (ContinuousLinearMap.adjoint W g) f
    rw [ContinuousLinearMap.adjoint_inner_left, Wf, inner_self_eq_norm_sq_to_K, nf] at h1
    have h2 : RCLike.re ((((‖g‖ : ℝ) : ℂ)) ^ 2) = ‖g‖ ^ 2 := by norm_cast
    have h2' := h1.trans (by rw [show RCLike.re (((RCLike.ofReal ‖g‖ : ℂ)) ^ 2) = ‖g‖ ^ 2 from h2])
    have h3 : ‖ContinuousLinearMap.adjoint W g‖ ^ 2 ≤ ‖g‖ ^ 2 := by gcongr
    have h4 : ‖ContinuousLinearMap.adjoint W g - f‖ ^ 2 ≤ 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _)) |>.le
  rw [e, Wf]

end NextOrder.PerDet
