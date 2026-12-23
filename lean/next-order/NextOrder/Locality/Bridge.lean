module

public import NextOrder.Locality.Trace
public import NextOrder.Locality.LocGrad
public import NextOrder.Locality.Glue

/-!
# Periodic operators and families of orbitals
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Bridge

theorem enorm_inner_flip (x y : L2 d) : ‖⟪x, y⟫_ℂ‖ₑ = ‖⟪y, x⟫_ℂ‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

/-- The cut-off gradient as a function of the momentum; it commutes with translations. -/
def mom (d m : ℕ) : L2 d →L[ℂ] L2 d := fourierMul (cutSymbol d m)

theorem enorm_mom (m : ℕ) (f : L2 d) : ‖mom d m f‖ₑ = ‖cutGrad m f‖ₑ := by
  have h1 : ‖mom d m f‖ = ‖cutGrad m f‖ := by
    rw [← Lp.norm_fourier_eq, mom, fourier_fourierMul]
    refine congrArg norm (Lp.ext ?_)
    filter_upwards [mulFn_ae (Lp.memLp (cutSymbol d m)) (𝓕 f : L2 d),
      mulOp_ae (cutSymbol d m) (𝓕 f : L2 d)] with x h1 h2
    rw [h1]
    exact h2.symm
  rw [← ofReal_norm, ← ofReal_norm, h1]

theorem tsum_dirichlet_eq_iSup {ι : Type} (f : ι → L2 d) :
    ∑' i, dirichlet (f i : Pos d → ℂ) = ⨆ m : ℕ, ∑' i, ‖mom d m (f i)‖ₑ ^ 2 := by
  simp_rw [dirichlet_eq_iSup, enorm_mom]
  exact tsum_iSup_mono _ fun _ => cutGrad_mono _

theorem mom_shift (m : ℕ) (a : Pos d) (f : L2 d) : mom d m (shift a f) = shift a (mom d m f) :=
  (shift_fourierMul _ _ _).symm

theorem opSqrt_one : opSqrt (1 : L2 d →L[ℂ] L2 d) = 1 := opSqrt_unique (mul_one _) zero_le_one

theorem kineticPer_eq_tsum (Λ : ℝ) (γ : L2 d →L[ℂ] L2 d) {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) :
    kineticPer Λ γ = ∑' k, dirichlet (opSqrt γ (cut (cell d Λ) (b k)) : Pos d → ℂ) := by
  set F : L2 d → ℝ≥0∞ := fun f => dirichlet (opSqrt γ (cut (cell d Λ) f) : Pos d → ℂ) with hF
  have e : kineticPer Λ γ = formTrace 1 F := by simp only [formTrace, opSqrt_one]; rfl
  rw [e]
  refine le_antisymm (iSup_le fun N => iSup₂_le fun u hu => ?_) ?_
  · rw [opSqrt_one, ← tsum_fintype (L := .unconditional _)]
    simp only [hF, one_apply_eq_self]
    rw [tsum_dirichlet_eq_iSup, tsum_dirichlet_eq_iSup]
    exact iSup_mono fun m => tsum_sq_le_basis (mom d m ∘L opSqrt γ ∘L cut (cell d Λ)) hu b
  · have := sum_le_formTrace (1 : L2 d →L[ℂ] L2 d) F b.orthonormal
    simpa only [opSqrt_one, one_apply_eq_self] using this

theorem opSqrt_shift {γ : L2 d →L[ℂ] L2 d} (hγ : 0 ≤ γ) {a : Pos d}
    (h : ∀ f, γ (shift a f) = shift a (γ f)) (f : L2 d) :
    opSqrt γ (shift a f) = shift a (opSqrt γ f) := by
  set U : L2 d ≃ₗᵢ[ℂ] L2 d := shift a with hU
  have h1 := opSqrt_unique (γ := γ)
    (S := (U : L2 d →L[ℂ] L2 d) ∘L opSqrt γ ∘L (U.symm : L2 d →L[ℂ] L2 d)) (by
      ext1 x
      change U (opSqrt γ (U.symm (U (opSqrt γ (U.symm x))))) = γ x
      rw [U.symm_apply_apply, ← mul_apply_eq_comp, opSqrt_mul_self γ hγ, ← h, U.apply_symm_apply])
    (unitary_conj_nonneg U (opSqrt_nonneg γ))
  have h2 := congrArg (fun T : L2 d →L[ℂ] L2 d => T (U f)) h1
  rw [h2]
  change U (opSqrt γ (U.symm (U f))) = _
  rw [U.symm_apply_apply]

theorem aemeasurable_of_latDensity {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    {ρ : Pos d → ℝ} (hρ : IsLatDensity v Q ρ) : AEMeasurable ρ := by
  obtain ⟨G, hG⟩ := exists_grad_of_gradOn hρ.grad
  refine ((aestronglyMeasurable_of_loc hG.memLp).aemeasurable.pow_const 2).congr ?_
  filter_upwards [hρ.nonneg] with x hx using Real.sq_sqrt hx

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)} {ρ : Pos d → ℝ}

/-- From an operator to a family: the vectors `γ^{1/2} 1_Q b_k` are admissible generators. -/
theorem exists_family_of_operator (hQ : IsTiling v Q) (hρ : IsLatDensity v Q ρ)
    {γ : L2 d →L[ℂ] L2 d} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hc : ∀ a f, γ (shift (v a) f) = shift (v a) (γ f))
    (hd : ∀ E : Set (Pos d), MeasurableSet E →
      formTrace γ (fun f => ∫⁻ x in E, ‖f x‖ₑ ^ 2) = ∫⁻ x in E, ENNReal.ofReal (ρ x))
    {κ : Type} [Countable κ] (b : HilbertBasis κ ℂ (L2 d)) :
    latInf v ρ ≤ ∑' k, dirichlet (opSqrt γ (cut Q (b k)) : Pos d → ℂ) := by
  have := hQ.countable
  have hm := hQ.measurableSet
  set S := opSqrt γ with hS
  have cS : ∀ a f, S (shift (v a) f) = shift (v a) (S f) := fun a => opSqrt_shift h0 (hc a)
  have sS : ∀ x y : L2 d, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := sqrt_symm γ
  refine latInf_le (g := fun k => S (cut Q (b k))) (fun h => ?_) ?_
  · rw [tsum_prod']
    calc ∑' a, ∑' k, ‖⟪shift (v a) (S (cut Q (b k))), h⟫_ℂ‖ₑ ^ 2
        = ∑' a, ‖cut Q (shift (v (-a)) (S h))‖ₑ ^ 2 := tsum_congr fun a => by
          rw [← b.tsum_eNorm_inner_sq]
          refine tsum_congr fun k => ?_
          rw [inner_shift_left, sS, inner_cut_left, map_neg, ← map_neg v, cS]
      _ = ‖S h‖ₑ ^ 2 := by
          rw [← tsum_cut_shift hQ (S h)]
          exact (Equiv.neg A).tsum_eq fun a => ‖cut Q (shift (v a) (S h))‖ₑ ^ 2
      _ ≤ ‖h‖ₑ ^ 2 := by
          rw [← ofReal_norm_sq, ← ofReal_norm_sq, norm_sqrt_sq h0]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := (ContinuousLinearMap.le_def.1 h1).re_inner_nonneg_right h
          rw [sub_apply, inner_sub_right, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
            map_sub] at h3
          have h4 : RCLike.re ((‖h‖ : ℂ) ^ 2) = ‖h‖ ^ 2 := by norm_cast
          have h5 : RCLike.re ⟪h, γ h⟫_ℂ = (⟪h, γ h⟫_ℂ).re := rfl
          have h6 := h4 ▸ h3
          linarith
  · have mo : ∀ p : A × κ, AEMeasurable fun x => ‖orbit v (fun k => S (cut Q (b k))) p x‖ₑ ^ 2 :=
      fun p => aemeasurable_enorm_sq _
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (AEMeasurable.tsum mo)
      (aemeasurable_of_latDensity hρ).ennreal_ofReal fun E hE _ => ?_
    rw [lintegral_tsum fun p => (mo p).restrict, ← hd E hE]
    simp_rw [← enorm_cut_sq hE]
    rw [formTrace_eq_tsum γ (cut E) b, tsum_prod']
    let X : A → L2 d →L[ℂ] L2 d := fun a =>
      cut E ∘L (shift (K := ℂ) (v a)).toLinearIsometry.toContinuousLinearMap ∘L S ∘L cut Q
    have hX : ∀ a f, ContinuousLinearMap.adjoint (X a) f = cut Q (shift (v (-a)) (S (cut E f))) :=
      fun a f => by
        refine ext_inner_right ℂ fun h => ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪f, cut E (shift (v a) (S (cut Q h)))⟫_ℂ = _
        rw [← inner_cut_left (Q := E), inner_cut_left (Q := Q), inner_shift_left, map_neg, neg_neg,
          sS, cS]
    calc ∑' a, ∑' k, ‖cut E (orbit v (fun k => S (cut Q (b k))) (a, k))‖ₑ ^ 2
        = ∑' a, ∑' k, ‖cut Q (shift (v (-a)) (S (cut E (b k))))‖ₑ ^ 2 := tsum_congr fun a => by
          refine (tsum_sq_eq_adjoint (X a) b b).trans (tsum_congr fun k => ?_)
          rw [hX]
      _ = ∑' k, ‖S (cut E (b k))‖ₑ ^ 2 := by
          rw [tsum_comm]
          refine tsum_congr fun k => ?_
          rw [← tsum_cut_shift hQ (S (cut E (b k)))]
          exact (Equiv.neg A).tsum_eq fun a => ‖cut Q (shift (v a) (S (cut E (b k))))‖ₑ ^ 2
      _ = ∑' k, ‖cut E (S (b k))‖ₑ ^ 2 := by
          refine (tsum_sq_eq_adjoint (S ∘L cut E) b b).trans (tsum_congr fun k => ?_)
          congr 2
          refine ext_inner_right ℂ fun h => ?_
          rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
            inner_cut_left, sS]

/-- The analysis operator `h ↦ (⟨ψ_i, h⟩)_i` of a Bessel family. -/
theorem exists_analysis {ι : Type} {ψ : ι → L2 d} (hψ : IsBessel ψ) :
    ∃ T : L2 d →L[ℂ] lp (fun _ : ι => ℂ) 2, ‖T‖ ≤ 1 ∧ ∀ h i, T h i = ⟪ψ i, h⟫_ℂ := by
  have mem : ∀ h : L2 d, Memℓp (fun i => ⟪ψ i, h⟫_ℂ) 2 := fun h => by
    refine memℓp_gen ?_
    simpa using hψ.summable h
  let T₀ : L2 d →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 :=
    { toFun := fun h => ⟨fun i => ⟪ψ i, h⟫_ℂ, mem h⟩
      map_add' := fun x y => by ext i; exact inner_add_right (𝕜 := ℂ) (ψ i) x y
      map_smul' := fun c x => by ext i; exact inner_smul_right (𝕜 := ℂ) (ψ i) x c }
  have hb : ∀ h, ‖T₀ h‖ ≤ 1 * ‖h‖ := fun h => by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := lp.hasSum_norm (p := 2) (by norm_num) (T₀ h)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
    exact hasSum_le_of_sum_le h1 fun s => hψ.sum_le s h
  exact ⟨T₀.mkContinuous 1 hb, T₀.mkContinuous_norm_le zero_le_one hb, fun h i => rfl⟩

/-- From a family to an operator: `γ = C* C` with the analysis operator `C` of the orbit. -/
theorem exists_operator_of_family (hQ : IsTiling v Q) {g : ℕ → L2 d} (hg : IsBessel (orbit v g))
    (hd : ∀ᵐ x, ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) {κ : Type}
    (b : HilbertBasis κ ℂ (L2 d)) : ∃ γ : L2 d →L[ℂ] L2 d, 0 ≤ γ ∧ γ ≤ 1 ∧
      (∀ a f, γ (shift (v a) f) = shift (v a) (γ f)) ∧
      (∀ E : Set (Pos d), MeasurableSet E →
        formTrace γ (fun f => ∫⁻ x in E, ‖f x‖ₑ ^ 2) = ∫⁻ x in E, ENNReal.ofReal (ρ x)) ∧
      ∑' k, dirichlet (opSqrt γ (cut Q (b k)) : Pos d → ℂ) = ∑' n, dirichlet (g n : Pos d → ℂ) := by
  have := hQ.countable
  have hm := hQ.measurableSet
  obtain ⟨T, hT1, hT⟩ := exists_analysis hg
  let b₀ : HilbertBasis (A × ℕ) ℂ (lp (fun _ : A × ℕ => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  set F := ContinuousLinearMap.adjoint T with hF
  have hF' : ContinuousLinearMap.adjoint F = T := ContinuousLinearMap.adjoint_adjoint T
  have hFb : ∀ p, F (b₀ p) = orbit v g p := fun p => by
    refine ext_inner_right ℂ fun h => ?_
    rw [hF, ContinuousLinearMap.adjoint_inner_left, ← hT h p, ← b₀.repr_apply_apply]
    rfl
  have hTn : ∀ h, ‖T h‖ₑ ^ 2 = ∑' p, ‖⟪orbit v g p, h⟫_ℂ‖ₑ ^ 2 := fun h => by
    rw [← b₀.tsum_eNorm_inner_sq]
    refine tsum_congr fun p => ?_
    rw [← hT h p, ← b₀.repr_apply_apply]
    rfl
  set γ : L2 d →L[ℂ] L2 d := F ∘L ContinuousLinearMap.adjoint F with hγ
  have hγ0 : 0 ≤ γ := factor_nonneg F
  have hin : ∀ x y, ⟪γ x, y⟫_ℂ = ⟪T x, T y⟫_ℂ := fun x y => by
    rw [hγ, ContinuousLinearMap.comp_apply, hF', hF, ContinuousLinearMap.adjoint_inner_left]
  have hS : ∀ y, ‖opSqrt γ y‖ₑ ^ 2 = ‖T y‖ₑ ^ 2 := fun y => by
    rw [← ofReal_norm_sq, ← ofReal_norm_sq, norm_sqrt_sq hγ0, ← inner_conj_symm, hin,
      inner_self_eq_norm_sq_to_K]
    congr 1
    norm_cast
  have hc : ∀ a f, γ (shift (v a) f) = shift (v a) (γ f) := fun a f => by
    refine ext_inner_right ℂ fun y => ?_
    rw [hin, inner_shift_left, hin, lp.inner_eq_tsum, lp.inner_eq_tsum,
      ← ((Equiv.addRight a).prodCongr (Equiv.refl ℕ)).tsum_eq]
    refine tsum_congr fun p => ?_
    have e : ∀ h, ⟪orbit v g (p.1 + a, p.2), h⟫_ℂ = ⟪orbit v g p, shift (-v a) h⟫_ℂ := fun h => by
      rw [← inner_shift_left, orbit, orbit, shift_shift, map_add, add_comm]
    simp only [hT]
    change ⟪⟪orbit v g (p.1 + a, p.2), _⟫_ℂ, ⟪orbit v g (p.1 + a, p.2), _⟫_ℂ⟫_ℂ = _
    rw [e, e, shift_shift, neg_add_cancel, shift_zero]
  refine ⟨γ, hγ0, ?_, hc, fun E hE => ?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have h1 : ⟪(1 - γ) x, x⟫_ℂ = ((‖x‖ ^ 2 - ‖T x‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, inner_sub_left, one_apply_eq_self, hin, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : ‖T x‖ ≤ ‖x‖ := (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hT1)
    rw [h1, RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact ⟨rfl, sub_nonneg.2 (by gcongr)⟩
  · simp_rw [← enorm_cut_sq hE]
    rw [hγ, formTrace_factor F (cut E) b₀]
    simp_rw [hFb, enorm_cut_sq hE]
    rw [← lintegral_tsum fun p => (aemeasurable_enorm_sq (orbit v g p)).restrict]
    exact lintegral_congr_ae (ae_restrict_of_ae hd)
  · rw [tsum_dirichlet_eq_iSup, tsum_dirichlet_eq_iSup]
    refine iSup_congr fun m => ?_
    set M := mom d m with hM
    have cM : ∀ a f, M (shift (v a) f) = shift (v a) (M f) := fun a f => mom_shift m _ _
    have cS : ∀ a f, opSqrt γ (shift (v a) f) = shift (v a) (opSqrt γ f) := fun a =>
      opSqrt_shift hγ0 (hc a)
    have h1 := tsum_cut_adjoint hQ (M ∘L opSqrt γ) (fun a f => by
      rw [ContinuousLinearMap.comp_apply, cS, cM]; rfl) b
    have h2 : ∀ f, ContinuousLinearMap.adjoint (M ∘L opSqrt γ) f =
        opSqrt γ (ContinuousLinearMap.adjoint M f) := fun f => by
      refine ext_inner_right ℂ fun h => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, sqrt_symm,
        ContinuousLinearMap.adjoint_inner_left]
    simp_rw [h2] at h1
    refine h1.trans ?_
    calc ∑' k, ‖opSqrt γ (ContinuousLinearMap.adjoint M (cut Q (b k)))‖ₑ ^ 2
        = ∑' p, ∑' k, ‖⟪b k, cut Q (M (orbit v g p))⟫_ℂ‖ₑ ^ 2 := by
          simp_rw [hS, hTn]
          rw [tsum_comm]
          refine tsum_congr fun p => tsum_congr fun k => ?_
          rw [ContinuousLinearMap.adjoint_inner_right, ← inner_cut_left, enorm_inner_flip]
      _ = ∑' p, ‖cut Q (M (orbit v g p))‖ₑ ^ 2 := tsum_congr fun p => b.tsum_eNorm_inner_sq _
      _ = ∑' n, ‖M (g n)‖ₑ ^ 2 := by
          rw [tsum_prod', tsum_comm]
          refine tsum_congr fun n => ?_
          rw [← tsum_cut_shift hQ (M (g n))]
          exact tsum_congr fun a => by rw [orbit, cM]

theorem kineticInfPer_eq {Λ : ℝ} (hΛ : 0 < Λ) {ρ : Pos d → ℝ}
    (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) : kineticInfPer Λ ρ = latInf (latt Λ) ρ := by
  have hQ := isTiling_latt (d := d) hΛ
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (L2 d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (L2 d) := Lp.SecondCountableTopology
  have hw : Countable w := countable_basis b
  refine le_antisymm ?_ ?_
  · refine le_iInf fun g => le_iInf fun hg => le_iInf fun hd => ?_
    obtain ⟨γ, h0, h1, h2, h3, h4⟩ := exists_operator_of_family hQ hg hd b
    refine (iInf₂_le γ ⟨h0, h1, h2, h3⟩).trans_eq ?_
    rw [kineticPer_eq_tsum Λ γ b, h4]
  · refine le_iInf₂ fun γ hγ => ?_
    rw [kineticPer_eq_tsum Λ γ b]
    exact exists_family_of_operator hQ hρ hγ.nonneg hγ.le_one hγ.commute hγ.density b

end Bridge

end NextOrder.Loc
