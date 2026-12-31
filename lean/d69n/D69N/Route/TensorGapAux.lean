/-
D69N formalization, the route to `WitnessHartree`: node F6, auxiliary part.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import D69N.Route.Tensor
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Node F6 (auxiliary part): the partial inner product and fibre integration

For a division `e : Fin m ⊕ Fin k ≃ Fin n` of the electrons into two blocks and a unit vector `u`
of the first block:

* `pin e u F (z) = ∫ conj(u(y)) F(y, z) dy`, the partial inner product; `memLp_pin`: it is in `L²`.
* `Bt e hu hu1 : L²(k) → L²(n)`, `g ↦ u ⊗ g`, is a linear isometry whose adjoint is `pin e u`
  (`coeFn_adjoint_Bt`).
* `two_proj_ineq`, `tensor_proj_ineq`: for the commuting orthogonal projections
  `P₁ = |u₁⟩⟨u₁| ⊗ 1` and `P₂ = 1 ⊗ |u₂⟩⟨u₂|`:
  `‖P₁F‖² + ‖P₂F‖² ≤ ‖F‖² + |⟨u₁ ⊗ u₂, F⟩|²`.
* `fiber_test`: the hypothesis of F6 for the first block, integrated over the fibres of a test
  function.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal

namespace D69N

variable {m k n : ℕ}

/-! ## The partial inner product -/

/-- `(⟨u, F⟩_y)(z) = ∫ conj(u(y)) F(y, z) dy`. -/
noncomputable def pin (e : Fin m ⊕ Fin k ≃ Fin n) (u : Pos m → ℂ) (F : Pos n → ℂ) : Pos k → ℂ :=
  fun z => ∫ y, conj (u y) * F (join e y z)

theorem qmp_resL (e : Fin m ⊕ Fin k ≃ Fin n) :
    QuasiMeasurePreserving (resL e) (volume : Measure (Pos n)) volume := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Pos m)))
    (ν := (volume : Measure (Pos k)))).comp
    (measurePreserving_joinEquiv e).symm.quasiMeasurePreserving
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [joinEquiv_symm_apply]

theorem qmp_resR (e : Fin m ⊕ Fin k ≃ Fin n) :
    QuasiMeasurePreserving (resR e) (volume : Measure (Pos n)) volume := by
  have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Pos m)))
    (ν := (volume : Measure (Pos k)))).comp
    (measurePreserving_joinEquiv e).symm.quasiMeasurePreserving
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [joinEquiv_symm_apply]

theorem aesm_join (e : Fin m ⊕ Fin k ≃ Fin n) {F : Pos n → ℂ}
    (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun p : Pos m × Pos k => F (join e p.1 p.2)) (volume.prod volume) := by
  have h := hF.comp_quasiMeasurePreserving (measurePreserving_joinEquiv e).quasiMeasurePreserving
  simpa [Function.comp_def, joinEquiv_apply, Measure.volume_eq_prod] using h

theorem aesm_pin (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} {F : Pos n → ℂ}
    (hu : AEStronglyMeasurable u volume) (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (pin e u F) volume := by
  have hΨ : AEStronglyMeasurable
      (fun p : Pos m × Pos k => conj (u p.1) * F (join e p.1 p.2)) (volume.prod volume) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hu.comp_fst).mul (aesm_join e hF)
  exact hΨ.prod_swap.integral_prod_right'

theorem lintegral_enorm_sq_of_unit {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) : ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) = 1 := by
  have h1 : ∀ y, ‖u y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖u y‖ ^ 2) := fun y => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff u).1 hu).2
    (Filter.Eventually.of_forall fun y => by positivity), hu1, ENNReal.ofReal_one]

theorem lintegral_enorm_pin_le (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} {F : Pos n → ℂ}
    (hu : MemLp u 2 volume) (hu1 : ∫ y, ‖u y‖ ^ 2 = 1)
    (hF : AEStronglyMeasurable F volume) :
    ∫⁻ z, ‖pin e u F z‖ₑ ^ 2 ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 := by
  have hhu : AEMeasurable (fun y => ‖u y‖ₑ) volume := hu.aestronglyMeasurable.eNorm
  have hsl : ∀ᵐ z : Pos k, AEStronglyMeasurable (fun y => F (join e y z)) volume :=
    (aesm_join e hF).prodMk_right
  have ptwise : ∀ᵐ z : Pos k, ‖pin e u F z‖ₑ ^ 2 ≤ ∫⁻ y, ‖F (join e y z)‖ₑ ^ 2 := by
    filter_upwards [hsl] with z hz
    have h1 : ‖pin e u F z‖ₑ ≤ ∫⁻ y, ‖u y‖ₑ * ‖F (join e y z)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm (u y), Complex.norm_conj]
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
      (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2) hhu hz.eNorm
    simp only [Pi.mul_apply] at h2
    rw [lintegral_enorm_sq_of_unit hu hu1, ENNReal.one_rpow, one_mul] at h2
    have hconv : (∫⁻ y, ‖F (join e y z)‖ₑ ^ (2 : ℝ)) = ∫⁻ y, ‖F (join e y z)‖ₑ ^ 2 := by
      refine lintegral_congr fun y => ?_; rw [← ENNReal.rpow_natCast]; norm_num
    rw [hconv] at h2
    calc ‖pin e u F z‖ₑ ^ 2
        ≤ ((∫⁻ y, ‖F (join e y z)‖ₑ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 := by
          gcongr; exact h1.trans h2
      _ = ∫⁻ y, ‖F (join e y z)‖ₑ ^ 2 := by
          rw [← ENNReal.rpow_natCast ((∫⁻ y, ‖F (join e y z)‖ₑ ^ 2) ^ ((1 : ℝ) / 2)) 2,
            ← ENNReal.rpow_mul]; norm_num
  have hGm : AEMeasurable (fun p : Pos m × Pos k => ‖F (join e p.1 p.2)‖ₑ ^ 2)
      (volume.prod volume) := (aesm_join e hF).eNorm.pow_const 2
  calc ∫⁻ z, ‖pin e u F z‖ₑ ^ 2
      ≤ ∫⁻ z, ∫⁻ y, ‖F (join e y z)‖ₑ ^ 2 := lintegral_mono_ae ptwise
    _ = ∫⁻ p : Pos m × Pos k, ‖F (join e p.1 p.2)‖ₑ ^ 2 ∂(volume.prod volume) :=
        (lintegral_prod_symm _ hGm).symm
    _ = ∫⁻ x, ‖F x‖ₑ ^ 2 := by
        have := (measurePreserving_joinEquiv e).lintegral_comp_emb
          (joinEquiv e).measurableEmbedding (fun x => ‖F x‖ₑ ^ 2)
        simpa [joinEquiv_apply, Measure.volume_eq_prod] using this

theorem memLp_pin (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} {F : Pos n → ℂ}
    (hu : MemLp u 2 volume) (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) (hF : MemLp F 2 volume) :
    MemLp (pin e u F) 2 volume := by
  have h := lintegral_enorm_pin_le e hu hu1 hF.aestronglyMeasurable
  have hF2 : ∫⁻ x, ‖F x‖ₑ ^ 2 < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (f := F) two_ne_zero
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hF.aestronglyMeasurable).1 hF.eLpNorm_lt_top
    simpa [ENNReal.rpow_natCast] using this
  have h3 : ∫⁻ z, ‖pin e u F z‖ₑ ^ 2 < ⊤ := h.trans_lt hF2
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (aesm_pin e hu.aestronglyMeasurable hF.aestronglyMeasurable)]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  simpa [ENNReal.rpow_natCast] using h3.ne


/-! ## The isometry `g ↦ u ⊗ g` and its adjoint -/

theorem norm_sq_lp {j : ℕ} (g : Lp ℂ 2 (volume : Measure (Pos j))) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have := norm_toLp_sq (Lp.memLp g)
  rwa [Lp.toLp_coeFn] at this

/-- `g ↦ u ⊗ g` on `L²`, as a linear map. -/
noncomputable def BtL (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume) :
    Lp ℂ 2 (volume : Measure (Pos k)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Pos n)) where
  toFun g := (memLp_tens e hu (Lp.memLp g)).toLp (tens e u g)
  map_add' g g' := by
    rw [← MemLp.toLp_add (memLp_tens e hu (Lp.memLp g)) (memLp_tens e hu (Lp.memLp g'))]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(qmp_resR e).ae (Lp.coeFn_add g g')] with x hx
    simp only [tens, Pi.add_apply, hx]
    ring
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_tens e hu (Lp.memLp g))]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(qmp_resR e).ae (Lp.coeFn_smul c g)] with x hx
    simp only [tens, Pi.smul_apply, hx, smul_eq_mul]
    ring

theorem coeFn_BtL (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (g : Lp ℂ 2 (volume : Measure (Pos k))) : ⇑(BtL e hu g) =ᵐ[volume] tens e u g :=
  MemLp.coeFn_toLp (memLp_tens e hu (Lp.memLp g))

theorem norm_BtL (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) (g : Lp ℂ 2 (volume : Measure (Pos k))) :
    ‖BtL e hu g‖ = ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_lp, norm_sq_lp, integral_congr_ae
    ((coeFn_BtL e hu g).mono fun x hx => by rw [hx]), integral_norm_sq_tens, hu1, one_mul]

/-- `g ↦ u ⊗ g` as a linear isometry. -/
noncomputable def Bt (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) :
    LinearIsometry (RingHom.id ℂ) (Lp ℂ 2 (volume : Measure (Pos k)))
      (Lp ℂ 2 (volume : Measure (Pos n))) :=
  ⟨BtL e hu, norm_BtL e hu hu1⟩

theorem coeFn_Bt (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) (g : Lp ℂ 2 (volume : Measure (Pos k))) :
    ⇑(Bt e hu hu1 g) =ᵐ[volume] tens e u g :=
  coeFn_BtL e hu g

theorem inner_Bt_eq (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) (g : Lp ℂ 2 (volume : Measure (Pos k)))
    (F : Lp ℂ 2 (volume : Measure (Pos n))) :
    (inner ℂ (Bt e hu hu1 g) F : ℂ) = ∫ z, conj (g z) * pin e u F z := by
  set K : Pos n → ℂ := fun x => conj (tens e u g x) * F x with hK
  have hΦint : Integrable (fun x => inner ℂ (Bt e hu hu1 g x) (F x)) volume :=
    L2.integrable_inner _ _
  have hΦeq : (fun x => inner ℂ (Bt e hu hu1 g x) (F x)) =ᵐ[volume] K := by
    filter_upwards [coeFn_Bt e hu hu1 g] with x hx
    rw [hx, RCLike.inner_apply']
  have hKint : Integrable K volume := hΦint.congr hΦeq
  rw [L2.inner_def, integral_congr_ae hΦeq, integral_join e hKint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show (∫ y, K (join e y z)) = conj (g z) * pin e u F z
  rw [pin, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hK, tens_join, map_mul]
  ring

theorem adjoint_Bt_apply_eq (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) (F : Lp ℂ 2 (volume : Measure (Pos n))) :
    ContinuousLinearMap.adjoint (Bt e hu hu1).toContinuousLinearMap F
      = (memLp_pin e hu hu1 (Lp.memLp F)).toLp (pin e u F) := by
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    inner_Bt_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_pin e hu hu1 (Lp.memLp F))] with z hz
  rw [RCLike.inner_apply', hz]

theorem coeFn_adjoint_Bt (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) (F : Lp ℂ 2 (volume : Measure (Pos n))) :
    ⇑(ContinuousLinearMap.adjoint (Bt e hu hu1).toContinuousLinearMap F) =ᵐ[volume]
      pin e u F := by
  rw [adjoint_Bt_apply_eq]; exact MemLp.coeFn_toLp _


/-! ## Two commuting projections -/

section Abstract

variable {H K₁ K₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

theorem norm_adjoint_apply_le (B : LinearIsometry (RingHom.id ℂ) K₁ H) (X : H) :
    ‖ContinuousLinearMap.adjoint B.toContinuousLinearMap X‖ ≤ ‖X‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) B.norm_toContinuousLinearMap_le

theorem pythag_proj (B : LinearIsometry (RingHom.id ℂ) K₁ H) (X : H) :
    ‖X‖ ^ 2 = ‖ContinuousLinearMap.adjoint B.toContinuousLinearMap X‖ ^ 2
      + ‖X - B (ContinuousLinearMap.adjoint B.toContinuousLinearMap X)‖ ^ 2 := by
  set a := ContinuousLinearMap.adjoint B.toContinuousLinearMap X with ha
  have h0 : inner ℂ (B a) (X - B a) = 0 := by
    rw [inner_sub_right, ← LinearIsometry.coe_toContinuousLinearMap,
      ← ContinuousLinearMap.adjoint_inner_right, ← ha, LinearIsometry.coe_toContinuousLinearMap,
      B.inner_map_map, sub_self]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [add_sub_cancel, B.norm_map] at h
  rw [sq, sq, sq]; exact h

theorem two_proj_ineq (B₁ : LinearIsometry (RingHom.id ℂ) K₁ H)
    (B₂ : LinearIsometry (RingHom.id ℂ) K₂ H)
    (hc : ∀ F, B₁ (ContinuousLinearMap.adjoint B₁.toContinuousLinearMap
        (B₂ (ContinuousLinearMap.adjoint B₂.toContinuousLinearMap F)))
      = B₂ (ContinuousLinearMap.adjoint B₂.toContinuousLinearMap
        (B₁ (ContinuousLinearMap.adjoint B₁.toContinuousLinearMap F)))) (F : H) :
    ‖ContinuousLinearMap.adjoint B₁.toContinuousLinearMap F‖ ^ 2
      + ‖ContinuousLinearMap.adjoint B₂.toContinuousLinearMap F‖ ^ 2
      ≤ ‖F‖ ^ 2 + ‖ContinuousLinearMap.adjoint B₁.toContinuousLinearMap
        (B₂ (ContinuousLinearMap.adjoint B₂.toContinuousLinearMap F))‖ ^ 2 := by
  set A₁ := ContinuousLinearMap.adjoint B₁.toContinuousLinearMap with hA₁
  set A₂ := ContinuousLinearMap.adjoint B₂.toContinuousLinearMap with hA₂
  set G := B₂ (A₂ F) with hG
  have h1 := pythag_proj B₁ G
  have h2 := pythag_proj B₁ F
  have h3 : G - B₁ (A₁ G) = B₂ (A₂ (F - B₁ (A₁ F))) := by
    rw [hc F]; simp only [hG, map_sub]
  have h4 : ‖B₂ (A₂ (F - B₁ (A₁ F)))‖ ≤ ‖F - B₁ (A₁ F)‖ := by
    rw [B₂.norm_map]; exact norm_adjoint_apply_le B₂ _
  rw [← h3] at h4
  have h5 : ‖G‖ = ‖A₂ F‖ := B₂.norm_map _
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [h5] at h1
  linarith

end Abstract


/-! ## `P₁ = |u₁⟩⟨u₁| ⊗ 1` and `P₂ = 1 ⊗ |u₂⟩⟨u₂|` commute -/

section Concrete

variable (e : Fin m ⊕ Fin k ≃ Fin n) {u₁ : Pos m → ℂ} {u₂ : Pos k → ℂ}
  (hu₁ : MemLp u₁ 2 volume) (hu₁1 : ∫ y, ‖u₁ y‖ ^ 2 = 1)
  (hu₂ : MemLp u₂ 2 volume) (hu₂1 : ∫ z, ‖u₂ z‖ ^ 2 = 1)

include hu₁ hu₁1 hu₂ hu₂1 in
theorem inner_Bt_Bt (h : Lp ℂ 2 (volume : Measure (Pos k)))
    (g : Lp ℂ 2 (volume : Measure (Pos m))) :
    inner ℂ (Bt e hu₁ hu₁1 h) (Bt (swapB e) hu₂ hu₂1 g)
      = (∫ y, conj (u₁ y) * g y) * ∫ z, conj (h z) * u₂ z := by
  set K : Pos n → ℂ := fun x => conj (tens e u₁ h x) * tens e g u₂ x with hK
  have hae : (fun x => inner ℂ (Bt e hu₁ hu₁1 h x) (Bt (swapB e) hu₂ hu₂1 g x)) =ᵐ[volume] K := by
    filter_upwards [coeFn_Bt e hu₁ hu₁1 h, coeFn_Bt (swapB e) hu₂ hu₂1 g] with x h1 h2
    rw [RCLike.inner_apply', h1, h2, tens_swapB]
  rw [L2.inner_def, integral_congr_ae hae, integral_join_prod e K, ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [hK, tens_join, map_mul]
  ring


include hu₁ hu₁1 hu₂ hu₂1 in
theorem adj_Bt_Bt (g : Lp ℂ 2 (volume : Measure (Pos m))) :
    ContinuousLinearMap.adjoint (Bt e hu₁ hu₁1).toContinuousLinearMap
        (Bt (swapB e) hu₂ hu₂1 g) = (∫ y, conj (u₁ y) * g y) • hu₂.toLp u₂ := by
  refine ext_inner_left ℂ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    inner_Bt_Bt e hu₁ hu₁1 hu₂ hu₂1, inner_smul_right, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hu₂.coeFn_toLp] with z hz
  rw [RCLike.inner_apply', hz]

include hu₁ hu₁1 hu₂ hu₂1 in
theorem adj_Bt_Bt' (a : Lp ℂ 2 (volume : Measure (Pos k))) :
    ContinuousLinearMap.adjoint (Bt (swapB e) hu₂ hu₂1).toContinuousLinearMap
        (Bt e hu₁ hu₁1 a) = (∫ z, conj (u₂ z) * a z) • hu₁.toLp u₁ := by
  refine ext_inner_left ℂ fun h => ?_
  have e1 : inner ℂ h (hu₁.toLp u₁) = conj (∫ y, conj (u₁ y) * h y) := by
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae (hu₁.coeFn_toLp.mono fun y hy => ?_)
    show inner ℂ (h y) ((hu₁.toLp u₁) y) = _
    rw [RCLike.inner_apply', hy]
    simp [mul_comm]
  have e2 : conj (∫ z, conj (a z) * u₂ z) = ∫ z, conj (u₂ z) * a z := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    ← inner_conj_symm (Bt (swapB e) hu₂ hu₂1 h), inner_Bt_Bt e hu₁ hu₁1 hu₂ hu₂1, inner_smul_right,
    e1, map_mul, e2]
  ring

include hu₁ hu₁1 hu₂ hu₂1 in
theorem Bt_toLp_comm : Bt e hu₁ hu₁1 (hu₂.toLp u₂) = Bt (swapB e) hu₂ hu₂1 (hu₁.toLp u₁) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_Bt e hu₁ hu₁1 (hu₂.toLp u₂),
    coeFn_Bt (swapB e) hu₂ hu₂1 (hu₁.toLp u₁), (qmp_resR e).ae hu₂.coeFn_toLp,
    (qmp_resL e).ae hu₁.coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h2, tens_swapB]
  simp only [tens, h3, h4]


include hu₁ hu₁1 hu₂ hu₂1 in
theorem tensor_proj_ineq (F : Lp ℂ 2 (volume : Measure (Pos n))) :
    ‖ContinuousLinearMap.adjoint (Bt e hu₁ hu₁1).toContinuousLinearMap F‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (Bt (swapB e) hu₂ hu₂1).toContinuousLinearMap F‖ ^ 2
      ≤ ‖F‖ ^ 2 + ‖inner ℂ (Bt e hu₁ hu₁1 (hu₂.toLp u₂)) F‖ ^ 2 := by
  have hT := Bt_toLp_comm e hu₁ hu₁1 hu₂ hu₂1
  have cb : ∀ F : Lp ℂ 2 (volume : Measure (Pos n)),
      ∫ y, conj (u₁ y) *
          (ContinuousLinearMap.adjoint (Bt (swapB e) hu₂ hu₂1).toContinuousLinearMap F) y
        = inner ℂ (Bt e hu₁ hu₁1 (hu₂.toLp u₂)) F := by
    intro F
    rw [hT, ← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def]
    refine integral_congr_ae (hu₁.coeFn_toLp.mono fun y hy => ?_)
    show _ = inner ℂ ((hu₁.toLp u₁) y) _
    rw [RCLike.inner_apply', hy]
  have ca : ∀ F : Lp ℂ 2 (volume : Measure (Pos n)),
      ∫ z, conj (u₂ z) * (ContinuousLinearMap.adjoint (Bt e hu₁ hu₁1).toContinuousLinearMap F) z
        = inner ℂ (Bt e hu₁ hu₁1 (hu₂.toLp u₂)) F := by
    intro F
    rw [← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def]
    refine integral_congr_ae (hu₂.coeFn_toLp.mono fun y hy => ?_)
    show _ = inner ℂ ((hu₂.toLp u₂) y) _
    rw [RCLike.inner_apply', hy]
  have hc : ∀ F : Lp ℂ 2 (volume : Measure (Pos n)),
      Bt e hu₁ hu₁1 (ContinuousLinearMap.adjoint (Bt e hu₁ hu₁1).toContinuousLinearMap
        (Bt (swapB e) hu₂ hu₂1 (ContinuousLinearMap.adjoint
          (Bt (swapB e) hu₂ hu₂1).toContinuousLinearMap F)))
      = Bt (swapB e) hu₂ hu₂1 (ContinuousLinearMap.adjoint
          (Bt (swapB e) hu₂ hu₂1).toContinuousLinearMap
        (Bt e hu₁ hu₁1 (ContinuousLinearMap.adjoint (Bt e hu₁ hu₁1).toContinuousLinearMap F))) := by
    intro F
    rw [adj_Bt_Bt e hu₁ hu₁1 hu₂ hu₂1, adj_Bt_Bt' e hu₁ hu₁1 hu₂ hu₂1, map_smul, map_smul, cb, ca,
      hT]
  have h := two_proj_ineq (Bt e hu₁ hu₁1) (Bt (swapB e) hu₂ hu₂1) hc F
  rw [adj_Bt_Bt e hu₁ hu₁1 hu₂ hu₂1, norm_smul, cb, mul_pow] at h
  have h1 : ‖hu₂.toLp u₂‖ ^ 2 = 1 := by rw [norm_toLp_sq, hu₂1]
  rw [h1, mul_one] at h
  exact h

end Concrete

/-! ## Test functions: the inequality fibre by fibre -/

theorem integrable_fiber (e : Fin m ⊕ Fin k ≃ Fin n) {K : Pos n → ℝ} (hK : Integrable K) :
    Integrable (fun z => ∫ y, K (join e y z)) ∧ ∫ x, K x = ∫ z, ∫ y, K (join e y z) :=
  ⟨((integrable_join_iff e).2 hK).integral_prod_right, integral_join e hK⟩

theorem fiber_test (e : Fin m ⊕ Fin k ≃ Fin n) {V : Pos m → ℝ} {u : H1Fun m} (hu : u.nSq = 1)
    {e₁ g₁ : ℝ}
    (hyp : ∀ f : H1Fun m, e₁ * f.nSq + g₁ * (f.nSq - ‖u.ovl f‖ ^ 2) ≤ sform V f)
    {φ : Pos n → ℂ} (hφ : IsTestFunction φ)
    (hV : Integrable fun x => V (resL e x) * ‖φ x‖ ^ 2) :
    e₁ * (∫ x, ‖φ x‖ ^ 2) + g₁ * ((∫ x, ‖φ x‖ ^ 2) - ∫ z, ‖pin e u.ψ φ z‖ ^ 2)
      ≤ 1 / 2 * (∑ j : Fin m, ∑ a : Fin 3, ∫ x, ‖partialDeriv φ (e (Sum.inl j)) a x‖ ^ 2)
        + ∫ x, V (resL e x) * ‖φ x‖ ^ 2 := by
  have hun : ∫ y, ‖u.ψ y‖ ^ 2 = 1 := hu
  have hφ2 : Integrable fun x => ‖φ x‖ ^ 2 := ((memLp_two_iff _).1 hφ.memLp_two).2
  have hdφ : ∀ j a, Integrable fun x => ‖partialDeriv φ j a x‖ ^ 2 := fun j a =>
    ((memLp_two_iff _).1 (hφ.partialDeriv j a).memLp_two).2
  obtain ⟨hN, hNeq⟩ := integrable_fiber e hφ2
  have hP : Integrable fun z => ‖pin e u.ψ φ z‖ ^ 2 :=
    ((memLp_two_iff _).1 (memLp_pin e u.ψ_memLp hun hφ.memLp_two)).2
  have hD : ∀ j a, Integrable (fun z => ∫ y, ‖partialDeriv φ (e (Sum.inl j)) a (join e y z)‖ ^ 2) ∧
      ∫ x, ‖partialDeriv φ (e (Sum.inl j)) a x‖ ^ 2
        = ∫ z, ∫ y, ‖partialDeriv φ (e (Sum.inl j)) a (join e y z)‖ ^ 2 :=
    fun j a => integrable_fiber e (hdφ _ a)
  obtain ⟨hQ, hQeq⟩ := integrable_fiber e hV
  have hz : ∀ z, e₁ * (∫ y, ‖φ (join e y z)‖ ^ 2)
      + g₁ * ((∫ y, ‖φ (join e y z)‖ ^ 2) - ‖pin e u.ψ φ z‖ ^ 2)
      ≤ 1 / 2 * (∑ j : Fin m, ∑ a : Fin 3,
          ∫ y, ‖partialDeriv φ (e (Sum.inl j)) a (join e y z)‖ ^ 2)
        + ∫ y, V (resL e (join e y z)) * ‖φ (join e y z)‖ ^ 2 := by
    intro z
    have h := hyp (H1Fun.ofTest (fun y => φ (join e y z)) (isTestFunction_join e hφ z))
    simp only [sform, H1Fun.nSq, H1Fun.ovl, H1Fun.ofTest, partialDeriv_join e hφ, pin,
      resL_join] at h ⊢
    exact h
  have hNP : Integrable fun z => (∫ y, ‖φ (join e y z)‖ ^ 2) - ‖pin e u.ψ φ z‖ ^ 2 := hN.sub hP
  have hDs : Integrable fun z => ∑ j : Fin m, ∑ a : Fin 3,
      ∫ y, ‖partialDeriv φ (e (Sum.inl j)) a (join e y z)‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => (hD j a).1
  have hint := integral_mono
    (f := fun z => e₁ * (∫ y, ‖φ (join e y z)‖ ^ 2)
      + g₁ * ((∫ y, ‖φ (join e y z)‖ ^ 2) - ‖pin e u.ψ φ z‖ ^ 2))
    (g := fun z => 1 / 2 * (∑ j : Fin m, ∑ a : Fin 3,
          ∫ y, ‖partialDeriv φ (e (Sum.inl j)) a (join e y z)‖ ^ 2)
        + ∫ y, V (resL e (join e y z)) * ‖φ (join e y z)‖ ^ 2)
    ((hN.const_mul e₁).add (hNP.const_mul g₁)) ((hDs.const_mul (1 / 2)).add hQ) hz
  have hL : ∫ z, (e₁ * (∫ y, ‖φ (join e y z)‖ ^ 2)
      + g₁ * ((∫ y, ‖φ (join e y z)‖ ^ 2) - ‖pin e u.ψ φ z‖ ^ 2))
      = e₁ * (∫ x, ‖φ x‖ ^ 2) + g₁ * ((∫ x, ‖φ x‖ ^ 2) - ∫ z, ‖pin e u.ψ φ z‖ ^ 2) := by
    rw [integral_add (hN.const_mul e₁) (hNP.const_mul g₁), integral_const_mul,
      integral_const_mul, integral_sub hN hP, ← hNeq]
  have hR : ∫ z, (1 / 2 * (∑ j : Fin m, ∑ a : Fin 3,
          ∫ y, ‖partialDeriv φ (e (Sum.inl j)) a (join e y z)‖ ^ 2)
        + ∫ y, V (resL e (join e y z)) * ‖φ (join e y z)‖ ^ 2)
      = 1 / 2 * (∑ j : Fin m, ∑ a : Fin 3, ∫ x, ‖partialDeriv φ (e (Sum.inl j)) a x‖ ^ 2)
        + ∫ x, V (resL e x) * ‖φ x‖ ^ 2 := by
    rw [integral_add (hDs.const_mul (1 / 2)) hQ, integral_const_mul, ← hQeq,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => (hD j a).1]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => (hD j a).1]
    exact Finset.sum_congr rfl fun a _ => ((hD j a).2).symm
  rw [hL, hR] at hint
  exact hint


/-! ## Bookkeeping -/

theorem join_swapB (e : Fin m ⊕ Fin k ≃ Fin n) (y : Pos m) (z : Pos k) :
    join (swapB e) z y = join e y z := by
  funext i
  simp only [join, swapB, Equiv.symm_trans_apply]
  cases e.symm i <;> rfl

theorem join_finSumFinEquiv {N₁ N₂ : ℕ} (x : Pos N₁) (y : Pos N₂) :
    join finSumFinEquiv x y = Fin.append x y := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [join]
  · simp [join]

theorem resL_finSumFinEquiv {N₁ N₂ : ℕ} (x : Pos (N₁ + N₂)) :
    resL finSumFinEquiv x = fun i => x (Fin.castAdd N₂ i) := rfl

theorem resR_finSumFinEquiv {N₁ N₂ : ℕ} (x : Pos (N₁ + N₂)) :
    resR finSumFinEquiv x = fun i => x (Fin.natAdd N₁ i) := rfl

theorem pin_congr_ae (e : Fin m ⊕ Fin k ≃ Fin n) (u : Pos m → ℂ) {F G : Pos n → ℂ}
    (h : F =ᵐ[volume] G) : pin e u F =ᵐ[volume] pin e u G := by
  have h1 : ∀ᵐ p : Pos m × Pos k ∂(volume.prod volume),
      F (join e p.1 p.2) = G (join e p.1 p.2) := by
    have := (measurePreserving_joinEquiv e).quasiMeasurePreserving.ae h
    simpa [joinEquiv_apply, Measure.volume_eq_prod] using this
  have h2 : ∀ᵐ q : Pos k × Pos m ∂(volume.prod volume),
      F (join e q.2 q.1) = G (join e q.2 q.1) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure (Pos k)))
      (ν := (volume : Measure (Pos m)))).quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with z hz
  exact integral_congr_ae (hz.mono fun y hy => by simp only [hy])

theorem norm_sq_adjoint_Bt (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hu1 : ∫ y, ‖u y‖ ^ 2 = 1) {F : Pos n → ℂ} (hF : MemLp F 2 volume) :
    ‖ContinuousLinearMap.adjoint (Bt e hu hu1).toContinuousLinearMap (hF.toLp F)‖ ^ 2
      = ∫ z, ‖pin e u F z‖ ^ 2 := by
  rw [norm_sq_lp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_adjoint_Bt e hu hu1 (hF.toLp F), pin_congr_ae e u hF.coeFn_toLp]
    with z h1 h2
  rw [h1, h2]

theorem labPot_append {N₁ N₂ : ℕ} (C₁ : Fin N₁ → Finset E3) (R₁ : Finset (Fin N₁ × Fin N₁))
    (c₁ : ℝ) (C₂ : Fin N₂ → Finset E3) (R₂ : Finset (Fin N₂ × Fin N₂)) (c₂ : ℝ)
    (x : Pos (N₁ + N₂)) :
    labPot (Fin.append C₁ C₂) (R₁.image (Prod.map (Fin.castAdd N₂) (Fin.castAdd N₂))
      ∪ R₂.image (Prod.map (Fin.natAdd N₁) (Fin.natAdd N₁))) (c₁ + c₂) x
      = labPot C₁ R₁ c₁ (fun i => x (Fin.castAdd N₂ i))
        + labPot C₂ R₂ c₂ (fun i => x (Fin.natAdd N₁ i)) := by
  have hdisj : Disjoint (R₁.image (Prod.map (Fin.castAdd N₂) (Fin.castAdd N₂)))
      (R₂.image (Prod.map (Fin.natAdd N₁) (Fin.natAdd N₁))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Prod.exists, Prod.map_apply] at hp1 hp2
    obtain ⟨a, b, -, rfl⟩ := hp1
    obtain ⟨c, d, -, hcd⟩ := hp2
    have := congrArg (fun q => (q.1 : ℕ)) hcd
    simp at this
    omega
  have hi1 : Function.Injective (Prod.map (Fin.castAdd N₂) (Fin.castAdd N₂)) :=
    fun p q h => Prod.ext (Fin.castAdd_injective N₁ N₂ (congrArg Prod.fst h))
      (Fin.castAdd_injective N₁ N₂ (congrArg Prod.snd h))
  have hi2 : Function.Injective (Prod.map (Fin.natAdd N₁) (Fin.natAdd N₁)) :=
    fun p q h => Prod.ext (Fin.natAdd_injective N₂ N₁ (congrArg Prod.fst h))
      (Fin.natAdd_injective N₂ N₁ (congrArg Prod.snd h))
  simp only [labPot, Finset.sum_union hdisj, Finset.sum_image fun p _ q _ h => hi1 h,
    Finset.sum_image fun p _ q _ h => hi2 h, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Prod.map_fst, Prod.map_snd]
  ring

end D69N
