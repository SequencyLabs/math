/-
D69N formalization, the route to `WitnessHartree`: node H5, atomic projections (first part).
This file is a partial development: it builds the operator `p_e` and proves the properties of
it that do not need the commutation of distinct projections.  Everything here is proved; nothing
is assumed.
-/
module

public import D69N.Route.Statements
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Algebra.Star.StarProjection

/-!
# Node H5: atomic projections

For `k = n + 1` electrons, `p_e F (x) = φ(x_e) ∫ φ(z) F(x with e ↦ z) dz` is the orthogonal
projection onto the hydrogenic orbital `φ = hyd` in the coordinate `e`.  It is built from the
isometry `Be_e : L²((ℝ³)ⁿ) → L²((ℝ³)ⁿ⁺¹)`, `Be_e g (x) = φ(x_e) · g(x with e removed)`, as
`p_e = Be_e ∘ Be_e†`.  This file proves that `p_e` is a star projection
(`pe_isStarProjection`) and that it has the stated integral kernel (`pe_apply_ae`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

open scoped ENNReal ComplexConjugate

namespace D69N

variable {n : ℕ}

theorem continuous_hyd : Continuous hyd :=
  (Real.continuous_exp.comp continuous_norm.neg).div_const _
theorem hyd_nonneg (z : E3) : 0 ≤ hyd z := by rw [hyd]; positivity

noncomputable def msplit (e : Fin (n+1)) : Pos (n+1) ≃ᵐ E3 × Pos n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => E3) e
theorem hsplit (e : Fin (n+1)) :
    MeasurePreserving (msplit e) (volume : Measure (Pos (n+1))) (volume.prod volume) := by
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) e
  rwa [show (volume : Measure (Pos n)) = Measure.pi fun _ => volume from volume_pi]
theorem msplit_snd (e : Fin (n+1)) (x : Pos (n+1)) : (msplit e x).2 = e.removeNth x := by
  simp [msplit]
theorem removeNth_qmp (e : Fin (n+1)) :
    QuasiMeasurePreserving (fun x : Pos (n+1) => e.removeNth x)
      (volume : Measure (Pos (n+1))) volume := by
  have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E3)) (ν := volume)).comp
    (hsplit e).quasiMeasurePreserving
  exact h.congr (Filter.Eventually.of_forall fun x => (msplit_snd e x))

/-- The embedding function. -/
noncomputable def embFun (e : Fin (n+1)) (g : Pos n → ℂ) : Pos (n+1) → ℂ :=
  fun x => (hyd (x e) : ℂ) * g (e.removeNth x)

theorem aesm_embFun (e : Fin (n+1)) {g : Pos n → ℂ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (embFun e g) volume := by
  refine AEStronglyMeasurable.mul ?_ (hg.comp_quasiMeasurePreserving (removeNth_qmp e))
  exact (Complex.continuous_ofReal.comp
    (continuous_hyd.comp (continuous_apply e))).aestronglyMeasurable

theorem lintegral_enorm_hyd_sq : ∫⁻ y : E3, ‖(hyd y : ℂ)‖ₑ ^ 2 = 1 := by
  have hsq : ∀ y : E3, ‖(hyd y : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (hyd y ^ 2) := fun y => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hyd_nonneg y),
      ← ENNReal.ofReal_pow (hyd_nonneg y)]
  have hsqeq : ∀ z : E3, hyd z ^ 2 = Real.pi⁻¹ * Real.exp (-(2 * ‖z - 0‖)) := fun z => by
    rw [hyd, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_natCast_mul, sub_zero]
    push_cast; rw [mul_neg, div_eq_inv_mul]
  have hint : Integrable (fun z : E3 => hyd z ^ 2) := by
    simp_rw [hsqeq]; exact (integrable_exp_neg_mul_norm_sub (by norm_num : (0:ℝ) < 2) 0).const_mul _
  simp_rw [hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => by positivity),
    integral_hyd_sq, ENNReal.ofReal_one]

theorem lintegral_enorm_embFun (e : Fin (n+1)) {g : Pos n → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x : Pos (n+1), ‖embFun e g x‖ₑ ^ 2 = ∫⁻ z : Pos n, ‖g z‖ₑ ^ 2 := by
  set F : E3 × Pos n → ℝ≥0∞ := fun p => ‖(hyd p.1 : ℂ)‖ₑ ^ 2 * ‖g p.2‖ₑ ^ 2 with hF
  have key : ∀ x : Pos (n+1), ‖embFun e g x‖ₑ ^ 2 = F (msplit e x) := by
    intro x
    rw [hF, embFun]
    show _ = ‖(hyd (msplit e x).1 : ℂ)‖ₑ ^ 2 * ‖g (msplit e x).2‖ₑ ^ 2
    rw [show (msplit e x).1 = x e from by simp [msplit], msplit_snd, eNorm_mul, mul_pow]
  rw [lintegral_congr key, (hsplit e).lintegral_comp_emb (msplit e).measurableEmbedding F]
  have hm1 : AEMeasurable (fun y : E3 => ‖(hyd y : ℂ)‖ₑ ^ 2) volume :=
    ((Complex.measurable_ofReal.comp continuous_hyd.measurable).eNorm.pow_const 2).aemeasurable
  rw [lintegral_prod_mul hm1 (hg.eNorm.pow_const 2), lintegral_enorm_hyd_sq, one_mul]

theorem eLpNorm_embFun_eq (e : Fin (n+1)) {g : Pos n → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (embFun e g) 2 volume = eLpNorm g 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
      (by norm_num : (2:ℝ≥0∞) ≠ ∞) (aesm_embFun e hg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ ∞) hg]
  congr 1
  have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, ENNReal.rpow_natCast]
  exact lintegral_enorm_embFun e hg

theorem memLp_embFun (e : Fin (n+1)) {g : Pos n → ℂ} (hg : MemLp g 2 volume) :
    MemLp (embFun e g) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| by
    rw [eLpNorm_embFun_eq e hg.aestronglyMeasurable]; exact hg.eLpNorm_lt_top

/-- The linear embedding `g ↦ φ(x_e) · g(x with e removed)`. -/
noncomputable def BeL (e : Fin (n+1)) :
    Lp ℂ 2 (volume : Measure (Pos n)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Pos (n+1))) where
  toFun g := (memLp_embFun e (Lp.memLp g)).toLp (embFun e g)
  map_add' g g' := by
    rw [← MemLp.toLp_add (memLp_embFun e (Lp.memLp g)) (memLp_embFun e (Lp.memLp g'))]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(removeNth_qmp e).ae (Lp.coeFn_add g g')] with x hx
    simp only [embFun, Pi.add_apply, hx]
    ring
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_embFun e (Lp.memLp g))]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(removeNth_qmp e).ae (Lp.coeFn_smul c g)] with x hx
    simp only [embFun, Pi.smul_apply, hx, smul_eq_mul]
    ring

theorem coeFn_BeL (e : Fin (n+1)) (g : Lp ℂ 2 (volume : Measure (Pos n))) :
    ⇑(BeL e g) =ᵐ[volume] embFun e g :=
  MemLp.coeFn_toLp (memLp_embFun e (Lp.memLp g))

theorem norm_BeL (e : Fin (n+1)) (g : Lp ℂ 2 (volume : Measure (Pos n))) :
    ‖BeL e g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_BeL e g),
    eLpNorm_embFun_eq e (Lp.memLp g).aestronglyMeasurable]

/-- The embedding as a linear isometry `L²((ℝ³)ⁿ) → L²((ℝ³)ⁿ⁺¹)`. -/
noncomputable def Be (e : Fin (n+1)) :
    LinearIsometry (RingHom.id ℂ) (Lp ℂ 2 (volume : Measure (Pos n)))
      (Lp ℂ 2 (volume : Measure (Pos (n+1)))) :=
  ⟨BeL e, norm_BeL e⟩

theorem coeFn_Be (e : Fin (n+1)) (g : Lp ℂ 2 (volume : Measure (Pos n))) :
    ⇑(Be e g) =ᵐ[volume] embFun e g :=
  coeFn_BeL e g

open scoped InnerProductSpace in
/-- `A_e := Be_e†`.  `A_e ∘ Be_e = 1` because `Be_e` is an isometry. -/
theorem adjoint_comp_Be (e : Fin (n+1)) :
    ContinuousLinearMap.adjoint (Be e).toContinuousLinearMap ∘L (Be e).toContinuousLinearMap
      = 1 := by
  refine ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    (Be e).inner_map_map]

/-- The atomic projection `p_e = |φ⟩⟨φ|` in electron `e`. -/
noncomputable def pe (e : Fin (n+1)) :
    Lp ℂ 2 (volume : Measure (Pos (n+1))) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos (n+1))) :=
  (Be e).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (Be e).toContinuousLinearMap

theorem pe_idempotent (e : Fin (n+1)) : pe e ∘L pe e = pe e := by
  simp only [pe]
  rw [ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (ContinuousLinearMap.adjoint (Be e).toContinuousLinearMap)
      (Be e).toContinuousLinearMap,
    adjoint_comp_Be, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

theorem pe_selfAdjoint (e : Fin (n+1)) :
    ContinuousLinearMap.adjoint (pe e) = pe e := by
  rw [pe, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem pe_isStarProjection (e : Fin (n+1)) : IsStarProjection (pe e) := by
  rw [isStarProjection_iff']
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.mul_def]; exact pe_idempotent e
  · rw [ContinuousLinearMap.star_eq_adjoint]; exact pe_selfAdjoint e

theorem insert_mp (e : Fin (n+1)) :
    MeasurePreserving (fun p : E3 × Pos n => e.insertNth p.1 p.2)
      (volume.prod volume) (volume : Measure (Pos (n+1))) := by
  have h := (hsplit e).symm
  have hfun : ⇑(msplit e).symm = fun p : E3 × Pos n => e.insertNth p.1 p.2 := by
    funext p; simp [msplit]
  rwa [hfun] at h

theorem aesm_Finsert (e : Fin (n+1)) {F : Pos (n+1) → ℂ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun p : E3 × Pos n => F (e.insertNth p.1 p.2)) (volume.prod volume) :=
  hF.comp_quasiMeasurePreserving (insert_mp e).quasiMeasurePreserving

/-- The partial inner product `A_e F (z) = ∫ φ(y) F(insert y into e) dy`. -/
noncomputable def adjFun (e : Fin (n+1)) (F : Pos (n+1) → ℂ) : Pos n → ℂ :=
  fun z => ∫ y : E3, (hyd y : ℂ) * F (e.insertNth y z)

theorem aesm_adjFun (e : Fin (n+1)) {F : Pos (n+1) → ℂ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (adjFun e F) volume := by
  have hΨ : AEStronglyMeasurable
      (fun p : E3 × Pos n => (hyd p.1 : ℂ) * F (e.insertNth p.1 p.2)) (volume.prod volume) :=
    AEStronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp (continuous_hyd.comp continuous_fst)).aestronglyMeasurable)
      (aesm_Finsert e hF)
  exact hΨ.prod_swap.integral_prod_right'

theorem lintegral_rpow_hyd : ∫⁻ y : E3, ‖(hyd y : ℂ)‖ₑ ^ (2 : ℝ) = 1 := by
  have h : ∀ y : E3, ‖(hyd y : ℂ)‖ₑ ^ (2 : ℝ) = ‖(hyd y : ℂ)‖ₑ ^ 2 := fun y => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp_rw [h]; exact lintegral_enorm_hyd_sq

theorem lintegral_enorm_adjFun_le (e : Fin (n+1)) {F : Pos (n+1) → ℂ}
    (hF : AEStronglyMeasurable F volume) :
    ∫⁻ z : Pos n, ‖adjFun e F z‖ₑ ^ 2 ≤ ∫⁻ x : Pos (n+1), ‖F x‖ₑ ^ 2 := by
  have hhyd : AEMeasurable (fun y : E3 => ‖(hyd y : ℂ)‖ₑ) volume :=
    (Complex.measurable_ofReal.comp continuous_hyd.measurable).eNorm.aemeasurable
  have hsl : ∀ᵐ z : Pos n, AEStronglyMeasurable (fun y : E3 => F (e.insertNth y z)) volume :=
    (aesm_Finsert e hF).prodMk_right
  have ptwise : ∀ᵐ z : Pos n,
      ‖adjFun e F z‖ₑ ^ 2 ≤ ∫⁻ y : E3, ‖F (e.insertNth y z)‖ₑ ^ 2 := by
    filter_upwards [hsl] with z hz
    have h1 : ‖adjFun e F z‖ₑ ≤ ∫⁻ y : E3, ‖(hyd y : ℂ)‖ₑ * ‖F (e.insertNth y z)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
      rw [eNorm_mul]
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
      (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2) hhyd hz.eNorm
    simp only [Pi.mul_apply] at h2
    rw [lintegral_rpow_hyd, ENNReal.one_rpow, one_mul] at h2
    have hconv : (∫⁻ y : E3, ‖F (e.insertNth y z)‖ₑ ^ (2 : ℝ))
        = ∫⁻ y : E3, ‖F (e.insertNth y z)‖ₑ ^ 2 := by
      refine lintegral_congr fun y => ?_; rw [← ENNReal.rpow_natCast]; norm_num
    rw [hconv] at h2
    calc ‖adjFun e F z‖ₑ ^ 2
        ≤ ((∫⁻ y : E3, ‖F (e.insertNth y z)‖ₑ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 := by
          gcongr; exact h1.trans h2
      _ = ∫⁻ y : E3, ‖F (e.insertNth y z)‖ₑ ^ 2 := by
          rw [← ENNReal.rpow_natCast ((∫⁻ y : E3, ‖F (e.insertNth y z)‖ₑ ^ 2) ^ ((1 : ℝ) / 2)) 2,
            ← ENNReal.rpow_mul]; norm_num
  have hGm : AEMeasurable (fun p : E3 × Pos n => ‖F (e.insertNth p.1 p.2)‖ₑ ^ 2)
      (volume.prod volume) := (aesm_Finsert e hF).eNorm.pow_const 2
  calc ∫⁻ z : Pos n, ‖adjFun e F z‖ₑ ^ 2
      ≤ ∫⁻ z : Pos n, ∫⁻ y : E3, ‖F (e.insertNth y z)‖ₑ ^ 2 := lintegral_mono_ae ptwise
    _ = ∫⁻ p : E3 × Pos n, ‖F (e.insertNth p.1 p.2)‖ₑ ^ 2 ∂(volume.prod volume) :=
        (lintegral_prod_symm _ hGm).symm
    _ = ∫⁻ x : Pos (n+1), ‖F x‖ₑ ^ 2 := by
        rw [← (hsplit e).lintegral_comp_emb (msplit e).measurableEmbedding
          (fun p => ‖F (e.insertNth p.1 p.2)‖ₑ ^ 2)]
        refine lintegral_congr fun x => ?_
        rw [show (msplit e x).1 = x e from by simp [msplit], msplit_snd, Fin.insertNth_removeNth,
          Function.update_eq_self]

theorem memLp_adjFun (e : Fin (n+1)) {F : Pos (n+1) → ℂ} (hF : MemLp F 2 volume) :
    MemLp (adjFun e F) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (aesm_adjFun e hF.aestronglyMeasurable)]
  have h2r : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  have hbound : ∫⁻ z : Pos n, ‖adjFun e F z‖ₑ ^ ((2 : ℝ≥0∞).toReal) < ∞ := by
    simp_rw [h2r, ENNReal.rpow_natCast]
    refine (lintegral_enorm_adjFun_le e hF.aestronglyMeasurable).trans_lt ?_
    have hF2 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (f := F) two_ne_zero
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hF.aestronglyMeasurable).1 hF.eLpNorm_lt_top
    simpa [h2r, ENNReal.rpow_natCast] using hF2
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hbound.ne

open scoped InnerProductSpace in
theorem inner_Be_eq (e : Fin (n+1)) (g : Lp ℂ 2 (volume : Measure (Pos n)))
    (F : Lp ℂ 2 (volume : Measure (Pos (n+1)))) :
    (inner ℂ (Be e g) F : ℂ) = ∫ z : Pos n, (starRingEnd ℂ) (g z) * adjFun e F z := by
  set Ψ : E3 × Pos n → ℂ :=
    fun p => (hyd p.1 : ℂ) * (starRingEnd ℂ) (g p.2) * F (e.insertNth p.1 p.2) with hΨ
  have hΦint : Integrable (fun x => inner ℂ (Be e g x) (F x)) volume := L2.integrable_inner _ _
  have hΦeq : (fun x => inner ℂ (Be e g x) (F x)) =ᵐ[volume] fun x => Ψ (msplit e x) := by
    filter_upwards [coeFn_Be e g] with x hx
    have hx1 : (msplit e x).1 = x e := by simp [msplit]
    rw [hx, RCLike.inner_apply', embFun, map_mul, Complex.conj_ofReal]
    simp only [hΨ, hx1, msplit_snd]
    rw [show e.insertNth (x e) (e.removeNth x) = x from by
      rw [Fin.insertNth_removeNth, Function.update_eq_self]]
  have hΨcomp_int : Integrable (fun x => Ψ (msplit e x)) volume := hΦint.congr hΦeq
  have hΨint : Integrable Ψ (volume.prod volume) :=
    ((hsplit e).integrable_comp_emb (msplit e).measurableEmbedding).1 hΨcomp_int
  rw [L2.inner_def, integral_congr_ae hΦeq, (hsplit e).integral_comp' Ψ,
    integral_prod_symm Ψ hΨint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show (∫ y : E3, Ψ (y, z)) = (starRingEnd ℂ) (g z) * adjFun e F z
  have hadj : adjFun e F z = ∫ y : E3, (hyd y : ℂ) * F (e.insertNth y z) := rfl
  rw [hadj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hΨ]; ring

open scoped InnerProductSpace in
theorem adjoint_Be_apply_eq (e : Fin (n+1)) (F : Lp ℂ 2 (volume : Measure (Pos (n+1)))) :
    ContinuousLinearMap.adjoint (Be e).toContinuousLinearMap F
      = (memLp_adjFun e (Lp.memLp F)).toLp (adjFun e F) := by
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    inner_Be_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_adjFun e (Lp.memLp F))] with z hz
  rw [RCLike.inner_apply', hz]

theorem coeFn_adjoint_Be (e : Fin (n+1)) (F : Lp ℂ 2 (volume : Measure (Pos (n+1)))) :
    ⇑(ContinuousLinearMap.adjoint (Be e).toContinuousLinearMap F) =ᵐ[volume] adjFun e F := by
  rw [adjoint_Be_apply_eq]; exact MemLp.coeFn_toLp _

/-- The kernel formula for `p_e`. -/
theorem pe_apply_ae (e : Fin (n+1)) (F : Lp ℂ 2 (volume : Measure (Pos (n+1)))) :
    ⇑(pe e F) =ᵐ[volume]
      fun x => (hyd (x e) : ℂ) * ∫ z : E3, (hyd z : ℂ) * F (Function.update x e z) := by
  have h1 : ⇑(pe e F) =ᵐ[volume]
      embFun e (ContinuousLinearMap.adjoint (Be e).toContinuousLinearMap F) :=
    coeFn_Be e _
  have h2 := (removeNth_qmp e).ae (coeFn_adjoint_Be e F)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, embFun, hx2, adjFun]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Fin.insertNth_removeNth]

end D69N
