module

public import NextOrder.Statement
public import NextOrder.Locality.LocGrad

/-!
# Local weak gradients of functions with values in a Banach space

`NextOrder.IsLocalWeakGradient` and `NextOrder.dirichletOn` are the definitions of the statement
file. Here: uniqueness, linearity, translations, isometries, and the comparison with `H¹(ℝ^d)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Loc

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F]

theorem aestronglyMeasurable_of_locLp {f : Pos d → F}
    (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) : AEStronglyMeasurable f := by
  have h1 : (⋃ n : ℕ, Metric.closedBall (0 : Pos d) n) = univ := Metric.iUnion_closedBall_nat 0
  rw [← Measure.restrict_univ (μ := (volume : Measure (Pos d))), ← h1]
  exact AEStronglyMeasurable.iUnion fun n => (h _ (isCompact_closedBall _ _)).aestronglyMeasurable

theorem locallyIntegrable_of_locLp {f : Pos d → F}
    (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) : LocallyIntegrable f := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K : Measure (Pos d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (h K hK).integrable (by norm_num)

/-- A function in `L²` on compact sets, from a finite integral of its square. -/
theorem memLp_two_of_lintegral {μ : Measure (Pos d)} {g : Pos d → F} (hm : AEStronglyMeasurable g μ)
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≠ ⊤) : MemLp g 2 μ := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
  simpa using lt_top_iff_ne_top.2 hg

theorem lintegral_sq_ne_top {μ : Measure (Pos d)} {g : Pos d → F} (hg : MemLp g 2 μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
  have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
    hg.eLpNorm_lt_top
  simpa using this.ne

variable [NormedSpace ℝ F]

theorem integrable_test_smul {ψ : Pos d → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    {f : Pos d → F} (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) :
    Integrable fun x => ψ x • f x :=
  (locallyIntegrable_of_locLp h).integrable_smul_left_of_hasCompactSupport hψ hs

theorem continuous_testDeriv {φ : Pos d → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin d) :
    Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The local weak gradient is unique almost everywhere. -/
theorem _root_.NextOrder.IsLocalWeakGradient.unique [CompleteSpace F] {f : Pos d → F}
    {G G' : Fin d → Pos d → F} (h : IsLocalWeakGradient f G) (h' : IsLocalWeakGradient f G')
    (j : Fin d) : G j =ᵐ[volume] G' j :=
  ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_of_locLp (h.memLp_grad j))
    (locallyIntegrable_of_locLp (h'.memLp_grad j)) fun φ hφ hc =>
      neg_injective ((h.integral_eq j φ hφ hc).symm.trans (h'.integral_eq j φ hφ hc))

theorem _root_.NextOrder.IsLocalWeakGradient.congr {f f' : Pos d → F} {G : Fin d → Pos d → F}
    (h : IsLocalWeakGradient f G) (hf : f =ᵐ[volume] f') : IsLocalWeakGradient f' G where
  memLp K hK := (h.memLp K hK).ae_eq (ae_restrict_of_ae hf)
  memLp_grad := h.memLp_grad
  integral_eq j φ hφ hc := by
    rw [← h.integral_eq j φ hφ hc]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]

theorem _root_.NextOrder.IsLocalWeakGradient.congr_grad {f : Pos d → F} {G G' : Fin d → Pos d → F}
    (h : IsLocalWeakGradient f G) (hG : ∀ j, G j =ᵐ[volume] G' j) : IsLocalWeakGradient f G' where
  memLp := h.memLp
  memLp_grad j K hK := (h.memLp_grad j K hK).ae_eq (ae_restrict_of_ae (hG j))
  integral_eq j φ hφ hc := by
    rw [h.integral_eq j φ hφ hc]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hG j] with x hx
    rw [hx]

/-- On `H¹_loc` the energy on a set is the integral of the squared gradient. -/
theorem dirichletOn_eq [CompleteSpace F] {A : Set (Pos d)} {f : Pos d → F} {G : Fin d → Pos d → F}
    (h : IsLocalWeakGradient f G) : dirichletOn A f = ∑ j, ∫⁻ x in A, ‖G j x‖ₑ ^ 2 := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' => le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.unique h' j] with x hx
  rw [hx]

theorem memH1Loc_of_dirichletOn {A : Set (Pos d)} {f : Pos d → F} (h : dirichletOn A f ≠ ⊤) :
    ∃ G, IsLocalWeakGradient f G := by
  by_contra hn
  exact h (by simp only [dirichletOn, iInf_eq_top]; exact fun G hG => absurd ⟨G, hG⟩ hn)

theorem dirichletOn_congr {A : Set (Pos d)} {f f' : Pos d → F} (hf : f =ᵐ[volume] f') :
    dirichletOn A f = dirichletOn A f' := by
  unfold dirichletOn
  exact iInf_congr fun G =>
    iInf_congr_Prop ⟨fun h => h.congr hf, fun h => h.congr hf.symm⟩ fun _ => rfl

theorem _root_.NextOrder.IsLocalWeakGradient.add {f f' : Pos d → F} {G G' : Fin d → Pos d → F}
    (h : IsLocalWeakGradient f G) (h' : IsLocalWeakGradient f' G') :
    IsLocalWeakGradient (fun x => f x + f' x) fun j x => G j x + G' j x where
  memLp K hK := (h.memLp K hK).add (h'.memLp K hK)
  memLp_grad j K hK := (h.memLp_grad j K hK).add (h'.memLp_grad j K hK)
  integral_eq j φ hφ hc := by
    have h1 := continuous_testDeriv hφ j
    have h2 : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      hc.fderiv_apply ℝ _
    simp_rw [smul_add]
    rw [integral_add (integrable_test_smul h1 h2 h.memLp) (integrable_test_smul h1 h2 h'.memLp),
      integral_add (integrable_test_smul hφ.continuous hc (h.memLp_grad j))
        (integrable_test_smul hφ.continuous hc (h'.memLp_grad j)),
      h.integral_eq j φ hφ hc, h'.integral_eq j φ hφ hc, neg_add]

theorem _root_.NextOrder.IsLocalWeakGradient.const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] {f : Pos d → F} {G : Fin d → Pos d → F} (h : IsLocalWeakGradient f G)
    (c : 𝕜) : IsLocalWeakGradient (fun x => c • f x) fun j x => c • G j x where
  memLp K hK := (h.memLp K hK).const_smul c
  memLp_grad j K hK := (h.memLp_grad j K hK).const_smul c
  integral_eq j φ hφ hc := by
    simp_rw [smul_comm _ c]
    rw [integral_smul, integral_smul, h.integral_eq j φ hφ hc, smul_neg]

/-- Translations. -/
theorem _root_.NextOrder.IsLocalWeakGradient.translate {f : Pos d → F} {G : Fin d → Pos d → F}
    (h : IsLocalWeakGradient f G) (a : Pos d) :
    IsLocalWeakGradient (fun x => f (x + a)) fun j x => G j (x + a) := by
  have tr : ∀ {g : Pos d → F}, (∀ K, IsCompact K → MemLp g 2 (volume.restrict K)) →
      ∀ K, IsCompact K → MemLp (fun x => g (x + a)) 2 (volume.restrict K) := fun {g} hg K hK => by
    have h1 := (measurePreserving_add_right (volume : Measure (Pos d)) a).restrict_preimage_emb
      (measurableEmbedding_addRight a) ((fun x => x + a) '' K)
    rw [Set.preimage_image_eq _ (add_left_injective a)] at h1
    exact (hg _ (hK.image (continuous_add_const a))).comp_measurePreserving h1
  refine ⟨tr h.memLp, fun j => tr (h.memLp_grad j), fun j φ hφ hc => ?_⟩
  have key := h.integral_eq j (fun y => φ (y - a)) (hφ.comp (contDiff_id.sub contDiff_const))
    (hc.comp_homeomorph (Homeomorph.subRight a))
  have e1 : ∀ y, fderiv ℝ (fun y => φ (y - a)) y = fderiv ℝ φ (y - a) := fun y => by
    simp_rw [sub_eq_add_neg]; rw [fderiv_comp_add_right]
  simp_rw [e1] at key
  rw [← integral_add_right_eq_self _ a] at key
  rw [← integral_add_right_eq_self (fun y => φ (y - a) • G j y) a] at key
  simpa only [add_sub_cancel_right] using key

/-- A linear isometry preserves local weak gradients. -/
theorem _root_.NextOrder.IsLocalWeakGradient.comp_isometry [CompleteSpace F] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] (L : F →ₗᵢ[ℝ] F')
    {f : Pos d → F} {G : Fin d → Pos d → F} (h : IsLocalWeakGradient f G) :
    IsLocalWeakGradient (fun x => L (f x)) fun j x => L (G j x) where
  memLp K hK := L.toContinuousLinearMap.comp_memLp' (h.memLp K hK)
  memLp_grad j K hK := L.toContinuousLinearMap.comp_memLp' (h.memLp_grad j K hK)
  integral_eq j φ hφ hc := by
    have e := congrArg L.toContinuousLinearMap (h.integral_eq j φ hφ hc)
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm _
      (integrable_test_smul (continuous_testDeriv hφ j) (hc.fderiv_apply ℝ _) h.memLp),
      ← ContinuousLinearMap.integral_comp_comm _
        (integrable_test_smul hφ.continuous hc (h.memLp_grad j))] at e
    simpa using e

theorem dirichletOn_comp_isometry_le [CompleteSpace F] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] (L : F ≃ₗᵢ[ℝ] F') (A : Set (Pos d)) (f : Pos d → F) :
    dirichletOn A (fun x => L (f x)) ≤ dirichletOn A f := by
  refine le_iInf₂ fun G hG => ?_
  refine (iInf₂_le _ (hG.comp_isometry L.toLinearIsometry)).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => lintegral_congr fun x => ?_
  rw [L.toLinearIsometry.eNorm_map]

/-- A linear isometry does not change the energy on a set. -/
theorem dirichletOn_comp_isometry [CompleteSpace F] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] (L : F ≃ₗᵢ[ℝ] F') (A : Set (Pos d)) (f : Pos d → F) :
    dirichletOn A (fun x => L (f x)) = dirichletOn A f := by
  refine le_antisymm (dirichletOn_comp_isometry_le L A f) ?_
  simpa using dirichletOn_comp_isometry_le L.symm A fun x => L (f x)

theorem _root_.Kinetic.IsWeakGradient.local {f : Pos d → F} {G : Fin d → Pos d → F}
    (h : IsWeakGradient f G) : IsLocalWeakGradient f G :=
  ⟨fun _ _ => h.memLp.restrict _, fun j _ _ => (h.memLp_grad j).restrict _, h.integral_eq⟩

/-- A function in `L²` whose local weak gradient has a finite energy on `ℝ^d` belongs to `H¹`. -/
theorem _root_.NextOrder.IsLocalWeakGradient.global {f : Pos d → F} {G : Fin d → Pos d → F}
    (h : IsLocalWeakGradient f G) (h1 : MemLp f 2) (h2 : ∀ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 ≠ ⊤) :
    IsWeakGradient f G :=
  ⟨h1, fun j => memLp_two_of_lintegral (aestronglyMeasurable_of_locLp (h.memLp_grad j)) (h2 j),
    h.integral_eq⟩

/-- For real functions the two versions of the definition agree. -/
theorem isLocalWeakGradient_iff {f : Pos d → ℝ} {G : Fin d → Pos d → ℝ} :
    IsLocalWeakGradient f G ↔ IsLocWeakGradient f G :=
  ⟨fun h => ⟨h.memLp, h.memLp_grad, h.integral_eq⟩, fun h => ⟨h.memLp, h.memLp_grad, h.integral_eq⟩⟩

theorem dirichletOn_sqrt (Q : Set (Pos d)) (ρ : Pos d → ℝ) :
    dirichletOn Q (fun x => √(ρ x)) = gradOn Q ρ := by
  simp only [dirichletOn, gradOn, isLocalWeakGradient_iff]

end NextOrder.Loc
