module

public import NextOrder.Locality.Periodize

/-!
# Local weak gradients
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Loc

theorem aestronglyMeasurable_of_loc {f : Pos d → ℝ}
    (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) : AEStronglyMeasurable f := by
  have h1 : (⋃ n : ℕ, Metric.closedBall (0 : Pos d) n) = univ := Metric.iUnion_closedBall_nat 0
  rw [← Measure.restrict_univ (μ := (volume : Measure (Pos d))), ← h1]
  exact AEStronglyMeasurable.iUnion fun n => (h _ (isCompact_closedBall _ _)).aestronglyMeasurable

theorem memLp_loc_mul {f w : Pos d → ℝ} (hw : Continuous w)
    (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) :
    ∀ K, IsCompact K → MemLp (fun x => w x * f x) 2 (volume.restrict K) := fun K hK => by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine (h K hK).of_le_mul (c := C) (hw.aestronglyMeasurable.mul (h K hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem locallyIntegrable_of_loc {f : Pos d → ℝ}
    (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) : LocallyIntegrable f := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K : Measure (Pos d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (h K hK).integrable (by norm_num)

theorem integrable_test_mul {f ψ : Pos d → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) : Integrable fun x => ψ x • f x :=
  (locallyIntegrable_of_loc h).integrable_smul_left_of_hasCompactSupport hψ hs

theorem IsLocWeakGradient.unique {f : Pos d → ℝ} {G G' : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient f G) (h' : IsLocWeakGradient f G') (j : Fin d) : G j =ᵐ[volume] G' j :=
  ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_of_loc (h.memLp_grad j))
    (locallyIntegrable_of_loc (h'.memLp_grad j)) fun φ hφ hc =>
      neg_injective ((h.integral_eq j φ hφ hc).symm.trans (h'.integral_eq j φ hφ hc))

theorem gradOn_eq {Q : Set (Pos d)} {ρ : Pos d → ℝ} {G : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient (fun x => √(ρ x)) G) : gradOn Q ρ = ∑ j, ∫⁻ x in Q, ‖G j x‖ₑ ^ 2 := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' => le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.unique h' j] with x hx
  rw [hx]

theorem tailOn_eq {Q : Set (Pos d)} {R : ℝ} {ρ : Pos d → ℝ} {G : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient (fun x => √(ρ x)) G) : tailOn Q R ρ =
      (∑ j, ∫⁻ x in Q ∩ {x | R / 2 < ‖x‖}, ‖G j x‖ₑ ^ 2) +
        ∫⁻ x in Q ∩ {x | R / 2 < ‖x‖}, ENNReal.ofReal (ρ x / R ^ 2) := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' => le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun j _ => lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.unique h' j] with x hx
  rw [hx]

theorem exists_grad_of_gradOn {Q : Set (Pos d)} {ρ : Pos d → ℝ} (h : gradOn Q ρ ≠ ⊤) :
    ∃ G, IsLocWeakGradient (fun x => √(ρ x)) G := by
  by_contra hn
  exact h (by simp only [gradOn, iInf_eq_top]; exact fun G hG => absurd ⟨G, hG⟩ hn)

theorem IsLocWeakGradient.congr {f f' : Pos d → ℝ} {G : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient f G) (hf : f =ᵐ[volume] f') : IsLocWeakGradient f' G where
  memLp K hK := (h.memLp K hK).ae_eq (ae_restrict_of_ae hf)
  memLp_grad := h.memLp_grad
  integral_eq j φ hφ hc := by
    rw [← h.integral_eq j φ hφ hc]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]

/-- Product rule with a smooth function; no bounds are needed. -/
theorem IsLocWeakGradient.mul {f : Pos d → ℝ} {G : Fin d → Pos d → ℝ} (h : IsLocWeakGradient f G)
    {η : Pos d → ℝ} (hη : ContDiff ℝ ∞ η) :
    IsLocWeakGradient (fun x => η x * f x) fun j x => η x * G j x + pd η j x * f x := by
  have cη : ∀ j, Continuous (pd η j) := fun j =>
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨memLp_loc_mul hη.continuous h.memLp, fun j K hK =>
    (memLp_loc_mul hη.continuous (h.memLp_grad j) K hK).add (memLp_loc_mul (cη j) h.memLp K hK),
    fun j φ hφ hc => ?_⟩
  have key := h.integral_eq j (fun x => φ x * η x) (hφ.mul hη) hc.mul_right
  have hD : ∀ x, fderiv ℝ (fun x => φ x * η x) x (EuclideanSpace.single j 1) =
      fderiv ℝ φ x (EuclideanSpace.single j 1) * η x + φ x * pd η j x := fun x => by
    have h1 := (hφ.differentiable (by simp) x).hasFDerivAt.mul
      (hη.differentiable (by simp) x).hasFDerivAt
    rw [show (fun x => φ x * η x) = φ * η from rfl, h1.fderiv]
    simp [pd]; ring
  have i1 := integrable_test_mul (f := fun x => η x * f x)
    ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := EuclideanSpace.single j 1)))
    (hc.fderiv_apply ℝ _) (memLp_loc_mul hη.continuous h.memLp)
  have i2 := integrable_test_mul hφ.continuous hc (memLp_loc_mul (cη j) h.memLp)
  have i3 := integrable_test_mul hφ.continuous hc (memLp_loc_mul hη.continuous (h.memLp_grad j))
  simp only [smul_eq_mul] at key i1 i2 i3 ⊢
  have e1 : ∫ x, fderiv ℝ (fun x => φ x * η x) x (EuclideanSpace.single j 1) * f x =
      ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1) * (η x * f x) + φ x * (pd η j x * f x)) :=
    integral_congr_ae (.of_forall fun x => by simp only [hD]; ring)
  have e2 : ∫ x, φ x * (η x * G j x + pd η j x * f x) =
      ∫ x, (φ x * (η x * G j x) + φ x * (pd η j x * f x)) :=
    integral_congr_ae (.of_forall fun x => by simp only []; ring)
  have e3 : ∫ x, φ x * η x * G j x = ∫ x, φ x * (η x * G j x) :=
    integral_congr_ae (.of_forall fun x => by simp only []; ring)
  rw [e1, integral_add i1 i2, e3] at key
  rw [e2, integral_add i3 i2]
  linarith

theorem _root_.Kinetic.IsWeakGradient.loc {f : Pos d → ℝ} {G : Fin d → Pos d → ℝ}
    (h : IsWeakGradient f G) : IsLocWeakGradient f G :=
  ⟨fun _ _ => h.memLp.restrict _, fun j _ _ => (h.memLp_grad j).restrict _, h.integral_eq⟩

theorem IsLocWeakGradient.glob {f : Pos d → ℝ} {G : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient f G) (h1 : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ ⊤)
    (h2 : ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 ≠ ⊤) : IsWeakGradient f G := by
  have key : ∀ {g : Pos d → ℝ}, AEStronglyMeasurable g → ∫⁻ x, ‖g x‖ₑ ^ 2 ≠ ⊤ → MemLp g 2 :=
    fun {g} hm hg => by
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
      simpa using lt_top_iff_ne_top.2 hg
  exact ⟨key (aestronglyMeasurable_of_loc h.memLp) h1, fun j =>
    key (aestronglyMeasurable_of_loc (h.memLp_grad j))
      (ne_top_of_le_ne_top h2 (Finset.single_le_sum (f := fun j => ∫⁻ x, ‖G j x‖ₑ ^ 2)
        (fun _ _ => bot_le) (Finset.mem_univ j))), h.integral_eq⟩

end Loc

end NextOrder.Loc
