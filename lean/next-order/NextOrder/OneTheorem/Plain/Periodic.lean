module

public import NextOrder.OneTheorem.Plain.Links

/-!
# Proof of `MainPeriodic`: periodic densities and determinants with infinitely many orbitals

`mainPeriodic : MainPeriodic`, from part (a) of the theorem (`periodicEquality`).  A projection `P`
that commutes with the lattice gives a determinant in the sense of `CellSlater`: take an orthonormal
basis of its range (`exists_basis`).

The proof is that of the reviewer of `reviews/ONE-MEANING.md` (appendix, part E).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody opSqrt massIn formTrace)
open scoped ContDiff Real ENNReal InnerProductSpace

namespace NextOrder.OneTheorem.Plain

variable {d : ℕ} {Λ : ℝ}

theorem adj {P : OneBody d 1 →L[ℂ] OneBody d 1} (h0 : 0 ≤ P) (x y : OneBody d 1) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  conv_lhs => rw [← (IsSelfAdjoint.of_nonneg h0).adjoint_eq]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem countable_of_orthonormal {ι : Type} {v : ι → OneBody d 1} (hv : Orthonormal ℂ v) :
    Countable ι := by
  have h : Pairwise fun i j => (1 : ℝ) ≤ dist (v i) (v j) := fun i j hij => by
    have h1 : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hv.1 i, hv.1 j, hv.2 hij]; norm_num
    change (1 : ℝ) ≤ dist (v i) (v j)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  have hd : Pairwise (Function.onFun Disjoint fun i => Metric.ball (v i) (1 / 2)) :=
      fun i j hij => by
    refine Metric.ball_disjoint_ball ?_
    have := h hij; linarith
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (OneBody d 1) := inferInstance
  exact hd.countable_of_isOpen_disjoint (fun i => Metric.isOpen_ball)
    fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩

/-- An orthonormal basis of the range of a projection `P`, and what it says about `P`. -/
theorem exists_basis {P : OneBody d 1 →L[ℂ] OneBody d 1} (h0 : 0 ≤ P) (hP : P * P = P) :
    ∃ (ι : Type) (v : ι → OneBody d 1), Orthonormal ℂ v ∧ (∀ i, P (v i) = v i) ∧
      (∀ f, P f = f → HasSum (fun j => ‖⟪v j, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2)) ∧
      ∀ A : Set (Pos d), massIn P A = ∑' i, ∫⁻ x in A, ‖v i x‖ₑ ^ 2 := by
  have hPP : ∀ f, P (P f) = P f := fun f =>
    congrArg (fun T : OneBody d 1 →L[ℂ] OneBody d 1 => T f) hP
  set K : Submodule ℂ (OneBody d 1) := LinearMap.ker ((1 - P : OneBody d 1 →L[ℂ] OneBody d 1) :
    OneBody d 1 →ₗ[ℂ] OneBody d 1) with hK
  have memK : ∀ f, f ∈ K ↔ P f = f := fun f => by
    rw [hK, LinearMap.mem_ker]
    change f - P f = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker (1 - P)).completeSpace_coe
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hb : Orthonormal ℂ fun i => (b i : OneBody d 1) :=
    b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have par : ∀ f, P f = f → HasSum (fun j => ‖⟪(b j : OneBody d 1), f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
    intro f hf
    have h1 := b.hasSum_inner_mul_inner (⟨f, (memK f).2 hf⟩ : K) ⟨f, (memK f).2 hf⟩
    have h2 : ∀ j, ⟪(⟨f, (memK f).2 hf⟩ : K), b j⟫_ℂ * ⟪b j, (⟨f, (memK f).2 hf⟩ : K)⟫_ℂ =
        ((‖⟪(b j : OneBody d 1), f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
    simp only [h2] at h1
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h3 : (((‖(⟨f, (memK f).2 hf⟩ : K)‖ : ℝ) : ℂ) ^ 2) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    exact Complex.hasSum_ofReal.1 (h3 ▸ h1)
  refine ⟨w, fun i => b i, hb, fun i => (memK _).1 (b i).2, par, fun A => ?_⟩
  -- extend to a basis of the whole space
  obtain ⟨W, B, hW, hB⟩ := hb.toSubtypeRange.exists_hilbertBasis_extension
  have sq : opSqrt P = P := Kinetic.opSqrt_unique hP h0
  rw [Kinetic.massIn_eq_tsum P A B, sq]
  have hzero : ∀ i : W, (i : OneBody d 1) ∉ range (fun i => (b i : OneBody d 1)) →
      P (B i) = 0 := fun i hi => by
    have h1 : ∀ j, ⟪(b j : OneBody d 1), P (B i)⟫_ℂ = 0 := fun j => by
      rw [← adj h0, (memK _).1 (b j).2]
      have h2 : (b j : OneBody d 1) ∈ W := hW ⟨j, rfl⟩
      have h3 := B.orthonormal.2 (i := ⟨_, h2⟩) (j := i) (fun h => hi (h ▸ ⟨j, rfl⟩))
      rw [hB] at h3 ⊢
      exact h3
    have h4 := par _ (hPP (B i))
    simp only [h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
    have h5 := h4.unique hasSum_zero
    simpa using h5
  let e : w → W := fun i => ⟨b i, hW ⟨i, rfl⟩⟩
  have he : Function.Injective e := fun i j hij =>
    hb.linearIndependent.injective (congrArg (fun z : W => (z : OneBody d 1)) hij)
  rw [← he.tsum_eq (f := fun i => ∫⁻ x in A, ‖(P (B i)) x‖ₑ ^ 2)]
  · refine tsum_congr fun i => ?_
    have : P (B (e i)) = b i := by rw [hB]; exact (memK _).1 (b i).2
    rw [this]
  · intro i hi
    by_contra hc
    refine hi ?_
    have : P (B i) = 0 := hzero i fun ⟨j, hj⟩ => hc ⟨j, Subtype.ext hj⟩
    change ∫⁻ x in A, ‖(P (B i)) x‖ₑ ^ 2 = 0
    rw [this]
    have h0' : ((0 : OneBody d 1) : Pos d → EuclideanSpace ℂ (Fin 1)) =ᵐ[volume.restrict A] 0 :=
      ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
    rw [lintegral_congr_ae (g := fun _ => 0) (by filter_upwards [h0'] with x hx; rw [hx]; simp)]
    simp

theorem mainPeriodic : MainPeriodic := fun d hd Λ hΛ ρ hρ => by
  have hd1 : 1 ≤ d := by omega
  have h : InClass (.periodic Λ) ρ := (Plain.regularPeriodic_iff hΛ).1 hρ
  refine ⟨(Plain.Tcell_eq hd h).2, fun t ht ε hε => ?_⟩
  -- a projection with energy below `t + ε`, from Part A with `N = 1`
  have h1 := theoremOne.1 d hd1 Λ hΛ ρ 1 one_pos
  have e1 : slow ρ 1 = ρ := by funext x; simp [slow]
  have e2 : slowGeom d (.periodic Λ) 1 = .periodic Λ := by simp [slowGeom, Geom.dilate]
  rw [e1, e2] at h1
  have hfin : kineticE (.periodic Λ) ρ ≠ ⊤ := (finiteEnergies d hd).2 _ ρ h |>.1
  have h2 := Plain.kineticE_le_of_isEnergyPerCell hd1 h ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg.trans h2
  have h3 : kineticDetE (.periodic Λ) ρ < ENNReal.ofReal (t + ε) := by
    rw [h1, ENNReal.lt_ofReal_iff_toReal_lt hfin]; linarith
  simp only [kineticDetE, iInf_lt_iff] at h3
  obtain ⟨P, hA, hP, h4⟩ := h3
  obtain ⟨ι, v, hv, hPv, par, dens⟩ := exists_basis hA.nonneg hP
  have hc : Countable ι := countable_of_orthonormal hv
  have sq : opSqrt P = P := Kinetic.opSqrt_unique hP hA.nonneg
  -- the energy
  have h5 : ∑' i, dirichletOn (Geom.cell d (.periodic Λ)) (v i : Pos d → EuclideanSpace ℂ (Fin 1)) ≤
      kineticPerCell Λ P := by
    have := Kinetic.sum_le_formTrace P (fun f => dirichletOn (Geom.cell d (.periodic Λ))
      (f : Pos d → EuclideanSpace ℂ (Fin 1))) hv
    simp only [sq, hPv] at this
    exact this
  have h6 : ∑' i, dirichletOn (Geom.cell d (.periodic Λ)) (v i : Pos d → EuclideanSpace ℂ (Fin 1)) <
      ENNReal.ofReal (t + ε) := h5.trans_lt h4
  -- the weak gradients, almost optimal
  have h7 : ∀ i, ∃ G, IsLocalWeakGradient (v i : Pos d → EuclideanSpace ℂ (Fin 1)) G := fun i => by
    by_contra hG
    have : dirichletOn (Geom.cell d (.periodic Λ)) (v i : Pos d → EuclideanSpace ℂ (Fin 1)) = ⊤ :=
      iInf₂_eq_top.2 fun G hG' => (hG ⟨G, hG'⟩).elim
    have h8 := (le_tsum (fun i => dirichletOn (Geom.cell d (.periodic Λ))
      (v i : Pos d → EuclideanSpace ℂ (Fin 1))) i).trans h6.le
    rw [this] at h8
    exact absurd h8 (by simp)
  choose G hG using h7
  have hcell : IsCompact (closure (Geom.cell d (.periodic Λ))) :=
    (Loc.isBounded_geomCell Λ).isCompact_closure
  have mG : ∀ i k, MemLp (G i k) 2 (volume.restrict (Geom.cell d (.periodic Λ))) := fun i k =>
    ((hG i).memLp_grad k _ hcell).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  -- the weak gradient is unique
  have uniq : ∀ i,
      dirichletOn (Geom.cell d (.periodic Λ)) (v i : Pos d → EuclideanSpace ℂ (Fin 1)) =
        ∑ k, ∫⁻ x in Geom.cell d (.periodic Λ), ‖G i k x‖ₑ ^ 2 := fun i => Loc.dirichletOn_eq (hG i)
  have hint : ∀ i, ∑ k, ∫⁻ x in Geom.cell d (.periodic Λ), ‖G i k x‖ₑ ^ 2 =
      ENNReal.ofReal (∑ k, ∫ x in Plain.cell d Λ, ‖G i k x 0‖ ^ 2) := fun i => by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi : Integrable (fun x => ‖G i k x‖ ^ 2) (volume.restrict (Geom.cell d (.periodic Λ))) :=
      (mG i k).integrable_norm_pow (by simp)
    simp only [← Plain.norm_coord]
    rw [show Plain.cell d Λ = Geom.cell d (.periodic Λ) from rfl,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hnn : ∀ i, 0 ≤ ∑ k, ∫ x in Plain.cell d Λ, ‖G i k x 0‖ ^ 2 := fun i =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  simp only [uniq, hint] at h6
  have hs := ENNReal.summable_toReal h6.ne_top
  simp only [ENNReal.toReal_ofReal (hnn _)] at hs
  refine ⟨_, ⟨ι, hc, fun i x => v i x 0, fun i k x => G i k x 0, ?_, fun i m => ?_,
    fun i k => ⟨fun K hK => ?_, fun φ a b => ?_⟩, ?_, hs.hasSum⟩, ?_⟩
  · classical
    refine on_iff.2 ⟨fun i => Plain.memLp_coord.1 (Lp.memLp _), fun i j => ?_⟩
    rw [← Plain.inner_oneBody, orthonormal_iff_ite.1 hv i j]
  · have h8 := par (shift (latticeVec Λ m) (v i)) (by rw [hA.comm_shift, hPv])
    rw [LinearIsometry.norm_map, hv.1 i, one_pow] at h8
    have hs' : (shift (latticeVec Λ m) (v i) : Pos d → EuclideanSpace ℂ (Fin 1)) =ᵐ[volume]
        fun x => v i (x - latticeVec Λ m) :=
      Lp.coeFn_compMeasurePreserving (v i) (measurePreserving_sub_right volume (latticeVec Λ m))
    have e (j : ι) : ⟪v j, shift (latticeVec Λ m) (v i)⟫_ℂ =
        ∫ x, (starRingEnd ℂ) (v j x 0) * v i (x - Plain.latticeVector Λ m) 0 := by
      rw [Plain.inner_oneBody]
      refine integral_congr_ae ?_
      filter_upwards [hs'] with x hx
      rw [hx]; rfl
    simpa only [e] using h8
  · exact Plain.coord.toLinearIsometry.toContinuousLinearMap.comp_memLp' ((hG i).memLp_grad k K hK)
  · have key (φ : E d → ℝ) (g : E d → EuclideanSpace ℂ (Fin 1)) :
        Plain.coord (∫ x, φ x • g x) = ∫ x, ((φ x : ℝ) : ℂ) * g x 0 := by
      rw [show Plain.coord (∫ x, φ x • g x) = ∫ x, Plain.coord (φ x • g x) from
        (ContinuousLinearEquiv.integral_comp_comm Plain.coord.toContinuousLinearEquiv _).symm]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [map_smul, Complex.real_smul]
      rfl
    have := congrArg Plain.coord ((hG i).integral_eq k φ a b)
    rwa [map_neg, key, key] at this
  · have mv : ∀ i, AEMeasurable (fun x => ‖v i x‖ₑ ^ 2) (volume : Measure (Pos d)) := fun i =>
      (Lp.aestronglyMeasurable (v i)).eNorm.pow_const 2
    have mρ : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume : Measure (Pos d)) :=
      h.smooth.continuous.measurable.ennreal_ofReal.aemeasurable
    have h9 : ∀ n : ℕ, (fun x => ∑' i, ‖v i x‖ₑ ^ 2) =ᵐ[volume.restrict (Metric.ball (0 : Pos d) n)]
        fun x => ENNReal.ofReal (ρ x) := fun n => by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
        (AEMeasurable.tsum fun i => (mv i).restrict) mρ.restrict fun A hA' _ => ?_
      rw [Measure.restrict_restrict hA', lintegral_tsum fun i => (mv i).restrict, ← dens,
        hA.density _ (hA'.inter measurableSet_ball)
          (Metric.isBounded_ball.subset inter_subset_right)]
    have h10 : (fun x => ∑' i, ‖v i x‖ₑ ^ 2) =ᵐ[volume] fun x => ENNReal.ofReal (ρ x) := by
      have := (ae_restrict_iUnion_iff (μ := (volume : Measure (Pos d)))
        (fun n : ℕ => Metric.ball (0 : Pos d) n)
        (fun x => ∑' i, ‖v i x‖ₑ ^ 2 = ENNReal.ofReal (ρ x))).2 h9
      rwa [Metric.iUnion_ball_nat, Measure.restrict_univ] at this
    filter_upwards [h10] with x hx
    have h11 := ENNReal.hasSum_toReal (f := fun i => ‖v i x‖ₑ ^ 2) (by rw [hx]; simp)
    rw [← ENNReal.tsum_toReal_eq (fun i => by simp), hx, ENNReal.toReal_ofReal (h.pos x).le] at h11
    simpa [Plain.norm_coord] using h11
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at h6
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (tsum_nonneg hnn)).1 h6).le

end NextOrder.OneTheorem.Plain
