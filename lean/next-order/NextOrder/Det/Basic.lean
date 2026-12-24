module

public import NextOrder.Det.Harriman
public import NextOrder.Determinants

/-!
# Determinants: the meaning of the definitions

`detAuxiliary : DetAuxiliary`:

* `harriman` (`NextOrder/Det/Harriman.lean`): which densities belong to determinants;
* `mixedLeDet`: `T(ρ) ≤ T_S(ρ)`;
* `determinantsAreProjections`: in the whole space `T_S(ρ)` is the infimum over the projections with
  the density `ρ`;
* `particleNumbers`: in the whole space `N → ∞` along `N = n / ∫ ρ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet)
open scoped ENNReal InnerProductSpace

namespace NextOrder

variable {d : ℕ} {ρ : Pos d → ℝ}

/-- `T(ρ) ≤ T_S(ρ)`. -/
theorem mixedLeDet : MixedLeDet := fun d g ρ => by
  cases g with
  | whole =>
    exact le_iInf fun n => le_iInf₂ fun u hu => kineticE_le_orbitals hu hu.mass.2.1 hu.mass.1
  | periodic Λ => exact le_iInf₂ fun P hP => le_iInf fun _ => iInf₂_le P hP

/-! ## Projections of finite trace -/

/-- A projection of finite trace is the projection onto the span of finitely many orthonormal
functions. -/
theorem exists_orbitals {P : OneBody d 1 →L[ℂ] OneBody d 1} (h0 : 0 ≤ P) (hP : P * P = P)
    (hT : Kinetic.trace P < ⊤) : ∃ (n : ℕ) (u : Fin n → OneBody d 1), Orthonormal ℂ u ∧
      P = ∑ i, InnerProductSpace.rankOne ℂ (u i) (u i) := by
  have hs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y => by
    conv_lhs => rw [← (IsSelfAdjoint.of_nonneg h0).adjoint_eq]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have hPP : ∀ f, P (P f) = P f := fun f =>
    congrArg (fun T : OneBody d 1 →L[ℂ] OneBody d 1 => T f) hP
  -- an orthonormal basis of the range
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
  -- it is finite, because the trace is
  have hw : Finite w := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    refine absurd hT (not_lt.2 (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).ge)
    obtain ⟨N, hN⟩ := exists_nat_ge r
    have h1 := Kinetic.sum_le_formTrace P (fun f => ‖f‖ₑ ^ 2)
      (hb.comp _ (Infinite.natEmbedding w).injective |>.comp _ (Fin.val_injective (n := N)))
    refine le_trans ?_ (h1.trans_eq ?_)
    · have h2 : ∀ i : w, ‖Kinetic.opSqrt P (b i : OneBody d 1)‖ₑ ^ 2 = 1 := fun i => by
        rw [Kinetic.opSqrt_unique hP h0, (memK _).1 (b i).2, ← Kinetic.ofReal_norm_sq, hb.1 i]
        simp
      simp only [Function.comp_apply, h2, tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hN
    · rfl
  have := Fintype.ofFinite w
  let e := Fintype.equivFin w
  refine ⟨Fintype.card w, fun i => b (e.symm i), hb.comp _ e.symm.injective, ?_⟩
  ext1 f
  have h1 := (b.hasSum_repr ⟨P f, (memK _).2 (hPP f)⟩).tsum_eq
  rw [tsum_fintype] at h1
  have h2 := congrArg (Submodule.subtype K) h1
  rw [map_sum] at h2
  rw [sum_apply]
  refine Eq.trans h2.symm ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, InnerProductSpace.rankOne_apply, b.repr_apply_apply]
  congr 1
  change ⟪(b (e.symm i) : OneBody d 1), P f⟫_ℂ = _
  rw [← hs, (memK _).1 (b (e.symm i)).2]

/-- In the whole space `T_S(ρ)` is the infimum over the projections with the density `ρ`. -/
theorem determinantsAreProjections : DeterminantsAreProjections := fun d ρ hm h0 => by
  refine le_antisymm (le_iInf₂ fun P hP => le_iInf fun hPP => ?_)
    (le_iInf fun n => le_iInf₂ fun u hu => ?_)
  · obtain ⟨n, u, hu, rfl⟩ := exists_orbitals hP.nonneg hPP hP.traceClass
    obtain ⟨h1, h2⟩ := Kinetic.orthonormal_family hu
    rw [h2]
    refine iInf_le_of_le n (iInf₂_le u ⟨hu, ?_⟩)
    have hm' : AEMeasurable (fun x => ∑ i, ‖u i x‖ ^ 2) :=
      Finset.aemeasurable_fun_sum _ fun i _ =>
        (Lp.aestronglyMeasurable (u i)).norm.aemeasurable.pow_const 2
    have h3 := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hm'.ennreal_ofReal hm.ennreal_ofReal
      fun A hA _ => (h1.density A hA).symm.trans (hP.density A hA)
    filter_upwards [h3, h0] with x h4 h5
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) h5).1 h4
  · obtain ⟨h1, h2⟩ := Kinetic.orthonormal_family hu.1
    have h3 : Kinetic.Admissible (∑ i, InnerProductSpace.rankOne ℂ (u i) (u i)) ρ :=
      ⟨h1.nonneg, h1.le_one, h1.traceClass, fun A hA => (h1.density A hA).trans
        (lintegral_congr_ae (ae_restrict_of_ae (hu.2.mono fun x hx =>
          congrArg ENNReal.ofReal hx)))⟩
    have h4 : (∑ i, InnerProductSpace.rankOne ℂ (u i) (u i)) *
        (∑ i, InnerProductSpace.rankOne ℂ (u i) (u i)) =
          ∑ i, InnerProductSpace.rankOne ℂ (u i) (u i) := by
      ext1 f
      simp only [mul_apply_eq_comp, sum_apply, InnerProductSpace.rankOne_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      simp only [inner_smul_right, orthonormal_iff_ite.1 hu.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact iInf_le_of_le _ (iInf_le_of_le h3 (iInf_le_of_le h4 h2.le))

/-! ## The number of particles -/

/-- `∫ ρ_N = N ∫ ρ`. -/
theorem lintegral_slow (hd : 1 ≤ d) (hi : Integrable ρ) (h0 : ∀ x, 0 ≤ ρ x) {N : ℝ} (hN : 0 < N) :
    ∫⁻ x, ENNReal.ofReal (slow ρ N x) = ENNReal.ofReal (N * ∫ x, ρ x) := by
  have hc : 0 < N ^ (-(1 / d) : ℝ) := Real.rpow_pos_of_pos hN _
  have h1 : Integrable (slow ρ N) := hi.comp_smul hc.ne'
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun x => h0 _)]
  congr 1
  have h2 := Measure.integral_comp_smul_of_nonneg volume ρ (N ^ (-(1 / d) : ℝ)) (hR := hc.le)
  refine h2.trans ?_
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  have h3 : -(1 / (d : ℝ)) * d = -1 := by
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h3, Real.rpow_neg_one, inv_inv]

/-- `∫ ρ_N` is an integer if and only if `N = n / ∫ ρ`. -/
theorem integerMass_slow_iff (hd : 1 ≤ d) (hi : Integrable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hM : 0 < ∫ x, ρ x) {N : ℝ} (hN : 0 < N) :
    Geom.whole.IntegerMass (slow ρ N) ↔ ∃ n : ℕ, N = n / ∫ x, ρ x := by
  refine exists_congr fun n => ?_
  rw [lintegral_slow hd hi h0 hN, eq_div_iff hM.ne', ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]

/-- In the whole space the limit `N → ∞` is the one along `N = n / ∫ ρ`. -/
theorem particleNumbers : ParticleNumbers := fun d hd ρ hρ => by
  have h0 : ∀ x, 0 ≤ ρ x := fun x => (hρ.pos x).le
  have hi : Integrable ρ := hρ.isH1Density.integrable
  have hM : 0 < ∫ x, ρ x := by simpa [Geom.cell] using hρ.integral_pos.2
  have key : ∀ {N : ℝ}, 0 < N → (Geom.whole.IntegerMass (slow ρ N) ↔ ∃ n : ℕ, N = n / ∫ x, ρ x) :=
    fun hN => integerMass_slow_iff hd hi h0 hM hN
  refine ⟨le_antisymm ?_ ?_, fun n hn => ?_⟩
  · intro s hs
    obtain ⟨n₀, hn₀⟩ := mem_atTop_sets.1 (mem_map.1 hs)
    rw [detAtTop, mem_inf_principal]
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((n₀ : ℝ) / ∫ x, ρ x)]
      with N hN hN' hint
    obtain ⟨n, hn⟩ := (key hN).1 hint
    rw [hn] at hN' ⊢
    rw [div_le_div_iff_of_pos_right hM] at hN'
    exact hn₀ n (by exact_mod_cast hN')
  · rw [detAtTop, le_inf_iff]
    refine ⟨tendsto_natCast_div hM, ?_⟩
    rw [le_principal_iff, mem_map]
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (key (div_pos (by exact_mod_cast hn) hM)).2 ⟨n, rfl⟩
  · have hN : 0 < (n : ℝ) / ∫ x, ρ x := div_pos (by exact_mod_cast hn) hM
    refine (harriman d hd _ n).2 ⟨(hρ.slow hd hN).smooth.continuous.aemeasurable,
      .of_forall fun x => h0 _, ?_⟩
    rw [lintegral_slow hd hi h0 hN, div_mul_cancel₀ _ hM.ne', ENNReal.ofReal_natCast]

/-- **The facts about the definitions.** -/
theorem detAuxiliary : DetAuxiliary :=
  ⟨harriman, mixedLeDet, determinantsAreProjections, particleNumbers⟩

end NextOrder
