module

public import NextOrder.Locality.Bridge
public import NextOrder.Locality.LocalGrad

/-!
# The energy per cell: from the integral over a cell to orbitals cut off by the cell

Let `S` commute with the lattice.  The energy per cell can be read in two ways: `∑_k ∫_Q |∇(S
b_k)|²` for a basis `(b_k)` of `L²(ℝ^d)`, or `∑_k ∫ |∇(S 1_Q b_k)|²`.  This file proves that the
second number is at most the first; `CellEnergyUpper.lean` proves the other inequality.

If the first number is finite, then `u ↦ 1_Q ∂_j(S u)` is a Hilbert-Schmidt operator `Y_j`, and its
norm can be computed with the vectors `T_a 1_Q b_k` instead of the `b_k`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ} {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

/-- A Hilbert-Schmidt norm, computed with the vectors `T_a 1_Q b_k`. -/
theorem tsum_sq_eq_frame (hQ : IsTiling v Q) (Y : L2 d →L[ℂ] L2 d) {κ : Type}
    (b : HilbertBasis κ ℂ (L2 d)) :
    ∑' k, ‖Y (b k)‖ₑ ^ 2 = ∑' k, ∑' a, ‖Y (Kinetic.shift (v a) (cut Q (b k)))‖ₑ ^ 2 := by
  let X : A → L2 d →L[ℂ] L2 d := fun a =>
    Y ∘L (Kinetic.shift (K := ℂ) (v a)).toLinearIsometry.toContinuousLinearMap ∘L cut Q
  have hX : ∀ a f, ContinuousLinearMap.adjoint (X a) f =
      cut Q (Kinetic.shift (v (-a)) (ContinuousLinearMap.adjoint Y f)) := fun a f => by
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_cut_left, inner_shift_left,
      map_neg, neg_neg, ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [tsum_sq_eq_adjoint Y b b, tsum_comm]
  calc ∑' k, ‖ContinuousLinearMap.adjoint Y (b k)‖ₑ ^ 2
      = ∑' k, ∑' a, ‖cut Q (Kinetic.shift (v (-a)) (ContinuousLinearMap.adjoint Y (b k)))‖ₑ ^ 2 :=
        tsum_congr fun k => by
          rw [← tsum_cut_shift hQ]
          exact ((Equiv.neg A).tsum_eq fun a =>
            ‖cut Q (Kinetic.shift (v a) (ContinuousLinearMap.adjoint Y (b k)))‖ₑ ^ 2).symm
    _ = ∑' a, ∑' k, ‖ContinuousLinearMap.adjoint (X a) (b k)‖ₑ ^ 2 := by
        rw [tsum_comm]; simp_rw [hX]
    _ = ∑' a, ∑' k, ‖Y (Kinetic.shift (v a) (cut Q (b k)))‖ₑ ^ 2 :=
        tsum_congr fun a => (tsum_sq_eq_adjoint (X a) b b).symm

theorem dirichletOn_smul_lp (A : Set (Pos d)) (c : ℂ) (hc : c ≠ 0) (f : L2 d) :
    dirichletOn A ((c • f : L2 d) : Pos d → ℂ) = ‖c‖ₑ ^ 2 * dirichletOn A (f : Pos d → ℂ) := by
  have key : ∀ (c : ℂ) (f : L2 d), dirichletOn A ((c • f : L2 d) : Pos d → ℂ) ≤
      ‖c‖ₑ ^ 2 * dirichletOn A (f : Pos d → ℂ) := fun c f => by
    rcases eq_or_ne c 0 with rfl | hc
    · have h0 : IsLocalWeakGradient (fun _ : Pos d => (0 : ℂ)) fun _ _ => 0 :=
        isWeakGradient_zero.local
      have : ((0 : ℂ) • f : L2 d) =ᵐ[volume] fun _ => (0 : ℂ) := by
        rw [zero_smul]; exact .of_forall fun x => by simp
      rw [dirichletOn_congr this, dirichletOn_eq h0]; simp
    · rw [dirichletOn, dirichletOn, ENNReal.mul_iInf_of_ne (by simpa using hc) (by finiteness)]
      refine le_iInf fun G => ?_
      rw [ENNReal.mul_iInf_of_ne (by simpa using hc) (by finiteness)]
      refine le_iInf fun hG => (iInf₂_le _ ((hG.const_smul c).congr
        (Lp.coeFn_smul c f).symm)).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [eNorm_smul, mul_pow]
      rw [lintegral_const_mul' _ _ (by finiteness)]
  refine le_antisymm (key c f) ?_
  have h := key c⁻¹ (c • f)
  rw [inv_smul_smul₀ hc] at h
  calc ‖c‖ₑ ^ 2 * dirichletOn A (f : Pos d → ℂ)
      ≤ ‖c‖ₑ ^ 2 * (‖c⁻¹‖ₑ ^ 2 * dirichletOn A ((c • f : L2 d) : Pos d → ℂ)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← mul_pow, ← eNorm_mul, mul_inv_cancel₀ hc]; simp

/-- **First half.**  If `J` bounds the energy over the cell of every orthonormal family, then it
bounds the energy of the orbitals `S 1_Q b_k`. -/
theorem tsum_dirichlet_le_of_cell (hQ : IsTiling v Q) (S : L2 d →L[ℂ] L2 d)
    (hS : ∀ a f, S (Kinetic.shift (v a) f) = Kinetic.shift (v a) (S f)) {J : ℝ≥0∞}
    {κ : Type} (b : HilbertBasis κ ℂ (L2 d))
    (h1 : ∀ u : L2 d, ‖u‖ = 1 → dirichletOn Q (S u : Pos d → ℂ) ≤ J)
    (h2 : ∑' k, dirichletOn Q (S (b k) : Pos d → ℂ) ≤ J) :
    ∑' k, dirichlet (S (cut Q (b k)) : Pos d → ℂ) ≤ J := by
  rcases eq_or_ne J ⊤ with rfl | hJ
  · exact le_top
  have hc := hQ.countable
  have hm := hQ.measurableSet
  -- the gradients
  have bd : ∀ u : L2 d, dirichletOn Q (S u : Pos d → ℂ) ≤ ‖u‖ₑ ^ 2 * J := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · have := dirichletOn_congr (A := Q) (f := (S 0 : L2 d)) (f' := fun _ => (0 : ℂ))
        (by rw [map_zero]; exact .of_forall fun x => by simp)
      rw [this, dirichletOn_eq (isWeakGradient_zero (F := ℂ)).local]; simp
    · have hn : (‖u‖ : ℂ) ≠ 0 := by simpa using hu
      have h3 := h1 ((‖u‖ : ℂ)⁻¹ • u) (norm_smul_inv_norm (𝕜 := ℂ) hu)
      have h4 : S u = (‖u‖ : ℂ) • S ((‖u‖ : ℂ)⁻¹ • u) := by
        rw [map_smul, smul_inv_smul₀ hn (S u)]
      rw [h4, dirichletOn_smul_lp Q _ hn]
      have h5 : ‖(‖u‖ : ℂ)‖ₑ = ‖u‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, norm_norm]
      rw [h5]
      gcongr
  have ex : ∀ u : L2 d, ∃ G, IsLocalWeakGradient (S u : Pos d → ℂ) G := fun u =>
    memH1Loc_of_dirichletOn (ne_top_of_le_ne_top (by finiteness) (bd u))
  choose G hG using ex
  have bG : ∀ u j, ∫⁻ x in Q, ‖G u j x‖ₑ ^ 2 ≤ ‖u‖ₑ ^ 2 * J := fun u j => by
    refine le_trans ?_ (bd u)
    rw [dirichletOn_eq (hG u)]
    exact Finset.single_le_sum (f := fun j => ∫⁻ x in Q, ‖G u j x‖ₑ ^ 2) (fun _ _ => bot_le)
      (Finset.mem_univ j)
  have iG : ∀ u j, ∫⁻ x, ‖Q.indicator (G u j) x‖ₑ ^ 2 = ∫⁻ x in Q, ‖G u j x‖ₑ ^ 2 := fun u j => by
    rw [← lintegral_indicator hm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Q <;> simp [hx]
  have mG : ∀ u j, MemLp (Q.indicator (G u j)) 2 (volume : Measure (Pos d)) := fun u j =>
    memLp_two_of_lintegral ((aestronglyMeasurable_of_locLp ((hG u).memLp_grad j)).indicator hm)
      (by rw [iG]; exact ne_top_of_le_ne_top (by finiteness) (bG u j))
  -- the operators `1_Q ∂_j S`
  have eadd : ∀ u w j, G (u + w) j =ᵐ[volume] fun x => G u j x + G w j x := fun u w j =>
    (hG (u + w)).unique (((hG u).add (hG w)).congr (by
      rw [map_add]; exact (Lp.coeFn_add _ _).symm)) j
  have esmul : ∀ (c : ℂ) u j, G (c • u) j =ᵐ[volume] fun x => c • G u j x := fun c u j =>
    (hG (c • u)).unique (((hG u).const_smul c).congr (by
      rw [map_smul]; exact (Lp.coeFn_smul c (S u)).symm)) j
  let Y₀ : Fin d → L2 d →ₗ[ℂ] L2 d := fun j =>
    { toFun := fun u => (mG u j).toLp
      map_add' := fun u w => by
        refine Lp.ext ?_
        filter_upwards [(mG (u + w) j).coeFn_toLp, (mG u j).coeFn_toLp, (mG w j).coeFn_toLp,
          Lp.coeFn_add (mG u j).toLp (mG w j).toLp, eadd u w j] with x a1 a2 a3 a4 a5
        rw [a1, a4, Pi.add_apply, a2, a3]
        by_cases hx : x ∈ Q <;> simp [hx, a5]
      map_smul' := fun c u => by
        refine Lp.ext ?_
        filter_upwards [(mG (c • u) j).coeFn_toLp, (mG u j).coeFn_toLp,
          Lp.coeFn_smul c ((mG u j).toLp : L2 d), esmul c u j] with x a1 a2 a3 a4
        rw [a1, RingHom.id_apply, a3, Pi.smul_apply, a2]
        by_cases hx : x ∈ Q <;> simp [hx, a4] }
  have nY₀ : ∀ j u, ‖Y₀ j u‖ₑ ^ 2 = ∫⁻ x in Q, ‖G u j x‖ₑ ^ 2 := fun j u => by
    rw [← iG, lp_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [(mG u j).coeFn_toLp] with x hx
    exact congrArg (fun t => ‖t‖ₑ ^ 2) hx
  let Y : Fin d → L2 d →L[ℂ] L2 d := fun j => (Y₀ j).mkContinuous (√J.toReal) fun u => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_sq, nY₀,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hJ, ofReal_norm_sq, mul_comm]
    exact bG u j
  have nY : ∀ j u, ‖Y j u‖ₑ ^ 2 = ∫⁻ x in Q, ‖G u j x‖ₑ ^ 2 := nY₀
  -- translates
  have key : ∀ k j, ∑' a, ‖Y j (Kinetic.shift (v a) (cut Q (b k)))‖ₑ ^ 2 =
      ∫⁻ x, ‖G (cut Q (b k)) j x‖ₑ ^ 2 := fun k j => by
    rw [hQ.lintegral_eq, ← (Equiv.neg A).tsum_eq]
    refine tsum_congr fun a => ?_
    rw [nY]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    have h3 := (hG (Kinetic.shift (v (Equiv.neg A a)) (cut Q (b k)))).unique
      (((hG (cut Q (b k))).translate (v a)).congr (by
        rw [hS]
        filter_upwards [shift_ae (v (Equiv.neg A a)) (S (cut Q (b k)))] with x hx
        rw [hx, Equiv.neg_apply, map_neg, sub_neg_eq_add])) j
    filter_upwards [h3] with x hx
    rw [hx]
  have total : ∑' k, ∑ j, ∫⁻ x, ‖G (cut Q (b k)) j x‖ₑ ^ 2 ≤ J := by
    refine le_trans (le_of_eq ?_) h2
    simp_rw [dirichletOn_eq (hG _), ← nY]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
      Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_sq_eq_frame hQ (Y j) b]
    exact tsum_congr fun k => (key k j).symm
  refine le_trans (tsum_le_tsum fun k => ?_) total
  have h3 : ∀ j, ∫⁻ x, ‖G (cut Q (b k)) j x‖ₑ ^ 2 ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hJ (le_trans (le_trans (Finset.single_le_sum
      (f := fun j => ∫⁻ x, ‖G (cut Q (b k)) j x‖ₑ ^ 2) (fun _ _ => bot_le) (Finset.mem_univ j))
        (le_tsum (fun k => ∑ j, ∫⁻ x, ‖G (cut Q (b k)) j x‖ₑ ^ 2) k)) total)
  rw [dirichlet_eq ((hG (cut Q (b k))).global (Lp.memLp _) h3)]

end NextOrder.Loc
