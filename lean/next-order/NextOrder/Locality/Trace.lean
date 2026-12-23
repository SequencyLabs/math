module

public import NextOrder.Locality.Tile

/-!
# Traces per cell
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section PerTrace

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

theorem memLp_cut (hQ : MeasurableSet Q) :
    MemLp (Q.indicator fun _ => (1 : ℂ)) ∞ (volume : Measure (Pos d)) := memLp_top_indicator hQ

theorem inner_cut_left (f g : L2 d) : ⟪cut Q f, g⟫_ℂ = ⟪f, cut Q g⟫_ℂ := by
  rw [cut, inner_mulFn_left]
  congr 2
  refine congrArg mulFn (funext fun x => ?_)
  by_cases hx : x ∈ Q <;> simp [hx]

theorem enorm_cut_sq (hQ : MeasurableSet Q) (f : L2 d) :
    ‖cut Q f‖ₑ ^ 2 = ∫⁻ x in Q, ‖f x‖ₑ ^ 2 := by
  rw [lp_enorm_sq, ← lintegral_indicator hQ]
  refine lintegral_congr_ae ?_
  filter_upwards [mulFn_ae (memLp_cut hQ) f] with x hx
  rw [cut, hx]
  by_cases h : x ∈ Q <;> simp [h]

/-- The squared norms of the pieces of `f` in the cells add up to the squared norm of `f`. -/
theorem tsum_cut_shift (hQ : IsTiling v Q) (f : L2 d) :
    ∑' a, ‖cut Q (shift (v a) f)‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  rw [lp_enorm_sq f, hQ.lintegral_eq, ← (Equiv.neg A).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [enorm_cut_sq hQ.measurableSet]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [shift_ae (v ((Equiv.neg A) a)) f] with x hx
  rw [hx, Equiv.neg_apply, map_neg, sub_neg_eq_add]

theorem tsum_cut_adjoint (hQ : IsTiling v Q) (T : L2 d →L[ℂ] L2 d)
    (hT : ∀ a f, T (shift (v a) f) = shift (v a) (T f)) {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) :
    ∑' k, ‖T (cut Q (b k))‖ₑ ^ 2 =
      ∑' k, ‖ContinuousLinearMap.adjoint T (cut Q (b k))‖ₑ ^ 2 := by
  set T' := ContinuousLinearMap.adjoint T with hT'
  let S : A → L2 d →L[ℂ] L2 d := fun a =>
    cut Q ∘L T ∘L (shift (K := ℂ) (v a)).toLinearIsometry.toContinuousLinearMap ∘L cut Q
  have hS : ∀ a f, S a f = cut Q (T (shift (v a) (cut Q f))) := fun _ _ => rfl
  have hS' : ∀ a f, ContinuousLinearMap.adjoint (S a) f =
      cut Q (shift (v (-a)) (T' (cut Q f))) := fun a f => by
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hS, inner_cut_left,
      inner_shift_left, map_neg, neg_neg, hT', ContinuousLinearMap.adjoint_inner_left,
      inner_cut_left]
  calc ∑' k, ‖T (cut Q (b k))‖ₑ ^ 2 = ∑' k, ∑' a, ‖S a (b k)‖ₑ ^ 2 := by
        refine tsum_congr fun k => ?_
        rw [← tsum_cut_shift hQ]
        exact tsum_congr fun a => by rw [hS, hT]
    _ = ∑' a, ∑' k, ‖S a (b k)‖ₑ ^ 2 := tsum_comm
    _ = ∑' a, ∑' k, ‖cut Q (shift (v (-a)) (T' (cut Q (b k))))‖ₑ ^ 2 := tsum_congr fun a => by
        rw [tsum_sq_eq_adjoint (S a) b b]
        exact tsum_congr fun k => by rw [hS']
    _ = ∑' k, ‖T' (cut Q (b k))‖ₑ ^ 2 := by
        rw [tsum_comm]
        refine tsum_congr fun k => ?_
        rw [← tsum_cut_shift hQ (T' (cut Q (b k)))]
        exact (Equiv.neg A).tsum_eq fun a => ‖cut Q (shift (v a) (T' (cut Q (b k))))‖ₑ ^ 2

theorem tsum_map_le_cell (hQ : IsTiling v Q) {g : ℕ → L2 d} (hg : IsBessel (orbit v g))
    (T : L2 d →L[ℂ] L2 d) (hT : ∀ a f, T (shift (v a) f) = shift (v a) (T f)) {φ : Pos d → L2 d}
    (hφ : ∀ k, ContinuousLinearMap.adjoint T k =ᵐ[volume] fun x => ⟪φ x, k⟫_ℂ) :
    ∑' n, ‖T (g n)‖ₑ ^ 2 ≤ ∫⁻ x in Q, ‖φ x‖ₑ ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (L2 d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (L2 d) := Lp.SecondCountableTopology
  have hw : Countable w := countable_basis b
  have hm := hQ.measurableSet
  have flip : ∀ x y : L2 d, ‖⟪x, y⟫_ℂ‖ₑ = ‖⟪y, x⟫_ℂ‖ₑ := fun x y => by
    rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]
  calc ∑' n, ‖T (g n)‖ₑ ^ 2 = ∑' n, ∑' a, ‖cut Q (T (orbit v g (a, n)))‖ₑ ^ 2 :=
        tsum_congr fun n => by
          rw [← tsum_cut_shift hQ]
          exact tsum_congr fun a => by rw [orbit, hT]
    _ = ∑' p, ∑' k, ‖⟪orbit v g p, ContinuousLinearMap.adjoint T (cut Q (b k))⟫_ℂ‖ₑ ^ 2 := by
        rw [tsum_comm, ← tsum_prod' (f := fun p => ‖cut Q (T (orbit v g p))‖ₑ ^ 2)]
        refine tsum_congr fun p => ?_
        rw [← b.tsum_eNorm_inner_sq]
        refine tsum_congr fun k => ?_
        rw [flip (b k), inner_cut_left, ContinuousLinearMap.adjoint_inner_right]
    _ ≤ ∑' k, ‖ContinuousLinearMap.adjoint T (cut Q (b k))‖ₑ ^ 2 := by
        rw [tsum_comm]
        exact tsum_le_tsum fun k => hg _
    _ = ∑' k, ‖T (cut Q (b k))‖ₑ ^ 2 := (tsum_cut_adjoint hQ T hT b).symm
    _ = ∑' k, ‖cut Q (ContinuousLinearMap.adjoint T (b k))‖ₑ ^ 2 := by
        refine (tsum_sq_eq_adjoint (T ∘L cut Q) b b).trans (tsum_congr fun k => ?_)
        congr 2
        refine ext_inner_right ℂ fun h => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
          inner_cut_left, ContinuousLinearMap.adjoint_inner_left]
    _ = ∑' k, ∫⁻ x in Q, ‖⟪b k, φ x⟫_ℂ‖ₑ ^ 2 := tsum_congr fun k => by
        rw [enorm_cut_sq hm]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hφ (b k)] with x hx
        rw [hx, flip]
    _ = ∫⁻ x in Q, ‖φ x‖ₑ ^ 2 := by
        rw [← lintegral_tsum fun k => ?_]
        · exact lintegral_congr fun x => b.tsum_eNorm_inner_sq _
        · refine (AEMeasurable.congr (aemeasurable_enorm_sq
            (ContinuousLinearMap.adjoint T (b k))) ?_).restrict
          filter_upwards [hφ (b k)] with x hx
          rw [hx, flip]

end PerTrace

end NextOrder.Loc
