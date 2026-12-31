/-
D69N formalization, the route to `WitnessHartree`: node H5, abstract part.
Commuting orthogonal projections on a Hilbert space: positivity of `⟨F, p_e p_e' F⟩` and the
inequality `∑ ‖p_e F‖² ≤ ‖F‖² + ∑_{e<e'} ‖p_e p_e' F‖²`.  Everything here is proved.
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Node H5: commuting projections, abstract inequalities
-/

set_option autoImplicit false

@[expose] public section

open scoped InnerProductSpace

namespace D69N

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inner_selfAdjoint_apply {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (x y : H) :
    inner ℂ (A x) y = inner ℂ x (A y) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) x y

/-- If a self-adjoint `A` commutes with a projection `P`, then
`‖A F‖² = ‖A P F‖² + ‖A (1-P) F‖²`. -/
theorem norm_sq_split {A P : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hP : IsStarProjection P)
    (hAP : Commute A P) (F : H) :
    ‖A F‖ ^ 2 = ‖A (P F)‖ ^ 2 + ‖A (F - P F)‖ ^ 2 := by
  have hPs : IsSelfAdjoint P := hP.isSelfAdjoint
  have hPi : P * P = P := hP.isIdempotentElem.eq
  have hPP : ∀ x, P (P x) = P x := fun x => congrArg (fun T : H →L[ℂ] H => T x) hPi
  have hcomm : ∀ x, A (A (P x)) = P (A (A x)) := fun x => by
    have h1 : A * (A * P) = P * (A * A) := by
      rw [hAP.eq, ← mul_assoc, hAP.eq, mul_assoc]
    exact congrArg (fun T : H →L[ℂ] H => T x) h1
  have hz : inner ℂ (A (P F)) (A (F - P F)) = 0 := by
    rw [inner_selfAdjoint_apply hA, inner_selfAdjoint_apply hPs, ← hcomm]
    have : P (F - P F) = 0 := by
      rw [map_sub, hPP, sub_self]
    rw [this, map_zero, map_zero, inner_zero_right]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
  rw [← map_add, add_sub_cancel] at this
  rw [sq, sq, sq]; exact this

variable {ι : Type*} {p : ι → H →L[ℂ] H}

theorem isSelfAdjoint_mul_proj (hp : ∀ i, IsStarProjection (p i))
    (hc : ∀ i j, Commute (p i) (p j)) (i j : ι) : IsSelfAdjoint (p i * p j) := by
  have hi := (hp i).isSelfAdjoint
  have hj := (hp j).isSelfAdjoint
  show star (p i * p j) = p i * p j
  rw [star_mul, hi.star_eq, hj.star_eq, (hc i j).eq]

/-- `⟨F, p_i p_j F⟩ = ‖p_i p_j F‖²` for commuting projections. -/
theorem inner_proj_mul (hp : ∀ i, IsStarProjection (p i))
    (hc : ∀ i j, Commute (p i) (p j)) (i j : ι) (F : H) :
    inner ℂ F (p i (p j F)) = ((‖p i (p j F)‖ ^ 2 : ℝ) : ℂ) := by
  have hsa := isSelfAdjoint_mul_proj hp hc i j
  have hidem : (p i * p j) * (p i * p j) = p i * p j := by
    have h1 := (hp i).isIdempotentElem.eq
    have h2 := (hp j).isIdempotentElem.eq
    calc (p i * p j) * (p i * p j) = p i * (p j * p i) * p j := by simp only [mul_assoc]
      _ = p i * (p i * p j) * p j := by rw [(hc i j).eq]
      _ = (p i * p i) * (p j * p j) := by simp only [mul_assoc]
      _ = p i * p j := by rw [h1, h2]
  have hPP : ∀ x, (p i * p j) ((p i * p j) x) = (p i * p j) x := fun x =>
    congrArg (fun T : H →L[ℂ] H => T x) hidem
  have h3 : inner ℂ F (p i (p j F)) = inner ℂ (p i (p j F)) (p i (p j F)) := by
    have := inner_selfAdjoint_apply hsa F ((p i * p j) F)
    rw [hPP] at this
    exact this.symm
  rw [h3, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_sq_add_orth {P : H →L[ℂ] H} (hP : IsStarProjection P) (F : H) :
    ‖F‖ ^ 2 = ‖P F‖ ^ 2 + ‖F - P F‖ ^ 2 := by
  have := norm_sq_split (A := 1) (IsSelfAdjoint.one _) hP (Commute.one_left P) F
  simpa using this

/-- For commuting orthogonal projections `p_e`,
`∑_{e ∈ s} ‖p_e F‖² ≤ ‖F‖² + ∑_{e ∈ s} ∑_{e' ∈ s, e < e'} ‖p_e p_e' F‖²`. -/
theorem sum_proj_le [LinearOrder ι] (hp : ∀ i, IsStarProjection (p i))
    (hc : ∀ i j, Commute (p i) (p j)) (s : Finset ι) (F : H) :
    ∑ e ∈ s, ‖p e F‖ ^ 2 ≤ ‖F‖ ^ 2 + ∑ e ∈ s, ∑ e' ∈ s.filter (e < ·), ‖p e (p e' F)‖ ^ 2 := by
  induction s using Finset.induction_on_max generalizing F with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hT : ∑ e ∈ insert a s, ∑ e' ∈ (insert a s).filter (e < ·), ‖p e (p e' F)‖ ^ 2
        = ∑ e ∈ s, ∑ e' ∈ s.filter (e < ·), ‖p e (p e' F)‖ ^ 2
          + ∑ e ∈ s, ‖p e (p a F)‖ ^ 2 := by
      rw [Finset.sum_insert has, ← Finset.sum_add_distrib]
      have h0 : (insert a s).filter (a < ·) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x hx => ?_
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact lt_irrefl _
        · exact not_lt.2 (hlt x hx).le
      rw [h0, Finset.sum_empty, zero_add]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.filter_insert]
      simp only [hlt e he, ite_true]
      rw [Finset.sum_insert (by simp [has]), add_comm]
    rw [hT, Finset.sum_insert has]
    -- the decomposition `F = F2 + F1`
    set F2 := p a F with hF2
    set F1 := F - p a F with hF1
    have hsplit1 : ∀ e, ‖p e F‖ ^ 2 = ‖p e F2‖ ^ 2 + ‖p e F1‖ ^ 2 := fun e =>
      norm_sq_split (hp e).isSelfAdjoint (hp a) (hc e a) F
    have hsplit2 : ∀ e e', ‖p e (p e' F)‖ ^ 2 = ‖p e (p e' F2)‖ ^ 2 + ‖p e (p e' F1)‖ ^ 2 :=
      fun e e' => by
        have := norm_sq_split (A := p e * p e') (isSelfAdjoint_mul_proj hp hc e e') (hp a)
          ((hc e a).mul_left (hc e' a)) F
        exact this
    have hih := ih F1
    have hn := norm_sq_add_orth (hp a) F
    have hS : ∑ e ∈ s, ‖p e F‖ ^ 2 = ∑ e ∈ s, ‖p e F2‖ ^ 2 + ∑ e ∈ s, ‖p e F1‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => hsplit1 e
    have hT2 : ∑ e ∈ s, ∑ e' ∈ s.filter (e < ·), ‖p e (p e' F1)‖ ^ 2
        ≤ ∑ e ∈ s, ∑ e' ∈ s.filter (e < ·), ‖p e (p e' F)‖ ^ 2 :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => by
        rw [hsplit2 e e']; nlinarith [sq_nonneg ‖p e (p e' F2)‖]
    nlinarith [hS, hih, hn, hT2]

end Abstract

end D69N
