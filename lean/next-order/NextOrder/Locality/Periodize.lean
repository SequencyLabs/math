module

public import NextOrder.Locality.Tile
public import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Periodization of a bump function
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Periodize

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

/-- A bump function that can be periodized: `φ ≥ 0` is smooth and vanishes for
`‖x‖ ≥ r`; lattice points have distance at least `2 r`. -/
structure IsHole (v : A →+ Pos d) (φ : Pos d → ℝ) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  zero : ∀ x, r ≤ ‖x‖ → φ x = 0
  sep : ∀ a, a ≠ 0 → 2 * r ≤ ‖v a‖

variable {φ : Pos d → ℝ} {r : ℝ}

theorem IsHole.norm_lt (h : IsHole v φ r) {x : Pos d} (hx : φ x ≠ 0) : ‖x‖ < r :=
  lt_of_not_ge fun hr => hx (h.zero x hr)

/-- At most one translate is not zero. -/
theorem IsHole.eq_zero (h : IsHole v φ r) {x : Pos d} {a b : A} (ha : ‖x + v a‖ < r) (hb : b ≠ a) :
    φ (x + v b) = 0 := by
  refine h.zero _ ?_
  have h1 := h.sep (b - a) (sub_ne_zero.2 hb)
  have h2 : v (b - a) = (x + v b) - (x + v a) := by rw [map_sub]; abel
  rw [h2] at h1
  linarith [norm_sub_le (x + v b) (x + v a)]

theorem IsHole.periodize_eq (h : IsHole v φ r) {x : Pos d} {a : A} (ha : ‖x + v a‖ < r) :
    periodize v φ x = φ (x + v a) :=
  finsum_eq_single _ a fun _ hb => h.eq_zero ha hb

theorem periodize_eq_zero {x : Pos d} (hx : ∀ a, φ (x + v a) = 0) : periodize v φ x = 0 := by
  simp [periodize, hx]

theorem IsHole.periodize_nonneg (h : IsHole v φ r) (x : Pos d) : 0 ≤ periodize v φ x :=
  finsum_nonneg fun _ => h.nonneg _

theorem periodize_add (x : Pos d) (b : A) : periodize v φ (x + v b) = periodize v φ x := by
  refine Eq.trans (finsum_congr fun a => ?_)
    (finsum_comp_equiv (Equiv.addLeft b) (f := fun a => φ (x + v a)))
  simp [add_assoc]

theorem IsHole.contDiff_periodize (hQ : IsTiling v Q) (h : IsHole v φ r) :
    ContDiff ℝ ∞ (periodize v φ) := by
  rw [← contMDiff_iff_contDiff]
  have lf : LocallyFinite fun a => Function.support fun x => φ (x + v a) := fun x => by
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, (hQ.finite (r + ‖x‖ + 1)).subset ?_⟩
    rintro a ⟨y, hy, hyx⟩
    have h1 := h.norm_lt hy
    have h2 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hyx
    have h3 : v a = (y + v a) - (y - x) - x := by abel
    change ‖v a‖ ≤ _
    rw [h3]
    linarith [norm_sub_le ((y + v a) - (y - x)) x, norm_sub_le (y + v a) (y - x)]
  exact contMDiff_finsum (fun a => contMDiff_iff_contDiff.2
    (h.smooth.comp (contDiff_id.add contDiff_const))) lf

/-- Near a point of the hole the sum is one translate of `φ`. -/
theorem IsHole.pd_periodize_eq (h : IsHole v φ r) {x : Pos d} {a : A} (ha : ‖x + v a‖ < r)
    (j : Fin d) : pd (periodize v φ) j x = pd φ j (x + v a) := by
  have h1 : periodize v φ =ᶠ[𝓝 x] fun y => φ (y + v a) := by
    have : ∀ᶠ y in 𝓝 x, ‖y + v a‖ < r :=
      (by fun_prop : Continuous fun y : Pos d => ‖y + v a‖).continuousAt.eventually_lt
        continuousAt_const ha
    filter_upwards [this] with y hy using h.periodize_eq hy
  rw [pd, h1.fderiv_eq, fderiv_comp_add_right]
  rfl

theorem pd_eq_zero_of_min {f : Pos d → ℝ} (h0 : ∀ x, 0 ≤ f x) {x : Pos d} (hx : f x = 0)
    (j : Fin d) : pd f j x = 0 := by
  have : IsLocalMin f x := .of_forall fun y => by rw [hx]; exact h0 y
  rw [pd, this.fderiv_eq_zero]; rfl

theorem pd_comp_add (f : Pos d → ℝ) (c : Pos d) (j : Fin d) (x : Pos d) :
    pd (fun y => f (y + c)) j x = pd f j (x + c) := by
  rw [pd, fderiv_comp_add_right]; rfl

theorem IsHole.pd_bound (h : IsHole v φ r) {c : ℝ} (hc : ∀ j x, |pd φ j x| ≤ c) (j : Fin d)
    (x : Pos d) : |pd (periodize v φ) j x| ≤ c := by
  by_cases hx : ∃ a, φ (x + v a) ≠ 0
  · obtain ⟨a, ha⟩ := hx
    rw [h.pd_periodize_eq (h.norm_lt ha)]
    exact hc _ _
  · push Not at hx
    rw [pd_eq_zero_of_min h.periodize_nonneg (periodize_eq_zero hx), abs_zero]
    exact (abs_nonneg _).trans (hc j x)

/-- On the cell the periodization is `φ` itself, also for the gradient. -/
theorem IsHole.eq_on_cell (hQ : IsTiling v Q) (h : IsHole v φ r)
    (hb : Metric.ball 0 r ⊆ Q) {x : Pos d} (hx : x ∈ Q) :
    periodize v φ x = φ x ∧ gradSq (periodize v φ) x = gradSq φ x := by
  by_cases h1 : ‖x‖ < r
  · have h2 : ‖x + v 0‖ < r := by simpa using h1
    refine ⟨by simpa using h.periodize_eq h2, Finset.sum_congr rfl fun j _ => ?_⟩
    rw [h.pd_periodize_eq h2]; simp
  · have h2 : ∀ a, φ (x + v a) = 0 := fun a => by
      by_contra h3
      have h4 := hb (mem_ball_zero_iff.2 (h.norm_lt h3))
      have h5 : a = 0 := (hQ.existsUnique x).unique h4 (by simpa using hx)
      subst h5
      exact h1 (by simpa using h.norm_lt h3)
    have h3 : φ x = 0 := by simpa using h2 0
    refine ⟨by rw [periodize_eq_zero h2, h3], Finset.sum_congr rfl fun j _ => ?_⟩
    rw [pd_eq_zero_of_min h.periodize_nonneg (periodize_eq_zero h2), pd_eq_zero_of_min h.nonneg h3]

end Periodize

end NextOrder.Loc
