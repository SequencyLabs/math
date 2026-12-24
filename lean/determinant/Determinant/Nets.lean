/-
Finite nets in the unit ball and the unit sphere of a finite-dimensional normed space.
-/
module

public import Determinant.Defs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory Metric Module in
open scoped Function ENNReal in
/-- A `θ`-separated set in the unit ball has at most `(1 + 2/θ)^n` points (volume comparison). -/
theorem card_le_of_separated_ball {θ : ℝ} (hθ : 0 < θ) (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → θ ≤ ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 / θ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hδ : 0 < θ / 2 := by positivity
  have hρ : 0 < 1 + θ / 2 := by positivity
  have D : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) (θ / 2)) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact h c hc d hd hcd
  have hA : (⋃ c ∈ s, ball (c : E) (θ / 2)) ⊆ ball (0 : E) (1 + θ / 2) := by
    refine Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs x hx]
  have I : (s.card : ℝ≥0∞) * ENNReal.ofReal ((θ / 2) ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + θ / 2) ^ finrank ℝ E) * μ (ball 0 1) := by
    have h1 := measure_mono (μ := μ) hA
    rw [measure_biUnion_finset D fun c _ => measurableSet_ball] at h1
    simpa only [μ.addHaar_ball_of_pos _ hδ, μ.addHaar_ball_of_pos _ hρ, Finset.sum_const,
      nsmul_eq_mul, mul_assoc] using h1
  have J : (s.card : ℝ≥0∞) * ENNReal.ofReal ((θ / 2) ^ finrank ℝ E) ≤
      ENNReal.ofReal ((1 + θ / 2) ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
  have K : (s.card : ℝ) * (θ / 2) ^ finrank ℝ E ≤ (1 + θ / 2) ^ finrank ℝ E := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) J
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  have e : 1 + 2 / θ = (1 + θ / 2) / (θ / 2) := by field_simp; ring
  rw [e, div_pow, le_div_iff₀ (by positivity)]
  exact K

/-- Every subset `A` of the unit ball has a `θ`-net of at most `(3/θ)^n` points of `A`. -/
theorem exists_net_subset {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (A : Set E)
    (hA : ∀ x ∈ A, ‖x‖ ≤ 1) :
    ∃ s : Finset E, (∀ y ∈ s, y ∈ A) ∧ (s.card : ℝ) ≤ (3 / θ) ^ Module.finrank ℝ E ∧
      ∀ x ∈ A, ∃ y ∈ s, ‖x - y‖ ≤ θ := by
  classical
  let P : Set ℕ := {N | ∃ s : Finset E, s.card = N ∧ (∀ y ∈ s, y ∈ A) ∧
    ∀ c ∈ s, ∀ d ∈ s, c ≠ d → θ ≤ ‖c - d‖}
  have hb : ∀ s : Finset E, (∀ y ∈ s, y ∈ A) → (∀ c ∈ s, ∀ d ∈ s, c ≠ d → θ ≤ ‖c - d‖) →
      (s.card : ℝ) ≤ (3 / θ) ^ Module.finrank ℝ E := fun s h1 h2 => by
    refine (card_le_of_separated_ball E hθ s (fun c hc => hA c (h1 c hc)) h2).trans ?_
    gcongr
    rw [le_div_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne']
    linarith
  have hbdd : BddAbove P := by
    refine ⟨⌊(3 / θ) ^ Module.finrank ℝ E⌋₊, ?_⟩
    rintro N ⟨s, rfl, h1, h2⟩
    exact Nat.le_floor (hb s h1 h2)
  have hne : P.Nonempty := ⟨0, ∅, by simp⟩
  obtain ⟨s, hs, h1, h2⟩ := Nat.sSup_mem hne hbdd
  refine ⟨s, h1, hb s h1 h2, fun x hx => ?_⟩
  by_contra! hcon
  have hxs : x ∉ s := fun hxs => by simpa [hθ.not_gt] using hcon x hxs
  have hmem : (insert x s).card ∈ P := by
    refine ⟨insert x s, rfl, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx
      · exact h1 y hy
    · intro c hc d hd hcd
      rcases Finset.mem_insert.1 hc with rfl | hc' <;>
        rcases Finset.mem_insert.1 hd with rfl | hd'
      · exact absurd rfl hcd
      · exact (hcon d hd').le
      · rw [norm_sub_rev]
        exact (hcon c hc').le
      · exact h2 c hc' d hd' hcd
  have := le_csSup hbdd hmem
  rw [Finset.card_insert_of_notMem hxs, ← hs] at this
  omega

/-- The unit ball has a `θ`-net of at most `(3/θ)^n` points. -/
theorem exists_net_ball {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ s : Finset E, (∀ y ∈ s, ‖y‖ ≤ 1) ∧ (s.card : ℝ) ≤ (3 / θ) ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ ≤ θ :=
  exists_net_subset E hθ hθ1 {x | ‖x‖ ≤ 1} fun _ hx => hx

/-- The unit sphere has a `θ`-net of at most `(3/θ)^n` points of the sphere. -/
theorem exists_net_sphere {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ s : Finset E, (∀ y ∈ s, ‖y‖ = 1) ∧ (s.card : ℝ) ≤ (3 / θ) ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ θ :=
  exists_net_subset E hθ hθ1 {x | ‖x‖ = 1} fun _ hx => (show ‖_‖ = 1 from hx).le

end Determinant
