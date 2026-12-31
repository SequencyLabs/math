import Results.Wall.Defs

/-! Package A25, part 5: only boundedly many windows meet a unit ball. -/

set_option autoImplicit false

open MeasureTheory Metric Set
open D69N (E3)

noncomputable section

namespace Results.Wall.Hole

/-- At most `C` windows meet a unit ball. -/
theorem card_le' {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℕ, ∀ (W : Wins ρ) (z : E3),
    {j | (win ρ (W.p j) ∩ Metric.ball z 1).Nonempty}.ncard ≤ C := by
  classical
  refine ⟨⌈((1 + 14 * ρ) / (10 * ρ)) ^ 3⌉₊, fun W z => ?_⟩
  set t : Finset (Fin W.m) :=
    Finset.univ.filter fun j => (win ρ (W.p j) ∩ Metric.ball z 1).Nonempty with ht
  have hset : {j | (win ρ (W.p j) ∩ Metric.ball z 1).Nonempty} = (t : Set (Fin W.m)) := by
    ext j
    simp [ht]
  rw [hset, ncard_coe_finset]
  have hsub : ∀ j ∈ t, ball (W.p j) (10 * ρ) ⊆ ball z (1 + 14 * ρ) := by
    intro j hj
    obtain ⟨y, hy1, hy2⟩ := (Finset.mem_filter.1 hj).2
    refine ball_subset_ball' ?_
    have h1 : dist y (W.p j) < 4 * ρ := mem_ball.1 hy1
    have h2 : dist y z < 1 := mem_ball.1 hy2
    have h3 := dist_triangle (W.p j) y z
    rw [dist_comm (W.p j) y] at h3
    linarith
  have hdis : (t : Set (Fin W.m)).PairwiseDisjoint fun j => ball (W.p j) (10 * ρ) := by
    intro i _ j _ hij
    refine ball_disjoint_ball ?_
    have := W.sep i j hij
    rw [dist_eq_norm]
    linarith
  have hvol : ∀ (x : E3) (r : ℝ), 0 < r → (volume : Measure E3).real (ball x r)
      = r ^ 3 * (volume : Measure E3).real (ball (0 : E3) 1) := by
    intro x r hr
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  have h0 : 0 < (volume : Measure E3).real (ball (0 : E3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have h1 : (volume : Measure E3).real (⋃ j ∈ t, ball (W.p j) (10 * ρ))
      ≤ (volume : Measure E3).real (ball z (1 + 14 * ρ)) :=
    measureReal_mono (iUnion₂_subset hsub) measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne), hvol z _ (by positivity),
    Finset.sum_congr rfl fun j _ => hvol (W.p j) (10 * ρ) (by positivity),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 h0
  have h3 : (t.card : ℝ) ≤ ((1 + 14 * ρ) / (10 * ρ)) ^ 3 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact h2
  exact_mod_cast h3.trans (Nat.le_ceil _)

end Results.Wall.Hole
