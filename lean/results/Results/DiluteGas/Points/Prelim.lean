import Results.DiluteGas.Defs

/-! Helpers of package C12: separated points in the ball, and the lower bound of the energy of the
trial functions. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- Fewer than `N` balls of radius `1/25` do not cover the ball of volume `N`. -/
theorem exists_far_point {N : ℕ} (s : Finset E3) (hs : s.card < N) :
    ∃ y ∈ droplet N 1, ∀ z ∈ s, 1 / 25 ≤ ‖y - z‖ := by
  by_contra hc
  push Not at hc
  have hsub : droplet N 1 ⊆ ⋃ z ∈ s, Metric.ball z (1 / 25) := fun y hy => by
    obtain ⟨z, hz, h⟩ := hc y hy
    exact Set.mem_biUnion hz (by rwa [Metric.mem_ball, dist_eq_norm])
  have hfin : volume (⋃ z ∈ s, Metric.ball z (1 / 25 : ℝ)) ≠ ⊤ :=
    (measure_biUnion_lt_top s.finite_toSet fun _ _ => measure_ball_lt_top).ne
  have hb : ∀ z : E3, volume.real (Metric.ball z (1 / 25)) ≤ 1 := fun z => by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h1 := (measureReal_mono hsub hfin).trans (measureReal_biUnion_finset_le s _)
  have h2 := h1.trans (Finset.sum_le_sum fun z _ => hb z)
  rw [volume_droplet N one_pos, div_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  exact absurd (Nat.cast_le.1 h2) (not_le.2 hs)

/-- Up to `N` points of the ball of volume `N` can be taken `1/25` apart. -/
theorem exists_separated {N : ℕ} (_hN : 1 ≤ N) (k : ℕ) (hk : k ≤ N) :
    ∃ x : Fin k → E3, (∀ i, x i ∈ droplet N 1) ∧ ∀ i j, i ≠ j → 1 / 25 ≤ ‖x i - x j‖ := by
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨x, hx, hs⟩ := ih (by omega)
    have hcard : (Finset.univ.image x).card < N :=
      (Finset.card_image_le.trans (by simp)).trans_lt (show k < N by omega)
    obtain ⟨y, hy, hfar⟩ := exists_far_point _ hcard
    have hy' : ∀ i, 1 / 25 ≤ ‖y - x i‖ := fun i =>
      hfar _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
    refine ⟨Fin.cons y x, Fin.cases (by simpa using hy) (by simpa using hx), fun i j hij => ?_⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hy' j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [norm_sub_rev] using hy' i
      | succ j => simpa using hs i j fun h => hij (by rw [h])

/-- The energies of the trial functions are bounded below. -/
theorem bddBelow_enS_potential (q N : ℕ) (h : ℝ) :
    BddBelow (Set.range fun Ψ : Trial q N 1 => enS h (potential N 1) Ψ.ψ) := by
  set c : ℝ := -(1 * (N * (2 * Real.pi * radius N 1 ^ 2)))
  refine ⟨c, ?_⟩
  rintro _ ⟨Ψ, rfl⟩
  calc c = ∑ s, ∫ x, c * ‖Ψ.ψ s x‖ ^ 2 := by
        simp only [integral_const_mul, ← Finset.mul_sum, Ψ.normalized, mul_one]
    _ ≤ enS h (potential N 1) Ψ.ψ := Finset.sum_le_sum fun s _ => by
        refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun j _ =>
          Finset.sum_nonneg fun a _ => integral_nonneg fun x => by positivity)) ?_
        refine integral_mono ((Ψ.integrable_sq s).const_mul c)
          (Ψ.integrable_potential one_pos s) fun x => ?_
        rcases eq_or_ne (Ψ.ψ s x) 0 with h0 | h0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right (le_potential one_pos fun i => (Ψ.norm_lt h0 i).le)
            (by positivity)

end Results.DiluteGas
