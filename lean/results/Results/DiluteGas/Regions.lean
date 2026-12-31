import Results.DiluteGas.Defs

/-! Regions (package C3 of `notes/C/PLAN.md`): the ball, and the ball with holes, are roomy. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- The ball of volume `N` is a background region for `N` particles. -/
theorem region_droplet (N : ℕ) : Region (droplet N 1) N where
  meas := measurableSet_ball
  bdd := Metric.isBounded_ball
  vol := by
    have h : volume (droplet N 1) ≠ ⊤ := measure_ball_lt_top.ne
    have e : volume.real (droplet N 1) = N := by
      simpa using volume_droplet N (ρ := 1) one_pos
    rw [← ENNReal.ofReal_toReal h, ← measureReal_def, e, ENNReal.ofReal_natCast]

/-- A nonempty ball of volume at least one has radius more than one half. -/
theorem half_lt_radius {N : ℕ} (hN : 1 ≤ N) : 1 / 2 < radius N 1 := by
  refine lt_of_pow_lt_pow_left₀ 3 (radius_nonneg N one_pos) ?_
  rw [radius_cube N one_pos, mul_one, lt_div_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith [Real.pi_le_four]

/-- Moving a point by `t` away from `a`, along the line through `a`. -/
theorem exists_push {a y : E3} {t : ℝ} (ht : 0 ≤ t) (hy : 0 < ‖y - a‖) :
    ∃ c : E3, ‖c - y‖ = t ∧ ‖c - a‖ = ‖y - a‖ + t := by
  refine ⟨y + (t / ‖y - a‖) • (y - a), ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ t hy.ne']
  · have e : y + (t / ‖y - a‖) • (y - a) - a = (1 + t / ‖y - a‖) • (y - a) := by
      rw [add_smul, one_smul]; abel
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ t hy.ne']

/-- Moving a point by `t` towards the origin. -/
theorem exists_pull {y : E3} {t : ℝ} (ht : 0 ≤ t) (hty : t ≤ ‖y‖) (hy : 0 < ‖y‖) :
    ∃ c : E3, ‖c - y‖ = t ∧ ‖c‖ = ‖y‖ - t := by
  refine ⟨(1 - t / ‖y‖) • y, ?_, ?_⟩
  · have e : (1 - t / ‖y‖) • y - y = -((t / ‖y‖) • y) := by
      rw [sub_smul, one_smul]; abel
    rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ t hy.ne']
  · have h1 : 0 ≤ 1 - t / ‖y‖ := sub_nonneg.2 ((div_le_one hy).2 hty)
    rw [norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ t hy.ne']

/-- A closed ball strictly inside the big ball. -/
theorem closedBall_subset_droplet {N : ℕ} {c : E3} {s : ℝ} (h : ‖c‖ + s < radius N 1) :
    Metric.closedBall c s ⊆ droplet N 1 := by
  refine Metric.closedBall_subset_ball' ?_
  rw [dist_zero_right]
  linarith

/-- The ball of volume `N ≥ 1` is roomy. -/
theorem roomy_droplet {N : ℕ} (hN : 1 ≤ N) : Roomy (droplet N 1) := by
  intro y hy s hs hs'
  have hR := half_lt_radius hN
  have hyR : ‖y‖ ≤ radius N 1 := by
    have := Metric.closure_ball_subset_closedBall hy
    rwa [mem_closedBall_zero_iff] at this
  have hint : interior (droplet N 1) = droplet N 1 := Metric.isOpen_ball.interior_eq
  rw [hint]
  rcases le_or_gt ‖y‖ (2 * s) with h | h
  · refine ⟨0, by rwa [zero_sub, norm_neg], closedBall_subset_droplet ?_⟩
    rw [norm_zero]
    linarith
  · obtain ⟨c, hc, hc'⟩ := exists_pull (y := y) (t := 2 * s) (by linarith) h.le (by linarith)
    exact ⟨c, hc.le, closedBall_subset_droplet (by linarith)⟩

/-- The ball with separated holes of radius at least 20 is roomy. -/
theorem roomy_holes {N : ℕ} (P : Finset (E3 × ℝ)) (hr : ∀ p ∈ P, 20 ≤ p.2)
    (hin : ∀ p ∈ P, ‖p.1‖ + p.2 + 1 ≤ radius N 1)
    (hd : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p.2 + p'.2 + 1 ≤ ‖p.1 - p'.1‖) :
    Roomy (droplet N 1 \ ⋃ p ∈ P, Metric.closedBall p.1 p.2) := by
  intro y hy s hs hs'
  set S := droplet N 1 \ ⋃ p ∈ P, Metric.closedBall p.1 p.2 with hS
  have hopen : IsOpen S :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall)
  rw [hopen.interior_eq]
  -- the region is nonempty, so `N ≥ 1`
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · have : S = ∅ := by
        have h0 : droplet 0 1 = ∅ := by simp [droplet, radius]
        rw [hS, h0, Set.empty_sdiff]
      simp [this] at hy
    · exact h
  have hR := half_lt_radius hN
  have hyR : ‖y‖ ≤ radius N 1 := by
    have h1 : S ⊆ Metric.closedBall 0 (radius N 1) :=
      Set.sdiff_subset.trans Metric.ball_subset_closedBall
    have := closure_minimal h1 Metric.isClosed_closedBall hy
    rwa [mem_closedBall_zero_iff] at this
  have hyP : ∀ p ∈ P, p.2 ≤ ‖y - p.1‖ := fun p hp => by
    have h1 : S ⊆ (Metric.ball p.1 p.2)ᶜ := fun z hz hzp =>
      hz.2 (Set.mem_biUnion hp (Metric.ball_subset_closedBall hzp))
    have := closure_minimal h1 Metric.isOpen_ball.isClosed_compl hy
    rwa [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm] at this
  -- it suffices to find a centre away from all walls
  suffices h : ∃ c, ‖c - y‖ ≤ 2 * s ∧ ‖c‖ + s < radius N 1 ∧ ∀ p ∈ P, p.2 + s < ‖c - p.1‖ by
    obtain ⟨c, h1, h2, h3⟩ := h
    refine ⟨c, h1, fun z hz => ⟨closedBall_subset_droplet h2 hz, ?_⟩⟩
    simp only [Set.mem_iUnion, not_exists]
    intro p hp hzp
    rw [Metric.mem_closedBall] at hz hzp
    have := dist_triangle_left c p.1 z
    rw [dist_eq_norm c p.1] at this
    linarith [h3 p hp]
  by_cases hnear : ∃ p ∈ P, ‖y - p.1‖ < p.2 + 3 * s
  · -- near the hole `p`: move away from its centre
    obtain ⟨p, hp, hpy⟩ := hnear
    have h20 := hr p hp
    obtain ⟨c, hc, hc'⟩ := exists_push (a := p.1) (y := y) (t := 2 * s) (by linarith)
      (by linarith [hyP p hp])
    refine ⟨c, hc.le, ?_, fun p' hp' => ?_⟩
    · have := norm_le_norm_sub_add c p.1
      linarith [hin p hp]
    · rcases eq_or_ne p' p with rfl | hne
      · linarith [hyP p' hp']
      · have h1 := hd p' hp' p hp hne
        have h2 := norm_sub_le_norm_sub_add_norm_sub p'.1 c p.1
        rw [norm_sub_rev p'.1 c] at h2
        linarith
  · simp only [not_exists, not_and, not_lt] at hnear
    rcases lt_or_ge (radius N 1 - 3 * s) ‖y‖ with h | h
    · -- near the outer wall: move towards the origin
      obtain ⟨c, hc, hc'⟩ := exists_pull (y := y) (t := 2 * s) (by linarith)
        (by linarith) (by linarith)
      refine ⟨c, hc.le, by linarith, fun p hp => ?_⟩
      have := norm_le_norm_sub_add c p.1
      linarith [hin p hp]
    · -- far from all walls
      refine ⟨y, by rw [sub_self, norm_zero]; linarith, by linarith, fun p hp => ?_⟩
      linarith [hnear p hp]

end Results.DiluteGas
