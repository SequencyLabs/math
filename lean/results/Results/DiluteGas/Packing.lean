import Results.DiluteGas.Defs

/-! Package C16: packing a large ball with balls of prescribed volumes (PROOF-2, 6.4). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

namespace Packing

/-- Volume of the ball of radius `r` in three dimensions. -/
def vol3 (r : ℝ) : ℝ := 4 * Real.pi / 3 * r ^ 3

/-- Volume of an open ball. -/
theorem real_ball (x : E3) {r : ℝ} (hr : 0 ≤ r) : volume.real (Metric.ball x r) = vol3 r := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), vol3]
  ring

/-- Volume of a closed ball. -/
theorem real_closedBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = vol3 r := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), vol3]
  ring

/-- The ball of radius `radius n 1` has volume `n`. -/
theorem vol3_radius (n : ℕ) : vol3 (radius n 1) = n := by
  have h : radius n 1 ^ 3 = 3 * n / (4 * Real.pi * 1) := by
    unfold radius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [vol3, h]
  field_simp

/-- `radius` is nonnegative. -/
theorem radius_nn (n : ℕ) : 0 ≤ radius n 1 := by
  unfold radius; positivity

/-- The balls of `P` are inside the ball of radius `R` and apart from each other. -/
structure Good (R : ℝ) (P : Finset (E3 × ℕ)) : Prop where
  inside : ∀ p ∈ P, ‖p.1‖ + radius p.2 1 + 1 ≤ R
  apart : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → radius p.2 1 + radius p'.2 1 + 1 ≤ ‖p.1 - p'.1‖

/-- The part of the large ball not covered by the balls of `P`. -/
def hole (R : ℝ) (P : Finset (E3 × ℕ)) : Set E3 :=
  Metric.ball 0 R \ ⋃ p ∈ P, Metric.closedBall p.1 (radius p.2 1)

/-- Volume of the uncovered part. -/
theorem real_hole {R : ℝ} {P : Finset (E3 × ℕ)} (hP : Good R P) (hR : 0 ≤ R) :
    volume.real (hole R P) = vol3 R - ∑ p ∈ P, (p.2 : ℝ) := by
  have hsub : (⋃ p ∈ P, Metric.closedBall p.1 (radius p.2 1)) ⊆ Metric.ball (0 : E3) R := by
    refine Set.iUnion₂_subset fun p hp => Metric.closedBall_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hP.inside p hp]
  have hdis : (P : Set (E3 × ℕ)).PairwiseDisjoint
      (fun p => Metric.closedBall p.1 (radius p.2 1)) := by
    intro p hp p' hp' hne
    refine Metric.closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    linarith [hP.apart p hp p' hp' hne]
  have hun : volume.real (⋃ p ∈ P, Metric.closedBall p.1 (radius p.2 1))
      = ∑ p ∈ P, (p.2 : ℝ) := by
    rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_closedBall)
      (fun _ _ => measure_closedBall_lt_top.ne)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [real_closedBall _ (radius_nn _), vol3_radius]
  rw [hole, measureReal_sdiff hsub
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall)
    measure_ball_lt_top.ne, real_ball _ hR, hun]

/-- The balls of `P` have total volume at most that of the large ball. -/
theorem sum_le {R : ℝ} {P : Finset (E3 × ℕ)} (hP : Good R P) (hR : 0 ≤ R) :
    ∑ p ∈ P, (p.2 : ℝ) ≤ vol3 R := by
  have h := real_hole hP hR
  have : 0 ≤ volume.real (hole R P) := measureReal_nonneg
  linarith

/-- The shell of width `t ≤ ξR` at the boundary of the large ball. -/
theorem shell_le {R t ξ : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (h : t ≤ ξ * R) :
    vol3 R - vol3 (R - t) ≤ 3 * ξ * vol3 R := by
  have hR : 0 ≤ R := ht.trans htR
  have h1 : R ^ 3 - (R - t) ^ 3 ≤ 3 * ξ * R ^ 3 := by
    have e : R ^ 3 - (R - t) ^ 3 = 3 * R ^ 2 * t - t ^ 2 * (3 * R - t) := by ring
    have h2 : 0 ≤ t ^ 2 * (3 * R - t) := mul_nonneg (sq_nonneg _) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 3 * R ^ 2)
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * Real.pi / 3)
  unfold vol3
  linarith

/-- The annulus of width `t ≤ ξr` around a ball of radius `r`. -/
theorem annulus_le {r t ξ : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (h : t ≤ ξ * r) (hξ0 : 0 ≤ ξ)
    (hξ : ξ ≤ 0.525) : vol3 (r + t) - vol3 r ≤ 4.86 * ξ * vol3 r := by
  have h1 : (r + t) ^ 3 ≤ (r + ξ * r) ^ 3 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : 3 + 3 * ξ + ξ ^ 2 ≤ 4.86 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ξ * r ^ 3)
  have h4 : (r + t) ^ 3 - r ^ 3 ≤ 4.86 * ξ * r ^ 3 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * Real.pi / 3)
  unfold vol3
  linarith

/-- One step: adding a maximal family of balls of volume `k` removes a ninth of what is free. -/
theorem step {R ξ : ℝ} {k : ℕ} {P : Finset (E3 × ℕ)} (hP : Good R P) (hR : 0 ≤ R)
    (hr : 20 ≤ radius k 1) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 0.525)
    (htR : radius k 1 + 1 ≤ ξ * R) (htP : ∀ p ∈ P, radius k 1 + 1 ≤ ξ * radius p.2 1) :
    ∃ Q, Good R Q ∧ (∀ p ∈ Q, p ∈ P ∨ p.2 = k) ∧
      vol3 R - ∑ p ∈ Q, (p.2 : ℝ)
        ≤ 8 / 9 * (vol3 R - ∑ p ∈ P, (p.2 : ℝ)) + 7.86 * ξ * vol3 R / 9 := by
  classical
  set r := radius k 1 with hrdef
  set t := r + 1 with htdef
  have ht0 : 0 ≤ t := by linarith
  have htR' : t ≤ R := htR.trans (by
    have := mul_le_mul_of_nonneg_right (hξ.trans (by norm_num : (0.525 : ℝ) ≤ 1)) hR
    linarith)
  let Ot : Set E3 := {x | ‖x‖ ≤ R - t ∧ ∀ p ∈ P, radius p.2 1 + t ≤ ‖x - p.1‖}
  let A : Finset E3 → Prop := fun C =>
    (∀ c ∈ C, c ∈ Ot) ∧ (C : Set E3).Pairwise (fun a b => 2 * r + 1 ≤ ‖a - b‖)
  let Q : Finset E3 → Finset (E3 × ℕ) := fun C => P ∪ C.image (fun c => (c, k))
  have hQ : ∀ C, A C → Good R (Q C) ∧ ∑ p ∈ Q C, (p.2 : ℝ) = ∑ p ∈ P, (p.2 : ℝ) + C.card * k := by
    intro C hC
    have hmem : ∀ p ∈ Q C, p ∈ P ∨ (p.2 = k ∧ p.1 ∈ C) := by
      intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact Or.inl hp
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp
        exact Or.inr ⟨rfl, hc⟩
    have hfar : ∀ p ∈ P, ∀ c ∈ C, radius p.2 1 + r + 1 ≤ ‖c - p.1‖ := by
      intro p hp c hc
      have := (hC.1 c hc).2 p hp
      linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases hmem p hp with hp | ⟨h2, h1⟩
      · exact hP.inside p hp
      · have := (hC.1 _ h1).1
        rw [h2, ← hrdef]
        linarith
    · intro p hp p' hp' hne
      rcases hmem p hp with hp | ⟨h2, h1⟩ <;> rcases hmem p' hp' with hp' | ⟨h2', h1'⟩
      · exact hP.apart p hp p' hp' hne
      · rw [h2', ← hrdef, norm_sub_rev]
        exact hfar p hp _ h1'
      · rw [h2, ← hrdef, add_comm r]
        exact hfar p' hp' _ h1
      · have hne' : p.1 ≠ p'.1 := fun h => hne (Prod.ext h (h2.trans h2'.symm))
        have := hC.2 h1 h1' hne'
        rw [h2, h2', ← hrdef]
        linarith
    · have hdis : Disjoint P (C.image (fun c => (c, k))) := by
        rw [Finset.disjoint_left]
        intro p hp hp'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp'
        have h := hfar _ hp c hc
        rw [sub_self, norm_zero] at h
        have := radius_nn k
        linarith
      rw [Finset.sum_union hdis, Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.1 h).1)]
      simp
  -- a family of largest size
  have hk : (0 : ℝ) < k := by
    rw [← vol3_radius, ← hrdef, vol3]
    have : 0 < r := by linarith
    positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (vol3 R / k)
  have hbound : ∀ C, A C → C.card ≤ M := by
    intro C hC
    have h1 := sum_le (hQ C hC).1 hR
    rw [(hQ C hC).2] at h1
    have h2 : 0 ≤ ∑ p ∈ P, (p.2 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h3 : (C.card : ℝ) ≤ vol3 R / k := by
      rw [le_div_iff₀ hk]; linarith
    exact_mod_cast h3.trans hM
  obtain ⟨C, hC, hmax⟩ : ∃ C, A C ∧ ∀ C', A C' → C'.card ≤ C.card := by
    let S : Set ℕ := {n | ∃ C, A C ∧ C.card = n}
    have hne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hbdd : BddAbove S := ⟨M, by
      rintro n ⟨C, hC, rfl⟩
      exact hbound C hC⟩
    obtain ⟨C, hC, hcard⟩ := Nat.sSup_mem hne hbdd
    exact ⟨C, hC, fun C' hC' => hcard ▸ le_csSup hbdd ⟨C', hC', rfl⟩⟩
  -- maximality: the balls of radius `2r+1` cover `Ot`
  have hcover : ∀ x ∈ Ot, ∃ c ∈ C, ‖x - c‖ < 2 * r + 1 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxC : x ∉ C := by
      intro h
      have := hcon x h
      rw [sub_self, norm_zero] at this
      linarith
    have hA : A (insert x C) := by
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hx
        · exact hC.1 c hc
      · rw [Finset.coe_insert]
        refine hC.2.insert fun c hc _ => ⟨hcon c hc, ?_⟩
        rw [norm_sub_rev]
        exact hcon c hc
    have := hmax _ hA
    rw [Finset.card_insert_of_notMem hxC] at this
    omega
  refine ⟨Q C, (hQ C hC).1, fun p hp => ?_, ?_⟩
  · rcases Finset.mem_union.1 hp with hp | hp
    · exact Or.inl hp
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hp
      exact Or.inr rfl
  -- volumes
  set U1 : Set E3 := ⋃ c ∈ C, Metric.ball c (2 * r + 1) with hU1
  set U2 : Set E3 := Metric.ball (0 : E3) R \ Metric.closedBall 0 (R - t) with hU2
  set U3 : Set E3 := ⋃ p ∈ P, Metric.ball p.1 (radius p.2 1 + t) \
    Metric.closedBall p.1 (radius p.2 1) with hU3
  have hsub : hole R P ⊆ U1 ∪ U2 ∪ U3 := by
    intro x hx
    by_cases h1 : ‖x‖ ≤ R - t
    · by_cases h2 : ∀ p ∈ P, radius p.2 1 + t ≤ ‖x - p.1‖
      · obtain ⟨c, hc, h⟩ := hcover x ⟨h1, h2⟩
        refine Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩))
        rwa [Metric.mem_ball, dist_eq_norm]
      · push Not at h2
        obtain ⟨p, hp, h⟩ := h2
        refine Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, ?_, fun h' => hx.2 ?_⟩)
        · rwa [Metric.mem_ball, dist_eq_norm]
        · exact Set.mem_iUnion₂.2 ⟨p, hp, h'⟩
    · refine Or.inl (Or.inr ⟨hx.1, fun h => h1 ?_⟩)
      rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hfin : volume (U1 ∪ U2 ∪ U3) ≠ ⊤ := by
    refine (measure_union_lt_top (measure_union_lt_top ?_ ?_) ?_).ne
    · exact measure_biUnion_lt_top C.finite_toSet fun _ _ => measure_ball_lt_top
    · exact (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
    · exact measure_biUnion_lt_top P.finite_toSet fun _ _ =>
        (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have h1 : volume.real U1 ≤ 9 * (C.card * k) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have : ∀ c ∈ C, volume.real (Metric.ball c (2 * r + 1)) ≤ 9 * (k : ℝ) := by
      intro c _
      have h9 : (2 * r + 1) ^ 3 ≤ 9 * r ^ 3 := by
        have h1 : (2 * r + 1) ^ 3 ≤ (2.05 * r) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        have h2 : 0 ≤ r ^ 3 := pow_nonneg (by linarith) 3
        nlinarith
      have h := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 4 * Real.pi / 3)
      rw [real_ball _ (by linarith), ← vol3_radius k, ← hrdef]
      unfold vol3
      linarith
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : volume.real U2 ≤ 3 * ξ * vol3 R := by
    rw [hU2, measureReal_sdiff (Metric.closedBall_subset_ball (by linarith))
      measurableSet_closedBall measure_ball_lt_top.ne, real_ball _ hR,
      real_closedBall _ (by linarith)]
    exact shell_le ht0 htR' htR
  have h3 : volume.real U3 ≤ 4.86 * ξ * vol3 R := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have : ∀ p ∈ P, volume.real (Metric.ball p.1 (radius p.2 1 + t) \
        Metric.closedBall p.1 (radius p.2 1)) ≤ 4.86 * ξ * (p.2 : ℝ) := by
      intro p hp
      have hrp := radius_nn p.2
      rw [measureReal_sdiff (Metric.closedBall_subset_ball (by linarith))
        measurableSet_closedBall measure_ball_lt_top.ne, real_ball _ (by linarith),
        real_closedBall _ hrp, ← vol3_radius p.2]
      exact annulus_le hrp ht0 (htP p hp) hξ0 hξ
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le hP hR) (by positivity)
  have h4 : vol3 R - ∑ p ∈ P, (p.2 : ℝ)
      ≤ volume.real U1 + volume.real U2 + volume.real U3 := by
    rw [← real_hole hP hR]
    refine (measureReal_mono hsub hfin).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    linarith [measureReal_union_le (μ := volume) U1 U2]
  rw [(hQ C hC).2]
  linarith

end Packing

open Packing in
/-- Balls of the volumes `n k` fill the ball of volume `N` up to a fraction `(8/9)^m + 11/D`. -/
theorem exists_packing {m : ℕ} (n : ℕ → ℕ) {D : ℝ} (hD : 2 ≤ D) (h0 : 20 ≤ radius (n 0) 1)
    (hn : ∀ k, k + 1 < m → D * radius (n k) 1 ≤ radius (n (k + 1)) 1) {N : ℕ} (hm : 1 ≤ m)
    (hN : D * radius (n (m - 1)) 1 ≤ radius N 1) :
    ∃ P : Finset (E3 × ℕ), (∀ p ∈ P, ∃ k < m, p.2 = n k) ∧
      (∀ p ∈ P, ‖p.1‖ + radius p.2 1 + 1 ≤ radius N 1) ∧
      (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → radius p.2 1 + radius p'.2 1 + 1 ≤ ‖p.1 - p'.1‖) ∧
      (N : ℝ) - ∑ p ∈ P, (p.2 : ℝ) ≤ ((8 / 9) ^ m + 11 / D) * N := by
  set R := radius N 1 with hRdef
  have hR : 0 ≤ R := radius_nn N
  have hD0 : 0 < D := by linarith
  have hgrow : ∀ k, k + 1 < m → radius (n k) 1 ≤ radius (n (k + 1)) 1 := fun k hk =>
    (le_mul_of_one_le_left (radius_nn _) (by linarith)).trans (hn k hk)
  have hmono : ∀ a b, a ≤ b → b < m → radius (n a) 1 ≤ radius (n b) 1 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun hb => (ih (by omega)).trans (hgrow b hb)
  have key : ∀ j ≤ m, ∃ P : Finset (E3 × ℕ), Good R P ∧
      (∀ p ∈ P, ∃ i, m - j ≤ i ∧ i < m ∧ p.2 = n i) ∧
      (N : ℝ) - ∑ p ∈ P, (p.2 : ℝ) ≤ ((8 / 9) ^ j + 10.5 / D) * N := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨∅, ⟨by simp, by simp⟩, by simp, ?_⟩
      have h : (0 : ℝ) ≤ 10.5 / D * N := by positivity
      rw [Finset.sum_empty, pow_zero]
      linarith
    | succ j ih =>
      intro hj
      obtain ⟨P, hP, hidx, hf⟩ := ih (by omega)
      set k := m - (j + 1) with hk
      have hkm : k < m := by omega
      have hr : 20 ≤ radius (n k) 1 := h0.trans (hmono 0 k (Nat.zero_le _) hkm)
      have ht : radius (n k) 1 + 1 ≤ 1.05 / D * (D * radius (n k) 1) := by
        have e : 1.05 / D * (D * radius (n k) 1) = 1.05 * radius (n k) 1 := by
          field_simp
        rw [e]; linarith
      have hξ0 : (0 : ℝ) ≤ 1.05 / D := by positivity
      have hξ : (1.05 : ℝ) / D ≤ 0.525 := by
        rw [div_le_iff₀ hD0]; linarith
      have htR : radius (n k) 1 + 1 ≤ 1.05 / D * R := by
        refine ht.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hN) hξ0)
        exact mul_le_mul_of_nonneg_left (hmono k (m - 1) (by omega) (by omega)) hD0.le
      have htP : ∀ p ∈ P, radius (n k) 1 + 1 ≤ 1.05 / D * radius p.2 1 := by
        intro p hp
        obtain ⟨i, hi, him, h2⟩ := hidx p hp
        rw [h2]
        refine ht.trans (mul_le_mul_of_nonneg_left ?_ hξ0)
        exact (hn k (by omega)).trans (hmono (k + 1) i (by omega) him)
      obtain ⟨Q, hQ, hmem, hstep⟩ := step hP hR hr hξ0 hξ htR htP
      rw [hRdef, vol3_radius] at hstep
      refine ⟨Q, hQ, fun p hp => ?_, ?_⟩
      · rcases hmem p hp with hp | h2
        · obtain ⟨i, hi, him, h2⟩ := hidx p hp
          exact ⟨i, by omega, him, h2⟩
        · exact ⟨k, le_rfl, hkm, h2⟩
      · have hu : (0 : ℝ) ≤ N / D := by positivity
        have e1 : 7.86 * (1.05 / D) * (N : ℝ) = 8.253 * (N / D) := by ring
        have e2 : ∀ a : ℝ, (a + 10.5 / D) * N = a * N + 10.5 * (N / D) := fun a => by ring
        rw [e1] at hstep
        rw [e2] at hf ⊢
        rw [pow_succ]
        linarith
  obtain ⟨P, hP, hidx, hf⟩ := key m le_rfl
  refine ⟨P, fun p hp => ?_, hP.inside, hP.apart, hf.trans ?_⟩
  · obtain ⟨i, _, him, h2⟩ := hidx p hp
    exact ⟨i, him, h2⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : (10.5 : ℝ) / D ≤ 11 / D := div_le_div_of_nonneg_right (by norm_num) hD0.le
    linarith

end Results.DiluteGas
