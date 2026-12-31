import Results.DiluteGas.AddBall
import Results.DiluteGas.Packing
import Results.DiluteGas.Limit.Energy

/-! Package C17, second helper: filling a large droplet ball by ball (PROOF-2, 6.3 to 6.5). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Limit

/-- The statement of the filler of package C14. -/
def Filler : Prop :=
  ∃ C : ℝ, ∀ {q M : ℕ} {S : Set E3} {h : ℝ}, 1 ≤ q → 1 ≤ M → Region S M →
    Roomy S → 0 ≤ h → ∃ Ψ : (Fin M → Fin q) → Pos M → ℂ, QState Ψ ∧
      (∃ T, IsCompact T ∧ T ⊆ interior S ∧ InSet T Ψ) ∧
      enS h (jell S) Ψ ≤ C * (1 + h ^ 2) * M

/-- The statement of `roomy_holes` of package C3. -/
def Holes : Prop :=
  ∀ {N : ℕ} (P : Finset (E3 × ℝ)), (∀ p ∈ P, 20 ≤ p.2) →
    (∀ p ∈ P, ‖p.1‖ + p.2 + 1 ≤ radius N 1) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p.2 + p'.2 + 1 ≤ ‖p.1 - p'.1‖) →
    Roomy (droplet N 1 \ ⋃ p ∈ P, Metric.closedBall p.1 p.2)

/-- The closed ball of radius `radius n 1` has volume `n`. -/
theorem volume_closedBall_radius (c : E3) (n : ℕ) :
    volume (Metric.closedBall c (radius n 1)) = n := by
  refine (ENNReal.toReal_eq_toReal_iff' measure_closedBall_lt_top.ne
    (ENNReal.natCast_ne_top n)).1 ?_
  rw [ENNReal.toReal_natCast, ← Measure.real,
    Packing.real_closedBall _ (Packing.radius_nn _), Packing.vol3_radius]

/-- The droplet of volume `N` is a region. -/
theorem region_ball (N : ℕ) : Region (droplet N 1) N := by
  refine ⟨measurableSet_droplet N, isBounded_droplet N, ?_⟩
  have hfin : volume (droplet N 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine (ENNReal.toReal_eq_toReal_iff' hfin (ENNReal.natCast_ne_top N)).1 ?_
  rw [ENNReal.toReal_natCast, ← Measure.real, droplet,
    Packing.real_ball _ (Packing.radius_nn _), Packing.vol3_radius]

/-- The droplet is roomy. -/
theorem roomy_ball (hholes : Holes) (N : ℕ) : Roomy (droplet N 1) := by
  have := hholes (N := N) ∅ (by simp) (by simp) (by simp)
  simpa using this

/-- The part of the droplet left free by the balls has a positive whole number of particles. -/
theorem region_hole {N : ℕ} {P : Finset (E3 × ℕ)} (hP : Packing.Good (radius N 1) P)
    (hR : 1 ≤ radius N 1) :
    ∃ M : ℕ, 1 ≤ M ∧ M + ∑ p ∈ P, p.2 = N ∧ Region (Packing.hole (radius N 1) P) M := by
  have hR0 : 0 ≤ radius N 1 := by linarith
  have hvol : volume.real (Packing.hole (radius N 1) P) = (N : ℝ) - ∑ p ∈ P, (p.2 : ℝ) := by
    rw [Packing.real_hole hP hR0, Packing.vol3_radius]
  have hbdd : Bornology.IsBounded (Packing.hole (radius N 1) P) :=
    Metric.isBounded_ball.subset Set.sdiff_subset
  have hfin : volume (Packing.hole (radius N 1) P) ≠ ⊤ := hbdd.measure_lt_top.ne
  have hpos : 0 < volume.real (Packing.hole (radius N 1) P) := by
    set x : E3 := EuclideanSpace.single 0 (radius N 1 - 1 / 2) with hx
    have hxn : ‖x‖ = radius N 1 - 1 / 2 := by
      rw [hx, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    have hsub : Metric.ball x (1 / 4) ⊆ Packing.hole (radius N 1) P := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' y x
        linarith
      · rw [Set.mem_iUnion₂]
        rintro ⟨p, hp, hyp⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hyp
        have h1 := hP.inside p hp
        have h2 := norm_le_norm_add_norm_sub' x y
        have h3 := norm_le_norm_add_norm_sub' y p.1
        rw [norm_sub_rev] at h2
        linarith
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub hfin)
    rw [Packing.real_ball _ (by norm_num), Packing.vol3]
    positivity
  have hlt : ∑ p ∈ P, p.2 < N := by
    have : (∑ p ∈ P, (p.2 : ℝ)) < N := by linarith
    exact_mod_cast this
  refine ⟨N - ∑ p ∈ P, p.2, by omega, by omega, ?_, hbdd, ?_⟩
  · exact Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall)
  · refine (ENNReal.toReal_eq_toReal_iff' hfin (ENNReal.natCast_ne_top _)).1 ?_
    rw [ENNReal.toReal_natCast, ← Measure.real, hvol, Nat.cast_sub hlt.le]
    push_cast
    rfl

/-- All balls added one after the other to a state of the free part. -/
theorem add_balls {q N M : ℕ} {h E₀ : ℝ} {P : Finset (E3 × ℕ)}
    (hP : Packing.Good (radius N 1) P) (hn : ∀ p ∈ P, 1 ≤ p.2) (e : ℕ → ℝ)
    (hnear : ∀ p ∈ P, ∃ (Ψ : (Fin p.2 → Fin q) → Pos p.2 → ℂ) (r : ℝ), QState Ψ ∧
      r < radius p.2 1 ∧ InSet (Metric.closedBall 0 r) Ψ ∧
      enS h (jell (droplet p.2 1)) Ψ ≤ e p.2)
    (hM : Region (Packing.hole (radius N 1) P) M)
    (h0 : ∃ Ψ : (Fin M → Fin q) → Pos M → ℂ, QState Ψ ∧
      (∃ T, IsCompact T ∧ T ⊆ interior (Packing.hole (radius N 1) P) ∧ InSet T Ψ) ∧
      enS h (jell (Packing.hole (radius N 1) P)) Ψ ≤ E₀)
    (Q : Finset (E3 × ℕ)) (hQ : Q ⊆ P) :
    ∃ K : ℕ, K = M + ∑ p ∈ Q, p.2 ∧
      Region (Packing.hole (radius N 1) P ∪ ⋃ p ∈ Q, Metric.closedBall p.1 (radius p.2 1)) K ∧
      ∃ Ψ : (Fin K → Fin q) → Pos K → ℂ, QState Ψ ∧
        (∃ T, IsCompact T ∧ T ⊆ droplet N 1 ∧
          (∀ p ∈ P, p ∉ Q → Disjoint T (Metric.closedBall p.1 (radius p.2 1))) ∧ InSet T Ψ) ∧
        enS h (jell (Packing.hole (radius N 1) P
            ∪ ⋃ p ∈ Q, Metric.closedBall p.1 (radius p.2 1))) Ψ
          ≤ E₀ + ∑ p ∈ Q, e p.2 := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    obtain ⟨Ψ, hΨ, ⟨T, hT, hT', hs⟩, hen⟩ := h0
    have hTh : T ⊆ Packing.hole (radius N 1) P := hT'.trans interior_subset
    have e0 : Packing.hole (radius N 1) P
        ∪ ⋃ p ∈ (∅ : Finset (E3 × ℕ)), Metric.closedBall p.1 (radius p.2 1)
        = Packing.hole (radius N 1) P := by simp
    rw [e0]
    refine ⟨M, by simp, hM, Ψ, hΨ, ⟨T, hT, hTh.trans Set.sdiff_subset, fun p hp _ => ?_, hs⟩,
      by simpa using hen⟩
    exact Set.disjoint_left.2 fun y hy hyp => (hTh hy).2 (Set.mem_biUnion hp hyp)
  | insert p Q hpQ ih =>
    have hpP : p ∈ P := hQ (Finset.mem_insert_self _ _)
    have hQP : Q ⊆ P := (Finset.subset_insert _ _).trans hQ
    obtain ⟨K, hK, hreg, Ψ, hΨ, ⟨T, hT, hTd, hdis, hs⟩, hen⟩ := ih hQP
    obtain ⟨Ψ₁, r, h₁, hr, s₁, hen₁⟩ := hnear p hpP
    have hballs : ∀ p' ∈ P, p' ≠ p → Disjoint (Metric.closedBall p'.1 (radius p'.2 1))
        (Metric.closedBall p.1 (radius p.2 1)) := by
      intro p' hp' hne
      refine Metric.closedBall_disjoint_closedBall ?_
      rw [dist_eq_norm]
      linarith [hP.apart p' hp' p hpP hne]
    have hd : Disjoint (Packing.hole (radius N 1) P
          ∪ ⋃ p ∈ Q, Metric.closedBall p.1 (radius p.2 1))
        (Metric.closedBall p.1 (radius p.2 1)) := by
      refine Set.disjoint_union_left.2 ⟨?_, ?_⟩
      · exact Set.disjoint_left.2 fun y hy hyp => hy.2 (Set.mem_biUnion hpP hyp)
      · refine Set.disjoint_iUnion₂_left.2 fun p' hp' => hballs p' (hQP hp') ?_
        rintro rfl
        exact hpQ hp'
    obtain ⟨Ψ', hΨ', hs', hen'⟩ := add_ball (hn p hpP) p.1 hreg hd h₁ hΨ hr s₁ hT
      (hdis p hpP hpQ) hs h
    have eS : Packing.hole (radius N 1) P
          ∪ ⋃ p' ∈ insert p Q, Metric.closedBall p'.1 (radius p'.2 1)
        = Metric.closedBall p.1 (radius p.2 1) ∪ (Packing.hole (radius N 1) P
          ∪ ⋃ p ∈ Q, Metric.closedBall p.1 (radius p.2 1)) := by
      rw [Finset.set_biUnion_insert, Set.union_left_comm]
    have hsmall : Metric.closedBall p.1 r ⊆ Metric.closedBall p.1 (radius p.2 1) :=
      Metric.closedBall_subset_closedBall hr.le
    rw [eS]
    refine ⟨p.2 + K, by rw [Finset.sum_insert hpQ, hK]; omega,
      ⟨measurableSet_closedBall.union hreg.meas, Metric.isBounded_closedBall.union hreg.bdd, ?_⟩,
      Ψ', hΨ', ⟨Metric.closedBall p.1 r ∪ T, (isCompact_closedBall _ _).union hT,
        Set.union_subset (hsmall.trans ?_) hTd, fun p' hp' hn' => ?_, hs'⟩, ?_⟩
    · rw [Set.union_comm, measure_union hd measurableSet_closedBall, hreg.vol,
        volume_closedBall_radius, Nat.cast_add, add_comm]
    · refine Metric.closedBall_subset_ball' ?_
      rw [dist_zero_right]
      linarith [hP.inside p hpP]
    · have hne : p ≠ p' := by
        rintro rfl
        exact hn' (Finset.mem_insert_self _ _)
      refine Set.disjoint_union_left.2 ⟨(hballs p' hp' hne.symm).symm.mono_left hsmall, ?_⟩
      exact hdis p' hp' fun hm => hn' (Finset.mem_insert_of_mem hm)
    · rw [Finset.sum_insert hpQ]
      linarith

/-- Filling the whole droplet: the ground state energy against the energies of the balls. -/
theorem gse_le_sum (hst : Stable) {q N M : ℕ} {h E₀ : ℝ} {P : Finset (E3 × ℕ)}
    (hP : Packing.Good (radius N 1) P) (hn : ∀ p ∈ P, 1 ≤ p.2) (e : ℕ → ℝ)
    (hnear : ∀ p ∈ P, ∃ (Ψ : (Fin p.2 → Fin q) → Pos p.2 → ℂ) (r : ℝ), QState Ψ ∧
      r < radius p.2 1 ∧ InSet (Metric.closedBall 0 r) Ψ ∧
      enS h (jell (droplet p.2 1)) Ψ ≤ e p.2)
    (hM : Region (Packing.hole (radius N 1) P) M) (hMN : M + ∑ p ∈ P, p.2 = N)
    (h0 : ∃ Ψ : (Fin M → Fin q) → Pos M → ℂ, QState Ψ ∧
      (∃ T, IsCompact T ∧ T ⊆ interior (Packing.hole (radius N 1) P) ∧ InSet T Ψ) ∧
      enS h (jell (Packing.hole (radius N 1) P)) Ψ ≤ E₀) :
    gse q N h ≤ E₀ + ∑ p ∈ P, e p.2 := by
  obtain ⟨K, hK, -, Ψ, hΨ, ⟨T, hT, hTd, -, hs⟩, hen⟩ :=
    add_balls hP hn e hnear hM h0 P Finset.Subset.rfl
  have eS : Packing.hole (radius N 1) P ∪ ⋃ p ∈ P, Metric.closedBall p.1 (radius p.2 1)
      = droplet N 1 := by
    refine Set.sdiff_union_of_subset (Set.iUnion₂_subset fun p hp => ?_)
    refine Metric.closedBall_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hP.inside p hp]
  rw [eS] at hen
  have hKN : K = N := hK.trans hMN
  subst hKN
  exact (gse_le hst hΨ hT hTd hs).trans hen

end Results.DiluteGas.Limit
