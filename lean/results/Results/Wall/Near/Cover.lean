import Results.Wall.Defs

/-! Package A11: the set of the nuclei and the edges of the graph, and its covering. -/

set_option autoImplicit false

open MeasureTheory Metric Set
open scoped ENNReal
open D69N (E3 Molecule)

noncomputable section

namespace Results.Wall.NearAux

/-- A preconnected set of length `≤ ℓ` holds at most `2ℓ/s + 1` points at mutual distance `> s`. -/
theorem card_le_of_separated {D : Set E3} (hD : IsClosed D) (hc : IsPreconnected D) {ℓ s : ℝ}
    (hℓ : 0 ≤ ℓ) (hs : 0 < s) (hlen : μH[1] D ≤ ENNReal.ofReal ℓ) (F : Finset E3)
    (hF : ∀ p ∈ F, p ∈ D) (hsep : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → s < dist p q) :
    (F.card : ℝ) ≤ 2 * ℓ / s + 1 := by
  have h2 : 0 ≤ 2 * ℓ / s := by positivity
  rcases le_or_gt F.card 1 with h1 | h1
  · have : (F.card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  have hpiece : ∀ p ∈ F, ENNReal.ofReal (s / 2) ≤ μH[1] (D ∩ closedBall p (s / 2)) := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne h1 p
    have hfar : s < dist q p := hsep q hq p hp hqp
    have hlip : LipschitzWith 1 (fun x : E3 => dist x p) := LipschitzWith.dist_left p
    have hsub : Icc 0 (s / 2) ⊆ (fun x : E3 => dist x p) '' (D ∩ closedBall p (s / 2)) := by
      intro t ht
      have himg := (hc.image _ hlip.continuous.continuousOn).Icc_subset
        (mem_image_of_mem (fun x : E3 => dist x p) (hF p hp))
        (mem_image_of_mem (fun x : E3 => dist x p) (hF q hq))
      have htm : t ∈ Icc (dist p p) (dist q p) := by
        rw [dist_self]
        exact ⟨ht.1, by linarith [ht.2]⟩
      obtain ⟨x, hx, hxt⟩ := himg htm
      refine ⟨x, ⟨hx, ?_⟩, hxt⟩
      rw [mem_closedBall, show dist x p = t from hxt]
      exact ht.2
    have hvol : μH[1] (Icc (0 : ℝ) (s / 2)) = ENNReal.ofReal (s / 2) := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    calc ENNReal.ofReal (s / 2) = μH[1] (Icc (0 : ℝ) (s / 2)) := hvol.symm
      _ ≤ μH[1] ((fun x : E3 => dist x p) '' (D ∩ closedBall p (s / 2))) := measure_mono hsub
      _ ≤ μH[1] (D ∩ closedBall p (s / 2)) := by
          have := hlip.hausdorffMeasure_image_le zero_le_one (D ∩ closedBall p (s / 2))
          simpa using this
  have hdisj : (F : Set E3).PairwiseDisjoint fun p => D ∩ closedBall p (s / 2) := by
    intro p hp q hq hpq
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    exact closedBall_disjoint_closedBall (by linarith [hsep p hp q hq hpq])
  have hsum : ∑ _p ∈ F, ENNReal.ofReal (s / 2) ≤ ENNReal.ofReal ℓ :=
    calc ∑ _p ∈ F, ENNReal.ofReal (s / 2)
        ≤ ∑ p ∈ F, μH[1] (D ∩ closedBall p (s / 2)) := Finset.sum_le_sum hpiece
      _ = μH[1] (⋃ p ∈ F, D ∩ closedBall p (s / 2)) :=
          (measure_biUnion_finset hdisj
            fun p _ => (hD.inter isClosed_closedBall).measurableSet).symm
      _ ≤ μH[1] D := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
      _ ≤ ENNReal.ofReal ℓ := hlen
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff hℓ] at hsum
  have : (F.card : ℝ) ≤ 2 * ℓ / s := by
    rw [le_div_iff₀ hs]
    linarith
  linarith

/-- A preconnected closed set of length `≤ ℓ` is covered by `2ℓ/s + 1` balls of radius `s`. -/
theorem exists_cover {D : Set E3} (hD : IsClosed D) (hc : IsPreconnected D) {ℓ s : ℝ}
    (hℓ : 0 ≤ ℓ) (hs : 0 < s) (hlen : μH[1] D ≤ ENNReal.ofReal ℓ) :
    ∃ F : Finset E3, (F.card : ℝ) ≤ 2 * ℓ / s + 1 ∧ D ⊆ ⋃ z ∈ F, closedBall z s := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Finset E3, (∀ p ∈ F, p ∈ D) ∧
    (∀ p ∈ F, ∀ q ∈ F, p ≠ q → s < dist p q) ∧ F.card = n
  set B := ⌊2 * ℓ / s + 1⌋₊ with hB
  have hbound : ∀ n, P n → n ≤ B := by
    rintro n ⟨F, h1, h2, rfl⟩
    exact Nat.le_floor (card_le_of_separated hD hc hℓ hs hlen F h1 h2)
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hmax : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le B) h0
  obtain ⟨F, hF, hsep, hcard⟩ := hmax
  refine ⟨F, card_le_of_separated hD hc hℓ hs hlen F hF hsep, fun z hz => ?_⟩
  by_contra hcon
  have hfar : ∀ p ∈ F, s < dist z p := by
    intro p hp
    by_contra h
    exact hcon (mem_iUnion₂.2 ⟨p, hp, mem_closedBall.2 (not_lt.1 h)⟩)
  have hzF : z ∉ F := fun h => by
    have := hfar z h
    rw [dist_self] at this
    linarith
  have hP : P (F.card + 1) := by
    refine ⟨insert z F, ?_, ?_, Finset.card_insert_of_notMem hzF⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with h | hp
      · rw [h]; exact hz
      · exact hF p hp
    · intro p hp q hq hpq
      rcases Finset.mem_insert.1 hp with h | hp
      · rcases Finset.mem_insert.1 hq with h' | hq
        · exact absurd (h.trans h'.symm) hpq
        · rw [h]; exact hfar q hq
      · rcases Finset.mem_insert.1 hq with h' | hq
        · rw [h', dist_comm]
          exact hfar p hp
        · exact hsep p hp q hq hpq
  have hle := Nat.le_findGreatest (hbound _ hP) hP
  omega

/-- The nuclei and the segments along the edges of a connected graph. -/
theorem exists_graph_set {zmax : ℕ} {Q δ L : ℝ} {N : ℕ} {mol : Molecule}
    (h : InClass zmax Q δ L N mol) :
    ∃ D : Set E3, IsCompact D ∧ (∀ m, mol.pos m ∈ D) ∧ IsPreconnected D ∧
      μH[1] D ≤ ENNReal.ofReal (L * N) := by
  classical
  obtain ⟨G, hG, hlen⟩ := h.connected
  set E : Finset (Fin mol.M × Fin mol.M) :=
    Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2) with hE
  set S : Set E3 := ⋃ e ∈ E, segment ℝ (mol.pos e.1) (mol.pos e.2) with hS
  set D : Set E3 := S ∪ range mol.pos with hDdef
  have hnode : ∀ m, mol.pos m ∈ D := fun m => Or.inr (mem_range_self m)
  have hcompact : IsCompact D := by
    refine IsCompact.union (E.finite_toSet.isCompact_biUnion fun e _ => ?_)
      (finite_range _).isCompact
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hseg : ∀ u v, G.Adj u v → segment ℝ (mol.pos u) (mol.pos v) ⊆ D := by
    intro u v huv x hx
    refine Or.inl (mem_iUnion₂.2 ?_)
    rcases lt_or_gt_of_ne huv.ne with hlt | hlt
    · exact ⟨(u, v), by simp [hE, hlt, huv], hx⟩
    · exact ⟨(v, u), by simp [hE, hlt, huv.symm], by rw [segment_symm]; exact hx⟩
  have hwalk : ∀ u v (_ : G.Walk u v), ∃ t ⊆ D, IsPreconnected t ∧ mol.pos u ∈ t ∧
      mol.pos v ∈ t := by
    intro u v w
    induction w with
    | @nil a =>
      exact ⟨{mol.pos a}, singleton_subset_iff.2 (hnode a), isPreconnected_singleton,
        rfl, rfl⟩
    | @cons a b c hadj p ih =>
      obtain ⟨t, htD, ht, hb, hc⟩ := ih
      refine ⟨segment ℝ (mol.pos a) (mol.pos b) ∪ t, union_subset (hseg _ _ hadj) htD, ?_,
        Or.inl (left_mem_segment _ _ _), Or.inr hc⟩
      exact (convex_segment _ _).isPreconnected.union (mol.pos b) (right_mem_segment _ _ _) hb ht
  have hpre : IsPreconnected D := by
    obtain ⟨m0⟩ := hG.nonempty
    refine isPreconnected_of_forall (mol.pos m0) fun y hy => ?_
    rcases hy with hy | ⟨m, rfl⟩
    · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
      have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.1 he).2.2
      obtain ⟨w⟩ := hG.preconnected m0 e.1
      obtain ⟨t, htD, ht, h0, h1⟩ := hwalk _ _ w
      refine ⟨t ∪ segment ℝ (mol.pos e.1) (mol.pos e.2), union_subset htD (hseg _ _ hadj),
        Or.inl h0, Or.inr hye, ?_⟩
      exact ht.union (mol.pos e.1) h1 (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected
    · obtain ⟨w⟩ := hG.preconnected m0 m
      obtain ⟨t, htD, ht, h0, h1⟩ := hwalk _ _ w
      exact ⟨t, htD, h0, h1, ht⟩
  refine ⟨D, hcompact, hnode, hpre, ?_⟩
  -- the length
  set A : Fin mol.M → Fin mol.M → ℝ :=
    fun l m => if G.Adj l m then ‖mol.pos l - mol.pos m‖ else 0 with hA
  have hA0 : ∀ l m, 0 ≤ A l m := fun l m => by
    rw [hA]; dsimp only; split_ifs <;> positivity
  have hsum : ∑ e ∈ E, dist (mol.pos e.1) (mol.pos e.2) ≤ L * N := by
    have h1 : ∑ e ∈ E, dist (mol.pos e.1) (mol.pos e.2)
        = ∑ l, ∑ m, if l < m then A l m else 0 := by
      rw [hE, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [ite_and, hA]
      simp only [dist_eq_norm]
    have h2 : (∑ l, ∑ m, if l < m then A l m else 0)
        + (∑ l, ∑ m, if m < l then A l m else 0) ≤ ∑ l, ∑ m, A l m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rcases lt_trichotomy l m with h | h | h
      · simp [h, h.asymm]
      · subst h; simpa using hA0 l l
      · simp [h, h.asymm]
    have h3 : (∑ l, ∑ m, if m < l then A l m else 0)
        = ∑ l, ∑ m, if l < m then A l m else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      have : A m l = A l m := by
        simp only [hA, G.adj_comm m l, norm_sub_rev (mol.pos m)]
      rw [this]
    have h4 : (∑ l, ∑ m, A l m) / 2 ≤ L * N := by
      refine le_trans (le_of_eq ?_) hlen
      congr 1
    rw [h1]
    linarith
  have hnull : μH[1] (range mol.pos) = 0 := by
    have := Measure.nullSingletonClass_hausdorff E3 (d := 1) one_pos
    exact (finite_range mol.pos).measure_zero _
  calc μH[1] D ≤ μH[1] S + μH[1] (range mol.pos) := measure_union_le _ _
    _ = μH[1] S := by rw [hnull, add_zero]
    _ ≤ ∑ e ∈ E, μH[1] (segment ℝ (mol.pos e.1) (mol.pos e.2)) := measure_biUnion_finset_le _ _
    _ = ∑ e ∈ E, ENNReal.ofReal (dist (mol.pos e.1) (mol.pos e.2)) := by
        simp only [hausdorffMeasure_segment, edist_dist]
    _ = ENNReal.ofReal (∑ e ∈ E, dist (mol.pos e.1) (mol.pos e.2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg).symm
    _ ≤ ENNReal.ofReal (L * N) := ENNReal.ofReal_le_ofReal hsum

end Results.Wall.NearAux
