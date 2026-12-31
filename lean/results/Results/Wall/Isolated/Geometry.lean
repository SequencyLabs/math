import Results.Wall.Defs

/-! Geometry for Lemma 10.1: the cell without finitely many points is connected, the bump that
moves one coordinate, and the preimage of a ball under a motion that translates it. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.IsolatedAux

/-- The cell is open. -/
lemma cell_isOpen (s : ℝ) (q : E3) : IsOpen (cell s q) := by
  have : cell s q = ⋂ a : Fin 3, {y : E3 | q a < y a} ∩ {y : E3 | y a < q a + s} := by
    ext y; simp [cell, Set.mem_iInter]
  rw [this]
  refine isOpen_iInter_of_finite fun a => ?_
  have hc : Continuous fun y : E3 => y a := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- The cell is convex. -/
lemma cell_convex (s : ℝ) (q : E3) : Convex ℝ (cell s q) := by
  intro y hy z hz a b ha hb hab i
  have h1 := hy i
  have h2 := hz i
  have e : (a • y + b • z) i = a * y i + b * z i := by simp
  have key := convex_Ioo (q i) (q i + s) (x := y i) h1 (y := z i) h2 ha hb hab
  rw [e]
  simpa using key

/-- The cell is bounded. -/
lemma cell_isBounded (s : ℝ) (q : E3) : Bornology.IsBounded (cell s q) := by
  refine (Metric.isBounded_iff_subset_closedBall q).2 ⟨Real.sqrt (∑ _i : Fin 3, s ^ 2), ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h1 := hy i
  rw [Real.dist_eq, sq_abs]
  nlinarith [h1.1, h1.2]

/-- A line in `ℝ³` is a null set. -/
lemma volume_line (a f : E3) : volume (Set.range fun t : ℝ => a + t • (f - a)) = 0 := by
  have hne : (ℝ ∙ (f - a)) ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ (ℝ ∙ (f - a)) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({f - a} : Set E3)
      simpa using this
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  have e : (Set.range fun t : ℝ => a + t • (f - a))
      = (fun y => -a + y) ⁻¹' ((ℝ ∙ (f - a) : Submodule ℝ E3) : Set E3) := by
    ext y
    simp only [Set.mem_range, Set.mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, by abel⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht]; abel⟩
  rw [e, measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hne

/-- A segment from `a ∉ F` to a point off all lines from `a` through `F` misses `F`. -/
lemma segment_off {a c : E3} {F : Set E3} (ha : a ∉ F)
    (hc : ∀ f ∈ F, c ∉ Set.range fun t : ℝ => a + t • (f - a)) {y : E3}
    (hy : y ∈ segment ℝ a c) : y ∉ F := by
  intro hyF
  rw [segment_eq_image'] at hy
  obtain ⟨θ, _, rfl⟩ := hy
  by_cases h0 : θ = 0
  · subst h0; simp at hyF; exact ha hyF
  · refine hc _ hyF ⟨θ⁻¹, ?_⟩
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h0, one_smul]
    abel

/-- An open convex set in `ℝ³` without finitely many points is connected. -/
lemma isPreconnected_diff_finite {K : Set E3} (ho : IsOpen K) (hc : Convex ℝ K) {F : Set E3}
    (hF : F.Finite) : IsPreconnected (K \ F) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set L : Set E3 := ⋃ f ∈ F, ((Set.range fun t : ℝ => a + t • (f - a))
    ∪ Set.range fun t : ℝ => b + t • (f - b)) with hL
  have hL0 : volume L = 0 := by
    rw [hL, measure_biUnion_null_iff hF.countable]
    intro f _
    exact measure_union_null (volume_line a f) (volume_line b f)
  have : ¬ K ⊆ L := by
    intro h
    have := measure_mono_null h hL0
    exact (ho.measure_pos volume ⟨a, ha.1⟩).ne' this
  obtain ⟨c, hcK, hcL⟩ := Set.not_subset.1 this
  have hca : ∀ f ∈ F, c ∉ Set.range fun t : ℝ => a + t • (f - a) := fun f hf h =>
    hcL (Set.mem_biUnion hf (Or.inl h))
  have hcb : ∀ f ∈ F, c ∉ Set.range fun t : ℝ => b + t • (f - b) := fun f hf h =>
    hcL (Set.mem_biUnion hf (Or.inr h))
  refine ⟨segment ℝ a c ∪ segment ℝ b c, ?_, Or.inl (left_mem_segment ℝ a c),
    Or.inr (left_mem_segment ℝ b c), ?_⟩
  · rintro y (hy | hy)
    · exact ⟨hc.segment_subset ha.1 hcK hy, segment_off ha.2 hca hy⟩
    · exact ⟨hc.segment_subset hb.1 hcK hy, segment_off hb.2 hcb hy⟩
  · exact (convex_segment a c).isPreconnected.union c (right_mem_segment ℝ a c)
      (right_mem_segment ℝ b c) (convex_segment b c).isPreconnected

/-- A bump of small height: constant `δ` for `‖y‖ ≤ 2g`, zero for `‖y‖ > 3g`, and all its
derivatives up to order two are at most `1`, also after a translation. -/
lemma exists_bump {g : ℝ} (hg : 0 < g) : ∃ δ > 0, ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ p : E3, HasCompactSupport fun y => φ (y - p)) ∧
    (∀ p : E3, tsupport (fun y => φ (y - p)) ⊆ Metric.closedBall p (3 * g)) ∧
    (∀ p : E3, ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => φ (y - p)) x‖ ≤ 1) ∧
    (∀ y, ‖y‖ ≤ 2 * g → φ y = δ) ∧ ∀ y, 3 * g < ‖y‖ → φ y = 0 := by
  let f : ContDiffBump (0 : E3) := ⟨2 * g, 3 * g, by linarith, by linarith⟩
  have hf : ContDiff ℝ ∞ (f : E3 → ℝ) := f.contDiff
  have hb : ∀ k : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ k (f : E3 → ℝ) x‖ ≤ M := fun k =>
    (f.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose M hM using hb
  have hM0 : ∀ k, 0 ≤ M k := fun k => (norm_nonneg _).trans (hM k 0)
  set δ : ℝ := (1 + M 0 + M 1 + M 2)⁻¹ with hδdef
  have hden : 0 < 1 + M 0 + M 1 + M 2 := by
    have := hM0 0; have := hM0 1; have := hM0 2; positivity
  have hδ : 0 < δ := inv_pos.2 hden
  have hφ : ContDiff ℝ ∞ (fun y => δ • (f : E3 → ℝ) y) := hf.const_smul δ
  have hzero : ∀ y : E3, 3 * g < ‖y‖ → δ • (f : E3 → ℝ) y = 0 := by
    intro y hy
    rw [f.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le), smul_zero]
  have hsupp : ∀ p : E3, Function.support (fun y => δ • (f : E3 → ℝ) (y - p))
      ⊆ Metric.closedBall p (3 * g) := by
    intro p y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra h
    exact hy (hzero _ (not_le.1 h))
  refine ⟨δ, hδ, fun y => δ • (f : E3 → ℝ) y, hφ, fun p => ?_, fun p => ?_, fun p k hk x => ?_,
    fun y hy => ?_, hzero⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (3 * g)) (hsupp p)
  · exact closure_minimal (hsupp p) Metric.isClosed_closedBall
  · refine le_of_eq_of_le (congrArg norm (congrFun
      (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := fun y => δ • (f : E3 → ℝ) y) k p) x)) ?_
    have hk' : ContDiffAt ℝ k (f : E3 → ℝ) (x - p) :=
      (hf.of_le (by exact_mod_cast le_top)).contDiffAt
    have e : iteratedFDeriv ℝ k (fun y => δ • (f : E3 → ℝ) y) (x - p)
        = δ • iteratedFDeriv ℝ k (f : E3 → ℝ) (x - p) := iteratedFDeriv_const_smul_apply' hk'
    rw [e, norm_smul, Real.norm_of_nonneg hδ.le]
    have hMk : M k ≤ 1 + M 0 + M 1 + M 2 := by
      have := hM0 0; have := hM0 1; have := hM0 2
      interval_cases k <;> linarith
    calc δ * ‖iteratedFDeriv ℝ k (f : E3 → ℝ) (x - p)‖
        ≤ δ * (1 + M 0 + M 1 + M 2) :=
          mul_le_mul_of_nonneg_left ((hM k _).trans hMk) hδ.le
      _ = 1 := by rw [hδdef]; exact inv_mul_cancel₀ hden.ne'
  · show δ • (f : E3 → ℝ) y = δ
    rw [f.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right]), smul_eq_mul,
      mul_one]

/-- An injective map that translates a ball by `v` has the ball as preimage of the moved ball. -/
lemma mem_ball_translate {m : E3 → E3} (hm : Function.Injective m) {c v : E3} {r : ℝ}
    (h : ∀ z ∈ Metric.ball c r, m z = z + v) (z : E3) :
    m z ∈ Metric.ball (c + v) r ↔ z ∈ Metric.ball c r := by
  constructor
  · intro hz
    have h1 : m z - v ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rwa [show m z - v - c = m z - (c + v) by abel]
    have h2 : m (m z - v) = m z := by rw [h _ h1]; abel
    rwa [hm h2] at h1
  · intro hz
    rw [h z hz, Metric.mem_ball, dist_add_right]
    exact hz

/-- A bijection that moves only points of `U` maps `U` onto `U`. -/
lemma mem_iff_of_motion {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) (z : E3) :
    m z ∈ U ↔ z ∈ U := by
  constructor
  · intro h
    by_contra hz
    rw [hm.off z hz] at h
    exact hz h
  · intro h
    by_contra hz
    have := hm.bij.1 (hm.off (m z) hz)
    rw [this] at hz
    exact hz h

end Results.Wall.IsolatedAux
