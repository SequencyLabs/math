module

public import NextOrder.Dynamics.Flow

/-!
# Global flows from an a priori bound

`IsGlobalFlow.of_isIntegralCurve`: let `E` be finite dimensional, `v` of class `C^1`, and assume an
a priori bound for the solutions of `γ' = χ(γ) v(γ)`, `0 ≤ χ ≤ 1`, on bounded time intervals.  Then
every point lies on exactly one global integral curve, and these curves form a global flow.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A priori bound, uniform for initial points in balls and for all fields `χ v` with `0 ≤ χ ≤
    1`. -/
def APriori (v : E → E) : Prop := ∀ T r : ℝ, ∃ R : ℝ, ∀ (χ : E → ℝ) (γ : ℝ → E),
  (∀ x, χ x ∈ Icc (0 : ℝ) 1) → ‖γ 0‖ ≤ r →
  (∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (χ (γ t) • v (γ t)) (Icc (-T) T) t) →
  ∀ t ∈ Icc (-T) T, ‖γ t‖ ≤ R

theorem exists_solution_Icc [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v)
    (h : APriori v)
    (T : ℝ) (hT : 0 < T) (z : E) :
    ∃ γ : ℝ → E, γ 0 = z ∧ ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (v (γ t)) (Icc (-T) T) t := by
  obtain ⟨R, hR⟩ := h T ‖z‖
  let χ : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let w : E → E := fun x => χ x • v x
  have hw : ContDiff ℝ 1 w := (χ.contDiff (n := 1)).smul hv
  have hwc : HasCompactSupport w := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hwc hw one_ne_zero
  obtain ⟨B, hB⟩ := hwc.exists_bound_of_continuous hw.continuous
  let L : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  let t0 : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => w) t0 z (L * ⟨T, hT.le⟩) 0 L K :=
    { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => (hB x).trans (le_max_left _ _)
      mul_max_le := by simp [t0]; exact le_rfl }
  obtain ⟨γ, hγ0, hγ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ0' : γ 0 = z := hγ0
  refine ⟨γ, hγ0', fun t ht => ?_⟩
  have h1 := hR χ γ (fun x => ⟨χ.nonneg, χ.le_one⟩) (by rw [hγ0']) hγ t ht
  have h2 : χ (γ t) = 1 := χ.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact h1.trans (by change R ≤ |R| + 1; linarith [le_abs_self R]))
  have := hγ t ht
  simp only [w, h2, one_smul] at this
  exact this

/-- uniqueness on a symmetric interval -/
theorem solution_unique {v : E → E} (hv : ContDiff ℝ 1 v) [FiniteDimensional ℝ E] {T : ℝ}
    (hT : 0 < T) {f g : ℝ → E}
    (hf : ∀ t ∈ Icc (-T) T, HasDerivWithinAt f (v (f t)) (Icc (-T) T) t)
    (hg : ∀ t ∈ Icc (-T) T, HasDerivWithinAt g (v (g t)) (Icc (-T) T) t) (h0 : f 0 = g 0) :
    EqOn f g (Icc (-T) T) := by
  have hfc : ContinuousOn f (Icc (-T) T) := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc (-T) T) := fun t ht => (hg t ht).continuousWithinAt
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hfc).isBounded.subset_closedBall 0
  obtain ⟨R', hR'⟩ := (isCompact_Icc.image_of_continuousOn hgc).isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K v (Metric.closedBall 0 (max R R')) := by
    exact hv.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
        (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => v) (s := fun _ => Metric.closedBall 0
      (max R R')) (K := K)
    (t₀ := 0) (fun _ _ => hK) (by constructor <;> linarith) hfc
    (fun t ht => (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => Metric.closedBall_subset_closedBall (le_max_left _ _)
        (hR (mem_image_of_mem f (Ioo_subset_Icc_self ht))))
    hgc (fun t ht => (hg t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => Metric.closedBall_subset_closedBall (le_max_right _ _)
        (hR' (mem_image_of_mem g (Ioo_subset_Icc_self ht)))) h0

theorem integralCurve_unique [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v) {f g : ℝ → E}
    (hf : IsIntegralCurve f (fun _ => v)) (hg : IsIntegralCurve g (fun _ => v)) (h0 : f 0 = g 0) :
        f = g := by
  funext t
  exact solution_unique hv (T := |t| + 1) (by positivity) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt) h0 ⟨by linarith [neg_abs_le t], by
        linarith [le_abs_self t]⟩

theorem exists_integralCurve [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v)
    (h : APriori v) (z : E) :
    ∃ γ : ℝ → E, γ 0 = z ∧ IsIntegralCurve γ (fun _ => v) := by
  choose γ hγ0 hγ using fun n : ℕ => exists_solution_Icc hv h ((n : ℝ) + 1) (by positivity) z
  have heq : ∀ {n m : ℕ}, n ≤ m → EqOn (γ m) (γ n) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    intro n m hnm
    have hsub : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact Icc_subset_Icc (by linarith) (by linarith)
    exact solution_unique hv (by positivity) (fun t ht => (hγ m t (hsub ht)).mono hsub) (hγ n)
      ((hγ0 m).trans (hγ0 n).symm)
  refine ⟨fun t => γ ⌈|t|⌉₊ t, by simpa using hγ0 _, fun t => ?_⟩
  set n := ⌈|t|⌉₊ with hn
  have ht : |t| ≤ n := Nat.le_ceil _
  have ht' : t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨by linarith [neg_abs_le t], by
      linarith [le_abs_self t]⟩
  have h1 : HasDerivAt (γ n) (v (γ n t)) t :=
    (hγ n t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
  -- both `γ ⌈|s|⌉ s` and `γ n s` are values at `s` of solutions defined there
  have hs' : s ∈ Icc (-((⌈|s|⌉₊ : ℝ) + 1)) ((⌈|s|⌉₊ : ℝ) + 1) :=
    ⟨by linarith [neg_abs_le s, Nat.le_ceil |s|], by linarith [le_abs_self s, Nat.le_ceil |s|]⟩
  rcases le_total ⌈|s|⌉₊ n with hle | hle
  · exact (heq hle hs').symm
  · exact heq hle (Ioo_subset_Icc_self hs)

/-- **Global flow.**  Under the a priori bound every choice of global integral curves through the
points of `E` is a global flow; in particular it is jointly continuous. -/
theorem IsGlobalFlow.of_isIntegralCurve [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v)
    (h : APriori v) {Φ : ℝ → E → E} (hz : ∀ z, Φ 0 z = z)
    (hc : ∀ z, IsIntegralCurve (fun t => Φ t z) (fun _ => v)) : IsGlobalFlow v Φ := by
  refine ⟨hz, fun t z => hc z t, fun s t z => ?_, ?_⟩
  · have h1 := (hc z).comp_add t
    have := integralCurve_unique hv h1 (hc (Φ t z)) (by simp [hz])
    exact congrFun this s
  · -- joint continuity: Gronwall
    rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    obtain ⟨R, hR⟩ := h (|t| + 1) (‖z‖ + 1)
    have hR' : ∀ w ∈ Metric.closedBall z 1, ∀ s ∈ Icc (-(|t| + 1)) (|t| + 1), Φ s w ∈
        Metric.closedBall 0 R := by
      intro w hw s hs
      rw [mem_closedBall_zero_iff]
      refine hR (fun _ => 1) (fun s => Φ s w) (fun _ => by simp) ?_ (fun s _ => ?_) s hs
      · rw [hz]
        have := norm_le_norm_add_norm_sub' w z
        have h2 : ‖w - z‖ ≤ 1 := by simpa [dist_eq_norm] using hw
        linarith
      · simpa using (hc w s).hasDerivWithinAt
    obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K v (Metric.closedBall 0 R) :=
      hv.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall
          _ _)
    set T := |t| + 1 with hT
    have hT0 : 0 < T := by positivity
    have est : ∀ w ∈ Metric.closedBall z 1, ∀ s ∈ Icc (-T) T,
        dist (Φ s w) (Φ s z) ≤ dist w z * Real.exp (K * T) := by
      intro w hw s hs
      have hzz : z ∈ Metric.closedBall z 1 := Metric.mem_closedBall_self zero_le_one
      have hcw : ∀ w, Continuous fun s => Φ s w := fun w => (hc w).continuous
      have hexp : ∀ r ∈ Icc 0 T, dist w z * Real.exp (K * (r - 0)) ≤ dist w z * Real.exp (K * T) :=
          by
        intro r hr; gcongr; rw [sub_zero]; exact hr.2
      rcases le_total 0 s with h0 | h0
      · refine (dist_le_of_trajectories_ODE_of_mem (v := fun _ => v)
          (s := fun _ => Metric.closedBall 0 R)
          (a := 0) (b := T) (fun _ _ => hK) (hcw w).continuousOn
              (fun r _ => (hc w r).hasDerivWithinAt)
          (fun r hr => hR' w hw r ⟨by linarith [hr.1], hr.2.le⟩) (hcw z).continuousOn
          (fun r _ => (hc z r).hasDerivWithinAt) (fun r hr => hR' z hzz r
              ⟨by linarith [hr.1], hr.2.le⟩)
          (δ := dist w z) (by simp [hz]) s ⟨h0, hs.2⟩).trans (hexp s ⟨h0, hs.2⟩)
      · have hneg : ∀ w r, HasDerivAt (fun r => Φ (-r) w) (-v (Φ (-r) w)) r :=
          fun w r => by
          simpa [Function.comp_def] using (hc w (-r)).scomp r (hasDerivAt_neg r)
        have := (dist_le_of_trajectories_ODE_of_mem (v := fun _ x => -v x)
            (s := fun _ => Metric.closedBall 0 R)
          (a := 0) (b := T) (K := K) (fun _ _ => by
            simpa [Function.comp_def, Pi.neg_def] using LipschitzWith.id.neg.comp_lipschitzOnWith
                hK) ((hcw w).comp continuous_neg).continuousOn
          (fun r _ => (hneg w r).hasDerivWithinAt)
          (fun r hr => hR' w hw (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
              ((hcw z).comp continuous_neg).continuousOn
          (fun r _ => (hneg z r).hasDerivWithinAt) (fun r hr => hR' z hzz (-r)
              ⟨by linarith [hr.2], by linarith [hr.1]⟩)
          (δ := dist w z) (by simp [hz]) (-s) ⟨by linarith, by linarith [hs.1]⟩)
        simp only [Function.comp, neg_neg] at this
        exact this.trans (hexp (-s) ⟨by linarith, by linarith [hs.1]⟩)
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Filter.Tendsto (fun q : ℝ × E => dist q.2 z * Real.exp (K * T) + dist (Φ q.1 z)
        (Φ t z))
        (𝓝 (t, z)) (𝓝 0) := by
      have h2 : Continuous fun q : ℝ × E => dist q.2 z * Real.exp (K * T) + dist (Φ q.1 z)
          (Φ t z) := by
        have := (hc z).continuous
        exact ((continuous_snd.dist continuous_const).mul continuous_const).add
          ((this.comp continuous_fst).dist continuous_const)
      simpa using h2.tendsto (t, z)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h1
    have h3 : Icc (-T) T ×ˢ Metric.closedBall z 1 ∈ 𝓝 (t, z) := prod_mem_nhds
      (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
          (Metric.closedBall_mem_nhds z one_pos)
    filter_upwards [h3] with q hq
    exact (dist_triangle _ (Φ q.1 z) _).trans (by gcongr; exact est q.2 hq.2 q.1 hq.1)

end NextOrder.Dyn
