module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Stub.D4
public import NextOrder.Stub.D5
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# A finite net for all maximisers (Lemma 4.5, node E6)

`finite_net`: for `ε > 0` there are finitely many smooth trial functions such that every maximiser
of `J_h`, and of the functionals `J_h^κ` with the smoothed Bernoulli function, for all `h > 0`, has
distance at most `ε` in `L²(n₀ dx)` from one of them.  In the whole space and per cell.

*Proof.*  All these functionals are `½(-‖V‖² + G(V))` with `|G(V) - G(V')| ≤ p(V - V')`, where
`p(V) = (2π)^{-d} ∫_𝒵 ω |V̄| dσ` does not depend on `h` or on the kernel (`abs_osc_sub_le`).

* `tendsto_oscNorm`: `p` is completely continuous on `L²(n₀ dx)`.  On the closed orbits that stay in
  a bounded set `V̄` is the orbit mean of the means of `V` over pieces of a fixed length
  (`integral_integral_periodic`), which are completely continuous (`segMean_tendsto`).  The other
  closed orbits contribute little, since closed orbits are bounded and `∫_𝒵 ω² dσ < ∞`.
* `exists_finite_net_of_max`: maximisers that converge weakly converge strongly, and bounded
  sequences have weakly convergent subsequences.  So the maximisers form a totally bounded set.
* `exists_smooth_trial`: smooth trial functions are dense (truncation and convolution, which
  respects the lattice).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

namespace Net

/-! ### Weak compactness -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
theorem exists_weakTo_subseq [TopologicalSpace.SeparableSpace H] {u : ℕ → H} {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) : ∃ (V : H) (φ : ℕ → ℕ), StrictMono φ ∧ WeakTo (u ∘ φ) V := by
  obtain ⟨a, -, φ, hφ, ha⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C
    (x := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))) fun n => by
      simpa [mem_preimage, mem_closedBall_zero_iff] using hC n
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual a), φ, hφ, fun w => ?_⟩
  have h1 := ((WeakDual.continuous_eval (𝕜 := ℝ) continuous_id w).tendsto a).comp ha
  rw [← real_inner_comm, InnerProductSpace.toDual_symm_apply]
  refine h1.congr fun n => ?_
  simp [real_inner_comm]

/-- **A finite net for all maximisers.**  Let `p` be completely continuous.  The maximisers of all
functionals `-‖V‖² + G(V)` with `|G(V) - G(V')| ≤ p(V - V')` have one finite `ε`-net. -/
theorem exists_finite_net_of_max [TopologicalSpace.SeparableSpace H] {p : H → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hpC : ∀ v, p v ≤ C * ‖v‖)
    (hp : ∀ u : ℕ → H, WeakTo u 0 → (∃ C, ∀ n, ‖u n‖ ≤ C) →
      Tendsto (fun n => p (u n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set H, t.Finite ∧ ∀ (G : H → ℝ) (v : H), (∀ V V', |G V - G V'| ≤ p (V - V')) →
      (∀ v', -‖v'‖ ^ 2 + G v' ≤ -‖v‖ ^ 2 + G v) → ∃ w ∈ t, ‖w - v‖ < ε := by
  set M : Set H := {v | ∃ G : H → ℝ, (∀ V V', |G V - G V'| ≤ p (V - V')) ∧
    ∀ v', -‖v'‖ ^ 2 + G v' ≤ -‖v‖ ^ 2 + G v} with hM
  have hbd : ∀ v ∈ M, ‖v‖ ≤ C := by
    rintro v ⟨G, hG, hmax⟩
    have h1 := hmax 0
    have h2 := (le_abs_self _).trans (hG v 0)
    rw [sub_zero] at h2
    have h3 := hpC v
    simp only [norm_zero] at h1
    by_contra h4
    rw [not_le] at h4
    nlinarith [norm_nonneg v]
  suffices h : ∃ t ⊆ M, t.Finite ∧ ∀ v ∈ M, ∃ w ∈ t, ‖w - v‖ < ε by
    obtain ⟨t, -, ht, h⟩ := h
    exact ⟨t, ht, fun G v hG hmax => h v ⟨G, hG, hmax⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu⟩ := seq_of_forall_finite_exists
    (P := fun (v : H) (t : Set H) => t ⊆ M → v ∈ M ∧ ∀ w ∈ t, ε ≤ ‖w - v‖) fun t ht => by
      by_cases h : t ⊆ M
      · obtain ⟨v, hv⟩ := hcon t h ht
        exact ⟨v, fun _ => hv⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  have huM : ∀ n, u n ∈ M := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih => exact (hu n (by rintro _ ⟨k, hk, rfl⟩; exact ih k hk)).1
  have hsep : ∀ m n, m < n → ε ≤ ‖u m - u n‖ := fun m n hmn =>
    (hu n (by rintro _ ⟨k, -, rfl⟩; exact huM k)).2 _ ⟨m, hmn, rfl⟩
  obtain ⟨V, φ, hφ, hw⟩ := exists_weakTo_subseq fun n => hbd _ (huM n)
  choose G hG hmax using huM
  have h1 := tendsto_of_weakTo_of_max (fun n => G (φ n)) p (fun n => hG (φ n)) hp (u ∘ φ) V hw
    ⟨C, fun n => hbd _ ⟨G (φ n), hG _, hmax _⟩⟩ (fun _ => 0) tendsto_const_nhds
    fun n => by simpa using hmax (φ n) V
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h1.cauchySeq ε hε
  have h2 := hN (N + 1) N.le_succ
  rw [dist_comm, dist_eq_norm] at h2
  exact absurd (hsep _ _ (hφ N.lt_succ_self)) (not_le.2 h2)

end Hilbert

variable {d : ℕ} {W : Pos d → ℝ} {g : Geom} {V V' : Pos d → ℝ}

/-! ### Exhaustion by sets that are bounded, or bounded in the cell -/

/-- The closed ball of radius `r` in the whole space, and everything in the periodic case. -/
noncomputable def dom : Geom → ℝ → Set (Pos d)
  | .whole, r => Metric.closedBall 0 r
  | .periodic _, _ => univ

theorem isClosed_dom (g : Geom) (r : ℝ) : IsClosed (dom g r : Set (Pos d)) := by
  cases g
  exacts [Metric.isClosed_closedBall, isClosed_univ]

theorem mem_dom_of_norm_le (g : Geom) {x : Pos d} {r : ℝ} (h : ‖x‖ ≤ r) : x ∈ dom g r := by
  cases g
  exacts [mem_closedBall_zero_iff.2 h, trivial]

theorem dom_mono (g : Geom) {r s : ℝ} (h : r ≤ s) : (dom g r : Set (Pos d)) ⊆ dom g s := by
  cases g
  exacts [Metric.closedBall_subset_closedBall h, subset_rfl]

theorem invariant_dom (g : Geom) (r : ℝ) : g.Invariant fun x : Pos d => x ∈ dom g r := by
  cases g
  exacts [trivial, fun _ _ => rfl]

theorem sub_notMem_dom {x t : Pos d} {r : ℝ} (hx : x ∉ dom g (r + 1)) (ht : ‖t‖ ≤ 1) :
    x - t ∉ dom g r := by
  cases g with
  | whole =>
    simp only [dom, mem_closedBall_zero_iff, not_le] at hx ⊢
    linarith [norm_sub_norm_le x t]
  | periodic Λ => exact absurd trivial hx

/-- The set is bounded in the cell. -/
theorem exists_compact_dom (g : Geom) (r : ℝ) : ∃ K : Set (Pos d), IsCompact K ∧
    ∀ x ∈ dom g r, x ∈ g.cell d → x ∈ K := by
  cases g with
  | whole => exact ⟨_, isCompact_closedBall (0 : Pos d) r, fun x hx _ => hx⟩
  | periodic Λ =>
    refine ⟨_, isCompact_closedBall (0 : Pos d) √(∑ _i : Fin d, Λ ^ 2), fun x _ hx => ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (hx i).1 (hx i).2.le 2

theorem continuous_levelDensity (hW : IsPotential W) : Continuous (levelDensity W) :=
  continuous_const.mul (hW.continuous.rpow_const fun x => Or.inl (hW.pos x).ne')

theorem trialMeas_lt_top (hW : IsPotential W) (g : Geom) {K : Set (Pos d)} (hK : IsCompact K) :
    trialMeas g W K < ⊤ := by
  rw [trialMeas, withDensity_apply _ hK.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono subset_rfl
    Measure.restrict_le_self) le_rfl) ?_
  exact ((continuous_levelDensity hW).continuousOn.integrableOn_compact hK).lintegral_lt_top

theorem ae_mem_cell_trialMeas (hd : 0 < d) (hW : IsPotential W) (g : Geom) :
    ∀ᵐ x ∂trialMeas g W, x ∈ g.cell d :=
  (ae_trialMeas_iff hd hW).2 (ae_restrict_mem (measurableSet_cell g))

/-- Bounded functions that vanish outside of `dom g r` are trial functions, if periodic. -/
theorem exists_dominating (hd : 0 < d) (hW : IsPotential W) (g : Geom) (r M : ℝ) :
    ∃ B : Pos d → ℝ, MemLp B 2 (trialMeas g W) ∧ ∀ F : Pos d → ℝ, (∀ x, |F x| ≤ M) →
      (∀ x ∉ dom g r, F x = 0) → ∀ᵐ x ∂trialMeas g W, ‖F x‖ ≤ B x := by
  obtain ⟨K, hK, h⟩ := exists_compact_dom (d := d) g r
  refine ⟨K.indicator fun _ => M, memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet M
    (Or.inr (trialMeas_lt_top hW g hK).ne), fun F hF h0 => ?_⟩
  filter_upwards [ae_mem_cell_trialMeas hd hW g] with x hx
  by_cases hxr : x ∈ dom g r
  · rw [indicator_of_mem (h x hxr hx)]; exact hF x
  · rw [h0 x hxr, norm_zero]
    exact indicator_nonneg (fun y _ => (abs_nonneg _).trans (hF y)) _

/-! ### Smooth trial functions are dense -/

open scoped Convolution in
/-- Mollification: a bounded trial function is a limit of smooth ones. -/
theorem exists_smooth_of_bounded (hd : 0 < d) (hS : Setting g W) {U : Pos d → ℝ}
    (hU : Measurable U) {M r : ℝ} (hM : ∀ x, |U x| ≤ M) (hi : g.Invariant U)
    (h0 : ∀ x ∉ dom g r, U x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ V', IsTrial g W V' ∧ ContDiff ℝ ∞ V' ∧ quadTerm g W (V' - U) < ε := by
  let φ : ℕ → ContDiffBump (0 : Pos d) := fun n =>
    ⟨1 / (n + 1) / 2, 1 / (n + 1), by positivity, half_lt_self (by positivity)⟩
  have hout : ∀ n, (φ n).rOut = 1 / ((n : ℝ) + 1) := fun n => rfl
  have hloc : LocallyIntegrable U volume := by
    refine (locallyIntegrable_const M).mono hU.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hM x).trans (le_abs_self M)
  let T : ℕ → Pos d → ℝ := fun n =>
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U
  have hT : ∀ n x, T n x = ∫ t, (φ n).normed volume t * U (x - t) := fun n x => rfl
  have hTs : ∀ n, ContDiff ℝ ∞ (T n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hloc
  have hTi : ∀ n, g.Invariant (T n) := fun n => by
    cases g with
    | whole => trivial
    | periodic Λ =>
      intro k x
      rw [hT, hT]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [add_sub_right_comm, hi k (x - t)]
  have hTM : ∀ n x, |T n x| ≤ M := fun n x => by
    rw [hT, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((φ n).integrable_normed.mul_const M)
      (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((φ n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hM _) ((φ n).nonneg_normed t)
    · rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hT0 : ∀ n, ∀ x ∉ dom g (r + 1), T n x = 0 := fun n x hx => by
    rw [hT]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Function.support ((φ n).normed volume)
    · rw [(φ n).support_normed_eq, mem_ball_zero_iff, hout] at ht
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [h0 _ (sub_notMem_dom hx (ht.le.trans h1)), mul_zero, Pi.zero_apply]
    · simp only [Function.notMem_support.1 ht, zero_mul, Pi.zero_apply]
  have hlim : ∀ᵐ x, Tendsto (fun n => T n x) atTop (𝓝 (U x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_
      (Eventually.of_forall fun n => ?_) hloc
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1) / 2)
      linarith
  obtain ⟨B, hB, hB'⟩ := exists_dominating hd hS.pot g (r + 1) M
  have hTt : ∀ n, IsTrial g W (T n) := fun n =>
    ⟨hTi n, hB.mono' (hTs n).continuous.aestronglyMeasurable (hB' _ (hTM n) (hT0 n))⟩
  have h1 : Tendsto (fun n => ∫ x, (T n x - U x) ^ 2 ∂trialMeas g W) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ∫ x, (T n x - U x) ^ 2 ∂trialMeas g W) atTop
        (𝓝 (∫ _x, 0 ∂trialMeas g W)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 4 * B x ^ 2)
        (fun n => (((hTs n).continuous.measurable.sub hU).pow_const 2).aestronglyMeasurable)
        ((integrable_sq hB).const_mul 4) (fun n => ?_) ?_
      · filter_upwards [hB' _ (hTM n) (hT0 n),
          hB' _ hM fun x hx => h0 x fun h => hx (dom_mono g (by linarith) h)] with x h3 h4
        rw [Real.norm_eq_abs] at h3 h4 ⊢
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h5 := (abs_sub (T n x) (U x)).trans (add_le_add h3 h4)
        calc |T n x - U x| ^ 2 ≤ (B x + B x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
          _ = 4 * B x ^ 2 := by ring
      · refine (ae_trialMeas_iff hd hS.pot).2 (ae_restrict_of_ae ?_)
        filter_upwards [hlim] with x hx
        simpa using (hx.sub_const (U x)).pow 2
    simpa using h2
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact ⟨T n, hTt n, hTs n, by rw [quadTerm_eq hd hS.pot]; exact hn⟩

/-- **Smooth trial functions are dense** in `L²(n₀ dx)`, in the whole space and per cell. -/
theorem exists_smooth_trial (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) {ε : ℝ}
    (hε : 0 < ε) : ∃ V', IsTrial g W V' ∧ ContDiff ℝ ∞ V' ∧ quadTerm g W (V' - V) < ε := by
  obtain ⟨V₀, hm, hV₀, he⟩ := exists_measurable_rep hd hS hV
  let U : ℕ → Pos d → ℝ := fun n => (dom g n).indicator fun x => max (-n) (min (V₀ x) n)
  have hUm : ∀ n, Measurable (U n) := fun n =>
    (measurable_const.max (hm.min measurable_const)).indicator (isClosed_dom g _).measurableSet
  have hUn : ∀ n x, |U n x| ≤ n := fun n x => by
    by_cases hx : x ∈ dom g n
    · simp only [U, indicator_of_mem hx]
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (min_le_right _ _)⟩
    · simp [U, indicator_of_notMem hx]
  have hUV : ∀ n x, |U n x| ≤ |V₀ x| := fun n x => by
    have hn := Nat.cast_nonneg (α := ℝ) n
    by_cases hx : x ∈ dom g n
    · simp only [U, indicator_of_mem hx]
      refine abs_le.2 ⟨?_, ?_⟩
      · rcases le_total (V₀ x) n with h | h
        · rw [min_eq_left h]; exact (neg_abs_le _).trans (le_max_right _ _)
        · rw [min_eq_right h]
          exact (neg_nonpos.2 (abs_nonneg _)).trans (hn.trans (le_max_right _ _))
      · exact max_le (by linarith [abs_nonneg (V₀ x)]) ((min_le_left _ _).trans (le_abs_self _))
    · simp [U, indicator_of_notMem hx]
  have hUi : ∀ n, g.Invariant (U n) := fun n => by
    have h1 := hV₀.invariant
    cases g with
    | whole => trivial
    | periodic Λ =>
      intro k x
      simp only [U, dom, indicator_univ]
      rw [h1 k x]
  have hlim : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (V₀ x)) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ |V₀ x|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : max ‖x‖ |V₀ x| ≤ n := hN.trans (Nat.cast_le.2 hn)
    have h1 := abs_le.1 ((le_max_right _ _).trans hn')
    simp only [U, indicator_of_mem (mem_dom_of_norm_le g ((le_max_left _ _).trans hn'))]
    rw [min_eq_left h1.2, max_eq_right h1.1]
  have hB : MemLp V₀ 2 (trialMeas g W) := hV₀.memLp
  have h1 : Tendsto (fun n => ∫ x, (U n x - V₀ x) ^ 2 ∂trialMeas g W) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ∫ x, (U n x - V₀ x) ^ 2 ∂trialMeas g W) atTop
        (𝓝 (∫ _x, 0 ∂trialMeas g W)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 4 * V₀ x ^ 2)
        (fun n => (((hUm n).sub hm).pow_const 2).aestronglyMeasurable)
        ((integrable_sq hB).const_mul 4) (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (V₀ x)]
        have h5 := (abs_sub (U n x) (V₀ x)).trans (add_le_add (hUV n x) le_rfl)
        calc |U n x - V₀ x| ^ 2 ≤ (|V₀ x| + |V₀ x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
          _ = 4 * |V₀ x| ^ 2 := by ring
      · simpa using ((hlim x).sub_const (V₀ x)).pow 2
    simpa using h2
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  have hUt : IsTrial g W (U n) :=
    ⟨hUi n, hB.mono (hUm n).aestronglyMeasurable (Eventually.of_forall fun x => hUV n x)⟩
  obtain ⟨V', h2, h3, h4⟩ := exists_smooth_of_bounded hd hS (hUm n) (hUn n) (hUi n)
    (fun x hx => indicator_of_notMem hx _) (show 0 < ε / 4 by positivity)
  refine ⟨V', h2, h3, ?_⟩
  rw [quadTerm_eq hd hS.pot] at h4 ⊢
  have m1 : MemLp (V' - U n) 2 (trialMeas g W) := (h2.sub hUt).memLp
  have m2 : MemLp (U n - V₀) 2 (trialMeas g W) := (hUt.sub hV₀).memLp
  have m3 : MemLp (V' - V) 2 (trialMeas g W) := (h2.sub hV).memLp
  have h5 : ∫ x, (V' - V) x ^ 2 ∂trialMeas g W ≤
      2 * ∫ x, (V' - U n) x ^ 2 ∂trialMeas g W + 2 * ∫ x, (U n - V₀) x ^ 2 ∂trialMeas g W := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_sq m1).const_mul 2) ((integrable_sq m2).const_mul 2)]
    refine integral_mono_ae (integrable_sq m3) (((integrable_sq m1).const_mul 2).add
      ((integrable_sq m2).const_mul 2)) ?_
    filter_upwards [(ae_trialMeas_iff hd hS.pot).2 (ae_restrict_of_ae he)] with x hx
    simp only [Pi.sub_apply, ← hx]
    nlinarith [sq_nonneg (V' x - U n x - (U n x - V₀ x))]
  have h6 : ∫ x, (U n - V₀) x ^ 2 ∂trialMeas g W < ε / 4 := hn
  linarith

/-! ### `L²(K)` and `L²(n₀ dx)` -/

/-- On a compact set the norm of `L²(dx)` is bounded by the one of `L²(n₀ dx)`: one cell. -/
theorem exists_lintegral_le_trialMeas (hd : 0 < d) (hW : IsPotential W) (g : Geom)
    {K : Set (Pos d)} (hK : IsCompact K) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Pos d → ℝ≥0∞, Measurable F →
      ∫⁻ x in K ∩ g.cell d, F x ≤ C * ∫⁻ x, F x ∂trialMeas g W := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ENNReal.zero_ne_top, fun F _ => by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := hK.exists_isMinOn hne (continuous_levelDensity hW).continuousOn
  have h0 := levelDensity_pos hd hW x₀
  have hm := (measurable_levelDensity hW).ennreal_ofReal
  refine ⟨ENNReal.ofReal (levelDensity W x₀)⁻¹, ENNReal.ofReal_ne_top, fun F hF => ?_⟩
  rw [trialMeas, lintegral_withDensity_eq_lintegral_mul _ hm hF,
    ← lintegral_const_mul _ (hm.mul hF), ← Measure.restrict_restrict hK.measurableSet]
  refine (setLIntegral_mono' hK.measurableSet fun x hx => ?_).trans (setLIntegral_le_lintegral K _)
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 h0.le)]
  refine le_mul_of_one_le_left' ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← inv_mul_cancel₀ h0.ne']
  exact mul_le_mul_of_nonneg_left (hx₀ hx) (inv_nonneg.2 h0.le)

/-- A compact set is covered by finitely many translates of the cell. -/
theorem exists_lintegral_le_cell {Λ : ℝ} (hΛ : 0 < Λ) {K : Set (Pos d)} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ F : Pos d → ℝ≥0∞, Measurable F → Geom.Invariant F (.periodic Λ) →
      ∫⁻ x in K, F x ≤ N * ∫⁻ x in Geom.cell d (.periodic Λ), F x := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set m : ℤ := ⌈R / Λ⌉ with hm
  set T : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-m) m with hT
  set S : T → Set (Pos d) := fun k => (fun x => x + latticeVec Λ k.1) ⁻¹'
    Geom.cell d (.periodic Λ) with hSdef
  have hcov : K ⊆ ⋃ k, S k := fun x hx => by
    have h1 : ∀ i, |x i / Λ| ≤ m := fun i => by
      rw [abs_div, abs_of_pos hΛ]
      refine le_trans ?_ (Int.le_ceil _)
      gcongr
      exact (PiLp.norm_apply_le x i).trans (hR x hx)
    refine mem_iUnion.2 ⟨⟨fun i => -⌊x i / Λ⌋, ?_⟩, (translate_mem_cell_iff hΛ x _).2 fun _ => rfl⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h2 := abs_le.1 (h1 i)
    have h3 : -m ≤ ⌊x i / Λ⌋ := Int.le_floor.2 (by push_cast; exact h2.1)
    have h4 : ⌊x i / Λ⌋ ≤ m := by exact_mod_cast (Int.floor_le _).trans h2.2
    omega
  refine ⟨T.card, fun F hF hi => ?_⟩
  have h1 : ∀ k : T, ∫⁻ x in S k, F x = ∫⁻ x in Geom.cell d (.periodic Λ), F x := fun k => by
    rw [← (measurePreserving_add_right volume (latticeVec Λ k.1)).setLIntegral_comp_preimage
      (measurableSet_cell _) hF]
    exact lintegral_congr fun x => (hi k.1 x).symm
  calc ∫⁻ x in K, F x ≤ ∫⁻ x in ⋃ k, S k, F x := lintegral_mono_set hcov
    _ ≤ ∑' k, ∫⁻ x in S k, F x := lintegral_iUnion_le _ _
    _ = _ := by simp only [h1, tsum_fintype, Finset.sum_const, nsmul_eq_mul]; simp

/-- On a compact set the norm of `L²(dx)` is bounded by the one of `L²(n₀ dx)`, for periodic
functions. -/
theorem exists_lintegral_compact_le (hd : 0 < d) (hS : Setting g W) {K : Set (Pos d)}
    (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Pos d → ℝ≥0∞, Measurable F → g.Invariant F →
      ∫⁻ x in K, F x ≤ ENNReal.ofReal C * ∫⁻ x, F x ∂trialMeas g W := by
  suffices h : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Pos d → ℝ≥0∞, Measurable F → g.Invariant F →
      ∫⁻ x in K, F x ≤ C * ∫⁻ x, F x ∂trialMeas g W by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C.toReal, ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal hC]⟩
  cases g with
  | whole =>
    obtain ⟨C, hC, h⟩ := exists_lintegral_le_trialMeas hd hS.pot .whole hK
    exact ⟨C, hC, fun F hF _ => by simpa [Geom.cell] using h F hF⟩
  | periodic Λ =>
    obtain ⟨N, hN⟩ := exists_lintegral_le_cell (hS.latt Λ rfl) hK
    obtain ⟨K₀, hK₀, h0⟩ := exists_compact_dom (d := d) (.periodic Λ) 0
    obtain ⟨C, hC, h⟩ := exists_lintegral_le_trialMeas hd hS.pot (.periodic Λ) hK₀
    refine ⟨N * C, ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hC, fun F hF hi => ?_⟩
    have e : K₀ ∩ Geom.cell d (.periodic Λ) = Geom.cell d (.periodic Λ) :=
      inter_eq_right.2 fun x hx => h0 x trivial hx
    have h1 := h F hF
    rw [e] at h1
    rw [mul_assoc]
    exact (hN F hF hi).trans (by gcongr)

/-! ### The orbit mean is a mean of means over short pieces -/

/-- For a periodic function the mean over a period does not change if the function is replaced by
its means over intervals of the length `s`. -/
theorem integral_integral_periodic {f : ℝ → ℝ} {τ : ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hp : Function.Periodic f τ) (s : ℝ) :
    ∫ t in (0 : ℝ)..τ, ∫ r in (0 : ℝ)..s, f (r + t) = s * ∫ t in (0 : ℝ)..τ, f t := by
  set F : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, f r with hF
  have hc : Continuous F := intervalIntegral.continuous_primitive hf 0
  have h1 : ∀ t, ∫ r in (0 : ℝ)..s, f (r + t) = F (s + t) - F t := fun t => by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    exact (intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)).symm
  have h2 : ∀ x, F (x + τ) - F x = F τ := fun x => by
    have h3 := hp.intervalIntegral_add_eq x 0
    rw [zero_add] at h3
    simp only [hF]
    rw [intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _), h3]
  have hi : ∀ a b, IntervalIntegrable F volume a b := fun a b => hc.intervalIntegrable a b
  have h4 : ∫ x in (0 : ℝ)..s, F (x + τ) = ∫ x in τ..s + τ, F x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
  have hi1 : IntervalIntegrable (fun t => F (s + t)) volume 0 τ :=
    (hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => F (t + τ)) volume 0 s :=
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  simp only [h1]
  rw [intervalIntegral.integral_sub hi1 (hi _ _), intervalIntegral.integral_comp_add_left F s,
    add_zero, intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    intervalIntegral.integral_symm 0 s, intervalIntegral.integral_symm τ (s + τ), ← h4,
    sub_neg_eq_add, neg_add_eq_sub, ← intervalIntegral.integral_sub hi2 (hi _ _)]
  simp only [h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rfl

/-- `V̄` is the mean over the orbit of the means of `V` over pieces of the length `s`. -/
theorem orbitMean_eq_mean_orbInt (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W)
    (hi : IntegrableOn (fun t => V (flow W t z).1) (Ioc 0 (period W z))) {s : ℝ} (hs : 0 < s) :
    orbitMean W V z = (period W z)⁻¹ *
      ∫ t in (0 : ℝ)..period W z, s⁻¹ * orbInt W V (flow W t z) s := by
  have hτ := (period_spec hW hz).1
  have hp : Function.Periodic (fun t => V (flow W t z).1) (period W z) := fun t => by
    simp only [hW.isGlobalFlow.add, (period_spec hW hz).2]
  have h1 := integral_integral_periodic (fun a b => hp.intervalIntegrable₀ hτ.ne'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).2 hi) a b) hp s
  have h2 : ∀ t, orbInt W V (flow W t z) s =
      ∫ r in (0 : ℝ)..s, V (flow W (r + t) z).1 := fun t => by
    simp only [orbInt, ← hW.isGlobalFlow.add]
  simp only [h2, intervalIntegral.integral_const_mul]
  rw [h1, inv_mul_cancel_left₀ hs.ne', orbitMean]

theorem measurable_orbInt (hW : IsPotential W) (hV : Measurable V) (s : ℝ) :
    Measurable fun z => orbInt W V z s := by
  have h1 : StronglyMeasurable fun q : Phase d × ℝ => V (flow W q.2 q.1).1 :=
    (hV.comp (measurable_fst.comp
      (hW.isGlobalFlow.cont.measurable.comp measurable_swap))).stronglyMeasurable
  have h2 : ∀ a b : ℝ, Measurable fun z => ∫ t in Ioc a b, V (flow W t z).1 := fun a b =>
    (h1.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable
  exact (h2 0 s).sub (h2 s 0)

/-- `V̄` on closed orbits over a set `K` of positions is bounded by means over short pieces of the
orbits. -/
theorem lintegral_orbitMean_sq_le_orbInt (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V)
    (hVm : Measurable V) {A : Set (Phase d)} (hA : MeasurableSet A) (hAZ : A ⊆ closedPts W)
    (hAf : ∀ t z, flow W t z ∈ A ↔ z ∈ A)
    (hAi : ∀ p : Pos d, g.Invariant fun x => ((x, p) : Phase d) ∈ A) {K : Set (Pos d)}
    (hAK : ∀ z ∈ A, z.1 ∈ g.cell d → z.1 ∈ K) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z in A, ENNReal.ofReal (orbitMean W V z ^ 2) ∂liouville g W ≤
      ENNReal.ofReal (s⁻¹ ^ 2) *
        ∫⁻ z in {z | z.1 ∈ K}, ENNReal.ofReal (orbInt W V z s ^ 2) ∂liouvilleOn W univ := by
  have hW := hS.pot
  have hm := measurable_orbInt hW hVm s
  have hG : Measurable fun z => ENNReal.ofReal ((s⁻¹ * orbInt W V z s) ^ 2) :=
    ((hm.const_mul _).pow_const 2).ennreal_ofReal
  calc ∫⁻ z in A, ENNReal.ofReal (orbitMean W V z ^ 2) ∂liouville g W
      ≤ ∫⁻ z in A, (ENNReal.ofReal (period W z))⁻¹ * (∫⁻ t in Ioc 0 (period W z),
          ENNReal.ofReal ((s⁻¹ * orbInt W V (flow W t z) s) ^ 2)) ∂liouville g W := by
        refine lintegral_mono_ae ((ae_restrict_iff' hA).2 ?_)
        filter_upwards [ae_memLp_orbit hd hS hV] with z hz hzA
        rw [orbitMean_eq_mean_orbInt hW (hAZ hzA) ((hz (hAZ hzA)).integrable (by norm_num)) hs]
        exact ofReal_mean_sq_le (period_spec hW (hAZ hzA)).1
          ((hm.comp (continuous_flow_left hW z).measurable).const_mul _).aestronglyMeasurable
    _ = ∫⁻ z in A, ENNReal.ofReal ((s⁻¹ * orbInt W V z s) ^ 2) ∂liouville g W := by
        refine lintegral_closed_orbitMean hd hW hS.latt hS.inv hA hAZ hAf hAi hG fun p => ?_
        have h1 := hS.inv
        have h2 := hV.invariant
        cases g with
        | whole => trivial
        | periodic Λ =>
          intro k x
          have h3 : ∀ t, (flow W t (x + latticeVec Λ k, p)).1 =
              (flow W t (x, p)).1 + latticeVec Λ k := fun t =>
            congrArg Prod.fst (flow_translate hW (h1 k) t (x, p))
          simp only [orbInt, h3]
          simp only [h2 k _]
    _ ≤ ∫⁻ z in {z | z.1 ∈ K}, ENNReal.ofReal ((s⁻¹ * orbInt W V z s) ^ 2)
          ∂liouvilleOn W univ := by
        rw [liouville, liouvilleOn_eq_restrict hW.continuous.measurable (measurableSet_cell g),
          Measure.restrict_restrict hA]
        exact lintegral_mono_set fun z hz => hAK z hz.1 hz.2
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

/-! ### Classes and functions -/

/-- The Hilbert space `L²(n₀ dx)` over `ℝ^d` or over the cell. -/
noncomputable abbrev TrialSpace (g : Geom) (W : Pos d → ℝ) := Lp ℝ 2 (trialMeas g W)

/-- The periodic Borel function that represents a class. -/
noncomputable def rep (v : TrialSpace g W) : Pos d → ℝ := fun x => v (red g x)

theorem measurable_rep (v : TrialSpace g W) : Measurable (rep v) :=
  (Lp.stronglyMeasurable v).measurable.comp (measurable_red g)

theorem isTrial_rep (hd : 0 < d) (hS : Setting g W) (v : TrialSpace g W) : IsTrial g W (rep v) :=
  (isTrial_red hd hS (Lp.memLp v)).1

theorem rep_ae_eq (hd : 0 < d) (hS : Setting g W) (v : TrialSpace g W) :
    rep v =ᵐ[trialMeas g W] v :=
  (ae_trialMeas_iff hd hS.pot).2 (isTrial_red hd hS (Lp.memLp v)).2

/-- `∫ n₀ U² dx` is the square of the norm of the class of `U`. -/
theorem quadTerm_eq_norm_sq (hd : 0 < d) (hS : Setting g W) {v : TrialSpace g W} {U : Pos d → ℝ}
    (hU : U =ᵐ[trialMeas g W] v) : quadTerm g W U = ‖v‖ ^ 2 := by
  rw [quadTerm_eq hd hS.pot, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Trial functions with the same class are equal almost everywhere in `ℝ^d`. -/
theorem ae_eq_of_ae_trialMeas (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V)
    (hV' : IsTrial g W V') (he : V =ᵐ[trialMeas g W] V') : V =ᵐ[volume] V' :=
  ae_eq_of_ae_cell hS hV hV' ((ae_trialMeas_iff hd hS.pot).1 he)

theorem rep_add_ae (hd : 0 < d) (hS : Setting g W) (v w : TrialSpace g W) :
    rep (v + w) =ᵐ[volume] fun x => rep v x + rep w x := by
  have h1 := isTrial_lin (isTrial_rep hd hS v) (isTrial_rep hd hS w) 1 1
  simp only [one_mul] at h1
  refine ae_eq_of_ae_trialMeas hd hS (isTrial_rep hd hS _) h1 ?_
  filter_upwards [rep_ae_eq hd hS v, rep_ae_eq hd hS w, rep_ae_eq hd hS (v + w),
    Lp.coeFn_add v w] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, Pi.add_apply]

theorem rep_smul_ae (hd : 0 < d) (hS : Setting g W) (a : ℝ) (v : TrialSpace g W) :
    rep (a • v) =ᵐ[volume] fun x => a * rep v x := by
  have h1 := isTrial_lin (isTrial_rep hd hS v) (isTrial_rep hd hS v) a 0
  simp only [zero_mul, add_zero] at h1
  refine ae_eq_of_ae_trialMeas hd hS (isTrial_rep hd hS _) h1 ?_
  filter_upwards [rep_ae_eq hd hS v, rep_ae_eq hd hS (a • v), Lp.coeFn_smul a v] with x h1 h2 h3
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul]

theorem rep_sub_ae (hd : 0 < d) (hS : Setting g W) (v w : TrialSpace g W) :
    rep (v - w) =ᵐ[volume] rep v - rep w := by
  refine ae_eq_of_ae_trialMeas hd hS (isTrial_rep hd hS _)
    ((isTrial_rep hd hS v).sub (isTrial_rep hd hS w)) ?_
  filter_upwards [rep_ae_eq hd hS v, rep_ae_eq hd hS w, rep_ae_eq hd hS (v - w),
    Lp.coeFn_sub v w] with x h1 h2 h3 h4
  rw [Pi.sub_apply, h1, h2, h3, h4, Pi.sub_apply]

/-- The restriction to a compact set is bounded from `L²(n₀ dx)` to `L²(K)`. -/
theorem exists_lintegral_rep_le (hd : 0 < d) (hS : Setting g W) {K : Set (Pos d)}
    (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : TrialSpace g W,
      ∫⁻ x in K, ENNReal.ofReal (rep v x ^ 2) ≤ ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_compact_le hd hS hK
  refine ⟨C, hC, fun v => (h _ ((measurable_rep v).pow_const 2).ennreal_ofReal ?_).trans_eq ?_⟩
  · have h1 := (isTrial_rep hd hS v).invariant
    cases g with
    | whole => trivial
    | periodic Λ => intro k x; simp only [h1 k x]
  · have h1 : MemLp (rep v) 2 (trialMeas g W) := (isTrial_rep hd hS v).memLp
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq h1)
      (Eventually.of_forall fun _ => sq_nonneg _), ← quadTerm_eq hd hS.pot,
      quadTerm_eq_norm_sq hd hS (rep_ae_eq hd hS v), ENNReal.ofReal_mul hC]

theorem memLp_rep_compact (hd : 0 < d) (hS : Setting g W) {K : Set (Pos d)}
    (hK : IsCompact K) (v : TrialSpace g W) : MemLp (rep v) 2 (volume.restrict K) := by
  obtain ⟨C, -, h⟩ := exists_lintegral_rep_le hd hS hK
  have hm := (measurable_rep v).aestronglyMeasurable (μ := volume.restrict K)
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _)]
  exact (h v).trans_lt ENNReal.ofReal_lt_top

/-- Weak convergence in `L²(n₀ dx)` implies weak convergence in `L²(K)` for compact `K`. -/
theorem tendsto_integral_rep (hd : 0 < d) (hS : Setting g W) {K : Set (Pos d)} (hK : IsCompact K)
    {u : ℕ → TrialSpace g W} (hu : WeakTo u 0) {G : Pos d → ℝ}
    (hG : MemLp G 2 (volume.restrict K)) :
    Tendsto (fun n => ∫ x in K, G x * rep (u n) x) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_rep_le hd hS hK
  have hi : ∀ v : TrialSpace g W, Integrable (fun x => G x * rep v x) (volume.restrict K) :=
    fun v => hG.integrable_mul (memLp_rep_compact hd hS hK v)
  let ℓ : TrialSpace g W →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ x in K, G x * rep v x
      map_add' := fun v w => by
        rw [← integral_add (hi v) (hi w)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (rep_add_ae hd hS v w)] with x hx
        rw [hx, mul_add]
      map_smul' := fun a v => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (rep_smul_ae hd hS a v)] with x hx
        rw [hx, mul_left_comm] }
  have hb : ∀ v, ‖ℓ v‖ ≤ (√(∫ x in K, G x ^ 2) * √C) * ‖v‖ := fun v => by
    have h1 := memLp_rep_compact hd hS hK v
    refine (abs_integral_mul_le hG h1).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hC]
    refine Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq h1)
      (Eventually.of_forall fun _ => sq_nonneg _)]
    simpa using h v
  have h2 := hu ((InnerProductSpace.toDual ℝ _).symm (ℓ.mkContinuous _ hb))
  simp only [InnerProductSpace.toDual_symm_apply, inner_zero_right] at h2
  exact h2

/-! ### Complete continuity -/

/-- `p(v) = (2π)^{-d} ∫_𝒵 ω |V̄| dσ`, `V = rep v`. -/
noncomputable def oscNorm (v : TrialSpace g W) : ℝ :=
  cPi d * ∫ z, frequency W z * |orbitMean W (rep v) z| ∂orbMeas g W

theorem isClosed_orbit_dom (hW : IsPotential W) (g : Geom) (r : ℝ) :
    IsClosed {z : Phase d | ∀ t : ℝ, (flow W t z).1 ∈ dom g r} := by
  have e : {z : Phase d | ∀ t : ℝ, (flow W t z).1 ∈ dom g r} =
      ⋂ t : ℝ, (fun z => (flow W t z).1) ⁻¹' dom g r := by ext z; simp
  rw [e]
  exact isClosed_iInter fun t =>
    (isClosed_dom g r).preimage (continuous_fst.comp (continuous_flow hW t))

/-- A closed orbit is bounded. -/
theorem exists_mem_closedPtsIn_dom (hW : IsPotential W) (g : Geom) {z : Phase d}
    (hz : z ∈ closedPts W) : ∃ n : ℕ, z ∈ closedPtsIn W (dom g n) := by
  have hp : Function.Periodic (fun t => (flow W t z).1) (period W z) := fun t => by
    simp only [hW.isGlobalFlow.add, (period_spec hW hz).2]
  obtain ⟨R, hR⟩ := (hp.isBounded_of_continuous (period_spec hW hz).1.ne'
    (continuous_fst.comp (continuous_flow_left hW z))).exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, hz, fun t => mem_dom_of_norm_le g ((hR _ ⟨t, rfl⟩).trans hn)⟩

theorem invariant_closedPtsIn_dom (hS : Setting g W) (r : ℝ) (p : Pos d) :
    g.Invariant fun x => ((x, p) : Phase d) ∈ closedPtsIn W (dom g r) := by
  have h1 := hS.inv
  cases g with
  | whole => trivial
  | periodic Λ =>
    intro k x
    exact propext (and_congr (closedPts_translate hS.pot (h1 k) (x, p))
      ⟨fun _ _ => trivial, fun _ _ => trivial⟩)

theorem flow_mem_closedPtsIn (hW : IsPotential W) (D : Set (Pos d)) (s : ℝ) (z : Phase d) :
    flow W s z ∈ closedPtsIn W D ↔ z ∈ closedPtsIn W D := by
  refine and_congr (flow_mem_closedPts hW s z) ?_
  simp only [← hW.isGlobalFlow.add]
  exact ⟨fun h t => by simpa using h (t - s), fun h t => h (t + s)⟩

/-- On the closed orbits that stay in a bounded set `V ↦ V̄` is completely continuous. -/
theorem tendsto_lintegral_orbitMean (hd : 0 < d) (hS : Setting g W) {u : ℕ → TrialSpace g W}
    (hu : WeakTo u 0) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (r : ℝ) :
    Tendsto (fun n => ∫⁻ z in closedPtsIn W (dom g r),
      ENNReal.ofReal (orbitMean W (rep (u n)) z ^ 2) ∂liouville g W) atTop (𝓝 0) := by
  have hW := hS.pot
  obtain ⟨K, hK, hKd⟩ := exists_compact_dom (d := d) g r
  obtain ⟨s, hs, K', hK', h⟩ := segMean_tendsto hd hW hK
  obtain ⟨B, hB, hB'⟩ := exists_lintegral_rep_le hd hS hK'
  have h1 := h (fun n => rep (u n)) (fun n => measurable_rep _)
    ⟨B * C ^ 2, fun n => (hB' (u n)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) hB))⟩
    fun G hG => tendsto_integral_rep hd hS hK' hu hG
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (s⁻¹ ^ 2)) h1
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  exact lintegral_orbitMean_sq_le_orbInt hd hS (isTrial_rep hd hS _) (measurable_rep _)
    ((measurableSet_closedPts hW).inter (isClosed_orbit_dom hW g r).measurableSet)
    (fun z hz => hz.1) (flow_mem_closedPtsIn hW _) (invariant_closedPtsIn_dom hS r)
    (fun z hz hzc => hKd _ (by simpa [hW.isGlobalFlow.zero] using hz.2 0) hzc) hs.1

theorem memLp_orbitMean_rep (hd : 0 < d) (hS : Setting g W) (v : TrialSpace g W) :
    MemLp (fun z => |orbitMean W (rep v) z|) 2 (orbMeas g W) :=
  (memLp_orbitMean hd hS (isTrial_rep hd hS v)).norm

theorem integral_orbitMean_rep_sq_le (hd : 0 < d) (hS : Setting g W) (v : TrialSpace g W) :
    ∫ z, |orbitMean W (rep v) z| ^ 2 ∂orbMeas g W ≤ (cPi d)⁻¹ * ‖v‖ ^ 2 := by
  have h1 := integral_orbitMean_sq_le hd hS (isTrial_rep hd hS v)
  rw [quadTerm_eq_norm_sq hd hS (rep_ae_eq hd hS v)] at h1
  rw [← le_inv_mul_iff₀ (cPi_pos d)] at h1
  simpa only [sq_abs] using h1

/-- `p(v) ≤ 𝒜^{1/2} ‖v‖`. -/
theorem oscNorm_le (hd : 0 < d) (hS : Setting g W) (v : TrialSpace g W) :
    oscNorm v ≤ √(orbitWeight g W) * ‖v‖ := by
  have hc := cPi_pos d
  have h1 := (le_abs_self _).trans
    (abs_integral_mul_le (memLp_frequency hS) (memLp_orbitMean_rep hd hS v))
  have h2 := Real.sqrt_le_sqrt (integral_orbitMean_rep_sq_le hd hS v)
  rw [Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at h2
  rw [oscNorm, orbitWeight_eq hS, Real.sqrt_mul hc.le]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
    (Real.sqrt_nonneg _))) hc.le
  refine h3.trans_eq ?_
  have h4 : √(cPi d) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  nth_rewrite 1 [← Real.mul_self_sqrt hc.le]
  field_simp

/-- **`p` is completely continuous**: `p(u_n) → 0` if `u_n` is bounded and tends to `0` weakly.  The
closed orbits that leave a large ball contribute little, because `∫_𝒵 ω² dσ < ∞`. -/
theorem tendsto_oscNorm (hd : 0 < d) (hS : Setting g W) (u : ℕ → TrialSpace g W)
    (hu : WeakTo u 0) (hC : ∃ C, ∀ n, ‖u n‖ ≤ C) :
    Tendsto (fun n => oscNorm (u n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hC
  have hW := hS.pot
  have hc := cPi_pos d
  set A : ℕ → Set (Phase d) := fun m => closedPtsIn W (dom g m) with hA
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    (measurableSet_closedPts hW).inter (isClosed_orbit_dom hW g m).measurableSet
  have hω := memLp_frequency hS
  set F : TrialSpace g W → Phase d → ℝ := fun v z => |orbitMean W (rep v) z| with hF
  have mF : ∀ v, MemLp (F v) 2 (orbMeas g W) := memLp_orbitMean_rep hd hS
  -- the tail of the weight
  have htail : Tendsto (fun m => ∫ z in (A m)ᶜ, frequency W z ^ 2 ∂orbMeas g W) atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_of_antitone (μ := orbMeas g W)
      (f := fun z => frequency W z ^ 2) (s := fun m => (A m)ᶜ) (fun m => (hAm m).compl)
      (fun m n hmn => compl_subset_compl.2 fun z hz =>
        ⟨hz.1, fun t => dom_mono g (Nat.cast_le.2 hmn) (hz.2 t)⟩)
      ⟨0, (integrable_sq hω).integrableOn⟩
    have h2 : orbMeas g W (⋂ m, (A m)ᶜ) = 0 := by
      have h3 : ∀ᵐ z ∂orbMeas g W, z ∉ ⋂ m, (A m)ᶜ := by
        filter_upwards [ae_mem_closedPts hW] with z hz h4
        obtain ⟨n, hn⟩ := exists_mem_closedPtsIn_dom hW g hz
        exact mem_iInter.1 h4 n hn
      exact measure_mono_null (fun z hz => not_not.2 hz) (ae_iff.1 h3)
    rwa [setIntegral_measure_zero _ h2] at h1
  -- the main part
  have hmain : ∀ m, Tendsto (fun n => ∫ z in A m, F (u n) z ^ 2 ∂orbMeas g W) atTop (𝓝 0) :=
    fun m => by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_lintegral_orbitMean hd hS hu hC m)
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun n => ?_
    have e : (orbMeas g W).restrict (A m) = (liouville g W).restrict (A m) := by
      rw [orbMeas, Measure.restrict_restrict (hAm m),
        inter_eq_left.2 (show A m ⊆ closedPts W from fun z hz => hz.1)]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      ((mF _).aestronglyMeasurable.restrict.pow 2), e]
    simp only [Function.comp_apply, hF, sq_abs, hA]
  -- the splitting
  set S := ∫ z, frequency W z ^ 2 ∂orbMeas g W with hSdef
  set D := (cPi d)⁻¹ * C ^ 2 with hD
  have hsplit : ∀ m n, oscNorm (u n) ≤ cPi d *
      (√S * √(∫ z in A m, F (u n) z ^ 2 ∂orbMeas g W) +
        √(∫ z in (A m)ᶜ, frequency W z ^ 2 ∂orbMeas g W) * √D) := fun m n => by
    have i1 : Integrable (fun z => frequency W z * F (u n) z) (orbMeas g W) :=
      hω.integrable_mul (mF _)
    have h1 := (le_abs_self _).trans (abs_integral_mul_le (hω.restrict (A m))
      ((mF (u n)).restrict (A m)))
    have h2 := (le_abs_self _).trans (abs_integral_mul_le (hω.restrict (A m)ᶜ)
      ((mF (u n)).restrict (A m)ᶜ))
    have h3 : ∫ z in A m, frequency W z ^ 2 ∂orbMeas g W ≤ S :=
      setIntegral_le_integral (integrable_sq hω) (Eventually.of_forall fun _ => sq_nonneg _)
    have h4 : ∫ z in (A m)ᶜ, F (u n) z ^ 2 ∂orbMeas g W ≤ D :=
      (setIntegral_le_integral (integrable_sq (mF _))
        (Eventually.of_forall fun _ => sq_nonneg _)).trans
        ((integral_orbitMean_rep_sq_le hd hS _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) (inv_nonneg.2 hc.le)))
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← integral_add_compl (hAm m) i1]
    refine add_le_add (h1.trans ?_) (h2.trans ?_)
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)
  have hpos : ∀ v : TrialSpace g W, 0 ≤ oscNorm v := fun v =>
    mul_nonneg hc.le (integral_nonneg_of_ae ((ae_mem_closedPts hW).mono fun z hz =>
      mul_nonneg (frequency_pos hW hz).le (abs_nonneg _)))
  rw [Metric.tendsto_atTop']
  intro ε hε
  have t1 : Tendsto (fun m => cPi d * (√(∫ z in (A m)ᶜ, frequency W z ^ 2 ∂orbMeas g W) * √D))
      atTop (𝓝 0) := by
    have := ((htail.sqrt.mul_const √D).const_mul (cPi d))
    simpa using this
  obtain ⟨m, hm⟩ := (t1.eventually (gt_mem_nhds (half_pos hε))).exists
  have t2 : Tendsto (fun n => cPi d * (√S * √(∫ z in A m, F (u n) z ^ 2 ∂orbMeas g W)))
      atTop (𝓝 0) := by
    have := (((hmain m).sqrt.const_mul √S).const_mul (cPi d))
    simpa using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (t2.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos _)]
  have h1 := hsplit m n
  have h2 := hN n hn.le
  rw [mul_add] at h1
  linarith

/-! ### The net -/

/-- The oscillating part of the functionals is Lipschitz continuous with respect to `p`, with the
constant `1` and for all phases. -/
theorem abs_osc_sub_le (hd : 0 < d) (hS : Setting g W) {B : ℝ → ℝ → ℝ}
    (hB : ∀ w x y, |B w x - B w y| ≤ |x - y|) (α : Phase d → ℝ)
    (hi : ∀ V, IsTrial g W V → Integrable (fun z => frequency W z ^ 2 *
      B (frequency W z) (α z - orbitMean W V z / frequency W z)) (orbMeas g W))
    (v w : TrialSpace g W) :
    |cPi d * ∫ z, frequency W z ^ 2 *
          B (frequency W z) (α z - orbitMean W (rep v) z / frequency W z) ∂orbMeas g W -
        cPi d * ∫ z, frequency W z ^ 2 *
          B (frequency W z) (α z - orbitMean W (rep w) z / frequency W z) ∂orbMeas g W| ≤
      oscNorm (v - w) := by
  have tv := isTrial_rep hd hS v
  have tw := isTrial_rep hd hS w
  have i1 := hi _ tv
  have i2 := hi _ tw
  rw [← mul_sub, abs_mul, abs_of_pos (cPi_pos d), oscNorm]
  refine mul_le_mul_of_nonneg_left ?_ (cPi_pos d).le
  rw [← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_ae (i1.sub i2).abs
    ((memLp_frequency hS).integrable_mul (memLp_orbitMean_rep hd hS _)) ?_
  filter_upwards [ae_mem_closedPts hS.pot, orbitMean_sub_ae hd hS tv tw,
    ae_orbMeas hS.pot (orbitMean_ae_eq hd hS.pot g (rep_sub_ae hd hS v w))] with z hz h1 h2
  have hωz := frequency_pos hS.pot hz
  rw [h2, h1]
  have e2 := hB (frequency W z) (α z - orbitMean W (rep v) z / frequency W z)
    (α z - orbitMean W (rep w) z / frequency W z)
  have e3 : α z - orbitMean W (rep v) z / frequency W z -
      (α z - orbitMean W (rep w) z / frequency W z) =
        -((orbitMean W (rep v) z - orbitMean W (rep w) z) / frequency W z) := by ring
  rw [e3, abs_neg, abs_div, abs_of_pos hωz] at e2
  simp only [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (frequency W z))]
  calc _ ≤ frequency W z ^ 2 *
        (|orbitMean W (rep v) z - orbitMean W (rep w) z| / frequency W z) := by gcongr
    _ = _ := by field_simp

/-- **Lemma 4.5.**  Finitely many smooth trial functions are close to all maximisers of all
functionals `J` that depend on the class only and have the form `2J(V) = -∫ n₀V² dx + G(V)` with
`|G(V) - G(V')| ≤ p(V - V')`. -/
theorem exists_finite_net (hd : 0 < d) (hS : Setting g W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Pos d → ℝ), (∀ V ∈ N, IsTrial g W V ∧ ContDiff ℝ ∞ V) ∧
      ∀ (J : (Pos d → ℝ) → ℝ) (G : TrialSpace g W → ℝ),
        (∀ V V', IsTrial g W V → IsTrial g W V' →
          V =ᵐ[volume.restrict (g.cell d)] V' → J V = J V') →
        (∀ v, J (rep v) = 1 / 2 * (-‖v‖ ^ 2 + G v)) →
        (∀ v w, |G v - G w| ≤ oscNorm (v - w)) →
        ∀ V, IsTrial g W V → (∀ V', IsTrial g W V' → J V' ≤ J V) →
          ∃ V' ∈ N, quadTerm g W (V' - V) ≤ ε ^ 2 := by
  classical
  have : SigmaFinite (trialMeas g W) := by unfold trialMeas; infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨t, ht, hnet⟩ := exists_finite_net_of_max (Real.sqrt_nonneg _) (oscNorm_le hd hS)
    (tendsto_oscNorm hd hS) (half_pos hε)
  choose S hS1 hS2 hS3 using fun w : TrialSpace g W =>
    exists_smooth_trial hd hS (isTrial_rep hd hS w) (pow_pos (half_pos hε) 2)
  refine ⟨ht.toFinset.image S, fun V hV => ?_, fun J G hJ hJG hG V hV hmax => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hV
    exact ⟨hS1 w, hS2 w⟩
  have mV : MemLp V 2 (trialMeas g W) := hV.memLp
  have e1 : J (rep mV.toLp) = J V := hJ _ _ (isTrial_rep hd hS _) hV
    ((ae_trialMeas_iff hd hS.pot).1 ((rep_ae_eq hd hS _).trans mV.coeFn_toLp))
  obtain ⟨w, hw, hwV⟩ := hnet G mV.toLp hG fun v' => by
    have h1 := hmax _ (isTrial_rep hd hS v')
    rw [← e1, hJG, hJG] at h1
    linarith
  refine ⟨S w, Finset.mem_image_of_mem _ (ht.mem_toFinset.2 hw), ?_⟩
  have mS : MemLp (S w) 2 (trialMeas g W) := (hS1 w).memLp
  have h1 : quadTerm g W (S w - rep w) = ‖mS.toLp - w‖ ^ 2 := by
    refine quadTerm_eq_norm_sq hd hS ?_
    filter_upwards [mS.coeFn_toLp, rep_ae_eq hd hS w, Lp.coeFn_sub mS.toLp w] with x h1 h2 h3
    rw [h3, Pi.sub_apply, Pi.sub_apply, h1, h2]
  have h2 : quadTerm g W (S w - V) = ‖mS.toLp - mV.toLp‖ ^ 2 := by
    refine quadTerm_eq_norm_sq hd hS ?_
    filter_upwards [mS.coeFn_toLp, mV.coeFn_toLp, Lp.coeFn_sub mS.toLp mV.toLp] with x h1 h2 h3
    rw [h3, Pi.sub_apply, Pi.sub_apply, h1, h2]
  have h3 := hS3 w
  rw [h1] at h3
  have h4 := lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le h3
  have h5 := norm_sub_le_norm_sub_add_norm_sub mS.toLp w mV.toLp
  rw [h2]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

end Net

variable {d : ℕ} {g : Geom} {W : Pos d → ℝ}

open Net in
/-- E6, Lemma 4.5.  A finite net of smooth trial functions for all maximisers, for all `h`, of `J_h`
and of the smoothed functionals.  In the whole space and per cell. -/
theorem finite_net (hd : 2 ≤ d) (hW : Adm g W) {κ : ℝ → ℝ} (hκ : Mollifier κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Pos d → ℝ), (∀ V ∈ N, IsTrial g W V ∧ ContDiff ℝ ∞ V) ∧ ∀ h, 0 < h →
      (∀ V, IsTrial g W V → (∀ V', IsTrial g W V' → functionalJ g W h V' ≤ functionalJ g W h V) →
        ∃ V' ∈ N, quadTerm g W (V' - V) ≤ ε ^ 2) ∧
      ∀ η, 0 < η → η ≤ 1 → ∀ V, IsTrial g W V →
        (∀ V', IsTrial g W V' →
          functionalJS g W (kscale κ η) h V' ≤ functionalJS g W (kscale κ η) h V) →
        ∃ V' ∈ N, quadTerm g W (V' - V) ≤ ε ^ 2 := by
  have hd0 : 0 < d := by omega
  have hS := setting_of_adm hd hW
  obtain ⟨N, hN, hnet⟩ := exists_finite_net hd0 hS hε
  refine ⟨N, hN, fun h _ => ⟨fun V hV hmax => ?_, fun η hη _ V hV hmax => ?_⟩⟩
  · refine hnet (functionalJ g W h) (fun v => cPi d * ∫ z, phaseTerm W h (rep v) z ∂orbMeas g W)
      (fun V V' h1 h2 he => functionalJ_congr_ae hd0 hS h h1 h2 he) (fun v => ?_)
      (abs_osc_sub_le hd0 hS (B := fun _ => bern2) (fun _ => abs_bern2_sub_le) (phase W h)
        fun V hV => integrable_phaseTerm hd0 hS hV h) V hV hmax
    rw [functionalJ_eq, quadTerm_eq_norm_sq hd0 hS (rep_ae_eq hd0 hS v)]
  · have hk := hκ.kscale hη
    refine hnet (functionalJS g W (kscale κ η) h)
      (fun v => cPi d * ∫ z, phaseTermS W (kscale κ η) h (rep v) z ∂orbMeas g W)
      (fun V V' h1 h2 he => functionalJS_congr_ae hd0 hS _ h h1 h2 he) (fun v => ?_)
      (abs_osc_sub_le hd0 hS (B := bernS bern2 (kscale κ η)) (abs_bernS_bern2_sub_le hk)
        (phase W h) fun V hV => integrable_phaseTermS hd0 hS hk hV h) V hV hmax
    rw [functionalJS_eq, quadTerm_eq_norm_sq hd0 hS (rep_ae_eq hd0 hS v)]

end NextOrder.Dyn
