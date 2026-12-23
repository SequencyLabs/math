module

public import NextOrder.Defs

/-!
# Maximisers of concave functionals on a Hilbert space

`exists_max_of_concave`: a continuous concave `F` with `F(V) ≤ B - ‖V‖²` attains its supremum.
`tendsto_of_weakTo_of_max`: maximisers that converge weakly converge strongly.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `F(V) = -‖V‖² + G(V)` concave, continuous, `G` bounded above: the supremum is attained. -/
theorem exists_max_of_concave (F : H → ℝ) (hF : ConcaveOn ℝ univ F) (hc : Continuous F) (B : ℝ)
    (hB : ∀ V, F V ≤ B - ‖V‖ ^ 2) : ∃ V, ∀ V', F V' ≤ F V := by
  have hbdd : BddAbove (range F) := ⟨B, by rintro _ ⟨V, rfl⟩; nlinarith [hB V, sq_nonneg ‖V‖]⟩
  set m := ⨆ V, F V with hm
  have hle : ∀ V, F V ≤ m := fun V => le_ciSup hbdd V
  -- closed convex superlevel sets
  let K : ℕ → Set H := fun n => {V | m - 1 / ((n : ℝ) + 1) ≤ F V}
  have hKc : ∀ n, IsClosed (K n) := fun n => isClosed_le continuous_const hc
  have hKv : ∀ n, Convex ℝ (K n) := fun n => by
    have := hF.convex_ge (m - 1 / ((n : ℝ) + 1))
    simpa [K] using this
  have hKn : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨V, hV⟩ := exists_lt_of_lt_ciSup (show m - 1 / ((n : ℝ) + 1) < ⨆ V, F V by
      rw [← hm]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    exact ⟨V, hV.le⟩
  have hKm : ∀ {n k : ℕ}, n ≤ k → K k ⊆ K n := fun {n k} h V hV => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
    exact (by linarith [hV.out] : m - 1 / ((n : ℝ) + 1) ≤ F V)
  -- elements of minimal norm
  choose v hv hmin using fun n => exists_norm_eq_iInf_of_complete_convex (hKn n) (hKc n).isComplete
      (hKv n) 0
  have hmin' : ∀ n, ∀ w ∈ K n, ‖v n‖ ≤ ‖w‖ := fun n w hw => by
    have h1 := hmin n
    simp only [zero_sub, norm_neg] at h1
    rw [h1]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : K n)
  have hmono : Monotone fun n => ‖v n‖ ^ 2 := fun n k h =>
    pow_le_pow_left₀ (norm_nonneg _) (hmin' n _ (hKm h (hv k))) 2
  have hbd : BddAbove (range fun n => ‖v n‖ ^ 2) := ⟨B - (m - 1), by
    rintro _ ⟨n, rfl⟩
    have h1 : m - 1 / ((n : ℝ) + 1) ≤ F (v n) := hv n
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only; linarith [hB (v n)]⟩
  have hlim := tendsto_atTop_ciSup hmono hbd
  have hcauchy : CauchySeq v := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.1 hlim.cauchySeq) (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have h1 : midpoint ℝ (v N) (v k) ∈ K N := (hKv N).midpoint_mem (hv N) (hKm hk (hv k))
    have h2 := hmin' N _ h1
    have h3 := parallelogram_law_with_norm ℝ (v N) (v k)
    have h4 : ‖v N + v k‖ = 2 * ‖midpoint ℝ (v N) (v k)‖ := by
      rw [midpoint_eq_smul_add, norm_smul]; norm_num; ring
    have h5 := hN k hk
    rw [Real.dist_eq, abs_lt] at h5
    rw [dist_eq_norm, norm_sub_rev]
    rw [h4] at h3
    have h6 : ‖v N‖ ^ 2 ≤ ‖midpoint ℝ (v N) (v k)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h7 : ‖v N - v k‖ ^ 2 < ε ^ 2 := by nlinarith [h5.2]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h7
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨V, fun V' => (hle V').trans ?_⟩
  have h1 : Filter.Tendsto (fun n : ℕ => m - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (m - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  exact le_of_tendsto_of_tendsto' h1 ((hc.tendsto V).comp hV) hv

/-- weak convergence of a sequence in a Hilbert space -/
def WeakTo (u : ℕ → H) (V : H) : Prop :=
  ∀ w : H, Filter.Tendsto (fun n => (inner ℝ w (u n) : ℝ)) Filter.atTop (𝓝 (inner ℝ w V))

omit [CompleteSpace H] in
/-- approximate maximisers that converge weakly converge strongly -/
theorem tendsto_of_weakTo_of_max (G : ℕ → H → ℝ) (p : H → ℝ)
    (hG : ∀ n V V', |G n V - G n V'| ≤ p (V - V'))
    (hp : ∀ u : ℕ → H, WeakTo u 0 → (∃ C, ∀ n, ‖u n‖ ≤ C) → Filter.Tendsto (fun n => p (u n))
        Filter.atTop (𝓝 0))
    (u : ℕ → H) (V : H) (hu : WeakTo u V) (hC : ∃ C, ∀ n, ‖u n‖ ≤ C) (δ : ℕ → ℝ)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hmax : ∀ n, -‖V‖ ^ 2 + G n V - δ n ≤ -‖u n‖ ^ 2 + G n (u n)) :
    Filter.Tendsto u Filter.atTop (𝓝 V) := by
  have h0 : WeakTo (fun n => u n - V) 0 := fun w => by
    have := (hu w).sub (tendsto_const_nhds (x := (inner ℝ w V : ℝ)))
    simpa [inner_sub_right] using this
  have hC' : ∃ C, ∀ n, ‖u n - V‖ ≤ C := by
    obtain ⟨C, hC⟩ := hC
    exact ⟨C + ‖V‖, fun n => (norm_sub_le _ _).trans (by gcongr; exact hC n)⟩
  have h1 := hp _ h0 hC'
  have h2 : ∀ n, ‖u n - V‖ ^ 2 ≤ p (u n - V) + δ n - 2 * (inner ℝ V (u n) - inner ℝ V V) :=
      fun n => by
    have h3 := (le_abs_self _).trans (hG n (u n) V)
    have h4 := hmax n
    have h5 := norm_sub_sq_real (u n) V
    rw [real_inner_comm] at h5
    have h6 := real_inner_self_eq_norm_sq V
    linarith
  have h3 : Filter.Tendsto (fun n => p (u n - V) + δ n - 2 * (inner ℝ V (u n) - (inner ℝ V V : ℝ)))
      Filter.atTop (𝓝 0) := by
    have := (h1.add hδ).sub (((hu V).sub (tendsto_const_nhds (x := (inner ℝ V V : ℝ)))).const_mul 2)
    simpa using this
  have h4 : Filter.Tendsto (fun n => ‖u n - V‖ ^ 2) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) h2 h3
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
  rw [Real.sqrt_zero] at h5
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h5.congr fun n => ?_)
  simp [Real.sqrt_sq (norm_nonneg _)]

end NextOrder.Dyn
