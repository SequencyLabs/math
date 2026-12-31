import Results.Wall.LocalBounds
import Results.Wall.Hole
import Results.Wall.Forms
import Results.Wall.Smear

/-! Package A29, helpers: counting of close pairs, covers by balls, the comparison Hamiltonian. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.Coercive

/-! ### Close pairs -/

/-- The close pairs of points of the ball `D`. -/
def closeSet (P : Par) : Set (E3 × E3) :=
  {u | ‖u.1‖ < P.R ∧ ‖u.2‖ < P.R ∧ ‖u.1 - u.2‖ ≤ P.σ.η / 2}

/-- The indicator of a close pair. -/
def close (P : Par) (x y : E3) : ℝ := (closeSet P).indicator (fun _ => (1 : ℝ)) (x, y)

/-- The number of ordered close pairs of a configuration. -/
def pairs (P : Par) {n : ℕ} (x : Pos n) : ℝ := ∑ i, ∑ j with j ≠ i, close P (x i) (x j)

/-- The set of close pairs is measurable. -/
theorem measurableSet_closeSet (P : Par) : MeasurableSet (closeSet P) := by
  refine ((isOpen_lt continuous_fst.norm continuous_const).measurableSet).inter
    (((isOpen_lt continuous_snd.norm continuous_const).measurableSet).inter
      (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet)

/-- The indicator of a close pair is measurable. -/
theorem measurable_close (P : Par) {α : Type*} [MeasurableSpace α] {f g : α → E3}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => close P (f a) (g a) := by
  have h : Measurable ((closeSet P).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator (measurableSet_closeSet P)
  exact h.comp (hf.prodMk hg)

/-- The indicator of a close pair is nonnegative. -/
theorem close_nonneg (P : Par) (x y : E3) : 0 ≤ close P x y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The indicator of a close pair is at most one. -/
theorem close_le_one (P : Par) (x y : E3) : close P x y ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) _

/-- Closeness is symmetric. -/
theorem close_symm (P : Par) (x y : E3) : close P x y = close P y x := by
  have h : (x, y) ∈ closeSet P ↔ (y, x) ∈ closeSet P := by
    simp only [closeSet, Set.mem_ofPred_eq, norm_sub_rev x y]
    tauto
  unfold close
  by_cases hx : (x, y) ∈ closeSet P
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.2 hx)]

/-- The number of close pairs is measurable. -/
theorem measurable_pairs (P : Par) {n : ℕ} : Measurable fun x : Pos n => pairs P x := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact measurable_close P (measurable_pi_apply i) (measurable_pi_apply j)

/-- The number of close pairs is nonnegative. -/
theorem pairs_nonneg (P : Par) {n : ℕ} (x : Pos n) : 0 ≤ pairs P x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => close_nonneg P _ _

/-- The number of close pairs is bounded for fixed `n`. -/
theorem pairs_le (P : Par) {n : ℕ} (x : Pos n) : pairs P x ≤ (n : ℝ) * n := by
  calc pairs P x ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => close_nonneg P _ _).trans
          (Finset.sum_le_sum fun _ _ => close_le_one P _ _)
    _ = (n : ℝ) * n := by simp

/-- A symmetric sum over ordered pairs is twice the sum over `i < j`. -/
theorem sum_ne_eq_two_mul {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j with j ≠ i, f i j = 2 * ∑ i, ∑ j with i < j, f i j := by
  have h1 : ∀ i : Fin n, ∑ j with j ≠ i, f i j
      = (∑ j with i < j, f i j) + ∑ j with j < i, f i j := by
    intro i
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne, not_lt.2 h.le]
  have h2 : ∑ i, ∑ j with j < i, f i j = ∑ i, ∑ j with i < j, f i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf]
  simp only [h1, Finset.sum_add_distrib, h2]
  ring

/-- The pigeonhole principle: many electrons in `D` make many close pairs. -/
theorem exists_cnt_sq_le (P : Par) : ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (x : Pos n),
    cnt P.D x ^ 2 ≤ 2 * M * pairs P x + M ^ 2 := by
  have hη : 0 < P.σ.η / 4 := by have := P.σ.η0; linarith
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : E3) P.R).totallyBounded _ hη
  set s := ht.toFinset with hs
  refine ⟨(s.card : ℝ) ^ 2 + 1, by positivity, fun n x => ?_⟩
  set M := (s.card : ℝ) ^ 2 + 1 with hM
  set a : E3 → Fin n → ℝ := fun z i =>
    (Metric.ball z (P.σ.η / 4) ∩ P.D).indicator (fun _ => (1 : ℝ)) (x i) with ha
  have a0 : ∀ z i, 0 ≤ a z i := fun z i => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have a1 : ∀ z i, a z i * a z i = a z i := by
    intro z i
    by_cases h : x i ∈ Metric.ball z (P.σ.η / 4) ∩ P.D
    · simp only [ha, Set.indicator_of_mem h, mul_one]
    · simp only [ha, Set.indicator_of_notMem h, mul_zero]
  have hcnt0 : 0 ≤ cnt P.D x :=
    Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : cnt P.D x ≤ ∑ z ∈ s, ∑ i, a z i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : x i ∈ P.D
    · rw [Set.indicator_of_mem hi]
      have hi' : x i ∈ Metric.closedBall (0 : E3) P.R := Metric.ball_subset_closedBall hi
      obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.1 (hcov hi')
      have : a z i = 1 := Set.indicator_of_mem (Set.mem_inter hz' hi) _
      rw [← this]
      exact Finset.single_le_sum (f := fun z => a z i) (fun z _ => a0 z i) (ht.mem_toFinset.2 hz)
    · rw [Set.indicator_of_notMem hi]
      exact Finset.sum_nonneg fun z _ => a0 z i
  have h2 : ∀ z, (∑ i, a z i) ^ 2 ≤ cnt P.D x + pairs P x := by
    intro z
    have hsplit : ∀ i, ∑ j, a z i * a z j = a z i + ∑ j with j ≠ i, a z i * a z j := by
      intro i
      rw [Finset.filter_ne', ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), a1]
    rw [sq, Finset.sum_mul_sum]
    simp only [hsplit, Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_)
    · exact Set.indicator_le_indicator_of_subset Set.inter_subset_right
        (fun _ => zero_le_one) _
    · by_cases hi : x i ∈ Metric.ball z (P.σ.η / 4) ∩ P.D
      · by_cases hj : x j ∈ Metric.ball z (P.σ.η / 4) ∩ P.D
        · have hmem : (x i, x j) ∈ closeSet P := by
            have hiD : x i ∈ Metric.ball (0 : E3) P.R := hi.2
            have hjD : x j ∈ Metric.ball (0 : E3) P.R := hj.2
            refine ⟨mem_ball_zero_iff.1 hiD, mem_ball_zero_iff.1 hjD, ?_⟩
            rw [← dist_eq_norm]
            have d1 := Metric.mem_ball.1 hi.1
            have d2 := Metric.mem_ball.1 hj.1
            have d3 := dist_triangle_right (x i) (x j) z
            linarith
          have e : close P (x i) (x j) = 1 := Set.indicator_of_mem hmem _
          simp only [ha, e, Set.indicator_of_mem hi, Set.indicator_of_mem hj, mul_one, le_refl]
        · have : a z j = 0 := Set.indicator_of_notMem hj _
          rw [this, mul_zero]
          exact close_nonneg P _ _
      · have : a z i = 0 := Set.indicator_of_notMem hi _
        rw [this, zero_mul]
        exact close_nonneg P _ _
  have h3 : cnt P.D x ^ 2 ≤ (s.card : ℝ) ^ 2 * (cnt P.D x + pairs P x) := by
    calc cnt P.D x ^ 2 ≤ (∑ z ∈ s, ∑ i, a z i) ^ 2 := pow_le_pow_left₀ hcnt0 h1 2
      _ ≤ s.card * ∑ z ∈ s, (∑ i, a z i) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ s.card * ∑ _z ∈ s, (cnt P.D x + pairs P x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h2 z) (Nat.cast_nonneg _)
      _ = (s.card : ℝ) ^ 2 * (cnt P.D x + pairs P x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have h4 : cnt P.D x ^ 2 ≤ M * (cnt P.D x + pairs P x) :=
    h3.trans (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg hcnt0 (pairs_nonneg P x)))
  nlinarith [sq_nonneg (cnt P.D x - M)]

/-! ### Averages -/

/-- A bounded measurable function is integrable against the square of an `L²` function. -/
theorem integrable_weight {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) {w : α → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    Integrable (fun x => w x * ‖f x‖ ^ 2) μ :=
  ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).bdd_mul
    hw.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC x))

/-- Bounded measurable functions of the positions are integrable against `|ψ|²`. -/
theorem integrable_bdd {n : ℕ} (Φ : H1State n) {F : Pos n → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) (s : Spin n) : Integrable fun x => F x * ‖Φ.ψ s x‖ ^ 2 :=
  integrable_weight (Φ.ψ_memLp s) hF hC

/-- The average of one is the norm. -/
theorem avg_one {n : ℕ} (Φ : H1State n) : avg (fun _ => (1 : ℝ)) Φ.ψ = Φ.normSq := by
  simp only [avg, one_mul, H1State.normSq]

/-- An average of a nonnegative function is nonnegative. -/
theorem avg_nonneg {n : ℕ} (ψ : Wavefn n) {F : Pos n → ℝ} (hF : ∀ x, 0 ≤ F x) : 0 ≤ avg F ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun x => mul_nonneg (hF x) (sq_nonneg _)

/-- The number of electrons in a set is between `0` and `n`. -/
theorem cnt_bounds (U : Set E3) {n : ℕ} (x : Pos n) : 0 ≤ cnt U x ∧ cnt U x ≤ n := by
  refine ⟨Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
  calc cnt U x ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = n := by simp

/-- The number of electrons in a measurable set is measurable. -/
theorem measurable_cnt {U : Set E3} (hU : MeasurableSet U) {n : ℕ} :
    Measurable fun x : Pos n => cnt U x :=
  Finset.measurable_sum _ fun i _ => (measurable_const.indicator hU).comp (measurable_pi_apply i)

/-- The pigeonhole principle, averaged over a state. -/
theorem avg_cnt_sq_le (P : Par) {M : ℝ} {n : ℕ}
    (hM : ∀ x : Pos n, cnt P.D x ^ 2 ≤ 2 * M * pairs P x + M ^ 2) (Φ : H1State n) :
    avg (fun x => cnt P.D x ^ 2) Φ.ψ ≤ 2 * M * avg (pairs P) Φ.ψ + M ^ 2 * Φ.normSq := by
  have hD : MeasurableSet P.D := measurableSet_ball
  have i1 : ∀ s, Integrable fun x : Pos n => cnt P.D x ^ 2 * ‖Φ.ψ s x‖ ^ 2 := fun s =>
    integrable_bdd Φ ((measurable_cnt hD).pow_const 2) (C := (n : ℝ) ^ 2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (cnt_bounds _ x).1 (cnt_bounds _ x).2 2) s
  have i2 : ∀ s, Integrable fun x : Pos n => pairs P x * ‖Φ.ψ s x‖ ^ 2 := fun s =>
    integrable_bdd Φ (measurable_pairs P) (C := (n : ℝ) * n) (fun x => by
      rw [abs_of_nonneg (pairs_nonneg P x)]
      exact pairs_le P x) s
  have i3 : ∀ s, Integrable fun x : Pos n => ‖Φ.ψ s x‖ ^ 2 := fun s => Φ.integrable_norm_sq s
  unfold avg H1State.normSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i2 s).const_mul _) ((i3 s).const_mul _)]
  refine integral_mono (i1 s) (((i2 s).const_mul _).add ((i3 s).const_mul _)) fun x => ?_
  refine (mul_le_mul_of_nonneg_right (hM x) (sq_nonneg ‖Φ.ψ s x‖)).trans (le_of_eq ?_)
  ring

/-! ### Kinetic energy in balls -/

/-- The integrand of `kinOn` is integrable. -/
theorem integrable_kinOn {n : ℕ} (Φ : H1State n) {U : Set E3} (hU : MeasurableSet U)
    (s : Spin n) (j : Fin n) (a : Fin 3) :
    Integrable fun x : Pos n => U.indicator (fun _ => (1 : ℝ)) (x j) * ‖Φ.grad j a s x‖ ^ 2 :=
  integrable_weight (Φ.grad_memLp j a s)
    ((measurable_const.indicator hU).comp (measurable_pi_apply j)) (C := 1) fun x => by
      rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) _

/-- The kinetic energy in a set is nonnegative. -/
theorem kinOn_nonneg (U : Set E3) {n : ℕ} (Φ : H1State n) : 0 ≤ kinOn U Φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (sq_nonneg _)

/-- The kinetic energy in a set covered by unit balls. -/
theorem kinOn_le_sum {n : ℕ} (Φ : H1State n) {U : Set E3} (hU : MeasurableSet U)
    (t : Finset E3) (hc : U ⊆ ⋃ z ∈ t, Metric.ball z 1) :
    kinOn U Φ ≤ ∑ z ∈ t, kinOn (Metric.ball z 1) Φ := by
  unfold kinOn
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← integral_finsetSum t fun z _ => integrable_kinOn Φ measurableSet_ball s j a]
  refine integral_mono (integrable_kinOn Φ hU s j a)
    (integrable_finsetSum t fun z _ => integrable_kinOn Φ measurableSet_ball s j a) fun x => ?_
  dsimp only
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hx : x j ∈ U
  · rw [Set.indicator_of_mem hx]
    obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.1 (hc hx)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun w _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _) hz)
    rw [Set.indicator_of_mem hz']
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- A ball is covered by finitely many unit balls. -/
theorem exists_unit_cover (r : ℝ) :
    ∃ t : Finset E3, Metric.ball (0 : E3) r ⊆ ⋃ z ∈ t, Metric.ball z 1 := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : E3) r).totallyBounded 1 one_pos
  refine ⟨ht.toFinset, fun x hx => ?_⟩
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.1 (hcov (Metric.ball_subset_closedBall hx))
  exact Set.mem_iUnion₂.2 ⟨z, ht.mem_toFinset.2 hz, hz'⟩

end Results.Wall.Coercive
