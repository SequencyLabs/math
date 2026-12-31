import Results.Wall.Base.Local

/-! Package A47: expectations `Sit.mean` of bounded functions, and electron numbers. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos Spin Wavefn H1State Molecule)

noncomputable section

namespace Results.Wall.BaseAux

/-- Measurable and bounded. -/
def Bdd {X : Type*} [MeasurableSpace X] (F : X → ℝ) : Prop :=
  Measurable F ∧ ∃ B : ℝ, ∀ x, |F x| ≤ B

/-- Constants are bounded. -/
theorem Bdd.const {X : Type*} [MeasurableSpace X] (c : ℝ) : Bdd fun _ : X => c :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

/-- Sums of bounded functions. -/
theorem Bdd.add {X : Type*} [MeasurableSpace X] {F G : X → ℝ} (hF : Bdd F) (hG : Bdd G) :
    Bdd fun x => F x + G x := by
  obtain ⟨mF, B, hB⟩ := hF
  obtain ⟨mG, C, hC⟩ := hG
  exact ⟨mF.add mG, B + C, fun x => (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

/-- Products of bounded functions. -/
theorem Bdd.mul {X : Type*} [MeasurableSpace X] {F G : X → ℝ} (hF : Bdd F) (hG : Bdd G) :
    Bdd fun x => F x * G x := by
  obtain ⟨mF, B, hB⟩ := hF
  obtain ⟨mG, C, hC⟩ := hG
  refine ⟨mF.mul mG, B * C, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

/-- Finite sums of bounded functions. -/
theorem Bdd.sum {X ι : Type*} [MeasurableSpace X] (t : Finset ι) {F : ι → X → ℝ}
    (hF : ∀ i ∈ t, Bdd (F i)) : Bdd fun x => ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Bdd.const (X := X) 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Indicators of measurable sets are bounded. -/
theorem Bdd.ind {X : Type*} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s) :
    Bdd (s.indicator fun _ => (1 : ℝ)) := by
  refine ⟨measurable_const.indicator hs, 1, fun x => ?_⟩
  rw [abs_of_nonneg (ind_mem s x).1]
  exact (ind_mem s x).2

/-- A bounded function times `|ψ|²` is integrable. -/
theorem Bdd.integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ} (hF : Bdd F)
    {u : X → ℂ} (hu : MemLp u 2 μ) : Integrable (fun x => F x * ‖u x‖ ^ 2) μ := by
  obtain ⟨m, B, hB⟩ := hF
  exact (hu.integrable_norm_pow two_ne_zero).bdd_mul (c := B) m.aestronglyMeasurable
    (Eventually.of_forall fun x => hB x)

/-- `avg` is monotone on bounded functions. -/
theorem avg_mono {n : ℕ} {F G : Pos n → ℝ} (hF : Bdd F) (hG : Bdd G) (h : ∀ x, F x ≤ G x)
    (Φ : H1State n) : avg F Φ.ψ ≤ avg G Φ.ψ :=
  Finset.sum_le_sum fun s _ => integral_mono (hF.integrable (Φ.ψ_memLp s))
    (hG.integrable (Φ.ψ_memLp s)) fun x => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

/-- `mean` is monotone on bounded functions. -/
theorem mean_mono {P : Par} (S : Sit P) {F G : Pos (S.n + 2) → ℝ} (hF : Bdd F) (hG : Bdd G)
    (h : ∀ x, F x ≤ G x) : S.mean F ≤ S.mean G :=
  Finset.sum_le_sum fun a _ => avg_mono hF hG h (S.ψ a)

/-- `mean` is additive on bounded functions. -/
theorem mean_add {P : Par} (S : Sit P) {F G : Pos (S.n + 2) → ℝ} (hF : Bdd F) (hG : Bdd G) :
    S.mean (fun x => F x + G x) = S.mean F + S.mean G := by
  unfold Sit.mean avg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (hF.integrable ((S.ψ a).ψ_memLp s)) (hG.integrable ((S.ψ a).ψ_memLp s))]
  simp only [add_mul]

/-- `mean` commutes with constants. -/
theorem mean_const_mul {P : Par} (S : Sit P) (c : ℝ) (F : Pos (S.n + 2) → ℝ) :
    S.mean (fun x => c * F x) = c * S.mean F := by
  simp only [Sit.mean, avg, mul_assoc, integral_const_mul, Finset.mul_sum]

/-- The state is normalised. -/
theorem mean_one {P : Par} (S : Sit P) : S.mean (fun _ => 1) = 1 := by
  refine Eq.trans ?_ S.unit
  simp only [Sit.mean, avg, one_mul, H1State.normSq]

/-- `mean` of zero. -/
theorem mean_zero {P : Par} (S : Sit P) : S.mean (fun _ => 0) = 0 := by
  simp [Sit.mean, avg]

/-- `mean` commutes with finite sums. -/
theorem mean_sum {P : Par} (S : Sit P) {ι : Type*} (t : Finset ι) {F : ι → Pos (S.n + 2) → ℝ}
    (hF : ∀ i ∈ t, Bdd (F i)) : S.mean (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, S.mean (F i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [mean_zero]
  | insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ t, Bdd (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [mean_add S h1 (Bdd.sum t h2), ih h2]

/-- The number of electrons in `U` is a natural number. -/
theorem cnt_eq_card {n : ℕ} (U : Set E3) (x : Pos n) [DecidablePred fun i => x i ∈ U] :
    cnt U x = ((Finset.univ.filter fun i => x i ∈ U).card : ℝ) := by
  rw [cnt, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i ∈ U <;> simp [h]

/-- The number of electrons in a measurable set is measurable. -/
theorem measurable_cnt {n : ℕ} {U : Set E3} (hU : MeasurableSet U) :
    Measurable fun x : Pos n => cnt U x :=
  Finset.measurable_sum _ fun i _ => (measurable_const.indicator hU).comp (measurable_pi_apply i)

/-- The number of electrons in a measurable set is bounded. -/
theorem bdd_cnt {n : ℕ} {U : Set E3} (hU : MeasurableSet U) : Bdd fun x : Pos n => cnt U x :=
  Bdd.sum Finset.univ fun i _ => by
    refine ⟨(measurable_const.indicator hU).comp (measurable_pi_apply i), 1, fun x => ?_⟩
    rw [abs_of_nonneg (ind_mem U _).1]
    exact (ind_mem U _).2

/-- The number of electrons grows with the set. -/
theorem cnt_mono {n : ℕ} {U V : Set E3} (h : U ⊆ V) (x : Pos n) : cnt U x ≤ cnt V x :=
  Finset.sum_le_sum fun _ _ =>
    Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

/-- The local bounds of a situation in the form used here. -/
theorem local_sums {n : ℕ} (D : Set E3) (hD : MeasurableSet D) (Φ : H1State n) (a : Fin 3) :
    0 ≤ kinOn D Φ ∧ 0 ≤ avg (fun x => cnt D x ^ 2) Φ.ψ ∧
    ∑ s, ∑ i, ∫ x, D.indicator (fun _ => (1 : ℝ)) (x i) * ‖Φ.ψ s x‖ ^ 2
      ≤ avg (fun x => cnt D x ^ 2) Φ.ψ ∧
    ∑ s, ∑ i, ∫ x, D.indicator (fun _ => (1 : ℝ)) (x i) * ‖Φ.grad i a s x‖ ^ 2 ≤ kinOn D Φ := by
  have hpos : ∀ (i : Fin n) (f : Pos n → ℂ),
      0 ≤ ∫ x, D.indicator (fun _ => (1 : ℝ)) (x i) * ‖f x‖ ^ 2 := fun i f =>
    integral_nonneg fun x => mul_nonneg (ind_mem _ _).1 (sq_nonneg _)
  have hb : ∀ i : Fin n, Bdd fun x : Pos n => D.indicator (fun _ => (1 : ℝ)) (x i) := fun i => by
    refine ⟨(measurable_const.indicator hD).comp (measurable_pi_apply i), 1, fun x => ?_⟩
    rw [abs_of_nonneg (ind_mem D _).1]
    exact (ind_mem D _).2
  have hc2 : Bdd fun x : Pos n => cnt D x ^ 2 := by
    simp only [pow_two]
    exact (bdd_cnt hD).mul (bdd_cnt hD)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun b _ => hpos i _
  · exact Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · refine Finset.sum_le_sum fun s _ => ?_
    rw [← integral_finsetSum _ fun i _ => (hb i).integrable (Φ.ψ_memLp s)]
    refine integral_mono (integrable_finsetSum _ fun i _ => (hb i).integrable (Φ.ψ_memLp s))
      (hc2.integrable (Φ.ψ_memLp s)) fun x => ?_
    simp only
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change cnt D x ≤ cnt D x ^ 2
    classical
    rw [cnt_eq_card]
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum
      (f := fun b => ∫ x, D.indicator (fun _ => (1 : ℝ)) (x i) * ‖Φ.grad i b s x‖ ^ 2)
      (fun b _ => hpos i _) (Finset.mem_univ a)

end Results.Wall.BaseAux
