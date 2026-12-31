import Results.Wall.Ultra.Basic

/-! Package A51 "Ultra": the failure of one test, at finite `k`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall

namespace UltraAux

/-- The counting function is measurable. -/
lemma measurable_cnt {J : Set E3} (hJ : MeasurableSet J) {n : ℕ} :
    Measurable (cnt J : Pos n → ℝ) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hJ).comp (measurable_pi_apply i)

/-- The count is nonnegative. -/
lemma cnt_nonneg' {J : Set E3} {n : ℕ} (x : Pos n) : 0 ≤ cnt J x :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- At most all electrons are in `J`. -/
lemma cnt_le_card {J : Set E3} {n : ℕ} (x : Pos n) : cnt J x ≤ n := by
  have h : cnt J x ≤ ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
  simpa using h

/-- The count is at most the square of a larger count. -/
lemma cnt_le_sq {J D : Set E3} (h : J ⊆ D) {n : ℕ} (x : Pos n) : cnt J x ≤ cnt D x ^ 2 := by
  classical
  have h1 : cnt J x ≤ cnt D x := Finset.sum_le_sum fun i _ =>
    Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _
  have h2 : cnt D x = ((Finset.univ.filter fun i => x i ∈ D).card : ℝ) := by
    unfold cnt
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ D <;> simp [hi]
  refine h1.trans ?_
  rw [h2]
  exact_mod_cast Nat.le_self_pow two_ne_zero _

/-- `⟨n_J⟩ ≤ ⟨n_D²⟩`. -/
lemma avg_cnt_mono {J D : Set E3} (hJ : MeasurableSet J) (hD : MeasurableSet D) (h : J ⊆ D)
    {n : ℕ} (Φ : H1State n) : avg (cnt J) Φ.ψ ≤ avg (fun x => cnt D x ^ 2) Φ.ψ := by
  refine Finset.sum_le_sum fun s _ => ?_
  have hi : Integrable (fun x : Pos n => ‖Φ.ψ s x‖ ^ 2) :=
    (Φ.ψ_memLp s).integrable_norm_pow two_ne_zero
  refine integral_mono ?_ ?_ fun x => mul_le_mul_of_nonneg_right (cnt_le_sq h x) (sq_nonneg _)
  · refine hi.bdd_mul (c := n) (measurable_cnt hJ).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (cnt_nonneg' x)]
    exact cnt_le_card x
  · refine hi.bdd_mul (c := (n : ℝ) ^ 2) ((measurable_cnt hD).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (cnt_nonneg' x) (cnt_le_card x) 2

/-- The local kinetic energy is monotone in the region. -/
lemma kinOn_mono {U V : Set E3} (hU : MeasurableSet U) (hV : MeasurableSet V) (h : U ⊆ V)
    {n : ℕ} (Φ : H1State n) : kinOn U Φ ≤ kinOn V Φ := by
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
  have hi : Integrable (fun x : Pos n => ‖Φ.grad j a s x‖ ^ 2) :=
    (Φ.grad_memLp j a s).integrable_norm_pow two_ne_zero
  have hint : ∀ W : Set E3, MeasurableSet W → Integrable (fun x : Pos n =>
      W.indicator (fun _ => (1 : ℝ)) (x j) * ‖Φ.grad j a s x‖ ^ 2) := fun W hW => by
    refine hi.bdd_mul (c := 1)
      ((measurable_const.indicator hW).comp (measurable_pi_apply j)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  exact integral_mono (hint U hU) (hint V hV) fun x => mul_le_mul_of_nonneg_right
    (Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _) (sq_nonneg _)

/-- Averages of the class of a state. -/
lemma avg_wf_toL2 {n : ℕ} (F : Pos n → ℝ) (Φ : H1State n) : avg F (wf Φ.toL2) = avg F Φ.ψ := by
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [Φ.coeFn_toL2 s] with x h
  unfold wf
  rw [h]

/-- The state of a situation is normalised. -/
lemma sum_norm_toL2 {P : Par} (S : Sit P) : ∑ a, ‖(S.ψ a).toL2‖ ^ 2 = 1 ^ 2 := by
  rw [one_pow]
  exact (Finset.sum_congr rfl fun a _ => (S.ψ a).norm_toL2_sq).trans S.unit

/-- The ball of radius `5ρ` lies in `D`. -/
lemma five_sub_D (P : Par) : Metric.ball (0 : E3) (5 * P.ρ) ⊆ P.D := by
  have := P.ρ1
  have := P.s1
  exact Metric.ball_subset_ball (by unfold Par.R; linarith)

/-- The window lies in `D`. -/
lemma win_sub_D (P : Par) : win P.ρ 0 ⊆ P.D :=
  (Metric.ball_subset_ball (by have := P.ρ0; linarith : 4 * P.ρ ≤ 5 * P.ρ)).trans (five_sub_D P)

/-- The vectors of the state of a situation. -/
def st {P : Par} (S : Sit P) : Fin S.r → Sec (S.n + 2) := fun a => (S.ψ a).toL2

/-- One test, at finite `k`. -/
lemma finite_filter (P : Par) : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (S : Sit P) (T : Test P.ρ) (δ δ' : ℝ),
    0 ≤ δ →
    (∀ (n : ℕ) (φ : H1State (n + 1)), avg (cnt (win P.ρ 0)) φ.ψ
        - ((T.modes 0).map fun w => ‖ann w φ.toL2‖ ^ 2).sum
      ≤ δ * (kinOn (Metric.ball 0 (5 * P.ρ)) φ + avg (cnt (win P.ρ 0)) φ.ψ)) →
    S.test T ≤ δ' →
    Real.log 2 / 8 * ‖∑ i, vec (win P.ρ 0) (T.f i) (T.g i) (st S)‖ ^ 2
      ≤ Real.log (3 / 2) * ((∑ i, ∑ l, ‖vec (win P.ρ 0) (T.f i) (T.g l) (st S)‖ ^ 2)
          + 64 * δ * Cs) + δ' := by
  obtain ⟨Cs, hCs, hb⟩ := sit_bounds P
  refine ⟨Cs, hCs, fun S T δ δ' hδ hmode htest => ?_⟩
  have hJ : MeasurableSet (win P.ρ 0) := measurableSet_ball
  set J := win P.ρ 0 with hJdef
  set er : Fin S.r → ℝ := fun a =>
    avg (cnt J) (wf (S.ψ a).toL2) - ((T.modes 0).map fun w => ‖ann w (S.ψ a).toL2‖ ^ 2).sum with her
  have hsum : ∑ a, er a ≤ δ * Cs := by
    have h1 : ∀ a, er a ≤ δ * (kinOn P.D (S.ψ a) + avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ) := by
      intro a
      have h := hmode (S.n + 1) (S.ψ a)
      rw [her]
      dsimp only
      rw [avg_wf_toL2]
      refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hδ)
      · exact kinOn_mono measurableSet_ball measurableSet_ball (five_sub_D P) _
      · exact avg_cnt_mono hJ measurableSet_ball (win_sub_D P) _
    calc ∑ a, er a
        ≤ ∑ a, δ * (kinOn P.D (S.ψ a) + avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ) :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = δ * ∑ a, (kinOn P.D (S.ψ a) + avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ) := by
          rw [Finset.mul_sum]
      _ ≤ δ * Cs := mul_le_mul_of_nonneg_left (hb S).1 hδ
  have h2 : ∀ a, Real.log 2 / 8 * ‖out J S.n (∑ i, two (T.f i) (T.g i) (S.ψ a).toL2)‖ ^ 2
        - Real.log (3 / 2) * ((∑ i, ∑ l, ‖out J S.n (two (T.f i) (T.g l) (S.ψ a).toL2)‖ ^ 2)
          + 64 * er a)
      ≤ (inner ℂ (S.ψ a).toL2 (T.op 0 (S.n + 2) (S.ψ a).toL2) : ℂ).re :=
    fun a => filter_ge T (S.ψ a).toL2
  have h3 := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h2 a).trans
    (show _ ≤ δ' from htest)
  have e1 : ∑ a, ‖out J S.n (∑ i, two (T.f i) (T.g i) (S.ψ a).toL2)‖ ^ 2
      = ‖∑ i, vec J (T.f i) (T.g i) (st S)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have e2 : ∑ a, ∑ i, ∑ l, ‖out J S.n (two (T.f i) (T.g l) (S.ψ a).toL2)‖ ^ 2
      = ∑ i, ∑ l, ‖vec J (T.f i) (T.g l) (st S)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_vec_sq]
    rfl
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, e1, e2] at h3
  have hlog : (0 : ℝ) ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have h4 : Real.log (3 / 2) * (64 * ∑ a, er a) ≤ Real.log (3 / 2) * (64 * δ * Cs) := by
    refine mul_le_mul_of_nonneg_left ?_ hlog
    linarith
  rw [mul_add] at h3 ⊢
  linarith

end UltraAux

end Results.Wall
