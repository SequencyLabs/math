import Results.Wall.Isolated.Geometry
import Results.Wall.Isolated.Average
import Results.Wall.Isolated.Analytic
import Results.Wall.Moved
import Results.Wall.Motions
import Results.Wall.MakePair
import Results.Wall.Base

/-! Package A48: Lemma 10.1.  In the limit there are, with positive probability, exactly two
electrons near the centre of the window, at a distance between `d/2` and `d`, and no others. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace IsolatedAux

/-- The event `evt` is measurable. -/
lemma measurableSet_evt {K : Set E3} (hK : MeasurableSet K) {m : ℕ} (x : Fin m → E3) (r : ℝ)
    (n : ℕ) : MeasurableSet (evt K x r n) := by
  have hcnt : Measurable fun y : Pos n => cnt K y :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator hK).comp (measurable_pi_apply i)
  have e : evt K x r n = {y : Pos n | cnt K y = m} ∩ ⋃ e : Fin m → Fin n,
      ⋃ (_ : Function.Injective e), ⋂ i, (fun y : Pos n => y (e i)) ⁻¹' Metric.ball (x i) r := by
    ext y; simp [evt]
  rw [e]
  refine (measurableSet_eq_fun hcnt measurable_const).inter ?_
  exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ => MeasurableSet.iInter
    fun i => (measurable_pi_apply (e i)) measurableSet_ball

/-- The event `evt` does not depend on the numbering of the electrons. -/
lemma evt_perm {K : Set E3} {m : ℕ} (x : Fin m → E3) (r : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (y : Pos n) : y ∘ π ∈ evt K x r n ↔ y ∈ evt K x r n := by
  have h : ∀ (π : Equiv.Perm (Fin n)) (y : Pos n), y ∈ evt K x r n → y ∘ π ∈ evt K x r n := by
    rintro π y ⟨hc, e, he, hb⟩
    refine ⟨?_, fun i => π.symm (e i), π.symm.injective.comp he, fun i => by simpa using hb i⟩
    rw [← hc]
    unfold cnt
    exact Equiv.sum_comp π fun i => K.indicator (fun _ => (1 : ℝ)) (y i)
  refine ⟨fun hy => ?_, h π y⟩
  have := h π.symm _ hy
  simpa [Function.comp_assoc] using this

/-- Larger balls give a larger event. -/
lemma evt_subset {K : Set E3} {m : ℕ} {x x' : Fin m → E3} {r r' : ℝ} {n : ℕ}
    (h : ∀ i, Metric.ball (x i) r ⊆ Metric.ball (x' i) r') : evt K x r n ⊆ evt K x' r' n :=
  fun _ ⟨hc, e, he, hb⟩ => ⟨hc, e, he, fun i => h i (hb i)⟩

/-- A motion that translates each ball carries the event of the balls to that of the moved
balls. -/
lemma evt_motion {K : Set E3} {mot : E3 → E3} (hm : IsMotion K mot) {m : ℕ} {x v : Fin m → E3}
    {r : ℝ} (h : ∀ i, ∀ z ∈ Metric.ball (x i) r, mot z = z + v i) {n : ℕ} (y : Pos n) :
    (fun k => mot (y k)) ∈ evt K (fun i => x i + v i) r n ↔ y ∈ evt K x r n := by
  have hc : cnt K (fun k => mot (y k)) = cnt K y := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : y k ∈ K
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem ((mem_iff_of_motion hm _).2 hk)]
    · rw [Set.indicator_of_notMem hk,
        Set.indicator_of_notMem (mt (mem_iff_of_motion hm _).1 hk)]
  have hb : ∀ (i : Fin m) (z : E3),
      mot z ∈ Metric.ball (x i + v i) r ↔ z ∈ Metric.ball (x i) r := fun i z =>
    mem_ball_translate hm.bij.1 (h i) z
  simp only [evt, Set.mem_ofPred_eq, hc, hb]

/-- The probability of `evt` in the `k`-th state. -/
def prob {P : Par} (S : ℕ → Sit P) {m : ℕ} (x : Fin m → E3) (r : ℝ) (k : ℕ) : ℝ :=
  (S k).mean ((evt P.K x r ((S k).n + 2)).indicator fun _ => (1 : ℝ))

/-- Probabilities are nonnegative. -/
lemma prob_nonneg {P : Par} (S : ℕ → Sit P) {m : ℕ} (x : Fin m → E3) (r : ℝ) (k : ℕ) :
    0 ≤ prob S x r k := by
  unfold prob Sit.mean
  exact Finset.sum_nonneg fun _ _ => avg_ind_nonneg _ _

/-- Larger balls have a larger probability. -/
lemma prob_mono {P : Par} (S : ℕ → Sit P) {m : ℕ} {x x' : Fin m → E3} {r r' : ℝ}
    (h : ∀ i, Metric.ball (x i) r ⊆ Metric.ball (x' i) r') (k : ℕ) :
    prob S x r k ≤ prob S x' r' k := by
  have hK : MeasurableSet P.K := (cell_isOpen _ _).measurableSet
  unfold prob Sit.mean
  exact Finset.sum_le_sum fun _ _ => avg_ind_mono _ (measurableSet_evt hK _ _ _)
    (measurableSet_evt hK _ _ _) (evt_subset h)

/-- If `x` is not seen, the probability of some small neighbourhood tends to zero. -/
lemma tendsto_of_not_seen {P : Par} {𝒰 : Ultrafilter ℕ} {S : ℕ → Sit P} {m : ℕ}
    {x : Fin m → E3} (h : ¬ Seen 𝒰 S x) :
    ∃ r > 0, Tendsto (fun k => prob S x r k) 𝒰 (𝓝 0) := by
  unfold Seen at h
  push Not at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have h1 : ∀ᶠ k in 𝒰, prob S x r k < ε := h ε hε
  filter_upwards [h1] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (prob_nonneg _ _ _ _)]
  exact hk

/-- A seen configuration does not have probability tending to zero. -/
lemma not_tendsto_of_seen {P : Par} {𝒰 : Ultrafilter ℕ} {S : ℕ → Sit P} {m : ℕ}
    {x : Fin m → E3} (h : Seen 𝒰 S x) {r : ℝ} (hr : 0 < r) :
    ¬ Tendsto (fun k => prob S x r k) 𝒰 (𝓝 0) := by
  intro ht
  obtain ⟨p, hp, h1⟩ := h r hr
  have h2 : ∀ᶠ k in (𝒰 : Filter ℕ), prob S x r k < p := ht.eventually_lt_const hp
  obtain ⟨k, hk1, hk2⟩ := (Filter.Eventually.and h1 h2).exists
  exact absurd hk2 (not_lt.2 hk1)

/-- The sum over the memory of `‖A η_a‖²` is stable under small errors. -/
lemma abs_sum_sq_sub_le {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F] (A : E →L[ℂ] F)
    (hA : ∀ b, ‖A b‖ ≤ ‖b‖) (η Φ : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (hη : ∑ a, ‖η a‖ ^ 2 = 1)
    (h : ∑ a, ‖η a - Φ a‖ ^ 2 ≤ ε ^ 2) :
    |∑ a, ‖A (η a)‖ ^ 2 - ∑ a, ‖A (Φ a)‖ ^ 2| ≤ 2 * ε + ε ^ 2 := by
  have h1 : ∀ a, |‖A (η a)‖ ^ 2 - ‖A (Φ a)‖ ^ 2|
      ≤ 2 * (‖η a - Φ a‖ * ‖η a‖) + ‖η a - Φ a‖ ^ 2 := by
    intro a
    have hd : |‖A (η a)‖ - ‖A (Φ a)‖| ≤ ‖η a - Φ a‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]; exact hA _
    have hb : ‖A (Φ a)‖ ≤ ‖A (η a)‖ + ‖η a - Φ a‖ := by
      have := (abs_le.1 hd).1
      linarith
    have hs : ‖A (η a)‖ + ‖A (Φ a)‖ ≤ 2 * ‖η a‖ + ‖η a - Φ a‖ := by
      have := hA (η a)
      linarith
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (‖A (η a)‖ + ‖A (Φ a)‖) * |‖A (η a)‖ - ‖A (Φ a)‖|
        ≤ (2 * ‖η a‖ + ‖η a - Φ a‖) * ‖η a - Φ a‖ :=
          mul_le_mul hs hd (abs_nonneg _) (by positivity)
      _ = 2 * (‖η a - Φ a‖ * ‖η a‖) + ‖η a - Φ a‖ ^ 2 := by ring
  have h2 : ∑ a, ‖η a - Φ a‖ * ‖η a‖ ≤ ε := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [hη, Real.sqrt_one, mul_one]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hε)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => h1 a).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- A bounded holomorphic function of the moved state gives one of the probabilities. -/
lemma differentiableOn_expect {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →L[ℂ] E) (hA : ∀ b, ‖A b‖ ≤ ‖b‖) {r C : ℝ}
    (Φ : ℂ → ι → E) (hd : ∀ a, DifferentiableOn ℂ (fun t => Φ t a) (Metric.ball 0 r))
    (hb : ∀ t ∈ Metric.ball (0 : ℂ) r, ∑ a, ‖Φ t a‖ ^ 2 ≤ C ^ 2) :
    DifferentiableOn ℂ (fun t => ∑ a, inner ℂ (Φ (conj t) a) (A (Φ t a))) (Metric.ball 0 r) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, ‖∑ a, inner ℂ (Φ (conj t) a) (A (Φ t a))‖ ≤ C ^ 2 := by
  constructor
  · exact DifferentiableOn.fun_sum fun a _ => differentiableOn_inner_conj (hd a)
      (A.differentiable.comp_differentiableOn (hd a))
  intro t ht
  have hc : conj t ∈ Metric.ball (0 : ℂ) r := by
    rwa [mem_ball_zero_iff, RCLike.norm_conj, ← mem_ball_zero_iff]
  have h1 : ∀ a, ‖inner ℂ (Φ (conj t) a) (A (Φ t a))‖
      ≤ (‖Φ (conj t) a‖ ^ 2 + ‖Φ t a‖ ^ 2) / 2 := by
    intro a
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)).trans ?_
    nlinarith [sq_nonneg (‖Φ (conj t) a‖ - ‖Φ t a‖)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h1 a).trans ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have := hb t ht
  have := hb _ hc
  linarith

/-- **The local step.** Near an admissible configuration, moving one coordinate does not change
whether the configuration is seen. -/
lemma local_step {P : Par} (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (S : ℕ → Sit P)
    (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0)) (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0))
    {m : ℕ} (x₀ : Fin m → E3) (h₀ : Admissible 𝒰 S x₀) :
    ∃ e₀ > 0, ∀ (i : Fin m) (x x' : Fin m → E3), (∀ j, x j ∈ Metric.ball (x₀ j) e₀) →
      (∀ j, x' j ∈ Metric.ball (x₀ j) e₀) → (∀ j, j ≠ i → x' j = x j) →
      Seen 𝒰 S x → Seen 𝒰 S x' := by
  -- the size of the balls
  have hg : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ i, Metric.ball (x₀ i) (4 * g) ⊆ P.K ∧
      (∀ᶠ k in 𝒰, ∀ nm, 4 * g ≤ ‖(S k).mol.pos nm - x₀ i‖) ∧
      ∀ j, j ≠ i → 8 * g ≤ dist (x₀ j) (x₀ i) := by
    have small : ∀ a : ℝ, 0 < a → ∀ c : ℝ, 0 < c → ∀ᶠ g in 𝓝[>] (0 : ℝ), c * g ≤ a := by
      intro a ha c hc
      filter_upwards [(eventually_le_nhds (div_pos ha hc)).filter_mono nhdsWithin_le_nhds]
        with g hg
      rw [le_div_iff₀ hc] at hg
      linarith
    refine eventually_all.2 fun i => ?_
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (cell_isOpen P.s₀ P.q) (x₀ i) (h₀.2 i).1
    have hnuc : ∃ ε > 0, ∀ᶠ k in 𝒰, ∀ nm, ε ≤ ‖(S k).mol.pos nm - x₀ i‖ := by
      have := (h₀.2 i).2
      simp only [limNuc, Set.mem_ofPred_eq] at this
      push Not at this
      obtain ⟨ε, hε, h⟩ := this
      exact ⟨ε, hε, h⟩
    obtain ⟨ε, hε, hn⟩ := hnuc
    have hsep : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → 8 * g ≤ dist (x₀ j) (x₀ i) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      have : 0 < dist (x₀ j) (x₀ i) := dist_pos.2 fun h => hj (h₀.1 h)
      exact (small _ this 8 (by norm_num)).mono fun g hg _ => hg
    filter_upwards [small ρ hρ 4 (by norm_num), small ε hε 4 (by norm_num), hsep] with g h1 h2 h3
    exact ⟨(Metric.ball_subset_ball h1).trans hball, hn.mono fun k hk nm => h2.trans (hk nm), h3⟩
  obtain ⟨g, hg, hg0⟩ := (hg.and self_mem_nhdsWithin).exists
  have hg0 : 0 < g := hg0
  obtain ⟨δ, hδ, φ, hφ, hcs, hts, hsmall, hone, hzero⟩ := exists_bump hg0
  obtain ⟨r₁, C, hr₁, hr₁', hC, hmot⟩ := motions P
  refine ⟨min g (r₁ * δ / 4), lt_min hg0 (by positivity), ?_⟩
  intro i x x' hx hx' heq hseen
  by_contra hnot
  obtain ⟨r', hr', h0'⟩ := tendsto_of_not_seen hnot
  set r : ℝ := min g (r' / 2) with hrdef
  have hr : 0 < r := lt_min hg0 (half_pos hr')
  have hrg : r ≤ g := min_le_left _ _
  have hrr : r ≤ r' / 2 := min_le_right _ _
  -- the direction and the parameter of `x'`
  set v : E3 := x' i - x i with hv
  obtain ⟨e, he, hve⟩ : ∃ e : E3, ‖e‖ = 1 ∧ v = ‖v‖ • e := by
    by_cases h : v = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  set τ : ℝ := ‖v‖ / δ with hτ
  have hvr : ‖v‖ < r₁ * δ / 2 := by
    have h1 := Metric.mem_ball.1 (hx i)
    have h2 := Metric.mem_ball.1 (hx' i)
    have h3 := dist_triangle_right (x' i) (x i) (x₀ i)
    rw [dist_eq_norm (x' i) (x i), ← hv] at h3
    have := min_le_right g (r₁ * δ / 4)
    linarith
  have hτr : |τ| < r₁ := by
    rw [hτ, abs_of_nonneg (div_nonneg (norm_nonneg _) hδ.le), div_lt_iff₀ hδ]
    have : 0 < r₁ * δ := by positivity
    linarith
  set w : E3 → ℝ := fun y => φ (y - x₀ i) with hw
  set xt : ℝ → Fin m → E3 := fun t => Function.update x i (x i + (t * δ) • e) with hxt
  have hxt0 : xt 0 = x := by simp [hxt]
  have hxtτ : xt τ = x' := by
    have h1 : x i + (τ * δ) • e = x' i := by
      rw [hτ, div_mul_cancel₀ _ hδ.ne', ← hve, hv]; abel
    funext j
    by_cases hj : j = i
    · subst hj; simp [hxt, h1]
    · simp [hxt, hj, heq j hj]
  -- the good indices
  set good : ℕ → Prop := fun k => ∀ nm, 4 * g ≤ ‖(S k).mol.pos nm - x₀ i‖ with hgood
  have hgood_ev : ∀ᶠ k in 𝒰, good k := (hg i).2.1
  have hpush : ∀ k, good k → IsPush P.K (S k).mol w e := by
    intro k hk
    refine ⟨hφ.comp (contDiff_id.sub contDiff_const), hcs _, ?_, hsmall _, fun nm => ?_, he⟩
    · refine (hts _).trans (Set.Subset.trans ?_ (hg i).1)
      exact Metric.closedBall_subset_ball (by linarith)
    · exact hzero _ (by have := hk nm; linarith)
  -- the motion translates the ball of electron `i` and keeps the others
  have htrans : ∀ t : ℝ, ∀ j, ∀ z ∈ Metric.ball (x j) r,
      push w e t z = z + (if j = i then (t * δ) • e else 0) := by
    intro t j z hz
    have hzj : dist z (x₀ j) < 2 * g := by
      have h1 := Metric.mem_ball.1 hz
      have h2 := Metric.mem_ball.1 (hx j)
      have h3 := dist_triangle z (x j) (x₀ j)
      have := min_le_left g (r₁ * δ / 4)
      linarith
    unfold push
    by_cases hj : j = i
    · subst hj
      have : w z = δ := hone _ (by rw [← dist_eq_norm]; exact hzj.le)
      rw [ite_eq_left rfl, this]
    · have h8 := (hg i).2.2 j hj
      have h3 := dist_triangle_left (x₀ j) (x₀ i) z
      have : w z = 0 := hzero _ (by rw [← dist_eq_norm]; linarith)
      rw [ite_eq_right hj, this, mul_zero, zero_smul]
  have hxt_eq : ∀ t, (fun j => x j + (if j = i then (t * δ) • e else 0)) = xt t := by
    intro t; funext j
    by_cases hj : j = i
    · subst hj; simp [hxt]
    · simp [hxt, hj]
  -- the holomorphic approximation
  have hK : MeasurableSet P.K := (cell_isOpen _ _).measurableSet
  have hA : ∀ k, ∃ A : Sec ((S k).n + 2) →L[ℂ] Sec ((S k).n + 2), (∀ b, ‖A b‖ ≤ ‖b‖) ∧
      (∀ b, inner ℂ b (A b)
        = ((avg ((evt P.K x r ((S k).n + 2)).indicator fun _ => (1 : ℝ)) (wf b) : ℝ) : ℂ)) ∧
      ∀ b, ‖A b‖ ^ 2 = avg ((evt P.K x r ((S k).n + 2)).indicator fun _ => (1 : ℝ)) (wf b) :=
    fun k => mulOp_ind (measurableSet_evt hK x r _) fun π y => evt_perm x r π y
  choose A hAle hAinner hAsq using hA
  have hΦ : ∀ k, ∃ Φ : ℂ → Fin (S k).r → Sec ((S k).n + 2),
      (∀ a, DifferentiableOn ℂ (fun t => Φ t a) (Metric.ball 0 r₁)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∑ a, ‖Φ t a‖ ^ 2 ≤ C ^ 2) ∧
      (good k → ∀ t : ℝ, |t| < r₁ →
        ∑ a, ‖moved (push w e t) ((S k).ψ a).toL2 - Φ t a‖ ^ 2
          ≤ (C * ((S k).γ + (S k).ξ)) ^ 2) := by
    intro k
    by_cases hk : good k
    · obtain ⟨Φ, h1, h2, h3⟩ := hmot (S k) w e (hpush k hk)
      exact ⟨Φ, h1, h2, fun _ => h3⟩
    · refine ⟨fun _ _ => 0, fun _ => differentiableOn_const _, fun _ _ => ?_, fun h => absurd h hk⟩
      simpa using sq_nonneg C
  choose Φ hΦd hΦb hΦa using hΦ
  set G : ℕ → ℂ → ℂ := fun k t => ∑ a, inner ℂ (Φ k (conj t) a) (A k (Φ k t a)) with hG
  have hGp := fun k => differentiableOn_expect (A k) (hAle k) (Φ k) (hΦd k) (hΦb k)
  have hFG : ∀ t : ℝ, |t| < r₁ →
      Tendsto (fun k => ((prob S (xt t) r k : ℝ) : ℂ) - G k t) 𝒰 (𝓝 0) := by
    intro t ht
    have ht2 : |t| ≤ 1 / 2 := ht.le.trans hr₁'
    set ε : ℕ → ℝ := fun k => C * ((S k).γ + (S k).ξ) with hε
    have hεt : Tendsto (fun k => 2 * ε k + ε k ^ 2) 𝒰 (𝓝 0) := by
      have h1 : Tendsto ε 𝒰 (𝓝 0) := by
        have := ((hγ.add hξ).const_mul C).mono_left h𝒰
        simpa using this
      have := (h1.const_mul 2).add (h1.pow 2)
      simpa using this
    refine squeeze_zero_norm' ?_ hεt
    filter_upwards [hgood_ev] with k hk
    have hm : IsMotion P.K (push w e t) := push_motion (hpush k hk) ht2
    set η : Fin (S k).r → Sec ((S k).n + 2) := fun a => moved (push w e t) ((S k).ψ a).toL2 with hη
    have hF : prob S (xt t) r k = ∑ a, ‖A k (η a)‖ ^ 2 := by
      unfold prob Sit.mean
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 := avg_moved hm ((S k).ψ a).toL2
        (F := (evt P.K (xt t) r ((S k).n + 2)).indicator fun _ => (1 : ℝ))
        (measurable_const.indicator (measurableSet_evt hK _ _ _))
      rw [avg_toL2] at h1
      rw [hAsq, ← h1]
      congr 1
      funext y
      have h2 := evt_motion hm (htrans t) y
      rw [hxt_eq t] at h2
      by_cases hy : y ∈ evt P.K x r ((S k).n + 2)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h2.2 hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt h2.1 hy)]
    have hGr : G k t = ((∑ a, ‖A k (Φ k t a)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hG, Complex.conj_ofReal]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hAinner, hAsq]
    have hη1 : ∑ a, ‖η a‖ ^ 2 = 1 := by
      rw [← (S k).unit]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← norm_toL2_sq, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ,
        inner_moved hm]
    have hε0 : 0 ≤ ε k := mul_nonneg hC (add_nonneg (S k).γ0 (S k).ξ0)
    rw [hF, hGr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sum_sq_sub_le (A k) (hAle k) η (Φ k t) hε0 hη1 (hΦa k hk t ht)
  -- the probability vanishes near the parameter of `x'`
  have hnear : ∀ t, |t - τ| < r' / (2 * δ) → Tendsto (fun k => prob S (xt t) r k) 𝒰 (𝓝 0) := by
    intro t ht
    refine squeeze_zero (fun k => prob_nonneg _ _ _ _) (fun k => prob_mono S (fun j => ?_) k) h0'
    refine Metric.ball_subset_ball' ?_
    by_cases hj : j = i
    · subst hj
      have h1 : dist (xt t j) (x' j) = |t - τ| * δ := by
        rw [← hxtτ]
        simp only [hxt, Function.update_self]
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
          ← sub_mul, abs_mul, abs_of_pos hδ]
      have h2 : |t - τ| * δ < r' / 2 := by
        rw [lt_div_iff₀ (by positivity)] at ht
        linarith
      linarith
    · have h1 : xt t j = x' j := by
        simp only [hxt, Function.update_of_ne hj, heq j hj]
      rw [h1, dist_self, add_zero]
      linarith
  have key := transfer 𝒰 G (fun k t => prob S (xt t) r k) (sq_nonneg C) (fun k => (hGp k).1)
    (fun k => (hGp k).2) hFG hτr (η := r' / (2 * δ)) (by positivity) hnear
  simp only [hxt0] at key
  exact not_tendsto_of_seen hseen hr key

/-- One coordinate of a seen configuration can be moved to any other allowed point. -/
lemma seen_update {P : Par} (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (S : ℕ → Sit P)
    (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0)) (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0))
    {m : ℕ} {x : Fin m → E3} (hx : Admissible 𝒰 S x) (hs : Seen 𝒰 S x) (i : Fin m) {b : E3}
    (hbK : b ∈ P.K) (hbN : b ∉ limNuc 𝒰 fun k => (S k).mol) (hb : ∀ j, j ≠ i → b ≠ x j) :
    Admissible 𝒰 S (Function.update x i b) ∧ Seen 𝒰 S (Function.update x i b) := by
  set N := limNuc 𝒰 fun k => (S k).mol with hN
  set F : Set E3 := (P.K ∩ N) ∪ x '' {j | j ≠ i} with hF
  have hFfin : F.Finite :=
    (limNuc_finite 𝒰 S (cell_isBounded P.s₀ P.q)).union ((Set.toFinite _).image x)
  set Ω : Set E3 := P.K \ F with hΩ
  have hmem : ∀ z, z ∈ P.K → z ∉ N → (∀ j, j ≠ i → z ≠ x j) → z ∈ Ω := by
    refine fun z h1 h2 h3 => ⟨h1, ?_⟩
    rintro (h | ⟨j, hj, h⟩)
    · exact h2 h.2
    · exact h3 j hj h.symm
  have hadm : ∀ z ∈ Ω, Admissible 𝒰 S (Function.update x i z) := by
    intro z hz
    have h1 : z ∉ N := fun h => hz.2 (Or.inl ⟨hz.1, h⟩)
    have h2 : ∀ j, j ≠ i → x j ≠ z := fun j hj h => hz.2 (Or.inr ⟨j, hj, h⟩)
    constructor
    · intro a c hac
      by_cases ha : a = i <;> by_cases hc : c = i
      · rw [ha, hc]
      · subst ha
        rw [Function.update_self, Function.update_of_ne hc] at hac
        exact absurd hac.symm (h2 c hc)
      · subst hc
        rw [Function.update_self, Function.update_of_ne ha] at hac
        exact absurd hac (h2 a ha)
      · rw [Function.update_of_ne ha, Function.update_of_ne hc] at hac
        exact hx.1 hac
    · intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ⟨hz.1, h1⟩
      · rw [Function.update_of_ne hj]; exact hx.2 j
  have hpre : IsPreconnected Ω :=
    isPreconnected_diff_finite (cell_isOpen _ _) (cell_convex _ _) hFfin
  have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.1 hpre
  have hloc : IsLocallyConstant fun z : Ω => Seen 𝒰 S (Function.update x i z.1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z₀ => ?_
    obtain ⟨e₀, he₀, hstep⟩ :=
      local_step 𝒰 h𝒰 S hγ hξ (Function.update x i z₀.1) (hadm _ z₀.2)
    filter_upwards [Metric.ball_mem_nhds z₀ he₀] with z hz
    have h1 : ∀ w : E3, dist w z₀.1 < e₀ → ∀ j,
        Function.update x i w j ∈ Metric.ball (Function.update x i z₀.1 j) e₀ := by
      intro w hw j
      by_cases hj : j = i
      · subst hj; simpa using hw
      · simpa [Function.update_of_ne hj] using he₀
    have h2 : ∀ w w' : E3, ∀ j, j ≠ i →
        Function.update x i w' j = Function.update x i w j := by
      intro w w' j hj
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hz' : dist z.1 z₀.1 < e₀ := hz
    have h0 : dist z₀.1 z₀.1 < e₀ := by simpa using he₀
    exact propext ⟨hstep i (Function.update x i z.1) (Function.update x i z₀.1) (h1 z.1 hz')
      (h1 z₀.1 h0) (h2 z.1 z₀.1), hstep i (Function.update x i z₀.1) (Function.update x i z.1)
      (h1 z₀.1 h0) (h1 z.1 hz') (h2 z₀.1 z.1)⟩
  have hxi : x i ∈ Ω := hmem _ (hx.2 i).1 (hx.2 i).2 fun j hj h => hj (hx.1 h.symm)
  have hbΩ : b ∈ Ω := hmem _ hbK hbN hb
  refine ⟨hadm _ hbΩ, ?_⟩
  have := hloc.apply_eq_of_preconnectedSpace ⟨b, hbΩ⟩ ⟨x i, hxi⟩
  simp only [Function.update_eq_self] at this
  exact Eq.mpr this hs

/-- All coordinates of a seen configuration can be moved, if the new points are different from the
old ones. -/
lemma seen_of_disjoint {P : Par} (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (S : ℕ → Sit P) (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0))
    (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0)) {m : ℕ} {x x' : Fin m → E3}
    (hx : Admissible 𝒰 S x) (hs : Seen 𝒰 S x) (hx' : Admissible 𝒰 S x')
    (hd : ∀ i j, x' i ≠ x j) : Seen 𝒰 S x' := by
  set y : ℕ → Fin m → E3 := fun k i => if i.val < k then x' i else x i with hy
  have key : ∀ k ≤ m, Admissible 𝒰 S (y k) ∧ Seen 𝒰 S (y k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : y 0 = x := by funext i; simp [hy]
      rw [this]; exact ⟨hx, hs⟩
    | succ k ih =>
      intro hk
      obtain ⟨ha, hsk⟩ := ih (by omega)
      have hkm : k < m := by omega
      have e : y (k + 1) = Function.update (y k) ⟨k, hkm⟩ (x' ⟨k, hkm⟩) := by
        funext i
        by_cases hi : i = ⟨k, hkm⟩
        · subst hi; simp [hy]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          have h2 : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp only [hy, h2]
      rw [e]
      refine seen_update 𝒰 h𝒰 S hγ hξ ha hsk _ (hx'.2 _).1 (hx'.2 _).2 fun j hj => ?_
      simp only [hy]
      split_ifs
      · exact fun h => hj (hx'.1 h).symm
      · exact hd _ _
  have e : y m = x' := by funext i; simp [hy, i.isLt]
  exact e ▸ (key m le_rfl).2

/-- The points of `B(0, 10ρ)` are allowed. -/
lemma allowed_of_norm_lt {P : Par} (𝒰 : Ultrafilter ℕ) (S : ℕ → Sit P) {z : E3}
    (hz : ‖z‖ < 10 * P.ρ) : z ∈ P.K ∧ z ∉ limNuc 𝒰 fun k => (S k).mol := by
  refine ⟨P.ball (mem_ball_zero_iff.2 hz), fun h => ?_⟩
  obtain ⟨k, m, hm⟩ := (h (10 * P.ρ - ‖z‖) (by linarith)).exists
  have h1 := (S k).free m
  have h2 := norm_le_norm_sub_add ((S k).mol.pos m) z
  linarith

/-- A seen configuration can be moved to any distinct points in `B(0, 10ρ)`. -/
lemma seen_anywhere {P : Par} (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (S : ℕ → Sit P) (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0))
    (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0)) {m : ℕ} {x x' : Fin m → E3}
    (hx : Admissible 𝒰 S x) (hs : Seen 𝒰 S x) (hinj : Function.Injective x')
    (hx' : ∀ i, ‖x' i‖ < 10 * P.ρ) : Seen 𝒰 S x' := by
  have hρ := P.ρ0
  -- a third configuration, different from both
  have hinf : (Metric.ball (0 : E3) (10 * P.ρ)).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun j : ℕ => (10 * P.ρ / ((j : ℝ) + 2)) • (EuclideanSpace.single 0 1 : E3)) ?_ ?_
    · intro a b hab
      have h1 := congrArg norm hab
      simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity),
        div_eq_div_iff (by positivity) (by positivity)] at h1
      have h2 : (a : ℝ) = b :=
        add_right_cancel (mul_left_cancel₀ (show (10 * P.ρ) ≠ 0 by positivity) h1).symm
      exact_mod_cast h2
    · intro j
      rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
  have hinf' := hinf.sdiff ((Set.finite_range x).union (Set.finite_range x'))
  set f := hinf'.natEmbedding
  set z : Fin m → E3 := fun i => (f i.val).1 with hz
  have hzinj : Function.Injective z := fun a b h =>
    Fin.ext (f.injective (Subtype.ext h))
  have hzn : ∀ i, ‖z i‖ < 10 * P.ρ := fun i => mem_ball_zero_iff.1 (f i.val).2.1
  have hzx : ∀ i j, z i ≠ x j := fun i j h => (f i.val).2.2 (Or.inl ⟨j, h.symm⟩)
  have hzx' : ∀ i j, z i ≠ x' j := fun i j h => (f i.val).2.2 (Or.inr ⟨j, h.symm⟩)
  have haz : Admissible 𝒰 S z := ⟨hzinj, fun i => allowed_of_norm_lt 𝒰 S (hzn i)⟩
  have hax' : Admissible 𝒰 S x' := ⟨hinj, fun i => allowed_of_norm_lt 𝒰 S (hx' i)⟩
  have h1 := seen_of_disjoint 𝒰 h𝒰 S hγ hξ hx hs haz hzx
  exact seen_of_disjoint 𝒰 h𝒰 S hγ hξ haz h1 hax' fun i j h => hzx' j i h.symm

/-- The positions of the pair and its spectators for the event `ℰ`. -/
def pairEvt (ρ d : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {y | ‖(1 / 2 : ℝ) • (y 0 + y 1)‖ < ρ ∧ d / 2 < ‖y 0 - y 1‖ ∧ ‖y 0 - y 1‖ < d ∧
    ∀ a : Fin n, 6 * ρ ≤ ‖y a.succ.succ‖}

/-- The event `ℰ` in the positions of the electrons. -/
lemma toPair_image (ρ d : ℝ) (n : ℕ) :
    {x : Pos (n + 2) | ∃ z ∈ isolated ρ d n, toPair z = x} = pairEvt ρ d n := by
  ext y
  constructor
  · rintro ⟨z, ⟨h1, h2, h3, h4⟩, rfl⟩
    have e0 : toPair z 0 = z 1 + (1 / 2 : ℝ) • z 0 := rfl
    have e1 : toPair z 1 = z 1 - (1 / 2 : ℝ) • z 0 := rfl
    have es : ∀ a : Fin n, toPair z a.succ.succ = z a.succ.succ := fun a => by
      simp [toPair]
    have hc : (1 / 2 : ℝ) • (toPair z 0 + toPair z 1) = z 1 := by
      rw [e0, e1]; module
    have hr : toPair z 0 - toPair z 1 = z 0 := by
      rw [e0, e1]; module
    refine ⟨?_, ?_, ?_, fun a => ?_⟩
    · rw [hc]; exact h1
    · rw [hr]; exact h2
    · rw [hr]; exact h3
    · rw [es]; exact h4 a
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Fin.cons (y 0 - y 1) (Fin.cons ((1 / 2 : ℝ) • (y 0 + y 1)) fun a => y a.succ.succ),
      ⟨h1, h2, h3, fun a => h4 a⟩, ?_⟩
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) j
    · show (1 / 2 : ℝ) • (y 0 + y 1) + (1 / 2 : ℝ) • (y 0 - y 1) = y 0
      module
    · show (1 / 2 : ℝ) • (y 0 + y 1) - (1 / 2 : ℝ) • (y 0 - y 1) = y 1
      module
    · simp [toPair]

/-- The event `ℰ` is measurable. -/
lemma measurableSet_isolated (ρ d : ℝ) (n : ℕ) : MeasurableSet (isolated ρ d n) := by
  have e : isolated ρ d n = {z : Pos (n + 2) | ‖z 1‖ < ρ} ∩ {z | d / 2 < ‖z 0‖} ∩
      {z | ‖z 0‖ < d} ∩ ⋂ a : Fin n, {z : Pos (n + 2) | 6 * ρ ≤ ‖z a.succ.succ‖} := by
    ext z; simp [isolated, spec, and_assoc]
  rw [e]
  refine (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    (MeasurableSet.iInter fun a => measurableSet_le (by fun_prop) (by fun_prop))

/-- The same event in the positions of the electrons is measurable. -/
lemma measurableSet_pairEvt (ρ d : ℝ) (n : ℕ) : MeasurableSet (pairEvt ρ d n) := by
  have e : pairEvt ρ d n = {y : Pos (n + 2) | ‖(1 / 2 : ℝ) • (y 0 + y 1)‖ < ρ} ∩
      {y | d / 2 < ‖y 0 - y 1‖} ∩ {y | ‖y 0 - y 1‖ < d} ∩
      ⋂ a : Fin n, {y : Pos (n + 2) | 6 * ρ ≤ ‖y a.succ.succ‖} := by
    ext z; simp [pairEvt, and_assoc]
  rw [e]
  refine (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    (MeasurableSet.iInter fun a => measurableSet_le (by fun_prop) (by fun_prop))

/-- If exactly the listed electrons are in `K`, the others are not. -/
lemma not_mem_of_cnt {K : Set E3} {m n : ℕ} {y : Pos n} (hc : cnt K y = m) {e : Fin m → Fin n}
    (he : Function.Injective e) (hK : ∀ i, y (e i) ∈ K) {k : Fin n} (hk : ∀ i, e i ≠ k) :
    y k ∉ K := by
  intro hmem
  have h1 : ∑ j ∈ insert k (Finset.univ.image e), K.indicator (fun _ => (1 : ℝ)) (y j)
      ≤ cnt K y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 : k ∉ Finset.univ.image e := by
    simpa using hk
  rw [Finset.sum_insert h2, Finset.sum_image fun a _ b _ h => he h, hc] at h1
  simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (hK _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  linarith

end IsolatedAux

open IsolatedAux in
/-- Lemma 10.1: the isolated pair has probability bounded below along `𝒰`. -/
theorem exists_isolated {P : Par} (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (S : ℕ → Sit P)
    (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0)) (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0))
    (h : ∀ k, 2 ≤ (S k).mean (cnt P.K)) {d : ℝ} (d0 : 0 < d) (d1 : d < P.ρ / 2) :
    ∃ p > 0, ∀ᶠ k in 𝒰, p ≤ mass (S k).amp (isolated P.ρ d (S k).n) := by
  have hρ := P.ρ0
  obtain ⟨m, x, hm, hx, hs⟩ := exists_seen 𝒰 S h
  -- the final configuration: a pair near the centre, the others in a shell
  set e : E3 := EuclideanSpace.single 0 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set c : Fin m → ℝ := fun i => if i.val = 0 then 3 * d / 8 else if i.val = 1 then -(3 * d / 8)
    else 6 * P.ρ + 4 * P.ρ * i.val / (m + 1) with hc
  set x' : Fin m → E3 := fun i => c i • e with hx'
  have hnorm : ∀ i, ‖x' i‖ = |c i| := fun i => by
    rw [hx', norm_smul, hen, mul_one, Real.norm_eq_abs]
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  set q : ℝ := 4 * P.ρ / (m + 1) with hq
  have hq0 : 0 < q := by positivity
  have hbig : ∀ i : Fin m, 2 ≤ i.val → c i = 6 * P.ρ + q * i.val ∧
      6 * P.ρ + q * 2 ≤ c i ∧ c i + q ≤ 10 * P.ρ := by
    intro i hi
    have h1 : c i = 6 * P.ρ + q * i.val := by
      simp only [hc, ite_eq_right (show i.val ≠ 0 by omega), ite_eq_right (show i.val ≠ 1 by
        omega), hq]
      ring
    have h2 : (2 : ℝ) ≤ i.val := by exact_mod_cast hi
    have h3 : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    have h4 : q * (m + 1) = 4 * P.ρ := by
      rw [hq]; exact div_mul_cancel₀ _ hm1.ne'
    refine ⟨h1, ?_, ?_⟩
    · rw [h1]; nlinarith
    · rw [h1]
      have : q * ((i.val : ℝ) + 1) ≤ q * (m + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hq0.le
      nlinarith
  have hc0 : ∀ i : Fin m, i.val = 0 → c i = 3 * d / 8 := fun i hi => by simp [hc, hi]
  have hc1 : ∀ i : Fin m, i.val = 1 → c i = -(3 * d / 8) := fun i hi => by simp [hc, hi]
  have hlt : ∀ i, |c i| < 10 * P.ρ := by
    intro i
    rcases (show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega) with hi | hi | hi
    · rw [hc0 i hi, abs_of_pos (by positivity)]; linarith
    · rw [hc1 i hi, abs_neg, abs_of_pos (by positivity)]; linarith
    · obtain ⟨-, h2, h3⟩ := hbig i hi
      rw [abs_of_pos (by linarith)]; linarith
  have hcinj : Function.Injective c := by
    intro i j hij
    apply Fin.ext
    rcases (show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega) with hi | hi | hi <;>
      rcases (show j.val = 0 ∨ j.val = 1 ∨ 2 ≤ j.val by omega) with hj | hj | hj
    all_goals try omega
    · rw [hc0 i hi, hc1 j hj] at hij; linarith
    · rw [hc0 i hi] at hij; have := (hbig j hj).2.1; linarith
    · rw [hc1 i hi, hc0 j hj] at hij; linarith
    · rw [hc1 i hi] at hij; have := (hbig j hj).2.1; linarith
    · rw [hc0 j hj] at hij; have := (hbig i hi).2.1; linarith
    · rw [hc1 j hj] at hij; have := (hbig i hi).2.1; linarith
    · rw [(hbig i hi).1, (hbig j hj).1] at hij
      have := mul_left_cancel₀ hq0.ne' (add_left_cancel hij)
      exact_mod_cast this
  have hinj : Function.Injective x' := by
    intro i j hij
    have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at hen; exact zero_ne_one hen
    exact hcinj (smul_left_injective ℝ he0 hij)
  have hseen : Seen 𝒰 S x' :=
    seen_anywhere 𝒰 h𝒰 S hγ hξ hx hs hinj fun i => (hnorm i).trans_lt (hlt i)
  set r : ℝ := min (d / 16) q with hr
  have hr0 : 0 < r := lt_min (by positivity) hq0
  have hrd : r ≤ d / 16 := min_le_left _ _
  have hrq : r ≤ q := min_le_right _ _
  obtain ⟨p, hp, hev⟩ := hseen r hr0
  refine ⟨p, hp, hev.mono fun k hk => hk.trans ?_⟩
  have hK : MeasurableSet P.K := (cell_isOpen _ _).measurableSet
  rw [mass_amp (S k) (measurableSet_isolated _ _ _), toPair_image]
  unfold Sit.mean
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine avg_le_pairs _ (measurableSet_evt hK _ _ _) (measurableSet_pairEvt _ _ _) ?_
  rintro y ⟨hcnt, f, hf, hball⟩
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  have hnear : ∀ i, ‖y (f i) - x' i‖ < r := fun i => mem_ball_iff_norm.1 (hball i)
  have hinK : ∀ i, y (f i) ∈ P.K := by
    intro i
    refine P.ball (mem_ball_zero_iff.2 ?_)
    have h1 := norm_le_norm_sub_add (y (f i)) (x' i)
    have h2 := hnear i
    rw [hnorm] at h1
    rcases (show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega) with hi | hi | hi
    · rw [hc0 i hi, abs_of_pos (by positivity)] at h1; linarith
    · rw [hc1 i hi, abs_neg, abs_of_pos (by positivity)] at h1; linarith
    · obtain ⟨-, h3, h4⟩ := hbig i hi
      rw [abs_of_pos (by linarith)] at h1
      linarith
  refine ⟨f i0, f i1, fun h => h01 (hf h), fun π hπ0 hπ1 => ?_⟩
  have h0 := hnear i0
  have h1 := hnear i1
  have hx0 : x' i0 = (3 * d / 8) • e := by simp only [hx', hc0 i0 rfl]
  have hx1 : x' i1 = -((3 * d / 8) • e) := by simp only [hx', hc1 i1 rfl, neg_smul]
  rw [hx0] at h0
  rw [hx1, sub_neg_eq_add] at h1
  have hde : ‖(3 * d / 4) • e‖ = 3 * d / 4 := by
    rw [norm_smul, hen, mul_one, Real.norm_of_nonneg (by positivity)]
  have hdiff : ‖y (f i0) - y (f i1) - (3 * d / 4) • e‖ < 2 * r := by
    have : y (f i0) - y (f i1) - (3 * d / 4) • e
        = (y (f i0) - (3 * d / 8) • e) - (y (f i1) + (3 * d / 8) • e) := by
      module
    rw [this]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hsum : ‖y (f i0) + y (f i1)‖ < 2 * r := by
    have : y (f i0) + y (f i1)
        = (y (f i0) - (3 * d / 8) • e) + (y (f i1) + (3 * d / 8) • e) := by
      module
    rw [this]
    exact (norm_add_le _ _).trans_lt (by linarith)
  show _ ∧ _ ∧ _ ∧ _
  simp only [Function.comp_apply, hπ0, hπ1]
  refine ⟨?_, ?_, ?_, fun b => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · have := norm_le_norm_sub_add ((3 * d / 4) • e) (y (f i0) - y (f i1))
    rw [hde, norm_sub_rev] at this
    linarith
  · have := norm_le_norm_sub_add (y (f i0) - y (f i1)) ((3 * d / 4) • e)
    rw [hde] at this
    linarith
  · set k' : Fin ((S k).n + 2) := π b.succ.succ with hk'
    have hne0 : f i0 ≠ k' := by
      intro h
      rw [← hπ0] at h
      exact (Fin.succ_ne_zero b.succ) (π.injective h).symm
    have hne1 : f i1 ≠ k' := by
      intro h
      rw [← hπ1] at h
      have h' := π.injective h
      rw [← Fin.succ_zero_eq_one, Fin.succ_inj] at h'
      exact (Fin.succ_ne_zero b) h'.symm
    by_cases hr' : ∃ i, f i = k'
    · obtain ⟨i, hi⟩ := hr'
      have hi2 : 2 ≤ i.val := by
        rcases (show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega) with h2 | h2 | h2
        · exact absurd hi (by rw [show i = i0 from Fin.ext h2]; exact hne0)
        · exact absurd hi (by rw [show i = i1 from Fin.ext h2]; exact hne1)
        · exact h2
      obtain ⟨-, h3, -⟩ := hbig i hi2
      have h4 := norm_le_norm_sub_add (x' i) (y (f i))
      rw [hnorm, norm_sub_rev, abs_of_pos (by linarith), hi] at h4
      have h5 := hnear i
      rw [hi] at h5
      linarith
    · have h2 := not_mem_of_cnt hcnt hf hinK (k := k') fun i hi => hr' ⟨i, hi⟩
      have h3 : 10 * P.ρ ≤ ‖y k'‖ := by
        refine not_lt.1 fun h => h2 (P.ball (mem_ball_zero_iff.2 h))
      linarith

end Results.Wall
