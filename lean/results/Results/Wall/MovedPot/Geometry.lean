import Results.Wall.MovedPot.Terms
import Results.Wall.MovedPot.Form

/-! Package A35, helper: facts on the window, the displacement and the local quantities. -/

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate ContDiff
open D69N (E3 Pos Spin Wavefn Molecule H1State coulomb)

noncomputable section

namespace Results.Wall.MovedPot

/-- A displacement function of Section 8 has the properties used here. -/
theorem disp_of_push {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3}
    (h : IsPush U mol w e) : Disp mol w e := by
  have hd : Differentiable ℝ w := h.smooth.differentiable (by simp)
  have hl : LipschitzWith 1 w := by
    refine lipschitzWith_of_nnNorm_fderiv_le hd fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, ← norm_iteratedFDeriv_one]
    exact h.small 1 (by norm_num) x
  refine ⟨h.smooth.continuous.measurable, fun y z => ?_, h.nuc, h.unit⟩
  simpa [dist_eq_norm] using hl.dist_le_mul y z

/-- The cell of the window is measurable. -/
theorem measurableSet_K (P : Par) : MeasurableSet P.K := by
  have e : P.K = ⋂ a : Fin 3, {y : E3 | P.q a < y a ∧ y a < P.q a + P.s₀} := by
    ext y
    simp [Par.K, cell]
  rw [e]
  refine MeasurableSet.iInter fun a => ?_
  have hc : Measurable fun y : E3 => y a := by fun_prop
  exact (measurableSet_lt measurable_const hc).inter (measurableSet_lt hc measurable_const)

/-- The cell of the window lies in the ball `D`. -/
theorem K_subset_D (P : Par) : P.K ⊆ P.D := by
  intro y hy
  have h0 : (0 : E3) ∈ cell P.s₀ P.q :=
    P.ball (Metric.mem_ball_self (by linarith [P.ρ0]))
  have hs := P.s1
  have hya : ∀ a, |y a| ≤ P.s₀ := fun a => by
    have h1 := hy a
    have h2 := h0 a
    simp only [PiLp.zero_apply] at h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hn : ‖y‖ ^ 2 ≤ (2 * P.s₀) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h : ∀ a, ‖y a‖ ^ 2 ≤ P.s₀ ^ 2 := fun a => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hya a) 2
    nlinarith [h 0, h 1, h 2]
  have hn' : ‖y‖ ≤ 2 * P.s₀ := le_of_sq_le_sq hn (by linarith)
  rw [Par.D, mem_ball_zero_iff, Par.R]
  linarith

/-- The cell of the window is bounded. -/
theorem isBounded_K (P : Par) : Bornology.IsBounded P.K :=
  Metric.isBounded_ball.subset (K_subset_D P)

/-- The local quantity of the cell is bounded by those of the ball. -/
theorem loc_le (P : Par) {n : ℕ} (Φ : H1State n) :
    kinOn P.K Φ + avg (cnt P.K) Φ.ψ
      ≤ kinOn P.D Φ + avg (fun x => cnt P.D x ^ 2) Φ.ψ := by
  have hsub := K_subset_D P
  have hind : ∀ y : E3, P.K.indicator (fun _ => (1 : ℝ)) y
      ≤ P.D.indicator (fun _ => (1 : ℝ)) y := fun y =>
    Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) y
  have h0 : ∀ (U : Set E3) (y : E3), 0 ≤ U.indicator (fun _ => (1 : ℝ)) y := fun U y =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have h1 : ∀ (U : Set E3) (y : E3), U.indicator (fun _ => (1 : ℝ)) y ≤ 1 := fun U y =>
    Set.indicator_le_self' (fun _ _ => zero_le_one) y
  have hDm : MeasurableSet P.D := measurableSet_ball
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun a _ => ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      mul_nonneg (h0 _ _) (sq_nonneg _)) ?_ (Filter.Eventually.of_forall fun x =>
      mul_le_mul_of_nonneg_right (hind _) (sq_nonneg _))
    refine (Φ.grad_memLp j a s).norm.integrable_sq.mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · have hm : Measurable fun x : Pos n => P.D.indicator (fun _ => (1 : ℝ)) (x j) :=
        (measurable_const.indicator hDm).comp (measurable_pi_apply j)
      exact hm.aestronglyMeasurable.mul ((Φ.grad_memLp j a s).aestronglyMeasurable.norm.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (h0 _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (h1 _ _)
  · refine Finset.sum_le_sum fun s _ => ?_
    have hc0 : ∀ (U : Set E3) (x : Pos n), 0 ≤ cnt U x := fun U x =>
      Finset.sum_nonneg fun i _ => h0 _ _
    have hcn : ∀ x : Pos n, cnt P.D x ≤ n := fun x =>
      (Finset.sum_le_sum fun i _ => h1 P.D (x i)).trans (by simp)
    have hcnt : ∀ x : Pos n, cnt P.K x ≤ cnt P.D x ^ 2 := fun x => by
      have h2 : cnt P.K x ≤ cnt P.D x := Finset.sum_le_sum fun i _ => hind _
      refine h2.trans ?_
      -- `cnt` is a natural number
      have hN : ∃ k : ℕ, cnt P.D x = k := by
        classical
        refine ⟨(Finset.univ.filter fun i => x i ∈ P.D).card, ?_⟩
        rw [cnt, Finset.card_filter]
        push_cast
        exact Finset.sum_congr rfl fun i _ => by rw [Set.indicator_apply]
      obtain ⟨k, hk⟩ := hN
      rw [hk]
      exact_mod_cast Nat.le_self_pow two_ne_zero k
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      mul_nonneg (hc0 _ _) (sq_nonneg _)) ?_ (Filter.Eventually.of_forall fun x =>
      mul_le_mul_of_nonneg_right (hcnt x) (sq_nonneg _))
    refine ((Φ.ψ_memLp s).norm.integrable_sq.const_mul ((n : ℝ) ^ 2)).mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · have hm : Measurable fun x : Pos n => cnt P.D x ^ 2 := by
        refine (Finset.measurable_sum _ fun i _ => ?_).pow_const 2
        exact (measurable_const.indicator hDm).comp (measurable_pi_apply i)
      exact hm.aestronglyMeasurable.mul ((Φ.ψ_memLp s).aestronglyMeasurable.norm.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc0 _ _) (hcn x) 2) (sq_nonneg _)

/-- The local quantities are nonnegative. -/
theorem local_nonneg (U : Set E3) {n : ℕ} (Φ : H1State n) :
    0 ≤ kinOn U Φ ∧ 0 ≤ avg (cnt U) Φ.ψ ∧ 0 ≤ avg (fun x => cnt U x ^ 2) Φ.ψ := by
  have h0 : ∀ y : E3, 0 ≤ U.indicator (fun _ => (1 : ℝ)) y := fun y =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) y
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
      integral_nonneg fun x => mul_nonneg (h0 _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
      mul_nonneg (Finset.sum_nonneg fun i _ => h0 _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `V |Φ|²` of the displaced potential is integrable. -/
theorem integrable_pot {N : ℕ} {mol : Molecule} {w : E3 → ℝ} {e : E3} (h : Disp mol w e)
    {τ : E3} (hτ : ‖τ‖ ≤ 1 / 2) (Φ : H1State N) (s : Spin N) :
    Integrable fun x => pot mol w τ x * ‖Φ.ψ s x‖ ^ 2 := by
  refine (((isFormWeight_Wt mol N).integrable Φ s).const_mul 2).mono' ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact (measurable_pot h.meas τ).aestronglyMeasurable.mul
      ((Φ.ψ_memLp s).aestronglyMeasurable.norm.pow 2)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖Φ.ψ s x‖), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_pot_le h hτ x) (sq_nonneg _)

/-- The diagonal of the family on the real axis. -/
theorem Afam_diag {N : ℕ} {mol : Molecule} {w : E3 → ℝ} {e : E3} (h : Disp mol w e) {t : ℝ}
    (ht : |t| ≤ 1 / 4) (Φ : H1State N) :
    Afam h N (t : ℂ) Φ.toForm Φ.toForm = ((avg (pot mol w (t • e)) Φ.ψ : ℝ) : ℂ) := by
  rw [Afam_toForm, avg, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [cpot_real h ht, D69N.conj_mul_self_eq, ← Complex.ofReal_mul]

end Results.Wall.MovedPot
