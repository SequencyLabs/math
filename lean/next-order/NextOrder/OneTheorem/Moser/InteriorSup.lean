module

public import NextOrder.OneTheorem.Moser.HeatKernel

/-!
# The gradient on the half ball

Package F2.  `N1 z = ∑_i |∂_i z|`.  Assume `|Δz| ≤ c (g + N1 z)` on the unit ball.  Then

  `N1 z ≤ A (∫_B |∇z| + g)` on the ball of radius `1/2` (`F2.sup_est`).

Proof. Let `m` be the maximum of `(1-|x|)^d N1 z(x)` on the closed ball, attained at `x₀`, and
`δ = 1-|x₀|`.  Use the representation of `∂_j z(x₀)` with `S = ε δ`.  On the ball `B(x₀,S)` one has
`N1 z ≤ m (δ/2)^{-d}`.  So `m ≤ A ε^{-d} ∫|∇z| + A g + A ε m`, and a small `ε` gives the bound.

No mean value of `z` and no substitution `v = a^{1/2} z` is needed, because the representation
is applied to `∂_j z`, and `∫ |∇z|` is known.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.F2

variable {d : ℕ}

/-- `∑_i |∂_i z|`. -/
def N1 (z : Pos d → ℝ) (x : Pos d) : ℝ := ∑ i, |pd i z x|

theorem N1_nonneg (z : Pos d → ℝ) (x : Pos d) : 0 ≤ N1 z x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_pd_le_N1 (z : Pos d → ℝ) (x : Pos d) (i : Fin d) : |pd i z x| ≤ N1 z x :=
  Finset.single_le_sum (f := fun i => |pd i z x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem continuous_N1 {z : Pos d → ℝ} (hz : ContDiff ℝ ∞ z) : Continuous (N1 z) :=
  continuous_finsetSum _ fun i _ => (smooth_pd hz i).continuous.abs

theorem norm_fderiv_le_N1 (z : Pos d → ℝ) (x : Pos d) : ‖fderiv ℝ z x‖ ≤ N1 z x :=
  norm_le_sum_norm _

/-- The substitution `y ↦ x + S y`. -/
theorem integral_shift (g : Pos d → ℝ) (x : Pos d) {S : ℝ} (hS : 0 < S) :
    ∫ y, g (x + S • y) = (S ^ d)⁻¹ * ∫ y, g y := by
  have h := Measure.integral_comp_smul (volume : Measure (Pos d)) (fun y => g (x + y)) S
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul,
    integral_add_left_eq_self] at h
  exact h

theorem integrable_shift {g : Pos d → ℝ} (hg : Integrable g) (x : Pos d) {S : ℝ} (hS : 0 < S) :
    Integrable fun y => g (x + S • y) :=
  (hg.comp_add_left x).comp_smul hS.ne'

theorem Ker.exists_bound {φ : Pos d → ℝ} (h : Ker φ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |φ y| ≤ K := by
  obtain ⟨K, hK⟩ := h.smooth.continuous.bounded_above_of_compact_support h.hcs
  exact ⟨K, (norm_nonneg _).trans (hK 0), hK⟩

/-- The mean over a ball of radius `S` in terms of the integral over the unit ball. -/
theorem mean_le {G : Pos d → ℝ} (hG : Ker G) {K : ℝ} (hK : ∀ y, |G y| ≤ K) {z : Pos d → ℝ}
    (hz : ContDiff ℝ ∞ z) {x : Pos d} {S : ℝ} (hS : 0 < S) (hx : ‖x‖ + S < 1) (j : Fin d) :
    |∫ y, pd j z (x + S • y) * G y| ≤
      K * (S ^ d)⁻¹ * ∫ y in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ z y‖ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set g : Pos d → ℝ := (Metric.ball (0 : Pos d) 1).indicator fun y => ‖fderiv ℝ z y‖ with hg
  have hc : Continuous fun y => ‖fderiv ℝ z y‖ := (hz.continuous_fderiv (by simp)).norm
  have hgi : Integrable g := (integrable_indicator_iff measurableSet_ball).2
    ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall)
  have hg0 : ∀ y, 0 ≤ g y := fun y => indicator_nonneg (fun _ _ => norm_nonneg _) y
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_shift hgi x hS).const_mul K)
    (.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · have h1 : x + S • y ∈ Metric.ball (0 : Pos d) 1 := by
        rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hx)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS]
        nlinarith [norm_nonneg y]
      rw [hg, indicator_of_mem h1, mul_comm]
      exact mul_le_mul (hK y) (abs_pd_le z j _) (abs_nonneg _) hK0
    · rw [hG.zero y hy, abs_zero, mul_zero]
      exact mul_nonneg hK0 (hg0 _)
  · rw [integral_const_mul, integral_shift g x hS, integral_indicator measurableSet_ball, mul_assoc]

/-- The term with `Δz` in the representation of `∂_j z`. -/
theorem lap_term_le {φ : Pos d → ℝ} (hφ : Ker φ) {F : Pos d → ℝ} {x : Pos d} {S B : ℝ}
    (hS : 0 ≤ S) (hB : ∀ w, ‖w‖ ≤ ‖x‖ + S → |F w| ≤ B) :
    |∫ s in (0 : ℝ)..S, ∫ y, F (x + s • y) * φ y| ≤ S * B * ∫ y, |φ y| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := S)
    (f := fun s => ∫ y, F (x + s • y) * φ y) (C := B * ∫ y, |φ y|) fun s hs => by
      rw [uIoc_of_le hS] at hs
      refine hφ.bound fun y hy => hB _ ?_
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      nlinarith [norm_nonneg y, hs.1, hs.2]
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hS] at h
  linarith

/-- **The gradient on the half ball**, if `|Δz| ≤ c (g + ∑|∂_i z|)` on the unit ball. -/
theorem sup_est (hd : 1 ≤ d) {c : ℝ} (hc : 0 ≤ c) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ z : Pos d → ℝ, ContDiff ℝ ∞ z → ∀ g : ℝ, 0 ≤ g →
    (∀ x, ‖x‖ < 1 → |lap z x| ≤ c * (g + N1 z x)) → ∀ x, ‖x‖ ≤ 1 / 2 →
      N1 z x ≤ A * ((∫ y in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ z y‖) + g) := by
  obtain ⟨G, H, hG, hH, h1, hGH⟩ := exists_ker (d := d) hd
  obtain ⟨K, hK0, hK⟩ := hG.exists_bound
  set k : ℝ := ∑ j, ∫ y, |pd j H y| with hk
  have hk0 : 0 ≤ k := Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  set q : ℝ := c * 2 ^ d * k with hq
  have hq0 : 0 ≤ q := by positivity
  set ε : ℝ := 1 / (2 * (1 + q)) with hε
  have hε0 : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεq : ε * q ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨2 ^ d * (2 * (d * K * (ε ^ d)⁻¹ + c * k)), by positivity, ?_⟩
  intro z hz g hg hP x hx
  set I : ℝ := ∫ y in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ z y‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y => norm_nonneg _
  have hcQ : Continuous fun x : Pos d => (1 - ‖x‖) ^ d * N1 z x :=
    ((continuous_const.sub continuous_norm).pow d).mul (continuous_N1 hz)
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : Pos d) 1).exists_isMaxOn
    ⟨0, by simp⟩ hcQ.continuousOn
  set m : ℝ := (1 - ‖x₀‖) ^ d * N1 z x₀ with hm
  have hM : ∀ y : Pos d, ‖y‖ ≤ 1 → (1 - ‖y‖) ^ d * N1 z y ≤ m := fun y hy =>
    hmax (by simpa using hy)
  have hx₀1 : ‖x₀‖ ≤ 1 := by simpa using hx₀
  have hm0 : 0 ≤ m := mul_nonneg (pow_nonneg (by linarith) d) (N1_nonneg _ _)
  -- the bound of the maximum
  have hmle : m ≤ 2 * (d * K * (ε ^ d)⁻¹ + c * k) * (I + g) := by
    rcases hx₀1.eq_or_lt with h0 | h0
    · have : m = 0 := by rw [hm, h0, sub_self, zero_pow (by omega), zero_mul]
      rw [this]; positivity
    set δ : ℝ := 1 - ‖x₀‖ with hδ
    have hδ0 : 0 < δ := by linarith
    have hδ1 : δ ≤ 1 := by linarith [norm_nonneg x₀]
    set S : ℝ := ε * δ with hS
    have hS0 : 0 < S := by positivity
    have hS2 : S ≤ δ / 2 := by nlinarith
    have hF : ∀ w : Pos d, ‖w‖ ≤ ‖x₀‖ + S → |lap z w| ≤ c * (g + m * (2 ^ d * (δ ^ d)⁻¹)) := by
      intro w hw
      refine (hP w (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hc)
      have h2 : (δ / 2) ^ d * N1 z w ≤ m :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) d)
          (N1_nonneg _ _)).trans (hM w (by linarith))
      have h3 : N1 z w ≤ m / (δ / 2) ^ d := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h4 : m / (δ / 2) ^ d = m * (2 ^ d * (δ ^ d)⁻¹) := by
        rw [div_pow]; field_simp
      linarith
    have hj : ∀ j, |pd j z x₀| ≤ K * (S ^ d)⁻¹ * I +
        S * (c * (g + m * (2 ^ d * (δ ^ d)⁻¹))) * ∫ y, |pd j H y| := fun j => by
      rw [rep_pd hG hH h1 hGH hz x₀ S j]
      exact (abs_add_le _ _).trans (add_le_add
        (mean_le hG hK hz hS0 (by linarith) j) (lap_term_le (hH.pd j) hS0.le hF))
    have hN : N1 z x₀ ≤ d * (K * (S ^ d)⁻¹ * I) +
        S * (c * (g + m * (2 ^ d * (δ ^ d)⁻¹))) * k := by
      refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
    have hδd : 0 < δ ^ d := by positivity
    have hδd1 : δ ^ d ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have h5 : m ≤ δ ^ d * (d * (K * (S ^ d)⁻¹ * I) +
        S * (c * (g + m * (2 ^ d * (δ ^ d)⁻¹))) * k) := mul_le_mul_of_nonneg_left hN hδd.le
    have h6 : δ ^ d * (d * (K * (S ^ d)⁻¹ * I) +
        S * (c * (g + m * (2 ^ d * (δ ^ d)⁻¹))) * k) =
        d * K * (ε ^ d)⁻¹ * I + (δ ^ d * S) * (c * k * g) + S * (m * q) := by
      rw [hS, mul_pow, hq]; field_simp; ring
    have h7 : (δ ^ d * S) * (c * k * g) ≤ 1 * (c * k * g) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    have h8 : S * (m * q) ≤ ε * (m * q) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    have h9 : ε * (m * q) ≤ m / 2 := by nlinarith
    have h10 : 0 ≤ d * K * (ε ^ d)⁻¹ * g := by positivity
    have h11 : 0 ≤ c * k * I := by positivity
    nlinarith
  have h2 : (1 / 2 : ℝ) ^ d * N1 z x ≤ m :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) d)
      (N1_nonneg _ _)).trans (hM x (by linarith))
  have h3 : N1 z x ≤ 2 ^ d * m := by
    have e : (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d * N1 z x) = N1 z x := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [← e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc N1 z x ≤ 2 ^ d * m := h3
    _ ≤ 2 ^ d * (2 * (d * K * (ε ^ d)⁻¹ + c * k) * (I + g)) := by gcongr
    _ = _ := by ring

/-! ## Integrals of squares -/

/-- The Cauchy-Schwarz inequality `(∫ g)² ≤ μ(Ω) ∫ g²`. -/
theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Integrable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, g x ^ 2 ∂μ := by
  set I := ∫ x, g x ∂μ
  set V := μ.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have h0 : 0 ≤ ∫ x, (V * g x - I) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (V * g x - I) ^ 2 = V ^ 2 * g x ^ 2 - 2 * V * I * g x + I ^ 2 := fun x => by ring
  simp only [e] at h0
  rw [integral_add (f := fun x => V ^ 2 * g x ^ 2 - 2 * V * I * g x) (g := fun _ => I ^ 2)
    ((hg2.const_mul _).sub (hg.const_mul _)) (integrable_const _),
    integral_sub (hg2.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, ← hV] at h0
  rcases hV0.eq_or_lt with h | h
  · have hμ : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (hV ▸ h.symm)
    simp [I, hμ]
  · have h1 : 0 ≤ V * (V * (∫ x, g x ^ 2 ∂μ) - I ^ 2) := by nlinarith
    have h2 := nonneg_of_mul_nonneg_right h1 h
    linarith

/-- `∫_B |∇z| ≤ |B|^{1/2} (∫_B |∇z|²)^{1/2}` for the unit ball. -/
theorem integral_norm_le {z : Pos d → ℝ} (hz : ContDiff ℝ 1 z) :
    ∫ y in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ z y‖ ≤
      √(volume.real (Metric.ball (0 : Pos d) 1)) *
        √(∫ x in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ z x‖ ^ 2) := by
  have hc : Continuous fun y => ‖fderiv ℝ z y‖ := (hz.continuous_fderiv (by simp)).norm
  have hi : ∀ f : Pos d → ℝ, Continuous f → IntegrableOn f (Metric.ball (0 : Pos d) 1) :=
    fun f hf => (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have h := sq_integral_le (hi _ hc) (hi _ (hc.pow 2))
  rw [← Real.sqrt_mul measureReal_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  simpa [Measure.real] using h

end NextOrder.OneTheorem.Upper.F2
