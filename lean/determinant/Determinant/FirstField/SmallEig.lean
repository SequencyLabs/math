/-
The smallest eigenvalue of `∑ c_i g_i g_iᵀ` is at least `κ N`, with a probability close to one.
-/
module

public import Determinant.FirstField.Resolvent
public import Determinant.FirstField.Tails
public import Determinant.Nets

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal Topology

namespace Determinant.First

variable {N n : ℕ} {σ : ℝ} {lam : Fin n → ℝ}

/-- `∑ c_i g_i g_iᵀ ≥ κ N`. -/
def Coer (κ : ℝ) (lam : Fin n → ℝ) (G : Mat N n) : Prop :=
  ∀ x : Vec N, κ * N * ‖x‖ ^ 2 ≤ ∑ i, cw lam i * ⟪col i G, x⟫_ℝ ^ 2

/-- The event is measurable. -/
theorem measurableSet_coer (κ : ℝ) (lam : Fin n → ℝ) :
    MeasurableSet {G : Mat N n | Coer κ lam G} := by
  refine IsClosed.measurableSet ?_
  simp only [Coer, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)

/-- The linear map `x ↦ (√c_i ⟪g_i, x⟫)_i`. -/
def half (c : Fin n → ℝ) (G : Mat N n) : Vec N →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => √(c i) * ⟪col i G, x⟫_ℝ
      map_add' := fun _ _ => by ext; simp [inner_add_right, mul_add]
      map_smul' := fun _ _ => by ext; simp [real_inner_smul_right]; ring }

/-- The square of the norm is the quadratic form of `A`. -/
theorem norm_half_sq {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (G : Mat N n) (x : Vec N) :
    ‖half c G x‖ ^ 2 = ∑ i, c i * ⟪col i G, x⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (√(c i) * ⟪col i G, x⟫_ℝ) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (hc i)]

/-- The law of `(⟪g_i, y⟫)_i` for a unit vector `y`. -/
theorem prob_row {y : Vec N} (hy : ‖y‖ = 1) (c : Fin n → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    stdGaussian (Mat N n) {G | ∑ i, c i * ⟪col i G, y⟫_ℝ ^ 2 ∈ S} =
      stdGaussian (Vec n) {g | ∑ i, c i * g i ^ 2 ∈ S} := by
  have hm : MeasurableSet {g : Vec n | ∑ i, c i * g i ^ 2 ∈ S} :=
    (by fun_prop : Measurable fun g : Vec n => ∑ i, c i * g i ^ 2) hS
  rw [← map_row (n := n) hy, Measure.map_apply (row y).continuous.measurable hm]
  simp only [Set.preimage_ofPred_eq, row_apply, real_inner_comm y]

/-- The probability that the smallest eigenvalue is small. -/
theorem prob_not_coer_le (h : Adm σ N lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1) {s : ℝ} (hs : 1 ≤ s) :
    stdGaussian (Mat N n) {G | ¬ Coer (1 / (4 * s)) lam G} ≤
      ENNReal.ofReal ((6 * Real.exp (-(7 / 2))) ^ N +
        (3 / (√(σ / (4 * s)) / 8) * Real.exp 1 * (1 + s) ^ (-((1 + σ) / 2))) ^ N) := by
  have hs0 : 0 < s := by linarith
  have hc := h.cw_nonneg hσ
  set θ := √(σ / (4 * s)) / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have : √(σ / (4 * s)) ≤ 1 := by
      rw [Real.sqrt_le_iff, one_pow, div_le_one (by positivity)]
      exact ⟨zero_le_one, by linarith⟩
    rw [hθ]; linarith
  obtain ⟨s₁, hs₁, hcard₁, hnet₁⟩ := exists_net_sphere (Vec N) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  obtain ⟨s₂, hs₂, hcard₂, hnet₂⟩ := exists_net_sphere (Vec N) hθ0 hθ1
  rw [finrank_euclideanSpace_fin] at hcard₁ hcard₂
  have hsub : {G : Mat N n | ¬ Coer (1 / (4 * s)) lam G} ⊆
      (⋃ y ∈ s₁, {G | 16 * N / σ ≤ ∑ i, cw lam i * ⟪col i G, y⟫_ℝ ^ 2}) ∪
        ⋃ y ∈ s₂, {G | ∑ i, cw lam i * ⟪col i G, y⟫_ℝ ^ 2 ≤ N / s} := by
    intro G hG
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le,
      exists_prop, not_and] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine hG fun x => ?_
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have hT1 : ∀ y ∈ s₁, ‖half (cw lam) G y‖ ≤ 4 * √(N / σ) := by
      intro y hy
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_half_sq hc, mul_pow, Real.sq_sqrt (by positivity)]
      refine (h1 y hy).le.trans_eq (by ring)
    have hT := norm_le_of_net (half (cw lam) G) (by positivity) hnet₁ hT1
    have hr2 : √(N / (4 * s)) ^ 2 = N / (4 * s) := Real.sq_sqrt (by positivity)
    have hT2 : ∀ y ∈ s₂, 2 * √(N / (4 * s)) ≤ ‖half (cw lam) G y‖ := by
      intro y hy
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_half_sq hc, mul_pow, hr2]
      refine le_trans (le_of_eq ?_) (h2 y hy).le
      field_simp
      ring
    have hMr : 2 * (4 * √(N / σ)) * θ ≤ √(N / (4 * s)) := by
      have : √(N / (4 * s)) = √(N / σ) * √(σ / (4 * s)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp
      rw [this, hθ]
      exact le_of_eq (by ring)
    have := le_norm_of_net (half (cw lam) G) hT (by positivity) hMr hnet₂ hT2 x
    rw [← norm_half_sq hc]
    calc 1 / (4 * s) * N * ‖x‖ ^ 2 = (√(N / (4 * s)) * ‖x‖) ^ 2 := by
          rw [mul_pow, hr2]; ring
      _ ≤ _ := by gcongr
  have hP1 : ∀ y ∈ s₁, stdGaussian (Mat N n)
      {G | 16 * N / σ ≤ ∑ i, cw lam i * ⟪col i G, y⟫_ℝ ^ 2} ≤
        ENNReal.ofReal (Real.exp (-(7 / 2)) ^ N) := by
    intro y hy
    refine (prob_row (hs₁ y hy) (cw lam) (S := Set.Ici (16 * N / σ)) measurableSet_Ici).trans_le ?_
    refine (upper_tail h hσ _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 2
    field_simp
    ring
  have hP2 : ∀ y ∈ s₂, stdGaussian (Mat N n)
      {G | ∑ i, cw lam i * ⟪col i G, y⟫_ℝ ^ 2 ≤ N / s} ≤
        ENNReal.ofReal ((Real.exp 1 * (1 + s) ^ (-((1 + σ) / 2))) ^ N) := by
    intro y hy
    refine (prob_row (hs₂ y hy) (cw lam) (S := Set.Iic (N / s)) measurableSet_Iic).trans_le ?_
    refine (lower_tail h hσ hs0 _).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul, Real.rpow_mul (by positivity), Real.rpow_natCast]
    congr 3
    field_simp
  have hU : ∀ (t : Finset (Vec N)) (E : Vec N → Set (Mat N n)) (a p : ℝ), 0 ≤ p →
      (t.card : ℝ) ≤ a ^ N → (∀ y ∈ t, stdGaussian (Mat N n) (E y) ≤ ENNReal.ofReal (p ^ N)) →
      stdGaussian (Mat N n) (⋃ y ∈ t, E y) ≤ ENNReal.ofReal ((a * p) ^ N) := by
    intro t E a p hp hcard hE
    refine (measure_biUnion_finset_le t E).trans ((Finset.sum_le_sum hE).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_pow]
    gcongr
  have ha0 : 0 ≤ 6 * Real.exp (-(7 / 2)) := by positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine hU s₁ _ 6 _ (by positivity) (hcard₁.trans_eq (by norm_num)) hP1
  · rw [mul_assoc]
    exact hU s₂ _ _ _ (by positivity) hcard₂ hP2

/-- The smallest eigenvalue is at least `κ N`, outside an event whose probability tends to zero. -/
theorem small_eig (hσ : 0 < σ) (hσ1 : σ ≤ 1) : ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam →
      stdGaussian (Mat N n) {G | ¬ Coer κ lam G} ≤ ENNReal.ofReal ε := by
  have hlim : Tendsto (fun s : ℝ => 48 * Real.exp 1 / √σ * (1 + s) ^ (-(σ / 2))) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_neg_atTop (half_pos hσ)
    have h2 := (h1.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul
      (48 * Real.exp 1 / √σ)
    simpa using h2
  obtain ⟨s, hs, hs1⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop 1)).exists
  have hs0 : 0 < s := by linarith
  refine ⟨1 / (4 * s), by positivity, fun ε hε => ?_⟩
  set r := 3 / (√(σ / (4 * s)) / 8) * Real.exp 1 * (1 + s) ^ (-((1 + σ) / 2)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hsq : √(σ / (4 * s)) = √σ / (2 * √s) := by
      rw [Real.sqrt_div hσ.le, Real.sqrt_mul (by norm_num)]
      congr 2
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : √s * (1 + s) ^ (-((1 + σ) / 2)) ≤ (1 + s) ^ (-(σ / 2)) := by
      calc √s * (1 + s) ^ (-((1 + σ) / 2))
          ≤ (1 + s) ^ (1 / 2 : ℝ) * (1 + s) ^ (-((1 + σ) / 2)) := by
            rw [Real.sqrt_eq_rpow]; gcongr; linarith
        _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have h2 : r = 48 * Real.exp 1 / √σ * (√s * (1 + s) ^ (-((1 + σ) / 2))) := by
      rw [hr, hsq]; field_simp; ring
    rw [h2]
    have h3 : 48 * Real.exp 1 / √σ * (√s * (1 + s) ^ (-((1 + σ) / 2))) ≤
        48 * Real.exp 1 / √σ * (1 + s) ^ (-(σ / 2)) := by gcongr
    linarith
  have ha0 : 0 ≤ 6 * Real.exp (-(7 / 2)) := by positivity
  have ha1 : 6 * Real.exp (-(7 / 2)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (7 / 4 : ℝ) + 1 ≤ Real.exp (7 / 4) := Real.add_one_le_exp _
    have h2 : Real.exp (7 / 2) = Real.exp (7 / 4) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]; nlinarith
  have hlim2 := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rw [add_zero] at hlim2
  filter_upwards [hlim2.eventually (gt_mem_nhds hε)] with N hN n lam hlam
  exact (prob_not_coer_le hlam hσ hσ1 hs1).trans (ENNReal.ofReal_le_ofReal hN.le)

end Determinant.First
