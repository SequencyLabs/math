import Results.Wall.Defs

/-! Package A38: motions `y ↦ y + t v(y)` and the expansion of their Jacobian. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.LiftAux

/-- What is used of the one-electron field: smooth and zero outside `B(0, R)`. -/
structure Field3 (R : ℝ) (v : E3 → E3) : Prop where
  smooth : ContDiff ℝ ∞ v
  off : ∀ y, R ≤ ‖y‖ → v y = 0

/-- The motion `y ↦ y + t v(y)`. -/
def mot (v : E3 → E3) (t : ℝ) (y : E3) : E3 := y + t • v y

/-- The field and its derivative are bounded. -/
theorem Field3.bounds {R : ℝ} {v : E3 → E3} (h : Field3 R v) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ y, ‖v y‖ ≤ L) ∧ ∀ y, ‖fderiv ℝ v y‖ ≤ L := by
  have hc : HasCompactSupport v := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun y hy => h.off y ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact hy.le
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous h.smooth.continuous
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (h.smooth.continuous_fderiv (by simp))
  refine ⟨max (max A B) 0, le_max_right _ _, fun y => ?_, fun y => ?_⟩
  · exact (hA y).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hB y).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The derivative of the motion. -/
theorem hasFDerivAt_mot {R : ℝ} {v : E3 → E3} (h : Field3 R v) (t : ℝ) (y : E3) :
    HasFDerivAt (mot v t) (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ v y) y :=
  (hasFDerivAt_id y).add
    ((h.smooth.differentiable (by simp) y).hasFDerivAt.const_smul t)

/-- For small `t` the map `y ↦ y + t v(y)` is a motion. -/
theorem isMotion_mot {R : ℝ} {v : E3 → E3} (h : Field3 R v) {L : ℝ}
    (hL : ∀ y, ‖fderiv ℝ v y‖ ≤ L) {t : ℝ} (ht : |t| * L ≤ 1 / 2) :
    IsMotion (Metric.ball 0 R) (mot v t) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip : ∀ x y : E3, ‖v x - v y‖ ≤ L * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h.smooth.differentiable (by simp) z) (fun z _ => hL z) (Set.mem_univ y)
      (Set.mem_univ x)
  have hsmall : ∀ x y : E3, ‖t • v x - t • v y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hlip x y) (abs_nonneg t)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  refine ⟨contDiff_id.add (h.smooth.const_smul t), ⟨fun x y hxy => ?_, fun z => ?_⟩,
    fun y => ?_, fun y hy => ?_⟩
  · have e : x - y = t • v y - t • v x := by
      have : x + t • v x = y + t • v y := hxy
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    have h1 : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
      conv_lhs => rw [e]
      rw [norm_sub_rev x y]
      exact hsmall y x
    have h2 : ‖x - y‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  · have hc : ContractingWith (1 / 2) fun y => z - t • v y := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev x y]
      simpa using hsmall y x
    refine ⟨hc.fixedPoint _, ?_⟩
    have h1 : z - t • v (hc.fixedPoint _) = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    change hc.fixedPoint _ + t • v (hc.fixedPoint _) = z
    exact (sub_eq_iff_eq_add.1 h1).symm
  · rw [(hasFDerivAt_mot h t y).fderiv]
    intro h0
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h0
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h1.ne'
    have h2 : u + t • fderiv ℝ v y u = 0 := hu
    have h3 : ‖u‖ ≤ 1 / 2 * ‖u‖ := by
      have e : u = -(t • fderiv ℝ v y u) := eq_neg_of_add_eq_zero_left h2
      conv_lhs => rw [e]
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (((fderiv ℝ v y).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hL y) (norm_nonneg _))) (abs_nonneg t)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    exact hu0 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  · have : R ≤ ‖y‖ := by simpa using hy
    simp [mot, h.off y this]

/-- The trace of a linear map of `ℝ³`. -/
def tr3 (A : E3 →L[ℝ] E3) : ℝ := LinearMap.trace ℝ E3 (A : E3 →ₗ[ℝ] E3)

/-- `det (1 + t A) = 1 + t tr A + O(t²)`, uniformly for bounded `A`. -/
theorem det_expand {L : ℝ} (hL : 0 ≤ L) (A : E3 →L[ℝ] E3) (hA : ‖A‖ ≤ L) :
    |tr3 A| ≤ 3 * L ∧ ∀ t : ℝ, |t| ≤ 1 →
      |(ContinuousLinearMap.id ℝ E3 + t • A).det - 1 - t * tr3 A|
        ≤ t ^ 2 * (6 * L ^ 2 + 6 * L ^ 3) := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  set M := LinearMap.toMatrix b b (A : E3 →ₗ[ℝ] E3) with hM
  have hent : ∀ i j, |M i j| ≤ L := by
    intro i j
    have e : M i j = (A (EuclideanSpace.single j (1 : ℝ))) i := by
      simp [hM, hb, LinearMap.toMatrix_apply]
    rw [e, ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ i).trans ((A.le_opNorm _).trans ?_)
    simpa using hA
  have htr : tr3 A = M 0 0 + M 1 1 + M 2 2 := by
    rw [tr3, LinearMap.trace_eq_matrix_trace ℝ b, ← hM, Matrix.trace_fin_three]
  have hdet : ∀ t : ℝ, (ContinuousLinearMap.id ℝ E3 + t • A).det = (1 + t • M).det := by
    intro t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    change LinearMap.toMatrix b b (LinearMap.id + t • (A : E3 →ₗ[ℝ] E3)) = _
    rw [map_add, map_smul, LinearMap.toMatrix_id, hM]
  have prod2 : ∀ i j k l, |M i j * M k l| ≤ L ^ 2 := fun i j k l => by
    rw [abs_mul, sq]
    exact mul_le_mul (hent _ _) (hent _ _) (abs_nonneg _) hL
  have prod3 : ∀ i j k l p q, |M i j * M k l * M p q| ≤ L ^ 3 := fun i j k l p q => by
    rw [abs_mul, pow_succ]
    exact mul_le_mul (prod2 _ _ _ _) (hent _ _) (abs_nonneg _) (sq_nonneg _)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [htr]
    have h0 := abs_le.1 (hent 0 0)
    have h1 := abs_le.1 (hent 1 1)
    have h2 := abs_le.1 (hent 2 2)
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  set e2 := M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0
    + M 1 1 * M 2 2 - M 1 2 * M 2 1 with he2
  have he3 : M.det = M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2
      + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 :=
    Matrix.det_fin_three M
  have b2 : |e2| ≤ 6 * L ^ 2 := by
    have h1 := abs_le.1 (prod2 0 0 1 1)
    have h2 := abs_le.1 (prod2 0 1 1 0)
    have h3 := abs_le.1 (prod2 0 0 2 2)
    have h4 := abs_le.1 (prod2 0 2 2 0)
    have h5 := abs_le.1 (prod2 1 1 2 2)
    have h6 := abs_le.1 (prod2 1 2 2 1)
    rw [he2, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2]
  have b3 : |M.det| ≤ 6 * L ^ 3 := by
    have h1 := abs_le.1 (prod3 0 0 1 1 2 2)
    have h2 := abs_le.1 (prod3 0 0 1 2 2 1)
    have h3 := abs_le.1 (prod3 0 1 1 0 2 2)
    have h4 := abs_le.1 (prod3 0 1 1 2 2 0)
    have h5 := abs_le.1 (prod3 0 2 1 0 2 1)
    have h6 := abs_le.1 (prod3 0 2 1 1 2 0)
    rw [he3, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2]
  have expand : (1 + t • M).det - 1 - t * tr3 A = t ^ 2 * (e2 + t * M.det) := by
    rw [htr, he3, Matrix.det_fin_three]
    simp [he2]
    ring
  rw [hdet, expand, abs_mul, abs_pow, sq_abs]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add b2 ?_)) (sq_nonneg _)
  rw [abs_mul]
  exact (mul_le_mul ht b3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The Jacobian `|det (1 + t A)|^{1/2}` to first order. -/
theorem sqrt_det_expand {L : ℝ} (hL : 0 ≤ L) : ∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ K ∧
    ∀ A : E3 →L[ℝ] E3, ‖A‖ ≤ L → ∀ t : ℝ, |t| ≤ t₀ →
      |Real.sqrt |(ContinuousLinearMap.id ℝ E3 + t • A).det| - 1 - t * (tr3 A / 2)|
        ≤ K * t ^ 2 := by
  set B := 3 * L + 6 * L ^ 2 + 6 * L ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  set t₀ := (2 * B + 1)⁻¹ with ht₀
  have h0 : 0 < t₀ := inv_pos.2 (by linarith)
  have h1 : t₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : t₀ * B ≤ 1 / 2 := by
    rw [ht₀, inv_mul_le_iff₀ (by linarith)]
    linarith
  refine ⟨t₀, 6 * L ^ 2 + 6 * L ^ 3 + 9 * L ^ 2 / 4, h0, h1, by positivity, ?_⟩
  intro A hA t ht
  obtain ⟨htr, hd⟩ := det_expand hL A hA
  have ht1 : |t| ≤ 1 := ht.trans h1
  have hd' := hd t ht1
  set d := (ContinuousLinearMap.id ℝ E3 + t • A).det with hdd
  set τ := tr3 A with hτ
  have htB : |t| * B ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht hB0).trans h2
  have htτ : |t * τ| ≤ 1 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (htr.trans ?_) (abs_nonneg _)).trans htB
    rw [hB]
    nlinarith [pow_nonneg hL 2, pow_nonneg hL 3]
  have hd1 : |d - 1| ≤ 1 / 2 := by
    have ht2 : t ^ 2 ≤ |t| := by
      rw [← sq_abs, sq]
      exact (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)).trans_eq (mul_one _)
    have h3 : |d - 1| ≤ |t * τ| + t ^ 2 * (6 * L ^ 2 + 6 * L ^ 3) := by
      have := abs_add_le (d - 1 - t * τ) (t * τ)
      rw [sub_add_cancel] at this
      linarith
    refine h3.trans (le_trans ?_ htB)
    rw [abs_mul, hB]
    have h4 := mul_le_mul_of_nonneg_left htr (abs_nonneg t)
    have h5 := mul_le_mul_of_nonneg_right ht2 (show 0 ≤ 6 * L ^ 2 + 6 * L ^ 3 by positivity)
    nlinarith
  have hdpos : 1 / 2 ≤ d := by
    have := (abs_le.1 hd1).1
    linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ d)]
  set q := Real.sqrt d with hq
  have hq2 : q ^ 2 = d := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : 1 / 2 ≤ q := by nlinarith
  have hden : 1 ≤ q + (1 + t * (τ / 2)) := by
    have := (abs_le.1 htτ).1
    linarith
  have key : |(q - 1 - t * (τ / 2)) * (q + (1 + t * (τ / 2)))|
      ≤ (6 * L ^ 2 + 6 * L ^ 3 + 9 * L ^ 2 / 4) * t ^ 2 := by
    have e : (q - 1 - t * (τ / 2)) * (q + (1 + t * (τ / 2)))
        = (d - 1 - t * τ) - t ^ 2 * (τ ^ 2 / 4) := by
      rw [← hq2]
      ring
    have hτ2 : τ ^ 2 ≤ 9 * L ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) htr 2
      rw [sq_abs] at this
      linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ t ^ 2 * (τ ^ 2 / 4) by positivity)]
    nlinarith [sq_nonneg t]
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ q + (1 + t * (τ / 2)))] at key
  exact (le_mul_of_one_le_right (abs_nonneg _) hden).trans key

/-- Two first-order expansions multiply. -/
theorem prod_expand {x y α β t K K' A B : ℝ} (ht : |t| ≤ 1) (hx : |x - 1 - t * α| ≤ K * t ^ 2)
    (hy : |y - 1 - t * β| ≤ K' * t ^ 2) (hα : |α| ≤ A) (hβ : |β| ≤ B) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    |x * y - 1 - t * (α + β)| ≤ (K + K' + A * B + A * K' + B * K + K * K') * t ^ 2 := by
  set e := x - 1 - t * α with he
  set f := y - 1 - t * β with hf
  have hA : 0 ≤ A := (abs_nonneg _).trans hα
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have ex : x = 1 + t * α + e := by rw [he]; ring
  have ey : y = 1 + t * β + f := by rw [hf]; ring
  have key : x * y - 1 - t * (α + β)
      = e + f + t ^ 2 * (α * β) + (t * α) * f + (t * β) * e + e * f := by
    rw [ex, ey]
    ring
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg _
  have ht21 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ht
  have b1 : |t ^ 2 * (α * β)| ≤ A * B * t ^ 2 := by
    rw [abs_mul, abs_of_nonneg ht2, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hα hβ (abs_nonneg _) hA) ht2
  have b2 : |t * α * f| ≤ A * K' * t ^ 2 := by
    rw [abs_mul, abs_mul, mul_assoc A]
    refine mul_le_mul ?_ hy (abs_nonneg _) hA
    exact (mul_le_mul ht hα (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b3 : |t * β * e| ≤ B * K * t ^ 2 := by
    rw [abs_mul, abs_mul, mul_assoc B]
    refine mul_le_mul ?_ hx (abs_nonneg _) hB
    exact (mul_le_mul ht hβ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b4 : |e * f| ≤ K * K' * t ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hK ht2)).trans ?_
    have h5 : K * t ^ 2 ≤ K := by
      exact (mul_le_mul_of_nonneg_left ht21 hK).trans_eq (mul_one _)
    calc K * t ^ 2 * (K' * t ^ 2) ≤ K * (K' * t ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (mul_nonneg hK' ht2)
      _ = K * K' * t ^ 2 := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hx hy)) b1)) b2)) b3)) b4).trans (le_of_eq ?_)
  ring

/-- The product of the Jacobians of all electrons to first order. -/
theorem jac_prod_expand {R : ℝ} {v : E3 → E3} (h : Field3 R v) (n : ℕ) :
    ∃ t₀ K M : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ K ∧ 0 ≤ M ∧
      (∀ y : Pos n, |∑ a, tr3 (fderiv ℝ v (y a)) / 2| ≤ M) ∧
      ∀ y : Pos n, ∀ t : ℝ, |t| ≤ t₀ →
        |(∏ a, jac (mot v t) (y a)) - 1 - t * ∑ a, tr3 (fderiv ℝ v (y a)) / 2|
          ≤ K * t ^ 2 := by
  obtain ⟨L, hL0, -, hL⟩ := h.bounds
  obtain ⟨t₀, K, ht0, ht1, hK0, hK⟩ := sqrt_det_expand hL0
  have hτ : ∀ z : E3, |tr3 (fderiv ℝ v z) / 2| ≤ 3 * L / 2 := fun z => by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (det_expand hL0 _ (hL z)).1 zero_le_two
  have hone : ∀ z : E3, ∀ t : ℝ, |t| ≤ t₀ →
      |jac (mot v t) z - 1 - t * (tr3 (fderiv ℝ v z) / 2)| ≤ K * t ^ 2 := fun z t ht => by
    rw [jac, (hasFDerivAt_mot h t z).fderiv]
    exact hK _ (hL z) t ht
  have hsum : ∀ (s : Finset (Fin n)) (y : Pos n),
      |∑ a ∈ s, tr3 (fderiv ℝ v (y a)) / 2| ≤ s.card * (3 * L / 2) := fun s y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun a _ => hτ (y a)
  have main : ∀ s : Finset (Fin n), ∃ K' : ℝ, 0 ≤ K' ∧ ∀ y : Pos n, ∀ t : ℝ, |t| ≤ t₀ →
      |(∏ a ∈ s, jac (mot v t) (y a)) - 1 - t * ∑ a ∈ s, tr3 (fderiv ℝ v (y a)) / 2|
        ≤ K' * t ^ 2 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, fun y t _ => by simp⟩
    | insert a s ha ih =>
      obtain ⟨K', hK', ih⟩ := ih
      refine ⟨K + K' + 3 * L / 2 * (s.card * (3 * L / 2)) + 3 * L / 2 * K'
        + s.card * (3 * L / 2) * K + K * K', by positivity, fun y t ht => ?_⟩
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact prod_expand (ht.trans ht1) (hone (y a) t ht) (ih y t ht) (hτ (y a)) (hsum s y)
        hK0 hK'
  obtain ⟨K', hK', hm⟩ := main Finset.univ
  exact ⟨t₀, K', _, ht0, ht1, hK', by positivity, fun y => hsum Finset.univ y, hm⟩

end Results.Wall.LiftAux
