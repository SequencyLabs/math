/-
Second variation of the functional at a minimiser.
-/
module

public import Determinant.Rounding.Reduce.Functional

/-!
# Second variation

A minimiser `M` of `roundPsi` on `feas n N` has `Tr (M - M²) ≤ 48` (`trace_slack_le_of_min`):
otherwise the points `M ± s Z`, `Z` a direction, are in `feas n N` for small `s`, and the sum of the
values of `roundPsi` at these points is smaller than the value at `M` times their number.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Determinant.Rounding

variable {n : ℕ} {Ω : Type}

/-- The eigenvalues of `M - M²`. -/
def ex (lam : Fin n → ℝ) (k : Fin n) : ℝ := lam k * (1 - lam k)

/-- The factor `1 - lam k - lam l`. -/
def eth (lam : Fin n → ℝ) (k l : Fin n) : ℝ := 1 - lam k - lam l

/-- The point `M + s Z`, where `Z` is the direction of the pair `z`. -/
def stepMat (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (s : ℝ)
    (z : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  M + s • dirMat v (√(ex lam z.1) * √(ex lam z.2)) z.1 z.2

/-- Bound for the inverse square root. -/
theorem div_sqrt_sub_le {V u R : ℝ} (hV : 48 ≤ V) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hR : 0 ≤ R) :
    R / √(V - u) ≤ R / √V * (1 + 3 / 4 * (u / V)) := by
  have hV0 : 0 < V := by linarith
  have hW0 : 0 < V - u := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = u / V := ⟨_, rfl⟩
  have htV : u = t * V := by rw [ht]; field_simp
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1 / 48 := by
    rw [ht, div_le_iff₀ hV0]; linarith
  rw [← ht]
  have h1 : √V ≤ (1 + 3 / 4 * t) * √(V - u) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hW0.le, htV]
    have h2 : 1 ≤ (1 + 3 / 4 * t) ^ 2 * (1 - t) := by
      nlinarith [mul_nonneg t0 (show 0 ≤ 1 / 48 - t by linarith), mul_nonneg t0 t0,
        mul_nonneg (mul_nonneg t0 t0) (show 0 ≤ 1 / 48 - t by linarith)]
    calc V = 1 * V := (one_mul V).symm
      _ ≤ ((1 + 3 / 4 * t) ^ 2 * (1 - t)) * V := mul_le_mul_of_nonneg_right h2 hV0.le
      _ = _ := by ring
  have hs := Real.sqrt_pos.mpr hV0
  have hs' := Real.sqrt_pos.mpr hW0
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hs' hs]
  calc R * √V ≤ R * ((1 + 3 / 4 * t) * √(V - u)) := mul_le_mul_of_nonneg_left h1 hR
    _ = _ := by ring

/-- **The linear functional of `M - M²` over the square root of the trace.** -/
theorem sum_div_sqrt_le {x w : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hx4 : ∀ k, x k ≤ 1 / 4)
    (hw : ∀ k, 0 ≤ w k) {V P s : ℝ} (hV : ∑ k, x k = V) (hV48 : 48 ≤ V) (hP : cP x w = P)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {f g : Fin n × Fin n → ℝ}
    (hf : ∀ z ∈ pairs n, f z + g z = 2 * P - 2 * s ^ 2 * cBe x w z.1 z.2)
    (hf0 : ∀ z ∈ pairs n, 0 ≤ f z + g z) :
    ∑ z ∈ pairs n, (f z / √(V - s ^ 2 * cTau x z.1 z.2) + g z / √(V - s ^ 2 * cTau x z.1 z.2)) ≤
      (pairs n).card * (2 * (P / √V)) := by
  have hV0 : 0 < V := by linarith
  have hsV := Real.sqrt_pos.mpr hV0
  have hP0 : 0 ≤ P := hP ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (hw k)
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs1
  have h1 : ∀ z ∈ pairs n,
      f z / √(V - s ^ 2 * cTau x z.1 z.2) + g z / √(V - s ^ 2 * cTau x z.1 z.2) ≤
      (√V)⁻¹ * (2 * P + s ^ 2 * (-2 * cBe x w z.1 z.2 + 3 / 2 * P / V * cTau x z.1 z.2)) := by
    intro z hz
    have ht := cTau_bounds hx hx4 z.1 z.2
    have u0 : 0 ≤ s ^ 2 * cTau x z.1 z.2 := mul_nonneg (sq_nonneg s) ht.1
    have u1 : s ^ 2 * cTau x z.1 z.2 ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hs2 (by linarith) ht.1 zero_le_one
        _ = 1 := one_mul 1
    rw [← add_div]
    refine (div_sqrt_sub_le hV48 u0 u1 (hf0 z hz)).trans ?_
    have hb : 0 ≤ cBe x w z.1 z.2 :=
      mul_nonneg (mul_nonneg (hx _) (hx _)) (add_nonneg (hw _) (hw _))
    rw [hf z hz, div_mul_eq_mul_div, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : 0 ≤ 3 / 2 * (s ^ 2 * cBe x w z.1 z.2) * (s ^ 2 * cTau x z.1 z.2 / V) :=
      mul_nonneg (by positivity) (div_nonneg u0 hV0.le)
    have h3 : (2 * P - 2 * s ^ 2 * cBe x w z.1 z.2) *
        (1 + 3 / 4 * (s ^ 2 * cTau x z.1 z.2 / V)) =
        2 * P + s ^ 2 * (-2 * cBe x w z.1 z.2 + 3 / 2 * P / V * cTau x z.1 z.2) -
          3 / 2 * (s ^ 2 * cBe x w z.1 z.2) * (s ^ 2 * cTau x z.1 z.2 / V) := by ring
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := le_sum_be hx hx4 hw
  have h3 := (sum_tau_bounds hx hx4).2
  rw [hV, hP] at h2
  rw [hV] at h3
  have h4 : 3 / 2 * P / V * ∑ z ∈ pairs n, cTau x z.1 z.2 ≤ 3 * P * V := by
    calc _ ≤ 3 / 2 * P / V * (2 * V ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  have h5 : -2 * ∑ z ∈ pairs n, cBe x w z.1 z.2 +
      3 / 2 * P / V * ∑ z ∈ pairs n, cTau x z.1 z.2 ≤ 0 := by nlinarith
  have h6 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h5
  have h7 : (pairs n).card * (2 * (P / √V)) = (√V)⁻¹ * ((pairs n).card * (2 * P)) := by ring
  rw [h7]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

section Steps

variable {M C₀ : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin n → ℝ} {lam : Fin n → ℝ}

/-- Range of the eigenvalues of `M - M²`. -/
theorem ex_bounds (E : Eig M v lam) (h0 : M.PosSemidef) (h1 : (1 - M).PosSemidef) (k : Fin n) :
    0 ≤ ex lam k ∧ ex lam k ≤ 1 / 4 := by
  have h := E.lam_mem h0 h1 k
  rw [ex]
  exact ⟨mul_nonneg h.1 (by linarith), by nlinarith [sq_nonneg (lam k - 1 / 2)]⟩

/-- Range of the factor `eth`. -/
theorem abs_eth_le (E : Eig M v lam) (h0 : M.PosSemidef) (h1 : (1 - M).PosSemidef)
    (k l : Fin n) : |eth lam k l| ≤ 1 := by
  have h := E.lam_mem h0 h1 k
  have h' := E.lam_mem h0 h1 l
  rw [eth, abs_le]
  constructor <;> linarith

/-- The square of the factor of a direction. -/
theorem sq_sqrt_mul_sqrt {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (k l : Fin n) :
    (√(x k) * √(x l)) ^ 2 = x k * x l := by
  rw [mul_pow, Real.sq_sqrt (hx k), Real.sq_sqrt (hx l)]

/-- The trace of `M - M²` along a direction. -/
theorem trace_slack_step (E : Eig M v lam) (hx : ∀ k, 0 ≤ ex lam k) (s : ℝ)
    {z : Fin n × Fin n} (hz : z.1 ≠ z.2) :
    (slackMat (stepMat M v lam s z)).trace =
      (slackMat M).trace - s ^ 2 * cTau (ex lam) z.1 z.2 := by
  rw [stepMat, E.trace_slack_dir_one _ s hz, sq_sqrt_mul_sqrt hx, cTau]

/-- The linear functional of `M - M²` along a direction. -/
theorem trace_mul_slack_step (E : Eig M v lam) (hx : ∀ k, 0 ≤ ex lam k) (s : ℝ)
    {z : Fin n × Fin n} (hz : z.1 ≠ z.2) (L : Matrix (Fin n) (Fin n) ℝ) :
    (L * slackMat (stepMat M v lam s z)).trace = (L * slackMat M).trace +
      s * (eth lam z.1 z.2 * (L * dirMat v (√(ex lam z.1) * √(ex lam z.2)) z.1 z.2).trace) -
      s ^ 2 * cBe (ex lam) (fun k => v k ⬝ᵥ L *ᵥ v k) z.1 z.2 := by
  rw [stepMat, E.trace_slack_dir _ s hz, sq_sqrt_mul_sqrt hx, cBe, eth]

/-- **A test along a direction.** -/
theorem qVal_step (E : Eig M v lam) (hx : ∀ k, 0 ≤ ex lam k) (s : ℝ) {z : Fin n × Fin n}
    (hz : z.1 ≠ z.2) (T : Test Ω n) (x : Ω) :
    T.qVal C₀ (stepMat M v lam s z) x = dirVal (ex lam) (eth lam) (slackMat M).trace
      (T.val (M - C₀) x) (fun k => T.y x ⬝ᵥ v k) (fun k => T.y' x ⬝ᵥ v k) s z.1 z.2 := by
  have h1 : T.val (stepMat M v lam s z - C₀) x = T.val (M - C₀) x +
      s * cMu (ex lam) (fun k => T.y x ⬝ᵥ v k) (fun k => T.y' x ⬝ᵥ v k) z.1 z.2 := by
    rw [Test.val, Test.val, stepMat, dot_sub_mulVec, dot_sub_mulVec, dot_add_mulVec,
      dot_smul_mulVec, dot_dir, cMu]
    ring
  have h2 : ∀ y : Fin n → ℝ, y ⬝ᵥ slackMat (stepMat M v lam s z) *ᵥ y =
      cP (ex lam) (fun k => (y ⬝ᵥ v k) ^ 2) +
      s * cAl (ex lam) (eth lam) (fun k => y ⬝ᵥ v k) z.1 z.2 -
      s ^ 2 * cBe (ex lam) (fun k => (y ⬝ᵥ v k) ^ 2) z.1 z.2 := by
    intro y
    rw [stepMat, E.dot_slack_dir _ s hz, sq_sqrt_mul_sqrt hx, cBe, cAl, eth, E.dot_slack]
    rfl
  rw [Test.qVal, h1, T.slackVal_eq, h2, h2, trace_slack_step E hx s hz, dirVal, curve]

/-- The points along a direction are admissible. -/
theorem step_mem_feas {N : ℕ} (E : Eig M v lam) (hM : M ∈ feas n N) {s : ℝ} (hs2 : s ^ 2 ≤ 1)
    (hsV : s ^ 2 ≤ (slackMat M).trace - 48) {z : Fin n × Fin n} (hz : z.1 ≠ z.2) :
    stepMat M v lam s z ∈ feas n N := by
  have hx := fun k => (ex_bounds E hM.1 hM.2.1 k)
  have h := E.posSemidef_dir hM.1 hM.2.1 (b := √(ex lam z.1) * √(ex lam z.2)) hz
    (sq_sqrt_mul_sqrt (fun k => (hx k).1) _ _) hs2
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [stepMat, Matrix.trace_add, Matrix.trace_smul, E.trace_dir _ hz, smul_zero, add_zero]
    exact hM.2.2.1
  · rw [trace_slack_step E (fun k => (hx k).1) s hz]
    have ht := cTau_bounds (fun k => (hx k).1) (fun k => (hx k).2) z.1 z.2
    have : s ^ 2 * cTau (ex lam) z.1 z.2 ≤ s ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    linarith

/-- **Sum of a test integral over all directions.** -/
theorem sum_integral_step_le [MeasurableSpace Ω] {μ : Measure Ω} {T : Test Ω n} (hT : T.Adm μ)
    {N : ℕ} (E : Eig M v lam) (hM : M ∈ feas n N) (c0 : C₀.PosSemidef)
    (c1 : (1 - C₀).PosSemidef) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ^ 2 ≤ (slackMat M).trace - 48 →
      ∑ z ∈ pairs n, (∫ x, T.c x * T.qVal C₀ (stepMat M v lam s z) x ^ T.r ∂μ +
        ∫ x, T.c x * T.qVal C₀ (stepMat M v lam (-s) z) x ^ T.r ∂μ) ≤
      (pairs n).card * (2 * ∫ x, T.c x * T.qVal C₀ M x ^ T.r ∂μ) + s ^ 3 * G := by
  obtain ⟨c, hc, h⟩ := sum_curve_le hT.le_six
  have hI0 : 0 ≤ ∫ x, T.c x * T.scale x ^ T.r ∂μ :=
    integral_nonneg fun x => mul_nonneg (hT.c_nonneg x) (pow_nonneg (T.scale_nonneg x) _)
  refine ⟨(pairs n).card * c * ∫ x, T.c x * T.scale x ^ T.r ∂μ, by positivity, ?_⟩
  intro s hs hs1 hsV
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs1
  have hx := fun k => (ex_bounds E hM.1 hM.2.1 k)
  have int : ∀ M' ∈ feas n N, Integrable (fun x => T.c x * T.qVal C₀ M' x ^ T.r) μ :=
    fun M' hM' => hT.integrable (hT.measurable_qVal C₀ M') (B := 5)
      (fun x => (T.qVal_bounds hM'.1 hM'.2.1 c0 c1 hM'.2.2.2 x).1)
      (fun x => (T.qVal_bounds hM'.1 hM'.2.1 c0 c1 hM'.2.2.2 x).2)
  have memp : ∀ z ∈ pairs n, stepMat M v lam s z ∈ feas n N :=
    fun z hz => step_mem_feas E hM hs2 hsV (mem_pairs.mp hz)
  have memn : ∀ z ∈ pairs n, stepMat M v lam (-s) z ∈ feas n N :=
    fun z hz => step_mem_feas E hM (by rwa [neg_sq]) (by rwa [neg_sq]) (mem_pairs.mp hz)
  have ints : ∀ z ∈ pairs n, Integrable (fun x =>
      T.c x * T.qVal C₀ (stepMat M v lam s z) x ^ T.r +
        T.c x * T.qVal C₀ (stepMat M v lam (-s) z) x ^ T.r) μ :=
    fun z hz => (int _ (memp z hz)).add (int _ (memn z hz))
  have e1 : ∑ z ∈ pairs n, (∫ x, T.c x * T.qVal C₀ (stepMat M v lam s z) x ^ T.r ∂μ +
        ∫ x, T.c x * T.qVal C₀ (stepMat M v lam (-s) z) x ^ T.r ∂μ) =
      ∫ x, ∑ z ∈ pairs n, (T.c x * T.qVal C₀ (stepMat M v lam s z) x ^ T.r +
        T.c x * T.qVal C₀ (stepMat M v lam (-s) z) x ^ T.r) ∂μ := by
    rw [integral_finsetSum _ ints]
    exact Finset.sum_congr rfl fun z hz =>
      (integral_add (int _ (memp z hz)) (int _ (memn z hz))).symm
  have im : Integrable (fun x => T.c x * T.scale x ^ T.r) μ := hT.moment
  have e2 : (pairs n).card * (2 * ∫ x, T.c x * T.qVal C₀ M x ^ T.r ∂μ) +
      s ^ 3 * ((pairs n).card * c * ∫ x, T.c x * T.scale x ^ T.r ∂μ) =
      ∫ x, ((pairs n).card * (2 * (T.c x * T.qVal C₀ M x ^ T.r)) +
        s ^ 3 * ((pairs n).card * c * (T.c x * T.scale x ^ T.r))) ∂μ := by
    rw [integral_add (((int M hM).const_mul _).const_mul _) ((im.const_mul _).const_mul _)]
    simp only [integral_const_mul]
  rw [e1, e2]
  refine integral_mono (integrable_finsetSum _ ints)
    ((((int M hM).const_mul _).const_mul _).add ((im.const_mul _).const_mul _)) fun x => ?_
  have hscale : T.scale x = (∑ j, (T.y x ⬝ᵥ v j) ^ 2) * ∑ j, (T.y' x ⬝ᵥ v j) ^ 2 := by
    rw [Test.scale, E.dot_self, E.dot_self]
  have hq : T.qVal C₀ M x = T.val (M - C₀) x ^ 2 +
      48 * ((cP (ex lam) fun k => (T.y x ⬝ᵥ v k) ^ 2) *
        cP (ex lam) fun k => (T.y' x ⬝ᵥ v k) ^ 2) / (slackMat M).trace := by
    rw [Test.qVal, T.slackVal_eq, E.dot_slack, E.dot_slack]
    rfl
  have key := h n (ex lam) (eth lam) (slackMat M).trace (T.val (M - C₀) x) s
    (fun k => T.y x ⬝ᵥ v k) (fun k => T.y' x ⬝ᵥ v k) (fun k => (hx k).1) (fun k => (hx k).2)
    (abs_eth_le E hM.1 hM.2.1) E.trace_slack.symm hM.2.2.2
    (by rw [← hscale]; exact T.val_sq_le hM.1 hM.2.1 c0 c1 x) hs hs1
    (fun z hz => by
      rw [← qVal_step E (fun k => (hx k).1) s (mem_pairs.mp hz)]
      have hm := memp z hz
      exact (T.qVal_bounds hm.1 hm.2.1 c0 c1 hm.2.2.2 x).1)
    (fun z hz => by
      rw [← qVal_step E (fun k => (hx k).1) (-s) (mem_pairs.mp hz)]
      have hm := memn z hz
      exact (T.qVal_bounds hm.1 hm.2.1 c0 c1 hm.2.2.2 x).1)
  rw [← hscale, ← hq] at key
  have e3 : ∑ z ∈ pairs n, (T.c x * T.qVal C₀ (stepMat M v lam s z) x ^ T.r +
        T.c x * T.qVal C₀ (stepMat M v lam (-s) z) x ^ T.r) =
      T.c x * ∑ z ∈ pairs n, (dirVal (ex lam) (eth lam) (slackMat M).trace (T.val (M - C₀) x)
        (fun k => T.y x ⬝ᵥ v k) (fun k => T.y' x ⬝ᵥ v k) s z.1 z.2 ^ T.r +
        dirVal (ex lam) (eth lam) (slackMat M).trace (T.val (M - C₀) x)
        (fun k => T.y x ⬝ᵥ v k) (fun k => T.y' x ⬝ᵥ v k) (-s) z.1 z.2 ^ T.r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [qVal_step E (fun k => (hx k).1) s (mem_pairs.mp hz),
      qVal_step E (fun k => (hx k).1) (-s) (mem_pairs.mp hz), mul_add]
  simp only
  rw [e3]
  refine (mul_le_mul_of_nonneg_left key (hT.c_nonneg x)).trans (le_of_eq ?_)
  ring

/-- **A minimiser has few fractional eigenvalues.** -/
theorem trace_slack_le_of_min [MeasurableSpace Ω] {ι : Type} [Fintype ι] {μ : Measure Ω}
    {T : ι → Test Ω n} (hT : ∀ i, (T i).Adm μ) {N : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (c0 : C₀.PosSemidef)
    (c1 : (1 - C₀).PosSemidef) (hM : M ∈ feas n N)
    (hmin : ∀ M' ∈ feas n N, roundPsi L C₀ K δ μ T M ≤ roundPsi L C₀ K δ μ T M') :
    (slackMat M).trace ≤ 48 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨v, lam, E⟩ := exists_eig hM.1.isHermitian
  have hx := fun k => (ex_bounds E hM.1 hM.2.1 k)
  have hx0 := fun k => (hx k).1
  have hx4 := fun k => (hx k).2
  have hw : ∀ k, 0 ≤ v k ⬝ᵥ L *ᵥ v k := fun k => by
    have := hL.dotProduct_mulVec_nonneg (v k)
    rwa [star_trivial] at this
  choose G hG0 hG using fun i => sum_integral_step_le (hT i) E hM c0 c1
  have hGs : 0 ≤ K * ∑ i, G i := mul_nonneg hK (Finset.sum_nonneg fun i _ => hG0 i)
  obtain ⟨g, hg⟩ : ∃ g, g = K * ∑ i, G i := ⟨_, rfl⟩
  rw [← hg] at hGs
  obtain ⟨V, hV⟩ : ∃ V, V = (slackMat M).trace := ⟨_, rfl⟩
  -- the choice of the size
  obtain ⟨s, hs0, hs1, hsV, hsg⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ V - 48 ∧ s * (g + 1) ≤ δ := by
    refine ⟨min (min 1 (V - 48)) (δ / (g + 1)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min one_pos (by linarith)) (by positivity)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [← le_div_iff₀ (by linarith)]
      exact min_le_right _ _
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs2V : s ^ 2 ≤ (slackMat M).trace - 48 := by rw [← hV]; nlinarith
  have memp : ∀ z ∈ pairs n, stepMat M v lam s z ∈ feas n N :=
    fun z hz => step_mem_feas E hM hs2 hs2V (mem_pairs.mp hz)
  have memn : ∀ z ∈ pairs n, stepMat M v lam (-s) z ∈ feas n N :=
    fun z hz => step_mem_feas E hM (by rwa [neg_sq]) (by rwa [neg_sq]) (mem_pairs.mp hz)
  -- the sum over all directions is not below the value at the minimiser
  have low : (pairs n).card * (2 * roundPsi L C₀ K δ μ T M) ≤ ∑ z ∈ pairs n,
      (roundPsi L C₀ K δ μ T (stepMat M v lam s z) +
        roundPsi L C₀ K δ μ T (stepMat M v lam (-s) z)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    linarith [hmin _ (memp z hz), hmin _ (memn z hz)]
  -- the four parts
  have p1 : ∑ z ∈ pairs n, ((L * stepMat M v lam s z).trace + (L * stepMat M v lam (-s) z).trace) =
      (pairs n).card * (2 * (L * M).trace) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [stepMat, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    ring
  have p2 : ∑ z ∈ pairs n,
      ((L * slackMat (stepMat M v lam s z)).trace / √(slackMat (stepMat M v lam s z)).trace +
        (L * slackMat (stepMat M v lam (-s) z)).trace /
          √(slackMat (stepMat M v lam (-s) z)).trace) ≤
      (pairs n).card * (2 * ((L * slackMat M).trace / √(slackMat M).trace)) := by
    have h := sum_div_sqrt_le (P := (L * slackMat M).trace) (V := (slackMat M).trace) hx0 hx4 hw
      E.trace_slack.symm hlt.le (E.trace_mul_slack L).symm hs0.le hs1
      (f := fun z => (L * slackMat (stepMat M v lam s z)).trace)
      (g := fun z => (L * slackMat (stepMat M v lam (-s) z)).trace)
      (fun z hz => by
        rw [trace_mul_slack_step E hx0 s (mem_pairs.mp hz),
          trace_mul_slack_step E hx0 (-s) (mem_pairs.mp hz)]
        ring)
      (fun z hz => add_nonneg
        (trace_mul_slack_nonneg (memp z hz).1 (memp z hz).2.1 hL)
        (trace_mul_slack_nonneg (memn z hz).1 (memn z hz).2.1 hL))
    refine (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)).trans h
    rw [trace_slack_step E hx0 s (mem_pairs.mp hz), trace_slack_step E hx0 (-s) (mem_pairs.mp hz),
      neg_sq]
  have p3 : ∑ z ∈ pairs n,
      (∑ i, ∫ x, (T i).c x * (T i).qVal C₀ (stepMat M v lam s z) x ^ (T i).r ∂μ +
        ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ (stepMat M v lam (-s) z) x ^ (T i).r ∂μ) ≤
      (pairs n).card * (2 * ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ M x ^ (T i).r ∂μ) +
        s ^ 3 * ∑ i, G i := by
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => hG i s hs0.le hs1 hs2V).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have p4 : ∑ z ∈ pairs n,
      ((slackMat (stepMat M v lam s z)).trace + (slackMat (stepMat M v lam (-s) z)).trace) ≤
      (pairs n).card * (2 * V) - 2 * s ^ 2 * (2 * (V ^ 2 - V / 4)) := by
    have h : ∀ z ∈ pairs n,
        (slackMat (stepMat M v lam s z)).trace + (slackMat (stepMat M v lam (-s) z)).trace =
        2 * V - 2 * s ^ 2 * cTau (ex lam) z.1 z.2 := fun z hz => by
      rw [trace_slack_step E hx0 s (mem_pairs.mp hz),
        trace_slack_step E hx0 (-s) (mem_pairs.mp hz), hV]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2 := (sum_tau_bounds hx0 hx4).1
    have h3 : ∑ k, ex lam k = V := by rw [hV]; exact E.trace_slack.symm
    rw [h3] at h2
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * s ^ 2 by positivity)
    linarith
  -- the sum of the four parts
  have split : ∑ z ∈ pairs n,
      (roundPsi L C₀ K δ μ T (stepMat M v lam s z) +
        roundPsi L C₀ K δ μ T (stepMat M v lam (-s) z)) =
      ∑ z ∈ pairs n, ((L * stepMat M v lam s z).trace + (L * stepMat M v lam (-s) z).trace) +
      2 * √48 * ∑ z ∈ pairs n,
        ((L * slackMat (stepMat M v lam s z)).trace / √(slackMat (stepMat M v lam s z)).trace +
          (L * slackMat (stepMat M v lam (-s) z)).trace /
            √(slackMat (stepMat M v lam (-s) z)).trace) +
      K * ∑ z ∈ pairs n,
        (∑ i, ∫ x, (T i).c x * (T i).qVal C₀ (stepMat M v lam s z) x ^ (T i).r ∂μ +
          ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ (stepMat M v lam (-s) z) x ^ (T i).r ∂μ) +
      δ * ∑ z ∈ pairs n,
        ((slackMat (stepMat M v lam s z)).trace + (slackMat (stepMat M v lam (-s) z)).trace) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [roundPsi, roundPsi]
    ring
  rw [split, p1] at low
  have q2 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 2 * √48 by positivity)
  have q3 := mul_le_mul_of_nonneg_left p3 hK
  have q4 := mul_le_mul_of_nonneg_left p4 hδ.le
  have e : (pairs n).card * (2 * roundPsi L C₀ K δ μ T M) = (pairs n).card * (2 * (L * M).trace) +
      2 * √48 * ((pairs n).card * (2 * ((L * slackMat M).trace / √(slackMat M).trace))) +
      K * ((pairs n).card * (2 * ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ M x ^ (T i).r ∂μ)) +
      δ * ((pairs n).card * (2 * V)) := by
    rw [roundPsi, hV]
    ring
  have q3' : K * ((pairs n).card *
      (2 * ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ M x ^ (T i).r ∂μ) + s ^ 3 * ∑ i, G i) =
      K * ((pairs n).card * (2 * ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ M x ^ (T i).r ∂μ)) +
      s ^ 2 * (s * g) := by
    rw [hg]
    ring
  rw [q3'] at q3
  rw [e] at low
  have fin : s ^ 2 * (δ * (4 * (V ^ 2 - V / 4))) ≤ s ^ 2 * (s * g) := by linarith
  have fin2 := le_of_mul_le_mul_left fin (by positivity)
  have hV1 : 1 ≤ 4 * (V ^ 2 - V / 4) := by nlinarith
  have fin3 : δ * 1 ≤ δ * (4 * (V ^ 2 - V / 4)) := mul_le_mul_of_nonneg_left hV1 hδ.le
  linarith

end Steps

end Determinant.Rounding
