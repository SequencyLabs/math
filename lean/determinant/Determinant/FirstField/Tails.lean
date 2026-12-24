/-
Exponential tails of `∑ c_i g_i²` for the weights of the theorem, and two lemmas about nets.
-/
module

public import Determinant.Gaussian.Quadratic

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Determinant.First

/-- The weights of the theorem. -/
structure Adm (σ : ℝ) (N : ℕ) {n : ℕ} (lam : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ lam i
  le : ∀ i, lam i ≤ 1 - σ
  sum : ∑ i, lam i = N

/-- `c_i = lam_i / (1 - lam_i)`. -/
def cw {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) : ℝ := lam i / (1 - lam i)

variable {N n : ℕ} {σ : ℝ} {lam : Fin n → ℝ}

namespace Adm

variable (h : Adm σ N lam) (hσ : 0 < σ)
include h hσ

/-- `1 - lam_i > 0`. -/
theorem pos (i : Fin n) : 0 < 1 - lam i := by linarith [h.le i]

/-- `c_i ≥ 0`. -/
theorem cw_nonneg (i : Fin n) : 0 ≤ cw lam i := div_nonneg (h.nonneg i) (h.pos hσ i).le

/-- `lam_i ≤ c_i`. -/
theorem le_cw (i : Fin n) : lam i ≤ cw lam i := by
  rw [cw, le_div_iff₀ (h.pos hσ i)]
  nlinarith [h.nonneg i]

/-- `c_i ≤ lam_i/σ`. -/
theorem cw_le (i : Fin n) : cw lam i ≤ lam i / σ :=
  div_le_div_of_nonneg_left (h.nonneg i) hσ (by linarith [h.le i])

/-- `c_i ≤ 1/σ`. -/
theorem cw_le_inv (i : Fin n) : cw lam i ≤ 1 / σ :=
  (h.cw_le hσ i).trans (div_le_div_of_nonneg_right (by linarith [h.le i]) hσ.le)

/-- `∑ c_i ≤ N/σ`. -/
theorem sum_cw_le : ∑ i, cw lam i ≤ N / σ := by
  rw [← h.sum, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => h.cw_le hσ i

/-- `c_i/(1 + c_i) = lam_i`. -/
theorem cw_div (i : Fin n) : cw lam i / (1 + cw lam i) = lam i := by
  have := h.pos hσ i
  rw [cw]; field_simp; ring

end Adm

/-! ### Exponential moments -/

/-- Lower tail of `∑ c_i g_i²`. -/
theorem lower_tail (h : Adm σ N lam) (hσ : 0 < σ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    stdGaussian (Vec n) {g | ∑ i, cw lam i * g i ^ 2 ≤ t} ≤
      ENNReal.ofReal (Real.exp (s * t) * (1 + s) ^ (-((1 + σ) / 2) * N)) := by
  have hfac : ∀ i, (1 + 2 * (s * cw lam i)) ^ (-(1 / 2) : ℝ) ≤
      (1 + s) ^ (-((1 + σ) / 2) * lam i) := by
    intro i
    have h0 := h.nonneg i
    have h1 := h.le i
    have h2 := h.le_cw hσ i
    have hB : (1 + s) ^ ((1 + σ) * lam i) ≤ 1 + (1 + σ) * lam i * s :=
      rpow_one_add_le_one_add_mul_self (by linarith) (by positivity)
        (by nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + σ)])
    have hσ1 : σ ≤ 1 := by linarith
    have hB2 : 1 + (1 + σ) * lam i * s ≤ 1 + 2 * (s * cw lam i) := by
      have h3 : lam i * s ≤ cw lam i * s := by gcongr
      have h4 : σ * (lam i * s) ≤ 1 * (lam i * s) := by gcongr
      linarith
    calc (1 + 2 * (s * cw lam i)) ^ (-(1 / 2) : ℝ)
        ≤ ((1 + s) ^ ((1 + σ) * lam i)) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hB.trans hB2) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  have hprod : ∏ i, (1 + 2 * (s * cw lam i)) ^ (-(1 / 2) : ℝ) ≤
      (1 + s) ^ (-((1 + σ) / 2) * N) := by
    rw [← h.sum, Finset.mul_sum, Real.rpow_sum_of_pos (by positivity)]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => hfac i
    have := h.cw_nonneg hσ i
    positivity
  have hm : Measurable fun g : Vec n =>
      ENNReal.ofReal (Real.exp (-∑ i, s * cw lam i * g i ^ 2)) := by fun_prop
  have hE := lintegral_exp_neg_quadratic (fun i => s * cw lam i) fun i => by
    have := h.cw_nonneg hσ i
    have : 0 ≤ s * cw lam i := by positivity
    linarith
  have hM := mul_meas_ge_le_lintegral hm (μ := stdGaussian (Vec n))
    (ENNReal.ofReal (Real.exp (-(s * t))))
  rw [hE] at hM
  have hsub : {g : Vec n | ∑ i, cw lam i * g i ^ 2 ≤ t} ⊆
      {g | ENNReal.ofReal (Real.exp (-(s * t))) ≤
        ENNReal.ofReal (Real.exp (-∑ i, s * cw lam i * g i ^ 2))} := by
    intro g hg
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hg hs.le
  have h1 : ENNReal.ofReal (Real.exp (s * t)) * ENNReal.ofReal (Real.exp (-(s * t))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; simp
  calc stdGaussian (Vec n) {g | ∑ i, cw lam i * g i ^ 2 ≤ t}
      = ENNReal.ofReal (Real.exp (s * t)) * (ENNReal.ofReal (Real.exp (-(s * t))) *
          stdGaussian (Vec n) {g | ∑ i, cw lam i * g i ^ 2 ≤ t}) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (s * t)) *
          ENNReal.ofReal (∏ i, (1 + 2 * (s * cw lam i)) ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_right ((mul_le_mul_right (measure_mono hsub) _).trans hM) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        gcongr

/-- Upper tail of `∑ c_i g_i²`. -/
theorem upper_tail (h : Adm σ N lam) (hσ : 0 < σ) (t : ℝ) :
    stdGaussian (Vec n) {g | t ≤ ∑ i, cw lam i * g i ^ 2} ≤
      ENNReal.ofReal (Real.exp (N / 2 - σ / 4 * t)) := by
  have hu : ∀ i, 0 ≤ σ / 4 * cw lam i ∧ σ / 4 * cw lam i ≤ 1 / 4 := by
    intro i
    have h1 := h.cw_nonneg hσ i
    have h2 := h.cw_le_inv hσ i
    rw [le_div_iff₀ hσ] at h2
    exact ⟨by positivity, by linarith⟩
  have hfac : ∀ i, (1 + 2 * (-(σ / 4 * cw lam i))) ^ (-(1 / 2) : ℝ) ≤
      Real.exp (σ / 2 * cw lam i) := by
    intro i
    obtain ⟨h1, h2⟩ := hu i
    set u := σ / 4 * cw lam i with hudef
    have h3 : Real.exp (-(4 * u)) ≤ 1 + 2 * (-u) := by
      have h4 : 1 + 4 * u ≤ Real.exp (4 * u) := by linarith [Real.add_one_le_exp (4 * u)]
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) h4).trans ?_
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    calc (1 + 2 * (-u)) ^ (-(1 / 2) : ℝ) ≤ (Real.exp (-(4 * u))) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h3 (by norm_num)
      _ = _ := by rw [← Real.exp_mul]; congr 1; rw [hudef]; ring
  have hprod : ∏ i, (1 + 2 * (-(σ / 4 * cw lam i))) ^ (-(1 / 2) : ℝ) ≤ Real.exp (N / 2) := by
    calc _ ≤ ∏ i, Real.exp (σ / 2 * cw lam i) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => hfac i
          have := (hu i).2
          exact Real.rpow_nonneg (by linarith) _
      _ = Real.exp (σ / 2 * ∑ i, cw lam i) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have := h.sum_cw_le hσ
          rw [le_div_iff₀ hσ] at this
          linarith
  have hm : Measurable fun g : Vec n =>
      ENNReal.ofReal (Real.exp (-∑ i, -(σ / 4 * cw lam i) * g i ^ 2)) := by fun_prop
  have hE := lintegral_exp_neg_quadratic (fun i => -(σ / 4 * cw lam i)) fun i => by
    have := (hu i).2
    linarith
  have hM := mul_meas_ge_le_lintegral hm (μ := stdGaussian (Vec n))
    (ENNReal.ofReal (Real.exp (σ / 4 * t)))
  rw [hE] at hM
  have hsub : {g : Vec n | t ≤ ∑ i, cw lam i * g i ^ 2} ⊆
      {g | ENNReal.ofReal (Real.exp (σ / 4 * t)) ≤
        ENNReal.ofReal (Real.exp (-∑ i, -(σ / 4 * cw lam i) * g i ^ 2))} := by
    intro g hg
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
    have h2 : ∑ i, σ / 4 * cw lam i * g i ^ 2 = σ / 4 * ∑ i, cw lam i * g i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have h1 : ENNReal.ofReal (Real.exp (-(σ / 4 * t))) *
      ENNReal.ofReal (Real.exp (σ / 4 * t)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; simp
  calc stdGaussian (Vec n) {g | t ≤ ∑ i, cw lam i * g i ^ 2}
      = ENNReal.ofReal (Real.exp (-(σ / 4 * t))) * (ENNReal.ofReal (Real.exp (σ / 4 * t)) *
          stdGaussian (Vec n) {g | t ≤ ∑ i, cw lam i * g i ^ 2}) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(σ / 4 * t))) *
          ENNReal.ofReal (∏ i, (1 + 2 * (-(σ / 4 * cw lam i))) ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_right ((mul_le_mul_right (measure_mono hsub) _).trans hM) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), sub_eq_add_neg, add_comm, Real.exp_add]
        gcongr

/-! ### Nets -/

/-- An operator that is bounded by `K` on a `1/2`-net is bounded by `2 K`. -/
theorem norm_le_of_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {s : Finset E} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ 1 / 2) (hT : ∀ y ∈ s, ‖T y‖ ≤ K) (x : E) :
    ‖T x‖ ≤ 2 * K * ‖x‖ := by
  have h : ‖T‖ ≤ K + ‖T‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := hs x hx
    have h1 : T x = T y + T (x - y) := by rw [map_sub]; abel
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (hT y hy) ((T.le_opNorm _).trans ?_))
    nlinarith [norm_nonneg T]
  refine (T.le_opNorm x).trans ?_
  gcongr
  linarith

/-- An operator that is bounded below by `2 r` on a fine net is bounded below by `r`. -/
theorem le_norm_of_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {s : Finset E} {M r θ : ℝ}
    (hM : ∀ x, ‖T x‖ ≤ M * ‖x‖) (hM0 : 0 ≤ M) (hMr : M * θ ≤ r)
    (hs : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ θ) (hT : ∀ y ∈ s, 2 * r ≤ ‖T y‖) (x : E) :
    r * ‖x‖ ≤ ‖T x‖ := by
  have h1 : ∀ x : E, ‖x‖ = 1 → r ≤ ‖T x‖ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hs x hx
    have h1 : T y = T x - T (x - y) := by rw [map_sub]; abel
    have h2 := hT y hy
    rw [h1] at h2
    have h3 := norm_sub_le (T x) (T (x - y))
    have h4 := (hM (x - y)).trans (mul_le_mul_of_nonneg_left hxy hM0)
    linarith
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 := h1 (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne'])
  rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hx'] at h2
  exact h2

end Determinant.First
