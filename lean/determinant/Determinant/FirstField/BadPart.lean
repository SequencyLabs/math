/-
Moments of `∑ c_i |g_i|²` and of `|G β|⁻¹`; the contribution of an event of small probability to
the mean of `|L Δ|² / |L w|²`.
-/
module

public import Determinant.FirstField.Conc

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal NNReal Topology

namespace Determinant.First

variable {N n : ℕ} {σ : ℝ} {lam : Fin n → ℝ}

/-- Inverse moments of `|G β|` for `|β| ≥ 1`. -/
theorem lintegral_inv_app_le {k : ℕ} {C : ℝ}
    (hC : ∫⁻ g : Vec N, ENNReal.ofReal ((‖g‖ ^ (2 * k))⁻¹) ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal (C / (N : ℝ) ^ k)) {β : Vec n} (hβ : 1 ≤ ‖β‖) :
    ∫⁻ G : Mat N n, ENNReal.ofReal ((‖app β G‖ ^ (2 * k))⁻¹) ∂stdGaussian (Mat N n) ≤
      ENNReal.ofReal (C / (N : ℝ) ^ k) := by
  have hb : 0 < ‖β‖ := by linarith
  have h1 : ‖‖β‖⁻¹ • β‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
  rw [← map_app (n := n) h1, lintegral_map (by fun_prop) (app _).continuous.measurable] at hC
  refine le_trans (lintegral_mono fun G => ENNReal.ofReal_le_ofReal ?_) hC
  have h2 : ‖app (‖β‖⁻¹ • β) G‖ = ‖β‖⁻¹ * ‖app β G‖ := by
    rw [app_smul]
    change ‖‖β‖⁻¹ • app β G‖ = _
    rw [norm_smul, norm_inv, norm_norm]
  rw [h2]
  rcases (norm_nonneg (app β G)).eq_or_lt with h | h
  · rw [← h, mul_zero]
  · refine inv_anti₀ (by positivity) ?_
    gcongr
    exact mul_le_of_le_one_left h.le (inv_le_one_of_one_le₀ hβ)

/-- The matrix with the columns `√c_i g_i`. -/
def scol (c : Fin n → ℝ) : Mat N n →L[ℝ] Mat N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => WithLp.toLp 2 fun p => √(c p.2) * G p
      map_add' := fun _ _ => by ext p; simp [mul_add]
      map_smul' := fun _ _ => by ext p; simp; ring }

/-- `|G √c|² = ∑ c_i |g_i|²`. -/
theorem norm_scol_sq {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (G : Mat N n) :
    ‖scol c G‖ ^ 2 = ∑ i, c i * ‖col i G‖ ^ 2 := by
  rw [← sum_norm_col_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : col i (scol c G) = √(c i) • col i G := rfl
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hc i)]

/-- The Hilbert-Schmidt norm of `scol c`. -/
theorem sum_norm_scol {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∑ p, ‖scol (N := N) c (EuclideanSpace.basisFun (Fin N × Fin n) ℝ p)‖ ^ 2 =
      N * ∑ i, c i := by
  have h : ∀ p : Fin N × Fin n, scol (N := N) c (EuclideanSpace.basisFun (Fin N × Fin n) ℝ p) =
      √(c p.2) • EuclideanSpace.basisFun (Fin N × Fin n) ℝ p := by
    intro p
    ext q
    change √(c q.2) * _ = √(c p.2) * _
    by_cases hq : q = p
    · rw [hq]; rfl
    · simp [hq]
  simp only [h, norm_smul, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hc _),
    OrthonormalBasis.norm_eq_one, mul_one, Fintype.sum_prod_type]
  simp

/-- Moments of `∑ c_i |g_i|²`. -/
theorem lintegral_colsum_pow_le (h : Adm σ N lam) (hσ : 0 < σ) (k : ℕ) :
    ∫⁻ G : Mat N n, ENNReal.ofReal ((∑ i, cw lam i * ‖col i G‖ ^ 2) ^ k) ∂stdGaussian (Mat N n) ≤
      ENNReal.ofReal (gaussianMoment k * (N ^ 2 / σ) ^ k) := by
  have hc := h.cw_nonneg hσ
  have h1 := lintegral_norm_pow_le_gaussianMoment k (scol (N := N) (cw lam))
    (EuclideanSpace.basisFun (Fin N × Fin n) ℝ)
  rw [sum_norm_scol hc] at h1
  simp only [pow_mul, norm_scol_sq hc] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 := h.sum_cw_le hσ
  have hg := gaussianMoment_nonneg k
  have h3 : 0 ≤ ∑ i, cw lam i := Finset.sum_nonneg fun i _ => hc i
  calc gaussianMoment k * (N * ∑ i, cw lam i) ^ k ≤ gaussianMoment k * (N * (N / σ)) ^ k := by
        gcongr
    _ = _ := by rw [show (N : ℝ) * (N / σ) = N ^ 2 / σ by ring]

/-- The inequality between the arithmetic and the geometric mean, with a weight. -/
theorem mul_three_le {x y v τ : ℝ} (hτ : 0 < τ) :
    x * y * v ≤ (τ ^ 12 + (x ^ 4 + y ^ 4 + v ^ 4) / τ ^ 4) / 4 := by
  have h : ∀ p q r s : ℝ, p * q * r * s ≤ (p ^ 4 + q ^ 4 + r ^ 4 + s ^ 4) / 4 := fun p q r s => by
    nlinarith [sq_nonneg (p * q - r * s), sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (r ^ 2 - s ^ 2)]
  have h1 := h (τ ^ 3) (x / τ) (y / τ) (v / τ)
  have h2 : τ ^ 3 * (x / τ) * (y / τ) * (v / τ) = x * y * v := by field_simp
  have h3 : (τ ^ 3) ^ 4 + (x / τ) ^ 4 + (y / τ) ^ 4 + (v / τ) ^ 4 =
      τ ^ 12 + (x ^ 4 + y ^ 4 + v ^ 4) / τ ^ 4 := by
    simp only [div_pow]; ring
  rwa [h2, h3] at h1

/-- `|D w| ≥ 1` for a unit vector `w`. -/
theorem Adm.one_le_norm_dil (h : Adm σ N lam) (hσ : 0 < σ) {w : Vec n} (hw : ‖w‖ = 1) :
    1 ≤ ‖dil (dw lam) w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [one_pow, ← one_pow 2, ← hw, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dil_apply, mul_pow, h.dw_sq hσ]
  nlinarith [h.cw_nonneg hσ i, sq_nonneg (w i), mul_nonneg (h.cw_nonneg hσ i) (sq_nonneg (w i))]

/-- The constant of the next theorem. -/
def badC (σ β C : ℝ) : ℝ :=
  gaussianMoment 4 / σ ^ 4 + 8 * (gaussianMoment 4 / σ ^ 4 + β ^ 4) + max C 0

/-- **The bad event.** -/
theorem lintegral_bad_le (h : Adm σ N lam) (hσ : 0 < σ) (hN : 0 < N) {β C : ℝ} (hβ : 0 < β)
    (hC : ∫⁻ g : Vec N, ENNReal.ofReal ((‖g‖ ^ (2 * 4))⁻¹) ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal (C / (N : ℝ) ^ 4)) {v w : Vec n} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {B : Set (Mat N n)} (hB : MeasurableSet B) :
    ∫⁻ G : Mat N n, B.indicator (fun G => ENNReal.ofReal
      (4 * (quad (cw lam) (β * N) (dil (dw lam) v) G / quad (cw lam) (β * N) (dil (dw lam) w) G)))
        G ∂stdGaussian (Mat N n) ≤
      ENNReal.ofReal (N ^ 13 / β) * stdGaussian (Mat N n) B +
        ENNReal.ofReal (badC σ β C / (β * N ^ 3)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc := h.cw_nonneg hσ
  have hb : 0 < β * N := by positivity
  set μ := stdGaussian (Mat N n)
  set x : Mat N n → ℝ := fun G => ‖app (dil (dw lam) v) G‖ ^ 2 / N with hx
  set y : Mat N n → ℝ := fun G => (∑ i, cw lam i * ‖col i G‖ ^ 2 + β * N) / N ^ 2 with hy
  set u : Mat N n → ℝ := fun G => N * (‖app (dil (dw lam) w) G‖ ^ 2)⁻¹ with hu
  have hS0 : ∀ G : Mat N n, 0 ≤ ∑ i, cw lam i * ‖col i G‖ ^ 2 := fun G =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hx0 : ∀ G, 0 ≤ x G := fun G => by positivity
  have hy0 : ∀ G, 0 ≤ y G := fun G => by have := hS0 G; positivity
  have hu0 : ∀ G, 0 ≤ u G := fun G => by positivity
  have hxm : Measurable x := Continuous.measurable (by fun_prop)
  have hym : Measurable y := Continuous.measurable (by fun_prop)
  have hrat : ∀ G, 4 * (quad (cw lam) (β * N) (dil (dw lam) v) G /
      quad (cw lam) (β * N) (dil (dw lam) w) G) ≤ 4 * N / β * (x G * y G * u G) := by
    intro G
    have h1 := quad_le hc hb (dil (dw lam) v) G
    have h2 := inner_res_lower hc hb G (app (dil (dw lam) w) G)
    have h2' : ‖app (dil (dw lam) w) G‖ ^ 2 / (∑ i, cw lam i * ‖col i G‖ ^ 2 + β * N) ≤
      quad (cw lam) (β * N) (dil (dw lam) w) G := h2
    have h3 := quad_nonneg' hc hb (dil (dw lam) v) G
    have h4 := quad_nonneg' hc hb (dil (dw lam) w) G
    have hM : 0 < ∑ i, cw lam i * ‖col i G‖ ^ 2 + β * N := by have := hS0 G; positivity
    rcases (norm_nonneg (app (dil (dw lam) w) G)).eq_or_lt with h5 | h5
    · have h6 : quad (cw lam) (β * N) (dil (dw lam) w) G = 0 := by
        refine le_antisymm ((quad_le hc hb _ G).trans_eq ?_) h4
        rw [← h5]; simp
      rw [h6, div_zero, mul_zero]
      have := hx0 G; have := hy0 G; have := hu0 G
      positivity
    · have h6 : 0 < ‖app (dil (dw lam) w) G‖ ^ 2 /
          (∑ i, cw lam i * ‖col i G‖ ^ 2 + β * N) := by positivity
      calc _ ≤ 4 * (‖app (dil (dw lam) v) G‖ ^ 2 / (β * N) / (‖app (dil (dw lam) w) G‖ ^ 2 /
            (∑ i, cw lam i * ‖col i G‖ ^ 2 + β * N))) := by gcongr
        _ = _ := by simp only [hx, hy, hu]; field_simp
  have hpt : ∀ G, B.indicator (fun G => ENNReal.ofReal
      (4 * (quad (cw lam) (β * N) (dil (dw lam) v) G / quad (cw lam) (β * N) (dil (dw lam) w) G)))
        G ≤ B.indicator (fun _ => ENNReal.ofReal (N ^ 13 / β)) G +
          ENNReal.ofReal (1 / (β * N ^ 3)) * (ENNReal.ofReal (x G ^ 4) +
            (ENNReal.ofReal (y G ^ 4) + ENNReal.ofReal (u G ^ 4))) := by
    intro G
    by_cases hG : G ∈ B
    · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hrat G).trans ?_)
      have h1 := mul_three_le (x := x G) (y := y G) (v := u G) hN0
      calc 4 * N / β * (x G * y G * u G) ≤ 4 * N / β *
            ((N ^ 12 + (x G ^ 4 + y G ^ 4 + u G ^ 4) / N ^ 4) / 4) := by gcongr
        _ = _ := by field_simp; ring
    · rw [Set.indicator_of_notMem hG]
      exact zero_le
  have hg := gaussianMoment_nonneg 4
  have hX : ∫⁻ G, ENNReal.ofReal (x G ^ 4) ∂μ ≤ ENNReal.ofReal (gaussianMoment 4 / σ ^ 4) := by
    have h1 : ∀ G, ENNReal.ofReal (x G ^ 4) = ENNReal.ofReal (1 / N ^ 4) *
        ENNReal.ofReal (‖app (dil (dw lam) v) G‖ ^ (2 * 4)) := fun G => by
      rw [← ENNReal.ofReal_mul (by positivity), hx]
      congr 1
      rw [div_pow, ← pow_mul]; ring
    simp only [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_app_pow_le 4 _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := h.norm_dil_sq_le hσ v
    rw [hv, one_pow, mul_one] at h3
    calc 1 / N ^ 4 * (gaussianMoment 4 * (N * ‖dil (dw lam) v‖ ^ 2) ^ 4)
        ≤ 1 / N ^ 4 * (gaussianMoment 4 * (N * (1 / σ)) ^ 4) := by gcongr
      _ = _ := by field_simp
  have hY : ∫⁻ G, ENNReal.ofReal (y G ^ 4) ∂μ ≤
      ENNReal.ofReal (8 * (gaussianMoment 4 / σ ^ 4 + β ^ 4)) := by
    have h1 : ∀ G, ENNReal.ofReal (y G ^ 4) ≤ ENNReal.ofReal (8 / N ^ 8) *
        ENNReal.ofReal ((∑ i, cw lam i * ‖col i G‖ ^ 2) ^ 4) + ENNReal.ofReal (8 * β ^ 4) := by
      intro G
      have h2 := hS0 G
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set S := ∑ i, cw lam i * ‖col i G‖ ^ 2 with hS
      have h3 : ∀ p q : ℝ, (p + q) ^ 4 ≤ 8 * (p ^ 4 + q ^ 4) := fun p q => by
        nlinarith [sq_nonneg (p - q), sq_nonneg (p + q), sq_nonneg (p ^ 2 - q ^ 2),
          mul_nonneg (sq_nonneg (p - q)) (sq_nonneg (p + q)), sq_nonneg ((p - q) ^ 2)]
      have h4 : (β * N) ^ 4 / N ^ 8 ≤ β ^ 4 := by
        rw [mul_pow, div_le_iff₀ (by positivity)]
        have : (N : ℝ) ^ 4 ≤ N ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
        gcongr
      calc y G ^ 4 = (S + β * N) ^ 4 / N ^ 8 := by simp only [hy]; rw [div_pow, ← pow_mul]
        _ ≤ 8 * (S ^ 4 + (β * N) ^ 4) / N ^ 8 := by gcongr; exact h3 _ _
        _ = 8 / N ^ 8 * S ^ 4 + 8 * ((β * N) ^ 4 / N ^ 8) := by ring
        _ ≤ _ := by gcongr
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right (lintegral_colsum_pow_le h hσ 4) _) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  have hU : ∫⁻ G, ENNReal.ofReal (u G ^ 4) ∂μ ≤ ENNReal.ofReal (max C 0) := by
    have h1 : ∀ G, ENNReal.ofReal (u G ^ 4) = ENNReal.ofReal (N ^ 4) *
        ENNReal.ofReal ((‖app (dil (dw lam) w) G‖ ^ (2 * 4))⁻¹) := fun G => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [hu]
      rw [mul_pow, inv_pow, ← pow_mul]
    simp only [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_inv_app_le hC (h.one_le_norm_dil hσ hw)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    exact le_max_left _ _
  have hxm' : Measurable fun G => ENNReal.ofReal (x G ^ 4) :=
    ENNReal.measurable_ofReal.comp (hxm.pow_const 4)
  have hym' : Measurable fun G => ENNReal.ofReal (y G ^ 4) :=
    ENNReal.measurable_ofReal.comp (hym.pow_const 4)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hB), lintegral_indicator_const hB,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hxm', lintegral_add_left hym']
  gcongr
  refine (mul_le_mul_right (add_le_add hX (add_le_add hY hU)) _).trans ?_
  have hm0 : 0 ≤ max C 0 := le_max_right _ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [badC]
  ring

end Determinant.First
