/-
The mean of `(| |L w|² - 1 | - ζ)₊` is at most `ζ² / N`.
-/
module

public import Determinant.FirstField.Conc

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal NNReal Topology

namespace Determinant.First

variable {N n : ℕ} {σ : ℝ} {lam : Fin n → ℝ}

/-- The event that `|L w|` is not close to one. -/
def farSet (lam : Fin n → ℝ) (b z : ℝ) (w : Vec n) : Set (Mat N n) :=
  {G | 3 * z ≤ |√(quad (cw lam) b (dil (dw lam) w) G) - 1|}

/-- The event is measurable. -/
theorem measurableSet_farSet (h : Adm σ N lam) (hσ : 0 < σ) {b : ℝ} (hb : 0 < b) (z : ℝ)
    (w : Vec n) : MeasurableSet (farSet (N := N) lam b z w) :=
  (isClosed_le continuous_const
    ((continuous_quad (h.cw_nonneg hσ) hb _).sqrt.sub continuous_const).abs).measurableSet

/-- `N^m e^{-kN}` tends to zero. -/
theorem tendsto_pow_mul_exp {k : ℝ} (hk : 0 < k) (m : ℕ) (A : ℝ) :
    Tendsto (fun N : ℕ => A * ((N : ℝ) ^ m * Real.exp (-(k * N)))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hk)
  have h2 := h1.const_mul (A / k ^ m)
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp_apply, mul_pow]
  field_simp

/-- **The last item of the theorem.** -/
theorem last_item (hσ : 0 < σ) {β ζ k : ℝ} (hβ : 0 < β) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4)
    (hk : 0 < k)
    (hP : ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam → ∀ w : Vec n, ‖w‖ = 1 →
      stdGaussian (Mat N n) (farSet lam (β * N) (ζ / 20) w) ≤
        ENNReal.ofReal (2 * Real.exp (-(k * N)))) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam → ∀ w : Vec n, ‖w‖ = 1 →
      ∫⁻ G : Mat N n, ENNReal.ofReal (|quad (cw lam) (β * N) (dil (dw lam) w) G - 1| - ζ)
        ∂stdGaussian (Mat N n) ≤ ENNReal.ofReal (ζ ^ 2 / N) := by
  set Q := gaussianMoment 2 / (σ * β) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (gaussianMoment_nonneg 2) (by positivity)
  set R := 2 * (Q + 1) / ζ ^ 2 with hR
  have hR0 : 0 < R := by positivity
  filter_upwards [hP, eventually_gt_atTop 0, (tendsto_pow_mul_exp hk 2 R).eventually
    (gt_mem_nhds (by positivity : 0 < ζ ^ 2 / 2))] with N hN hN0 hN1 n lam h w hw
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hc := h.cw_nonneg hσ
  have hb : 0 < β * N := by positivity
  set μ := stdGaussian (Mat N n)
  set q := quad (N := N) (cw lam) (β * N) (dil (dw lam) w) with hq
  have hq0 : ∀ G, 0 ≤ q G := quad_nonneg' hc hb _
  have hqc : Continuous q := continuous_quad hc hb _
  set B := farSet (N := N) lam (β * N) (ζ / 20) w with hB
  have hBm : MeasurableSet B := measurableSet_farSet h hσ hb _ w
  set s := R * N with hs
  have hs0 : 0 < s := by positivity
  have hpt : ∀ G, ENNReal.ofReal (|q G - 1| - ζ) ≤
      B.indicator (fun _ => ENNReal.ofReal (s / 2)) G +
        (ENNReal.ofReal (1 / s) * ENNReal.ofReal (q G ^ 2) + ENNReal.ofReal (1 / s)) := by
    intro G
    by_cases hG : G ∈ B
    · rw [Set.indicator_of_mem hG, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |q G - 1| ≤ q G + 1 := by
        rw [abs_le]; constructor <;> linarith [hq0 G]
      have h2 : s / 2 + (1 / s * q G ^ 2 + 1 / s) - (q G + 1) =
          ((s - (q G + 1)) ^ 2 + (q G - 1) ^ 2) / (2 * s) := by field_simp; ring
      have h3 : 0 ≤ ((s - (q G + 1)) ^ 2 + (q G - 1) ^ 2) / (2 * s) := by positivity
      linarith
    · have h1 : |√(q G) - 1| < 3 * (ζ / 20) := not_le.1 hG
      have h2 := abs_lt.1 h1
      have h3 : √(q G) ^ 2 = q G := Real.sq_sqrt (hq0 G)
      have h4 : |q G - 1| ≤ ζ := by
        rw [← h3, abs_le]
        constructor <;> nlinarith
      rw [ENNReal.ofReal_of_nonpos (by linarith)]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  have hqm : Measurable fun G => ENNReal.ofReal (1 / s) * ENNReal.ofReal (q G ^ 2) :=
    (ENNReal.measurable_ofReal.comp (hqc.pow 2).measurable).const_mul _
  rw [lintegral_add_left (measurable_const.indicator hBm), lintegral_indicator_const hBm,
    lintegral_add_left hqm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
    measure_univ, mul_one]
  refine (add_le_add (mul_le_mul_right (hN n lam h w hw) _) (add_le_add
    (mul_le_mul_right (lintegral_quad_sq_le h hσ hN0 hβ hw) _) le_rfl)).trans ?_
  rw [← hQ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 / s * Q + 1 / s = ζ ^ 2 / 2 / N := by rw [hs, hR]; field_simp
  have h2 : s / 2 * (2 * Real.exp (-(k * N))) ≤ ζ ^ 2 / 2 / N := by
    rw [le_div_iff₀ hN0']
    refine le_trans (le_of_eq ?_) hN1.le
    rw [hs]; ring
  rw [h1]
  refine (add_le_add h2 le_rfl).trans_eq ?_
  ring

end Determinant.First
