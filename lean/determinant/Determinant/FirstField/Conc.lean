/-
`|L w|` is close to one for each unit vector `w`, up to an exponentially small probability.
-/
module

public import Determinant.FirstField.MeanQuad
public import Determinant.FirstField.Ridge
public import Determinant.FirstField.Trace
public import Determinant.FirstField.Tails

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal NNReal Topology

namespace Determinant.First

variable {N n : ℕ} {σ : ℝ} {lam : Fin n → ℝ}

/-- `d_i = (1 - lam_i)^{-1/2} = (1 + c_i)^{1/2}`. -/
def dw (lam : Fin n → ℝ) (i : Fin n) : ℝ := √(1 + cw lam i)

/-- `d_i² = 1 + c_i`. -/
theorem Adm.dw_sq (h : Adm σ N lam) (hσ : 0 < σ) (i : Fin n) : dw lam i ^ 2 = 1 + cw lam i :=
  Real.sq_sqrt (by have := h.cw_nonneg hσ i; positivity)

/-- `d_i > 0`. -/
theorem Adm.dw_pos (h : Adm σ N lam) (hσ : 0 < σ) (i : Fin n) : 0 < dw lam i :=
  Real.sqrt_pos.2 (by have := h.cw_nonneg hσ i; positivity)

/-- `lam_i d_i² = c_i`. -/
theorem Adm.lam_mul_dw_sq (h : Adm σ N lam) (hσ : 0 < σ) (i : Fin n) :
    lam i * dw lam i ^ 2 = cw lam i := by
  have := h.pos hσ i
  rw [h.dw_sq hσ, cw]; field_simp; ring

/-- `d_i² ≤ 1/σ`. -/
theorem Adm.dw_sq_le (h : Adm σ N lam) (hσ : 0 < σ) (i : Fin n) : dw lam i ^ 2 ≤ 1 / σ := by
  have h1 := h.pos hσ i
  have h2 : dw lam i ^ 2 = 1 / (1 - lam i) := by rw [h.dw_sq hσ, cw]; field_simp; ring
  rw [h2]
  exact one_div_le_one_div_of_le hσ (by linarith [h.le i])

/-- `|D w|² ≤ |w|²/σ`. -/
theorem Adm.norm_dil_sq_le (h : Adm σ N lam) (hσ : 0 < σ) (w : Vec n) :
    ‖dil (dw lam) w‖ ^ 2 ≤ 1 / σ * ‖w‖ ^ 2 :=
  First.norm_dil_sq_le (h.dw_sq_le hσ) w

/-- Moments of `|G β|`. -/
theorem lintegral_app_pow_le (k : ℕ) (β : Vec n) :
    ∫⁻ G : Mat N n, ENNReal.ofReal (‖app β G‖ ^ (2 * k)) ∂stdGaussian (Mat N n) ≤
      ENNReal.ofReal (gaussianMoment k * (N * ‖β‖ ^ 2) ^ k) := by
  rw [← sum_norm_app_single]
  exact lintegral_norm_pow_le_gaussianMoment k (app β) _

/-- `E |L w|⁴` is bounded. -/
theorem lintegral_quad_sq_le (h : Adm σ N lam) (hσ : 0 < σ) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    {w : Vec n} (hw : ‖w‖ = 1) :
    ∫⁻ G : Mat N n, ENNReal.ofReal (quad (cw lam) (β * N) (dil (dw lam) w) G ^ 2)
      ∂stdGaussian (Mat N n) ≤ ENNReal.ofReal (gaussianMoment 2 / (σ * β) ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := h.cw_nonneg hσ
  have hb : 0 < β * N := by positivity
  have hpt : ∀ G : Mat N n, ENNReal.ofReal (quad (cw lam) (β * N) (dil (dw lam) w) G ^ 2) ≤
      ENNReal.ofReal (1 / (β * N) ^ 2) *
        ENNReal.ofReal (‖app (dil (dw lam) w) G‖ ^ (2 * 2)) := by
    intro G
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := quad_le hc hb (dil (dw lam) w) G
    have h2 := quad_nonneg' hc hb (dil (dw lam) w) G
    calc _ ≤ (‖app (dil (dw lam) w) G‖ ^ 2 / (β * N)) ^ 2 := by gcongr
      _ = _ := by rw [div_pow, ← pow_mul]; ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_app_pow_le 2 _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := h.norm_dil_sq_le hσ w
  rw [hw, one_pow, mul_one] at h3
  have hg := gaussianMoment_nonneg 2
  calc 1 / (β * N) ^ 2 * (gaussianMoment 2 * (N * ‖dil (dw lam) w‖ ^ 2) ^ 2)
      ≤ 1 / (β * N) ^ 2 * (gaussianMoment 2 * (N * (1 / σ)) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- `|L w|` cut at height two has the Lipschitz constant `3 / √(σ β N)`. -/
theorem lipschitz_psi_adm (h : Adm σ N lam) (hσ : 0 < σ) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    {w : Vec n} (hw : ‖w‖ = 1) :
    LipschitzWith (Real.toNNReal (3 / √(σ * β * N)))
      (psi (N := N) (cw lam) (β * N) (dil (dw lam) w)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : (1 / √σ) ^ 2 = 1 / σ := by rw [div_pow, Real.sq_sqrt hσ.le, one_pow]
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  have hbs : 0 < √(β * N) := Real.sqrt_pos.2 (by positivity)
  refine (lipschitz_psi (h.cw_nonneg hσ) (by positivity : 0 < β * N) (K := 1 / √σ)
    (by positivity) (fun i => by rw [hK]; exact h.cw_le_inv hσ i) (dil (dw lam) w)).weaken ?_
  refine Real.toNNReal_le_toNNReal ?_
  have h1 : ‖dil (dw lam) w‖ ≤ 1 / √σ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hK]
    simpa [hw] using h.norm_dil_sq_le hσ w
  rw [mul_assoc σ, Real.sqrt_mul hσ.le]
  calc (‖dil (dw lam) w‖ + 2 * (1 / √σ)) / √(β * N)
      ≤ (1 / √σ + 2 * (1 / √σ)) / √(β * N) := by gcongr
    _ = _ := by field_simp; ring

/-- **Concentration of `|L w|`.** -/
theorem conc_quad (hσ : 0 < σ) {β z : ℝ} (hβ : 0 < β) (hz : 0 < z) (hz1 : z ≤ 1 / 20)
    (hmean : ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam → ∀ w : Vec n, ‖w‖ = 1 →
      |∫ G : Mat N n, quad (cw lam) (β * N) (dil (dw lam) w) G ∂stdGaussian (Mat N n) - 1| ≤ z) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam →
      ∀ w : Vec n, ‖w‖ = 1 → stdGaussian (Mat N n)
        {G | 3 * z ≤ |√(quad (cw lam) (β * N) (dil (dw lam) w) G) - 1|} ≤
          ENNReal.ofReal (2 * Real.exp (-(k * N))) := by
  set Q := gaussianMoment 2 / (σ * β) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (gaussianMoment_nonneg 2) (by positivity)
  set s := Q / z + 1 with hs
  have hs0 : 0 < s := by positivity
  have hlim : Tendsto (fun N : ℕ => s * Real.exp (-(σ * β / 180 * N)) + 90 / (σ * β * N))
      atTop (𝓝 0) := by
    have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hN.const_mul_atTop (by positivity : 0 < σ * β / 180))).const_mul s
    have h2 : Tendsto (fun N : ℕ => 90 / (σ * β * N)) atTop (𝓝 0) :=
      (hN.const_mul_atTop (by positivity)).const_div_atTop _
    simpa using h1.add h2
  refine ⟨z ^ 2 * (σ * β) / 45, by positivity, ?_⟩
  filter_upwards [hmean, eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (by positivity : 0 < z / 2))] with N hN hN0 hN1 n lam h w hw
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hc := h.cw_nonneg hσ
  have hb : 0 < β * N := by positivity
  set μ := stdGaussian (Mat N n) with hμ
  set q := quad (N := N) (cw lam) (β * N) (dil (dw lam) w) with hq
  set f := psi (N := N) (cw lam) (β * N) (dil (dw lam) w) with hf
  have hL : LipschitzWith (Real.toNNReal (3 / √(σ * β * N))) f := lipschitz_psi_adm h hσ hN0 hβ hw
  have hl2 : ((Real.toNNReal (3 / √(σ * β * N)) : ℝ≥0) : ℝ) ^ 2 = 9 / (σ * β * N) := by
    rw [Real.coe_toNNReal _ (by positivity), div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hfm : MemLp f 2 μ := integrable_sq_of_lipschitz hL
  have hq0 : ∀ G, 0 ≤ q G := quad_nonneg' hc hb _
  have hqc : Continuous q := continuous_quad hc hb _
  have hqi : Integrable q μ := integrable_quad hc hb _
  have hq2l : ∫⁻ G, ENNReal.ofReal (q G ^ 2) ∂μ ≤ ENNReal.ofReal Q :=
    lintegral_quad_sq_le h hσ hN0 hβ hw
  have hq2i : Integrable (fun G => q G ^ 2) μ :=
    ⟨(hqc.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun G => sq_nonneg _)).2 (hq2l.trans_lt ENNReal.ofReal_lt_top)⟩
  have hq2 : ∫ G, q G ^ 2 ∂μ ≤ Q := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun G => sq_nonneg _)
      hq2i.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hQ0 hq2l
  set a := ∫ G, f G ∂μ with ha
  have hf0 : ∀ G, 0 ≤ f G := fun G => le_min (Real.sqrt_nonneg _) zero_le_two
  have ha0 : 0 ≤ a := integral_nonneg hf0
  have hfq : ∀ G, f G ^ 2 ≤ q G := fun G => by
    refine (pow_le_pow_left₀ (hf0 G) (min_le_left _ _) 2).trans_eq ?_
    exact Real.sq_sqrt (hq0 G)
  have hvar := stdGaussian_variance_le hL
  have hsq := integral_sq_eq hfm
  rw [← ha, hl2] at hvar
  rw [← ha] at hsq
  have hV0 : 0 ≤ ∫ G, (f G - a) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hm := abs_le.1 (hN n lam h w hw)
  have hfq' : ∫ G, f G ^ 2 ∂μ ≤ ∫ G, q G ∂μ := integral_mono hfm.integrable_sq hqi hfq
  have ha1 : a ≤ 1 + z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  set B := {G : Mat N n | 1 / 2 ≤ |f G - a|} with hB
  have hBm : MeasurableSet B :=
    (isClosed_le continuous_const (hL.continuous.sub continuous_const).abs).measurableSet
  have hPB : μ.real B ≤ 2 * Real.exp (-(σ * β / 180 * N)) := by
    refine (stdGaussian_concentration hL (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [hl2]
    congr 2
    field_simp
    norm_num
  have hpt : ∀ G, q G ≤ f G ^ 2 + (B.indicator (fun _ => s / 2) G + q G ^ 2 / (2 * s)) := by
    intro G
    have h2 : 0 ≤ q G ^ 2 / (2 * s) := by positivity
    rcases le_or_gt (√(q G)) 2 with h1 | h1
    · have h3 : f G ^ 2 = q G := by
        have : f G = √(q G) := min_eq_left h1
        rw [this, Real.sq_sqrt (hq0 G)]
      have h4 : 0 ≤ B.indicator (fun _ => s / 2) G :=
        Set.indicator_nonneg (fun _ _ => by positivity) G
      linarith
    · have h3 : f G = 2 := min_eq_right h1.le
      have h4 : G ∈ B := by
        change 1 / 2 ≤ |f G - a|
        rw [h3]
        exact le_trans (by linarith) (le_abs_self _)
      rw [Set.indicator_of_mem h4, h3]
      have h5 : s / 2 + q G ^ 2 / (2 * s) - q G = (s - q G) ^ 2 / (2 * s) := by
        field_simp; ring
      have h6 : 0 ≤ (s - q G) ^ 2 / (2 * s) := by positivity
      linarith
  have hIB : Integrable (B.indicator fun _ => s / 2) μ := (integrable_const _).indicator hBm
  have hIq : Integrable (fun G => q G ^ 2 / (2 * s)) μ := hq2i.div_const _
  have hIs : Integrable (fun G => B.indicator (fun _ => s / 2) G + q G ^ 2 / (2 * s)) μ :=
    hIB.add hIq
  have hint : ∫ G, q G ∂μ ≤ ∫ G, f G ^ 2 ∂μ + (μ.real B * (s / 2) + Q / (2 * s)) := by
    refine (integral_mono hqi (hfm.integrable_sq.add hIs) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hfm.integrable_sq hIs, integral_add hIB hIq, integral_indicator_const _ hBm,
      integral_div, smul_eq_mul]
    gcongr
  have hQs : Q / (2 * s) ≤ z / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos, hs]
    have : z * (2 * (Q / z + 1)) = 2 * Q + 2 * z := by field_simp
    linarith
  have hsB : μ.real B * (s / 2) ≤ s * Real.exp (-(σ * β / 180 * N)) := by
    calc μ.real B * (s / 2) ≤ 2 * Real.exp (-(σ * β / 180 * N)) * (s / 2) := by gcongr
      _ = _ := by ring
  have hV : 10 * (9 / (σ * β * N)) = 90 / (σ * β * N) := by ring
  rw [hV] at hvar
  have ha2 : 1 - 2 * z ≤ a ^ 2 := by linarith [hm.1]
  have ha3 : 1 - 2 * z ≤ a := by
    by_contra hcon
    nlinarith
  have hsub : {G : Mat N n | 3 * z ≤ |√(q G) - 1|} ⊆ {G | z ≤ |f G - a|} := by
    intro G hG
    by_contra hcon
    have h1 : |f G - a| < z := not_le.1 hcon
    have h2 := abs_lt.1 h1
    have h3 : f G = √(q G) := by
      refine min_eq_left ?_
      by_contra h4
      have h5 : f G = 2 := min_eq_right (not_le.1 h4).le
      linarith [h2.2]
    have h4 : |√(q G) - 1| < 3 * z := by
      rw [← h3, abs_lt]
      constructor <;> linarith [h2.1, h2.2]
    exact absurd hG (not_le.2 h4)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((stdGaussian_concentration hL hz.le).trans_eq ?_)
  rw [hl2]
  congr 2
  field_simp
  norm_num

end Determinant.First
