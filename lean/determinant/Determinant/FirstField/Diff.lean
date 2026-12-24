/-
The mean of `|renorm L y - renorm L y'|²`.
-/
module

public import Determinant.FirstField.Renorm
public import Determinant.FirstField.BadPart
public import Determinant.FirstField.LastItem

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal NNReal Topology

namespace Determinant.First

variable {N n : ℕ} {σ : ℝ} {lam : Fin n → ℝ}

/-- `L w ≠ 0` almost surely. -/
theorem ae_fieldL_ne_zero (h : Adm σ N lam) (hσ : 0 < σ) (hN : 0 < N) {b : ℝ} (hb : 0 < b)
    {w : Vec n} (hw : w ≠ 0) :
    ∀ᵐ G ∂stdGaussian (Mat N n), fieldL (cw lam) b (dw lam) G w ≠ 0 := by
  have hc := h.cw_nonneg hσ
  have hw' := dil_ne_zero (fun i => (h.dw_pos hσ i).ne') hw
  filter_upwards [ae_app_ne_zero hN hw'] with G hG h0
  have h1 := norm_fieldL_sq hc hb (dw lam) G w
  rw [h0, norm_zero] at h1
  have h2 := norm_res_sq_le hc hb G (app (dil (dw lam) w) G)
  have h3 : ⟪app (dil (dw lam) w) G, res (cw lam) b G (app (dil (dw lam) w) G)⟫_ℝ = 0 := by
    change quad (cw lam) b (dil (dw lam) w) G = 0
    rw [← h1]; norm_num
  rw [h3] at h2
  have h4 : ‖res (cw lam) b G (app (dil (dw lam) w) G)‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    by_contra hcon
    have := mul_pos hb (not_le.1 hcon)
    linarith
  have h5 : res (cw lam) b G (app (dil (dw lam) w) G) = 0 := by simpa using h4
  refine hG ?_
  rw [← opT_res hc hb G (app (dil (dw lam) w) G), h5, map_zero]

/-- The pointwise inequality: the change of length, the good event, the bad event. -/
theorem sq_diff_le {a D X p p' z t : ℝ} (ht : 0 < t) (hz : z ≤ 1 / 80)
    (hD0 : 0 ≤ D) (hX : 0 ≤ X)
    (hp : 0 < p) (hp' : 0 < p') (hD : D ≤ a + 2 * X / (p + p')) :
    (3 * z ≤ |p - 1| ∨ 3 * z ≤ |p' - 1| →
      D ^ 2 ≤ (1 + 1 / t) * a ^ 2 + (1 + t) * (4 * (X ^ 2 / p ^ 2))) ∧
    (¬ (3 * z ≤ |p - 1| ∨ 3 * z ≤ |p' - 1|) →
      D ^ 2 ≤ (1 + 1 / t) * a ^ 2 + (1 + t) * (X ^ 2 / (1 - 3 * z) ^ 2)) := by
  set Y := 2 * X / (p + p') with hY
  have hY0 : 0 ≤ Y := by positivity
  have h1 : D ^ 2 ≤ (1 + 1 / t) * a ^ 2 + (1 + t) * Y ^ 2 := by
    have h2 : (1 + 1 / t) * a ^ 2 + (1 + t) * Y ^ 2 - (a + Y) ^ 2 = (a - t * Y) ^ 2 / t := by
      field_simp; ring
    have h3 : 0 ≤ (a - t * Y) ^ 2 / t := by positivity
    have h4 : D ^ 2 ≤ (a + Y) ^ 2 := by gcongr
    linarith
  constructor
  · intro _
    refine h1.trans ?_
    have h5 : Y ≤ 2 * X / p := by rw [hY]; gcongr; linarith
    have h6 : 4 * (X ^ 2 / p ^ 2) = (2 * X / p) ^ 2 := by rw [div_pow]; ring
    rw [h6]
    gcongr
  · intro hcon
    simp only [not_or, not_le] at hcon
    have h7 := (abs_lt.1 hcon.1).1
    have h8 := (abs_lt.1 hcon.2).1
    refine h1.trans ?_
    have h9 : 0 < 1 - 3 * z := by linarith
    have h5 : Y ≤ X / (1 - 3 * z) := by
      rw [hY, div_le_div_iff₀ (by positivity) h9]
      nlinarith
    rw [← div_pow]
    gcongr

/-- `E |L v|² ≤ 1 + z`, for a unit vector, in `[0, ∞]`. -/
theorem lintegral_quad_le (h : Adm σ N lam) (hσ : 0 < σ) {b z : ℝ} (hb : 0 < b) {v : Vec n}
    (hm : |∫ G : Mat N n, quad (cw lam) b (dil (dw lam) v) G ∂stdGaussian (Mat N n) - 1| ≤ z) :
    ∫⁻ G : Mat N n, ENNReal.ofReal (quad (cw lam) b (dil (dw lam) v) G) ∂stdGaussian (Mat N n) ≤
      ENNReal.ofReal (1 + z) := by
  have hc := h.cw_nonneg hσ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_quad hc hb _)
    (ae_of_all _ fun G => quad_nonneg' hc hb _ G)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hm).2])

/-- **The second item of the theorem**, for `y, y' ≠ 0`, `y ≠ y'`. -/
theorem lintegral_diff_le (h : Adm σ N lam) (hσ : 0 < σ) (hN : 0 < N) {β z t : ℝ} (hβ : 0 < β)
    (ht : 0 < t) (hz : z ≤ 1 / 80)
    (hm : ∀ w : Vec n, ‖w‖ = 1 →
      |∫ G : Mat N n, quad (cw lam) (β * N) (dil (dw lam) w) G ∂stdGaussian (Mat N n) - 1| ≤ z)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ v w : Vec n, ‖v‖ = 1 → ‖w‖ = 1 → ∀ B : Set (Mat N n), MeasurableSet B →
      (∃ w', ‖w'‖ = 1 ∧ B ⊆ farSet lam (β * N) z w ∪ farSet lam (β * N) z w') →
      ∫⁻ G : Mat N n, B.indicator (fun G => ENNReal.ofReal
        (4 * (quad (cw lam) (β * N) (dil (dw lam) v) G /
          quad (cw lam) (β * N) (dil (dw lam) w) G))) G ∂stdGaussian (Mat N n) ≤
            ENNReal.ofReal ε)
    {y y' : Vec n} (hy : y ≠ 0) (hy' : y' ≠ 0) (hne : y ≠ y') :
    ∫⁻ G, ‖renorm (fieldL (N := N) (cw lam) (β * N) (dw lam) G) y -
      renorm (fieldL (cw lam) (β * N) (dw lam) G) y'‖ₑ ^ 2 ∂stdGaussian (Mat N n) ≤
        ENNReal.ofReal ((1 + 1 / t) * (‖y‖ - ‖y'‖) ^ 2 +
          (1 + t) * ((1 + z) / (1 - 3 * z) ^ 2 + ε) * ‖y - y'‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := h.cw_nonneg hσ
  have hb : 0 < β * N := by positivity
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hyn' : 0 < ‖y'‖ := norm_pos_iff.2 hy'
  have hΔ : 0 < ‖y - y'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hunit : ∀ x : Vec n, 0 < ‖x‖ → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
  set e := ‖y‖⁻¹ • y with he
  set e' := ‖y'‖⁻¹ • y' with he'
  set v := ‖y - y'‖⁻¹ • (y - y') with hv
  have he1 : ‖e‖ = 1 := hunit y hyn
  have he1' : ‖e'‖ = 1 := hunit y' hyn'
  have hv1 : ‖v‖ = 1 := hunit _ hΔ
  have hz0 : 0 ≤ z := (abs_nonneg _).trans (hm e he1)
  set μ := stdGaussian (Mat N n)
  set L : Mat N n → Vec n →L[ℝ] Vec N := fieldL (cw lam) (β * N) (dw lam) with hL
  set q : Vec n → Mat N n → ℝ := fun w G => quad (cw lam) (β * N) (dil (dw lam) w) G with hq
  have hLq : ∀ w G, ‖L G w‖ ^ 2 = q w G := fun w G => norm_fieldL_sq hc hb _ G w
  have hLs : ∀ w G, ‖L G w‖ = √(q w G) := fun w G => by
    rw [← hLq, Real.sqrt_sq (norm_nonneg _)]
  set B := farSet (N := N) lam (β * N) z e ∪ farSet lam (β * N) z e' with hB
  have hBm : MeasurableSet B :=
    (measurableSet_farSet h hσ hb z e).union (measurableSet_farSet h hσ hb z e')
  set K := (1 + 1 / t) * (‖y‖ - ‖y'‖) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have h13 : 0 < 1 - 3 * z := by linarith
  have hXv : ∀ G, ‖L G (y - y')‖ ^ 2 = ‖y - y'‖ ^ 2 * q v G := by
    intro G
    have h1 : y - y' = ‖y - y'‖ • v := by
      rw [hv, smul_smul, mul_inv_cancel₀ hΔ.ne', one_smul]
    conv_lhs => rw [h1, map_smul, norm_smul, norm_norm, mul_pow, hLq]
  have hpt : ∀ᵐ G ∂μ, ‖renorm (L G) y - renorm (L G) y'‖ₑ ^ 2 ≤
      ENNReal.ofReal K + (ENNReal.ofReal ((1 + t) * ‖y - y'‖ ^ 2 / (1 - 3 * z) ^ 2) *
        ENNReal.ofReal (q v G) + ENNReal.ofReal ((1 + t) * ‖y - y'‖ ^ 2) *
          B.indicator (fun G => ENNReal.ofReal (4 * (q v G / q e G))) G) := by
    have hene : e ≠ 0 := norm_pos_iff.1 (by rw [he1]; exact one_pos)
    have hene' : e' ≠ 0 := norm_pos_iff.1 (by rw [he1']; exact one_pos)
    filter_upwards [ae_fieldL_ne_zero h hσ hN hb hy, ae_fieldL_ne_zero h hσ hN hb hy',
      ae_fieldL_ne_zero h hσ hN hb hene, ae_fieldL_ne_zero h hσ hN hb hene'] with G h1 h2 h3 h4
    have hqv : 0 ≤ q v G := quad_nonneg' hc hb _ G
    have hqe : 0 ≤ q e G := quad_nonneg' hc hb _ G
    have h5 := norm_renorm_sub_le (L G) h1 h2
    obtain ⟨h6, h7⟩ := sq_diff_le (z := z) ht hz (norm_nonneg _) (norm_nonneg _)
      (norm_pos_iff.2 h3) (norm_pos_iff.2 h4) h5
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hmem : G ∈ B ↔ (3 * z ≤ |‖L G e‖ - 1| ∨ 3 * z ≤ |‖L G e'‖ - 1|) := by
      rw [hLs, hLs]; exact Iff.rfl
    by_cases hG : G ∈ B
    · have h8 := h6 (hmem.1 hG)
      rw [Set.indicator_of_mem hG]
      rw [sq_abs, hXv, hLq] at h8
      refine (ENNReal.ofReal_le_ofReal h8).trans ?_
      rw [ENNReal.ofReal_add hK0 (by positivity)]
      gcongr
      refine le_trans (le_of_eq ?_) le_add_self
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have h8 := h7 fun hcon => hG (hmem.2 hcon)
      rw [Set.indicator_of_notMem hG, mul_zero, add_zero]
      rw [sq_abs, hXv] at h8
      refine (ENNReal.ofReal_le_ofReal h8).trans ?_
      rw [ENNReal.ofReal_add hK0 (by positivity)]
      gcongr
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq ?_
      congr 1; ring
  refine (lintegral_mono_ae hpt).trans ?_
  have hqm : Measurable fun G => ENNReal.ofReal ((1 + t) * ‖y - y'‖ ^ 2 / (1 - 3 * z) ^ 2) *
      ENNReal.ofReal (q v G) :=
    (ENNReal.measurable_ofReal.comp (continuous_quad hc hb _).measurable).const_mul _
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_left hqm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add le_rfl (add_le_add
    (mul_le_mul_right (lintegral_quad_le h hσ hb (hm v hv1)) _)
    (mul_le_mul_right (hbad v e hv1 he1 B hBm ⟨e', he1', subset_rfl⟩) _))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add hK0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end Determinant.First
