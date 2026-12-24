/-
The first random matrix: a real field with small Gram error and almost no loss of energy.
-/
module

public import Determinant.FirstField.Diff
public import Determinant.FirstField.Means

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Determinant

namespace First

/-- The parameters of the construction: all asymptotic statements together. -/
theorem exists_params {σ ζ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    ∃ κ β : ℝ, 0 < κ ∧ 0 < β ∧ β ≤ ζ * κ ∧ ∀ᶠ N : ℕ in atTop, 0 < N ∧
      ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam →
        stdGaussian (Mat N n) {G | ¬ Coer κ lam G} ≤ ENNReal.ofReal ζ ∧
        (∀ w : Vec n, ‖w‖ = 1 → |∫ G : Mat N n, quad (cw lam) (β * N) (dil (dw lam) w) G
          ∂stdGaussian (Mat N n) - 1| ≤ ζ / 20) ∧
        (∀ v w : Vec n, ‖v‖ = 1 → ‖w‖ = 1 → ∀ B : Set (Mat N n), MeasurableSet B →
          (∃ w', ‖w'‖ = 1 ∧
            B ⊆ farSet lam (β * N) (ζ / 20) w ∪ farSet lam (β * N) (ζ / 20) w') →
          ∫⁻ G : Mat N n, B.indicator (fun G => ENNReal.ofReal
            (4 * (quad (cw lam) (β * N) (dil (dw lam) v) G /
              quad (cw lam) (β * N) (dil (dw lam) w) G))) G ∂stdGaussian (Mat N n) ≤
                ENNReal.ofReal (ζ / 10)) ∧
        ∀ w : Vec n, ‖w‖ = 1 →
          ∫⁻ G : Mat N n, ENNReal.ofReal (|quad (cw lam) (β * N) (dil (dw lam) w) G - 1| - ζ)
            ∂stdGaussian (Mat N n) ≤ ENNReal.ofReal (ζ ^ 2 / N) := by
  have hσ1' : σ ≤ 1 := by linarith
  obtain ⟨κ, hκ, hP⟩ := small_eig hσ hσ1'
  set β := min (κ * σ / 4) (min (ζ / 20 * (κ * σ) / 8) (ζ * κ)) with hβdef
  have hβ : 0 < β := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hβ1 : β / (κ * σ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    exact (min_le_left _ _).trans_eq (by ring)
  have hβ2 : β / (κ * σ) ≤ ζ / 20 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by ring)
  have hβ3 : β ≤ ζ * κ := (min_le_right _ _).trans (min_le_right _ _)
  have hz : 0 < ζ / 20 := by positivity
  have hcol := mean_col hσ hσ1' hκ hP hz hβ hβ1 hβ2
  have hmean : ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam →
      ∀ w : Vec n, ‖w‖ = 1 → |∫ G : Mat N n, quad (cw lam) (β * N) (dil (dw lam) w) G
        ∂stdGaussian (Mat N n) - 1| ≤ ζ / 20 := by
    filter_upwards [hcol, eventually_gt_atTop 0] with N hN hN0 n lam h w hw
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    exact abs_mean_quad_sub_one_le (h.cw_nonneg hσ) (by positivity) (h.dw_sq hσ) hz.le
      (hN n lam h) hw
  obtain ⟨k, hk, hconc⟩ := conc_quad hσ hβ hz (by linarith) hmean
  have hlast := last_item hσ hβ hζ hζ1 hk hconc
  obtain ⟨C, hC⟩ := lintegral_inv_norm_pow 4
  have hlim : Tendsto (fun N : ℕ => 4 / β * ((N : ℝ) ^ 13 * Real.exp (-(k * N))) +
      badC σ β C / (β * (N : ℝ) ^ 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => badC σ β C / (β * (N : ℝ) ^ 3)) atTop (𝓝 0) :=
      (((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hβ).const_div_atTop _
    simpa using (tendsto_pow_mul_exp hk 13 (4 / β)).add h1
  refine ⟨κ, β, hκ, hβ, hβ3, ?_⟩
  filter_upwards [hP ζ hζ, hmean, hconc, hlast, eventually_ge_atTop (4 * 4 + 4),
    hlim.eventually (gt_mem_nhds (by positivity : 0 < ζ / 10))] with N h1 h2 h3 h4 h5 h6
  have hN0 : 0 < N := by omega
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  refine ⟨hN0, fun n lam h => ⟨h1 n lam h, h2 n lam h, ?_, h4 n lam h⟩⟩
  rintro v w hv hw B hB ⟨w', hw', hsub⟩
  refine (lintegral_bad_le h hσ hN0 hβ (hC N h5) hv hw hB).trans ?_
  have hPB : stdGaussian (Mat N n) B ≤ ENNReal.ofReal (4 * Real.exp (-(k * N))) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (h3 n lam h w hw) (h3 n lam h w' hw')).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hbadC : 0 ≤ badC σ β C := by
    have := gaussianMoment_nonneg 4
    have : 0 ≤ max C 0 := le_max_right _ _
    rw [badC]; positivity
  refine (add_le_add (mul_le_mul_right hPB _) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h6.le)
  ring

end First

open First

/-- **The first random matrix.**  Let `lam_i ∈ [0, 1 - σ]` have the sum `N`, `N` large.  There is a
random `N × n` matrix `L` with these properties.
1. `L w ≠ 0` almost surely, for each fixed `w ≠ 0`.
2. `renorm L` increases squared distances in the mean by a factor at most `1 + ζ`, up to the change
   of the length.
3. `(1 - ζ) ≤ ∑ lam_i L_i L_iᵀ ≤ 1` outside an event of probability `ζ`.
4. `|L w|` is close to one for each fixed unit vector `w`. -/
theorem firstField {σ ζ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    ∃ (N₁ : ℕ) (C : ℝ), ∀ (N n : ℕ) (lam : Fin n → ℝ), N₁ ≤ N → (∀ i, 0 ≤ lam i) →
      (∀ i, lam i ≤ 1 - σ) → ∑ i, lam i = N →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (L : Ω → Vec n →L[ℝ] Vec N), Measurable L ∧
        (∀ w, w ≠ 0 → ∀ᵐ ω ∂P, L ω w ≠ 0) ∧
        (∀ y y' : Vec n, ∫⁻ ω, ‖renorm (L ω) y - renorm (L ω) y'‖ₑ ^ 2 ∂P ≤
          ENNReal.ofReal ((1 + ζ) * ‖y - y'‖ ^ 2 + C * (‖y‖ - ‖y'‖) ^ 2)) ∧
        P {ω | ¬ ∀ a : Vec N,
          (1 - ζ) * ‖a‖ ^ 2 ≤ ∑ i, lam i * ⟪a, L ω (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ∧
          ∑ i, lam i * ⟪a, L ω (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2} ≤
            ENNReal.ofReal ζ ∧
        ∀ w : Vec n, ‖w‖ = 1 →
          ∫⁻ ω, ENNReal.ofReal (|‖L ω w‖ ^ 2 - 1| - ζ) ∂P ≤ ENNReal.ofReal (ζ ^ 2 / N) := by
  obtain ⟨κ, β, hκ, hβ, hβκ, hev⟩ := exists_params hσ hσ1 hζ hζ1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  refine ⟨N₁, 1 + 1 / (ζ / 4), fun N n lam hN h0 h1 hsum => ?_⟩
  obtain ⟨hN0, hall⟩ := hN₁ N hN
  have h : Adm σ N lam := ⟨h0, h1, hsum⟩
  obtain ⟨hcoer, hmean, hbad, hlast⟩ := hall n lam h
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hc := h.cw_nonneg hσ
  have hb : 0 < β * N := by positivity
  refine ⟨Mat N n, inferInstance, stdGaussian (Mat N n), inferInstance,
    fieldL (cw lam) (β * N) (dw lam), measurable_fieldL hc hb _,
    fun w hw => ae_fieldL_ne_zero h hσ hN0 hb hw, fun y y' => ?_, ?_, fun w hw => ?_⟩
  · have hsimple : ∀ L : Vec n →L[ℝ] Vec N, ∀ x : Vec n,
        ‖renorm L x‖ₑ ^ 2 ≤ ENNReal.ofReal (‖x‖ ^ 2) := fun L x => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (norm_renorm_le L x) 2)
    have hCpos : 0 ≤ 1 + 1 / (ζ / 4) := by positivity
    rcases eq_or_ne y y' with rfl | hne
    · simp
    rcases eq_or_ne y 0 with rfl | hy
    · have h2 : ∀ L : Vec n →L[ℝ] Vec N, renorm L 0 = 0 := fun L => by simp [renorm]
      simp only [h2, zero_sub, eNorm_neg, norm_neg]
      refine (lintegral_mono fun G => hsimple _ y').trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ (1 + 1 / (ζ / 4)) * (‖(0 : Vec n)‖ - ‖y'‖) ^ 2 := by positivity
      nlinarith [sq_nonneg ‖y'‖, mul_nonneg hζ.le (sq_nonneg ‖y'‖)]
    rcases eq_or_ne y' 0 with rfl | hy'
    · have h2 : ∀ L : Vec n →L[ℝ] Vec N, renorm L 0 = 0 := fun L => by simp [renorm]
      simp only [h2, sub_zero]
      refine (lintegral_mono fun G => hsimple _ y).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ (1 + 1 / (ζ / 4)) * (‖y‖ - ‖(0 : Vec n)‖) ^ 2 := by positivity
      nlinarith [sq_nonneg ‖y‖, mul_nonneg hζ.le (sq_nonneg ‖y‖)]
    refine (lintegral_diff_le h hσ hN0 hβ (by positivity : 0 < ζ / 4) (by linarith) hmean
      (by positivity) hbad hy hy' hne).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_comm]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl
    have h3 : 0 < 1 - 3 * (ζ / 20) := by linarith
    have h4 : (1 + ζ / 20) / (1 - 3 * (ζ / 20)) ^ 2 ≤ 1 + 8 * (ζ / 20) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hζ hζ, mul_pos hζ (mul_pos hζ hζ)]
    calc (1 + ζ / 4) * ((1 + ζ / 20) / (1 - 3 * (ζ / 20)) ^ 2 + ζ / 10)
        ≤ (1 + ζ / 4) * (1 + 8 * (ζ / 20) + ζ / 10) := by gcongr
      _ ≤ 1 + ζ := by nlinarith
  · refine (measure_mono fun G hG => ?_).trans hcoer
    refine fun hG' => hG fun a => ?_
    rw [gram_fieldL hc hb (h.lam_mul_dw_sq hσ) G a]
    have h2 := inner_res_nonneg hc hb G a
    have h3 := inner_res_le_of_coercive hc hb (by positivity : 0 < κ * N) hG' a
    have h4 : β * N * ⟪a, res (cw lam) (β * N) G a⟫_ℝ ≤ ζ * ‖a‖ ^ 2 := by
      calc _ ≤ β * N * (‖a‖ ^ 2 / (κ * N)) := by gcongr
        _ = β / κ * ‖a‖ ^ 2 := by field_simp
        _ ≤ _ := by gcongr; rwa [div_le_iff₀ hκ]
    have h5 : 0 ≤ β * N * ⟪a, res (cw lam) (β * N) G a⟫_ℝ := by positivity
    constructor <;> linarith
  · simp only [norm_fieldL_sq hc hb]
    exact hlast w hw

end Determinant
