/-
The lower bound for a field with any density, and the slack of an almost optimal field.
-/
module

public import Determinant.Lower
public import Determinant.Slack.Real
public import Determinant.Slack.States

/-!
# Consequences of the linear lower bound

* `exists_energy_lower`: `B 1 ρ ≤ T(S) + C ∫ |∇√ρ|² + C ∫ ρ^(2/d) (ρ - |S|²)₊`.
* `exists_slack_linear`: `s ∫ ρ^(2/d) |slack|² ≤ C (j + s² B 1 ρ)` for a state and small `s > 0`,
  where `j` is the excess of the energy.
* `exists_slackDens_le`: the bound for all fields `W` with `|W| = √ρ` and Gram matrix at most one.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

theorem gradTerm_nonneg (G : Fin d → Rd d → ℝ) : 0 ≤ ∑ j, ∫ x, G j x ^ 2 :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-! ## Any density -/

/-- **Lower bound for a field with any density.** -/
theorem exists_energy_lower (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (S : Rd d → Vec n), Measurable S → MemLp S 2 volume →
        (∀ u : Vec n, ∫ x, ⟪S x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) → energy S ≠ ⊤ →
        B 1 ρ ≤ (energy S).toReal + C * (∑ j, ∫ x, G j x ^ 2) +
          C * ∫ x, ρ x ^ ((2 : ℝ) / d) * max (ρ x - ‖S x‖ ^ 2) 0 := by
  obtain ⟨C, s₀, hC, hs₀, -, h⟩ := exists_effPot hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
  set κ : ℝ := (1 + (2 : ℝ) / d) * tfConst d 1 with hκ
  have hκ0 : 0 < κ := mul_pos (by positivity) (tfConst_one_pos hd)
  refine ⟨2 * C + 1 + 3 * κ, by positivity, fun ρ G hρm hρ n S hSm hSL hSG hSE => ?_⟩
  obtain ⟨M, hMm, hM1, hM2, hM3, hM4⟩ := h ρ G hρm hρ
  set p : ℝ := ∑ j, ∫ x, G j x ^ 2 with hp
  have hp0 : 0 ≤ p := gradTerm_nonneg G
  have hθ (x : Rd d) : 0 ≤ ρ x ^ ((2 : ℝ) / d) := Real.rpow_nonneg (hρ.nonneg x) _
  have hM0 (x : Rd d) : 0 ≤ M x := by nlinarith [hM1 x, mul_nonneg hκ0.le (hθ x)]
  have hMa (x : Rd d) : |M x| ≤ 3 * κ * ρ x ^ ((2 : ℝ) / d) := by
    rw [abs_of_nonneg (hM0 x)]; linarith [hM2 x]
  -- the field, cut off at the length `√ρ`
  set S' : Rd d → Vec n := fun x => retr (√(ρ x)) (S x) with hS'
  have hS'n (x : Rd d) : ‖S' x‖ = min ‖S x‖ √(ρ x) := norm_retr (Real.sqrt_nonneg _) _
  have hS'm : Measurable S' :=
    ((hSm.norm.min hρm.sqrt).div hSm.norm).smul hSm
  have hS'ρ (x : Rd d) : ‖S' x‖ ^ 2 ≤ ρ x := by
    rw [hS'n, ← Real.sq_sqrt (hρ.nonneg x)]
    have h1 : 0 ≤ min ‖S x‖ √(ρ x) := le_min (norm_nonneg _) (Real.sqrt_nonneg _)
    gcongr
    rw [Real.sq_sqrt (hρ.nonneg x)]
    exact min_le_right _ _
  have hS'L : MemLp S' 2 volume :=
    memLp_of_norm_sq_le hρ hS'm zero_le_one fun x => by rw [one_mul]; exact hS'ρ x
  have hS'd (x : Rd d) : ρ x - ‖S' x‖ ^ 2 = max (ρ x - ‖S x‖ ^ 2) 0 := by
    rw [hS'n]
    rcases le_total ‖S x‖ √(ρ x) with h1 | h1
    · have h2 : ‖S x‖ ^ 2 ≤ ρ x := by
        rw [← Real.sq_sqrt (hρ.nonneg x)]; gcongr
      rw [min_eq_left h1, max_eq_left (by linarith)]
    · have h2 : ρ x ≤ ‖S x‖ ^ 2 := by
        rw [← Real.sq_sqrt (hρ.nonneg x)]; gcongr
      rw [min_eq_right h1, Real.sq_sqrt (hρ.nonneg x), max_eq_right (by linarith), sub_self]
  have hS'G (u : Vec n) : ∫ x, ⟪S' x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine (integral_mono (hS'L.inner_const (𝕜 := ℝ) u).integrable_sq
      (hSL.inner_const (𝕜 := ℝ) u).integrable_sq fun x => ?_).trans (hSG u)
    exact sq_le_sq.2 (abs_inner_retr_le (Real.sqrt_nonneg _) _ _)
  obtain ⟨hS'E, hS'T⟩ := toReal_energy_le_of_sq_le_add hρ hS'L hSL hSE zero_le_one fun x y => by
    rw [one_mul]
    exact norm_retr_sub_sq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _ _
  have h1 := hM4 0 (by simpa using hs₀.le) n S' hS'm hS'G
    (fun x => by linarith [hS'ρ x, hρ.nonneg x]) hS'E
  simp only [add_zero, one_mul, Real.one_rpow] at h1
  -- the two parts of the potential energy
  have hm1 : Measurable fun x => ‖S' x‖ ^ 2 := hS'm.norm.pow_const 2
  have hm2 : Measurable fun x => max (ρ x - ‖S x‖ ^ 2) 0 :=
    (hρm.sub (hSm.norm.pow_const 2)).max measurable_const
  have hb1 (x : Rd d) : |‖S' x‖ ^ 2| ≤ 1 * ρ x := by
    rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact hS'ρ x
  have hb2 (x : Rd d) : |max (ρ x - ‖S x‖ ^ 2) 0| ≤ 1 * ρ x := by
    rw [abs_of_nonneg (le_max_right _ _), one_mul]
    exact max_le (by linarith [sq_nonneg ‖S x‖]) (hρ.nonneg x)
  have hi1 := integrable_weight_mul hd hρ hMm hm1 hMa hb1
  have hi2 := integrable_weight_mul hd hρ hMm hm2 hMa hb2
  have hi3 := integrable_rpow_mul hd hρm hρ hm2 hb2
  have h2 : ∫ x, M x * ρ x =
      (∫ x, M x * ‖S' x‖ ^ 2) + ∫ x, M x * max (ρ x - ‖S x‖ ^ 2) 0 := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← hS'd]
    ring
  have h3 : ∫ x, M x * max (ρ x - ‖S x‖ ^ 2) 0 ≤
      3 * κ * ∫ x, ρ x ^ ((2 : ℝ) / d) * max (ρ x - ‖S x‖ ^ 2) 0 := by
    rw [← integral_const_mul]
    refine integral_mono hi2 (hi3.const_mul _) fun x => ?_
    simp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hMa x)) (le_max_right _ _)
  have h4 : 0 ≤ ∫ x, ρ x ^ ((2 : ℝ) / d) * max (ρ x - ‖S x‖ ^ 2) 0 :=
    integral_nonneg fun x => mul_nonneg (hθ x) (le_max_right _ _)
  nlinarith [mul_nonneg hκ0.le hp0, mul_nonneg hC h4, hM3, h1, h2, h3, hS'T]

/-! ## The slack in the potential energy -/

section Halves

variable {n : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- The factors of the two fields `W_±`: `√(1 + σ (1 - lam_i)/2)`, `σ = ±1`. -/
def slackHalf (lam : Fin n → ℝ) (σ : ℝ) (i : Fin n) : ℝ := √(1 + σ * (1 - lam i) / 2)

theorem slackHalf_sq (h : IsState ρ W lam) {σ : ℝ} (hσ : |σ| ≤ 1) (i : Fin n) :
    slackHalf lam σ i ^ 2 = 1 + σ * (1 - lam i) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hσ
  exact Real.sq_sqrt (by nlinarith [h.nonneg i, h.le_one i])

theorem slackHalf_gram (h : IsState ρ W lam) (hρ : Admissible ρ G) {σ : ℝ} (hσ : |σ| ≤ 1)
    (u : Vec n) : ∫ x, ⟪scale (slackHalf lam σ) W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  refine gram_scale h.gram (h.memLp hρ) _ (fun i => ?_) u
  rw [slackHalf_sq h hσ]
  obtain ⟨h1, h2⟩ := abs_le.1 hσ
  have h3 : 0 ≤ (1 - lam i) * lam i := mul_nonneg (sub_nonneg.2 (h.le_one i)) (h.nonneg i)
  nlinarith [h.nonneg i, h.le_one i]

theorem slackHalf_norm_sq (h : IsState ρ W lam) (hρ : Admissible ρ G) {σ : ℝ} (hσ : |σ| ≤ 1)
    (x : Rd d) : ‖scale (slackHalf lam σ) W x‖ ^ 2 = ρ x + σ / 2 * slackDens W x := by
  rw [norm_scale_sq, slackDens_eq_sum h.gram (h.memLp hρ), ← h.norm_sq hρ,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [slackHalf_sq h hσ]; ring

/-- `T(W_σ) = T(W) + (σ/2) T(slack)`. -/
theorem slackHalf_energy (h : IsState ρ W lam) (hρ : Admissible ρ G) (hE : energy W ≠ ⊤) {σ : ℝ}
    (hσ : |σ| ≤ 1) : (energy (scale (slackHalf lam σ) W)).toReal =
      (energy W).toReal + σ / 2 * (energy (slack lam W)).toReal := by
  rw [toReal_energy_scale (h.memLp hρ) hE, slack_eq_scale, toReal_energy_scale (h.memLp hρ) hE,
    toReal_energy_eq_sum hE, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slackHalf_sq h hσ, Real.sq_sqrt (sub_nonneg.2 (h.le_one i))]
  ring

end Halves

/-- The linear form of the slack bound for a state. -/
theorem exists_slack_linear (hd : 2 ≤ d) : ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam → energy W ≠ ⊤ →
        ∀ s : ℝ, 0 < s → s ≤ s₀ → s * ∫ x, ρ x ^ ((2 : ℝ) / d) * slackDens W x ≤
          C * (max ((energy W).toReal - B 1 ρ) 0 + (∑ j, ∫ x, G j x ^ 2) + s ^ 2 * B 1 ρ) := by
  obtain ⟨C, s₀, hC, hs₀, hs₁, h⟩ := exists_effPot hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
  set κ : ℝ := (1 + (2 : ℝ) / d) * tfConst d 1 with hκ
  have hκ0 : 0 < κ := mul_pos (by positivity) (tfConst_one_pos hd)
  set a : ℝ := 1 + (d : ℝ) / 2 with ha
  set D : ℝ := a ^ 2 * Real.exp (a ^ 2 / 2) with hD
  have hD0 : 0 ≤ D := by positivity
  set Q : ℝ := 2 + 4 * C + D * (2 / d) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨3 / κ * Q, s₀, by positivity, hs₀, fun ρ G hρm hρ n W lam hW hE s hs hs' => ?_⟩
  obtain ⟨M, hMm, hM1, hM2, hM3, hM4⟩ := h ρ G hρm hρ
  set p : ℝ := ∑ j, ∫ x, G j x ^ 2 with hp
  have hp0 : 0 ≤ p := gradTerm_nonneg G
  have hb0 : 0 ≤ B 1 ρ := B_nonneg 1 hρ.nonneg
  have hθ (x : Rd d) : 0 ≤ ρ x ^ ((2 : ℝ) / d) := Real.rpow_nonneg (hρ.nonneg x) _
  have hM0 (x : Rd d) : 0 ≤ M x := by nlinarith [hM1 x, mul_nonneg hκ0.le (hθ x)]
  have hMa (x : Rd d) : |M x| ≤ 3 * κ * ρ x ^ ((2 : ℝ) / d) := by
    rw [abs_of_nonneg (hM0 x)]; linarith [hM2 x]
  have hz0 := slackDens_nonneg (hW.gram_le hρ)
  have hz1 (x : Rd d) : slackDens W x ≤ ρ x := (slackDens_le W x).trans (hW.norm_sq hρ x).le
  have hzm := measurable_slackDens hW.measurable
  have hza (x : Rd d) : |slackDens W x| ≤ 1 * ρ x := by
    rw [abs_of_nonneg (hz0 x), one_mul]; exact hz1 x
  have hiρ := integrable_weight_mul hd hρ hMm hρm hMa
    (c' := 1) fun x => by rw [abs_of_nonneg (hρ.nonneg x), one_mul]
  have hiz := integrable_weight_mul hd hρ hMm hzm hMa hza
  -- the bound for one of the two fields
  have key {σ : ℝ} (hσ : |σ| = 1) :
      (1 + σ * s) * ((∫ x, M x * ρ x) + σ / 2 * ∫ x, M x * slackDens W x) ≤
        (energy W).toReal + σ / 2 * (energy (slack lam W)).toReal +
          (1 + σ * s) ^ a * ((2 : ℝ) / d * B 1 ρ) + C * p := by
    have h1 := hM4 (σ * s) (by rw [abs_mul, hσ, one_mul, abs_of_pos hs]; exact hs') n
      (scale (slackHalf lam σ) W) (measurable_scale _ hW.measurable) (slackHalf_gram hW hρ hσ.le)
      (fun x => by
        rw [slackHalf_norm_sq hW hρ hσ.le]
        have h2 := abs_le.1 hσ.le
        nlinarith [hz0 x, hz1 x, hρ.nonneg x])
      (energy_scale_ne_top (hW.memLp hρ) hE _)
    rw [slackHalf_energy hW hρ hE hσ.le] at h1
    have h2 : ∫ x, M x * ‖scale (slackHalf lam σ) W x‖ ^ 2 =
        (∫ x, M x * ρ x) + σ / 2 * ∫ x, M x * slackDens W x := by
      rw [← integral_const_mul, ← integral_add hiρ (hiz.const_mul _)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      rw [slackHalf_norm_sq hW hρ hσ.le]
      ring
    rwa [h2] at h1
  have k1 := key (σ := 1) (by simp)
  have k2 := key (σ := -1) (by simp)
  have k3 : κ / 3 * ∫ x, ρ x ^ ((2 : ℝ) / d) * slackDens W x ≤ ∫ x, M x * slackDens W x := by
    rw [← integral_const_mul]
    refine integral_mono ((integrable_rpow_mul hd hρm hρ hzm hza).const_mul _) hiz fun x => ?_
    simp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [hM1 x]) (hz0 x)
  have k4 : (1 + s) ^ a + (1 - s) ^ a ≤ 2 + D * s ^ 2 :=
    rpow_add_rpow_le (by positivity) (by rw [abs_of_pos hs]; linarith)
  have k5 : ((1 + s) ^ a + (1 - s) ^ a) * ((2 : ℝ) / d * B 1 ρ) ≤
      (2 + D * s ^ 2) * ((2 : ℝ) / d * B 1 ρ) := by gcongr
  set Z : ℝ := ∫ x, ρ x ^ ((2 : ℝ) / d) * slackDens W x with hZ
  set e : ℝ := max ((energy W).toReal - B 1 ρ) 0 with he
  have he1 : (energy W).toReal - B 1 ρ ≤ e := le_max_left _ _
  have he0 : 0 ≤ e := le_max_right _ _
  have k6 : κ / 3 * (s * Z) ≤ Q * (e + p + s ^ 2 * B 1 ρ) := by
    have k7 : s * (κ / 3 * Z) ≤ s * ∫ x, M x * slackDens W x := by gcongr
    have k8 : κ / 3 * (s * Z) ≤ 2 * e + 4 * C * p + D * (2 / d) * (s ^ 2 * B 1 ρ) := by
      have e1 : (1 + 1 * s) = 1 + s := by ring
      have e2 : (1 + -1 * s) = 1 - s := by ring
      rw [e1] at k1
      rw [e2] at k2
      nlinarith [k1, k2, k5, k7, hM3]
    have k9 : 0 ≤ s ^ 2 * B 1 ρ := by positivity
    have k10 : 0 ≤ D * (2 / d) := by positivity
    refine k8.trans ?_
    calc _ ≤ Q * e + Q * p + Q * (s ^ 2 * B 1 ρ) := by
          gcongr <;> linarith
      _ = _ := by ring
  calc s * Z = 3 / κ * (κ / 3 * (s * Z)) := by field_simp
    _ ≤ 3 / κ * (Q * (e + p + s ^ 2 * B 1 ρ)) := by gcongr
    _ = _ := by ring

/-- **The slack of an almost optimal field is small**, for every field with `|W| = √ρ` and Gram
matrix at most one. -/
theorem exists_slackDens_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n), Measurable W → (∀ x, ‖W x‖ = √(ρ x)) →
        (∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) → energy W ≠ ⊤ →
        ∀ j : ℝ, max ((energy W).toReal - B 1 ρ) 0 + (∑ j, ∫ x, G j x ^ 2) ≤ j →
        ∫ x, ρ x ^ ((2 : ℝ) / d) * slackDens W x ≤ C * (√(j * B 1 ρ) + j) := by
  obtain ⟨C, s₀, hC, hs₀, h⟩ := exists_slack_linear hd
  have hK := tfConst_one_pos hd
  refine ⟨2 * C + (tfConst d 1)⁻¹ / s₀ ^ 2, by positivity,
    fun ρ G hρm hρ n W hWm hWn hWG hWE j hj => ?_⟩
  have hWL : MemLp W 2 volume := memLp_of_norm_sq_le hρ hWm zero_le_one fun x => by
    rw [hWn, Real.sq_sqrt (hρ.nonneg x), one_mul]
  obtain ⟨Y, lam, hY, hYE, hYz⟩ := exists_isState hWm hWL hWn hWG
  have hj0 : 0 ≤ j := (add_nonneg (le_max_right _ _) (gradTerm_nonneg G)).trans hj
  have hb0 : 0 ≤ B 1 ρ := B_nonneg 1 hρ.nonneg
  simp_rw [← hYz]
  refine slack_optimize hj0 hb0 hC (by positivity) hs₀ ?_ fun s hs hs' => ?_
  · have h1 : (tfConst d 1)⁻¹ * B 1 ρ = ∫ x, ρ x ^ (1 + (2 : ℝ) / d) := by
      rw [B, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
    rw [h1]
    have hz0 := slackDens_nonneg (hY.gram_le hρ)
    have hz1 (x : Rd d) : slackDens Y x ≤ ρ x := (slackDens_le Y x).trans (hY.norm_sq hρ x).le
    refine integral_mono (integrable_rpow_mul hd hρm hρ (measurable_slackDens hY.measurable)
      (c := 1) fun x => ?_) ((mainTheorem d hd).1 ρ G hρ) fun x => ?_
    · rw [abs_of_nonneg (hz0 x), one_mul]; exact hz1 x
    · simp only
      rw [← rpow_mul_self hd hρ]
      exact mul_le_mul_of_nonneg_left (hz1 x) (Real.rpow_nonneg (hρ.nonneg x) _)
  · refine (h ρ G hρm hρ n Y lam hY (hYE ▸ hWE) s hs hs').trans ?_
    rw [hYE]
    gcongr

end Determinant
