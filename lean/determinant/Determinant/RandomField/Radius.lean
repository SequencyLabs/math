/-
The length of a standard Gaussian vector `g` in `ℝᴺ` is close to `√N`.
-/
module

public import Determinant.RandomField.Moments

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Determinant.Second

/-- The length is 1-Lipschitz. -/
theorem lipschitz_norm {N : ℕ} : LipschitzWith 1 fun g : Vec N => ‖g‖ := lipschitzWith_one_norm

/-- The mean length lies between `N - 10` and `N`, after squaring. -/
theorem sq_integral_norm {N : ℕ} :
    (N : ℝ) - 10 ≤ (∫ g, ‖g‖ ∂stdGaussian (Vec N)) ^ 2 ∧
      (∫ g, ‖g‖ ∂stdGaussian (Vec N)) ^ 2 ≤ N := by
  have hm := integrable_sq_of_lipschitz (lipschitz_norm (N := N))
  have hv := stdGaussian_variance_le (lipschitz_norm (N := N))
  set m := ∫ g, ‖g‖ ∂stdGaussian (Vec N) with hmdef
  have h1 : ∫ g, ‖g‖ ^ 2 ∂stdGaussian (Vec N) = N := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun g => by positivity) (by fun_prop),
      lintegral_norm_sq, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  have hi := hm.integrable (by norm_num)
  have h2 : ∫ g, (‖g‖ - m) ^ 2 ∂stdGaussian (Vec N) = N - m ^ 2 := by
    have h3 : ∀ g : Vec N, (‖g‖ - m) ^ 2 = ‖g‖ ^ 2 - (2 * m * ‖g‖ - m ^ 2) := fun g => by ring
    simp_rw [h3]
    have h4 : Integrable (fun g : Vec N => 2 * m * ‖g‖ - m ^ 2) (stdGaussian (Vec N)) :=
      (hi.const_mul _).sub (integrable_const _)
    rw [integral_sub hm.integrable_sq h4,
      integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, h1, ← hmdef]
    simp
    ring
  have h4 : 0 ≤ ∫ g, (‖g‖ - m) ^ 2 ∂stdGaussian (Vec N) := integral_nonneg fun _ => sq_nonneg _
  rw [h2] at hv h4
  simp only [NNReal.coe_one, one_pow, mul_one] at hv
  constructor <;> linarith

/-- Where `|g|` is close to its mean, `|g|² / N` is close to one. -/
theorem abs_sq_sub_one_le {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hNs : 60 / s ≤ N) {g : Vec N}
    (hg : |‖g‖ - ∫ y, ‖y‖ ∂stdGaussian (Vec N)| < s * √N / 6) :
    |‖(√(N : ℝ))⁻¹ • g‖ ^ 2 - 1| ≤ s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  have hr2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN'.le
  obtain ⟨h1, h2⟩ := sq_integral_norm (N := N)
  set m := ∫ g, ‖g‖ ∂stdGaussian (Vec N)
  have hm0 : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  set r := √(N : ℝ)
  have hmr : m ≤ r := by
    rw [← hr2] at h2
    exact (sq_le_sq₀ hm0 hr.le).1 h2
  have hsN : 60 ≤ s * r ^ 2 := by
    rw [hr2]; rwa [div_le_iff₀ hs, mul_comm] at hNs
  have hmr2 : r - s * r / 6 ≤ m := by
    by_contra hcon
    push Not at hcon
    rw [← hr2] at h1
    have h3 : m ^ 2 ≤ m * r := by nlinarith
    nlinarith
  rw [abs_lt] at hg
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le]
  have h5 : (r⁻¹ * ‖g‖) ≤ 1 + s / 6 := by
    rw [inv_mul_le_iff₀ hr]; nlinarith
  have h6 : 1 - s / 3 ≤ r⁻¹ * ‖g‖ := by
    rw [le_inv_mul_iff₀ hr]; nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- `E (||g|²/N - 1| - s)₊` is much smaller than `1/N`. -/
theorem lintegral_radius {s δ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∫⁻ g, ENNReal.ofReal (|‖(√(N : ℝ))⁻¹ • g‖ ^ 2 - 1| - s) ∂stdGaussian (Vec N) ≤
        ENNReal.ofReal (δ / N) := by
  obtain ⟨C, hC0, hC⟩ := lintegral_norm_pow_four
  have hlim : Tendsto (fun N : ℕ => (C + 1) * (1 / (N : ℝ)) +
      2 * ((N : ℝ) ^ 3 * Real.exp (-(s ^ 2 / 180)) ^ N)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C + 1)
    have h2 := (tendsto_pow_const_mul_const_pow_of_lt_one 3
      (Real.exp_pos (-(s ^ 2 / 180))).le
      (Real.exp_lt_one_iff.2 (by have := sq_pos_of_pos hs; linarith))).const_mul 2
    simpa using h1.add h2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max N₁ (max 1 ⌈60 / s⌉₊), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 0 < N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : 60 / s ≤ N := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN2
  have hr : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  have hr2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN'.le
  set A : Set (Vec N) := {g | s * √N / 6 ≤ |‖g‖ - ∫ y, ‖y‖ ∂stdGaussian (Vec N)|} with hA
  have hAm : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  have hPA : stdGaussian (Vec N) A ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / 180)) ^ N) := by
    have := stdGaussian_concentration (lipschitz_norm (N := N)) (t := s * √N / 6) (by positivity)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussian (Vec N)) _)]
    refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
    rw [← Real.exp_natCast_mul, NNReal.coe_one, div_pow, mul_pow, hr2]
    congr 2
    ring
  have hpt : ∀ g : Vec N, ENNReal.ofReal (|‖(√(N : ℝ))⁻¹ • g‖ ^ 2 - 1| - s) ≤
      ENNReal.ofReal (1 / (N : ℝ) ^ 4) * ENNReal.ofReal (‖g‖ ^ 4) +
        ENNReal.ofReal (1 / (N : ℝ) ^ 2) +
          A.indicator (fun _ => ENNReal.ofReal ((N : ℝ) ^ 2)) g := by
    intro g
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_mem hg, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, mul_pow, inv_pow, hr2]
      set q := (N : ℝ)⁻¹ * ‖g‖ ^ 2 with hq
      have hq0 : 0 ≤ q := by positivity
      have e1 : 1 / (N : ℝ) ^ 4 * ‖g‖ ^ 4 = (1 / (N : ℝ) ^ 2) * q ^ 2 := by
        rw [hq]; field_simp
      rw [e1]
      set k := (N : ℝ) ^ 2 with hk
      have hk0 : 0 < k := by positivity
      have h7 : |q - 1| ^ 2 ≤ q ^ 2 + 1 := by rw [sq_abs]; nlinarith
      have h8 : |q - 1| ≤ 1 / k * |q - 1| ^ 2 + k := by
        have h9 : 1 / k * |q - 1| ^ 2 + k - |q - 1| =
            1 / k * ((|q - 1| - k / 2) ^ 2 + 3 / 4 * k ^ 2) := by field_simp; ring
        have h10 : 0 ≤ 1 / k * ((|q - 1| - k / 2) ^ 2 + 3 / 4 * k ^ 2) := by positivity
        linarith
      have h11 : 1 / k * |q - 1| ^ 2 ≤ 1 / k * (q ^ 2 + 1) := by gcongr
      linarith
    · have := abs_sq_sub_one_le hN2 hs hs1 hN3 (g := g) (not_le.1 hg)
      rw [ENNReal.ofReal_of_nonpos (by linarith)]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator hAm), lintegral_indicator_const hAm,
    lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop), lintegral_const,
    measure_univ, mul_one]
  refine (add_le_add (add_le_add (mul_le_mul_right (hC N) _) le_rfl)
    (mul_le_mul_right hPA _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hN₁ N hN1
  rw [le_div_iff₀ hN']
  refine le_trans (le_of_eq ?_) this.le
  field_simp

end Determinant.Second
