/-
The quadratic form `⟪g_i, Ω_i g_i⟫` is close to `Tr Ω` in the mean.
-/
module

public import Determinant.FirstField.Field
public import Determinant.Gaussian.Concentration

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

namespace Determinant.First

/-- `E f² = (E f)² + E (f - E f)²`. -/
theorem integral_sq_eq {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (h2 : MemLp f 2 μ) :
    ∫ y, f y ^ 2 ∂μ = (∫ y, f y ∂μ) ^ 2 + ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := by
  have h1 : Integrable f μ := h2.integrable one_le_two
  set a := ∫ y, f y ∂μ with ha
  have hd : Integrable (fun x => (f x - a) ^ 2) μ := (h2.sub (memLp_const a)).integrable_sq
  have h3 : ∀ x, f x ^ 2 = (f x - a) ^ 2 + (2 * a * f x - a ^ 2) := fun x => by ring
  have h4 : Integrable (fun x => 2 * a * f x) μ := h1.const_mul _
  have h5 : Integrable (fun x => 2 * a * f x - a ^ 2) μ := h4.sub (integrable_const _)
  rw [integral_congr_ae (ae_of_all _ h3), integral_add hd h5,
    integral_sub h4 (integrable_const _), integral_const_mul, integral_const, ← ha]
  simp only [probReal_univ, one_smul]
  ring

/-- The square of a Lipschitz function is close to its mean. -/
theorem integral_abs_sq_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {l : ℝ≥0}
    (hf : LipschitzWith l f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => |f x ^ 2 - ∫ y, f y ^ 2 ∂stdGaussian E|) (stdGaussian E) ∧
    ∫ x, |f x ^ 2 - ∫ y, f y ^ 2 ∂stdGaussian E| ∂stdGaussian E ≤
      20 * (l : ℝ) ^ 2 + s * (∫ y, f y ^ 2 ∂stdGaussian E) + 10 * (l : ℝ) ^ 2 / s := by
  set μ := stdGaussian E
  have h2 : MemLp f 2 μ := integrable_sq_of_lipschitz hf
  have hsq : Integrable (fun x => f x ^ 2) μ := h2.integrable_sq
  set a := ∫ y, f y ∂μ with ha
  have hV := stdGaussian_variance_le hf
  set V := ∫ x, (f x - a) ^ 2 ∂μ with hVdef
  have hd : Integrable (fun x => (f x - a) ^ 2) μ := (h2.sub (memLp_const a)).integrable_sq
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have hmean : ∫ y, f y ^ 2 ∂μ = a ^ 2 + V := integral_sq_eq h2
  have hint : Integrable (fun x => |f x ^ 2 - ∫ y, f y ^ 2 ∂μ|) μ :=
    (hsq.sub (integrable_const _)).abs
  refine ⟨hint, ?_⟩
  have hpt : ∀ x, |f x ^ 2 - ∫ y, f y ^ 2 ∂μ| ≤
      (f x - a) ^ 2 + (f x - a) ^ 2 / s + (s * a ^ 2 + V) := by
    intro x
    rw [hmean]
    have h3 : 2 * |a * (f x - a)| ≤ s * a ^ 2 + (f x - a) ^ 2 / s := by
      have h4 : s * a ^ 2 + (f x - a) ^ 2 / s - 2 * |a * (f x - a)| =
          (s * |a| - |f x - a|) ^ 2 / s := by
        rw [abs_mul, ← sq_abs a, ← sq_abs (f x - a)]; field_simp; ring
      have h5 : 0 ≤ (s * |a| - |f x - a|) ^ 2 / s := by positivity
      linarith
    have h6 : f x ^ 2 - (a ^ 2 + V) = (f x - a) ^ 2 + 2 * (a * (f x - a)) - V := by ring
    have h7 := abs_le.1 (le_refl |a * (f x - a)|)
    rw [h6, abs_le]
    constructor <;> nlinarith [sq_nonneg (f x - a)]
  have hd2 : Integrable (fun x => (f x - a) ^ 2 / s) μ := hd.div_const s
  have hd3 : Integrable (fun x => (f x - a) ^ 2 + (f x - a) ^ 2 / s) μ := hd.add hd2
  have hd4 : Integrable (fun x => (f x - a) ^ 2 + (f x - a) ^ 2 / s + (s * a ^ 2 + V)) μ :=
    hd3.add (integrable_const _)
  refine (integral_mono hint hd4 hpt).trans ?_
  rw [integral_add hd3 (integrable_const _), integral_add hd hd2, integral_div, ← hVdef,
    integral_const]
  have h8 : V / s ≤ 10 * (l : ℝ) ^ 2 / s := by gcongr
  have h9 : s * a ^ 2 ≤ s * (a ^ 2 + V) := by gcongr; linarith
  rw [hmean]
  simp only [probReal_univ, one_smul]
  linarith

variable {N n : ℕ} {c : Fin n → ℝ} {b : ℝ}

/-- For a fixed resolvent and an independent Gaussian vector. -/
theorem lintegral_quad_sub_tr (hc : ∀ i, 0 ≤ c i) (hb : 0 < b) (G : Mat N n) {s : ℝ}
    (hs : 0 < s) :
    ∫⁻ h : Vec N, ENNReal.ofReal |⟪h, res c b G h⟫_ℝ - tr (res c b G)| ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal (20 / b + s * (N / b) + 10 / (b * s)) := by
  set S := rt (res c b G) with hS
  have hSq : ∀ h, ‖S h‖ ^ 2 = ⟪h, res c b G h⟫_ℝ := norm_rt_res_sq hc hb G
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hb2 : √b ^ 2 = b := Real.sq_sqrt hb.le
  have hL : LipschitzWith (Real.toNNReal (1 / √b)) fun h => ‖S h‖ := by
    refine LipschitzWith.of_dist_le_mul fun h h' => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hSq, mul_pow, div_pow, hb2]
    refine (inner_res_le hc hb G _).trans_eq (by ring)
  obtain ⟨hint, hle⟩ := integral_abs_sq_sub_le hL hs
  have hmean : ∫ h, ‖S h‖ ^ 2 ∂stdGaussian (Vec N) = tr (res c b G) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_norm_sq_eq S (EuclideanSpace.basisFun (Fin N) ℝ),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _), tr]
    exact Finset.sum_congr rfl fun k _ => hSq _
  rw [hmean] at hint hle
  simp only [hSq] at hint hle
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  have htr := tr_res_le hc hb G
  rw [Real.coe_toNNReal _ (by positivity), div_pow, hb2, one_pow]
  have h1 : s * tr (res c b G) ≤ s * (N / b) := by gcongr
  have h2 : 10 * (1 / b) / s = 10 / (b * s) := by field_simp
  have h3 : 20 * (1 / b) = 20 / b := by ring
  rw [h2, h3]
  linarith

/-- `E |τ_i - Tr Ω| ≤ 32 / (β √N)` if `b = β N`. -/
theorem lintegral_tau_sub_tr (hc : ∀ i, 0 ≤ c i) {β : ℝ} (hβ : 0 < β) (hN : 0 < N) (i : Fin n) :
    ∫⁻ G : Mat N n, ENNReal.ofReal |tau c (β * N) i G - tr (res c (β * N) G)|
      ∂stdGaussian (Mat N n) ≤ ENNReal.ofReal (32 / (β * √N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 0 < β * N := by positivity
  set b := β * N with hbdef
  have hc' := update_nonneg hc i
  set F : Mat N n → ℝ≥0∞ := fun G =>
    ENNReal.ofReal |tau c b i G - tr (res (Function.update c i 0) b G)| with hF
  have hFm : Measurable F := by
    have h1 := continuous_tau (N := N) hc hb i
    have h2 := continuous_tr_res (N := N) hc' hb
    exact ENNReal.measurable_ofReal.comp (h1.sub h2).abs.measurable
  have hs1 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hs2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
  have hs3 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 hN1
  have hA : ∫⁻ G, F G ∂stdGaussian (Mat N n) ≤ ENNReal.ofReal (31 / (β * √N)) := by
    rw [← map_repl i, lintegral_map hFm (continuous_repl i).measurable,
      lintegral_prod (fun p => F (repl i p))
        (hFm.comp (continuous_repl i).measurable).aemeasurable]
    refine (lintegral_mono fun G => (?_ : _ ≤ ENNReal.ofReal (31 / (β * √N)))).trans_eq ?_
    · simp only [hF, tau, res_update_repl, col_repl_self]
      refine (lintegral_quad_sub_tr hc' hb G (one_div_pos.2 hs1)).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 20 / b + 1 / √N * (N / b) + 10 / (b * (1 / √N)) =
          20 / (β * √N) / √N + 11 / (β * √N) := by
        rw [hbdef, ← hs2, Real.sqrt_sq hs1.le]; field_simp; ring
      rw [h1]
      have h2 : 20 / (β * √N) / √N ≤ 20 / (β * √N) := div_le_self (by positivity) hs3
      have h3 : 31 / (β * √N) = 20 / (β * √N) + 11 / (β * √N) := by ring
      rw [h3]; linarith
    · simp
  have hpt : ∀ G : Mat N n, ENNReal.ofReal |tau c b i G - tr (res c b G)| ≤
      F G + ENNReal.ofReal (1 / b) := by
    intro G
    rw [hF, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (abs_sub_le _ (tr (res (Function.update c i 0) b G)) _).trans ?_
    gcongr
    exact abs_tr_update_sub_le hc hb i G
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hFm, lintegral_const, measure_univ, mul_one]
  refine (add_le_add hA le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 / b ≤ 1 / (β * √N) := by
    rw [hbdef]
    gcongr
    nlinarith
  have h3 : 32 / (β * √N) = 31 / (β * √N) + 1 / (β * √N) := by ring
  rw [h3]; linarith

end Determinant.First
