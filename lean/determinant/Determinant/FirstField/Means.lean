/-
The mean of `|L_i|²` is close to one for each column `L_i`.
-/
module

public import Determinant.FirstField.SmallEig
public import Determinant.FirstField.Trace

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal NNReal Topology

namespace Determinant.First

variable {N n : ℕ} {σ : ℝ} {lam : Fin n → ℝ}

/-- `(1/N) ∑ c_i |τ_i - m|`. -/
def err (c : Fin n → ℝ) (b : ℝ) (G : Mat N n) : ℝ :=
  (∑ i, c i * |tau c b i G - tr (res c b G)|) / N

/-- The self-consistent equation for `m = Tr Ω`. -/
theorem abs_one_sub_tr_le (h : Adm σ N lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hN : 0 < N) {b : ℝ}
    (hb : 0 < b) (G : Mat N n) :
    |1 - tr (res (cw lam) b G)| * σ ≤ (1 + tr (res (cw lam) b G)) *
      (b * tr (res (cw lam) b G) / N + err (cw lam) b G) := by
  have hc := h.cw_nonneg hσ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set c := cw lam with hcdef
  set m := tr (res c b G) with hm
  have hm0 : 0 ≤ m := tr_res_nonneg hc hb G
  have hτ := fun i => tau_nonneg hc hb i G
  have h1 := trace_identity hc hb G
  simp only [inner_res_col hc hb] at h1
  set W := ∑ i, lam i / (1 + c i * m) with hW
  have hkey : (1 - m) * W = b * m + ∑ i, (c i * (tau c b i G / (1 + c i * tau c b i G)) -
      c i * m / (1 + c i * m)) := by
    rw [Finset.sum_sub_distrib]
    have h2 : (1 - m) * W = ∑ i, lam i - ∑ i, c i * m / (1 + c i * m) := by
      rw [hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hci := hc i
      have h3 : 0 < 1 + c i * m := by positivity
      have h4 : 0 < 1 + c i := by positivity
      rw [← h.cw_div hσ i, ← hcdef]
      field_simp; ring
    rw [h2, h.sum]
    linarith
  have hsum : |∑ i, (c i * (tau c b i G / (1 + c i * tau c b i G)) -
      c i * m / (1 + c i * m))| ≤ N * err c b G := by
    rw [err, mul_div_cancel₀ _ hN0.ne']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h3 : 1 ≤ 1 + c i * m := by have := mul_nonneg (hc i) hm0; linarith
    have h4 : 1 ≤ 1 + c i * tau c b i G := by have := mul_nonneg (hc i) (hτ i); linarith
    have h5 : c i * (tau c b i G / (1 + c i * tau c b i G)) - c i * m / (1 + c i * m) =
        c i * (tau c b i G - m) / ((1 + c i * tau c b i G) * (1 + c i * m)) := by
      field_simp; ring
    rw [h5, abs_div, abs_mul, abs_of_nonneg (hc i),
      abs_of_pos (by positivity : 0 < (1 + c i * tau c b i G) * (1 + c i * m))]
    exact div_le_self (mul_nonneg (hc i) (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le h4 h3)
  have hWl : N * σ / (1 + m) ≤ W := by
    rw [hW, ← h.sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : 0 < 1 + c i * m := by have := hc i; positivity
    rw [div_le_div_iff₀ (by positivity) h3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
    have h4 := h.cw_le_inv hσ i
    rw [le_div_iff₀ hσ] at h4
    have h5 : cw lam i * σ * m ≤ 1 * m := by gcongr
    have h6 : σ * (1 + c i * m) = σ + cw lam i * σ * m := by rw [hcdef]; ring
    linarith
  have hW0 : 0 ≤ W := le_trans (by positivity) hWl
  have h7 : |1 - m| * W ≤ b * m + N * err c b G := by
    rw [← abs_of_nonneg hW0, ← abs_mul, hkey]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (by positivity))) hsum)
  have h8 : |1 - m| * (N * σ / (1 + m)) ≤ b * m + N * err c b G :=
    (mul_le_mul_of_nonneg_left hWl (abs_nonneg _)).trans h7
  have h9 : |1 - m| * (N * σ / (1 + m)) = N * (|1 - m| * σ) / (1 + m) := by ring
  rw [h9, div_le_iff₀ (by positivity)] at h8
  have h10 : (1 + m) * (b * m / N + err c b G) = (b * m + N * err c b G) * (1 + m) / N := by
    field_simp
  rw [h10, le_div_iff₀ hN0]
  linarith

/-- The real inequality behind the mean of `m`. -/
theorem abs_one_sub_le_of {m δ e B : ℝ} (hm : 0 ≤ m) (hmB : m ≤ B) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (he : 0 ≤ e) (h : |1 - m| ≤ (1 + m) * (δ + e)) : |1 - m| ≤ 4 * δ + (8 + 4 * B) * e := by
  have hB : 0 ≤ B := hm.trans hmB
  have h1 := abs_le.1 (le_refl |1 - m|)
  have hBe : 0 ≤ B * e := by positivity
  rcases le_or_gt e (1 / 4) with he1 | he1
  · have h2 : |1 - m| ≤ (2 + |1 - m|) * (δ + e) :=
      h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h3 : |1 - m| * (δ + e) ≤ |1 - m| * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    nlinarith
  · have h2 : |1 - m| ≤ 1 + B := by rw [abs_le]; constructor <;> linarith
    nlinarith

/-- The error term is nonnegative. -/
theorem err_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (b : ℝ) (G : Mat N n) : 0 ≤ err c b G :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (abs_nonneg _)) N.cast_nonneg

/-- The pointwise bound for `|L_i|² - 1`. -/
theorem abs_col_sub_one_le (h : Adm σ N lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hN : 0 < N) {κ β : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (hβκ : β / (κ * σ) ≤ 1 / 4) (i : Fin n) (G : Mat N n) :
    |(1 + cw lam i) * ⟪col i G, res (cw lam) (β * N) G (col i G)⟫_ℝ - 1| ≤
      |tau (cw lam) (β * N) i G - tr (res (cw lam) (β * N) G)| +
        (4 * (β / (κ * σ)) + (8 + 4 * (1 / β)) / σ * err (cw lam) (β * N) G +
          Set.indicator {G | ¬ Coer κ lam G} (fun _ => 1 + 1 / β) G) := by
  have hc := h.cw_nonneg hσ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < β * N := by positivity
  have hci := hc i
  have hτ := tau_nonneg hc hb i G
  have hm0 := tr_res_nonneg hc hb G
  have hm1 : tr (res (cw lam) (β * N) G) ≤ 1 / β :=
    (tr_res_le hc hb G).trans_eq (by field_simp)
  have he := err_nonneg hc (β * N) G
  have hkey := abs_one_sub_tr_le h hσ hσ1 hN hb G
  rw [inner_res_col hc hb]
  set c := cw lam
  set m := tr (res c (β * N) G) with hm
  set τ := tau c (β * N) i G
  have h1 : 1 ≤ 1 + c i * τ := by have := mul_nonneg hci hτ; linarith
  have h2 : (1 + c i) * (τ / (1 + c i * τ)) - 1 = (τ - 1) / (1 + c i * τ) := by
    field_simp; ring
  have h3 : |(1 + c i) * (τ / (1 + c i * τ)) - 1| ≤ |τ - 1| := by
    rw [h2, abs_div, abs_of_pos (by positivity : 0 < 1 + c i * τ)]
    exact div_le_self (abs_nonneg _) h1
  refine h3.trans ((abs_sub_le τ m 1).trans (add_le_add le_rfl ?_))
  rw [abs_sub_comm]
  by_cases hG : Coer κ lam G
  · have h4 : m ≤ N / (κ * N) := tr_res_le_of_coercive hc hb (by positivity) hG
    rw [Set.indicator_of_notMem (by simpa using hG), add_zero]
    have h5 : |1 - m| ≤ (1 + m) * (β / (κ * σ) + err c (β * N) G / σ) := by
      have h6 : β * N * m / N ≤ β / κ := by
        have : β * N * m / N ≤ β * N * (N / (κ * N)) / N := by gcongr
        refine this.trans_eq (by field_simp)
      have h7 : (1 + m) * (β / (κ * σ) + err c (β * N) G / σ) =
          (1 + m) * (β / κ + err c (β * N) G) / σ := by field_simp
      rw [h7, le_div_iff₀ hσ]
      exact hkey.trans (by gcongr)
    refine (abs_one_sub_le_of hm0 hm1 (by positivity) hβκ (by positivity) h5).trans_eq ?_
    ring
  · rw [Set.indicator_of_mem (by simpa using hG)]
    have h8 : |1 - m| ≤ 1 + 1 / β := by
      rw [abs_le]
      have : 0 < 1 / β := by positivity
      constructor <;> linarith
    have h9 : 0 ≤ 4 * (β / (κ * σ)) + (8 + 4 * (1 / β)) / σ * err c (β * N) G := by positivity
    linarith

/-- The mean of the error term. -/
theorem lintegral_err_le (h : Adm σ N lam) (hσ : 0 < σ) (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ G : Mat N n, ENNReal.ofReal (err (cw lam) (β * N) G) ∂stdGaussian (Mat N n) ≤
      ENNReal.ofReal (32 / (σ * β * √N)) := by
  have hc := h.cw_nonneg hσ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < β * N := by positivity
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have h1 : ∀ G : Mat N n, ENNReal.ofReal (err (cw lam) (β * N) G) =
      ∑ i, ENNReal.ofReal (cw lam i / N) *
        ENNReal.ofReal |tau (cw lam) (β * N) i G - tr (res (cw lam) (β * N) G)| := by
    intro G
    have h2 : ∀ i, 0 ≤ cw lam i / N := fun i => div_nonneg (hc i) hN0.le
    simp only [← ENNReal.ofReal_mul (h2 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (h2 i) (abs_nonneg _), err,
      Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm : ∀ i, Measurable fun G : Mat N n =>
      ENNReal.ofReal |tau (cw lam) (β * N) i G - tr (res (cw lam) (β * N) G)| := fun i =>
    ENNReal.measurable_ofReal.comp
      ((continuous_tau hc hb i).sub (continuous_tr_res hc hb)).abs.measurable
  simp only [h1]
  rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
  have h3 : ∀ i, ∫⁻ G : Mat N n, ENNReal.ofReal (cw lam i / N) *
      ENNReal.ofReal |tau (cw lam) (β * N) i G - tr (res (cw lam) (β * N) G)|
        ∂stdGaussian (Mat N n) ≤ ENNReal.ofReal (cw lam i / N * (32 / (β * √N))) := by
    intro i
    rw [lintegral_const_mul _ (hm i), ENNReal.ofReal_mul (div_nonneg (hc i) hN0.le)]
    gcongr
    exact lintegral_tau_sub_tr hc hβ hN i
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hc i) hN0.le) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have h4 := h.sum_cw_le hσ
  calc (∑ i, cw lam i) / N * (32 / (β * √N)) ≤ N / σ / N * (32 / (β * √N)) := by gcongr
    _ = _ := by field_simp

/-- **The mean of `|L_i|²`.** -/
theorem mean_col (hσ : 0 < σ) (hσ1 : σ ≤ 1) {κ : ℝ} (hκ : 0 < κ)
    (hP : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam →
      stdGaussian (Mat N n) {G | ¬ Coer κ lam G} ≤ ENNReal.ofReal ε)
    {z β : ℝ} (hz : 0 < z) (hβ : 0 < β) (hβ1 : β / (κ * σ) ≤ 1 / 4) (hβ2 : β / (κ * σ) ≤ z / 8) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (lam : Fin n → ℝ), Adm σ N lam → ∀ i,
      ∫⁻ G : Mat N n, ENNReal.ofReal
        |(1 + cw lam i) * ⟪col i G, res (cw lam) (β * N) G (col i G)⟫_ℝ - 1|
          ∂stdGaussian (Mat N n) ≤ ENNReal.ofReal z := by
  have hlim : Tendsto (fun N : ℕ => 32 / (β * √(N : ℝ)) +
      (8 + 4 * (1 / β)) / σ * (32 / (σ * β * √(N : ℝ)))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ => 32 / (β * √(N : ℝ))) atTop (𝓝 0) :=
      (hsq.const_mul_atTop hβ).const_div_atTop _
    have h2 : Tendsto (fun N : ℕ => 32 / (σ * β * √(N : ℝ))) atTop (𝓝 0) :=
      (hsq.const_mul_atTop (by positivity)).const_div_atTop _
    simpa using h1.add (h2.const_mul ((8 + 4 * (1 / β)) / σ))
  filter_upwards [hP (z / 4 / (1 + 1 / β)) (by positivity), eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (by positivity : 0 < z / 4))] with N hN hN0 hN1 n lam h i
  have hc := h.cw_nonneg hσ
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hb : 0 < β * N := by positivity
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0'
  set μ := stdGaussian (Mat N n)
  set f₁ : Mat N n → ℝ≥0∞ := fun G =>
    ENNReal.ofReal |tau (cw lam) (β * N) i G - tr (res (cw lam) (β * N) G)|
  set f₂ : Mat N n → ℝ≥0∞ := fun G => ENNReal.ofReal ((8 + 4 * (1 / β)) / σ) *
    ENNReal.ofReal (err (cw lam) (β * N) G)
  set f₃ : Mat N n → ℝ≥0∞ :=
    Set.indicator {G | ¬ Coer κ lam G} fun _ => ENNReal.ofReal (1 + 1 / β)
  have hpt : ∀ G : Mat N n, ENNReal.ofReal
      |(1 + cw lam i) * ⟪col i G, res (cw lam) (β * N) G (col i G)⟫_ℝ - 1| ≤
        f₁ G + (f₂ G + (f₃ G + ENNReal.ofReal (4 * (β / (κ * σ))))) := by
    intro G
    refine (ENNReal.ofReal_le_ofReal
      (abs_col_sub_one_le h hσ hσ1 hN0 hκ hβ hβ1 i G)).trans ?_
    have he := err_nonneg hc (β * N) G
    have hf₃ : f₃ G = ENNReal.ofReal
        (Set.indicator {G | ¬ Coer κ lam G} (fun _ => 1 + 1 / β) G) := by
      by_cases hG : G ∈ {G : Mat N n | ¬ Coer κ lam G}
      · simp only [f₃, Set.indicator_of_mem hG]
      · simp only [f₃, Set.indicator_of_notMem hG, ENNReal.ofReal_zero]
    have hi : 0 ≤ Set.indicator {G : Mat N n | ¬ Coer κ lam G} (fun _ => 1 + 1 / β) G :=
      Set.indicator_nonneg (fun _ _ => by positivity) G
    rw [hf₃, ENNReal.ofReal_add (abs_nonneg _) (by positivity),
      ENNReal.ofReal_add (by positivity) hi, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := (8 + 4 * (1 / β)) / σ) (by positivity)]
    refine le_of_eq ?_
    simp only [f₁, f₂]
    ring
  have hm₁ : Measurable f₁ := ENNReal.measurable_ofReal.comp
    ((continuous_tau hc hb i).sub (continuous_tr_res hc hb)).abs.measurable
  have hm₂ : Measurable f₂ := by
    refine (ENNReal.measurable_ofReal.comp ?_).const_mul _
    have h1 := fun j => continuous_tau (N := N) hc hb j
    have h2 := continuous_tr_res (N := N) hc hb
    unfold err
    exact Continuous.measurable (by fun_prop)
  have hm₃ : Measurable f₃ := measurable_const.indicator (measurableSet_coer κ lam).compl
  have hI : ∫⁻ G, f₃ G ∂μ = ENNReal.ofReal (1 + 1 / β) * μ {G | ¬ Coer κ lam G} :=
    lintegral_indicator_const (measurableSet_coer κ lam).compl _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm₁, lintegral_add_left hm₂, lintegral_add_left hm₃, lintegral_const,
    measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI]
  have hP' : ENNReal.ofReal (1 + 1 / β) * μ {G | ¬ Coer κ lam G} ≤ ENNReal.ofReal (z / 4) := by
    refine (mul_le_mul_right (hN n lam h) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hE : ENNReal.ofReal ((8 + 4 * (1 / β)) / σ) *
      ∫⁻ G, ENNReal.ofReal (err (cw lam) (β * N) G) ∂μ ≤
        ENNReal.ofReal ((8 + 4 * (1 / β)) / σ * (32 / (σ * β * √(N : ℝ)))) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact lintegral_err_le h hσ hN0 hβ
  refine (add_le_add (lintegral_tau_sub_tr hc hβ hN0 i) (add_le_add hE
    (add_le_add hP' le_rfl))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end Determinant.First
