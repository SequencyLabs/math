module

public import NextOrder.Defs
public import NextOrder.Stub.K1
public import NextOrder.Stub.X1

/-!
# The sums over the returns (node A07 of ASSEMBLY)

`Asm.retSum f τ x = ∑_{k≠0} f^(kτ) e^{2πikx}` is the sum over the returns of a closed orbit with the
period `τ` and the phase `x`; `Asm.ksum_eq_retSum` says that `ksum` is its real part.

* `Asm.hasSum_bernS_bern2`: the Fourier series of the smoothed Bernoulli function `𝖡₂^κ`;
* `Asm.hasDerivAt_bernS_bern2`: `(𝖡₂^κ)' = 2 𝖡₁^κ`;
* `Asm.retSum_fOf_sub`, `Asm.retSum_gOf_sub`: the sums for `F₁ - F₂` and `g₂ - g₁`;
* `Asm.norm_retSum_le`: a bound for band limited functions, by the number of returns;
* `Asm.ksum_eq`: the statement for the closed orbits of the potential `W`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)

namespace NextOrder

variable {d : ℕ} {W : Pos d → ℝ}

namespace Asm

/-- The sum over the returns `k ≠ 0` for the period `τ` and the phase `x`:
`∑_{k≠0} f^(kτ) e^{2πikx}`. -/
def retSum (f : ℝ → ℝ) (τ x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 then 0 else hatR f (k * τ) * cexp (2 * Real.pi * I * k * (x : ℝ))

theorem ksum_eq_retSum (f : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) (z : Phase d) : ksum W f h V z =
    (retSum f (period W z) (phase W h z - orbitMean W V z / frequency W z)).re := rfl

/-! ## 1. The Fourier series of the smoothed Bernoulli function -/

/-- `𝖡₂^κ(x) = ∑_{k≠0} κ^(2πk/w) e^{2πikx} / (2π²k²)`. -/
theorem hasSum_bernS_bern2 {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) (w x : ℝ) :
    HasSum (fun k : ℤ => (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℂ) *
      (hatR κ (2 * Real.pi * k / w) * cexp (2 * Real.pi * I * k * x))) (bernS bern2 κ w x : ℂ) := by
  let F : ℤ → ℝ → ℂ := fun k ε => (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℂ) *
    cexp (2 * Real.pi * I * k * (x - ε / w : ℝ)) * κ ε
  have hn : ∀ k ε, ‖F k ε‖ = 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) * κ ε := fun k ε => by
    simp only [F]
    rw [norm_mul, Ex.norm_bern2_term, norm_real, Real.norm_of_nonneg (hκ.nonneg ε)]
  have hi : ∀ k, Integrable (F k) := fun k => by
    refine ((hκ.integrable.const_mul (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)))).mono' ?_
      (.of_forall fun ε => (hn k ε).le)
    have := hκ.continuous
    have h : Continuous (F k) := by unfold F; fun_prop
    exact h.aestronglyMeasurable
  have hs : Summable fun k => ∫ ε, ‖F k ε‖ := by
    simp_rw [hn, integral_const_mul, hκ.mass, mul_one]
    exact Ex.summable_bern2_coeff
  have h1 := hasSum_integral_of_summable_integral_norm hi hs
  have h2 : ∫ ε, ∑' k, F k ε = (bernS bern2 κ w x : ℂ) := by
    rw [bernS, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun ε => ?_)
    simp only [F]
    rw [tsum_mul_right, (Ex.hasSum_bern2 (x - ε / w)).tsum_eq, ofReal_mul]
  rw [h2] at h1
  refine h1.congr_fun fun k => ?_
  simp only [F, hatR]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun ε => ?_)
  simp only
  rw [mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-! ## 2. The derivative of the smoothed Bernoulli function -/

theorem hasDerivAt_bern2 {y : ℝ} (hy : Int.fract y ≠ 0) : HasDerivAt bern2 (2 * bern1 y) y := by
  have h0 : (⌊y⌋ : ℝ) < y := by
    have := (Int.fract_nonneg y).lt_of_ne' hy
    rw [Int.fract] at this; linarith
  have h1 : bern2 =ᶠ[𝓝 y] fun t => (t - ⌊y⌋) ^ 2 - (t - ⌊y⌋) + 1 / 6 := by
    filter_upwards [Ioo_mem_nhds h0 (Int.lt_floor_add_one y)] with t ht
    have : ⌊t⌋ = ⌊y⌋ := Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
    rw [bern2, Int.fract, this]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  have h2 : HasDerivAt (fun t : ℝ => t - ⌊y⌋) 1 y := (hasDerivAt_id y).sub_const _
  convert! ((h2.pow 2).sub h2).add_const (1 / 6 : ℝ) using 1
  rw [bern1, Int.fract]
  simp
  ring

/-- `(𝖡₂^κ)' = 2 𝖡₁^κ`. -/
theorem hasDerivAt_bernS_bern2 {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) {w : ℝ} (hw : 0 < w)
    (x : ℝ) : HasDerivAt (bernS bern2 κ w) (2 * bernS bern1 κ w x) x := by
  have hc := hκ.continuous
  have hm2 : ∀ y, AEStronglyMeasurable (fun ε => bern2 (y - ε / w) * κ ε) volume := fun y =>
    ((Dyn.measurable_bern2.comp (by fun_prop : Measurable fun ε : ℝ => y - ε / w)).mul
      hc.measurable).aestronglyMeasurable
  have hm1 : Measurable bern1 := measurable_fract.sub_const _
  have key := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := fun y ε => bern2 (y - ε / w) * κ ε) (F' := fun ε => 2 * bern1 (x - ε / w) * κ ε)
    (bound := κ) (x₀ := x) (s := univ) univ_mem (.of_forall hm2) ?_ ?_ ?_ hκ.integrable ?_).2
  · convert! key using 1
    rw [bernS, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ε => (mul_assoc _ _ _).symm)
  · refine hκ.integrable.mono' (hm2 x) (.of_forall fun ε => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hκ.nonneg ε)]
    refine mul_le_of_le_one_left (hκ.nonneg ε) ((Dyn.abs_bern2_le _).trans (by norm_num))
  · exact ((((hm1.comp (by fun_prop : Measurable fun ε : ℝ => x - ε / w)).const_mul 2)).mul
      hc.measurable).aestronglyMeasurable
  · refine .of_forall fun ε => LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs, mul_comm]
    refine mul_le_mul_of_nonneg_left ((Dyn.abs_bern2_sub_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
    congr 1; ring
  · have hN : (range fun n : ℤ => w * (x - n)).Countable := countable_range _
    filter_upwards [hN.ae_notMem volume] with ε hε
    have h1 : Int.fract (x - ε / w) ≠ 0 := fun h0 => by
      obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h0
      refine hε ⟨n, ?_⟩
      simp only [hn]
      field_simp
      ring
    have h2 : HasDerivAt (fun y : ℝ => y - ε / w) 1 x := (hasDerivAt_id x).sub_const _
    simpa using ((hasDerivAt_bern2 h1).comp x h2).mul_const (κ ε)

/-! ## 3. The sums over the returns are finite -/

theorem retSum_eq_sum {f : ℝ → ℝ} {M τ : ℝ} (hM : ∀ t, M ≤ |t| → hatR f t = 0) (hτ : 0 < τ)
    (x : ℝ) : retSum f τ x = ∑ k ∈ (Finset.Icc (-(⌊M / τ⌋₊ : ℤ)) ⌊M / τ⌋₊).erase 0,
      hatR f (k * τ) * cexp (2 * Real.pi * I * k * (x : ℝ)) := by
  rw [retSum, tsum_eq_sum (s := (Finset.Icc (-(⌊M / τ⌋₊ : ℤ)) ⌊M / τ⌋₊).erase 0)]
  · exact Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)
  · intro k hk
    rcases eq_or_ne k 0 with h0 | h0
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0, hM, zero_mul]
      have h1 : ¬ |k| ≤ (⌊M / τ⌋₊ : ℤ) := fun h => hk (Finset.mem_erase.2
        ⟨h0, Finset.mem_Icc.2 (abs_le.1 h)⟩)
      have h2 : ((⌊M / τ⌋₊ : ℤ) : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast not_le.1 h1
      have h3 := Nat.lt_floor_add_one (M / τ)
      rw [abs_mul, abs_of_pos hτ, ← div_le_iff₀ hτ]
      push_cast at h2
      linarith

theorem norm_retSum_le {f : ℝ → ℝ} {M τ v : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t, M ≤ |t| → hatR f t = 0)
    (hτ : 0 < τ) (hv : ∀ t, ‖hatR f t‖ ≤ v) (x : ℝ) : ‖retSum f τ x‖ ≤ 2 * (M / τ) * v := by
  have hv0 : 0 ≤ v := (norm_nonneg _).trans (hv 0)
  rw [retSum_eq_sum hM hτ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ v fun k _ => ?_).trans ?_)
  · have h1 : (2 * Real.pi * I * k * (x : ℝ) : ℂ) = ((2 * Real.pi * k * x : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [norm_mul, h1, norm_exp_ofReal_mul_I, mul_one]
    exact hv _
  · have h2 : ((Finset.Icc (-(⌊M / τ⌋₊ : ℤ)) ⌊M / τ⌋₊).erase 0).card = 2 * ⌊M / τ⌋₊ := by
      rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
      omega
    rw [h2, nsmul_eq_mul]
    push_cast
    have := Nat.floor_le (div_nonneg hM0 hτ.le)
    gcongr

/-- The derivative of a sum over the returns with respect to the phase. -/
theorem hasDerivAt_retSum {S r : ℝ → ℝ} {M τ : ℝ} (hM : ∀ t, M ≤ |t| → hatR S t = 0)
    (hr : ∀ t : ℝ, hatR r t = I * t * hatR S t) (hτ : 0 < τ) (x : ℝ) :
    HasDerivAt (fun x => retSum S τ x) ((2 * Real.pi / τ : ℝ) * retSum r τ x) x := by
  have hM' : ∀ t, M ≤ |t| → hatR r t = 0 := fun t ht => by rw [hr, hM t ht, mul_zero]
  simp_rw [retSum_eq_sum hM hτ, retSum_eq_sum hM' hτ, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun x : ℝ => (2 * Real.pi * I * k : ℂ) * (x : ℝ))
      (2 * Real.pi * I * k * 1) x := (ofRealCLM.hasDerivAt (x := x)).const_mul _
  convert! (h1.cexp).const_mul (hatR S (k * τ)) using 1
  have : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  rw [hr]
  push_cast
  field_simp

/-! ## 4. The sums over the returns for the smoothed functions of the energy -/

section
variable {κ₁ κ₂ : ℝ → ℝ} {T₁ T₂ τ : ℝ}

/-- A07 (1).  `∑_{k≠0} S^(kτ) e^{2πikx} = (w²/2) 𝖡₂^κ(x)`, `S = F₁ - F₂`, `κ = κ₂`, `w = 2π/τ`, if
`κ₁^(t) = 0` for `|t| ≥ τ`. -/
theorem retSum_fOf_sub (h₁ : IsKernel κ₁ T₁) (h₂ : IsKernel κ₂ T₂) (hτ : T₁ ≤ τ) (x : ℝ) :
    retSum (fun ε => fOf κ₁ ε - fOf κ₂ ε) τ x =
      ((2 * Real.pi / τ) ^ 2 / 2 * bernS bern2 κ₂ (2 * Real.pi / τ) x : ℝ) := by
  have hτ0 : 0 < τ := h₁.pos.trans_le hτ
  have hτ1 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ0.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [ofReal_mul, ← ((hasSum_bernS_bern2 h₂ (2 * Real.pi / τ) x).mul_left _).tsum_eq, retSum]
  refine tsum_congr fun k => ?_
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hk1 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h3 : hatR κ₁ (k * τ) = 0 := by
    refine h₁.support _ ?_
    rw [abs_mul, abs_of_pos hτ0]
    refine hτ.trans (le_mul_of_one_le_left hτ0.le ?_)
    exact_mod_cast Int.one_le_abs hk
  have h4 : 2 * Real.pi * k / (2 * Real.pi / τ) = k * τ := by
    have := Real.pi_ne_zero
    field_simp
  rw [ite_eq_right hk, (Op.band_fOf_sub h₁ h₂).2.2 _ (mul_ne_zero hk0 hτ0.ne'), h3, sub_zero, h4]
  push_cast
  field_simp

/-- A07 (2).  `∑_{k≠0} r^(kτ) e^{2πikx} = w 𝖡₁^κ(x)`, `r = g₂ - g₁`, `κ = κ₂`, `w = 2π/τ`.  It is
the derivative of A07 (1), so the series of `𝖡₁` itself, which does not converge absolutely, is not
used. -/
theorem retSum_gOf_sub (h₁ : IsKernel κ₁ T₁) (h₂ : IsKernel κ₂ T₂) (hτ : T₁ ≤ τ) (x : ℝ) :
    retSum (fun ε => gOf κ₂ ε - gOf κ₁ ε) τ x =
      (2 * Real.pi / τ * bernS bern1 κ₂ (2 * Real.pi / τ) x : ℝ) := by
  have hτ0 : 0 < τ := h₁.pos.trans_le hτ
  have hw : 0 < 2 * Real.pi / τ := by positivity
  have hM : ∀ t, max T₁ T₂ ≤ |t| → hatR (fun ε => fOf κ₁ ε - fOf κ₂ ε) t = 0 := fun t ht => by
    have h0 : t ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at ht
      exact (h₁.pos.trans_le ((le_max_left _ _).trans ht)).false
    rw [(Op.band_fOf_sub h₁ h₂).2.2 t h0, h₁.support t ((le_max_left _ _).trans ht),
      h₂.support t ((le_max_right _ _).trans ht), sub_zero, zero_div]
  have h1 := hasDerivAt_retSum hM (Op.band_gOf_sub h₁ h₂).2.2 hτ0 x
  simp_rw [retSum_fOf_sub h₁ h₂ hτ] at h1
  have h2 := (((hasDerivAt_bernS_bern2 h₂ hw x).const_mul
    ((2 * Real.pi / τ) ^ 2 / 2))).ofReal_comp
  have h3 := h1.unique h2
  have h4 : ((2 * Real.pi / τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  refine mul_left_cancel₀ h4 (h3.trans ?_)
  push_cast
  ring

end

/-! ## 5. The statement for the closed orbits -/

set_option linter.unusedVariables false in
/-- A07.  The sums over the returns are the smoothed Bernoulli functions. -/
theorem ksum_eq {κ : ℝ → ℝ} (hκ : IsKernel κ 1) (hW : IsPotential W) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts W, t₀ ≤ period W z) {η : ℝ} (hη : 0 < η) (h : ℝ) (V : Pos d → ℝ)
    {z : Phase d} (hz : z ∈ closedPts W) :
    ksum W (fun ε => fOf (kscale κ t₀⁻¹) ε - fOf (kscale κ η) ε) h V z = frequency W z ^ 2 / 2 *
      bernS bern2 (kscale κ η) (frequency W z)
        (phase W h z - orbitMean W V z / frequency W z) ∧
    ksum W (fun ε => gOf (kscale κ η) ε - gOf (kscale κ t₀⁻¹) ε) h V z = frequency W z *
      bernS bern1 (kscale κ η) (frequency W z)
        (phase W h z - orbitMean W V z / frequency W z) ∧
    ksum W (kOf (kscale κ t₀⁻¹)) h V z = 0 ∧
    |ksum W (kOf (kscale κ η)) h V z| ≤ 2 * varK κ * η / t₀ := by
  have h₁ := hκ.scale (inv_pos.2 ht₀)
  have h₂ := hκ.scale hη
  rw [one_div, inv_inv] at h₁
  have hz1 := hτ z hz
  have hτ0 : 0 < period W z := ht₀.trans_le hz1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ksum_eq_retSum, retSum_fOf_sub h₁ h₂ hz1, ofReal_re, frequency]
  · rw [ksum_eq_retSum, retSum_gOf_sub h₁ h₂ hz1, ofReal_re, frequency]
  · rw [ksum_eq_retSum, retSum]
    convert! zero_re using 2
    refine (tsum_congr fun k => ?_).trans tsum_zero
    rcases eq_or_ne k 0 with hk | hk
    · rw [ite_eq_left hk]
    rw [ite_eq_right hk, (Op.band_kOf h₁).2.2.2, zero_mul]
    rw [abs_mul, abs_of_pos hτ0]
    refine hz1.trans (le_mul_of_one_le_left hτ0.le ?_)
    exact_mod_cast Int.one_le_abs hk
  · have hB := (Op.band_kOf h₂).2.2
    rw [ksum_eq_retSum]
    refine (abs_re_le_norm _).trans
      ((norm_retSum_le (by positivity) hB.2 hτ0 hB.1 _).trans ?_)
    have hv := hκ.varK_nonneg
    rw [varK_kscale κ hη]
    have e : 2 * (1 / η / period W z) * (η ^ 2 * varK κ) = 2 * varK κ * η / period W z := by
      field_simp
    rw [e]
    gcongr

end Asm
end NextOrder
