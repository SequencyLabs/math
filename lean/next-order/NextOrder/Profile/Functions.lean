module

public import NextOrder.Profile.Kernel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The functions of the energy (node A06)

Let `κ` be a smoothing kernel (`IsKernel κ T`) and `g = gOf κ`, `K = kOf κ`, `F = fOf κ`.

* `F = K - ε g` (`fOf_eq`), `0 ≤ g ≤ 1`, `K ≥ 0`, `F(ε) ≥ max(-ε, 0)` (`neg_part_le_fOf`).
* `g' = -κ`, `K' = -εκ`, `F' = -g`.
* `K` is band limited, `K^(0) = ∫ s² κ`, `|K^| ≤ ∫ s² κ`, `K^(t) = 0` for `|t| ≥ T` (`band_kOf`).
* For two kernels `F₁ - F₂` and `g₂ - g₁ = (F₁ - F₂)'` are band limited, with explicit transforms
  (`band_fOf_sub`, `band_gOf_sub`).

All of this follows from one lemma (`Band.tail`): if `u` is band limited and `∫ u = 0`, then
`ε ↦ ∫_ε^∞ u` is band limited, and its transform is `i u^(t)/t`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Complex Set Filter Topology
open scoped ContDiff

namespace NextOrder

/-! ## 1. Derivatives and transforms -/

/-- If `S' = u`, then `u^(t) = i t S^(t)`. -/
theorem hatR_of_hasDerivAt {S u : ℝ → ℝ} (hS : ∀ x, HasDerivAt S (u x) x) (hi : Integrable S)
    (hu : Integrable u) (t : ℝ) : hatR u t = I * t * hatR S t := by
  have h1 : ∀ x, HasDerivAt (fun x => (S x : ℂ)) (u x : ℂ) x := fun x => (hS x).ofReal_comp
  have h2 : deriv (fun x => (S x : ℂ)) = fun x => (u x : ℂ) := funext fun x => (h1 x).deriv
  have h3 := congrFun (Real.fourier_deriv hi.ofReal (fun x => (h1 x).differentiableAt)
    (by rw [h2]; exact hu.ofReal)) (t / (2 * Real.pi))
  rw [h2, ← hatR_eq_fourier, ← hatR_eq_fourier, smul_eq_mul] at h3
  rw [h3]
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- Integration by parts: `∫ ε^{n+1} S' = -(n+1) ∫ ε^n S`. -/
theorem integral_pow_mul_of_hasDerivAt {S u : ℝ → ℝ} (hS : ∀ x, HasDerivAt S (u x) x) (n : ℕ)
    (h0 : Integrable fun ε => ε ^ n * S ε) (h1 : Integrable fun ε => ε ^ (n + 1) * S ε)
    (h2 : Integrable fun ε => ε ^ (n + 1) * u ε) :
    ∫ ε, ε ^ (n + 1) * u ε = -((n + 1) * ∫ ε, ε ^ n * S ε) := by
  have h3 : ∀ x : ℝ, HasDerivAt (fun x => x ^ (n + 1)) ((n + 1) * x ^ n) x := fun x => by
    simpa using hasDerivAt_pow (n + 1) x
  have h4 : Integrable fun ε : ℝ => (n + 1) * ε ^ n * S ε := by
    simpa only [mul_assoc] using h0.const_mul ((n : ℝ) + 1)
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => h3 x) (fun x _ => hS x) h2 h4 h1]
  simp only [mul_assoc]
  rw [integral_const_mul]

/-- `(f^)' = -i (εf)^`. -/
theorem Band.hasDerivAt_hatR {f : ℝ → ℝ} (h : Band f) (t : ℝ) :
    HasDerivAt (hatR f) (-I * hatR (fun s => s * f s) t) t := by
  have h1 : Integrable fun x : ℝ => x • (f x : ℂ) := by
    simpa using (h.integrable_pow_mul 1).ofReal (𝕜 := ℂ)
  have h2 := Real.hasDerivAt_fourier (f := fun x => (f x : ℂ)) h.integrable.ofReal h1
    (t / (2 * Real.pi))
  have h3 := h2.scomp t ((hasDerivAt_id t).div_const (2 * Real.pi))
  have h4 : hatR f = (𝓕 fun x => (f x : ℂ)) ∘ fun t => id t / (2 * Real.pi) :=
    funext fun t => hatR_eq_fourier f t
  rw [h4]
  convert! h3 using 1
  have h5 : (fun x : ℝ => (-2 * Real.pi * I * x) • (f x : ℂ)) =
      fun x : ℝ => (-2 * Real.pi * I) • ((x * f x : ℝ) : ℂ) := by
    ext x; push_cast; simp only [smul_eq_mul]; ring
  rw [h5, hatR_eq_fourier, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_comm _ (-2 * Real.pi * I)]
  rw [integral_smul, ← smul_assoc, real_smul, smul_eq_mul]
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  push_cast
  field_simp

/-- If `f` is band limited, so is `ε f(ε)`. -/
theorem Band.id_mul {f : ℝ → ℝ} (h : Band f) : Band fun s => s * f s where
  cont := continuous_id.mul h.cont
  moments n := (h.moments (n + 1)).congr (.of_forall fun x => by simp only [abs_mul]; ring)
  compact := by
    have h1 : hatR (fun s => s * f s) = fun t => I * deriv (hatR f) t := funext fun t => by
      rw [(h.hasDerivAt_hatR t).deriv, ← mul_assoc]; simp
    rw [h1]
    exact h.compact.deriv.mul_left

/-! ## 2. Integrals over half lines -/

/-- The derivative of `ε ↦ ∫_ε^∞ u` is `-u`. -/
theorem hasDerivAt_integral_Ioi {u : ℝ → ℝ} (hc : Continuous u) (hi : Integrable u) (ε : ℝ) :
    HasDerivAt (fun ε => ∫ s in Ioi ε, u s) (-u ε) ε := by
  have h1 : (fun ε => ∫ s in Ioi ε, u s) = fun ε => (∫ s in Ioi 0, u s) - ∫ s in (0 : ℝ)..ε, u s :=
    funext fun ε => by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn]; ring
  rw [h1]
  exact (hc.integral_hasStrictDerivAt 0 ε).hasDerivAt.const_sub _

/-- If `∫ u = 0`, then `|ε|^n |∫_ε^∞ u| ≤ ∫ |s|^n |u|`. -/
theorem abs_pow_mul_integral_Ioi_le {u : ℝ → ℝ} (hc : Continuous u)
    (hm : ∀ n : ℕ, Integrable fun ε => |ε| ^ n * |u ε|) (h0 : ∫ s, u s = 0) (n : ℕ) (ε : ℝ) :
    |ε| ^ n * |∫ s in Ioi ε, u s| ≤ ∫ s, |s| ^ n * |u s| := by
  have hi := integrable_of_moments hc hm
  have key : ∀ A : Set ℝ, MeasurableSet A → (∀ s ∈ A, |ε| ≤ |s|) →
      |ε| ^ n * |∫ s in A, u s| ≤ ∫ s, |s| ^ n * |u s| := fun A hA h => by
    calc |ε| ^ n * |∫ s in A, u s| ≤ |ε| ^ n * ∫ s in A, |u s| := by
          gcongr; exact abs_integral_le_integral_abs
      _ = ∫ s in A, |ε| ^ n * |u s| := (integral_const_mul _ _).symm
      _ ≤ ∫ s in A, |s| ^ n * |u s| := by
          refine setIntegral_mono_on (hi.abs.const_mul _).integrableOn (hm n).integrableOn hA
            fun s hs => ?_
          have := h s hs
          gcongr
      _ ≤ ∫ s, |s| ^ n * |u s| :=
          setIntegral_le_integral (hm n) (.of_forall fun s => by positivity)
  rcases le_total 0 ε with h | h
  · refine key _ measurableSet_Ioi fun s hs => ?_
    rw [abs_of_nonneg h, abs_of_nonneg (h.trans (mem_Ioi.1 hs).le)]
    exact (mem_Ioi.1 hs).le
  · have h1 : ∫ s in Ioi ε, u s = -∫ s in Iic ε, u s := by
      have := intervalIntegral.integral_Iic_add_Ioi (b := ε) hi.integrableOn hi.integrableOn
      linarith
    rw [h1, abs_neg]
    refine key _ measurableSet_Iic fun s hs => ?_
    rw [abs_of_nonpos h, abs_of_nonpos ((mem_Iic.1 hs).trans h)]
    exact neg_le_neg (mem_Iic.1 hs)

/-- If `∫ u = 0` and `u` has all moments, so has `ε ↦ ∫_ε^∞ u`. -/
theorem moments_integral_Ioi {u : ℝ → ℝ} (hc : Continuous u)
    (hm : ∀ n : ℕ, Integrable fun ε => |ε| ^ n * |u ε|) (h0 : ∫ s, u s = 0) (n : ℕ) :
    Integrable fun ε => |ε| ^ n * |∫ s in Ioi ε, u s| := by
  have hi := integrable_of_moments hc hm
  have hcont : Continuous fun ε => ∫ s in Ioi ε, u s :=
    continuous_iff_continuousAt.2 fun ε => (hasDerivAt_integral_Ioi hc hi ε).continuousAt
  refine (integrable_inv_one_add_sq.const_mul ((∫ s, |s| ^ n * |u s|) +
    ∫ s, |s| ^ (n + 2) * |u s|)).mono' (by fun_prop) (.of_forall fun ε => ?_)
  have h1 := abs_pow_mul_integral_Ioi_le hc hm h0 n ε
  have h2 := abs_pow_mul_integral_Ioi_le hc hm h0 (n + 2) ε
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [pow_add, sq_abs]
  ring

/-- If `u` is band limited and `∫ u = 0`, then `ε ↦ ∫_ε^∞ u` is band limited. -/
theorem Band.tail {u : ℝ → ℝ} (h : Band u) (h0 : ∫ s, u s = 0) :
    Band (fun ε => ∫ s in Ioi ε, u s) ∧
      ∀ t ≠ 0, hatR (fun ε => ∫ s in Ioi ε, u s) t = I * hatR u t / t := by
  have hd := hasDerivAt_integral_Ioi h.cont h.integrable
  have hc : Continuous fun ε => ∫ s in Ioi ε, u s :=
    continuous_iff_continuousAt.2 fun ε => (hd ε).continuousAt
  have hm := moments_integral_Ioi h.cont h.moments h0
  have hf : ∀ t ≠ 0, hatR (fun ε => ∫ s in Ioi ε, u s) t = I * hatR u t / t := fun t ht => by
    have h1 := hatR_of_hasDerivAt hd (integrable_of_moments hc hm) h.integrable.neg t
    have h2 : hatR (fun x => -u x) t = -hatR u t := by
      simpa using hatR_const_mul (-1) u t
    have h3 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    rw [eq_div_iff h3]
    rw [h2] at h1
    linear_combination I * h1 + t * hatR (fun ε => ∫ s in Ioi ε, u s) t * I_sq
  refine ⟨⟨hc, hm, HasCompactSupport.of_support_subset_isCompact
    (h.compact.isCompact.union (isCompact_singleton (x := (0 : ℝ)))) fun t ht => ?_⟩, hf⟩
  by_contra h1
  rw [mem_union, not_or, mem_singleton_iff] at h1
  refine ht ?_
  rw [hf t h1.2, image_eq_zero_of_notMem_tsupport h1.1, mul_zero, zero_div]

/-! ## 3. The functions `g`, `K`, `F` of one kernel -/

namespace IsKernel

variable {κ κ₁ κ₂ : ℝ → ℝ} {T T₁ T₂ : ℝ}

theorem continuous (h : IsKernel κ T) : Continuous κ := h.band.cont

theorem integrable (h : IsKernel κ T) : Integrable κ := h.band.integrable

/-- `∫ s κ(s) ds = 0`, since `κ` is even. -/
theorem integral_id_mul (h : IsKernel κ T) : ∫ s, s * κ s = 0 := by
  have h1 := integral_neg_eq_self (fun s => s * κ s) volume
  simp_rw [h.even, neg_mul] at h1
  rw [integral_neg] at h1
  linarith

theorem integrable_id_mul (h : IsKernel κ T) : Integrable fun s => s * κ s :=
  h.band.id_mul.integrable

theorem varK_nonneg (h : IsKernel κ T) : 0 ≤ varK κ :=
  integral_nonneg fun s => mul_nonneg (sq_nonneg s) (h.nonneg s)

/-- `g' = -κ`. -/
theorem hasDerivAt_gOf (h : IsKernel κ T) (ε : ℝ) : HasDerivAt (gOf κ) (-κ ε) ε :=
  hasDerivAt_integral_Ioi h.continuous h.integrable ε

theorem continuous_gOf (h : IsKernel κ T) : Continuous (gOf κ) :=
  continuous_iff_continuousAt.2 fun ε => (h.hasDerivAt_gOf ε).continuousAt

theorem gOf_nonneg (h : IsKernel κ T) (ε : ℝ) : 0 ≤ gOf κ ε :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => h.nonneg s

theorem gOf_le_one (h : IsKernel κ T) (ε : ℝ) : gOf κ ε ≤ 1 := by
  rw [← h.mass]
  exact setIntegral_le_integral h.integrable (.of_forall h.nonneg)

/-- `g` is decreasing. -/
theorem antitone_gOf (h : IsKernel κ T) : Antitone (gOf κ) := fun _ _ hab =>
  setIntegral_mono_set h.integrable.integrableOn (.of_forall h.nonneg)
    (.of_forall fun _ hs => Ioi_subset_Ioi hab hs)

/-- `g(-ε) = 1 - g(ε)`. -/
theorem gOf_neg (h : IsKernel κ T) (ε : ℝ) : gOf κ (-ε) = 1 - gOf κ ε := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := ε) h.integrable.integrableOn
    h.integrable.integrableOn
  have h2 := integral_comp_neg_Iic ε κ
  simp_rw [h.even] at h2
  rw [h2, h.mass] at h1
  rw [gOf, gOf]
  linarith

/-- `K' = -εκ`. -/
theorem hasDerivAt_kOf (h : IsKernel κ T) (ε : ℝ) : HasDerivAt (kOf κ) (-(ε * κ ε)) ε :=
  hasDerivAt_integral_Ioi h.band.id_mul.cont h.integrable_id_mul ε

theorem continuous_kOf (h : IsKernel κ T) : Continuous (kOf κ) :=
  continuous_iff_continuousAt.2 fun ε => (h.hasDerivAt_kOf ε).continuousAt

/-- `K` is even. -/
theorem kOf_neg (h : IsKernel κ T) (ε : ℝ) : kOf κ (-ε) = kOf κ ε := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := ε) h.integrable_id_mul.integrableOn
    h.integrable_id_mul.integrableOn
  have h2 := integral_comp_neg_Iic ε fun s => s * κ s
  simp_rw [h.even, neg_mul] at h2
  rw [integral_neg] at h2
  rw [h.integral_id_mul] at h1
  rw [kOf, kOf]
  linarith

theorem kOf_nonneg (h : IsKernel κ T) (ε : ℝ) : 0 ≤ kOf κ ε := by
  have key : ∀ ε, 0 ≤ ε → 0 ≤ kOf κ ε := fun ε hε =>
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (hε.trans (mem_Ioi.1 hs).le) (h.nonneg s)
  rcases le_total 0 ε with h1 | h1
  · exact key ε h1
  · rw [← h.kOf_neg]
    exact key _ (neg_nonneg.2 h1)

end IsKernel

namespace Op

variable {κ κ₁ κ₂ : ℝ → ℝ} {T T₁ T₂ : ℝ}

/-- A06.  `F = K - ε g`. -/
theorem fOf_eq (h : IsKernel κ T) (ε : ℝ) : fOf κ ε = kOf κ ε - ε * gOf κ ε := by
  rw [fOf, kOf, gOf, ← integral_const_mul, ← integral_sub h.integrable_id_mul.integrableOn
    (h.integrable.const_mul ε).integrableOn]
  simp only [sub_mul]

/-- A06.  `F(ε) ≥ max(-ε, 0)`: smoothing increases the convex function `max(-ε, 0)`. -/
theorem neg_part_le_fOf (h : IsKernel κ T) (ε : ℝ) : max (-ε) 0 ≤ fOf κ ε := by
  have key : ∀ ε, 0 ≤ fOf κ ε := fun ε =>
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (sub_nonneg.2 (mem_Ioi.1 hs).le) (h.nonneg s)
  refine max_le ?_ (key ε)
  have h1 := key (-ε)
  rw [fOf_eq h, h.kOf_neg, h.gOf_neg] at h1
  rw [fOf_eq h]
  linarith

end Op

/-- `F' = -g`. -/
theorem IsKernel.hasDerivAt_fOf {κ : ℝ → ℝ} {T : ℝ} (h : IsKernel κ T) (ε : ℝ) :
    HasDerivAt (fOf κ) (-gOf κ ε) ε := by
  have h1 : fOf κ = fun ε => kOf κ ε - ε * gOf κ ε := funext fun ε => Op.fOf_eq h ε
  rw [h1]
  convert! (h.hasDerivAt_kOf ε).sub ((hasDerivAt_id ε).mul (h.hasDerivAt_gOf ε)) using 1
  simp only [id]
  ring

theorem IsKernel.continuous_fOf {κ : ℝ → ℝ} {T : ℝ} (h : IsKernel κ T) : Continuous (fOf κ) :=
  continuous_iff_continuousAt.2 fun ε => (h.hasDerivAt_fOf ε).continuousAt

namespace Op

variable {κ κ₁ κ₂ : ℝ → ℝ} {T T₁ T₂ : ℝ}

/-- A06.  `K` is band limited, `K^(0) = ∫ s² κ`, `|K^| ≤ ∫ s² κ`, and `K^(t) = 0` for `|t| ≥ T`. -/
theorem band_kOf (h : IsKernel κ T) :
    Band (kOf κ) ∧ hatR (kOf κ) 0 = (varK κ : ℝ) ∧ (∀ t, ‖hatR (kOf κ) t‖ ≤ varK κ) ∧
      ∀ t, T ≤ |t| → hatR (kOf κ) t = 0 := by
  obtain ⟨hB, hf⟩ := h.band.id_mul.tail h.integral_id_mul
  change Band (kOf κ) at hB
  change ∀ t ≠ 0, hatR (kOf κ) t = _ at hf
  have hv : ∫ ε, kOf κ ε = varK κ := by
    have h1 := integral_pow_mul_of_hasDerivAt h.hasDerivAt_kOf 0 (hB.integrable_pow_mul 0)
      (hB.integrable_pow_mul 1) (((h.band.id_mul.integrable_pow_mul 1).neg).congr
        (.of_forall fun x => by simp))
    have h2 : ∀ ε, ε ^ (0 + 1) * -(ε * κ ε) = -(ε ^ 2 * κ ε) := fun ε => by ring
    simp_rw [h2] at h1
    rw [integral_neg] at h1
    simpa [varK] using h1.symm
  refine ⟨hB, by rw [hatR_zero, hv], fun t => ?_, fun t ht => ?_⟩
  · refine (norm_hatR_le _ t).trans (le_of_eq ?_)
    rw [← hv]
    exact integral_congr_ae (.of_forall fun x => abs_of_nonneg (h.kOf_nonneg x))
  · have h1 : ∀ t, T < |t| → hatR (kOf κ) t = 0 := fun t ht => by
      have h0 : t ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at ht
        exact absurd h.pos ht.le.not_gt
      have h2 : hatR κ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        exact h.support s (le_of_lt hs)
      have h3 := (h.band.hasDerivAt_hatR t).unique
        ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h2)
      have h4 : hatR (fun s => s * κ s) t = 0 := by simpa using h3
      rw [hf t h0, h4, mul_zero, zero_div]
    have h5 : IsClosed {t | hatR (kOf κ) t = 0} := isClosed_eq hB.continuous_hatR continuous_const
    have h6 : closure {t : ℝ | T < |t|} ⊆ {t | hatR (kOf κ) t = 0} :=
      closure_minimal (fun t ht => h1 t ht) h5
    refine h6 ?_
    rcases le_abs'.1 ht with h7 | h7
    · refine closure_mono (s := Iio (-T)) (fun s hs => ?_) (by rwa [closure_Iio, mem_Iic])
      exact lt_abs.2 (Or.inr (lt_neg.1 (mem_Iio.1 hs)))
    · refine closure_mono (s := Ioi T) (fun s hs => ?_) (by rwa [closure_Ioi, mem_Ici])
      exact lt_abs.2 (Or.inl (mem_Ioi.1 hs))

/-! ## 4. Differences for two kernels -/

/-- The facts about `g₁ - g₂`. -/
theorem band_gOf_aux (h₁ : IsKernel κ₁ T₁) (h₂ : IsKernel κ₂ T₂) :
    Band (fun ε => gOf κ₁ ε - gOf κ₂ ε) ∧ ∫ ε, (gOf κ₁ ε - gOf κ₂ ε) = 0 ∧
      ∫ ε, ε * (gOf κ₁ ε - gOf κ₂ ε) = (varK κ₁ - varK κ₂) / 2 ∧
      ∀ t ≠ 0, hatR (fun ε => gOf κ₁ ε - gOf κ₂ ε) t = I * (hatR κ₁ t - hatR κ₂ t) / t := by
  have h0 : ∫ s, (κ₁ s - κ₂ s) = 0 := by
    rw [integral_sub h₁.integrable h₂.integrable, h₁.mass, h₂.mass, sub_self]
  have h3 : (fun ε => ∫ s in Ioi ε, (κ₁ s - κ₂ s)) = fun ε => gOf κ₁ ε - gOf κ₂ ε :=
    funext fun ε => integral_sub h₁.integrable.integrableOn h₂.integrable.integrableOn
  have hκ := h₁.band.sub h₂.band
  obtain ⟨hB, hf⟩ := hκ.tail h0
  rw [h3] at hB hf
  have hd : ∀ ε, HasDerivAt (fun ε => gOf κ₁ ε - gOf κ₂ ε) (-(κ₁ ε - κ₂ ε)) ε := fun ε => by
    convert! (h₁.hasDerivAt_gOf ε).sub (h₂.hasDerivAt_gOf ε) using 1
    ring
  have hp : ∀ n : ℕ, Integrable fun ε => ε ^ n * -(κ₁ ε - κ₂ ε) := fun n =>
    ((hκ.integrable_pow_mul n).neg).congr (.of_forall fun x => (mul_neg _ _).symm)
  have h4 := integral_pow_mul_of_hasDerivAt hd 0 (hB.integrable_pow_mul 0)
    (hB.integrable_pow_mul 1) (hp 1)
  have h5 := integral_pow_mul_of_hasDerivAt hd 1 (hB.integrable_pow_mul 1)
    (hB.integrable_pow_mul 2) (hp 2)
  have h6 : ∫ ε, ε ^ (0 + 1) * -(κ₁ ε - κ₂ ε) = 0 := by
    have : ∀ ε, ε ^ (0 + 1) * -(κ₁ ε - κ₂ ε) = ε * κ₂ ε - ε * κ₁ ε := fun ε => by ring
    simp_rw [this]
    rw [integral_sub h₂.integrable_id_mul h₁.integrable_id_mul, h₁.integral_id_mul,
      h₂.integral_id_mul, sub_self]
  have h7 : ∫ ε, ε ^ (1 + 1) * -(κ₁ ε - κ₂ ε) = varK κ₂ - varK κ₁ := by
    have : ∀ ε, ε ^ (1 + 1) * -(κ₁ ε - κ₂ ε) = ε ^ 2 * κ₂ ε - ε ^ 2 * κ₁ ε := fun ε => by ring
    simp_rw [this]
    rw [integral_sub (h₂.band.integrable_pow_mul 2) (h₁.band.integrable_pow_mul 2), varK, varK]
  refine ⟨hB, ?_, ?_, fun t ht => ?_⟩
  · rw [h6] at h4
    simpa using h4.symm
  · rw [h7] at h5
    simp only [pow_one, Nat.cast_one] at h5
    linarith
  · rw [hf t ht, hatR_sub h₁.integrable h₂.integrable]

/-- `F → 0` at `+∞`. -/
theorem tendsto_fOf (h : IsKernel κ T) : Tendsto (fOf κ) atTop (𝓝 0) := by
  have hB := (band_kOf h).1
  have h1 : Tendsto (kOf κ) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => h.hasDerivAt_kOf x)
      h.integrable_id_mul.neg.integrableOn hB.integrable.integrableOn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun ε => (le_max_right _ _).trans (neg_part_le_fOf h ε)) ?_
  filter_upwards [eventually_ge_atTop 0] with ε hε
  rw [fOf_eq h]
  exact sub_le_self _ (mul_nonneg hε (h.gOf_nonneg ε))

/-- `F₁ - F₂ = ∫_ε^∞ (g₁ - g₂)`. -/
theorem fOf_sub_eq (h₁ : IsKernel κ₁ T₁) (h₂ : IsKernel κ₂ T₂) (ε : ℝ) :
    fOf κ₁ ε - fOf κ₂ ε = ∫ s in Ioi ε, (gOf κ₁ s - gOf κ₂ s) := by
  have hB := (band_gOf_aux h₁ h₂).1
  have h3 : Tendsto (fun ε => fOf κ₂ ε - fOf κ₁ ε) atTop (𝓝 0) := by
    simpa using (tendsto_fOf h₂).sub (tendsto_fOf h₁)
  have h4 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := ε)
    (f' := fun s => gOf κ₁ s - gOf κ₂ s) (fun x _ => ?_) hB.integrable.integrableOn h3
  · rw [h4]; ring
  · convert! (h₂.hasDerivAt_fOf x).sub (h₁.hasDerivAt_fOf x) using 1
    ring

/-- A06.  `S = F₁ - F₂` is band limited, `S^(0) = (v₁ - v₂)/2`, `S^(t) = (κ₂^(t) - κ₁^(t))/t²`. -/
theorem band_fOf_sub (h₁ : IsKernel κ₁ T₁) (h₂ : IsKernel κ₂ T₂) :
    Band (fun ε => fOf κ₁ ε - fOf κ₂ ε) ∧
    hatR (fun ε => fOf κ₁ ε - fOf κ₂ ε) 0 = ((varK κ₁ - varK κ₂) / 2 : ℝ) ∧
    ∀ t ≠ 0, hatR (fun ε => fOf κ₁ ε - fOf κ₂ ε) t = (hatR κ₂ t - hatR κ₁ t) / t ^ 2 := by
  obtain ⟨hB, h0, hv, hf⟩ := band_gOf_aux h₁ h₂
  obtain ⟨hS, hfS⟩ := hB.tail h0
  have h3 : (fun ε => ∫ s in Ioi ε, (gOf κ₁ s - gOf κ₂ s)) = fun ε => fOf κ₁ ε - fOf κ₂ ε :=
    funext fun ε => (fOf_sub_eq h₁ h₂ ε).symm
  rw [h3] at hS hfS
  refine ⟨hS, ?_, fun t ht => ?_⟩
  · have hd : ∀ ε, HasDerivAt (fun ε => fOf κ₁ ε - fOf κ₂ ε) (-(gOf κ₁ ε - gOf κ₂ ε)) ε :=
      fun ε => by
        convert! (h₁.hasDerivAt_fOf ε).sub (h₂.hasDerivAt_fOf ε) using 1
        ring
    have h4 := integral_pow_mul_of_hasDerivAt hd 0 (hS.integrable_pow_mul 0)
      (hS.integrable_pow_mul 1) (((hB.integrable_pow_mul 1).neg).congr
        (.of_forall fun x => (mul_neg _ _).symm))
    simp only [zero_add, pow_one, mul_neg, pow_zero, one_mul, Nat.cast_zero] at h4
    rw [integral_neg, hv] at h4
    rw [hatR_zero]
    congr 1
    linarith
  · have h4 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    rw [hfS t ht, hf t ht]
    field_simp
    linear_combination (hatR κ₁ t - hatR κ₂ t) * I_sq

/-- A06.  `r = g₂ - g₁ = S'` is band limited, `r^(0) = 0`, `r^(t) = i t S^(t)`. -/
theorem band_gOf_sub (h₁ : IsKernel κ₁ T₁) (h₂ : IsKernel κ₂ T₂) :
    Band (fun ε => gOf κ₂ ε - gOf κ₁ ε) ∧ hatR (fun ε => gOf κ₂ ε - gOf κ₁ ε) 0 = 0 ∧
    ∀ t, hatR (fun ε => gOf κ₂ ε - gOf κ₁ ε) t =
      I * t * hatR (fun ε => fOf κ₁ ε - fOf κ₂ ε) t := by
  obtain ⟨hB, h0, -, -⟩ := band_gOf_aux h₂ h₁
  refine ⟨hB, by rw [hatR_zero, h0, ofReal_zero], fun t => ?_⟩
  refine hatR_of_hasDerivAt (fun ε => ?_) (band_fOf_sub h₁ h₂).1.integrable hB.integrable t
  convert! (h₁.hasDerivAt_fOf ε).sub (h₂.hasDerivAt_fOf ε) using 1
  ring

end Op

end NextOrder
