module

public import NextOrder.OneTheorem.Local.Amplitude
public import NextOrder.OneTheorem.Stub.A3
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Eigenfunctions of low energy have no high momenta near `z`

`notes/onetheorem/LEAN-ROUTE.md`, Section 3, B2.  Let `φ` solve `-k²Δφ-uφ = εφ` in the unit ball
around `z`, and `w = cb(·-z)φ`, a Schwartz function (`B2.wS`).

* `B2.fourier_le`: `|ŵ(p/k)| ≤ A kⁿ (1+|ε|)^{-(d+1)} (1+|ζ|)^{-(p+d+1)}`, if `|p|²-u-ε` is bounded
  from below by `c(1+|p|²+|ε|)`;
* `B2.tail_deriv`: the derivatives of `(1-χ(kD))w` are `O(k^∞)` if `ε ≤ 1/2`;
* `B2.low_deriv`: the derivatives of `w` are `O(k^∞)` if `ε ≤ -2K²`;
* `B2.smv_eq`: `smv k χ z φ = χ(kD)w`;
* `sub_smv_le`, `deriv_crude`: the first two statements of the interface.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex FourierTransform
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace B2

/-! ## 1. The function `w = cb(·-z)φ` -/

/-- The cut-off function around `z`, with complex values. -/
def cbC (z x : Pos d) : ℂ := (cb (x - z) : ℂ)

theorem van_cbC (z : Pos d) : Van z (cbC z) := fun x hx => by
  rw [cbC, cb_eq_zero hx.le, Complex.ofReal_zero]

theorem exists_bd_cbC (d : ℕ) : ∃ C, ∀ z : Pos d, Bd C (cbC z) := by
  have h1 : ContDiff ℝ ∞ (cbC (0 : Pos d)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cb.comp (contDiff_id.sub contDiff_const))
  obtain ⟨C, hC⟩ := exists_bd h1 (van_cbC (0 : Pos d)).compact
  refine ⟨C, fun z => ?_⟩
  have h2 := hC.comp_sub z
  have h3 : (fun x => cbC (0 : Pos d) (x - z)) = cbC z := by ext x; simp [cbC]
  rwa [h3] at h2

theorem norm_cbC_le (z x : Pos d) : ‖cbC z x‖ ≤ 1 := by
  rw [cbC, Complex.norm_real, Real.norm_of_nonneg (cb_mem _).1]
  exact (cb_mem _).2

/-- The Schwartz function `cb(·-z)φ`. -/
def wS (z : Pos d) (φ : Pos d → ℂ) : 𝓢(Pos d, ℂ) := asSchwartz fun x => cbC z x * φ x

theorem wS_apply {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (z x : Pos d) :
    wS z φ x = cbC z x * φ x := by
  obtain ⟨C, hC⟩ := exists_bd_cbC d
  have h1 : HasCompactSupport fun x => cbC z x * φ x := (van_cbC z).compact.mul_right
  have h2 : ∃ g : 𝓢(Pos d, ℂ), (g : Pos d → ℂ) = fun x => cbC z x * φ x :=
    ⟨h1.toSchwartzMap ((hC z).smooth.mul hφ), rfl⟩
  rw [wS, asSchwartz_coe h2]

theorem wS_eq_nhds {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) {z y : Pos d} (hy : ‖y - z‖ ≤ 1 / 16) :
    (wS z φ : Pos d → ℂ) =ᶠ[𝓝 y] φ := by
  have : IsOpen {x : Pos d | ‖x - z‖ < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [this.mem_nhds (show ‖y - z‖ < 1 / 2 by linarith)] with x hx
  rw [wS_apply hφ, cbC, cb_eq_one (le_of_lt hx), Complex.ofReal_one, one_mul]

theorem deriv_wS_eq {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) {z y : Pos d} (hy : ‖y - z‖ ≤ 1 / 16)
    (p : ℕ) : iteratedFDeriv ℝ p (wS z φ) y = iteratedFDeriv ℝ p φ y :=
  (Filter.EventuallyEq.iteratedFDeriv ℝ (wS_eq_nhds hφ hy) p).eq_of_nhds

theorem chr_comm (x ζ : Pos d) : Op.Point.chr x ζ = Op.Point.chr ζ x := by
  rw [Op.Point.chr, Op.Point.chr, real_inner_comm]

theorem fourier_eq (w : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    𝓕 w ζ = ∫ x, Op.Point.chr ζ x * w x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [← chr_comm, ← Op.Point.fourierChar_eq_chr]
  rfl

theorem fourier_wS {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (z ζ : Pos d) :
    𝓕 (wS z φ) ζ = ∫ x, Op.Point.chr ζ x * cbC z x * φ x := by
  rw [fourier_eq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [wS_apply hφ, mul_assoc]

/-! ## 2. Derivatives of an inverse Fourier transform -/

theorem norm_iteratedFDeriv_fourierInv_le (G : 𝓢(Pos d, ℂ)) (p : ℕ) (y : Pos d) :
    ‖iteratedFDeriv ℝ p (𝓕⁻ G : 𝓢(Pos d, ℂ)) y‖ ≤ ∫ ζ, (2 * Real.pi) ^ p * (‖ζ‖ ^ p * ‖G ζ‖) := by
  have hG : ∀ n : ℕ, Integrable fun ζ => ‖ζ‖ ^ n * ‖G (-ζ)‖ := fun n => by
    have := (G.integrable_pow_mul volume n).comp_neg
    simpa using this
  have h2 : ((𝓕⁻ G : 𝓢(Pos d, ℂ)) : Pos d → ℂ) = 𝓕 (fun ζ => G (-ζ)) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg]
  rw [h2, Real.iteratedFDeriv_fourier (N := ⊤) (fun n _ => hG n)
    (G.continuous.comp continuous_neg).aestronglyMeasurable (n := p) (mod_cast le_top),
    Real.fourier_eq]
  refine (norm_integral_le_of_norm_le ((hG p).const_mul ((2 * Real.pi) ^ p))
    (.of_forall fun ζ => ?_)).trans (le_of_eq ?_)
  · rw [Circle.norm_smul]
    refine (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans ?_
    have h3 : (2 * Real.pi * ‖(innerSL ℝ : Pos d →L[ℝ] Pos d →L[ℝ] ℝ)‖) ^ p ≤
        (2 * Real.pi) ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ p
      exact mul_le_of_le_one_right (by positivity) (norm_innerSL_le ℝ)
    rw [mul_assoc]
    gcongr
  · have := integral_neg_eq_self
      (fun ζ : Pos d => (2 * Real.pi) ^ p * (‖ζ‖ ^ p * ‖G ζ‖)) volume
    simpa using this

/-- `∫ (1+|ζ|)^{-(d+1)}dζ`. -/
def I1 (d : ℕ) : ℝ := ∫ ζ : Pos d, ((1 + ‖ζ‖) ^ (d + 1))⁻¹

theorem integrable_I1 (d : ℕ) : Integrable fun ζ : Pos d => ((1 + ‖ζ‖) ^ (d + 1))⁻¹ := by
  have := integrable_one_add_norm (E := Pos d) (μ := volume) (r := (d + 1 : ℕ)) (by simp)
  refine this.congr (.of_forall fun y => ?_)
  beta_reduce
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem I1_nonneg (d : ℕ) : 0 ≤ I1 d := integral_nonneg fun ζ => by positivity

theorem deriv_fourierInv_le (G : 𝓢(Pos d, ℂ)) (p : ℕ) {A : ℝ}
    (hG : ∀ ζ, ‖G ζ‖ ≤ A * ((1 + ‖ζ‖) ^ (p + (d + 1)))⁻¹) (y : Pos d) :
    ‖iteratedFDeriv ℝ p (𝓕⁻ G : 𝓢(Pos d, ℂ)) y‖ ≤ (2 * Real.pi) ^ p * I1 d * A := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hG 0)
  refine (norm_iteratedFDeriv_fourierInv_le G p y).trans ?_
  have h1 : ∀ ζ : Pos d, (2 * Real.pi) ^ p * (‖ζ‖ ^ p * ‖G ζ‖) ≤
      (2 * Real.pi) ^ p * (A * ((1 + ‖ζ‖) ^ (d + 1))⁻¹) := by
    intro ζ
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : ‖ζ‖ ^ p ≤ (1 + ‖ζ‖) ^ p := by gcongr; linarith [norm_nonneg ζ]
    have h3 : 0 < 1 + ‖ζ‖ := by positivity
    calc ‖ζ‖ ^ p * ‖G ζ‖ ≤ (1 + ‖ζ‖) ^ p * (A * ((1 + ‖ζ‖) ^ (p + (d + 1)))⁻¹) := by
          gcongr
          exact hG ζ
      _ = A * ((1 + ‖ζ‖) ^ (d + 1))⁻¹ := by rw [pow_add]; field_simp
  refine (integral_mono_of_nonneg (.of_forall fun ζ => by positivity)
    (((integrable_I1 d).const_mul A).const_mul _) (.of_forall h1)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul, I1]
  ring

/-! ## 3. The bound for the transform -/

/-- `1+|p|²+|ε|`, `p = 2πkζ`. -/
def sg (k ε : ℝ) (ζ : Pos d) : ℝ := 1 + ‖(2 * Real.pi * k) • ζ‖ ^ 2 + |ε|

theorem one_le_sg (k ε : ℝ) (ζ : Pos d) : 1 ≤ sg k ε ζ := by
  unfold sg; have := abs_nonneg ε; nlinarith [sq_nonneg ‖(2 * Real.pi * k) • ζ‖]

/-- `(1+|ζ|)k² ≤ 2(1+|p|²)`. -/
theorem weight_le {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (ζ : Pos d) :
    k ^ 2 * (1 + ‖ζ‖) ≤ 2 * (1 + ‖(2 * Real.pi * k) • ζ‖ ^ 2) := by
  have hpi := Real.pi_gt_three
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
  have h0 : k ^ 2 ≤ 1 := pow_le_one₀ hk.le hk1
  have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
  have h2 : k ^ 2 * ‖ζ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * k ^ 2 * ‖ζ‖ ^ 2 := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h1
  have h3 : ‖ζ‖ ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg (‖ζ‖ - 1), norm_nonneg ζ]
  have h4 : k ^ 2 * ‖ζ‖ ≤ k ^ 2 * (1 + ‖ζ‖ ^ 2) := by gcongr
  nlinarith

theorem dec_le {k ε : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (ζ : Pos d) (a b n : ℕ) :
    (k / √(sg k ε ζ)) ^ (2 * (a + b + n)) ≤
      2 ^ b * (k ^ n * ((1 + |ε|) ^ a)⁻¹ * ((1 + ‖ζ‖) ^ b)⁻¹) := by
  have hs := one_le_sg k ε ζ
  have hs0 : 0 < sg k ε ζ := by linarith
  have h0 : k ^ 2 ≤ 1 := pow_le_one₀ hk.le hk1
  rw [pow_mul, div_pow, Real.sq_sqrt hs0.le]
  set t := k ^ 2 / sg k ε ζ with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : t ≤ (1 + |ε|)⁻¹ := by
    rw [ht, div_le_iff₀ hs0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc k ^ 2 * (1 + |ε|) ≤ 1 * (1 + |ε|) := by gcongr
      _ ≤ sg k ε ζ := by unfold sg; nlinarith [sq_nonneg ‖(2 * Real.pi * k) • ζ‖]
  have h2 : t ≤ 2 * (1 + ‖ζ‖)⁻¹ := by
    rw [ht, div_le_iff₀ hs0]
    have := weight_le hk hk1 ζ
    have h3 : 0 < 1 + ‖ζ‖ := by positivity
    rw [show 2 * (1 + ‖ζ‖)⁻¹ * sg k ε ζ = 2 * sg k ε ζ / (1 + ‖ζ‖) by ring, le_div_iff₀ h3]
    unfold sg
    linarith [abs_nonneg ε]
  have h3 : t ≤ k := by
    rw [ht, div_le_iff₀ hs0]
    calc k ^ 2 = k * k := sq k
      _ ≤ k * sg k ε ζ := by gcongr; linarith
  calc t ^ (a + b + n) = t ^ a * t ^ b * t ^ n := by rw [pow_add, pow_add]
    _ ≤ (1 + |ε|)⁻¹ ^ a * (2 * (1 + ‖ζ‖)⁻¹) ^ b * k ^ n := by gcongr
    _ = _ := by rw [mul_pow, inv_pow, inv_pow]; ring

/-- **The transform of `cb(·-z)φ`** is `O(k^∞)`, with every power of `(1+|ε|)⁻¹` and `(1+|ζ|)⁻¹`,
where `|p|²-u-ε` is not small. -/
theorem fourier_le (B : ℕ → ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) (b n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (k ε : ℝ) (z ζ : Pos d) (u : Pos d → ℝ) (φ : Pos d → ℂ), 0 < k → k ≤ 1 → CbB 1 B u →
      IsSol k ε z u φ → (∀ x, sg k ε ζ ≤ Λ * (‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x)) →
      ‖𝓕 (wS z φ) ζ‖ ≤ A * (k ^ n * ((1 + |ε|) ^ (d + 1))⁻¹) * ((1 + ‖ζ‖) ^ b)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_bd_cbC d
  obtain ⟨A, hA, h⟩ := amp_le (d := d) B C Λ hΛ (2 * ((d + 1) + b + n))
  refine ⟨A * 2 ^ b, by positivity, fun k ε z ζ u φ hk hk1 hu hφ hs => ?_⟩
  rw [fourier_wS hφ.smooth]
  refine (h k ε (sg k ε ζ) z ζ u φ (cbC z) hk hk1 (one_le_sg k ε ζ) hu hφ (hC z) (van_cbC z)
    (by unfold sg; linarith [abs_nonneg ε]) hs).trans ?_
  refine (mul_le_mul_of_nonneg_left (dec_le hk hk1 ζ (d + 1) b n) hA).trans (le_of_eq ?_)
  ring

/-- The lower bound for `|p|²-u-ε` for `|p| ≥ K` and `ε ≤ 1/2`. -/
theorem sg_le_high {K k ε : ℝ} (hK : 0 < K) (hε : ε ≤ 1 / 2) {u : Pos d → ℝ}
    (hu : ∀ x, u x ≤ K ^ 2 - 2) {ζ : Pos d} (hζ : K ≤ ‖(2 * Real.pi * k) • ζ‖) (x : Pos d) :
    sg k ε ζ ≤ (1 + K ^ 2) * (‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x) := by
  have h1 : K ^ 2 ≤ ‖(2 * Real.pi * k) • ζ‖ ^ 2 := pow_le_pow_left₀ hK.le hζ 2
  have h2 : |ε| - 1 ≤ -ε := by
    rcases abs_cases ε with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have h3 := hu x
  have h4 := abs_nonneg ε
  unfold sg
  set P := ‖(2 * Real.pi * k) • ζ‖ ^ 2
  have h5 : P - K ^ 2 + 1 + |ε| ≤ P - ε - u x := by linarith
  have h6 : 0 ≤ K ^ 2 * (P - K ^ 2 + |ε|) := by
    have : 0 ≤ P - K ^ 2 := by linarith
    positivity
  calc 1 + P + |ε| ≤ (1 + K ^ 2) * (P - K ^ 2 + 1 + |ε|) := by nlinarith
    _ ≤ _ := by gcongr

/-- The lower bound for `|p|²-u-ε` for all `p` and `ε ≤ -2K²`. -/
theorem sg_le_low {K k ε : ℝ} (hε : ε ≤ -(2 * K ^ 2)) {u : Pos d → ℝ}
    (hu : ∀ x, u x ≤ K ^ 2 - 2) (ζ : Pos d) (x : Pos d) :
    sg k ε ζ ≤ 2 * (‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x) := by
  have h1 := sq_nonneg ‖(2 * Real.pi * k) • ζ‖
  have h2 : |ε| = -ε := abs_of_nonpos (by nlinarith [sq_nonneg K])
  have h3 := hu x
  unfold sg
  rw [h2]
  linarith

/-- The lower bound for `|p|²-u-ε` for all `ε` and `|p|² ≥ 4(K²+|ε|)`. -/
theorem sg_le_far {K k ε : ℝ} {u : Pos d → ℝ} (hu : ∀ x, u x ≤ K ^ 2 - 2) {ζ : Pos d}
    (hζ : 4 * (K ^ 2 + |ε|) ≤ ‖(2 * Real.pi * k) • ζ‖ ^ 2) (x : Pos d) :
    sg k ε ζ ≤ 2 * (‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x) := by
  have h1 := le_abs_self ε
  have h2 := abs_nonneg ε
  have h3 := hu x
  have h4 := sq_nonneg K
  unfold sg
  linarith

/-! ## 4. The smoothed function `χ(kD)w` -/

/-- The Schwartz function `χ(kD)w`. -/
def Sm (k : ℝ) (χ w : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (ptS k χ) (𝓕 w))

theorem cutF_apply {k : ℝ} (hk : k ≠ 0) (χ w : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    SchwartzMap.smulLeftCLM ℂ (ptS k χ) (𝓕 w) ζ = χ ((2 * Real.pi * k) • ζ) * 𝓕 w ζ := by
  rw [SchwartzMap.smulLeftCLM_apply_apply (ptS k χ).hasTemperateGrowth, Op.Point.ptS_apply hk,
    smul_eq_mul]

/-- `⟨χ(kD)δ_y, w⟩ = (χ(kD)w)(y)` for real `χ`. -/
theorem smv_eq {k : ℝ} (hk : k ≠ 0) {χ : 𝓢(Pos d, ℂ)} (hχ : ∀ p, conj (χ p) = χ p) (z : Pos d)
    {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (y : Pos d) :
    smv k χ z φ y = Sm k χ (wS z φ) y := by
  have h1 : smv k χ z φ y = ⟪pt k y χ, (wS z φ).toLp 2⟫_ℂ := by
    rw [L2.inner_def, smv]
    refine integral_congr_ae ?_
    filter_upwards [(wS z φ).coeFn_toLp two_ne_zero volume] with x hx
    rw [hx, RCLike.inner_apply, wS_apply hφ, cbC, mul_comm]
  rw [h1, Op.Point.inner_pt_eq_integral hk, SchwartzMap.toLp_fourier_eq, Sm,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 (wS z φ)).coeFn_toLp two_ne_zero volume] with ζ hζ
  rw [hζ, cutF_apply hk, map_mul, hχ, mul_assoc]
  have h2 : conj (Op.Point.chr y ζ) = (Real.fourierChar (inner ℝ ζ y) : ℂ) := by
    rw [← Op.Point.fourierChar_eq_chr, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg,
      real_inner_comm]
  rw [h2]
  rfl

theorem exists_norm_le (χ : 𝓢(Pos d, ℂ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖χ p‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := χ.decay 0 0
  exact ⟨M, hM.le, fun p => by simpa using h p⟩

theorem sub_Sm (k : ℝ) (χ w : 𝓢(Pos d, ℂ)) :
    w - Sm k χ w = 𝓕⁻ (𝓕 w - SchwartzMap.smulLeftCLM ℂ (ptS k χ) (𝓕 w)) := by
  rw [Sm, FourierTransform.fourierInv_sub, FourierTransform.fourierInv_fourier_eq]

/-- **For `ε ≤ 1/2` the derivatives of `(1-χ(kD))w` are `O(k^∞)`**, with the factor
`(1+|ε|)^{-(d+1)}`. -/
theorem tail_deriv (B : ℕ → ℝ) {K : ℝ} (hK : 0 < K) {χ : 𝓢(Pos d, ℂ)}
    (hχ : ∀ p, ‖p‖ ≤ K → χ p = 1) (p n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (k ε : ℝ) (z : Pos d) (u : Pos d → ℝ) (φ : Pos d → ℂ), 0 < k → k ≤ 1 → CbB 1 B u →
      (∀ x, u x ≤ K ^ 2 - 2) → IsSol k ε z u φ → ε ≤ 1 / 2 → ∀ y,
      ‖iteratedFDeriv ℝ p (wS z φ - Sm k χ (wS z φ) : 𝓢(Pos d, ℂ)) y‖ ≤
        A * (k ^ n * ((1 + |ε|) ^ (d + 1))⁻¹) := by
  obtain ⟨M, hM, hχM⟩ := exists_norm_le χ
  obtain ⟨A, hA, h⟩ := fourier_le (d := d) B (Λ := 1 + K ^ 2) (by nlinarith) (p + (d + 1)) n
  refine ⟨(2 * Real.pi) ^ p * I1 d * ((1 + M) * A),
    mul_nonneg (mul_nonneg (by positivity) (I1_nonneg d)) (by positivity),
    fun k ε z u φ hk hk1 hu huK hφ hε y => ?_⟩
  rw [sub_Sm]
  refine (deriv_fourierInv_le (A := (1 + M) * (A * (k ^ n * ((1 + |ε|) ^ (d + 1))⁻¹))) _ p
    (fun ζ => ?_) y).trans (le_of_eq (by ring))
  rw [_root_.sub_apply, cutF_apply hk.ne']
  rcases le_total ‖(2 * Real.pi * k) • ζ‖ K with hζ | hζ
  · rw [hχ _ hζ, one_mul, sub_self, norm_zero]
    positivity
  · have h1 := h k ε z ζ u φ hk hk1 hu hφ (sg_le_high hK hε huK hζ)
    have h2 : 𝓕 (wS z φ) ζ - χ ((2 * Real.pi * k) • ζ) * 𝓕 (wS z φ) ζ =
        (1 - χ ((2 * Real.pi * k) • ζ)) * 𝓕 (wS z φ) ζ := by ring
    have h3 : ‖1 - χ ((2 * Real.pi * k) • ζ)‖ ≤ 1 + M :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hχM ((2 * Real.pi * k) • ζ)])
    rw [h2, norm_mul, mul_assoc (1 + M)]
    exact mul_le_mul h3 h1 (norm_nonneg _) (by positivity)

/-- **For `ε ≤ -2K²` the derivatives of `w` are `O(k^∞)`**, with the factor `(1+|ε|)^{-(d+1)}`. -/
theorem low_deriv (B : ℕ → ℝ) (K : ℝ) (p n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (k ε : ℝ) (z : Pos d) (u : Pos d → ℝ) (φ : Pos d → ℂ), 0 < k → k ≤ 1 → CbB 1 B u →
      (∀ x, u x ≤ K ^ 2 - 2) → IsSol k ε z u φ → ε ≤ -(2 * K ^ 2) → ∀ y,
      ‖iteratedFDeriv ℝ p (wS z φ) y‖ ≤ A * (k ^ n * ((1 + |ε|) ^ (d + 1))⁻¹) := by
  obtain ⟨A, hA, h⟩ := fourier_le (d := d) B (Λ := 2) (by norm_num) (p + (d + 1)) n
  refine ⟨(2 * Real.pi) ^ p * I1 d * A,
    mul_nonneg (mul_nonneg (by positivity) (I1_nonneg d)) hA,
    fun k ε z u φ hk hk1 hu huK hφ hε y => ?_⟩
  have h1 := deriv_fourierInv_le (A := A * (k ^ n * ((1 + |ε|) ^ (d + 1))⁻¹)) (𝓕 (wS z φ)) p
    (fun ζ => h k ε z ζ u φ hk hk1 hu hφ (sg_le_low hε huK ζ)) y
  rw [FourierTransform.fourierInv_fourier_eq] at h1
  exact h1.trans (le_of_eq (by ring))

/-- A crude bound for the derivatives of `w`, for all energies. -/
theorem crude_deriv (B : ℕ → ℝ) (K : ℝ) (p : ℕ) : ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
    ∀ (k ε : ℝ) (z : Pos d) (u : Pos d → ℝ) (φ : Pos d → ℂ), 0 < k → k ≤ 1 → CbB 1 B u →
      (∀ x, u x ≤ K ^ 2 - 2) → IsSol k ε z u φ → ∀ y,
      ‖iteratedFDeriv ℝ p (wS z φ) y‖ ≤ A * (k ^ N)⁻¹ * (1 + |ε|) ^ N := by
  obtain ⟨A, hA, h⟩ := fourier_le (d := d) B (Λ := 2) (by norm_num) (p + (d + 1)) 0
  set b := p + (d + 1) with hb
  have hV := vB_nonneg d
  refine ⟨2 * b, (2 * Real.pi) ^ p * I1 d * (A + vB d * (2 * (5 + 4 * K ^ 2)) ^ b),
    mul_nonneg (mul_nonneg (by positivity) (I1_nonneg d)) (by positivity),
    fun k ε z u φ hk hk1 hu huK hφ y => ?_⟩
  have hε := abs_nonneg ε
  have hE : (1 : ℝ) ≤ (1 + |ε|) ^ (2 * b) := one_le_pow₀ (by linarith)
  have hk' : 1 ≤ (k ^ (2 * b))⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hk.le hk1)
  have hF : 1 ≤ (k ^ (2 * b))⁻¹ * (1 + |ε|) ^ (2 * b) := one_le_mul_of_one_le_of_one_le hk' hE
  have h1 := deriv_fourierInv_le (A := (A + vB d * (2 * (5 + 4 * K ^ 2)) ^ b) *
      ((k ^ (2 * b))⁻¹ * (1 + |ε|) ^ (2 * b))) (𝓕 (wS z φ)) p (fun ζ => ?_) y
  · rw [FourierTransform.fourierInv_fourier_eq] at h1
    exact h1.trans (le_of_eq (by ring))
  rw [← hb]
  have hζ0 : 0 < 1 + ‖ζ‖ := by positivity
  rcases le_total (4 * (K ^ 2 + |ε|)) (‖(2 * Real.pi * k) • ζ‖ ^ 2) with hζ | hζ
  · refine (h k ε z ζ u φ hk hk1 hu hφ (sg_le_far huK hζ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : k ^ 0 * ((1 + |ε|) ^ (d + 1))⁻¹ ≤ 1 := by
      rw [pow_zero, one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    calc A * (k ^ 0 * ((1 + |ε|) ^ (d + 1))⁻¹) ≤ A * 1 := by gcongr
      _ ≤ (A + vB d * (2 * (5 + 4 * K ^ 2)) ^ b) * 1 := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by gcongr
  · have h2 : ‖𝓕 (wS z φ) ζ‖ ≤ vB d := by
      rw [fourier_wS hφ.smooth]
      simpa using hφ.trivial (van_cbC z) (norm_cbC_le z) ζ
    have h3 : 1 + ‖ζ‖ ≤ 2 * (5 + 4 * K ^ 2) * ((k ^ 2)⁻¹ * (1 + |ε|)) := by
      have h4 := weight_le hk hk1 ζ
      have h5 : 1 + ‖(2 * Real.pi * k) • ζ‖ ^ 2 ≤ (5 + 4 * K ^ 2) * (1 + |ε|) := by
        nlinarith [mul_nonneg (sq_nonneg K) hε]
      rw [show 2 * (5 + 4 * K ^ 2) * ((k ^ 2)⁻¹ * (1 + |ε|)) =
        2 * ((5 + 4 * K ^ 2) * (1 + |ε|)) / k ^ 2 by ring, le_div_iff₀ (by positivity)]
      linarith
    have h6 : (1 + ‖ζ‖) ^ b ≤ (2 * (5 + 4 * K ^ 2)) ^ b *
        ((k ^ (2 * b))⁻¹ * (1 + |ε|) ^ (2 * b)) := by
      calc (1 + ‖ζ‖) ^ b ≤ (2 * (5 + 4 * K ^ 2) * ((k ^ 2)⁻¹ * (1 + |ε|))) ^ b := by gcongr
        _ = (2 * (5 + 4 * K ^ 2)) ^ b * ((k ^ (2 * b))⁻¹ * (1 + |ε|) ^ b) := by
            rw [mul_pow (2 * (5 + 4 * K ^ 2)), mul_pow (k ^ 2)⁻¹, inv_pow, ← pow_mul]
        _ ≤ _ := by
            gcongr
            · linarith
            · omega
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖𝓕 (wS z φ) ζ‖ * (1 + ‖ζ‖) ^ b ≤ vB d * ((2 * (5 + 4 * K ^ 2)) ^ b *
        ((k ^ (2 * b))⁻¹ * (1 + |ε|) ^ (2 * b))) := by gcongr
      _ = vB d * (2 * (5 + 4 * K ^ 2)) ^ b * ((k ^ (2 * b))⁻¹ * (1 + |ε|) ^ (2 * b)) := by ring
      _ ≤ _ := by
          gcongr
          linarith

/-- The eigenfunctions of the torus are solutions in the unit ball around `z`. -/
theorem isSol {B : ℕ → ℝ} {K v₀ ℓ k : ℝ} {q : ℕ} {z : Pos d} {u u' : Pos d → ℝ} {e : ℕ → ℝ}
    {φ : ℕ → Pos d → ℂ} (h : LocalAt B K v₀ q ℓ k z u u' e φ) (i : ℕ) :
    IsSol k (e i) z u' (φ i) :=
  ⟨h.eig.smooth i, fun x hx => by rw [← h.eq x hx]; exact h.eig.eig i x,
    h.eig.ball_le (by linarith [h.side]) i z (by linarith [h.side])⟩

end B2

variable {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

/-- **For energies `≤ 1/2` the value of `φ_i` at `y` is its smoothed value, up to `O(k^∞)`.** -/
theorem sub_smv_le (hF : LFrame B K v₀ t₀ m χ κ) (q n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
    LocalAt B K v₀ q ℓ k z u u' e φ → ∀ i, e i ≤ 1 / 2 → ∀ y, ‖y - z‖ ≤ 1 / 16 →
      ‖φ i y - smv k χ z (φ i) y‖ ≤ A * k ^ n * ((1 + |e i|) ^ (d + 1))⁻¹ := by
  obtain ⟨A, hA, h⟩ := B2.tail_deriv B hF.frame.hK hF.frame.hχ.one 0 n
  refine ⟨A, hA, fun ℓ k z u u' e φ hk hk1 hL i hi y hy => ?_⟩
  have h1 := h k (e i) z u' (φ i) hk hk1 hL.pot.cb hL.high (B2.isSol hL i) hi y
  rw [norm_iteratedFDeriv_zero, _root_.sub_apply] at h1
  rw [B2.smv_eq hk.ne' hF.frame.hχ.real z (hL.eig.smooth i),
    ← (B2.wS_eq_nhds (hL.eig.smooth i) hy).eq_of_nhds, mul_assoc]
  exact h1

/-- A crude bound for all energies and all derivatives: powers of `1/k` and of `1+|e_i|`. -/
theorem deriv_crude (_hF : LFrame B K v₀ t₀ m χ κ) (q p : ℕ) : ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
    ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
    LocalAt B K v₀ q ℓ k z u u' e φ → ∀ i y, ‖y - z‖ ≤ 1 / 16 →
      ‖iteratedFDeriv ℝ p (φ i) y‖ ≤ A * (k ^ N)⁻¹ * (1 + |e i|) ^ N := by
  obtain ⟨N, A, hA, h⟩ := B2.crude_deriv (d := d) B K p
  refine ⟨N, A, hA, fun ℓ k z u u' e φ hk hk1 hL i y hy => ?_⟩
  rw [← B2.deriv_wS_eq (hL.eig.smooth i) hy p]
  exact h k (e i) z u' (φ i) hk hk1 hL.pot.cb hL.high (B2.isSol hL i) y

end NextOrder.OneTheorem.Upper
