module

public import NextOrder.OneTheorem.Cell.Fourier

/-!
# Weighted norms of the Fourier coefficients (part of node N3)

`wnorm s c = ∑_n (1+∑|n_i|)^{2s}|c_n|²` with values in `[0,∞]`.

* `rapidCo_of_wnorm`: coefficients with finite norms of all orders decrease rapidly;
* `wnorm_mul_le`: multiplication by a smooth periodic function `u` is bounded.  The coefficients of
  `uf` are the convolution of those of `u` and `f` (`A1.hasSum_conv`), the weight is
  submultiplicative (`A1.wn_add_le`), and the inequality of Cauchy and Schwarz with the weight
  `(1+∑|k_i|)^s |u_k|` gives the constant `(∑_k (1+∑|k_i|)^s |u_k|)²`;
* `deriv_le_wnorm`: `|D^n f(x)|² ≤ C wnorm (n+d) (fco ℓ f)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ : ℝ}

namespace A1

/-! ## 1. Sums with values in `[0,∞]` -/

/-- The inequality of Cauchy and Schwarz for sums in `[0,∞]`. -/
theorem tsum_mul_sq_le {ι : Type*} (a b : ι → ℝ≥0∞) :
    (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := by
  let _ : MeasurableSpace ι := ⊤
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := a) (g := b) measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable
  simp only [lintegral_count, Pi.mul_apply, ENNReal.rpow_two] at h1
  refine (pow_le_pow_left₀ zero_le h1 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- The same with a weight. -/
theorem tsum_mul_sq_le' {ι : Type*} (a b : ι → ℝ≥0∞) :
    (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i) * ∑' i, a i * b i ^ 2 := by
  have h1 : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ 2 = t := fun t => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h2 := tsum_mul_sq_le (fun i => a i ^ (1 / 2 : ℝ)) fun i => a i ^ (1 / 2 : ℝ) * b i
  simp only [mul_pow, h1, ← mul_assoc, ← sq] at h2
  exact h2

/-- `(1+∑|n_i|)^s |c_n|` as an element of `[0,∞]`. -/
noncomputable def wt (s : ℕ) (c : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (wn n ^ s * ‖c n‖)

theorem wnorm_eq (s : ℕ) (c : (Fin d → ℤ) → ℂ) : wnorm s c = ∑' n, wt s c n ^ 2 := by
  refine tsum_congr fun n => ?_
  rw [wt, ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (wn_pos n).le _) (norm_nonneg _))]
  congr 1; ring

theorem tsum_wt_ne_top {c : (Fin d → ℤ) → ℂ} (hc : RapidCo c) (s : ℕ) : ∑' n, wt s c n ≠ ⊤ :=
  (summable_of_rapid hc s).tsum_ofReal_ne_top

/-! ## 2. The coefficients of a product -/

/-- The coefficients of `uf` are the convolution of the coefficients. -/
theorem hasSum_conv (hℓ : 0 < ℓ) {u f : Pos d → ℂ} (hu : Continuous u) (hf : MemLp f 2 (cm d ℓ))
    (n : Fin d → ℤ) :
    HasSum (fun m => fco ℓ u (n - m) * fco ℓ f m) (fco ℓ (fun x => u x * f x) n) := by
  have h1 : Continuous fun x => conj (u x) * pw ℓ n x :=
    (continuous_conj.comp hu).mul (continuous_pw ℓ n)
  have h2 := fco_hasSum hℓ (memLp_cont hℓ h1 2) hf
  have h3 : ∀ m, conj (fco ℓ (fun x => conj (u x) * pw ℓ n x) m) = fco ℓ u (n - m) := fun m => by
    rw [fco, map_mul, conj_ofReal, ← integral_conj, fco]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul, conj_conj, conj_pw, sub_eq_add_neg, neg_neg, pw_add]
    ring
  simp only [h3] at h2
  convert h2 using 1
  rw [fco]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul, conj_conj]
  ring

theorem wt_conv_le (hℓ : 0 < ℓ) {u f : Pos d → ℂ} (hu : Continuous u) (hf : MemLp f 2 (cm d ℓ))
    (s : ℕ) (n : Fin d → ℤ) :
    wt s (fco ℓ fun x => u x * f x) n ≤ ∑' m, wt s (fco ℓ u) (n - m) * wt s (fco ℓ f) m := by
  have h0 := hasSum_conv hℓ hu hf n
  have h1 : ‖fco ℓ (fun x => u x * f x) n‖ₑ ≤ ∑' m, ‖fco ℓ u (n - m) * fco ℓ f m‖ₑ := by
    rw [← h0.tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm
  rw [wt, ENNReal.ofReal_mul (pow_nonneg (wn_pos n).le _), ofReal_norm]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  have p (k : Fin d → ℤ) : 0 ≤ wn k ^ s := pow_nonneg (wn_pos k).le _
  rw [wt, wt, ← ofReal_norm, norm_mul,
    ← ENNReal.ofReal_mul (p n), ← ENNReal.ofReal_mul (mul_nonneg (p _) (norm_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : wn n ^ s ≤ wn (n - m) ^ s * wn m ^ s := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (wn_pos n).le ?_ s
    simpa using wn_add_le (n - m) m
  calc wn n ^ s * (‖fco ℓ u (n - m)‖ * ‖fco ℓ f m‖)
      ≤ wn (n - m) ^ s * wn m ^ s * (‖fco ℓ u (n - m)‖ * ‖fco ℓ f m‖) := by gcongr
    _ = _ := by ring

end A1

/-- Coefficients with finite weighted norms of all orders decrease rapidly. -/
theorem rapidCo_of_wnorm {c : (Fin d → ℤ) → ℂ} (h : ∀ s, wnorm s c ≠ ⊤) : RapidCo c := by
  intro N
  refine ⟨√(wnorm N c).toReal, fun n => Real.le_sqrt_of_sq_le ?_⟩
  have h1 : ENNReal.ofReal (wn n ^ (2 * N) * ‖c n‖ ^ 2) ≤ wnorm N c :=
    le_tsum (fun n => ENNReal.ofReal (wn n ^ (2 * N) * ‖c n‖ ^ 2)) n
  calc (wn n ^ N * ‖c n‖) ^ 2 = wn n ^ (2 * N) * ‖c n‖ ^ 2 := by ring
    _ ≤ _ := (ENNReal.ofReal_le_iff_le_toReal (h N)).1 h1

/-- Multiplication by a smooth periodic function is bounded in the weighted norms. -/
theorem wnorm_mul_le (hℓ : 0 < ℓ) {u : Pos d → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : Geom.Invariant u (.periodic ℓ)) (s : ℕ) : ∃ C : ℝ≥0, ∀ f : Pos d → ℂ,
      MemLp f 2 (volume.restrict (tcell d ℓ)) →
      wnorm s (fco ℓ fun x => u x * f x) ≤ C * wnorm s (fco ℓ f) := by
  set A : ℝ≥0∞ := ∑' k, A1.wt s (fco ℓ u) k with hA
  have hA' : A ≠ ⊤ := A1.tsum_wt_ne_top (fco_rapid hℓ hu hp) s
  refine ⟨(A ^ 2).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.pow_ne_top hA'), A1.wnorm_eq, A1.wnorm_eq]
  have hr : ∀ n : Fin d → ℤ, ∑' m, A1.wt s (fco ℓ u) (n - m) = A := fun n =>
    (Equiv.subLeft n).tsum_eq (A1.wt s (fco ℓ u))
  have hl : ∀ m : Fin d → ℤ, ∑' n, A1.wt s (fco ℓ u) (n - m) = A := fun m =>
    (Equiv.subRight m).tsum_eq (A1.wt s (fco ℓ u))
  calc ∑' n, A1.wt s (fco ℓ fun x => u x * f x) n ^ 2
      ≤ ∑' n, A * ∑' m, A1.wt s (fco ℓ u) (n - m) * A1.wt s (fco ℓ f) m ^ 2 := by
        refine tsum_le_tsum fun n => ?_
        refine (pow_le_pow_left₀ zero_le (A1.wt_conv_le hℓ hu.continuous hf s n) 2).trans ?_
        exact (A1.tsum_mul_sq_le' _ _).trans_eq (by rw [hr])
    _ = A ^ 2 * ∑' m, A1.wt s (fco ℓ f) m ^ 2 := by
        rw [ENNReal.tsum_mul_left, tsum_comm]
        simp_rw [ENNReal.tsum_mul_right, hl]
        rw [ENNReal.tsum_mul_left, ← mul_assoc, sq]

/-- The derivatives of a smooth periodic function are bounded by a weighted norm.  The constant
depends on `ℓ`; it is used for qualitative statements only. -/
theorem deriv_le_wnorm (hℓ : 0 < ℓ) (n : ℕ) : ∃ (s : ℕ) (C : ℝ≥0), ∀ f : Pos d → ℂ,
    ContDiff ℝ ∞ f → Geom.Invariant f (.periodic ℓ) → ∀ x,
      ENNReal.ofReal (‖iteratedFDeriv ℝ n f x‖ ^ 2) ≤ C * wnorm s (fco ℓ f) := by
  set B : ℝ≥0∞ := ∑' m : Fin d → ℤ,
    ENNReal.ofReal ((2 * Real.pi / ℓ) ^ n * (wn m ^ d)⁻¹) ^ 2 with hB
  have pp : 0 ≤ (2 * Real.pi / ℓ) ^ n := by positivity
  have hB' : B ≠ ⊤ := by
    have h1 : B = ENNReal.ofReal ((2 * Real.pi / ℓ) ^ n) ^ 2 *
        ∑' m : Fin d → ℤ, ENNReal.ofReal ((wn m ^ (2 * d))⁻¹) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [ENNReal.ofReal_mul pp, mul_pow,
        ← ENNReal.ofReal_pow (inv_nonneg.2 (pow_nonneg (A1.wn_pos m).le _)), inv_pow, ← pow_mul,
        mul_comm d 2]
    rw [h1]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (A1.tsum_wn_lt_top d).ne
  refine ⟨n + d, B.toNNReal, fun f hf hp x => ?_⟩
  have hc := fco_rapid hℓ hf hp
  have h1 : f = fun x => ∑' m, fco ℓ f m * pw ℓ m x :=
    funext fun x => (hasSum_fser hℓ hf hp x).tsum_eq.symm
  have h2 : ‖iteratedFDeriv ℝ n f x‖ₑ ≤
      ∑' m, ENNReal.ofReal ((2 * Real.pi / ℓ) ^ n * (wn m ^ d)⁻¹) *
        A1.wt (n + d) (fco ℓ f) m := by
    conv_lhs => rw [h1]
    rw [A1.iteratedFDeriv_fser hℓ hc]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun m => ?_)
    have h3 : 0 < wn m ^ d := pow_pos (A1.wn_pos m) d
    rw [A1.wt, ← ENNReal.ofReal_mul (mul_nonneg pp (inv_nonneg.2 h3.le)), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal
      ((A1.norm_iteratedFDeriv_term_le hℓ (fco ℓ f) n m x).trans_eq ?_)
    rw [pow_add]
    field_simp
  rw [ENNReal.coe_toNNReal hB', A1.wnorm_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (pow_le_pow_left₀ zero_le h2 2).trans (A1.tsum_mul_sq_le _ _)

end NextOrder.OneTheorem.Upper
