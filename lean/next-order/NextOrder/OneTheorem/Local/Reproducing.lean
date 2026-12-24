module

public import NextOrder.OneTheorem.Local.LowMomenta

/-!
# The reproducing formula: derivatives cost a factor `1/k`

`notes/onetheorem/LEAN-ROUTE.md`, Section 3, B2, `deriv_le_avg`.

`Sm k χ w = χ(kD)w` is the integral of `w` against `(2πk)^{-d} χ^((x-y)/(2πk))` (`B2.Sm_eq`,
`B2.kernel_le`).  So the derivatives of `Sm k χ w` at `y` are bounded by averages of `|w|` near `y`
at the scale `k`, with constants that depend on `χ`, the order `p`, and the power in the weight only
(`B2.deriv_Sm_le`).  In these bounds the ball of radius `1/32` and its complement are separated:
the constant for the ball does not depend on the power `m` in the weight for the complement.  This
is why the constant `C` in `deriv_le_avg` does not depend on the bounds `B` of the potential, nor on
the power `n` in the error: everything that depends on `B` or `n` is multiplied by `kⁿ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex FourierTransform
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Laplacian
  LineDeriv

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace B2

/-! ## 1. The kernel of `χ(kD)` -/

theorem Sm_eq {k : ℝ} (hk : k ≠ 0) (χ w : 𝓢(Pos d, ℂ)) (y : Pos d) :
    Sm k χ w y = ∫ x, w x * 𝓕 (ptS k χ) (x - y) := by
  have h1 : Sm k χ w y = ∫ ζ, 𝓕 w ζ * Op.Point.ptH k (-y) χ ζ := by
    rw [Sm, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    beta_reduce
    rw [cutF_apply hk, Op.Point.ptH_apply hk]
    have h2 : (Real.fourierChar (inner ℝ ζ y) : ℂ) = Op.Point.chr (-y) ζ := by
      rw [← Op.Point.fourierChar_eq_chr, inner_neg_left, neg_neg, real_inner_comm]
    rw [Circle.smul_def, h2, smul_eq_mul]
    ring
  rw [h1, SchwartzMap.integral_fourier_mul_eq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [fourier_eq, fourier_eq]
  congr 1
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  beta_reduce
  rw [Op.Point.ptH_apply hk, Op.Point.ptS_apply hk, ← mul_assoc, ← Op.Point.chr_add, sub_eq_add_neg]

/-- `(2πk)^d` times the kernel is `χ^((x-y)/(2πk))`. -/
theorem fourier_ptS {k : ℝ} (hk : 0 < k) (χ : 𝓢(Pos d, ℂ)) (v : Pos d) :
    ‖𝓕 (ptS k χ) v‖ = ((2 * Real.pi * k) ^ d)⁻¹ * ‖𝓕 χ ((2 * Real.pi * k)⁻¹ • v)‖ := by
  have hs : 0 < 2 * Real.pi * k := by positivity
  have h1 : 𝓕 (ptS k χ) v = ∫ ζ : Pos d,
      (fun p => Op.Point.chr ((2 * Real.pi * k)⁻¹ • v) p * χ p) ((2 * Real.pi * k) • ζ) := by
    rw [fourier_eq]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    beta_reduce
    rw [Op.Point.ptS_apply hk.ne', Op.Point.chr, Op.Point.chr, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc _ (2 * Real.pi * k), inv_mul_cancel₀ hs.ne', one_mul]
  have h2 := Measure.integral_comp_smul_of_nonneg volume
    (fun p : Pos d => Op.Point.chr ((2 * Real.pi * k)⁻¹ • v) p * χ p)
    (2 * Real.pi * k) (hR := hs.le)
  rw [h1, h2, finrank_euclideanSpace, Fintype.card_fin, norm_smul, fourier_eq,
    Real.norm_of_nonneg (by positivity)]

/-- The kernel is concentrated near the diagonal at the scale `k`. -/
theorem kernel_le (χ : 𝓢(Pos d, ℂ)) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (v : Pos d), 0 < k →
    ‖𝓕 (ptS k χ) v‖ ≤ C * ((k ^ d)⁻¹ * ((1 + ‖v‖ / k) ^ m)⁻¹) := by
  have hpi := Real.pi_gt_three
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, (1 + ‖v‖) ^ m * ‖𝓕 χ v‖ ≤ C := by
    refine ⟨2 ^ m * (Finset.Iic (m, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 χ),
      by positivity, fun v => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0)) (k := m) (n := 0)
      le_rfl le_rfl (𝓕 χ) v
    rwa [norm_iteratedFDeriv_zero] at this
  refine ⟨C * (2 * Real.pi) ^ m, by positivity, fun k v hk => ?_⟩
  have h1 := hC ((2 * Real.pi * k)⁻¹ • v)
  rw [fourier_ptS hk]
  set F := ‖𝓕 χ ((2 * Real.pi * k)⁻¹ • v)‖
  have h2 : ((2 * Real.pi * k) ^ d)⁻¹ ≤ (k ^ d)⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hk.le ?_ d)
    exact le_mul_of_one_le_left hk.le (by linarith)
  have h3 : 1 + ‖v‖ / k ≤ 2 * Real.pi * (1 + ‖(2 * Real.pi * k)⁻¹ • v‖) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    have : 2 * Real.pi * (1 + (2 * Real.pi * k)⁻¹ * ‖v‖) = 2 * Real.pi + ‖v‖ / k := by field_simp
    rw [this]
    linarith
  have h4 : F ≤ C * (2 * Real.pi) ^ m * ((1 + ‖v‖ / k) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc F * (1 + ‖v‖ / k) ^ m
        ≤ F * (2 * Real.pi * (1 + ‖(2 * Real.pi * k)⁻¹ • v‖)) ^ m := by gcongr
      _ = (2 * Real.pi) ^ m * ((1 + ‖(2 * Real.pi * k)⁻¹ • v‖) ^ m * F) := by
          rw [mul_pow (2 * Real.pi)]; ring
      _ ≤ (2 * Real.pi) ^ m * C := by gcongr
      _ = _ := mul_comm _ _
  calc ((2 * Real.pi * k) ^ d)⁻¹ * F
      ≤ (k ^ d)⁻¹ * (C * (2 * Real.pi) ^ m * ((1 + ‖v‖ / k) ^ m)⁻¹) := by gcongr
    _ = _ := by ring

/-! ## 2. Averages -/

/-- `k^{-d} ∫_S (1+|x-y|/k)^{-m} f(x) dx`. -/
def avg (S : Set (Pos d)) (m : ℕ) (k : ℝ) (y : Pos d) (f : Pos d → ℝ) : ℝ :=
  (k ^ d)⁻¹ * ∫ x in S, ((1 + ‖x - y‖ / k) ^ m)⁻¹ * f x

theorem continuous_weight (m : ℕ) {k : ℝ} (hk : 0 < k) (y : Pos d) :
    Continuous fun x : Pos d => ((1 + ‖x - y‖ / k) ^ m)⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun x => by positivity

theorem weight_le_one (m : ℕ) {k : ℝ} (hk : 0 < k) (x y : Pos d) :
    ((1 + ‖x - y‖ / k) ^ m)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

theorem integrable_weight (m : ℕ) {k : ℝ} (hk : 0 < k) (y : Pos d) (w : 𝓢(Pos d, ℂ)) :
    Integrable fun x => ((1 + ‖x - y‖ / k) ^ m)⁻¹ * ‖w x‖ := by
  refine w.integrable.norm.mono
    ((continuous_weight m hk y).mul w.continuous.norm).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one m hk x y)

theorem Sm_le (χ : 𝓢(Pos d, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (k : ℝ) (w : 𝓢(Pos d, ℂ)) (y : Pos d), 0 < k → ‖Sm k χ w y‖ ≤
      C * avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖w x‖) +
        C' * avg (Metric.ball y (1 / 32))ᶜ m k y (fun x => ‖w x‖) := by
  obtain ⟨C, hC, h⟩ := kernel_le χ (d + 1)
  refine ⟨C, hC, fun m => ?_⟩
  obtain ⟨C', hC', h'⟩ := kernel_le χ m
  refine ⟨C', hC', fun k w y hk => ?_⟩
  have hcont : Continuous fun x => w x * 𝓕 (ptS k χ) (x - y) :=
    w.continuous.mul ((𝓕 (ptS k χ)).continuous.comp (continuous_id.sub continuous_const))
  have key : ∀ {c : ℝ} {j : ℕ}, (∀ v : Pos d,
      ‖𝓕 (ptS k χ) v‖ ≤ c * ((k ^ d)⁻¹ * ((1 + ‖v‖ / k) ^ j)⁻¹)) → ∀ x,
      ‖w x * 𝓕 (ptS k χ) (x - y)‖ ≤ c * (k ^ d)⁻¹ * (((1 + ‖x - y‖ / k) ^ j)⁻¹ * ‖w x‖) := by
    intro c j hc x
    rw [norm_mul]
    calc ‖w x‖ * ‖𝓕 (ptS k χ) (x - y)‖
        ≤ ‖w x‖ * (c * ((k ^ d)⁻¹ * ((1 + ‖x - y‖ / k) ^ j)⁻¹)) := by gcongr; exact hc _
      _ = _ := by ring
  have hi : Integrable fun x => w x * 𝓕 (ptS k χ) (x - y) :=
    ((integrable_weight m hk y w).const_mul (C' * (k ^ d)⁻¹)).mono' hcont.aestronglyMeasurable
      (.of_forall (key fun v => h' k v hk))
  have hb : ∀ {c : ℝ} {j : ℕ} (S : Set (Pos d)), (∀ v : Pos d,
      ‖𝓕 (ptS k χ) v‖ ≤ c * ((k ^ d)⁻¹ * ((1 + ‖v‖ / k) ^ j)⁻¹)) →
      ‖∫ x in S, w x * 𝓕 (ptS k χ) (x - y)‖ ≤ c * avg S j k y (fun x => ‖w x‖) := by
    intro c j S hc
    refine (norm_integral_le_of_norm_le
      ((integrable_weight j hk y w).const_mul (c * (k ^ d)⁻¹)).integrableOn
      (.of_forall (key hc))).trans (le_of_eq ?_)
    rw [integral_const_mul, avg, mul_assoc]
  rw [Sm_eq hk.ne', ← integral_add_compl (measurableSet_ball (x := y) (ε := 1 / 32)) hi]
  exact (norm_add_le _ _).trans
    (add_le_add (hb _ fun v => h k v hk) (hb _ fun v => h' k v hk))

/-! ## 3. Derivatives -/

theorem lineDeriv_Sm {k : ℝ} (hk : k ≠ 0) (χ w : 𝓢(Pos d, ℂ)) (a : Fin d) :
    ∂_{eb a} (Sm k χ w) = (I / k) • Sm k (mulp a χ) w := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hT : (fun ζ : Pos d => inner ℝ ζ (eb a)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (eb a)).hasTemperateGrowth
  rw [Sm, SchwartzMap.lineDerivOp_fourierInv_eq, Sm, ← FourierTransform.fourierInv_smul]
  congr 1
  ext ζ
  rw [_root_.smul_apply, _root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hT, cutF_apply hk,
    cutF_apply hk, Op.Point.mulp_apply, Op.inner_eb, PiLp.smul_apply]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  field_simp

theorem norm_iteratedFDeriv_succ_le (f : 𝓢(Pos d, ℂ)) (p : ℕ) (y : Pos d) :
    ‖iteratedFDeriv ℝ (p + 1) f y‖ ≤
      ∑ a : Fin d, ‖iteratedFDeriv ℝ p (∂_{eb a} f : 𝓢(Pos d, ℂ)) y‖ := by
  set L : Fin d → ℂ →L[ℝ] (Pos d →L[ℝ] ℂ) := fun a =>
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Pos d) ℂ (EuclideanSpace.proj a) with hL
  have hL1 : ∀ a, ‖L a‖ ≤ 1 := fun a => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    have h1 : L a c = (EuclideanSpace.proj a : Pos d →L[ℝ] ℝ).smulRight c := rfl
    rw [h1, ContinuousLinearMap.norm_smulRight_apply]
    gcongr
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact PiLp.norm_apply_le x a
  have h2 : fderiv ℝ f = fun x => ∑ a, (L a ∘ (∂_{eb a} f : 𝓢(Pos d, ℂ))) x := by
    funext x
    ext v
    have h3 : v = ∑ a, v a • eb a := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm
    conv_lhs => rw [h3]
    simp only [map_sum, map_smul, _root_.sum_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ c, L a c = (EuclideanSpace.proj a : Pos d →L[ℝ] ℝ).smulRight c := fun c => rfl
    rw [h1, ContinuousLinearMap.smulRight_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  have hs : ∀ a, ContDiff ℝ p (L a ∘ (∂_{eb a} f : 𝓢(Pos d, ℂ))) := fun a =>
    (L a).contDiff.comp ((∂_{eb a} f : 𝓢(Pos d, ℂ)).smooth p)
  rw [← norm_iteratedFDeriv_fderiv, h2, iteratedFDeriv_fun_sum_apply fun a _ => (hs a).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine ((L a).norm_iteratedFDeriv_comp_left
    ((∂_{eb a} f : 𝓢(Pos d, ℂ)).smooth p).contDiffAt le_rfl).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (hL1 a)

/-- **`k^p D^p χ(kD)w(y)` is bounded by averages of `|w|` around `y` at the scale `k`.** -/
theorem deriv_Sm_le (p : ℕ) : ∀ χ : 𝓢(Pos d, ℂ), ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (k : ℝ) (w : 𝓢(Pos d, ℂ)) (y : Pos d), 0 < k →
      k ^ p * ‖iteratedFDeriv ℝ p (Sm k χ w) y‖ ≤
        C * avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖w x‖) +
          C' * avg (Metric.ball y (1 / 32))ᶜ m k y (fun x => ‖w x‖) := by
  induction p with
  | zero =>
    intro χ
    obtain ⟨C, hC, h⟩ := Sm_le χ
    refine ⟨C, hC, fun m => ?_⟩
    obtain ⟨C', hC', h'⟩ := h m
    refine ⟨C', hC', fun k w y hk => ?_⟩
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact h' k w y hk
  | succ p ih =>
    intro χ
    choose C hC h using fun a : Fin d => ih (mulp a χ)
    refine ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC a, fun m => ?_⟩
    choose C' hC' h' using fun a : Fin d => h a m
    refine ⟨∑ a, C' a, Finset.sum_nonneg fun a _ => hC' a, fun k w y hk => ?_⟩
    have h1 : ∀ a : Fin d, k ^ (p + 1) *
        ‖iteratedFDeriv ℝ p (∂_{eb a} (Sm k χ w) : 𝓢(Pos d, ℂ)) y‖ =
        k ^ p * ‖iteratedFDeriv ℝ p (Sm k (mulp a χ) w) y‖ := by
      intro a
      have h2 : ((∂_{eb a} (Sm k χ w) : 𝓢(Pos d, ℂ)) : Pos d → ℂ) =
          (I / k : ℂ) • (Sm k (mulp a χ) w : Pos d → ℂ) := by
        rw [lineDeriv_Sm hk.ne']; rfl
      rw [h2, iteratedFDeriv_const_smul_apply ((Sm k (mulp a χ) w).smooth p).contDiffAt, norm_smul,
        norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hk.le, pow_succ]
      field_simp
    calc k ^ (p + 1) * ‖iteratedFDeriv ℝ (p + 1) (Sm k χ w) y‖
        ≤ k ^ (p + 1) * ∑ a, ‖iteratedFDeriv ℝ p (∂_{eb a} (Sm k χ w) : 𝓢(Pos d, ℂ)) y‖ := by
          gcongr
          exact norm_iteratedFDeriv_succ_le _ p y
      _ = ∑ a, k ^ p * ‖iteratedFDeriv ℝ p (Sm k (mulp a χ) w) y‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => h1 a
      _ ≤ ∑ a, (C a * avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖w x‖) +
            C' a * avg (Metric.ball y (1 / 32))ᶜ m k y (fun x => ‖w x‖)) :=
          Finset.sum_le_sum fun a _ => h' a k w y hk
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-! ## 4. The two averages for `w = cb(·-z)φ` -/

/-- The inequality of Cauchy and Schwarz with a weight. -/
theorem sq_integral_le {μ : Measure (Pos d)} {w f : Pos d → ℝ} {J : ℝ} (hJ : 0 < J)
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (h1 : Integrable (fun x => w x * f x) μ)
    (h2 : Integrable (fun x => w x * f x ^ 2) μ) (hwJ : ∫ x, w x ∂μ ≤ J) :
    (∫ x, w x * f x ∂μ) ^ 2 ≤ J * ∫ x, w x * f x ^ 2 ∂μ := by
  set P := ∫ x, w x * f x ∂μ with hP
  set t := P / J with ht
  have h0 : 0 ≤ ∫ x, w x * (f x - t) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hw x) (sq_nonneg _)
  have he : ∀ x, w x * (f x - t) ^ 2 = w x * f x ^ 2 - 2 * t * (w x * f x) + t ^ 2 * w x :=
    fun x => by ring
  have i1 : Integrable (fun x => 2 * t * (w x * f x)) μ := h1.const_mul _
  simp only [he] at h0
  have i2 : Integrable (fun x => w x * f x ^ 2 - 2 * t * (w x * f x)) μ := h2.sub i1
  rw [integral_add i2 (hwi.const_mul _), integral_sub h2 i1, integral_const_mul,
    integral_const_mul] at h0
  have h3 : t ^ 2 * ∫ x, w x ∂μ ≤ t ^ 2 * J := by gcongr
  have h4 : t * J = P := by rw [ht]; field_simp
  have h7 : t ^ 2 * J = t * P := by rw [sq, mul_assoc, h4]
  rw [← hP] at h0
  have h5 : 0 ≤ (∫ x, w x * f x ^ 2 ∂μ) - t * P := by linarith
  have h6 : P ^ 2 = J * (t * P) := by rw [← h4]; ring
  rw [h6]
  gcongr
  linarith

theorem integral_weight {k : ℝ} (hk : 0 < k) (y : Pos d) :
    Integrable (fun x : Pos d => ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹) ∧
      ∫ x : Pos d, ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ = k ^ d * I1 d := by
  have e : (fun x : Pos d => ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹) =
      fun x => (fun q : Pos d => (fun ζ : Pos d => ((1 + ‖ζ‖) ^ (d + 1))⁻¹) (k⁻¹ • q)) (x - y) := by
    funext x
    beta_reduce
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_eq_div]
  rw [e]
  refine ⟨((integrable_I1 d).comp_smul (inv_ne_zero hk.ne')).comp_sub_right y, ?_⟩
  have h1 := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun ζ : Pos d => ((1 + ‖ζ‖) ^ (d + 1))⁻¹) hk.le
  rw [integral_sub_right_eq_self (fun q : Pos d =>
    (fun ζ : Pos d => ((1 + ‖ζ‖) ^ (d + 1))⁻¹) (k⁻¹ • q)) y, h1, finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul, I1]

theorem norm_wS_le {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (z x : Pos d) :
    ‖wS z φ x‖ ≤ ‖φ x‖ := by
  rw [wS_apply hφ, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cbC_le z x)

/-- The average over the ball: Cauchy and Schwarz. -/
theorem avg_near_le {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (z y : Pos d) {k : ℝ} (hk : 0 < k) :
    avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖wS z φ x‖) ^ 2 ≤
      (I1 d + 1) * avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖φ x‖ ^ 2) := by
  have hI := I1_nonneg d
  have hkd : 0 < k ^ d := by positivity
  have hw := integral_weight hk y
  have hc := continuous_weight (d + 1) hk y
  have hci : ∀ {f : Pos d → ℝ}, Continuous f →
      Integrable f (volume.restrict (Metric.ball y (1 / 32))) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall y (1 / 32))).mono_set
      Metric.ball_subset_closedBall
  have h1 := sq_integral_le (μ := volume.restrict (Metric.ball y (1 / 32)))
    (w := fun x => ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹) (f := fun x => ‖φ x‖) (J := k ^ d * (I1 d + 1))
    (by positivity) (fun x => by positivity) (hci hc) (hci (hc.mul hφ.continuous.norm))
    (hci (hc.mul (hφ.continuous.norm.pow 2)))
    ((setIntegral_le_integral hw.1 (.of_forall fun x => by positivity)).trans
      (by rw [hw.2]; gcongr; linarith))
  have h2 : ∫ x in Metric.ball y (1 / 32), ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ * ‖wS z φ x‖ ≤
      ∫ x in Metric.ball y (1 / 32), ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ * ‖φ x‖ :=
    integral_mono (hci (hc.mul (wS z φ).continuous.norm)) (hci (hc.mul hφ.continuous.norm))
      fun x => mul_le_mul_of_nonneg_left (norm_wS_le hφ z x) (by positivity)
  have h3 : 0 ≤ ∫ x in Metric.ball y (1 / 32), ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ * ‖wS z φ x‖ :=
    integral_nonneg fun x => by positivity
  unfold avg
  rw [mul_pow]
  calc (k ^ d)⁻¹ ^ 2 * (∫ x in Metric.ball y (1 / 32),
        ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ * ‖wS z φ x‖) ^ 2
      ≤ (k ^ d)⁻¹ ^ 2 * (k ^ d * (I1 d + 1) * ∫ x in Metric.ball y (1 / 32),
        ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ * ‖φ x‖ ^ 2) := by
        gcongr
        exact (pow_le_pow_left₀ h3 h2 2).trans h1
    _ = _ := by field_simp

/-- The average over the complement of the ball is `O(k^∞)`. -/
theorem avg_far_le {k ε : ℝ} {z : Pos d} {u : Pos d → ℝ} {φ : Pos d → ℂ} (h : IsSol k ε z u φ)
    (hk : 0 < k) (y : Pos d) (n : ℕ) :
    avg (Metric.ball y (1 / 32))ᶜ (n + d) k y (fun x => ‖wS z φ x‖) ≤
      32 ^ (n + d) * vB d * k ^ n := by
  have hw : ∫ x, ‖wS z φ x‖ ≤ vB d := by
    have h1 : ∫ x, ‖wS z φ x‖ = ∫ x in Metric.ball z 1, ‖wS z φ x‖ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [wS_apply h.smooth, van_cbC z x (by rw [Metric.mem_ball, dist_eq_norm] at hx; linarith)]
      simp
    rw [h1]
    refine le_trans (integral_mono (wS z φ).integrable.norm.integrableOn ?_
      fun x => norm_wS_le h.smooth z x) h.l1
    exact (h.smooth.continuous.norm.continuousOn.integrableOn_compact
      (isCompact_closedBall z 1)).mono_set Metric.ball_subset_closedBall
  have h2 : ∫ x in (Metric.ball y (1 / 32))ᶜ,
      ((1 + ‖x - y‖ / k) ^ (n + d))⁻¹ * ‖wS z φ x‖ ≤ (32 * k) ^ (n + d) * vB d := by
    calc ∫ x in (Metric.ball y (1 / 32))ᶜ, ((1 + ‖x - y‖ / k) ^ (n + d))⁻¹ * ‖wS z φ x‖
        ≤ ∫ x in (Metric.ball y (1 / 32))ᶜ, (32 * k) ^ (n + d) * ‖wS z φ x‖ := by
          refine setIntegral_mono_on (integrable_weight _ hk y _).integrableOn
            ((wS z φ).integrable.norm.const_mul _).integrableOn measurableSet_ball.compl
            fun x hx => ?_
          have h3 : 1 / 32 ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hx
          have h4 : (32 * k)⁻¹ ≤ 1 + ‖x - y‖ / k := by
            have : (32 * k)⁻¹ = 1 / 32 / k := by field_simp
            rw [this]
            have h5 : 1 / 32 / k ≤ ‖x - y‖ / k := by gcongr
            linarith
          have h6 : ((1 + ‖x - y‖ / k) ^ (n + d))⁻¹ ≤ (32 * k) ^ (n + d) := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ (by positivity) h4) _
          gcongr
      _ = (32 * k) ^ (n + d) * ∫ x in (Metric.ball y (1 / 32))ᶜ, ‖wS z φ x‖ :=
          integral_const_mul _ _
      _ ≤ (32 * k) ^ (n + d) * vB d := by
          gcongr
          exact (setIntegral_le_integral (wS z φ).integrable.norm
            (.of_forall fun x => norm_nonneg _)).trans hw
  calc avg (Metric.ball y (1 / 32))ᶜ (n + d) k y (fun x => ‖wS z φ x‖)
      ≤ (k ^ d)⁻¹ * ((32 * k) ^ (n + d) * vB d) := by unfold avg; gcongr
    _ = _ := by rw [mul_pow, pow_add k]; field_simp

end B2

/-- **Derivatives cost a factor `1/k`, with a constant that does not depend on the bounds `B`** of
the derivatives of the potential: for `e_i ≤ 1/2` the square of `k^p D^pφ_i(y)` is at most a
constant times an average of `|φ_i|²` near `y` at the scale `k`, up to `O(k^∞)`. -/
theorem deriv_le_avg (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ q n : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
    LocalAt B K v₀ q ℓ k z u u' e φ → ∀ i, e i ≤ 1 / 2 → ∀ y, ‖y - z‖ ≤ 1 / 16 →
      (k ^ p * ‖iteratedFDeriv ℝ p (φ i) y‖) ^ 2 ≤
        C * ((k ^ d)⁻¹ * ∫ x in Metric.ball y (1 / 32),
          ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ * ‖φ i x‖ ^ 2) +
        A * k ^ n * ((1 + |e i|) ^ (d + 1))⁻¹ := by
  have hI := B2.I1_nonneg d
  have hV := B2.vB_nonneg d
  obtain ⟨C, hC, hS⟩ := B2.deriv_Sm_le (d := d) p χ
  refine ⟨2 * C ^ 2 * (B2.I1 d + 1), by positivity, fun B hF q n => ?_⟩
  obtain ⟨C', hC', hS'⟩ := hS (n + d)
  obtain ⟨A₁, hA₁, h1⟩ := B2.low_deriv (d := d) B K p n
  obtain ⟨A₂, hA₂, h2⟩ := B2.tail_deriv (d := d) B hF.frame.hK hF.frame.hχ.one p n
  set A₃ := C' * (32 ^ (n + d) * B2.vB d) * (2 + 2 * K ^ 2) ^ (d + 1) + A₂ with hA₃
  have hA₃0 : 0 ≤ A₃ := by positivity
  refine ⟨A₁ ^ 2 + 2 * A₃ ^ 2, by positivity, fun ℓ k z u u' e φ hk hk1 hL i hi y hy => ?_⟩
  have hsol := B2.isSol hL i
  have hφ := hL.eig.smooth i
  have hkp : k ^ p ≤ 1 := pow_le_one₀ hk.le hk1
  have he0 := abs_nonneg (e i)
  -- the error term
  set θ := k ^ n * ((1 + |e i|) ^ (d + 1))⁻¹ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hk.le hk1)).trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  have hav : 0 ≤ B2.avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖φ i x‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  change _ ≤ 2 * C ^ 2 * (B2.I1 d + 1) *
    B2.avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖φ i x‖ ^ 2) + _
  rw [mul_assoc (A₁ ^ 2 + 2 * A₃ ^ 2), ← hθ, ← B2.deriv_wS_eq hφ hy p]
  set X := k ^ p * ‖iteratedFDeriv ℝ p (B2.wS z (φ i)) y‖ with hX
  have hX0 : 0 ≤ X := by positivity
  rcases le_total (e i) (-(2 * K ^ 2)) with hlow | hlow
  · have h3 : X ≤ A₁ * θ := (mul_le_of_le_one_left (norm_nonneg _) hkp).trans
      (h1 k (e i) z u' (φ i) hk hk1 hL.pot.cb hL.high hsol hlow y)
    have h4 : X ^ 2 ≤ A₁ ^ 2 * θ := by
      calc X ^ 2 ≤ (A₁ * θ) ^ 2 := by gcongr
        _ = A₁ ^ 2 * θ ^ 2 := by ring
        _ ≤ A₁ ^ 2 * θ := by gcongr
    have h5 : 0 ≤ 2 * A₃ ^ 2 * θ := by positivity
    have h6 : 0 ≤ 2 * C ^ 2 * (B2.I1 d + 1) *
      B2.avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖φ i x‖ ^ 2) := by positivity
    linarith
  · set Q := B2.avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖B2.wS z (φ i) x‖) with hQ
    have hQ0 : 0 ≤ Q := mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
    have h3 := hS' k (B2.wS z (φ i)) y hk
    have h4 := B2.avg_far_le hsol hk y n
    have h5 := h2 k (e i) z u' (φ i) hk hk1 hL.pot.cb hL.high hsol hi y
    have h6 : k ^ n ≤ (2 + 2 * K ^ 2) ^ (d + 1) * θ := by
      have h7 : 1 + |e i| ≤ 2 + 2 * K ^ 2 := by
        have : |e i| ≤ 1 + 2 * K ^ 2 := abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg K]⟩
        linarith
      rw [hθ, mul_left_comm]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
    have h8 : iteratedFDeriv ℝ p (B2.wS z (φ i)) y =
        iteratedFDeriv ℝ p (B2.Sm k χ (B2.wS z (φ i))) y +
          iteratedFDeriv ℝ p (B2.wS z (φ i) - B2.Sm k χ (B2.wS z (φ i)) : 𝓢(Pos d, ℂ)) y := by
      rw [← iteratedFDeriv_add_apply ((B2.Sm k χ (B2.wS z (φ i))).smooth p).contDiffAt
        ((B2.wS z (φ i) - B2.Sm k χ (B2.wS z (φ i)) : 𝓢(Pos d, ℂ)).smooth p).contDiffAt]
      congr 1
      ext x
      simp
    have h9 : X ≤ C * Q + A₃ * θ := by
      calc X ≤ k ^ p * ‖iteratedFDeriv ℝ p (B2.Sm k χ (B2.wS z (φ i))) y‖ + A₂ * θ := by
            rw [hX, h8]
            refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
            rw [mul_add]
            refine add_le_add_right ?_ _
            exact (mul_le_of_le_one_left (norm_nonneg _) hkp).trans h5
        _ ≤ C * Q + C' * (32 ^ (n + d) * B2.vB d * ((2 + 2 * K ^ 2) ^ (d + 1) * θ)) + A₂ * θ := by
            gcongr
            refine h3.trans ?_
            gcongr
            exact h4.trans (by gcongr)
        _ = C * Q + A₃ * θ := by rw [hA₃]; ring
    have h10 : Q ^ 2 ≤ (B2.I1 d + 1) *
        B2.avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖φ i x‖ ^ 2) :=
      B2.avg_near_le hφ z y hk
    have h11 : X ^ 2 ≤ 2 * C ^ 2 * Q ^ 2 + 2 * A₃ ^ 2 * θ := by
      calc X ^ 2 ≤ (C * Q + A₃ * θ) ^ 2 := by gcongr
        _ ≤ 2 * C ^ 2 * Q ^ 2 + 2 * A₃ ^ 2 * θ ^ 2 := by nlinarith [sq_nonneg (C * Q - A₃ * θ)]
        _ ≤ _ := by gcongr
    have h12 : 2 * C ^ 2 * Q ^ 2 ≤ 2 * C ^ 2 * ((B2.I1 d + 1) *
        B2.avg (Metric.ball y (1 / 32)) (d + 1) k y (fun x => ‖φ i x‖ ^ 2)) := by gcongr
    have h13 : 0 ≤ A₁ ^ 2 * θ := by positivity
    linarith

end NextOrder.OneTheorem.Upper
