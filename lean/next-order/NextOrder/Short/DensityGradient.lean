module

public import NextOrder.Short.DensityFormula
public import NextOrder.Stub.O3
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The gradient of the density

Node P22 of `notes/plan/PACKETS.md`, (F1'): the gradient of `(2πh)^d` times the smoothed density is
`|B₁| ∇(U^{d/2}) + O(h^{1/3})`, uniformly in `x` and in the potential.

The proof uses only (F1) and a crude bound: along a line the density has three derivatives, and the
third one is `O(h^{-3})`.  A symmetric difference quotient with the step `δ = h^{5/3}` then gives
the error `h²/δ + δ² h^{-3} = 2 h^{1/3}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Op

variable {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {k : ℝ → ℝ}

namespace Grad

open Point (pt_smul pt_sum mulp_apply)

/-! ### Symmetric difference quotients -/

theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {δ M : ℝ}
    (hM : ∀ t ∈ Icc (-δ) δ, |f' t| ≤ M) {a b : ℝ} (ha : a ∈ Icc (-δ) δ) (hb : b ∈ Icc (-δ) δ) :
    |f b - f a| ≤ M * |b - a| :=
  (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hf t).hasDerivWithinAt) hM ha hb

theorem sym_diff_two {f f₁ f₂ : ℝ → ℝ} (h0 : ∀ t, HasDerivAt f (f₁ t) t)
    (h1 : ∀ t, HasDerivAt f₁ (f₂ t) t) {δ M : ℝ} (hδ : 0 < δ) (hM : ∀ t, |f₂ t| ≤ M) :
    |f δ - f (-δ) - 2 * δ * f₁ 0| ≤ 2 * M * δ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have m0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have m1 : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have m2 : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have h2 : ∀ t ∈ Icc (-δ) δ, |f₁ t - f₁ 0| ≤ M * δ := fun t ht => by
    refine (abs_sub_le_of_deriv h1 (fun s _ => hM s) m0 ht).trans ?_
    gcongr; rw [sub_zero]; exact abs_le.2 ht
  have h3 : ∀ t, HasDerivAt (fun t => f t - t * f₁ 0) (f₁ t - f₁ 0) t := fun t => by
    simpa using (h0 t).fun_sub ((hasDerivAt_id t).mul_const (f₁ 0))
  have h4 := abs_sub_le_of_deriv h3 h2 m2 m1
  rw [abs_of_pos (by linarith : 0 < δ - -δ)] at h4
  calc _ = |f δ - δ * f₁ 0 - (f (-δ) - -δ * f₁ 0)| := by congr 1; ring
    _ ≤ M * δ * (δ - -δ) := h4
    _ = _ := by ring

theorem sym_diff_three {f f₁ f₂ f₃ : ℝ → ℝ} (h0 : ∀ t, HasDerivAt f (f₁ t) t)
    (h1 : ∀ t, HasDerivAt f₁ (f₂ t) t) (h2 : ∀ t, HasDerivAt f₂ (f₃ t) t) {δ M : ℝ} (hδ : 0 < δ)
    (hM : ∀ t, |f₃ t| ≤ M) : |f δ - f (-δ) - 2 * δ * f₁ 0| ≤ 2 * M * δ ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have m0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have m1 : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have m2 : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have h3 : ∀ t ∈ Icc (-δ) δ, |f₂ t - f₂ 0| ≤ M * δ := fun t ht => by
    refine (abs_sub_le_of_deriv h2 (fun s _ => hM s) m0 ht).trans ?_
    gcongr; rw [sub_zero]; exact abs_le.2 ht
  have h4 : ∀ t, HasDerivAt (fun t => f₁ t - t * f₂ 0) (f₂ t - f₂ 0) t := fun t => by
    simpa using (h1 t).fun_sub ((hasDerivAt_id t).mul_const (f₂ 0))
  have h5 : ∀ t ∈ Icc (-δ) δ, |f₁ t - f₁ 0 - t * f₂ 0| ≤ M * δ * δ := fun t ht => by
    have h6 := abs_sub_le_of_deriv h4 h3 m0 ht
    calc _ = |f₁ t - t * f₂ 0 - (f₁ 0 - 0 * f₂ 0)| := by congr 1; ring
      _ ≤ M * δ * |t - 0| := h6
      _ ≤ _ := by gcongr; rw [sub_zero]; exact abs_le.2 ht
  have h7 : ∀ t, HasDerivAt (fun t => f t - t * f₁ 0 - t ^ 2 / 2 * f₂ 0)
      (f₁ t - f₁ 0 - t * f₂ 0) t := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * f₂ 0) (t * f₂ 0) t := by
      refine (((hasDerivAt_pow 2 t).div_const 2).mul_const (f₂ 0)).congr_deriv ?_
      norm_num
    simpa using ((h0 t).fun_sub ((hasDerivAt_id t).mul_const (f₁ 0))).fun_sub e1
  have h8 := abs_sub_le_of_deriv h7 h5 m2 m1
  rw [abs_of_pos (by linarith : 0 < δ - -δ)] at h8
  calc _ = |f δ - δ * f₁ 0 - δ ^ 2 / 2 * f₂ 0 - (f (-δ) - -δ * f₁ 0 - (-δ) ^ 2 / 2 * f₂ 0)| := by
        congr 1; ring
    _ ≤ M * δ * δ * (δ - -δ) := h8
    _ = _ := by ring

/-! ### Point vectors along a line -/

/-- Multiplication by `e·p`. -/
def dirp (e : Pos d) (f : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) := ∑ j, (e j : ℂ) • mulp j f

theorem dirp_apply (e : Pos d) (f : 𝓢(Pos d, ℂ)) (p : Pos d) :
    dirp e f p = (⟪e, p⟫_ℝ : ℂ) * f p := by
  rw [dirp, sum_apply]
  simp only [smul_apply, mulp_apply, smul_eq_mul, ← mul_assoc]
  rw [← Finset.sum_mul, PiLp.inner_apply]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- `χ_n(p) = (e·p)^n χ(p)`. -/
def chn (χ : 𝓢(Pos d, ℂ)) (e : Pos d) : ℕ → 𝓢(Pos d, ℂ)
  | 0 => χ
  | n + 1 => dirp e (chn χ e n)

theorem chn_apply (χ : 𝓢(Pos d, ℂ)) (e : Pos d) (n : ℕ) (p : Pos d) :
    chn χ e n p = (⟪e, p⟫_ℝ : ℂ) ^ n * χ p := by
  induction n with
  | zero => simp [chn]
  | succ n ih => rw [chn, dirp_apply, ih, pow_succ']; ring

/-- The norms of the point vectors for `χ_n`, uniformly for unit vectors `e`. -/
theorem norm_pt_chn_le (χ : 𝓢(Pos d, ℂ)) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ e : Pos d, ‖e‖ = 1 →
    ∀ h, 0 < h → ∀ x : Pos d, ‖pt h x (chn χ e n)‖ ≤ C * h ^ (-(d / 2 : ℝ)) := by
  have hi : Integrable fun p : Pos d => (‖p‖ ^ n * ‖χ p‖) ^ 2 := by
    obtain ⟨C, -, hC⟩ := χ.decay n 0
    refine ((χ.integrable_pow_mul volume n).bdd_mul (c := C)
      (f := fun p : Pos d => ‖p‖ ^ n * ‖χ p‖) ?_ (.of_forall fun p => ?_)).congr
        (.of_forall fun p => (sq _).symm)
    · exact ((continuous_norm.pow n).mul χ.continuous.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; simpa using hC p
  refine ⟨√((∫ p : Pos d, (‖p‖ ^ n * ‖χ p‖) ^ 2) / (2 * Real.pi) ^ d), Real.sqrt_nonneg _,
    fun e he h hh x => ?_⟩
  rw [Split.norm_pt_eq hh]
  gcongr √(?_ / _) * _
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) hi (.of_forall fun p => ?_)
  dsimp only
  rw [chn_apply, norm_mul, norm_pow, Complex.norm_real]
  gcongr
  exact (norm_inner_le_norm e p).trans (by rw [he, one_mul])

theorem hasDerivAt_pt_line {h : ℝ} (hh : 0 < h) (x e : Pos d) (f : 𝓢(Pos d, ℂ)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => pt h (x + t • e) f) (-(I / h) • pt h (x + t • e) (dirp e f)) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  refine ((hasFDerivAt_pt hh (x + t • e) f).comp_hasDerivAt t h1).congr_deriv ?_
  rw [sum_apply, dirp, pt_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pt_smul, ContinuousLinearMap.smulRight_apply, smul_comm]
  rfl

section Line
variable (T : L2 d →L[ℂ] L2 d) (h : ℝ) (x e : Pos d) (χ : 𝓢(Pos d, ℂ))

/-- The matrix elements `⟨χ_i(hD)δ_y, T χ_j(hD)δ_y⟩`, `y = x + te`. -/
def gij (i j : ℕ) (t : ℝ) : ℂ :=
  ⟪pt h (x + t • e) (chn χ e i), T (pt h (x + t • e) (chn χ e j))⟫_ℂ

variable {T h x e χ}

theorem hasDerivAt_gij (hh : 0 < h) (i j : ℕ) (t : ℝ) : HasDerivAt (gij T h x e χ i j)
    (-(I / h) * (gij T h x e χ i (j + 1) t - gij T h x e χ (i + 1) j t)) t := by
  have h1 := hasDerivAt_pt_line hh x e (chn χ e i) t
  have h2 := (T.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (hasDerivAt_pt_line hh x e (chn χ e j) t)
  refine (h1.inner ℂ h2).congr_deriv ?_
  change ⟪_, T (-(I / h) • _)⟫_ℂ + ⟪_, T _⟫_ℂ = _
  rw [map_smul, inner_smul_right, inner_smul_left]
  have : conj (-(I / h)) = I / (h : ℂ) := by simp [neg_div]
  rw [this, gij, gij, chn, chn]
  ring

theorem norm_gij_le {A η : ℝ} {C : ℕ → ℝ} (hA : ‖T‖ ≤ A)
    (hC : ∀ n y, ‖pt h y (chn χ e n)‖ ≤ C n * η) (i j : ℕ) (t : ℝ) :
    ‖gij T h x e χ i j t‖ ≤ A * (C i * C j) * (η * η) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hi := hC i (x + t • e)
  have hj := hC j (x + t • e)
  calc _ ≤ ‖pt h (x + t • e) (chn χ e i)‖ * (A * ‖pt h (x + t • e) (chn χ e j)‖) :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact T.le_of_opNorm_le hA _)
    _ ≤ (C i * η) * (A * (C j * η)) := by
        have := (norm_nonneg _).trans hi
        gcongr
    _ = _ := by ring

end Line

theorem re_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (c : ℝ) :
    HasDerivAt (fun t => c * (f t).re) (c * f'.re) t :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf).const_mul c

/-- The third derivative along a line. -/
theorem exists_line {A : ℝ} (χ : 𝓢(Pos d, ℂ)) (hA : 0 ≤ A) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ T : L2 d →L[ℂ] L2 d, ‖T‖ ≤ A → ∀ h, 0 < h → ∀ x e : Pos d, ‖e‖ = 1 →
      ∃ f₁ f₂ f₃ : ℝ → ℝ, (∀ t, HasDerivAt (fun t : ℝ => (2 * Real.pi * h) ^ d *
          (⟪pt h (x + t • e) χ, T (pt h (x + t • e) χ)⟫_ℂ).re) (f₁ t) t) ∧
        (∀ t, HasDerivAt f₁ (f₂ t) t) ∧ (∀ t, HasDerivAt f₂ (f₃ t) t) ∧
        ∀ t, |f₃ t| ≤ M * (h ^ 3)⁻¹ := by
  choose C hC0 hC using norm_pt_chn_le χ
  refine ⟨(2 * Real.pi) ^ d * (A * (C 0 * C 3) + 3 * (A * (C 1 * C 2)) + 3 * (A * (C 2 * C 1)) +
    A * (C 3 * C 0)), by have := hC0 0; have := hC0 1; have := hC0 2; have := hC0 3; positivity,
    fun T hT h hh x e he => ?_⟩
  have hg := fun i j t => hasDerivAt_gij (T := T) (x := x) (e := e) (χ := χ) hh i j t
  set κ : ℂ := -(I / h) with hκ
  set g := gij T h x e χ
  have hκn : ‖κ‖ = h⁻¹ := by
    rw [hκ, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hh.le,
      one_div]
  refine ⟨fun t => (2 * Real.pi * h) ^ d * (κ * (g 0 1 t - g 1 0 t)).re,
    fun t => (2 * Real.pi * h) ^ d * (κ ^ 2 * (g 0 2 t - 2 * g 1 1 t + g 2 0 t)).re,
    fun t => (2 * Real.pi * h) ^ d *
      (κ ^ 3 * (g 0 3 t - 3 * g 1 2 t + 3 * g 2 1 t - g 3 0 t)).re,
    fun t => re_hasDerivAt (hg 0 0 t) _, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine re_hasDerivAt ((((hg 0 1 t).sub (hg 1 0 t)).const_mul κ).congr_deriv ?_) _
    ring
  · refine re_hasDerivAt (((((hg 0 2 t).sub ((hg 1 1 t).const_mul 2)).add
      (hg 2 0 t)).const_mul (κ ^ 2)).congr_deriv ?_) _
    ring
  · set η := h ^ (-(d / 2 : ℝ))
    have hb := fun i j => norm_gij_le (x := x) hT (fun n y => hC n e he h hh y) i j t
    have h1 : ‖g 0 3 t - 3 * g 1 2 t + 3 * g 2 1 t - g 3 0 t‖ ≤
        (A * (C 0 * C 3) + 3 * (A * (C 1 * C 2)) + 3 * (A * (C 2 * C 1)) +
          A * (C 3 * C 0)) * (η * η) := by
      have e3 : ∀ z : ℂ, ‖3 * z‖ = 3 * ‖z‖ := fun z => by simp
      calc _ ≤ ‖g 0 3 t‖ + 3 * ‖g 1 2 t‖ + 3 * ‖g 2 1 t‖ + ‖g 3 0 t‖ := by
            rw [← e3, ← e3]
            exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
              (add_le_add_left (norm_sub_le _ _) _)) _)
        _ ≤ A * (C 0 * C 3) * (η * η) + 3 * (A * (C 1 * C 2) * (η * η)) +
            3 * (A * (C 2 * C 1) * (η * η)) + A * (C 3 * C 0) * (η * η) := by
            gcongr
            exacts [hb 0 3, hb 1 2, hb 2 1, hb 3 0]
        _ = _ := by ring
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (2 * Real.pi * h) ^ d * (h⁻¹ ^ 3 * ((A * (C 0 * C 3) + 3 * (A * (C 1 * C 2)) +
          3 * (A * (C 2 * C 1)) + A * (C 3 * C 0)) * (η * η))) := by
          gcongr
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_pow, hκn]
          gcongr
      _ = _ := by rw [← Split.gamma_mul (d := d) hh, inv_pow]; ring

/-! ### The main term along a line -/

theorem exists_rpow_bound (v₀ R r : ℝ) (hv : 0 < v₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Icc v₀ R, |w ^ r| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := v₀) (b := R)).exists_bound_of_continuousOn
    (f := fun w : ℝ => w ^ r) (continuousOn_id.rpow_const fun w hw => .inl (hv.trans_le hw.1).ne')
  exact ⟨|C|, abs_nonneg _, fun w hw => (hC w hw).trans (le_abs_self _)⟩

theorem hasDerivAt_line {F : Pos d → ℝ} (hF : Differentiable ℝ F) (x e : Pos d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (x + t • e)) (fderiv ℝ F (x + t • e) e) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact (hF _).hasFDerivAt.comp_hasDerivAt t h1

/-- Two derivatives of `U^r` along a line. -/
theorem exists_line_rpow (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (K r : ℝ) {v₀ : ℝ} (hv : 0 < v₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U : Pos d → ℝ, IsPot B K v₀ U → ∀ x e : Pos d, ‖e‖ = 1 →
      ∃ f₁ f₂ : ℝ → ℝ, (∀ t, HasDerivAt (fun t : ℝ => U (x + t • e) ^ r) (f₁ t) t) ∧
        (∀ t, HasDerivAt f₁ (f₂ t) t) ∧ ∀ t, |f₂ t| ≤ M := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_rpow_bound v₀ (K ^ 2 - 1) (r - 1) hv
  obtain ⟨C₂, hC₂, h2⟩ := exists_rpow_bound v₀ (K ^ 2 - 1) (r - 1 - 1) hv
  have hB1 := hB 1
  have hB2 := hB 2
  refine ⟨(d * B 2) * (|r| * C₁) + B 1 * (|r| * (B 1 * |r - 1| * C₂)), by positivity,
    fun U hU x e he => ?_⟩
  have hU0 : ∀ y, U y ≠ 0 := fun y => (hv.trans_le (hU.lower y)).ne'
  have hUm : ∀ y, U y ∈ Icc v₀ (K ^ 2 - 1) := fun y => ⟨hU.lower y, hU.upper y⟩
  have hd1 := hasDerivAt_line hU.cb.differentiable x e
  let D₂ : ℝ → ℝ := fun t => ∑ j, fderiv ℝ (pd j U) (x + t • e) e * e j
  have hd2 : ∀ t, HasDerivAt (fun t : ℝ => fderiv ℝ U (x + t • e) e) (D₂ t) t := fun t => by
    simp only [fderiv_eq_sum U]
    exact HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_line (hU.cb.pd_one j).differentiable x e t).mul_const (e j)
  have hb1 : ∀ y, |fderiv ℝ U y e| ≤ B 1 := fun y => by
    have := (fderiv ℝ U y).le_of_opNorm_le (hU.cb.norm_fderiv_le y) e
    rwa [he, mul_one] at this
  have hb2 : ∀ t, |D₂ t| ≤ d * B 2 := fun t => by
    calc |D₂ t| ≤ ∑ _j : Fin d, B 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have a1 := (fderiv ℝ (pd j U) (x + t • e)).le_of_opNorm_le
            ((hU.cb.pd_one j).norm_fderiv_le _) e
          have a2 := abs_coord_le e j
          rw [he] at a1 a2
          rw [mul_one, Real.norm_eq_abs] at a1
          rw [abs_mul]
          exact (mul_le_mul a1 a2 (abs_nonneg _) hB2).trans_eq (mul_one _)
      _ = d * B 2 := by simp
  refine ⟨fun t => fderiv ℝ U (x + t • e) e * (r * U (x + t • e) ^ (r - 1)),
    fun t => D₂ t * (r * U (x + t • e) ^ (r - 1)) + fderiv ℝ U (x + t • e) e *
      (r * (fderiv ℝ U (x + t • e) e * (r - 1) * U (x + t • e) ^ (r - 1 - 1))),
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact ((hd1 t).rpow_const (.inl (hU0 _))).congr_deriv (by ring)
  · exact (hd2 t).mul (((hd1 t).rpow_const (.inl (hU0 _))).const_mul r)
  · refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    gcongr
    exacts [hb2 t, h1 _ (hUm _), hb1 _, hb1 _, h2 _ (hUm _)]

theorem norm_fcal_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) (A : E →L[ℂ] E) : ‖fcal f A‖ ≤ C :=
  norm_cfc_le hC fun x _ => hf x

end Grad

open Grad in
/-- **P22, (F1').**  The gradient of the density. -/
theorem density_gradient (hF : IsFrame B K v₀ t₀ m χ k) (hd : 1 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      DifferentiableAt ℝ (rhoSm k m χ U h) x ∧
      ‖fderiv ℝ (fun x => rhoSm k m χ U h x - volB d * U x ^ (d / 2 : ℝ)) x‖ ≤
        A * h ^ (1 / 3 : ℝ) := by
  obtain ⟨A₀, hA₀, h0⟩ := density_formula hF hd
  obtain ⟨G, hG, hg⟩ := gSm_bdd hF.hk
  obtain ⟨M₃, hM₃, h3⟩ := exists_line χ hG
  obtain ⟨M₂, hM₂, h2⟩ := exists_line_rpow (d := d) B (hF.hm.cb.nonneg zero_le_one) K (d / 2 : ℝ)
    hF.hv
  refine ⟨M₃ + A₀ + |volB d| * M₂, by positivity, fun U hU h hh hh1 x => ?_⟩
  set T := fcal (gSm k) (hamh h m U)
  have hT : ‖T‖ ≤ G := norm_fcal_le hG hg _
  have hrho : rhoSm k m χ U h = fun x => (2 * Real.pi * h) ^ d *
      (⟪pt h x χ, T (pt h x χ)⟫_ℂ).re := rfl
  have hdiff : Differentiable ℝ (rhoSm k m χ U h) := fun y => by
    have e1 := (hasFDerivAt_pt hh y χ).differentiableAt
    have e2 : DifferentiableAt ℝ (fun x => T (pt h x χ)) y :=
      (T.hasFDerivAt.restrictScalars ℝ).differentiableAt.comp y e1
    rw [hrho]
    exact (Complex.reCLM.differentiableAt.comp y (e1.inner ℂ e2)).const_mul _
  have hUr : Differentiable ℝ fun x => U x ^ (d / 2 : ℝ) := fun y =>
    (hU.cb.differentiable y).rpow_const (.inl (hF.hv.trans_le (hU.lower y)).ne')
  refine ⟨hdiff x, ?_⟩
  set Φ : Pos d → ℝ := fun x => rhoSm k m χ U h x - volB d * U x ^ (d / 2 : ℝ)
  have hΦ : Differentiable ℝ Φ := hdiff.sub (hUr.const_mul _)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
  obtain ⟨f₁, f₂, f₃, a1, a2, a3, a4⟩ := h3 T hT h hh x e he
  obtain ⟨g₁, g₂, b1, b2, b3⟩ := h2 U hU x e he
  set δ := h ^ (5 / 3 : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  have e1 : fderiv ℝ Φ x e = f₁ 0 - volB d * g₁ 0 := by
    have c1 := hasDerivAt_line hΦ x e 0
    rw [zero_smul, add_zero] at c1
    exact c1.unique ((a1 0).sub ((b1 0).const_mul _))
  have e2 := sym_diff_three a1 a2 a3 hδ a4
  have e3 := sym_diff_two b1 b2 hδ b3
  have e4 : ∀ y, |Φ y| ≤ A₀ * h ^ 2 := fun y => h0 U hU h hh hh1 y
  have e5 : |2 * δ * (f₁ 0 - volB d * g₁ 0)| ≤
      2 * (M₃ * (h ^ 3)⁻¹) * δ ^ 3 + (A₀ * h ^ 2 + A₀ * h ^ 2) + |volB d| * (2 * M₂ * δ ^ 2) := by
    set q : ℝ → ℝ := fun t => (2 * Real.pi * h) ^ d *
      (⟪pt h (x + t • e) χ, T (pt h (x + t • e) χ)⟫_ℂ).re
    set w : ℝ → ℝ := fun t => U (x + t • e) ^ (d / 2 : ℝ)
    have c1 : 2 * δ * (f₁ 0 - volB d * g₁ 0) = -(q δ - q (-δ) - 2 * δ * f₁ 0) +
        (Φ (x + δ • e) - Φ (x + (-δ) • e)) +
          volB d * (w δ - w (-δ) - 2 * δ * g₁ 0) := by
      have c2 : ∀ t, Φ (x + t • e) = q t - volB d * w t := fun t => rfl
      rw [c2, c2]; ring
    rw [c1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rwa [abs_neg]
    · exact (abs_sub _ _).trans (add_le_add (e4 _) (e4 _))
    · rw [abs_mul]; gcongr
  have p1 : (h ^ 3)⁻¹ * δ ^ 2 = h ^ (1 / 3 : ℝ) := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
    norm_num
  have p2 : h ^ 2 = h ^ (1 / 3 : ℝ) * δ := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_add hh]; norm_num
  have p3 : δ ≤ h ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  rw [e1, Real.norm_eq_abs]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)] at e5
  refine le_of_mul_le_mul_left (e5.trans ?_) (by positivity : 0 < 2 * δ)
  calc _ = 2 * δ * (M₃ * ((h ^ 3)⁻¹ * δ ^ 2)) + 2 * A₀ * h ^ 2 +
        2 * δ * (|volB d| * M₂ * δ) := by ring
    _ ≤ 2 * δ * (M₃ * h ^ (1 / 3 : ℝ)) + 2 * A₀ * (h ^ (1 / 3 : ℝ) * δ) +
        2 * δ * (|volB d| * M₂ * h ^ (1 / 3 : ℝ)) := by rw [p1, ← p2]; gcongr
    _ = _ := by ring

end Op

end NextOrder
