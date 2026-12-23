module

public import NextOrder.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounded sets of symbols

`CbB a B F` says that `F` is smooth and `a^n ‖D^n F‖ ≤ B n` for all `n`.  This file contains

* the operations: sums, products with constants, derivatives, dilations, changes of the scale;
* the link to coordinates: `fderiv`, `gradient` and the partial derivatives `pd j F`;
* Taylor's formula of order 1, 2, 3 for `CbB 1 B F`, with the remainder `B n |z|^n`;
* real and imaginary parts of Schwartz functions are in a class `CbB 1 B`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos memLp_top_ofReal)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder

variable {d : ℕ}

/-! ## Coordinates -/

namespace Op

theorem sum_smul_eb (v : Pos d) : ∑ j, v j • eb j = v := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

theorem inner_eb (x : Pos d) (j : Fin d) : ⟪x, eb j⟫_ℝ = x j := by
  simp [EuclideanSpace.inner_single_right]

theorem norm_le_sum_abs (v : Pos d) : ‖v‖ ≤ ∑ j, |v j| := by
  calc ‖v‖ = ‖∑ j, v j • eb j‖ := by rw [sum_smul_eb]
    _ ≤ ∑ j, |v j| := (norm_sum_le _ _).trans (le_of_eq (by simp [norm_smul]))

theorem abs_coord_le (v : Pos d) (j : Fin d) : |v j| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v j

/-- `DF(x)z = Σ_j ∂_jF(x) z_j`. -/
theorem fderiv_eq_sum (F : Pos d → ℝ) (x z : Pos d) : fderiv ℝ F x z = ∑ j, pd j F x * z j := by
  conv_lhs => rw [← sum_smul_eb z]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- The coordinates of the gradient. -/
theorem gradient_coord (F : Pos d → ℝ) (x : Pos d) (j : Fin d) : gradient F x j = pd j F x := by
  rw [← inner_eb, gradient, InnerProductSpace.toDual_symm_apply, pd]

theorem inner_gradient (F : Pos d → ℝ) (x z : Pos d) : ⟪gradient F x, z⟫_ℝ = fderiv ℝ F x z := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

theorem norm_gradient (F : Pos d → ℝ) (x : Pos d) : ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- `∂_j∂_lF` as the second derivative. -/
theorem pd_pd {F : Pos d → ℝ} (hF : ContDiff ℝ 2 F) (j l : Fin d) (x : Pos d) :
    pd j (pd l F) x = fderiv ℝ (fderiv ℝ F) x (eb j) (eb l) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have h2 : HasFDerivAt (pd l F)
      ((ContinuousLinearMap.apply ℝ ℝ (eb l)).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (eb l : Pos d)).hasFDerivAt.comp x h1.hasFDerivAt
  rw [pd, h2.fderiv]; rfl

theorem fderiv_fderiv_eq_sum {F : Pos d → ℝ} (hF : ContDiff ℝ 2 F) (x z : Pos d) :
    fderiv ℝ (fderiv ℝ F) x z z = ∑ j, ∑ l, pd j (pd l F) x * z j * z l := by
  have h : ∀ w : Pos d, fderiv ℝ (fderiv ℝ F) x w z =
      ∑ l, fderiv ℝ (fderiv ℝ F) x w (eb l) * z l := fun w => by
    conv_lhs => rw [← sum_smul_eb z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h' : ∀ w : Pos d, fderiv ℝ (fderiv ℝ F) x z w =
      ∑ j, fderiv ℝ (fderiv ℝ F) x (eb j) w * z j := fun w => by
    conv_lhs => rw [← sum_smul_eb z]
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
  rw [h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h', Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [pd_pd hF]

end Op

/-! ## The classes -/

section Classes

variable {a : ℝ} {B B' : ℕ → ℝ} {F G : Pos d → ℝ}

theorem CbB.nonneg (hF : CbB a B F) (ha : 0 ≤ a) (n : ℕ) : 0 ≤ B n :=
  le_trans (by positivity) (hF.bound n 0)

theorem CbB.mono (hF : CbB a B F) (h : ∀ n, B n ≤ B' n) : CbB a B' F :=
  ⟨hF.smooth, fun n x => (hF.bound n x).trans (h n)⟩

/-- The bounds may be assumed to be `≥ 0`. -/
theorem CbB.abs (hF : CbB a B F) : CbB a (fun n => |B n|) F := hF.mono fun _ => le_abs_self _

theorem CbB.differentiable (hF : CbB a B F) : Differentiable ℝ F :=
  hF.smooth.differentiable (by simp)

theorem CbB.abs_le (hF : CbB a B F) (x : Pos d) : |F x| ≤ B 0 := by simpa using hF.bound 0 x

theorem CbB.norm_iteratedFDeriv_le (hF : CbB 1 B F) (n : ℕ) (x : Pos d) :
    ‖iteratedFDeriv ℝ n F x‖ ≤ B n := by simpa using hF.bound n x

theorem CbB.norm_fderiv_le (hF : CbB 1 B F) (x : Pos d) : ‖fderiv ℝ F x‖ ≤ B 1 := by
  simpa [norm_iteratedFDeriv_one] using hF.bound 1 x

theorem CbB.norm_gradient_le (hF : CbB 1 B F) (x : Pos d) : ‖gradient F x‖ ≤ B 1 := by
  rw [Op.norm_gradient]; exact hF.norm_fderiv_le x

theorem CbB.temperate (ha : 0 < a) (hF : CbB a B F) :
    Function.HasTemperateGrowth fun x => (F x : ℂ) := by
  have h : F.HasTemperateGrowth := ⟨hF.smooth, fun n => ⟨0, B n / a ^ n, fun x => by
    have := hF.bound n x
    rw [pow_zero, mul_one, le_div_iff₀ (by positivity), mul_comm]
    exact this⟩⟩
  exact Complex.hasTemperateGrowth_ofReal.comp h

theorem CbB.memLp (hF : CbB a B F) :
    MemLp (fun x => (F x : ℂ)) ∞ (volume : Measure (Pos d)) :=
  memLp_top_ofReal hF.smooth.continuous.measurable hF.abs_le

theorem CbB.pd (ha : 0 < a) (hF : CbB a B F) (j : Fin d) :
    CbB a (fun n => B (n + 1)) fun x => a * NextOrder.pd j F x := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.smooth.fderiv_right (by simp)
  let L : (Pos d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eb j)
  have e : (fun x => a * NextOrder.pd j F x) = (a • L) ∘ fderiv ℝ F := rfl
  refine ⟨by rw [e]; exact (a • L).contDiff.comp h1, fun n x => ?_⟩
  have hL : ‖a • L‖ ≤ a := by
    refine ContinuousLinearMap.opNorm_le_bound _ ha.le fun f => ?_
    have : ‖f (eb j)‖ ≤ ‖f‖ := (f.le_opNorm _).trans (by simp)
    simpa [L, norm_smul, abs_of_pos ha] using mul_le_mul_of_nonneg_left this ha.le
  have h2 := (a • L).norm_iteratedFDeriv_comp_left (h1.contDiffAt (x := x)) (n := n) (N := ∞)
    (by exact_mod_cast le_top)
  rw [← e, norm_iteratedFDeriv_fderiv] at h2
  calc _ ≤ a ^ n * (a * ‖iteratedFDeriv ℝ (n + 1) F x‖) := by gcongr; exact h2.trans (by gcongr)
    _ = a ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 1) F x‖ := by ring
    _ ≤ _ := hF.bound _ x

/-- The partial derivatives, at the scale `1`. -/
theorem CbB.pd_one (hF : CbB 1 B F) (j : Fin d) :
    CbB 1 (fun n => B (n + 1)) (NextOrder.pd j F) := by simpa using hF.pd one_pos j

/-- The second derivatives, at the scale `1`. -/
theorem CbB.pd_pd (hF : CbB 1 B F) (j l : Fin d) :
    CbB 1 (fun n => B (n + 2)) (NextOrder.pd j (NextOrder.pd l F)) := (hF.pd_one l).pd_one j

/-- A class at the scale `1` is a class at every scale `a ≤ 1`. -/
theorem CbB.scale (ha : 0 ≤ a) (ha' : a ≤ 1) (hF : CbB 1 B F) : CbB a B F :=
  ⟨hF.smooth, fun n x => (mul_le_mul_of_nonneg_right (by simpa using pow_le_one₀ ha ha')
    (norm_nonneg _)).trans (hF.bound n x)⟩

theorem CbB.const (a c : ℝ) : CbB a (fun n => if n = 0 then |c| else 0) fun _ : Pos d => c := by
  refine ⟨contDiff_const, fun n x => ?_⟩
  rcases n with _ | n
  · simp
  · rw [iteratedFDeriv_const_of_ne (by simp)]; simp

theorem CbB.add (ha : 0 ≤ a) (hF : CbB a B F) (hG : CbB a B' G) :
    CbB a (fun n => B n + B' n) fun x => F x + G x := by
  refine ⟨hF.smooth.add hG.smooth, fun n x => ?_⟩
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := x)
    (hF.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
    (hG.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [show (fun x => F x + G x) = F + G from rfl, h]
  calc _ ≤ a ^ n * (‖iteratedFDeriv ℝ n F x‖ + ‖iteratedFDeriv ℝ n G x‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hF.bound n x) (hG.bound n x)

theorem CbB.const_mul (hF : CbB a B F) (c : ℝ) : CbB a (fun n => |c| * B n) fun x => c * F x := by
  refine ⟨contDiff_const.mul hF.smooth, fun n x => ?_⟩
  rw [show (fun x => c * F x) = c • F from rfl, iteratedFDeriv_const_smul_apply
    (hF.smooth.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hF.bound n x) (abs_nonneg _)

theorem CbB.neg (hF : CbB a B F) : CbB a B fun x => -F x := by
  simpa using hF.const_mul (-1)

theorem CbB.sub (ha : 0 ≤ a) (hF : CbB a B F) (hG : CbB a B' G) :
    CbB a (fun n => B n + B' n) fun x => F x - G x := by
  simpa only [sub_eq_add_neg] using hF.add ha hG.neg

/-- The constant shift of a symbol. -/
theorem CbB.sub_const (ha : 0 ≤ a) (hF : CbB a B F) (z : ℝ) :
    CbB a (fun n => B n + if n = 0 then |z| else 0) fun x => F x - z := hF.sub ha (.const a z)

/-- `W + hV` for `0 ≤ h ≤ 1`. -/
theorem CbB.add_mul (ha : 0 ≤ a) (hF : CbB a B F) (hG : CbB a B' G) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) : CbB a (fun n => B n + B' n) fun x => F x + h * G x :=
  (hF.add ha (hG.const_mul h)).mono fun n => by
    rw [abs_of_nonneg h0]
    exact add_le_add le_rfl (mul_le_of_le_one_left (hG.nonneg ha n) h1)

/-- Dilations: `F(r·)` at the scale `a` with `ar ≤ 1`. -/
theorem CbB.dil {r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : a * r ≤ 1) (hG : CbB 1 B G) :
    CbB a B fun ζ => G (r • ζ) := by
  refine ⟨hG.smooth.comp (contDiff_const_smul r), fun n x => ?_⟩
  have h0 := hG.bound n (r • x)
  rw [one_pow, one_mul] at h0
  have e := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) r
    (hG.smooth.of_le (by exact_mod_cast le_top))
  rw [e, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hr, ← mul_assoc, ← mul_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) h)).trans h0

/-- Translations. -/
theorem CbB.comp_add (hF : CbB a B F) (z : Pos d) : CbB a B fun x => F (x + z) :=
  ⟨hF.smooth.comp (contDiff_id.add contDiff_const), fun n x => by
    rw [iteratedFDeriv_comp_add_right]; exact hF.bound n _⟩

/-! ## Taylor's formula -/

theorem CbB.norm_sub_le (hF : CbB 1 B F) (x y : Pos d) : |F x - F y| ≤ B 1 * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun z _ => hF.differentiable z) (fun z _ => hF.norm_fderiv_le z) convex_univ trivial trivial

end Classes

namespace Op

section General

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Taylor's formula of order 2 for functions with values in a normed space. -/
theorem norm_taylor_two {f : E → G} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) (x z : E) :
    ‖f (x + z) - f x - fderiv ℝ f x z‖ ≤ M * ‖z‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 2 f 0)).trans (hM 0)
  have hM' : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := fun x => by
    have h := hM x
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  have h1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : ∀ y, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ := fun y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (fun z _ => h1 z)
      (fun z _ => hM' z) convex_univ trivial trivial
  have h3 := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := f) (φ := fderiv ℝ f x) (C := M * ‖z‖) (x := x) (y := x + z)
    (fun y _ => (hf.differentiable (by norm_num)) y)
    (fun y hy => (h2 y).trans (by
      gcongr; rwa [← dist_eq_norm, ← Metric.mem_closedBall]))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp)
  rw [add_sub_cancel_left] at h3
  calc _ ≤ M * ‖z‖ * ‖z‖ := h3
    _ = _ := by ring

/-- Taylor's formula of order 3. -/
theorem norm_taylor_three {f : E → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) (x z : E) :
    ‖f (x + z) - f x - fderiv ℝ f x z - 1 / 2 * fderiv ℝ (fderiv ℝ f) x z z‖ ≤ M * ‖z‖ ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 3 f 0)).trans (hM 0)
  have hs1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  set L := fderiv ℝ f x z
  set Q := fderiv ℝ (fderiv ℝ f) x z z
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • z) - t * L - t ^ 2 / 2 * Q)
      (fderiv ℝ f (x + t • z) z - L - t * Q) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    have h2 := ((hf.differentiable (by norm_num)) (x + t • z)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (hasDerivAt_id' t).mul_const L
    have h4 := (((hasDerivAt_id' t).fun_pow 2).div_const 2).mul_const Q
    refine ((h2.fun_sub h3).fun_sub h4).congr_deriv ?_
    simp
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • z) z - L - t * Q‖ ≤ M * ‖z‖ ^ 3 := by
    intro t ht
    have h1 := norm_taylor_two hs1 (fun y => by
      rw [norm_iteratedFDeriv_fderiv]; exact hM y) x (t • z)
    have e : fderiv ℝ f (x + t • z) z - L - t * Q =
        (fderiv ℝ f (x + t • z) - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (t • z)) z := by
      simp [L, Q]
    rw [e]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans ?_
    have h2 : ‖t • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc _ ≤ M * ‖z‖ ^ 2 * ‖z‖ := by gcongr
      _ = _ := by ring
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun t _ => (hd t).hasDerivWithinAt) hb (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

end General

end Op

section Taylor

variable {B : ℕ → ℝ} {F : Pos d → ℝ}

/-- `|F(x+z) - F(x)| ≤ B₁|z|`. -/
theorem CbB.taylor_one (hF : CbB 1 B F) (x z : Pos d) : |F (x + z) - F x| ≤ B 1 * ‖z‖ := by
  simpa using hF.norm_sub_le (x + z) x

/-- `|F(x+z) - F(x) - Σ_j ∂_jF(x)z_j| ≤ B₂|z|²`. -/
theorem CbB.taylor_two (hF : CbB 1 B F) (x z : Pos d) :
    |F (x + z) - F x - ∑ j, NextOrder.pd j F x * z j| ≤ B 2 * ‖z‖ ^ 2 := by
  rw [← Op.fderiv_eq_sum]
  exact Op.norm_taylor_two (contDiff_infty.1 hF.smooth 2) (hF.norm_iteratedFDeriv_le 2) x z

/-- `|F(x+z) - F(x) - Σ_j ∂_jF(x)z_j - ½Σ_{jl}∂_j∂_lF(x)z_jz_l| ≤ B₃|z|³`. -/
theorem CbB.taylor_three (hF : CbB 1 B F) (x z : Pos d) :
    |F (x + z) - F x - ∑ j, NextOrder.pd j F x * z j -
      1 / 2 * ∑ j, ∑ l, NextOrder.pd j (NextOrder.pd l F) x * z j * z l| ≤ B 3 * ‖z‖ ^ 3 := by
  rw [← Op.fderiv_eq_sum, ← Op.fderiv_fderiv_eq_sum (contDiff_infty.1 hF.smooth 2)]
  exact Op.norm_taylor_three (contDiff_infty.1 hF.smooth 3) (hF.norm_iteratedFDeriv_le 3) x z

end Taylor

/-! ## Schwartz functions -/

namespace Op

/-- Real and imaginary part of a Schwartz function are in a bounded set of `C_b^∞`. -/
theorem exists_cbB_schwartz (f : 𝓢(Pos d, ℂ)) : ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
    CbB 1 B (fun p => (f p).re) ∧ CbB 1 B (fun p => (f p).im) := by
  choose B hB0 hB using fun n => f.decay 0 n
  have key : ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 → CbB 1 B (fun p => L (f p)) := fun L hL => by
    refine ⟨L.contDiff.comp f.smooth', fun n x => ?_⟩
    have h1 := L.norm_iteratedFDeriv_comp_left ((f.smooth ⊤).contDiffAt (x := x)) (n := n)
      (by exact_mod_cast le_top)
    have h2 := hB n x
    rw [pow_zero, one_mul] at h2
    rw [one_pow, one_mul]
    refine h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans h2)
  exact ⟨B, fun n => (hB0 n).le, key reCLM (by simp), key imCLM (by simp)⟩

end Op

end NextOrder
