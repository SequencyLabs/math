module

public import NextOrder.Fourth.OneVariable.OneDim
public import NextOrder.Assembly.Calculus

/-!
# Bounds for the remainder in one dimension
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology Metric NextOrder.Asm
open Kinetic (fourierMul mulFn)
open scoped Real ComplexConjugate ContDiff InnerProductSpace

namespace NextOrder.Fourth.OV

section Bounds
variable {h c₁ p c' C r : ℝ} {γ γ1 γ2 : ℝ → ℂ}

theorem vec_bound (D : Dat h (c₁*p) c' C γ γ1 γ2) (hc₁ : 0 < c₁) (hp : 0 < p) (x : ℝ) :
    ‖D.vec x‖ ≤ C/(2*√c₁) * (√(h*p))⁻¹ := by
  have hh := D.h_pos; have hC := D.hC
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    ((D.norm_vec_sq x).trans_eq ?_)
  rw [mul_pow, div_pow, mul_pow, inv_pow, Real.sq_sqrt hc₁.le, Real.sq_sqrt (by positivity)]
  field_simp; ring

theorem vec_lip (D : Dat h (c₁*p) c' C γ γ1 γ2) (hc₁ : 0 < c₁) (hp : 0 < p) (hp2 : p ≤ 2*r)
    (hh1 : h ≤ 1) {x x' : ℝ} (hd : |x' - x| ≤ h) : ‖D.vec x' - D.vec x‖ ≤
      (C+1)*C*Real.exp (c₁*(2*r))/(2*c'*√c₁) * h⁻¹ * (√(h*p))⁻¹ * |x' - x| := by
  have hh := D.h_pos; have hC := D.hC; have hc := D.c_pos
  refine (D.norm_vec_sub_le hd).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have e1 : √(h/(c₁*p)) = h * (√c₁)⁻¹ * (√(h*p))⁻¹ := by
    rw [mul_assoc, ← mul_inv, ← Real.sqrt_mul hc₁.le, ← div_eq_mul_inv, eq_div_iff (by positivity),
      ← Real.sqrt_mul (by positivity)]
    have : h/(c₁*p) * (c₁*(h*p)) = h^2 := by field_simp
    rw [this, Real.sqrt_sq hh.le]
  have e2 : C/c' + 1/(c'*h) ≤ (C+1)/(c'*h) := by
    rw [div_add_div _ _ hc.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : C * h ≤ C := mul_le_of_le_one_right hC.le hh1
    nlinarith [mul_pos hc hh, mul_pos (mul_pos hc hh) hc]
  have e3 : Real.exp (c₁*p) ≤ Real.exp (c₁*(2*r)) := Real.exp_le_exp.2 (by gcongr)
  rw [e1]
  calc _ ≤ (C+1)/(c'*h) * (C/(2*h)) * Real.exp (c₁*(2*r)) * (h * (√c₁)⁻¹ * (√(h*p))⁻¹) := by gcongr
    _ = _ := by field_simp

end Bounds

/-- A sesquilinear term. -/
theorem inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →L[ℂ] E}
    {t a : ℝ} (hT : ‖T‖ ≤ t) {u v : E} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ a) : ‖⟪u, T v⟫_ℂ‖ ≤ t * a^2 := by
  have ha := (norm_nonneg _).trans hu
  have ht := (norm_nonneg _).trans hT
  calc _ ≤ ‖u‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ a * (t * a) := by gcongr; exact (T.le_of_opNorm_le hT v).trans (by gcongr)
    _ = _ := by ring

theorem inner_bound_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →L[ℂ] E}
    {t a b : ℝ} (hT : ‖T‖ ≤ t) {u v u' v' : E} (hu : ‖u‖ ≤ a) (hv : ‖v'‖ ≤ a)
    (hu' : ‖u' - u‖ ≤ b) (hv' : ‖v' - v‖ ≤ b) : ‖⟪u', T v'⟫_ℂ - ⟪u, T v⟫_ℂ‖ ≤ 2 * t * a * b := by
  have ha := (norm_nonneg _).trans hu
  have hb := (norm_nonneg _).trans hu'
  have ht := (norm_nonneg _).trans hT
  have e : ⟪u', T v'⟫_ℂ - ⟪u, T v⟫_ℂ = ⟪u' - u, T v'⟫_ℂ + ⟪u, T (v' - v)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖⟪u' - u, T v'⟫_ℂ‖ ≤ b * (t * a) := (norm_inner_le_norm _ _).trans (by
    gcongr; exact (T.le_of_opNorm_le hT v').trans (by gcongr))
  have h2 : ‖⟪u, T (v' - v)⟫_ℂ‖ ≤ a * (t * b) := (norm_inner_le_norm _ _).trans (by
    gcongr; exact (T.le_of_opNorm_le hT _).trans (by gcongr))
  linarith

section Slices
variable {h c v1 r c₁ c' C K : ℝ} {V : ℝ → ℝ} {z : ℂ} {γ γ1 γ2 q : ℝ → ℂ}

/-- The remainder on one slice. -/
def remS (H : Appr h (c₁*‖z‖) c' C V z γ γ1 γ2 q) (c : ℝ) (x : ℝ) : ℂ :=
  ⟪H.conj.dat.vec x, mulFn q ((1 + (z + c) • resB (AR h c V) c z : LR →L[ℂ] LR) (eR h c V x))⟫_ℂ

variable (P : PotR V v1 c) (H : Appr h (c₁*‖z‖) c' C V z γ γ1 γ2 q)
include P H

omit P in
theorem norm_eps_op (hr : 0 < r) (hK : 0 ≤ K) (hq : ∀ x, ‖q x‖ ≤ K*h^6)
    (hsp : SpecIn (AR h c V) r c) (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) :
    ‖(1 + resB (AR h c V) c z * mulFn q : LR →L[ℂ] LR)‖ ≤ 1 + 2*K*h^6/‖z‖ := by
  have hh := H.dat.h_pos
  have h1 := norm_resB_le hr (isSelfAdjoint_AR h c V) hsp hz hz0
  have h2 : ‖(mulFn q : LR →L[ℂ] LR)‖ ≤ K*h^6 :=
    Kinetic.norm_mulFn_le (by positivity) (.of_forall hq)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ContinuousLinearMap.norm_id_le
  · calc _ ≤ ‖resB (AR h c V) c z‖ * ‖(mulFn q : LR →L[ℂ] LR)‖ := norm_mul_le _ _
      _ ≤ 2/‖z‖ * (K*h^6) := by gcongr
      _ = _ := by ring

/-- Bound (I). -/
theorem norm_remS_le (hr : 0 < r) (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hq : ∀ x, ‖q x‖ ≤ K*h^6)
    (hsp : SpecIn (AR h c V) r c) (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) (x : ℝ) :
    ‖remS H c x‖ ≤ K * (C/(2*√c₁))^2 * h^5 * (1 + 2*K*h^6/‖z‖) / ‖z‖ := by
  have hh := H.dat.h_pos; have hC := H.dat.hC
  have hp := norm_pos_iff.2 hz0
  have h1 := norm_eps_op H hr hK hq hsp hz hz0
  have h2 : ‖(mulFn q : LR →L[ℂ] LR)‖ ≤ K*h^6 :=
    Kinetic.norm_mulFn_le (by positivity) (.of_forall hq)
  have g1 := vec_bound H.dat hc₁ hp x
  have g2 := vec_bound H.conj.dat hc₁ hp x
  have hw : (√(h*‖z‖))⁻¹^2 = (h*‖z‖)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [remS, ← H.slice_eq P hr hsp hz hz0 x]
  set a := C/(2*√c₁) * (√(h*‖z‖))⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  set m := 1 + 2*K*h^6/‖z‖ with hm
  have hm0 : 0 ≤ m := by positivity
  calc _ ≤ ‖H.conj.dat.vec x‖ * ‖mulFn q ((1 + resB (AR h c V) c z * mulFn q : LR →L[ℂ] LR)
        (H.dat.vec x))‖ := norm_inner_le_norm _ _
    _ ≤ a * (K*h^6 * (m * a)) := by
        gcongr
        refine (ContinuousLinearMap.le_of_opNorm_le _ h2 _).trans ?_
        gcongr
        exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans (by gcongr)
    _ = K * (C/(2*√c₁))^2 * h^6 * m * (√(h*‖z‖))⁻¹^2 := by rw [ha]; ring
    _ = _ := by rw [hw]; field_simp

/-- Bound (I) for differences. -/
theorem norm_remS_sub_le (hr : 0 < r) (hc₁ : 0 < c₁) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (hq : ∀ x, ‖q x‖ ≤ K*h^6) (hsp : SpecIn (AR h c V) r c) (hz : ‖z + r‖ = r) (hz0 : z ≠ 0)
    {x x' : ℝ} (hd : |x' - x| ≤ h) :
    ‖remS H c x' - remS H c x‖ ≤ 2 * K * (C/(2*√c₁)) *
      ((C+1)*C*Real.exp (c₁*(2*r))/(2*c'*√c₁)) * h^4 * (1 + 2*K*h^6/‖z‖) / ‖z‖ * |x' - x| := by
  have hh := H.dat.h_pos; have hC := H.dat.hC; have hc := H.dat.c_pos
  have hp := norm_pos_iff.2 hz0
  have hp2 := norm_le_circle hr hz
  have h1 := norm_eps_op H hr hK hq hsp hz hz0
  have h2 : ‖(mulFn q : LR →L[ℂ] LR)‖ ≤ K*h^6 :=
    Kinetic.norm_mulFn_le (by positivity) (.of_forall hq)
  have hw : (√(h*‖z‖))⁻¹^2 = (h*‖z‖)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [remS, remS, ← H.slice_eq P hr hsp hz hz0 x, ← H.slice_eq P hr hsp hz hz0 x']
  set a := C/(2*√c₁) * (√(h*‖z‖))⁻¹ with ha
  set b := (C+1)*C*Real.exp (c₁*(2*r))/(2*c'*√c₁) * h⁻¹ * (√(h*‖z‖))⁻¹ * |x' - x| with hb
  have g1 := vec_bound H.dat hc₁ hp x'
  have g2 := vec_bound H.conj.dat hc₁ hp x
  have g3 := vec_lip H.dat hc₁ hp hp2 hh1 hd
  have g4 := vec_lip H.conj.dat hc₁ hp hp2 hh1 hd
  set m := 1 + 2*K*h^6/‖z‖ with hm
  have hm0 : 0 ≤ m := by positivity
  set T : LR →L[ℂ] LR := mulFn q * (1 + resB (AR h c V) c z * mulFn q) with hT
  have hTn : ‖T‖ ≤ K*h^6 * m := (norm_mul_le _ _).trans (by gcongr)
  have key := inner_bound_sub hTn g2 g1 g4 g3
  refine (le_of_eq rfl).trans (key.trans_eq ?_)
  calc _ = 2 * K * (C/(2*√c₁)) * ((C+1)*C*Real.exp (c₁*(2*r))/(2*c'*√c₁)) * h^6 * m * h⁻¹ *
        (√(h*‖z‖))⁻¹^2 * |x' - x| := by ring
    _ = _ := by rw [hw]; field_simp

/-- The vectors `e_x`, bounded with one slice. -/
theorem eR_eq (hr : 0 < r) (hsp : SpecIn (AR h c V) r c) (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) (x : ℝ) :
    eR h c V x = (1 - (z + c) • AR h c V : LR →L[ℂ] LR)
      ((1 + resB (AR h c V) c z * mulFn q : LR →L[ℂ] LR) (H.dat.vec x)) := by
  rw [H.slice_eq P hr hsp hz hz0 x]
  have h1 := resB_eq hr (isSelfAdjoint_AR h c V) hsp hz hz0
  set B := resB (AR h c V) c z
  have h2 : (1 - (z + c) • AR h c V : LR →L[ℂ] LR) * (1 + (z + c) • B) = 1 := by
    calc _ = 1 + (z + c) • B - (z + c) • (AR h c V * (1 + (z + c) • B)) := by
          rw [sub_mul, one_mul, smul_mul_assoc]
      _ = 1 := by rw [← h1]; abel
  have h3 := congrArg (fun T : LR →L[ℂ] LR => T (eR h c V x)) h2
  exact h3.symm

omit P in
/-- Norm of the operator in `eR_eq`. -/
theorem norm_eR_op {g : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hh1 : h ≤ 1) (hq : ∀ x, ‖q x‖ ≤ K*h^6)
    (hsp : SpecIn (AR h c V) r c) (hz : ‖z + r‖ = r) (hz2 : ‖z‖ = 2*r)
    (hA : ‖AR h c V‖ ≤ 1/g) (hc0 : 0 ≤ c) (hg : 0 < g) :
    ‖(1 - (z + c) • AR h c V : LR →L[ℂ] LR) * (1 + resB (AR h c V) c z * mulFn q)‖ ≤
      (1 + (2*r + c)*(1/g)) * (1 + K/r) := by
  have hh := H.dat.h_pos
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz2]; positivity)
  have h1 := norm_eps_op H hr hK hq hsp hz hz0
  have h6 : h^6 ≤ 1 := pow_le_one₀ hh.le hh1
  have h2 : 1 + 2*K*h^6/‖z‖ ≤ 1 + K/r := by
    rw [hz2]
    have : 2*K*h^6/(2*r) = K/r * h^6 := by field_simp
    rw [this]
    have : K/r * h^6 ≤ K/r := mul_le_of_le_one_right (by positivity) h6
    linarith
  have h3 : ‖(1 - (z + c) • AR h c V : LR →L[ℂ] LR)‖ ≤ 1 + (2*r + c)*(1/g) := by
    refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    rw [norm_smul]
    have : ‖z + c‖ ≤ 2*r + c := (norm_add_le _ _).trans (by
      rw [hz2, norm_real, Real.norm_eq_abs, abs_of_nonneg hc0])
    gcongr
  exact (norm_mul_le _ _).trans (by gcongr; exact h1.trans h2)

end Slices

end NextOrder.Fourth.OV
