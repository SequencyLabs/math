module

public import NextOrder.Fourth.OneVariable.MainTerms
public import NextOrder.Fourth.OneVariable.UniformBounds
public import NextOrder.Assembly.Calculus

/-!
# The density in one dimension: definition and main term

* `dens1 s h c V x`: the density at `x` of `max(-H,0)^s`, `H = -h²∂² - V` on `L²(ℝ)`.
* `mainD s h V x`: its expansion through `h⁴`, multiplied by `h`.
* `integral_wt_G0`: `mainD` is the contour integral of the approximate Green function.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology Metric NextOrder.Asm
open Kinetic (fourierMul mulFn)
open scoped Real ComplexConjugate ContDiff InnerProductSpace

namespace NextOrder.Fourth.OV

/-- The density at `x` of `max(-H,0)^s`, `H = -h²∂² - V` on `L²(ℝ)`. -/
def dens1 (s h c : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (⟪eR h c V x, fcal (kf s c c⁻¹) (AR h c V) (eR h c V x)⟫_ℂ).re

/-- The expansion of `h · dens1` through `h⁴`. -/
def mainD (s h : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  let v := fun k => iteratedDeriv k V x
  Nk s 0 (V x) + h^2 * (v 2 / 6 * Nk s 2 (V x) + v 1 ^ 2 / 12 * Nk s 3 (V x)) +
    h^4 * (v 4 / 60 * Nk s 3 (V x) + (v 1 * v 3 / 30 + v 2 ^ 2 / 40) * Nk s 4 (V x) +
      11 * v 1 ^ 2 * v 2 / 360 * Nk s 5 (V x) + v 1 ^ 4 / 288 * Nk s 6 (V x))

theorem continuous_mainD {M v0 v1 : ℝ} {V : ℝ → ℝ} (hV : Pot1 M v0 v1 V) (s h : ℝ) :
    Continuous (mainD s h V) := by
  have h1 (k : ℕ) : Continuous (iteratedDeriv k V) := hV.smooth.continuous_iteratedDeriv k (by simp)
  have h2 (k : ℕ) : Continuous fun x => Nk s k (V x) := by
    unfold Nk
    exact continuous_const.mul (hV.smooth.continuous.rpow_const fun x =>
      .inl (hV.v0_pos.trans_le (hV.lower x)).ne')
  unfold mainD
  exact ((h2 0).add (continuous_const.mul ((((h1 2).div_const _).mul (h2 2)).add
    ((((h1 1).pow 2).div_const _).mul (h2 3))))).add (continuous_const.mul
    (((((((h1 4).div_const _).mul (h2 3)).add (((((h1 1).mul (h1 3)).div_const _).add
      (((h1 2).pow 2).div_const _)).mul (h2 4))).add
      ((((continuous_const.mul ((h1 1).pow 2)).mul (h1 2)).div_const _).mul (h2 5)))).add
      ((((h1 1).pow 4).div_const _).mul (h2 6))))

/-- **The main term** is the contour integral of the approximate diagonal. -/
theorem integral_wt_G0 {s r h : ℝ} (hs : 1/2 ≤ s) (hr : 0 < r) (V : ℝ → ℝ) (x : ℝ)
    (h0 : 0 < V x) (h1 : V x < r/2) :
    IntegrableOn (fun θ => wt s r θ * G0 h (jet V x) (g0 (zc r θ) (V x))) (Ioo 0 (2*π)) ∧
    ∫ θ in Ioo 0 (2*π), wt s r θ * G0 h (jet V x) (g0 (zc r θ) (V x)) =
      ((2 * mainD s h V x : ℝ) : ℂ) := by
  have hi (j : ℕ) := integrable_wt_g0_pow hs hr j h0 (by linarith : V x < r)
  have hv (k : ℕ) := integral_wt_g0_pow hs hr k (V x) h0 h1
  set v := fun k => jet V x k with hvd
  have e : (fun θ => wt s r θ * G0 h (jet V x) (g0 (zc r θ) (V x))) = fun θ =>
      ((((((wt s r θ * g0 (zc r θ) (V x) ^ (2*0+1) +
        (h^2 * v 2/8) * (wt s r θ * g0 (zc r θ) (V x) ^ (2*2+1))) +
        (h^2 * 5 * v 1^2/32 + h^4 * v 4/32) * (wt s r θ * g0 (zc r θ) (V x) ^ (2*3+1))) +
        (h^4 * (7 * v 1 * v 3/32 + 21 * v 2^2/128)) * (wt s r θ * g0 (zc r θ) (V x) ^ (2*4+1))) +
        (h^4 * (231 * v 1^2 * v 2/256)) * (wt s r θ * g0 (zc r θ) (V x) ^ (2*5+1))) +
        (h^4 * (1155 * v 1^4/2048)) * (wt s r θ * g0 (zc r θ) (V x) ^ (2*6+1)))) := by
    funext θ; rw [G0, b0, c0]; simp only [hvd]; ring
  set μ := volume.restrict (Ioo 0 (2*π)) with hμ
  let f : ℕ → ℝ → ℂ := fun k θ => wt s r θ * g0 (zc r θ) (V x) ^ (2*k+1)
  have hf (k : ℕ) : Integrable (f k) μ := hi (2*k+1)
  have hfc (k : ℕ) (a : ℂ) : Integrable (fun θ => a * f k θ) μ := (hf k).const_mul a
  have i1 : Integrable (fun θ => f 0 θ + (h^2 * v 2/8) * f 2 θ) μ := (hf 0).add (hfc 2 _)
  have i2 : Integrable (fun θ => f 0 θ + (h^2 * v 2/8) * f 2 θ +
    (h^2 * 5 * v 1^2/32 + h^4 * v 4/32) * f 3 θ) μ := i1.add (hfc 3 _)
  have i3 : Integrable (fun θ => f 0 θ + (h^2 * v 2/8) * f 2 θ +
    (h^2 * 5 * v 1^2/32 + h^4 * v 4/32) * f 3 θ +
    (h^4 * (7 * v 1 * v 3/32 + 21 * v 2^2/128)) * f 4 θ) μ := i2.add (hfc 4 _)
  have i4 : Integrable (fun θ => f 0 θ + (h^2 * v 2/8) * f 2 θ +
    (h^2 * 5 * v 1^2/32 + h^4 * v 4/32) * f 3 θ +
    (h^4 * (7 * v 1 * v 3/32 + 21 * v 2^2/128)) * f 4 θ +
    (h^4 * (231 * v 1^2 * v 2/256)) * f 5 θ) μ := i3.add (hfc 5 _)
  rw [e]
  refine ⟨i4.add (hfc 6 _), ?_⟩
  change ∫ θ, (f 0 θ + (h^2 * v 2/8) * f 2 θ + (h^2 * 5 * v 1^2/32 + h^4 * v 4/32) * f 3 θ +
    (h^4 * (7 * v 1 * v 3/32 + 21 * v 2^2/128)) * f 4 θ +
    (h^4 * (231 * v 1^2 * v 2/256)) * f 5 θ + (h^4 * (1155 * v 1^4/2048)) * f 6 θ) ∂μ = _
  rw [integral_add i4 (hfc 6 _), integral_add i3 (hfc 5 _), integral_add i2 (hfc 4 _),
    integral_add i1 (hfc 3 _), integral_add (hf 0) (hfc 2 _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [f]
  rw [hv 0, hv 2, hv 3, hv 4, hv 5, hv 6]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, hvd, jet, mainD]
  push_cast
  ring

/-- Interpolation between the two bounds of the remainder. -/
theorem interp {A K F r : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hF : 0 ≤ F) (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∀ h p X : ℝ, 0 < h → h ≤ 1 → 0 < p → p ≤ 2*r → 0 ≤ X →
      X ≤ A * h^5 * (1 + K * h^6 / p) / p → X ≤ F / (h * p) → X ≤ C * h^4 * p ^ (-(17/12) : ℝ) := by
  refine ⟨A * (1+K) * (2*r) ^ (5/12 : ℝ) + (A * (1+K)) ^ (5/12 : ℝ) * F ^ (7/12 : ℝ), by positivity,
    fun h p X hh hh1 hp hpr hX h1 h2 => ?_⟩
  have hp' : 0 < p ^ (-(17/12) : ℝ) := by positivity
  rcases le_or_gt (h^6) p with hc | hc
  · have a1 : h^6 / p ≤ 1 := (div_le_one hp).2 hc
    have a2 : p⁻¹ = p ^ (5/12 : ℝ) * p ^ (-(17/12) : ℝ) := by
      rw [← Real.rpow_add hp, ← Real.rpow_neg_one]; norm_num
    have a3 : p ^ (5/12 : ℝ) ≤ (2*r) ^ (5/12 : ℝ) := Real.rpow_le_rpow hp.le hpr (by norm_num)
    have a4 : h^5 ≤ h^4 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
    calc X ≤ A * h^5 * (1 + K * h^6 / p) / p := h1
      _ = A * h^5 * (1 + K * (h^6 / p)) * p⁻¹ := by ring
      _ ≤ A * h^4 * (1 + K * 1) * ((2*r) ^ (5/12 : ℝ) * p ^ (-(17/12) : ℝ)) := by rw [a2]; gcongr
      _ = A * (1+K) * (2*r) ^ (5/12 : ℝ) * h^4 * p ^ (-(17/12) : ℝ) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have a1 : 1 ≤ h^6 / p := (one_le_div hp).2 hc.le
    have b1 : X ≤ (A * (1+K)) * (h ^ (11:ℝ) * p ^ (-2:ℝ)) := by
      refine h1.trans ?_
      have e1 : h ^ (11:ℝ) = h^11 := by rw [← Real.rpow_natCast]; norm_num
      have e2 : p ^ (-2:ℝ) = (p^2)⁻¹ := by rw [Real.rpow_neg hp.le, ← Real.rpow_natCast]; norm_num
      rw [e1, e2]
      calc A * h^5 * (1 + K * h^6 / p) / p ≤ A * h^5 * (h^6/p + K * (h^6 / p)) / p := by
            rw [mul_div_assoc K]; gcongr
        _ = _ := by field_simp
    have b2 : X ≤ F * (h ^ (-1:ℝ) * p ^ (-1:ℝ)) := by
      refine h2.trans_eq ?_
      rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp
    have e0 : X = X ^ (5/12 : ℝ) * X ^ (7/12 : ℝ) := by
      rcases hX.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by norm_num), zero_mul]
      · rw [← Real.rpow_add h]; norm_num
    have c1 := Real.rpow_le_rpow hX b1 (by norm_num : (0:ℝ) ≤ 5/12)
    have c2 := Real.rpow_le_rpow hX b2 (by norm_num : (0:ℝ) ≤ 7/12)
    rw [Real.mul_rpow (x := A * (1+K)) (by positivity) (by positivity),
      Real.mul_rpow (x := h ^ (11:ℝ)) (by positivity) (by positivity),
      ← Real.rpow_mul hh.le, ← Real.rpow_mul hp.le] at c1
    rw [Real.mul_rpow (x := F) (by positivity) (by positivity),
      Real.mul_rpow (x := h ^ (-1:ℝ)) (by positivity) (by positivity),
      ← Real.rpow_mul hh.le, ← Real.rpow_mul hp.le] at c2
    have e3 : h ^ (11 * (5/12) : ℝ) * h ^ (-1 * (7/12) : ℝ) = h^4 := by
      rw [← Real.rpow_add hh, ← Real.rpow_natCast]; norm_num
    have e4 : p ^ (-2 * (5/12) : ℝ) * p ^ (-1 * (7/12) : ℝ) = p ^ (-(17/12) : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    calc X = X ^ (5/12 : ℝ) * X ^ (7/12 : ℝ) := e0
      _ ≤ _ := mul_le_mul c1 c2 (by positivity) (by positivity)
      _ = (A * (1+K)) ^ (5/12 : ℝ) * F ^ (7/12 : ℝ) *
          (h ^ (11 * (5/12) : ℝ) * h ^ (-1 * (7/12) : ℝ)) *
          (p ^ (-2 * (5/12) : ℝ) * p ^ (-1 * (7/12) : ℝ)) := by ring
      _ = (A * (1+K)) ^ (5/12 : ℝ) * F ^ (7/12 : ℝ) * h^4 * p ^ (-(17/12) : ℝ) := by rw [e3, e4]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end NextOrder.Fourth.OV
