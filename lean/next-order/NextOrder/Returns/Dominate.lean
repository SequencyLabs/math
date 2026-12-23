module

public import NextOrder.Returns.Input
public import NextOrder.Returns.Times

/-!
# Domination in the distance from the energy surface (node DOM of RETURNS)

`Ret.dominate`: `r^{d-1} |F_h(x,rζ)| ≤ A(1+|u|)⁻²` for `r = √W(x) + √h u > 0` and `0 < h ≤ 1`.  The
decay in the energy (`Ret.packet_decay`) and the integral over the time (`Ret.time_integral`) give
`|F_h| ≤ A(1 + |E|/√h)^{-(d+2)}(1+r)^{-(d+3)}`, `E = m(rζ) - W(x)`, and
`(1 + |E|/√h)(1+r) ≥ min(1,√v₀)(1+|u|)` (`Ret.energy_lower`).  No smallness of `√h|u|` is needed.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-- The energy grows at least like the distance `√h|u|` from the energy surface. -/
theorem energy_lower {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {h : ℝ} (hh : 0 < h) (x : Pos d)
    {p : Pos d} {u : ℝ} (hp : ‖p‖ = √(W x) + √h * u) :
    min 1 √v₀ * (1 + |u|) ≤ (1 + |C.m p - W x| / √h) * (1 + ‖p‖) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hv := hW.v₀_pos
  have hl := hW.lower x
  have hub := hW.upper x
  have hg := C.gap
  have hW0 : 0 < W x := hv.trans_le hl
  have hw2 : √(W x) ^ 2 = W x := Real.sq_sqrt hW0.le
  have hwv : √v₀ ≤ √(W x) := Real.sqrt_le_sqrt hl
  have hv0 : 0 < √v₀ := Real.sqrt_pos.2 hv
  have hp0 := norm_nonneg p
  have hu0 := abs_nonneg u
  have hE0 : 0 ≤ |C.m p - W x| / √h := by positivity
  rcases le_or_gt ‖p‖ C.K with hpK | hpK
  · -- `m = |p|²`
    have h1 : √v₀ * |u| ≤ |C.m p - W x| / √h := by
      rw [le_div_iff₀ hs, C.m_eq p hpK]
      have h2 : ‖p‖ ^ 2 - W x = (√h * u) * (‖p‖ + √(W x)) := by
        have : √h * u = ‖p‖ - √(W x) := by rw [hp]; ring
        rw [this]; linear_combination hw2
      rw [h2, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (by positivity : 0 < ‖p‖ + √(W x))]
      calc √v₀ * |u| * √h = √h * |u| * √v₀ := by ring
        _ ≤ √h * |u| * (‖p‖ + √(W x)) := by gcongr; linarith
    calc min 1 √v₀ * (1 + |u|) = min 1 √v₀ * 1 + min 1 √v₀ * |u| := by ring
      _ ≤ 1 * 1 + √v₀ * |u| := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ ≤ 1 + |C.m p - W x| / √h := by linarith
      _ ≤ (1 + |C.m p - W x| / √h) * (1 + ‖p‖) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  · -- outside the ball the energy is at least `1`, and `√h|u| ≤ |p|`
    have h1 : 1 ≤ C.m p - W x := by have := C.m_ge p hpK.le; linarith
    have h2 : √(W x) < ‖p‖ := by
      refine lt_trans ?_ hpK
      rw [Real.sqrt_lt' C.K_pos]; linarith
    have h3 : 0 < u := by
      by_contra hcon
      nlinarith [mul_nonneg hs.le (neg_nonneg.2 (not_lt.1 hcon))]
    have h4 : |u| ≤ ‖p‖ / √h := by
      rw [le_div_iff₀ hs, abs_of_pos h3]
      nlinarith [Real.sqrt_nonneg (W x)]
    have h5 : ‖p‖ / √h ≤ |C.m p - W x| / √h * ‖p‖ := by
      rw [div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left hp0 (h1.trans (le_abs_self _))
    calc min 1 √v₀ * (1 + |u|) ≤ 1 * (1 + |u|) := by gcongr; exact min_le_left _ _
      _ ≤ 1 + |C.m p - W x| / √h * ‖p‖ := by linarith
      _ ≤ (1 + |C.m p - W x| / √h) * (1 + ‖p‖) := by nlinarith

/-- DOM.  From `Ret.packet_decay` and TIMES.  The compact support of `f₂` is not used. -/
theorem dominate {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    (_hf₂ : HasCompactSupport f₂) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ A, ∀ h, 0 < h → h ≤ 1 → ∀ (x : Pos d) (ζ : Sph d) (u : ℝ), 0 < √(W x) + √h * u →
      (√(W x) + √h * u) ^ (d - 1) *
        ‖Fh C.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))‖ ≤ A * ((1 + |u|) ^ 2)⁻¹ := by
  -- the support of `w`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t, M ≤ |t| → w t = 0 := by
    obtain ⟨M, hM⟩ := hwc.isCompact.isBounded.subset_ball 0
    refine ⟨M, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have := mem_ball_zero_iff.1 (hM h)
    rw [Real.norm_eq_abs] at this
    linarith
  obtain ⟨A₁, hA₁, key⟩ := packet_decay C hW (d + 3) 2 f₁ f₂ hw M hM
  obtain ⟨A₂, hA₂⟩ := time_integral C hW M
  have hc : 0 < min 1 √v₀ := lt_min one_pos (Real.sqrt_pos.2 hW.v₀_pos)
  refine ⟨A₁ * |A₂| * ((min 1 √v₀) ^ 2)⁻¹, fun h hh hh1 x ζ u hr => ?_⟩
  set r := √(W x) + √h * u with hrdef
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hζ : ‖(ζ : Pos d)‖ = 1 := mem_sphere_zero_iff_norm.1 ζ.2
  have hrζ : ‖r • (ζ : Pos d)‖ = r := by rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]
  have h1 := key h hh hh1 x (x, r • (ζ : Pos d))
  have h2 := hA₂ h hh hh1 x (x, r • (ζ : Pos d))
  have h3 := energy_lower C hW hh x (hrζ.trans hrdef)
  simp only [hrζ] at h1 h2 h3
  set E := |C.m (r • (ζ : Pos d)) - W x| / √h with hE
  have hE0 : 0 ≤ E := by positivity
  -- reversal of the time
  have h4 : ∫ s in Icc (-M) M,
      ((1 + ‖x - (flowM C.m W (-s) (x, r • (ζ : Pos d))).1‖ / √h) ^ 2)⁻¹ =
      ∫ s in Icc (-M) M, ((1 + ‖x - (flowM C.m W s (x, r • (ζ : Pos d))).1‖ / √h) ^ 2)⁻¹ := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun s => ((1 + ‖x - (flowM C.m W s (x, r • (ζ : Pos d))).1‖ / √h) ^ 2)⁻¹) (Icc (-M) M)
    rw [← this]
    congr 2
    simp
  rw [h4] at h1
  -- the powers of `h`
  have h5 : ‖Fh C.m W V f₁ f₂ w h x (r • (ζ : Pos d))‖ = (√h)⁻¹ * (h ^ (d / 4 : ℝ) *
      ‖∫ t : ℝ, w t * ⟪pt h x f₁, Ug h C.m (fun x => W x + h * V x) t
        (pkf h (x, r • (ζ : Pos d)) f₂ (gau0 0))⟫_ℂ‖) := by
    rw [Fh, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_add hh,
      Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow, mul_assoc]
  have h6 : ‖Fh C.m W V f₁ f₂ w h x (r • (ζ : Pos d))‖ ≤
      A₁ * |A₂| * ((1 + E) ^ (d + 2))⁻¹ * ((1 + r) ^ (d + 3))⁻¹ := by
    rw [h5]
    calc _ ≤ (√h)⁻¹ * (A₁ * ((1 + E) ^ (d + 3))⁻¹ * ((1 + r) ^ (d + 3))⁻¹ *
          (|A₂| * √h * (1 + E))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          gcongr
          exact h2.trans (by gcongr; exact le_abs_self _)
      _ = A₁ * |A₂| * ((1 + E) ^ (d + 2))⁻¹ * ((1 + r) ^ (d + 3))⁻¹ := by
          rw [show d + 3 = (d + 2) + 1 from rfl, pow_succ (1 + E)]
          field_simp
  have h7 : r ^ (d - 1) * ((1 + r) ^ (d + 3))⁻¹ ≤ ((1 + r) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    calc r ^ (d - 1) * (1 + r) ^ 2 ≤ (1 + r) ^ (d - 1) * (1 + r) ^ 2 := by gcongr; linarith
      _ = (1 + r) ^ (d - 1 + 2) := (pow_add _ _ _).symm
      _ ≤ (1 + r) ^ (d + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  have h8 : ((1 + E) ^ (d + 2))⁻¹ ≤ ((1 + E) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  calc r ^ (d - 1) * ‖Fh C.m W V f₁ f₂ w h x (r • (ζ : Pos d))‖
      ≤ r ^ (d - 1) * (A₁ * |A₂| * ((1 + E) ^ (d + 2))⁻¹ * ((1 + r) ^ (d + 3))⁻¹) := by gcongr
    _ = A₁ * |A₂| * (((1 + E) ^ (d + 2))⁻¹ * (r ^ (d - 1) * ((1 + r) ^ (d + 3))⁻¹)) := by ring
    _ ≤ A₁ * |A₂| * (((1 + E) ^ 2)⁻¹ * ((1 + r) ^ 2)⁻¹) := by gcongr
    _ = A₁ * |A₂| * (((1 + E) * (1 + r)) ^ 2)⁻¹ := by rw [mul_pow, mul_inv]
    _ ≤ A₁ * |A₂| * ((min 1 √v₀ * (1 + |u|)) ^ 2)⁻¹ := by gcongr
    _ = A₁ * |A₂| * ((min 1 √v₀) ^ 2)⁻¹ * ((1 + |u|) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv]; ring

end Ret

end NextOrder
