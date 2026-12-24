module

public import NextOrder.Short.Explicit
public import NextOrder.Fourth.DefsRods

/-!
# The explicit part for a flat smoother

Node M3 of `notes/plan4/PERIODIC.md`.  If the smoother `k` is `1` near `0`, the function
`g - 1_{e<0}` has no first moment, and its second moment is `0` for every `k` because it is odd.  So
the term of order `1` in `𝓛[-iu']` has the error `O(h⁴)` and no term with the variance, and
`𝓛[-iu']` is known up to `O(h⁴)`.

* `R3.vSm_eq_zero`, `R3.integral_sq_mul_gRem`: the moments.
* `R3.integral_gRem_flat`: `∫ n(λ)(λ-w)(g - 1_{e<0})((λ-w)/h) dλ = O(h⁴)`.
* `ord_TD_zero_flat`: the term of order `1`.
* `explicit_flat`: `𝓛[-iu']` up to `O(h⁴)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Asymptotics
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth

open Op Op.Expl Rods

variable {d : ℕ} {t₀ : ℝ} {k : ℝ → ℝ}

namespace R3

/-! ### Moments -/

/-- The variance of a flat smoother is `0`. -/
theorem vSm_eq_zero (hflat : ∀ᶠ t in 𝓝 0, k t = 1) : vSm k = 0 := by
  have h1 : k =ᶠ[𝓝 0] fun _ => (1 : ℝ) := hflat
  rw [vSm, h1.iteratedDeriv_eq, iteratedDeriv_const]
  simp

theorem gRem_neg (k : ℝ → ℝ) {e : ℝ} (he : e ≠ 0) : gRem k (-e) = -gRem k e := by
  rw [gRem, gRem, gSm_neg]
  rcases lt_or_gt_of_ne he with h | h
  · rw [indicator_of_notMem (by simpa using h.le), indicator_of_mem (by exact h), Pi.one_apply]
    ring
  · rw [indicator_of_mem (by simpa using h), indicator_of_notMem (by simpa using h.le),
      Pi.one_apply]
    ring

/-- The second moment vanishes for every smoother, because the function is odd. -/
theorem integral_sq_mul_gRem (k : ℝ → ℝ) : ∫ e, e ^ 2 * gRem k e = 0 := by
  have h := integral_neg_eq_self (fun e => e ^ 2 * gRem k e) (volume : Measure ℝ)
  have h1 : ∫ e, (-e) ^ 2 * gRem k (-e) = -∫ e, e ^ 2 * gRem k e := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with e he
    rw [gRem_neg k he]; ring
  rw [h1] at h
  linarith

/-- `∫ n(λ) (λ-w) (g - 1_{e<0})((λ-w)/h) dλ = O(h⁴)` for a flat smoother. -/
theorem integral_gRem_flat (hk : IsSmoother t₀ k) (hflat : ∀ᶠ t in 𝓝 0, k t = 1) :
    ∃ A, 0 ≤ A ∧ ∀ (ν : ℝ → ℝ) (a L w h : ℝ), Continuous ν →
      (∀ y, |ν y - ν w - a * (y - w)| ≤ L * |y - w| ^ 2) → 0 < h →
      |∫ y, ν y * ((y - w) * gRem k ((y - w) / h))| ≤ A * L * h ^ 4 := by
  have hi : ∀ n : ℕ, Integrable fun e => e ^ n * gRem k e := integrable_pow_mul_gSm_sub hk
  refine ⟨∫ e, |e ^ 3 * gRem k e|, integral_nonneg fun _ => abs_nonneg _,
    fun ν a L w h hν hl hh => ?_⟩
  rw [integral_comp_div _ w hh]
  have e1 : ∀ e, (w + h * e - w) / h = e := fun e => by field_simp; ring
  have m1 : ∫ e, e * gRem k e = 0 := by
    have : ∫ e, e * gRem k e = vSm k / 2 := integral_mul_gSm_sub hk
    rw [this, vSm_eq_zero hflat, zero_div]
  have hb : ∀ e, ‖(ν (w + h * e) - ν w - a * (h * e)) * (e * gRem k e)‖ ≤
      L * h ^ 2 * ‖e ^ 3 * gRem k e‖ := fun e => by
    have h2 := hl (w + h * e)
    rw [show w + h * e - w = h * e by ring, abs_mul h e, abs_of_pos hh] at h2
    rw [norm_mul]
    calc _ ≤ L * (h * |e|) ^ 2 * ‖e * gRem k e‖ := by gcongr; exact h2
      _ = _ := by rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs e]; ring
  have i3 : Integrable fun e => (ν (w + h * e) - ν w - a * (h * e)) * (e * gRem k e) := by
    refine Integrable.mono' ((hi 3).norm.const_mul (L * h ^ 2)) ?_ (.of_forall hb)
    exact (Measurable.mul (by fun_prop)
      (measurable_id.mul (measurable_gRem hk))).aestronglyMeasurable
  have i1 : Integrable fun e => ν w * (e * gRem k e) := by
    simpa only [pow_one] using (hi 1).const_mul (ν w)
  have i2 : Integrable fun e => a * h * (e ^ 2 * gRem k e) := (hi 2).const_mul _
  have i12 : Integrable fun e => ν w * (e * gRem k e) + a * h * (e ^ 2 * gRem k e) := i1.add i2
  have h3 : ∫ e, ν (w + h * e) * ((w + h * e - w) * gRem k ((w + h * e - w) / h)) =
      h * ∫ e, (ν (w + h * e) - ν w - a * (h * e)) * (e * gRem k e) := by
    have h4 : ∫ e, (ν (w + h * e) - ν w - a * (h * e)) * (e * gRem k e) =
        ∫ e, ((ν (w + h * e) - ν w - a * (h * e)) * (e * gRem k e) +
          (ν w * (e * gRem k e) + a * h * (e ^ 2 * gRem k e))) := by
      rw [integral_add i3 i12, integral_add i1 i2, integral_const_mul, integral_const_mul,
        m1, integral_sq_mul_gRem]
      ring
    rw [h4, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun e => ?_)
    dsimp only
    rw [e1]; ring
  rw [h3, abs_mul, abs_mul, abs_of_pos hh]
  calc h * (h * |∫ e, (ν (w + h * e) - ν w - a * (h * e)) * (e * gRem k e)|) ≤
        h * (h * ∫ e, L * h ^ 2 * ‖e ^ 3 * gRem k e‖) := by
        gcongr
        exact norm_integral_le_of_norm_le ((hi 3).norm.const_mul (L * h ^ 2)) (.of_forall hb)
    _ = _ := by rw [integral_const_mul]; simp only [Real.norm_eq_abs]; ring

/-- Taylor's formula of order one with a uniform constant. -/
theorem exists_taylor {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν) (hc : HasCompactSupport ν) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y w, |ν y - ν w - deriv ν w * (y - w)| ≤ L * |y - w| ^ 2 := by
  have h1 := contDiff_infty_iff_deriv.1 hν
  obtain ⟨L, hL⟩ := h1.2.lipschitzWith_of_hasCompactSupport hc.deriv (by simp)
  refine ⟨L, L.2, fun y w => ?_⟩
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun z : ℝ => ν z - deriv ν w * z) (f' := fun z => deriv ν z - deriv ν w)
    (s := uIcc w y) (x := w) (y := y) (C := L * |y - w|)
    (fun z hz => ((h1.1 z).hasDerivAt.sub
      (by simpa using (hasDerivAt_id z).const_mul (deriv ν w))).hasDerivWithinAt)
    (fun z hz => (hL.norm_sub_le z w).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) L.2))
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
  refine le_of_eq_of_le (congrArg abs ?_) (h2.trans_eq ?_) <;> ring

end R3

/-! ### The term of order `1` -/

/-- **M3.**  `𝓛[-iu₀'] = -(2/(d+2)) |B₁| u^{1+d/2} + O(h⁴)` for a flat smoother. -/
theorem Rods.ord_TD_zero_flat {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} (χ : 𝓢(Pos d, ℂ)) {φ : ℝ → ℝ}
    (hk : IsSmoother t₀ k) (hv : 0 < v₀) (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ)
    (hm : IsSymbol B K m) (hχ : IsCut K χ) (hd : 1 ≤ d) (hflat : ∀ᶠ t in 𝓝 0, k t = 1) :
    (fun q : Op.Expl.Par K v₀ => TD hk hm.cb χ q 0 χ -
      ((-(2 / (d + 2)) * volB d * q.u ^ (1 + d / 2 : ℝ) : ℝ) : ℂ)) =O[⊤] fun q => q.h ^ 4 := by
  have h1 := leading_split (χ := χ) hk hv hK hφ hm hχ hd (E := fun y => y) continuous_id
    (fun y => by linarith [abs_nonneg y]) 4
  obtain ⟨A, hA, h2⟩ := R3.integral_gRem_flat hk hflat
  have hs := contDiff_nW d hφ.smooth hφ.supp 0
  obtain ⟨L, hL0, hL⟩ := R3.exists_taylor hs (hasCompactSupport_nW d hφ.compact 0)
  have h3 : (fun q : Op.Expl.Par K v₀ => ((∫ y, nW d φ 0 y * ((y - q.u) *
      gRem k ((y - q.u) / q.h)) : ℝ) : ℂ)) =O[⊤] fun q => q.h ^ 4 :=
    isBigO_of_le (A * L) fun q => by
      rw [Complex.norm_real]
      exact h2 _ _ L q.u q.h hs.continuous (fun y => hL y _) q.pos
  refine (h1.add h3).congr_left fun q => ?_
  rw [integral_ball_sub hd (hv.trans_le q.lo), TD_zero]
  push_cast; ring

/-- The functional `𝓛` of the explicit part of the energy, up to `O(h⁴)`, for a flat smoother. -/
theorem Rods.explicit_flat {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)}
    (hF : IsFrame B K v₀ t₀ m χ k) (hflat : ∀ᶠ t in 𝓝 0, k t = 1) (hd : 1 ≤ d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      ‖Lam k h (fun s => -I * deriv (uAns m χ U h x) s) -
        (-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) - h ^ 2 * (lapl U x / 6 * dos d (U x) +
          ‖gradient U x‖ ^ 2 / 12 * dos' d (U x)) : ℝ)‖ ≤ A * h ^ 4 := by
  by_cases hvK : v₀ ≤ K ^ 2 - 1
  swap
  · exact ⟨0, le_rfl, fun U hU => absurd ((hU.lower 0).trans (hU.upper 0)) hvK⟩
  obtain ⟨φ, hφ⟩ := exists_energyCut hF.hv hvK
  obtain ⟨hk, hv, hK, hm, hχ⟩ := (⟨hF.hk, hF.hv, hF.hK, hF.hm, hF.hχ⟩ :
    IsSmoother t₀ k ∧ 0 < v₀ ∧ 0 < K ∧ IsSymbol B K m ∧ IsCut K χ)
  let ι := PU d B K v₀
  have zD : ∀ j p, ‖p‖ < K → Dj j χ p = 0 := fun j p hp =>
    Dj_eq_zero χ (fun p hp => hχ.one p hp.le) j hp
  have zDD : ∀ j l p, ‖p‖ < K → Dj j (Dj l χ) p = 0 := fun j l p hp =>
    Dj_eq_zero _ (zD l) j hp
  have zMD : ∀ j l p, ‖p‖ < K → Mj m j (Dj l χ) p = 0 := fun j l p hp => by
    rw [Mj_apply hm.cb, zD l p hp, mul_zero]
  have oD := fun j => ord_zero (χ := χ) (v₀ := v₀) hk hv hm (zD j)
  have oDD := fun j l => ord_zero (χ := χ) (v₀ := v₀) hk hv hm (zDD j l)
  have oMD := fun j l => ord_zero (χ := χ) (v₀ := v₀) hk hv hm (zMD j l)
  have oM := ord_M χ hk hv hK hφ hm hχ
  have oDM := ord_DM χ hk hv hK hφ hm hχ hd
  have oMM := ord_MM χ hk hv hK hφ hm hχ hd
  have c2 := isBigO_comb (N := 2) isBigO_grad isBigO_hess
    (isBigO_pull (d := d) (B := B) (ord_TD_zero_flat χ hk hv hK hφ hm hχ hd hflat))
    (fun j => isBigO_pull (d := d) (B := B) (oD j 0 3).2)
    (fun j => isBigO_pull (d := d) (B := B) (oM j 0 3).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oDD j l 0 2).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oDD j l 1 2).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oDM j l).2.2.1)
    (fun j l => isBigO_pull (d := d) (B := B) (oDM j l).2.2.2)
    (fun j l => isBigO_pull (d := d) (B := B) (oMD j l 1 2).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oMD j l 2 2).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oMM j l).2.2.1)
    (fun j l => isBigO_pull (d := d) (B := B) (oMM j l).2.2.2)
  obtain ⟨A₂, h2⟩ := isBigO_top.1 c2
  refine ⟨|A₂|, abs_nonneg _, fun U hU h hh hh1 x => ?_⟩
  let q : ι := ⟨U, x, h, hU, hh, hh1⟩
  have h2' := h2 q
  rw [Real.norm_of_nonneg (pow_pos q.pos _).le] at h2'
  have e1 : Lam k h (fun s => -I * deriv (uAns m χ U h x) s) = LamD hk hh
      (uComb hm.cb χ (U x) h (fun j => pd j U x) (fun j l => pd j (pd l U) x)) := by
    rw [uAns_eq hm.cb]; rfl
  have e2 : ((-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) - h ^ 2 * (lapl U x / 6 *
        dos d (U x) + ‖gradient U x‖ ^ 2 / 12 * dos' d (U x)) : ℝ) : ℂ) =
      ((-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) : ℝ) : ℂ) + (h : ℂ) ^ 2 *
        (-(∑ j, ((pd j (pd j U) x : ℝ) : ℂ)) / 6 * (dos d (U x) : ℂ) -
          (∑ j, ((pd j U x : ℝ) : ℂ) ^ 2) / 12 * (dos' d (U x) : ℂ)) := by
    have e3 : ‖gradient U x‖ ^ 2 = ∑ j, pd j U x ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by rw [gradient_coord, Real.norm_eq_abs, sq_abs]
    rw [e3, lapl]
    push_cast; ring
  rw [e1, map_uComb, e2, comb_sub]
  exact h2'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end NextOrder.Fourth
