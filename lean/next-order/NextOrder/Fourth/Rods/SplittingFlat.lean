module

public import NextOrder.Short.Splitting
public import NextOrder.Fourth.Stub.R2

/-!
# The energy is `𝓛` of the explicit part, up to `O(h^{15/4})`

Node M2 of `notes/plan4/PERIODIC.md`.  The ansatz has a third term `v₃`, which is odd in the
momentum.  So it does not change the explicit part `u = uAns`, but the error of the equation is now
`O(h⁴(1+|s|)⁹)`.  The proof is the one of `Op.splitting`, for the energy only, with the cut-off time
`S = h^{-1/44}` and the power `N = 165`.

* `R3.norm_Lam_small`: if `w = O(h⁴(1+|s|)^{10})`, `w(s) - w(-s) = O(s)` for `s ≤ 1`, and the part
  of the times `|s| ≥ S` is `O(S^{-165})`, then `𝓛[w] = O(h^{15/4})`.
* `R3.integral_mul_odd`: `∫ χ f e^{is(m-c)} = 0` for odd `f` and even `χ`, `m`.
* `splitting_flat`: `eneSm = 𝓛[-iu'] + O(h^{15/4})`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth

open Op Op.Split

variable {d : ℕ}

namespace R3

/-- The interpolation between `O(s)` and `O(h⁴)`. -/
theorem interp {x Q s h : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hh : 0 < h) (h1 : x ≤ Q * s)
    (h2 : x ≤ Q * h ^ 4) : x ≤ s * (Q * h ^ (15 / 4 : ℝ) * s ^ (-(15 / 16) : ℝ)) := by
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_left (hx.trans h1) hs
  calc x = x ^ (1 / 16 : ℝ) * x ^ (15 / 16 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]; norm_num
    _ ≤ (Q * s) ^ (1 / 16 : ℝ) * (Q * h ^ 4) ^ (15 / 16 : ℝ) := by gcongr
    _ = (Q ^ (1 / 16 : ℝ) * Q ^ (15 / 16 : ℝ)) * s ^ (1 / 16 : ℝ) * (h ^ 4) ^ (15 / 16 : ℝ) := by
        rw [Real.mul_rpow hQ hs.le, Real.mul_rpow hQ (by positivity)]; ring
    _ = _ := by
        rw [← Real.rpow_add_of_nonneg hQ (by norm_num) (by norm_num), ← Real.rpow_natCast h 4,
          ← Real.rpow_mul hh.le]
        have e : s ^ (1 / 16 : ℝ) = s * s ^ (-(15 / 16) : ℝ) := by
          rw [← Real.rpow_one_add' hs.le (by norm_num)]; norm_num
        rw [e]
        norm_num
        ring

/-- **The remainder is small.**  If `w = O(h⁴(1+|s|)^{10})`, `w(s) - w(-s) = O(s)` for `s ≤ 1`, and
the part of the times `|s| ≥ S = h^{-1/44}` is `O(S^{-165})`, then `𝓛[w] = O(h^{15/4})`. -/
theorem norm_Lam_small {t₀ : ℝ} {k wc : ℝ → ℝ} (hk : IsSmoother t₀ k) (hwc : IsWin wc) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ (w : ℝ → ℂ), Continuous w → LamInt k h w → ∀ Q, 0 ≤ Q →
      (∀ s, ‖w s‖ ≤ Q * h ^ 4 * (1 + |s|) ^ 10) →
      (∀ s, 0 < s → s ≤ 1 → ‖w s - w (-s)‖ ≤ Q * s) →
      ‖med k wc h (h ^ (-(1 / 44) : ℝ)) w‖ ≤ Q * ((h ^ (-(1 / 44) : ℝ)) ^ 165)⁻¹ →
      ‖Lam k h w‖ ≤ A * Q * h ^ (15 / 4 : ℝ) := by
  obtain ⟨A, hA, hLS⟩ := norm_LamS_le hk hwc.smooth.continuous hwc.zero
  refine ⟨1 + A * (2048 * 16 + 4 * 3 ^ 10) + ‖(2 * Real.pi * I : ℂ)⁻¹‖, by positivity,
    fun h hh hh1 w hw hwi Q hQ h1 h2 h3 => ?_⟩
  set S := h ^ (-(1 / 44) : ℝ) with hSdef
  have hS1 : 1 ≤ S := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by norm_num)
  have hS : 0 < S := by positivity
  have hS165 : (S ^ 165)⁻¹ = h ^ (15 / 4 : ℝ) := by
    rw [hSdef, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_neg hh.le]; norm_num
  have hS11 : h ^ 4 * S ^ 11 = h ^ (15 / 4 : ℝ) := by
    rw [hSdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      ← Real.rpow_add hh]; norm_num
  have hh3 : h ^ 4 ≤ h ^ (15 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  rw [Lam_split hk hwc.smooth.continuous hwc.even hwc.one hh hS hw hwi]
  let b₁ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun s =>
    2048 * Q * h ^ (15 / 4 : ℝ) * s ^ (-(15 / 16) : ℝ)
  have hi1 : IntegrableOn (fun s : ℝ => 2048 * Q * h ^ (15 / 4 : ℝ) * s ^ (-(15 / 16) : ℝ))
      (Ioc 0 1) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
  have hb1 : Integrable b₁ := (integrable_indicator_iff measurableSet_Ioc).2 hi1
  have hcI : IntegrableOn (fun _ : ℝ => 2 * Q * h ^ 4 * (3 * S) ^ 10) (Ioc 0 (2 * S)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h4 := hLS h S hS w (fun s => b₁ s + 2 * Q * h ^ 4 * (3 * S) ^ 10)
    (hb1.integrableOn.add hcI) fun s hs => by
      obtain ⟨hs0, hs1⟩ := hs
      have e1 : ‖w s - w (-s)‖ ≤ 2 * Q * h ^ 4 * (1 + s) ^ 10 := by
        refine (norm_sub_le _ _).trans ?_
        have a1 := h1 s
        have a2 := h1 (-s)
        rw [abs_neg] at a2
        rw [abs_of_pos hs0] at a1 a2
        linarith
      have hb0 : 0 ≤ 2 * Q * h ^ 4 * (3 * S) ^ 10 := by positivity
      rcases le_or_gt s 1 with h5 | h5
      · have e2 : ‖w s - w (-s)‖ ≤ 2048 * Q * h ^ 4 := by
          refine e1.trans ?_
          calc 2 * Q * h ^ 4 * (1 + s) ^ 10 ≤ 2 * Q * h ^ 4 * (1 + 1) ^ 10 := by gcongr
            _ = _ := by ring
        have e3 := interp (norm_nonneg _) hs0 hh ((h2 s hs0 h5).trans (by nlinarith)) e2
        refine e3.trans ?_
        gcongr
        simp only [b₁]
        rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs0, h5⟩)]
        linarith
      · have e4 : b₁ s = 0 := indicator_of_notMem (fun h6 : s ∈ Ioc (0 : ℝ) 1 => h5.not_ge h6.2) _
        rw [e4, zero_add]
        refine e1.trans ?_
        calc 2 * Q * h ^ 4 * (1 + s) ^ 10 ≤ 2 * Q * h ^ 4 * (3 * S) ^ 10 := by gcongr; linarith
          _ ≤ _ := le_mul_of_one_le_left hb0 h5.le
  have h5 : ∫ s in Ioc 0 (2 * S), (b₁ s + 2 * Q * h ^ 4 * (3 * S) ^ 10) ≤
      (2048 * 16 + 4 * 3 ^ 10) * Q * h ^ (15 / 4 : ℝ) := by
    rw [integral_add hb1.integrableOn hcI, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (by linarith)), integral_const_mul,
      setIntegral_const, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (.inl (by norm_num)), Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, ← hS11]
    have : ((1 : ℝ) ^ (-(15 / 16) + 1 : ℝ) - 0 ^ (-(15 / 16) + 1 : ℝ)) / (-(15 / 16) + 1) = 16 := by
      rw [Real.zero_rpow (by norm_num)]; norm_num
    rw [this]
    exact le_of_eq (by ring)
  have h6 : ‖w 0‖ ≤ Q * h ^ (15 / 4 : ℝ) := (h1 0).trans (by simpa using by gcongr)
  have h7 : 0 ≤ Q * h ^ (15 / 4 : ℝ) := by positivity
  rw [hS165] at h3
  calc _ ≤ ‖LamS k wc h S w‖ + ‖(2 * Real.pi * I : ℂ)⁻¹‖ * ‖med k wc h S w‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul]; rfl
    _ ≤ (‖w 0‖ / 2 + A * ((2048 * 16 + 4 * 3 ^ 10) * Q * h ^ (15 / 4 : ℝ))) +
        ‖(2 * Real.pi * I : ℂ)⁻¹‖ * (Q * h ^ (15 / 4 : ℝ)) := by
        gcongr
        exact h4.trans (by gcongr)
    _ ≤ _ := by linarith

/-- Odd functions do not contribute. -/
theorem integral_mul_odd {m : Pos d → ℝ} (hme : ∀ p, m (-p) = m p) {χ v : 𝓢(Pos d, ℂ)}
    (hχ : ∀ p, χ (-p) = χ p) (hv : ∀ p, v (-p) = -v p) (c s : ℝ) :
    ∫ p, χ p * v p * cexp (I * ((s * (m p - c) : ℝ) : ℂ)) = 0 := by
  have h := integral_neg_eq_self
    (fun p => χ p * v p * cexp (I * ((s * (m p - c) : ℝ) : ℂ))) (volume : Measure (Pos d))
  simp only [hme, hχ, hv, mul_neg, neg_mul, integral_neg] at h
  exact self_eq_neg.1 h.symm

/-- The new ansatz: the third term is odd, so the explicit part does not change. -/
theorem uAns_eq_inner {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p)
    {χ v : 𝓢(Pos d, ℂ)} (hχr : ∀ p, conj (χ p) = χ p) (hχ : ∀ p, χ (-p) = χ p)
    (hv : ∀ p, v (-p) = -v p) (U : Pos d → ℝ) {h : ℝ} (hh : 0 < h) (x : Pos d) (s : ℝ) (z : ℂ) :
    uAns m χ U h x s = ((2 * Real.pi * h) ^ d : ℝ) *
      ⟪pt h x χ, prop (ham h m fun _ => U x) s (pt h x (wAns m χ U h x s + z • v))⟫_ℂ := by
  rw [inner_pt_prop_const hm hh, uAns]
  have h1 := integrable_osc (c := U x) hm.smooth.continuous
    (integrable_pf χ (wAns m χ U h x s)) s
  have h2 := (integrable_osc (c := U x) hm.smooth.continuous (integrable_pf χ v) s).const_mul z
  have h3 := integral_mul_odd hme hχ hv (U x) s
  simp only [pf] at h1 h2
  rw [← add_zero (∫ p, _), ← mul_zero z, ← h3, ← integral_const_mul, ← integral_add h1 h2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [hχr, add_apply, smul_apply, smul_eq_mul]
  ring

end R3

/-- **M2.**  The energy density is `𝓛` of the explicit part up to `O(h^{15/4})`, if `m` and `χ` are
even. -/
theorem Rods.splitting_flat {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {k : ℝ → ℝ}
    (hF : IsFrame B K v₀ t₀ m χ k) (hme : ∀ p, m (-p) = m p) (hχ : ∀ p, χ (-p) = χ p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      ‖(eneSm k m χ U h x : ℂ) -
        Lam k h (fun s => -I * deriv (uAns m χ U h x) s)‖ ≤ A * h ^ (15 / 4 : ℝ) := by
  have hB := hF.hm.cb.nonneg zero_le_one 0
  obtain ⟨wc, hwc⟩ := exists_isWin
  obtain ⟨A₀, hA₀, hsmall⟩ := R3.norm_Lam_small hF.hk hwc
  obtain ⟨A₁, hA₁, hex⟩ := explicit_part hF hwc 165
  obtain ⟨A₃, hA₃, hm1⟩ := norm_med_mel hF hwc χ 0 1 165
  obtain ⟨v₃, hodd, hv0, A₄, hA₄, hans⟩ := Rods.ansatz_third_hasDerivAt hF.hm.cb hme χ hχ
  set c := √((∫ p, ‖χ p‖ ^ 2) / (2 * Real.pi) ^ d)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  set Γ₀ : ℝ := (2 * Real.pi) ^ d
  have hΓ₀ : 0 ≤ Γ₀ := by positivity
  let Q : ℝ := Γ₀ * c * (2 * B 0 * A₄ + A₄) + (A₃ + A₁) + 8 * Γ₀ * c ^ 2 * B 0 ^ 2
  have hQ : 0 ≤ Q := by positivity
  refine ⟨A₀ * Q, by positivity, fun U hU h hh hh1 x => ?_⟩
  obtain ⟨-, he1, he2, he3, he4⟩ := hex U hU h hh hh1 x
  set H := ham h m U
  have hH : IsSelfAdjoint H := isSelfAdjoint_ham h m U
  set e := pt h x χ
  set Γ : ℝ := (2 * Real.pi * h) ^ d
  have hΓ : 0 ≤ Γ := by positivity
  set η := h ^ (-(d / 2 : ℝ))
  have hη : 0 ≤ η := by positivity
  have hne : ‖e‖ = c * η := norm_pt_eq hh x χ
  have hΓη : Γ * (η * η) = Γ₀ := gamma_mul hh
  have hS1 : 1 ≤ h ^ (-(1 / 44) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by norm_num)
  have hS0 : 0 < h ^ (-(1 / 44) : ℝ) := by positivity
  -- the exact function
  have hcu := continuous_mel (m := m) χ χ U h x 1
  have hene : (eneSm k m χ U h x : ℂ) = Lam k h (mel m χ χ U h x 1) := by
    rw [eneSm, Complex.ofReal_mul, dens_mul_gSm hF.hk hh hH, ← Lam_const_mul]
    exact congrArg (Lam k h) (funext fun s => by rw [mel, pow_one, ← apply_prop_apply])
  -- the ansatz with three terms
  obtain ⟨r, hr, hrb⟩ := hans U hU.cb x h hh hh1
  set ψ : ℝ → L2 d := fun s => prop (ham h m fun _ => U x) s
    (pt h x (wAns m χ U h x s + (h ^ 3 : ℂ) • v₃ U x s)) with hψdef
  have hr' : ∀ s, HasDerivAt ψ (I • H (ψ s) + r s) s := hr
  have hψ0 : ψ 0 = e := by
    simp only [hψdef, prop_zero, one_apply_eq_self, hv0, smul_zero, add_zero, Free.wAns_zero, e]
  have hψ : ∀ s, uAns m χ U h x s = Γ * ⟪e, ψ s⟫_ℂ := fun s =>
    R3.uAns_eq_inner hF.hm.cb hme hF.hχ.real hχ (hodd U x s) U hh x s _
  have hψ' : ∀ s, eAns m χ U h x s = Γ * ⟪e, H (ψ s) - I • r s⟫_ℂ := fun s => by
    have h1 := (((innerSL ℂ e).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hr' s)).const_mul
      (Γ : ℂ)
    have h2 : HasDerivAt (uAns m χ U h x) (Γ * ⟪e, I • H (ψ s) + r s⟫_ℂ) s := by
      rw [funext hψ]; exact h1
    rw [eAns, h2.deriv, inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right]
    linear_combination (-(Γ : ℂ) * ⟪e, H (ψ s)⟫_ℂ) * I_mul_I
  have herr' : ∀ s, ‖prop H s e - ψ s‖ ≤ A₄ * h ^ 4 * |s| * (1 + |s|) ^ 9 * η := fun s => by
    have h4 := duhamel_error hH hr' (s := s) (M := A₄ * h ^ 4 * (1 + |s|) ^ 9 * η)
      fun σ hσ => (hrb σ).trans (by gcongr)
    rw [hψ0] at h4
    exact h4.trans (le_of_eq (by ring))
  have hΓe : ∀ y : ℝ, Γ * (‖e‖ * (y * η)) = Γ₀ * c * y := fun y => by
    rw [hne, ← hΓη]; ring
  have hin : ∀ (u : L2 d) (y : ℝ), ‖u‖ ≤ y * η → ‖(Γ : ℂ) * ⟪e, u⟫_ℂ‖ ≤ Γ₀ * c * y :=
    fun u y hy => by
      rw [← hΓe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΓ]
      gcongr
      exact (norm_inner_le_norm _ _).trans (by gcongr)
  have hρE : ∀ s, ‖mel m χ χ U h x 1 s - eAns m χ U h x s‖ ≤
      Γ₀ * c * ((2 * B 0 * A₄ + A₄) * h ^ 4 * (1 + |s|) ^ 10) := fun s => by
    rw [hψ', mel, pow_one, ← apply_prop_apply, ← mul_sub, ← inner_sub_right]
    refine hin _ _ ?_
    have e1 : H (prop H s e) - (H (ψ s) - I • r s) = H (prop H s e - ψ s) + I • r s := by
      rw [map_sub]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have a1 : ‖H (prop H s e - ψ s)‖ ≤ 2 * B 0 * (A₄ * h ^ 4 * |s| * (1 + |s|) ^ 9 * η) :=
      (norm_ham_apply_le hF.hm.cb hU.cb h _).trans (by gcongr; exact herr' s)
    have hs0 := abs_nonneg s
    have a2 : |s| * (1 + |s|) ^ 9 ≤ (1 + |s|) ^ 10 := by
      rw [pow_succ' _ 9]; gcongr; linarith
    have a3 : (1 + |s|) ^ 9 ≤ (1 + |s|) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc _ ≤ 2 * B 0 * A₄ * h ^ 4 * (|s| * (1 + |s|) ^ 9) * η +
          A₄ * h ^ 4 * (1 + |s|) ^ 9 * η := add_le_add (a1.trans_eq (by ring)) (hrb s)
      _ ≤ 2 * B 0 * A₄ * h ^ 4 * (1 + |s|) ^ 10 * η + A₄ * h ^ 4 * (1 + |s|) ^ 10 * η := by gcongr
      _ = _ := by ring
  rw [hene]
  change ‖_ - Lam k h (eAns m χ U h x)‖ ≤ _
  rw [← Lam_sub (lamInt_mel hF.hk hh χ χ U x 1) he2]
  refine hsmall h hh hh1 (fun s => mel m χ χ U h x 1 s - eAns m χ U h x s) (hcu.sub he1)
    ((lamInt_mel hF.hk hh χ χ U x 1).sub he2) Q hQ (fun s => ?_) (fun s hs hs1 => ?_) ?_
  · refine (hρE s).trans ?_
    calc _ = Γ₀ * c * (2 * B 0 * A₄ + A₄) * h ^ 4 * (1 + |s|) ^ 10 := by ring
      _ ≤ Q * h ^ 4 * (1 + |s|) ^ 10 := by
          gcongr
          have : 0 ≤ (A₃ + A₁) + 8 * Γ₀ * c ^ 2 * B 0 ^ 2 := by positivity
          simp only [Q]; linarith
  · have b1 : ‖mel m χ χ U h x 1 s - mel m χ χ U h x 1 (-s)‖ ≤ 8 * Γ₀ * c ^ 2 * B 0 ^ 2 * s := by
      have a1 : ‖H (prop H s e - prop H (-s) e)‖ ≤ (8 * B 0 ^ 2 * s * c) * η := by
        refine (norm_ham_apply_le hF.hm.cb hU.cb h _).trans ?_
        have a2 := norm_prop_sub_le hH e hs.le
        have a3 := norm_ham_apply_le hF.hm.cb hU.cb h e
        calc _ ≤ 2 * B 0 * (2 * (2 * B 0 * ‖e‖) * s) := by
              gcongr; exact a2.trans (by gcongr)
          _ = _ := by rw [hne]; ring
      simp only [mel, pow_one, ← apply_prop_apply]
      rw [← mul_sub, ← inner_sub_right, ← map_sub]
      exact (hin _ _ a1).trans_eq (by ring)
    have b2 := he4 s hs hs1
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
    rw [← add_mul]
    gcongr
    have : 0 ≤ Γ₀ * c * (2 * B 0 * A₄ + A₄) + A₃ := by positivity
    simp only [Q]; linarith
  · rw [med_sub hF.hk hwc hh hS0 hcu he1]
    refine (norm_sub_le _ _).trans ?_
    have b1 := hm1 U hU x h _ hh hh1 hS1
    simp only [pow_zero, one_mul] at b1
    refine (add_le_add b1 (he3 _ hS1)).trans ?_
    rw [← add_mul]
    gcongr
    have : 0 ≤ Γ₀ * c * (2 * B 0 * A₄ + A₄) + 8 * Γ₀ * c ^ 2 * B 0 ^ 2 := by positivity
    simp only [Q]; linarith

end NextOrder.Fourth
