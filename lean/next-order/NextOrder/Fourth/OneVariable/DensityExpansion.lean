module

public import NextOrder.Fourth.OneVariable.Remainder
public import NextOrder.Assembly.Calculus

/-!
# The density in one dimension through the order `h⁴`

`dens1_expansion`: the density of `max(-H,0)^s`, `H = -h²∂² - V` on `L²(ℝ)`, `s ≥ 1/2`, is
`h⁻¹(mainD + O(h⁵))`, uniformly for all potentials `V` with given bounds, and the error has the
Lipschitz constant `O(h⁴)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology Metric NextOrder.Asm
open Kinetic (fourierMul mulFn)
open scoped Real ComplexConjugate ContDiff InnerProductSpace

namespace NextOrder.Fourth.OV

theorem norm_dat_sub_le {h β c' C : ℝ} {γ γ1 γ2 : ℝ → ℂ} (D : Dat h β c' C γ γ1 γ2) (x x' : ℝ) :
    ‖γ x' - γ x‖ ≤ C * |x' - x| := by
  have := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (f' := γ1)
    (C := C) (fun x _ => (D.d1 x).hasDerivWithinAt) (fun x _ => D.upper1 x) (mem_univ x)
    (mem_univ x')
  simpa using this

/-- The remainder in one dimension, uniformly.  `R` does not depend on `s`. -/
theorem exists_remainder {M v0 v1 r c : ℝ} (hv0 : 0 < v0) (hv1 : 2 * v1 ≤ r) (hr : 0 < r)
    (hrc : r ≤ c) : ∃ C₀ h0, 0 ≤ C₀ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ ∀ V, Pot1 M v0 v1 V → ∀ h, 0 < h → h < h0 →
      ∃ (κ : ℝ → ℂ) (R : ℝ → ℝ → ℂ), (∀ θ x, R θ x = κ x +
          ⟪eR h c V x, ((zc r θ + c) • (1 + (zc r θ + c) • resB (AR h c V) c (zc r θ)) :
            LR →L[ℂ] LR) (eR h c V x)⟫_ℂ - G0 h (jet V x) (g0 (zc r θ) (V x)) / (2*h)) ∧
        (∀ θ ∈ Ioo 0 (2*π), ∀ x, ‖R θ x‖ ≤ C₀ * h^4 * ‖zc r θ‖ ^ (-(17/12) : ℝ)) ∧
        ∀ θ ∈ Ioo 0 (2*π), ∀ x x', |x' - x| ≤ h →
          ‖R θ x' - R θ x‖ ≤ C₀ * h^3 * ‖zc r θ‖ ^ (-(17/12) : ℝ) * |x' - x| := by
  obtain ⟨c₁, c', C, K, h0, hc₁, hc', hC, hK, hh0, hh01, ap⟩ := exists_appr (M := M) hv0 hv1 hr
  have hc : 0 < c := by linarith
  have hrc' : r < 2 * c := by linarith
  set a := C/(2*√c₁) with ha
  set b := (C+1)*C*Real.exp (c₁*(2*r))/(2*c'*√c₁) with hb
  set g := c - r/2 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set Eop := (1 + (2*r + c)*(1/g)) * (1 + K/r) with hEop
  set E₁ := Eop * a * (√(2*r))⁻¹ with hE₁
  set E₂ := Eop * b * (√(2*r))⁻¹ with hE₂
  set ζ₀ := 2*r + c with hζ₀
  set Z := ζ₀ * (2*r + 2*ζ₀) with hZ
  set F₁ := 2*r*C + K*a^2*(1 + K/r) + 2*Z*E₁^2 with hF₁
  set F₂ := 2*r*C + 2*K*a*b*(1 + K/r) + 4*Z*E₁*E₂ with hF₂
  obtain ⟨Ca, hCa, ia⟩ := interp (A := K*a^2) (K := 2*K) (F := F₁) (r := r) (by positivity)
    (by positivity) (by positivity) hr
  obtain ⟨Cb, hCb, ib⟩ := interp (A := 2*K*a*b) (K := 2*K) (F := F₂) (r := r) (by positivity)
    (by positivity) (by positivity) hr
  refine ⟨Ca + Cb, h0, by positivity, hh0, hh01, fun V hV h hh hlt => ?_⟩
  have hh1 : h ≤ 1 := hlt.le.trans hh01
  have P : PotR V v1 c := ⟨hV.smooth.continuous, fun x => hV.v0_pos.le.trans (hV.lower x), hV.upper,
    hc, by linarith⟩
  have hsp := specIn_AR P h hv1 hrc'
  have hAn : ‖AR h c V‖ ≤ 1/g := by rw [one_div]; exact (AR_bounds P h hv1 hrc').2
  -- the slice at `θ = π`
  have hπ : π ∈ Ioo 0 (2*π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hzπ := norm_zc_add hr π
  have hzπ0 := zc_ne hr hπ
  have hzπ2 : ‖zc r π‖ = 2*r := by rw [norm_zc hr, Real.sin_pi_div_two]; simp
  obtain ⟨qπ, hqπ, Hπ⟩ := ap V hV h hh hlt (zc r π) hzπ hzπ0
  set e := eR h c V with he
  have hw : (√(h*‖zc r π‖))⁻¹ = (√h)⁻¹ * (√(2*r))⁻¹ := by
    rw [hzπ2, Real.sqrt_mul hh.le, mul_inv]
  have hop := norm_eR_op Hπ hr hK hh1 hqπ hsp hzπ hzπ2 hAn hc.le hg0
  have eb1 (x) : ‖e x‖ ≤ E₁ * (√h)⁻¹ := by
    rw [he, eR_eq P Hπ hr hsp hzπ hzπ0 x]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hop _).trans ?_
    have := vec_bound Hπ.dat hc₁ (norm_pos_iff.2 hzπ0) x
    rw [hw] at this
    calc _ ≤ Eop * (a * ((√h)⁻¹ * (√(2*r))⁻¹)) := by gcongr
      _ = _ := by rw [hE₁]; ring
  have eb2 {x x'} (hd : |x' - x| ≤ h) : ‖e x' - e x‖ ≤ E₂ * h⁻¹ * (√h)⁻¹ * |x' - x| := by
    rw [he, eR_eq P Hπ hr hsp hzπ hzπ0 x, eR_eq P Hπ hr hsp hzπ hzπ0 x', ← map_sub, ← map_sub]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hop _).trans ?_
    have := vec_lip Hπ.dat hc₁ (norm_pos_iff.2 hzπ0) hzπ2.le hh1 hd
    rw [hw] at this
    calc _ ≤ Eop * (b * h⁻¹ * ((√h)⁻¹ * (√(2*r))⁻¹) * |x' - x|) := by gcongr
      _ = _ := by rw [hE₂]; ring
  -- the operators `T θ`
  set T : ℝ → LR →L[ℂ] LR := fun θ =>
    (zc r θ + c) • (1 + (zc r θ + c) • resB (AR h c V) c (zc r θ)) with hT
  have hTn (θ) (hθ : θ ∈ Ioo 0 (2*π)) : ‖T θ‖ ≤ Z / ‖zc r θ‖ := by
    have hz := norm_zc_add hr θ
    have hp := norm_pos_iff.2 (zc_ne hr hθ)
    have hp2 := norm_le_circle hr hz
    have b1 : ‖zc r θ + c‖ ≤ ζ₀ := (norm_add_le _ _).trans (add_le_add hp2 (by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hc]))
    have b2 := norm_resB_le hr (isSelfAdjoint_AR h c V) hsp hz (zc_ne hr hθ)
    rw [hT]; change ‖(zc r θ + c) • (1 + (zc r θ + c) • resB (AR h c V) c (zc r θ))‖ ≤ _
    rw [norm_smul]
    have b3 : ‖(1 + (zc r θ + c) • resB (AR h c V) c (zc r θ) : LR →L[ℂ] LR)‖ ≤
        1 + ζ₀ * (2/‖zc r θ‖) := (norm_add_le _ _).trans (add_le_add
          ContinuousLinearMap.norm_id_le (by rw [norm_smul]; gcongr))
    calc _ ≤ ζ₀ * (1 + ζ₀ * (2/‖zc r θ‖)) := by gcongr
      _ ≤ ζ₀ * (2*r/‖zc r θ‖ + ζ₀ * (2/‖zc r θ‖)) := by
          gcongr; rwa [one_le_div hp]
      _ = _ := by rw [hZ]; ring
  let γ : ℝ → ℝ → ℂ := fun θ x => G0 h (jet V x) (g0 (zc r θ) (V x))
  let κ : ℝ → ℂ := fun x => γ π x/(2*h) + remS Hπ c x - ⟪e x, T π (e x)⟫_ℂ
  have hTe (θ x) : ⟪e x, T θ (e x)⟫_ℂ = (zc r θ + c) *
      ⟪e x, (1 + (zc r θ + c) • resB (AR h c V) c (zc r θ) : LR →L[ℂ] LR) (e x)⟫_ℂ :=
    inner_smul_right _ _ _
  -- the crude bounds
  have u1 : ∀ {θ : ℝ}, θ ∈ Ioo 0 (2*π) → 0 < ‖zc r θ‖ ∧ ‖zc r θ‖ ≤ 2*r := fun {θ} hθ =>
    ⟨norm_pos_iff.2 (zc_ne hr hθ), norm_le_circle hr (norm_zc_add hr θ)⟩
  have hsq : (√h)⁻¹ * (√h)⁻¹ = h⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hh.le]
  have cT (θ) (hθ : θ ∈ Ioo 0 (2*π)) (x) : ‖⟪e x, T θ (e x)⟫_ℂ‖ ≤ Z*E₁^2 / (h*‖zc r θ‖) := by
    refine (inner_bound (hTn θ hθ) (eb1 x) (eb1 x)).trans_eq ?_
    rw [mul_pow, sq (√h)⁻¹, hsq]; field_simp
  have cT' (θ) (hθ : θ ∈ Ioo 0 (2*π)) {x x'} (hd : |x' - x| ≤ h) :
      ‖⟪e x', T θ (e x')⟫_ℂ - ⟪e x, T θ (e x)⟫_ℂ‖ ≤ 2*Z*E₁*E₂/(h*‖zc r θ‖) * h⁻¹ * |x' - x| := by
    refine (inner_bound_sub (hTn θ hθ) (eb1 x) (eb1 x') (eb2 hd) (eb2 hd)).trans_eq ?_
    calc _ = 2*(Z/‖zc r θ‖)*E₁*E₂*h⁻¹*((√h)⁻¹ * (√h)⁻¹) * |x' - x| := by ring
      _ = _ := by rw [hsq]; field_simp
  have crem : ∀ {θ : ℝ}, θ ∈ Ioo 0 (2*π) → ∀ x, ‖remS Hπ c x‖ ≤ K*a^2*(1 + K/r) / (h*‖zc r θ‖) := by
    intro θ hθ x
    obtain ⟨hp, hp2⟩ := u1 hθ
    refine (norm_remS_le P Hπ hr hc₁ hK hqπ hsp hzπ hzπ0 x).trans ?_
    rw [hzπ2]
    have h5 : h^5 ≤ 1 := pow_le_one₀ hh.le hh1
    have h6 : h^6 ≤ 1 := pow_le_one₀ hh.le hh1
    have w1 : 1 + 2*K*h^6/(2*r) ≤ 1 + K/r := by
      have : 2*K*h^6/(2*r) = K/r * h^6 := by field_simp
      rw [this]
      have : K/r * h^6 ≤ K/r := mul_le_of_le_one_right (by positivity) h6
      linarith
    have w2 : h*‖zc r θ‖ ≤ 2*r := by
      calc _ ≤ 1 * (2*r) := by gcongr
        _ = _ := one_mul _
    calc _ ≤ K * a^2 * 1 * (1 + K/r) / (2*r) := by gcongr
      _ = K*a^2*(1 + K/r) / (2*r) := by ring
      _ ≤ _ := by gcongr
  have crem' : ∀ {θ : ℝ}, θ ∈ Ioo 0 (2*π) → ∀ {x x' : ℝ}, |x' - x| ≤ h →
      ‖remS Hπ c x' - remS Hπ c x‖ ≤ 2*K*a*b*(1 + K/r) / (h*‖zc r θ‖) * h⁻¹ * |x' - x| := by
    intro θ hθ x x' hd
    obtain ⟨hp, hp2⟩ := u1 hθ
    refine (norm_remS_sub_le P Hπ hr hc₁ hh1 hK hqπ hsp hzπ hzπ0 hd).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [hzπ2]
    have h5 : h^5 ≤ 1 := pow_le_one₀ hh.le hh1
    have h6 : h^6 ≤ 1 := pow_le_one₀ hh.le hh1
    have w1 : 1 + 2*K*h^6/(2*r) ≤ 1 + K/r := by
      have : 2*K*h^6/(2*r) = K/r * h^6 := by field_simp
      rw [this]
      have : K/r * h^6 ≤ K/r := mul_le_of_le_one_right (by positivity) h6
      linarith
    have w2 : h*‖zc r θ‖ ≤ 2*r := by
      calc _ ≤ 1 * (2*r) := by gcongr
        _ = _ := one_mul _
    have w3 : h^4 ≤ h⁻¹ := by
      rw [← one_div, le_div_iff₀ hh]
      calc h^4*h = h^5 := by ring
        _ ≤ 1 := h5
    calc _ ≤ 2 * K * a * b * h⁻¹ * (1 + K/r) / (2*r) := by gcongr
      _ = 2*K*a*b*(1 + K/r) / (2*r) * h⁻¹ := by ring
      _ ≤ _ := by gcongr
  have slG (θ) (hθ : θ ∈ Ioo 0 (2*π)) : ∃ q, ∃ H : Appr h (c₁*‖zc r θ‖) c' C V (zc r θ) (γ θ)
      (fun x => G1 h (jet V x) (g0 (zc r θ) (V x))) (fun x => G2 h (jet V x) (g0 (zc r θ) (V x))) q,
      (∀ x, ‖q x‖ ≤ K*h^6) ∧ ∀ x, κ x + ⟪e x, T θ (e x)⟫_ℂ - γ θ x/(2*h) = remS H c x := by
    obtain ⟨q, hq, H⟩ := ap V hV h hh hlt (zc r θ) (norm_zc_add hr θ) (zc_ne hr hθ)
    refine ⟨q, H, hq, fun x => ?_⟩
    have d := (H.slice P hr hsp (norm_zc_add hr θ) (zc_ne hr hθ)).diagonal (AR_ae P hh)
      (continuous_eR h c V) (Hπ.slice P hr hsp hzπ hzπ0) x
    rw [Dat.ker_self, Dat.ker_self] at d
    simp only [κ, hTe]
    simp only [remS]
    linear_combination -d
  have cγ (θ) (hθ : θ ∈ Ioo 0 (2*π)) (x) : ‖γ θ x/(2*h)‖ ≤ r*C/(h*‖zc r θ‖) := by
    obtain ⟨hp, hp2⟩ := u1 hθ
    obtain ⟨q, H, -, -⟩ := slG θ hθ
    have h2 : ‖(2*(h:ℂ))‖ = 2*h := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh]; simp
    rw [norm_div, h2, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ C * (h*(2*r)) := by gcongr; exact H.dat.upper x
      _ = _ := by ring
  have cγ' (θ) (hθ : θ ∈ Ioo 0 (2*π)) (x x') :
      ‖γ θ x'/(2*h) - γ θ x/(2*h)‖ ≤ r*C/(h*‖zc r θ‖) * h⁻¹ * |x' - x| := by
    obtain ⟨hp, hp2⟩ := u1 hθ
    obtain ⟨q, H, -, -⟩ := slG θ hθ
    have h2 : ‖(2*(h:ℂ))‖ = 2*h := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh]; simp
    rw [← sub_div, norm_div, h2]
    calc _ ≤ C * |x' - x| / (2*h) := by gcongr; exact norm_dat_sub_le H.dat x x'
      _ = C/(2*h) * |x' - x| := by ring
      _ ≤ _ := by
          gcongr
          rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : h*h*‖zc r θ‖ ≤ h*(2*r) := by
            calc h*h*‖zc r θ‖ ≤ 1*h*(2*r) := by gcongr
              _ = _ := by ring
          calc _ = C * (h*h*‖zc r θ‖) := by ring
            _ ≤ C * (h*(2*r)) := by gcongr
            _ = _ := by ring
  refine ⟨κ, fun θ x => κ x + ⟪e x, T θ (e x)⟫_ℂ - γ θ x/(2*h), fun θ x => rfl, ?_, ?_⟩
  · intro θ hθ x
    obtain ⟨hp, hp2⟩ := u1 hθ
    obtain ⟨q, H, hq, hR⟩ := slG θ hθ
    have b1 := norm_remS_le P H hr hc₁ hK hq hsp (norm_zc_add hr θ) (zc_ne hr hθ) x
    rw [← hR] at b1
    have b2 : ‖κ x + ⟪e x, T θ (e x)⟫_ℂ - γ θ x/(2*h)‖ ≤ F₁/(h*‖zc r θ‖) := by
      have s1 : ‖⟪e x, T π (e x)⟫_ℂ‖ ≤ Z*E₁^2/(h*‖zc r θ‖) :=
        (cT π hπ x).trans (by rw [hzπ2]; gcongr)
      have s2 : ‖γ π x/(2*h)‖ ≤ r*C/(h*‖zc r θ‖) := (cγ π hπ x).trans (by rw [hzπ2]; gcongr)
      have t1 := norm_sub_le (κ x + ⟪e x, T θ (e x)⟫_ℂ) (γ θ x/(2*h))
      have t2 := norm_add_le (κ x) ⟪e x, T θ (e x)⟫_ℂ
      have t3 : ‖κ x‖ ≤ ‖γ π x/(2*h)‖ + ‖remS Hπ c x‖ + ‖⟪e x, T π (e x)⟫_ℂ‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have s3 := crem hθ x
      have s4 := cT θ hθ x
      have s5 := cγ θ hθ x
      have e0 : F₁/(h*‖zc r θ‖) = r*C/(h*‖zc r θ‖) + K*a^2*(1 + K/r) / (h*‖zc r θ‖) +
          Z*E₁^2/(h*‖zc r θ‖) + Z*E₁^2 / (h*‖zc r θ‖) + r*C/(h*‖zc r θ‖) := by rw [hF₁]; ring
      rw [e0]; linarith
    refine (ia h _ _ hh hh1 hp hp2 (norm_nonneg _) b1 b2).trans ?_
    gcongr; linarith
  · intro θ hθ x x' hd
    obtain ⟨hp, hp2⟩ := u1 hθ
    obtain ⟨q, H, hq, hR⟩ := slG θ hθ
    rcases eq_or_ne x' x with rfl | hne
    · simp
    have hΔ : 0 < |x' - x| := abs_pos.2 (sub_ne_zero.2 hne)
    have b1 := norm_remS_sub_le P H hr hc₁ hh1 hK hq hsp (norm_zc_add hr θ) (zc_ne hr hθ) hd
    rw [← hR, ← hR] at b1
    set ΔR := (κ x' + ⟪e x', T θ (e x')⟫_ℂ - γ θ x'/(2*h)) -
      (κ x + ⟪e x, T θ (e x)⟫_ℂ - γ θ x/(2*h)) with hΔR
    have b2 : ‖ΔR‖ ≤ F₂/(h*‖zc r θ‖) * h⁻¹ * |x' - x| := by
      have s1 : ‖⟪e x', T π (e x')⟫_ℂ - ⟪e x, T π (e x)⟫_ℂ‖ ≤
          2*Z*E₁*E₂/(h*‖zc r θ‖) * h⁻¹ * |x' - x| :=
        (cT' π hπ hd).trans (by rw [hzπ2]; gcongr)
      have s2 : ‖γ π x'/(2*h) - γ π x/(2*h)‖ ≤ r*C/(h*‖zc r θ‖) * h⁻¹ * |x' - x| :=
        (cγ' π hπ x x').trans (by rw [hzπ2]; gcongr)
      have s3 := crem' hθ hd
      have s4 := cT' θ hθ hd
      have s5 := cγ' θ hθ x x'
      have t0 : ΔR = (((γ π x'/(2*h) - γ π x/(2*h)) + (remS Hπ c x' - remS Hπ c x)) -
          (⟪e x', T π (e x')⟫_ℂ - ⟪e x, T π (e x)⟫_ℂ)) +
          (⟪e x', T θ (e x')⟫_ℂ - ⟪e x, T θ (e x)⟫_ℂ) -
          (γ θ x'/(2*h) - γ θ x/(2*h)) := by rw [hΔR]; simp only [κ]; ring
      have e0 : F₂/(h*‖zc r θ‖) * h⁻¹ * |x' - x| = r*C/(h*‖zc r θ‖) * h⁻¹ * |x' - x| +
          2*K*a*b*(1 + K/r) / (h*‖zc r θ‖) * h⁻¹ * |x' - x| +
          2*Z*E₁*E₂/(h*‖zc r θ‖) * h⁻¹ * |x' - x| + 2*Z*E₁*E₂/(h*‖zc r θ‖) * h⁻¹ * |x' - x| +
          r*C/(h*‖zc r θ‖) * h⁻¹ * |x' - x| := by rw [hF₂]; ring
      rw [e0, t0]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add s2 s3)) s1))
          s4)) s5)
    have key := ib h ‖zc r θ‖ (h * ‖ΔR‖ / |x' - x|) hh hh1 hp hp2 (by positivity) (by
        rw [div_le_iff₀ hΔ]
        calc h * ‖ΔR‖ ≤
            h * (2 * K * a * b * h^4 * (1 + 2*K*h^6/‖zc r θ‖) / ‖zc r θ‖ * |x' - x|) := by
              gcongr
          _ = _ := by ring) (by
        rw [div_le_iff₀ hΔ]
        calc h * ‖ΔR‖ ≤ h * (F₂/(h*‖zc r θ‖) * h⁻¹ * |x' - x|) := by gcongr
          _ = _ := by field_simp)
    rw [div_le_iff₀ hΔ] at key
    have k2 : ‖ΔR‖ ≤ Cb * h^3 * ‖zc r θ‖ ^ (-(17/12) : ℝ) * |x' - x| := by
      refine le_of_mul_le_mul_left (key.trans_eq ?_) hh
      ring
    refine k2.trans ?_
    gcongr; linarith

/-- **The theorem in one dimension.** -/
theorem dens1_expansion {s : ℝ} (hs : 1/2 ≤ s) {M v0 v1 c : ℝ} (hc : 4 * v1 ≤ c) :
    ∃ C h0, 0 ≤ C ∧ 0 < h0 ∧ ∀ V, Pot1 M v0 v1 V → ∀ h, 0 < h → h < h0 →
      (∀ x, |h * dens1 s h c V x - mainD s h V x| ≤ C * h^5) ∧
      ∀ x x', |x' - x| ≤ h → |(h * dens1 s h c V x' - mainD s h V x') -
        (h * dens1 s h c V x - mainD s h V x)| ≤ C * h^4 * |x' - x| := by
  by_cases hv : 0 < v0 ∧ v0 ≤ v1
  swap
  · exact ⟨0, 1, le_rfl, one_pos, fun V hV =>
      absurd ⟨hV.v0_pos, (hV.lower 0).trans (hV.upper 0)⟩ hv⟩
  obtain ⟨hv0, hv01⟩ := hv
  have hv1 : 0 < v1 := hv0.trans_le hv01
  set r := 3 * v1 with hr
  have hr0 : 0 < r := by positivity
  have hrc : r ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨C₀, h0, hC₀, hh0, hh01, key⟩ :=
    exists_remainder (M := M) hv0 (by linarith : 2 * v1 ≤ r) hr0 hrc
  set I := ∫ θ in Ioo 0 (2*π), ‖zc r θ‖ ^ (-(11/12) : ℝ) with hI
  have hIi : IntegrableOn (fun θ => ‖zc r θ‖ ^ (-(11/12) : ℝ)) (Ioo 0 (2*π)) :=
    integrableOn_norm_zc_rpow hr0 (by norm_num) (by norm_num)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun θ _ => by positivity
  set w := r * (2*r) ^ (s - 1/2) with hw
  have hw0 : 0 ≤ w := by positivity
  refine ⟨w * C₀ * I, h0, by positivity, hh0, fun V hV h hh hlt => ?_⟩
  obtain ⟨κ, R, hR, b1, b2⟩ := key V hV h hh hlt
  have P : PotR V v1 c := ⟨hV.smooth.continuous, fun x => hV.v0_pos.le.trans (hV.lower x), hV.upper,
    hc0, by linarith⟩
  have hsp := specIn_AR P h (by linarith : 2 * v1 ≤ r) (by linarith : r < 2*c)
  set e := eR h c V with he
  -- the weight
  have hwt : ∀ θ ∈ Ioo 0 (2*π), ‖wt s r θ‖ * ‖zc r θ‖ ^ (-(17/12) : ℝ) ≤
      w * ‖zc r θ‖ ^ (-(11/12) : ℝ) := fun θ hθ => by
    have hp := norm_pos_iff.2 (zc_ne hr0 hθ)
    have a1 := norm_wt_div_le hs hr0 hθ
    rw [div_le_iff₀ hp] at a1
    have a2 : ‖zc r θ‖ ^ (-(1/2) : ℝ) * ‖zc r θ‖ * ‖zc r θ‖ ^ (-(17/12) : ℝ) =
        ‖zc r θ‖ ^ (-(11/12) : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one ‖zc r θ‖]
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
    calc _ ≤ (w * ‖zc r θ‖ ^ (-(1/2) : ℝ) * ‖zc r θ‖) * ‖zc r θ‖ ^ (-(17/12) : ℝ) := by gcongr
      _ = w * (‖zc r θ‖ ^ (-(1/2) : ℝ) * ‖zc r θ‖ * ‖zc r θ‖ ^ (-(17/12) : ℝ)) := by ring
      _ = _ := by rw [a2]
  -- the formula
  have form (x) : IntegrableOn (fun θ => wt s r θ * R θ x) (Ioo 0 (2*π)) ∧
      h * dens1 s h c V x - mainD s h V x = ((h:ℂ) * ∫ θ in Ioo 0 (2*π), wt s r θ * R θ x).re := by
    obtain ⟨i1, e1⟩ := inner_kf_contour hs hr0 (δ := c⁻¹) (by positivity)
      (inv_mul_cancel₀ hc0.ne').le (isSelfAdjoint_AR h c V) hsp (e x) (e x)
    obtain ⟨i2, e2⟩ := integral_wt_G0 (h := h) hs hr0 V x (hv0.trans_le (hV.lower x)) (by
      have := hV.upper x
      linarith)
    have hP : Differentiable ℂ fun z : ℂ => κ x + (z + c) * ⟪e x, e x⟫_ℂ := by fun_prop
    have i0 : IntegrableOn (fun θ => wt s r θ * (κ x + (zc r θ + c) * ⟪e x, e x⟫_ℂ))
        (Ioo 0 (2*π)) :=
      ((continuous_wt hs0 hr0).mul (hP.continuous.comp (continuous_zc r))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have e0 := integral_wt_poly hs0 hr0 hP
    have hh2 : (2*(h:ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hh.ne')
    have eq : (fun θ => wt s r θ * R θ x) = fun θ =>
        (wt s r θ * (κ x + (zc r θ + c) * ⟪e x, e x⟫_ℂ) +
          wt s r θ * (zc r θ + c)^2 * ⟪e x, resB (AR h c V) c (zc r θ) (e x)⟫_ℂ) -
        (2*(h:ℂ))⁻¹ * (wt s r θ * G0 h (jet V x) (g0 (zc r θ) (V x))) := by
      funext θ
      have h1 : ⟪e x, ((zc r θ + c) • (1 + (zc r θ + c) • resB (AR h c V) c (zc r θ)) :
          LR →L[ℂ] LR) (e x)⟫_ℂ = (zc r θ + c) * (⟪e x, e x⟫_ℂ +
            (zc r θ + c) * ⟪e x, resB (AR h c V) c (zc r θ) (e x)⟫_ℂ) := by
        change ⟪e x, (zc r θ + c) • (e x + (zc r θ + c) • resB (AR h c V) c (zc r θ) (e x))⟫_ℂ = _
        rw [inner_smul_right, inner_add_right, inner_smul_right]
      rw [hR, h1]; field_simp; ring
    have i3 : IntegrableOn (fun θ => wt s r θ * (κ x + (zc r θ + c) * ⟪e x, e x⟫_ℂ) +
          wt s r θ * (zc r θ + c)^2 * ⟪e x, resB (AR h c V) c (zc r θ) (e x)⟫_ℂ) (Ioo 0 (2*π)) :=
      i0.add i1
    have i4 := i2.const_mul (2*(h:ℂ))⁻¹
    refine ⟨by rw [eq]; exact i3.sub i4, ?_⟩
    have e3 : ∫ θ in Ioo 0 (2*π), wt s r θ * R θ x =
        ⟪e x, fcal (kf s c c⁻¹) (AR h c V) (e x)⟫_ℂ -
          (2*(h:ℂ))⁻¹ * ((2 * mainD s h V x : ℝ) : ℂ) := by
      rw [eq, integral_sub i3 i4, integral_const_mul, e2, integral_add i0 i1, e0, zero_add, e1]
    have e4 : (h:ℂ) * ∫ θ in Ioo 0 (2*π), wt s r θ * R θ x =
        (h:ℂ) * ⟪e x, fcal (kf s c c⁻¹) (AR h c V) (e x)⟫_ℂ - (mainD s h V x : ℂ) := by
      rw [e3]
      have hh3 : (h:ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
      push_cast; field_simp
    rw [e4, sub_re, re_ofReal_mul, ofReal_re]; rfl
  constructor
  · intro x
    obtain ⟨i, e1⟩ := form x
    rw [e1]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh]
    have b3 : ‖∫ θ in Ioo 0 (2*π), wt s r θ * R θ x‖ ≤ w * C₀ * h^4 * I := by
      rw [hI, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hIi.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono
        fun θ hθ => ?_)
      rw [norm_mul]
      calc _ ≤ ‖wt s r θ‖ * (C₀ * h^4 * ‖zc r θ‖ ^ (-(17/12) : ℝ)) := by gcongr; exact b1 θ hθ x
        _ = C₀ * h^4 * (‖wt s r θ‖ * ‖zc r θ‖ ^ (-(17/12) : ℝ)) := by ring
        _ ≤ C₀ * h^4 * (w * ‖zc r θ‖ ^ (-(11/12) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hwt θ hθ) (by positivity)
        _ = _ := by ring
    calc _ ≤ h * (w * C₀ * h^4 * I) := by gcongr
      _ = _ := by ring
  · intro x x' hd
    obtain ⟨i, e1⟩ := form x
    obtain ⟨i', e1'⟩ := form x'
    rw [e1, e1', ← sub_re, ← mul_sub, ← integral_sub i' i]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh]
    have b3 : ‖∫ θ in Ioo 0 (2*π), (wt s r θ * R θ x' - wt s r θ * R θ x)‖ ≤
        w * C₀ * h^3 * |x' - x| * I := by
      rw [hI, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hIi.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono
        fun θ hθ => ?_)
      rw [← mul_sub, norm_mul]
      calc _ ≤ ‖wt s r θ‖ * (C₀ * h^3 * ‖zc r θ‖ ^ (-(17/12) : ℝ) * |x' - x|) := by
            gcongr; exact b2 θ hθ x x' hd
        _ = C₀ * h^3 * |x' - x| * (‖wt s r θ‖ * ‖zc r θ‖ ^ (-(17/12) : ℝ)) := by ring
        _ ≤ C₀ * h^3 * |x' - x| * (w * ‖zc r θ‖ ^ (-(11/12) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hwt θ hθ) (by positivity)
        _ = _ := by ring
    calc _ ≤ h * (w * C₀ * h^3 * |x' - x| * I) := by gcongr
      _ = _ := by ring

end NextOrder.Fourth.OV
