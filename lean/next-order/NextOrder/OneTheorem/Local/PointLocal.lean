module

public import NextOrder.OneTheorem.Local.PointNear

/-!
# Near the point `-h²Δ` and `m(hD)` agree (package B1, part 2)

`ψ(t) = e^{itH/h} χ(hD)δ_y`, `H = m(hD) - U`, `|t| ≤ t₀`; `c(x) = cb(x-z)`.

* Section 1: `ψ(t)` has only momenta `|p| < K+2`, up to `O(h^∞)` (`B1.high_le`); the function
  `(1+|hD|²)²ψ(t)` is in `L²` with a norm `≤ A h^{-d}` (`B1.weight_le`, for the truncated weight).
  So `G(hD)ψ(t)` is defined and `O(h^∞)` for every `G` with `|G(p)| ≤ 1+|p|²` that vanishes for
  `|p| < K+2` (`B1.exists_mult`).
* Section 2: the weak derivatives.  If `v^ = 2πhζ_j ψ^`, then `v = -ih∂_jψ` in the weak sense
  (`B1.rel_of_fourier`).
* Section 3: for `w ∈ C^∞`, `φ = cw`, `φ₁ = (∂_jc)w`, `φ₂ = (∂_j²c)w`, `P_j = -ih∂_j`

      c (-h²∂_j²w) = P_jP_jφ + 2ih P_jφ₁ - h²φ₂ .

  Hence `⟨c(-h²Δw), ψ⟩ = ⟨w, c |hD|²ψ - ∑_j (2ih (∂_jc) P_jψ + h² (∂_j²c) ψ)⟩`.
* Section 4: `prop_pt_weak` with

      r = c (|hD|² - m(hD))ψ - ∑_j (2ih (∂_jc) hD_jψ + h² (∂_j²c) ψ) .

  The first term is small by Section 1, because `m = |p|²` for `|p| ≤ K+2`.  The derivatives of `c`
  vanish for `|x-z| < 1/2`, hence for `|x-y| < 1/32`, and `hD_jψ = g_j(hD)ψ + O(h^∞)` with a
  Schwartz function `g_j`; so the other terms are small by `B1.far_le`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex FourierTransform
open Kinetic (Pos fourierMul mulFn)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

namespace B1

/-! ## 1. High momenta -/

theorem measurableSet_high (h r : ℝ) :
    MeasurableSet {ζ : Pos d | r ≤ ‖(2 * Real.pi * h) • ζ‖} :=
  measurableSet_le measurable_const (by fun_prop)

theorem measurableSet_low (h r : ℝ) :
    MeasurableSet {ζ : Pos d | ‖(2 * Real.pi * h) • ζ‖ ≤ r} :=
  measurableSet_le (by fun_prop) measurable_const

/-- **`ψ(t)` has only momenta `|p| < K+2`**, up to `O(h^N)`. -/
theorem high_le (hF : LFrame B K v₀ t₀ m χ κ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ y : Pos d,
      ‖fourierMul ({ζ : Pos d | K + 2 ≤ ‖(2 * Real.pi * h) • ζ‖}.indicator fun _ => (1 : ℂ))
        (Ug h m U t (pt h y χ))‖ ≤ A * h ^ N := by
  obtain ⟨A₁, hA₁, H₁⟩ := exists_packet hF (2 * (N + d)) (d + 1)
  obtain ⟨A₂, hA₂, H₂⟩ := Op.InW_pkf χ (gau0 (d := d) 0) (2 * (N + d)) (d + 1)
  obtain ⟨J, hJ, HJ⟩ := norm_apply_pt_le d
  set k := 2 * (N + d) with hk
  refine ⟨J * (4 ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * (A₁ + A₂))), by positivity,
    fun U hU h hh hh1 t ht y => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  set S : Set (Pos d) := {ζ : Pos d | K + 2 ≤ ‖(2 * Real.pi * h) • ζ‖} with hS
  have hSm : MemLp (S.indicator fun _ => (1 : ℂ)) ∞ (volume : Measure (Pos d)) :=
    Kinetic.memLp_top_indicator (measurableSet_high h _)
  have hS1 : ∀ ζ, ‖S.indicator (fun _ => (1 : ℂ)) ζ‖ ≤ 1 := fun ζ => by
    by_cases hx : ζ ∈ S
    · rw [indicator_of_mem hx]; simp
    · rw [indicator_of_notMem hx]; simp
  -- a gain in the weight
  have gain : ∀ (r : ℝ), 1 / 4 ≤ r → 1 ≤ (4 * √h) ^ k * (1 + r / √h) ^ k := fun r hr => by
    rw [← mul_pow]
    refine one_le_pow₀ ?_
    rw [show 4 * √h * (1 + r / √h) = 4 * √h + 4 * r by field_simp]
    linarith
  have h1 := HJ h hh hh1 y χ ((fourierMul (S.indicator fun _ => (1 : ℂ))).comp (Ug h m U t))
    ((4 * √h) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * (A₁ + A₂))) (by positivity) fun ξ => by
      rw [ContinuousLinearMap.comp_apply]
      have hP : 0 ≤ ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := by positivity
      rcases le_or_gt ‖ξ‖ (K + 3 / 2) with hξ | hξ
      · -- the momentum stays below `K + 7/4`
        obtain ⟨z, -, hz, hu⟩ := H₁ U hU h hh hh1 t ht y ξ
        refine (norm_le_of_weight_fourier hh (M := (4 * √h) ^ k) (by positivity) (by positivity)
          hu ?_).trans ?_
        · filter_upwards [Kinetic.fourier_fourierMul_ae hSm
            (Ug h m U t (pkf h (y, ξ) χ (gau0 0)))] with ζ hζ
          rw [hζ, norm_smul, ← mul_assoc]
          by_cases hx : ζ ∈ S
          · refine mul_le_mul_of_nonneg_right ((hS1 ζ).trans (gain _ ?_)) (norm_nonneg _)
            have a1 := norm_add_le ((2 * Real.pi * h) • ζ - z.2) z.2
            have a2 := norm_add_le (z.2 - ξ) ξ
            rw [sub_add_cancel] at a1 a2
            have a3 : K + 2 ≤ ‖(2 * Real.pi * h) • ζ‖ := hx
            linarith
          · rw [indicator_of_notMem hx, norm_zero, zero_mul]; positivity
        · calc _ = (4 * √h) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * A₁) * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := by
                ring
            _ ≤ _ := by gcongr; linarith
      · -- the packet itself is small
        have hle : ‖fourierMul (S.indicator fun _ => (1 : ℂ))
            (Ug h m U t (pkf h (y, ξ) χ (gau0 0)))‖ ≤ ‖pkf h (y, ξ) χ (gau0 0)‖ := by
          have := ContinuousLinearMap.le_of_opNorm_le _
            (Kinetic.norm_fourierMul_le (K := ℂ) zero_le_one (.of_forall hS1))
            (Ug h m U t (pkf h (y, ξ) χ (gau0 0)))
          rwa [one_mul, Op.norm_Ug_apply] at this
        refine hle.trans ((norm_le_of_weight_fourier hh (M := (4 * √h) ^ k) (by positivity)
          (by positivity) (H₂ h hh hh1 (y, ξ)) ?_).trans ?_)
        · filter_upwards [Kinetic.fourier_fourierMul_ae
            (Ret.memLp_top_schwartz_smul χ (2 * Real.pi * h)) (pk h (y, ξ) (gau0 0))] with ζ hζ
          rw [← pkf] at hζ
          rcases le_or_gt (K + 1) ‖(2 * Real.pi * h) • ζ‖ with hx | hx
          · rw [hζ, hF.supp _ hx, zero_smul, norm_zero]; positivity
          · rw [← mul_assoc]
            refine le_mul_of_one_le_left (norm_nonneg _) (gain _ ?_)
            have a1 := norm_sub_norm_le ξ ((2 * Real.pi * h) • ζ)
            rw [norm_sub_rev] at a1
            linarith
        · calc _ = (4 * √h) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * A₂) * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := by
                ring
            _ ≤ _ := by gcongr; linarith
  rw [ContinuousLinearMap.comp_apply] at h1
  refine h1.trans (le_of_eq ?_)
  have e : √h ^ k = h ^ N * h ^ d := by
    rw [hk, pow_mul, Real.sq_sqrt hh.le, pow_add]
  rw [mul_pow, e]
  field_simp

/-- The truncated weight `(1+|p|²)²`, `p = 2πhζ`. -/
noncomputable def wgt (h R : ℝ) : Pos d → ℂ :=
  {ζ : Pos d | ‖(2 * Real.pi * h) • ζ‖ ≤ R}.indicator
    fun ζ => (((1 + ‖(2 * Real.pi * h) • ζ‖ ^ 2) ^ 2 : ℝ) : ℂ)

theorem memLp_wgt (h : ℝ) {R : ℝ} :
    MemLp (wgt h R) ∞ (volume : Measure (Pos d)) := by
  refine memLp_top_of_bound (Measurable.indicator (by fun_prop) (measurableSet_low h R)
    ).aestronglyMeasurable ((1 + R ^ 2) ^ 2) (.of_forall fun ζ => ?_)
  rw [wgt]
  by_cases hx : ζ ∈ {ζ : Pos d | ‖(2 * Real.pi * h) • ζ‖ ≤ R}
  · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖(2 * Real.pi * h) • ζ‖ ≤ R := hx
    gcongr
  · rw [indicator_of_notMem hx, norm_zero]; positivity

/-- `(1+|hD|²)² ψ(t)` has a norm `≤ A h^{-d}`. -/
theorem weight_le (hF : LFrame B K v₀ t₀ m χ κ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ (y : Pos d) (R : ℝ),
      ‖fourierMul (wgt h R) (Ug h m U t (pt h y χ))‖ ≤ A * (h ^ d)⁻¹ := by
  obtain ⟨A₁, hA₁, H₁⟩ := exists_packet hF 4 (d + 5)
  obtain ⟨J, hJ, HJ⟩ := norm_apply_pt_le d
  refine ⟨J * (16 * (d + 1 : ℝ) ^ 4 * ((d + 1) * A₁)), by positivity,
    fun U hU h hh hh1 t ht y R => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 := HJ h hh hh1 y χ ((fourierMul (wgt h R)).comp (Ug h m U t))
    (16 * (d + 1 : ℝ) ^ 4 * ((d + 1) * A₁)) (by positivity) fun ξ => by
      rw [ContinuousLinearMap.comp_apply]
      obtain ⟨z, -, hz, hu⟩ := H₁ U hU h hh hh1 t ht y ξ
      refine (norm_le_of_weight_fourier hh (M := 16 * (1 + ‖ξ‖) ^ 4) (by positivity)
        (by positivity) hu ?_).trans (le_of_eq ?_)
      · filter_upwards [Kinetic.fourier_fourierMul_ae (memLp_wgt h (R := R))
          (Ug h m U t (pkf h (y, ξ) χ (gau0 0)))] with ζ hζ
        rw [hζ, norm_smul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [wgt]
        by_cases hx : ζ ∈ {ζ : Pos d | ‖(2 * Real.pi * h) • ζ‖ ≤ R}
        · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          set p := (2 * Real.pi * h) • ζ with hp
          have a1 := norm_add_le (p - z.2) z.2
          have a2 := norm_add_le (z.2 - ξ) ξ
          rw [sub_add_cancel] at a1 a2
          have a3 : ‖p - z.2‖ ≤ ‖p - z.2‖ / √h :=
            le_div_self (norm_nonneg _) hs (Real.sqrt_le_one.2 hh1)
          have a4 : 1 + ‖p‖ ≤ 2 * (1 + ‖ξ‖) * (1 + ‖p - z.2‖ / √h) := by
            have b1 := norm_nonneg ξ
            have b2 : 0 ≤ ‖p - z.2‖ / √h := by positivity
            nlinarith [mul_nonneg b1 b2]
          calc (1 + ‖p‖ ^ 2) ^ 2 ≤ ((1 + ‖p‖) ^ 2) ^ 2 := by
                gcongr
                nlinarith [norm_nonneg p]
            _ = (1 + ‖p‖) ^ 4 := by ring
            _ ≤ (2 * (1 + ‖ξ‖) * (1 + ‖p - z.2‖ / √h)) ^ 4 := by gcongr
            _ = _ := by ring
        · rw [indicator_of_notMem hx, norm_zero]; positivity
      · rw [show d + 5 = 4 + (d + 1) by ring, pow_add]
        field_simp
  rw [ContinuousLinearMap.comp_apply] at h1
  exact h1.trans (le_of_eq (by ring))

/-- A function dominated by two elements of `L²`. -/
theorem eLpNorm_le_two {f : Pos d → ℂ} (hf : AEStronglyMeasurable f volume) {a b : L2 d}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ∀ᵐ x, ‖f x‖ ≤ α * ‖a x‖ + β * ‖b x‖) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (α * ‖a‖ + β * ‖b‖) := by
  set g : Lp ℝ 2 (volume : Measure (Pos d)) :=
    α • (Lp.memLp a).norm.toLp + β • (Lp.memLp b).norm.toLp with hg
  have hgn : ‖g‖ ≤ α * ‖a‖ + β * ‖b‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ, Lp.norm_toLp,
      Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _),
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
    rfl
  have h1 : eLpNorm f 2 volume ≤ eLpNorm g 2 volume := by
    refine eLpNorm_mono_ae hf ?_
    filter_upwards [h, Lp.coeFn_add (α • (Lp.memLp a).norm.toLp) (β • (Lp.memLp b).norm.toLp),
      Lp.coeFn_smul α (Lp.memLp a).norm.toLp, Lp.coeFn_smul β (Lp.memLp b).norm.toLp,
      (Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [hg, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6, smul_eq_mul,
      smul_eq_mul]
    exact h1.trans (le_abs_self _)
  refine h1.trans ?_
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hgn

/-- **Unbounded functions of `hD`.**  If `|G(p)| ≤ 1+|p|²` and `G = 0` for `|p| < K+2`, then
`G(hD)ψ(t)` is in `L²` and `O(h^n)`. -/
theorem exists_mult (hF : LFrame B K v₀ t₀ m χ κ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ (y : Pos d) (G : Pos d → ℝ),
      Measurable G → (∀ p, |G p| ≤ 1 + ‖p‖ ^ 2) → (∀ p, ‖p‖ < K + 2 → G p = 0) →
      ∃ v : L2 d, ‖v‖ ≤ A * h ^ n ∧ ∀ᵐ ζ, (𝓕 v : L2 d) ζ =
        (G ((2 * Real.pi * h) • ζ) : ℂ) * (𝓕 (Ug h m U t (pt h y χ)) : L2 d) ζ := by
  obtain ⟨A₁, hA₁, H₁⟩ := high_le hF (2 * (n + d))
  obtain ⟨A₂, hA₂, H₂⟩ := weight_le hF
  refine ⟨A₁ + A₂, by positivity, fun U hU h hh hh1 t ht y G hGm hG hG0 => ?_⟩
  set ψ := Ug h m U t (pt h y χ) with hψ
  have hpow : 0 < h ^ (n + d) := by positivity
  set f : Pos d → ℂ := fun ζ => (G ((2 * Real.pi * h) • ζ) : ℂ) * (𝓕 ψ : L2 d) ζ with hf
  have hfm : AEStronglyMeasurable f volume :=
    (Complex.measurable_ofReal.comp (hGm.comp (measurable_const_smul _))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  set S : Set (Pos d) := {ζ : Pos d | K + 2 ≤ ‖(2 * Real.pi * h) • ζ‖} with hS
  have hSm : MemLp (S.indicator fun _ => (1 : ℂ)) ∞ (volume : Measure (Pos d)) :=
    Kinetic.memLp_top_indicator (measurableSet_high h _)
  set T : ℕ → Set (Pos d) := fun R => {ζ : Pos d | ‖(2 * Real.pi * h) • ζ‖ ≤ (R : ℝ)} with hT
  -- the truncated functions
  have h1 : ∀ R : ℕ, eLpNorm ((T R).indicator f) 2 volume ≤
      ENNReal.ofReal ((A₁ + A₂) * h ^ n) := fun R => by
    refine (eLpNorm_le_two (hfm.indicator (measurableSet_low h _))
      (a := 𝓕 (fourierMul (S.indicator fun _ => (1 : ℂ)) ψ))
      (b := 𝓕 (fourierMul (wgt h R) ψ)) (inv_nonneg.2 hpow.le) hpow.le ?_).trans ?_
    · filter_upwards [Kinetic.fourier_fourierMul_ae hSm ψ,
        Kinetic.fourier_fourierMul_ae (memLp_wgt h (R := R)) ψ] with ζ e1 e2
      rw [e1, e2]
      by_cases hx : ζ ∈ T R
      · rw [indicator_of_mem hx, wgt, indicator_of_mem hx, norm_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), hf]
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← mul_assoc, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        set p := (2 * Real.pi * h) • ζ with hp
        by_cases hxS : ζ ∈ S
        · rw [indicator_of_mem hxS, norm_one, mul_one]
          refine (hG p).trans ?_
          set X := 1 + ‖p‖ ^ 2 with hX
          have hX0 : 0 < X := by positivity
          set b := h ^ (n + d) with hb
          have : b * (b⁻¹ + b * X ^ 2 - X) = (1 - b * X) ^ 2 + b * X := by
            field_simp
            ring
          have h2 : 0 ≤ b⁻¹ + b * X ^ 2 - X := by
            refine nonneg_of_mul_nonneg_right ?_ hpow
            rw [this]; positivity
          linarith
        · have : ‖p‖ < K + 2 := not_le.1 hxS
          rw [hG0 p this, abs_zero]
          positivity
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [Lp.norm_fourier_eq, Lp.norm_fourier_eq]
      have b1 := H₁ U hU h hh hh1 t ht y
      have b2 := H₂ U hU h hh hh1 t ht y R
      rw [← hψ] at b1 b2
      calc _ ≤ (h ^ (n + d))⁻¹ * (A₁ * h ^ (2 * (n + d))) + h ^ (n + d) * (A₂ * (h ^ d)⁻¹) := by
            gcongr
        _ = A₁ * (h ^ n * h ^ d) + A₂ * h ^ n := by
            rw [two_mul, pow_add h (n + d) (n + d), pow_add]
            field_simp
        _ ≤ A₁ * (h ^ n * 1) + A₂ * h ^ n := by
            gcongr; exact pow_le_one₀ hh.le hh1
        _ = _ := by ring
  -- Fatou's lemma
  have h2 : eLpNorm f 2 volume ≤ ENNReal.ofReal ((A₁ + A₂) * h ^ n) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun R => (T R).indicator f)
      (fun R => hfm.indicator (measurableSet_low h _)) f hfm (.of_forall fun ζ => ?_)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall h1))
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖(2 * Real.pi * h) • ζ‖
    filter_upwards [eventually_ge_atTop R₀] with R hR
    exact (indicator_of_mem (s := T R) (hR₀.trans (by exact_mod_cast hR)) f).symm
  have h3 : MemLp f 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h2.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨𝓕⁻ h3.toLp, ?_, ?_⟩
  · rw [← Lp.norm_fourier_eq, fourier_fourierInv_eq, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  · rw [fourier_fourierInv_eq]
    exact h3.coeFn_toLp

/-! ## 2. Weak derivatives -/

/-- The centre `(0,0)` with the scales `h` and `1`: `c.op (inr j) = -ih∂_j`. -/
abbrev cen0 (d : ℕ) (h : ℝ) : Cen d := ⟨0, 0, h, 1⟩

theorem op_cen0_apply (h : ℝ) (j : Fin d) (φ : 𝓢(Pos d, ℂ)) (x : Pos d) :
    (cen0 d h).op (.inr j) φ x = -(I * h) * fderiv ℝ φ x (eb j) := by
  rw [Op.op_inr_apply]
  simp

/-- If `v^ = 2πhζ_j u^`, then `v = -ih∂_ju` in the weak sense. -/
theorem rel_of_fourier {h : ℝ} (hh : 0 < h) (j : Fin d) {u v : L2 d}
    (huv : ∀ᵐ ζ, (𝓕 v : L2 d) ζ = ((((2 * Real.pi * h) • ζ) j : ℝ) : ℂ) * (𝓕 u : L2 d) ζ) :
    (cen0 d h).Rel (.inr j) u v := by
  refine (Op.rel_fourier_inr (c := cen0 d h) hh one_pos).2 fun φ => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [huv, ((cen0 d h).dual.op (.inl j) φ).coeFn_toLp two_ne_zero volume,
    φ.coeFn_toLp two_ne_zero volume] with ζ h1 h2 h3
  rw [h1, h2, h3, Op.op_inl_apply]
  have e : ((ζ j - (cen0 d h).dual.q j) / (cen0 d h).dual.a : ℝ) = ((2 * Real.pi * h) • ζ) j := by
    have hpi := Real.pi_pos
    simp only [Cen.dual, smul_zero, PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [e]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-! ## 3. The commutator with the cut-off function -/

/-- `⟨φ, u⟩` for a Schwartz function `φ`, with integrability. -/
theorem inner_toLp_left (φ : 𝓢(Pos d, ℂ)) (u : L2 d) :
    Integrable (fun x => conj (φ x) * u x) ∧
      ∫ x, conj (φ x) * u x = ⟪φ.toLp 2 (volume : Measure (Pos d)), u⟫_ℂ := by
  have h1 : (fun x => ⟪(φ.toLp 2 (volume : Measure (Pos d)) : L2 d) x, u x⟫_ℂ) =ᵐ[volume]
      fun x => conj (φ x) * u x := by
    filter_upwards [φ.coeFn_toLp two_ne_zero volume] with x h2
    rw [h2, RCLike.inner_apply, mul_comm]
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) (φ.toLp 2 (volume : Measure (Pos d))) u).congr h1,
    by rw [L2.inner_def]; exact (integral_congr_ae h1).symm⟩

/-- The Schwartz function `F w` for `F ∈ C_c^∞`, `w ∈ C^∞`. -/
theorem coe_cut {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) {w : Pos d → ℂ}
    (hw : ContDiff ℝ ∞ w) : (asSchwartz (fun x => (F x : ℂ) * w x) : Pos d → ℂ) =
      fun x => (F x : ℂ) * w x := by
  have h1 : HasCompactSupport fun x => (F x : ℂ) * w x := by
    refine HasCompactSupport.mul_right ?_
    exact hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  exact asSchwartz_coe ⟨h1.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp hF).mul hw), rfl⟩

theorem contDiff_pd {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) (j : Fin d) : ContDiff ℝ ∞ (pd j F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_dj {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) (j : Fin d) :
    ContDiff ℝ ∞ fun x => fderiv ℝ w x (eb j) :=
  (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_pd {F : Pos d → ℝ} (hc : HasCompactSupport F) (j : Fin d) :
    HasCompactSupport (pd j F) := hc.fderiv_apply ℝ (eb j)

/-- Leibniz' rule. -/
theorem fderiv_cut {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w)
    (j : Fin d) (x : Pos d) : fderiv ℝ (fun x => (F x : ℂ) * w x) x (eb j) =
      (pd j F x : ℂ) * w x + (F x : ℂ) * fderiv ℝ w x (eb j) := by
  have h1 : HasFDerivAt (fun x => (F x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ F x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hF.differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt (fun x => (F x : ℂ) * w x) _ x :=
    h1.mul ((hw.differentiable (by simp)) x).hasFDerivAt
  rw [h2.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, pd]
  ring

/-- **The commutator**: `c(-h²∂_j²w) = P_jP_j(cw) + 2ih P_j((∂_jc)w) - h²(∂_j²c)w`. -/
theorem commutator {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) (h : ℝ) (j : Fin d) (x : Pos d) :
    (F x : ℂ) * (-(h ^ 2 : ℂ) * fderiv ℝ (fun y => fderiv ℝ w y (eb j)) x (eb j)) =
      ((cen0 d h).op (.inr j) ((cen0 d h).op (.inr j) (asSchwartz fun x => (F x : ℂ) * w x)) +
        (2 * I * h) • (cen0 d h).op (.inr j) (asSchwartz fun x => (pd j F x : ℂ) * w x) -
        (h ^ 2 : ℂ) • asSchwartz (fun x => (pd j (pd j F) x : ℂ) * w x) : 𝓢(Pos d, ℂ)) x := by
  have hF1 := contDiff_pd hF j
  have hF2 := contDiff_pd hF1 j
  have hc1 := hasCompactSupport_pd hc j
  have hc2 := hasCompactSupport_pd hc1 j
  have hw1 := contDiff_dj hw j
  have e1 : ((cen0 d h).op (.inr j) (asSchwartz fun x => (F x : ℂ) * w x) : Pos d → ℂ) =
      fun x => -(I * h) * ((pd j F x : ℂ) * w x + (F x : ℂ) * fderiv ℝ w x (eb j)) := by
    funext x
    rw [op_cen0_apply, coe_cut hF hc hw, fderiv_cut hF hw]
  have d1 : DifferentiableAt ℝ (fun x => (pd j F x : ℂ) * w x) x :=
    (((Complex.ofRealCLM.contDiff.comp hF1).mul hw).differentiable (by simp)) x
  have d2 : DifferentiableAt ℝ (fun x => (F x : ℂ) * fderiv ℝ w x (eb j)) x :=
    (((Complex.ofRealCLM.contDiff.comp hF).mul hw1).differentiable (by simp)) x
  have e2 : fderiv ℝ (fun x => -(I * h) *
      ((pd j F x : ℂ) * w x + (F x : ℂ) * fderiv ℝ w x (eb j))) x (eb j) = -(I * h) *
        (((pd j (pd j F) x : ℂ) * w x + (pd j F x : ℂ) * fderiv ℝ w x (eb j)) +
          ((pd j F x : ℂ) * fderiv ℝ w x (eb j) +
            (F x : ℂ) * fderiv ℝ (fun y => fderiv ℝ w y (eb j)) x (eb j))) := by
    rw [fderiv_const_mul (d1.fun_add d2), fderiv_fun_add d1 d2]
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
    rw [fderiv_cut hF1 hw, fderiv_cut hF hw1]
  have e3 : ∀ a b c : 𝓢(Pos d, ℂ), (a + (2 * I * h) • b - (h ^ 2 : ℂ) • c : 𝓢(Pos d, ℂ)) x =
      a x + (2 * I * h) * b x - (h ^ 2 : ℂ) * c x := fun a b c => rfl
  rw [e3, op_cen0_apply, e1, e2, op_cen0_apply, coe_cut hF1 hc1 hw, fderiv_cut hF1 hw,
    coe_cut hF2 hc2 hw]
  linear_combination -((h : ℂ) ^ 2 * (F x : ℂ) *
    fderiv ℝ (fun y => fderiv ℝ w y (eb j)) x (eb j) - (h : ℂ) ^ 2 *
      (pd j (pd j F) x : ℂ) * w x) * I_sq

/-- The commutator in weak form, for one coordinate: `v₁ = P_jψ`, `v₂ = P_jv₁`. -/
theorem weak_commutator {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) (h : ℝ) (j : Fin d) {ψ v₁ v₂ : L2 d}
    (h₁ : (cen0 d h).Rel (.inr j) ψ v₁) (h₂ : (cen0 d h).Rel (.inr j) v₁ v₂) :
    Integrable (fun x => conj ((F x : ℂ) * (-(h ^ 2 : ℂ) *
      fderiv ℝ (fun y => fderiv ℝ w y (eb j)) x (eb j))) * ψ x) ∧
    ∫ x, conj ((F x : ℂ) * (-(h ^ 2 : ℂ) *
      fderiv ℝ (fun y => fderiv ℝ w y (eb j)) x (eb j))) * ψ x =
      ⟪(asSchwartz fun x => (F x : ℂ) * w x).toLp 2 (volume : Measure (Pos d)), v₂⟫_ℂ -
        (2 * I * h * ⟪(asSchwartz fun x => (pd j F x : ℂ) * w x).toLp 2
          (volume : Measure (Pos d)), v₁⟫_ℂ +
        (h ^ 2 : ℂ) * ⟪(asSchwartz fun x => (pd j (pd j F) x : ℂ) * w x).toLp 2
          (volume : Measure (Pos d)), ψ⟫_ℂ) := by
  simp only [commutator hF hc hw h j]
  refine ⟨(inner_toLp_left _ ψ).1, ?_⟩
  rw [(inner_toLp_left _ ψ).2, Op.toLp_sub, Op.toLp_add, Op.toLp_smul, Op.toLp_smul,
    inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, h₁, h₂, h₁]
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  ring

/-- `r` is paired with `w` with the value `a`. -/
def Pair (w : Pos d → ℂ) (r : L2 d) (a : ℂ) : Prop :=
  Integrable (fun x => conj (w x) * r x) ∧ ∫ x, conj (w x) * r x = a

section Pair

variable {w : Pos d → ℂ} {r r' : L2 d} {a a' : ℂ}

theorem Pair.add (h : Pair w r a) (h' : Pair w r' a') : Pair w (r + r') (a + a') := by
  have e : (fun x => conj (w x) * r x + conj (w x) * r' x) =ᵐ[volume]
      fun x => conj (w x) * (r + r' : L2 d) x := by
    filter_upwards [Lp.coeFn_add r r'] with x hx
    rw [hx, Pi.add_apply, mul_add]
  exact ⟨(h.1.add h'.1).congr e, by
    rw [← integral_congr_ae e, integral_add h.1 h'.1, h.2, h'.2]⟩

theorem Pair.smul (h : Pair w r a) (z : ℂ) : Pair w (z • r) (z * a) := by
  have e : (fun x => z * (conj (w x) * r x)) =ᵐ[volume]
      fun x => conj (w x) * (z • r : L2 d) x := by
    filter_upwards [Lp.coeFn_smul z r] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨(h.1.const_mul z).congr e, by rw [← integral_congr_ae e, integral_const_mul, h.2]⟩

theorem Pair.sub (h : Pair w r a) (h' : Pair w r' a') : Pair w (r - r') (a - a') := by
  have := h.add (h'.smul (-1))
  rwa [neg_one_smul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

theorem Pair.zero (w : Pos d → ℂ) : Pair w (0 : L2 d) 0 := by
  have e : (fun x => conj (w x) * (0 : L2 d) x) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Pos d))] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  exact ⟨(integrable_zero _ _ _).congr e.symm, by rw [integral_congr_ae e, integral_zero]⟩

theorem Pair.sum {ι : Type*} (s : Finset ι) {r : ι → L2 d} {a : ι → ℂ}
    (h : ∀ i, Pair w (r i) (a i)) : Pair w (∑ i ∈ s, r i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pair.zero w
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

/-- The basic pairing: `∫ conj(w) F u = ⟨Fw, u⟩`. -/
theorem pair_opX {F : Pos d → ℝ} {Bc : ℕ → ℝ} (hF : CbB 1 Bc F) (hc : HasCompactSupport F)
    (hw : ContDiff ℝ ∞ w) (u : L2 d) : Pair w (opX F u)
      ⟪(asSchwartz fun x => (F x : ℂ) * w x).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ := by
  obtain ⟨h1, h2⟩ := inner_toLp_left (asSchwartz fun x => (F x : ℂ) * w x) u
  rw [coe_cut hF.smooth hc hw] at h1 h2
  have e : (fun x => conj ((F x : ℂ) * w x) * u x) =ᵐ[volume]
      fun x => conj (w x) * opX F u x := by
    filter_upwards [Op.opX_ae hF u] with x hx
    rw [hx, map_mul, Complex.conj_ofReal]; ring
  exact ⟨h1.congr e, by rw [← integral_congr_ae e, h2]⟩

end Pair

/-- The Laplacian in coordinates. -/
theorem laplacian_eq {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) (x : Pos d) :
    Δ w x = ∑ j, fderiv ℝ (fun y => fderiv ℝ w y (eb j)) x (eb j) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

/-- **The weak form.**  `c ∈ C_c^∞`, `P_jψ = v₁ j`, `P_j²ψ = v₂ j`; the function `r` is
`c (∑_j v₂ j - m(hD)ψ) - ∑_j (2ih (∂_jc) v₁ j + h² (∂_j²c) ψ)`. -/
theorem weak_form {c : Pos d → ℝ} {Bc Bm : ℕ → ℝ} (hc : CbB 1 Bc c) (hcc : HasCompactSupport c)
    {U : Pos d → ℝ} (hU : CbB 1 Bm U) (h : ℝ) {ψ : L2 d} {v₁ v₂ : Fin d → L2 d}
    (h₁ : ∀ j, (cen0 d h).Rel (.inr j) ψ (v₁ j)) (h₂ : ∀ j, (cen0 d h).Rel (.inr j) (v₁ j) (v₂ j))
    {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) :
    ∫ x, conj (Kop h U w x) * (c x * ψ x) =
      (∫ x, conj (w x) * (c x * (ham h m U ψ : Pos d → ℂ) x)) + ∫ x, conj (w x) *
        (opX c (∑ j, v₂ j - opP h m ψ) - ∑ j, ((2 * I * h) • opX (pd j c) (v₁ j) +
          (h ^ 2 : ℂ) • opX (pd j (pd j c)) ψ) : L2 d) x := by
  set φ := (asSchwartz fun x => (c x : ℂ) * w x).toLp 2 (volume : Measure (Pos d)) with hφ
  -- the left side
  have hp : ∀ u : L2 d, Pair w (opX c u) ⟪φ, u⟫_ℂ := fun u => pair_opX hc hcc hw u
  have a1 : ∀ᵐ x, conj (Kop h U w x) * (c x * ψ x) =
      (∑ j, conj ((c x : ℂ) * (-(h ^ 2 : ℂ) *
        fderiv ℝ (fun y => fderiv ℝ w y (eb j)) x (eb j))) * ψ x) -
          conj (w x) * opX c (opX U ψ) x := by
    filter_upwards [Op.opX_ae hc (opX U ψ), Op.opX_ae hU ψ] with x e1 e2
    rw [e1, e2, Kop, laplacian_eq hw, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [map_mul, map_sub, Complex.conj_ofReal]
    ring
  have hj := fun j => weak_commutator hc.smooth hcc hw h j (h₁ j) (h₂ j)
  rw [integral_congr_ae a1, integral_sub (integrable_finsetSum _ fun j _ => (hj j).1) (hp _).1,
    integral_finsetSum _ fun j _ => (hj j).1, (hp _).2, Finset.sum_congr rfl fun j _ => (hj j).2]
  -- the right side
  have a2 : ∀ᵐ x, conj (w x) * (c x * (ham h m U ψ : Pos d → ℂ) x) =
      conj (w x) * opX c (ham h m U ψ) x := by
    filter_upwards [Op.opX_ae hc (ham h m U ψ)] with x e1
    rw [e1]
  have a3 := (hp (∑ j, v₂ j - opP h m ψ)).sub (Pair.sum Finset.univ fun j =>
    ((pair_opX (hc.pd_one j) (hasCompactSupport_pd hcc j) hw (v₁ j)).smul (2 * I * h)).add
      ((pair_opX ((hc.pd_one j).pd_one j)
        (hasCompactSupport_pd (hasCompactSupport_pd hcc j) j) hw ψ).smul (h ^ 2 : ℂ)))
  rw [integral_congr_ae a2, (hp _).2, a3.2, ham, _root_.sub_apply, inner_sub_right, inner_sub_right,
    inner_sum, Finset.sum_sub_distrib]
  ring

/-! ## 4. The cut-off functions and the estimate -/

/-- `cb(·-z)` is in a bounded set of `C_b^∞` that does not depend on `z`. -/
theorem exists_cbB_cb (d : ℕ) : ∃ Bc : ℕ → ℝ, (∀ n, 0 ≤ Bc n) ∧
    ∀ z : Pos d, CbB 1 Bc fun x => cb (x - z) := by
  obtain ⟨Bc, h0, h1, -⟩ := Op.exists_cbB_schwartz (Kinetic.toTest (cb : Pos d → ℝ))
  have hcc : HasCompactSupport (cb : Pos d → ℝ) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (3 / 4)) fun x hx => cb_eq_zero (by
      rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)
  have e : (fun p : Pos d => (Kinetic.toTest (cb : Pos d → ℝ) p).re) = cb := by
    funext p
    rw [Kinetic.toTest_apply contDiff_cb hcc, Complex.ofReal_re]
  rw [e] at h1
  exact ⟨Bc, h0, fun z => by simpa only [sub_eq_add_neg] using h1.comp_add (-z)⟩

theorem hasCompactSupport_cb (z : Pos d) : HasCompactSupport fun x => cb (x - z) :=
  HasCompactSupport.intro (isCompact_closedBall z (3 / 4)) fun x hx => cb_eq_zero (by
    rw [mem_closedBall_iff_norm, not_le] at hx; exact hx.le)

/-- The derivative vanishes on an open set where the function is constant. -/
theorem pd_eq_zero_of_open {F : Pos d → ℝ} {O : Set (Pos d)} (hO : IsOpen O) {a : ℝ}
    (hF : ∀ x ∈ O, F x = a) (j : Fin d) : ∀ x ∈ O, pd j F x = 0 := fun x hx => by
  have h1 : F =ᶠ[𝓝 x] fun _ => a := by
    filter_upwards [hO.mem_nhds hx] with y hy using hF y hy
  rw [pd, h1.fderiv_eq]; simp

/-- The first and second derivatives of `cb(·-z)` vanish for `|x-z| < 1/2` and `|x-z| ≥ 1`. -/
theorem pd_cb_eq_zero (z : Pos d) (j : Fin d) {x : Pos d} (hx : ‖x - z‖ < 1 / 2 ∨ 1 ≤ ‖x - z‖) :
    pd j (fun x => cb (x - z)) x = 0 ∧ pd j (pd j fun x => cb (x - z)) x = 0 := by
  have o1 : IsOpen {x : Pos d | ‖x - z‖ < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
  have o2 : IsOpen {x : Pos d | 3 / 4 < ‖x - z‖} := isOpen_lt continuous_const (by fun_prop)
  rcases hx with hx | hx
  · have h1 := pd_eq_zero_of_open o1 (F := fun x => cb (x - z)) (a := 1)
      (fun x hx => cb_eq_one (le_of_lt hx)) j
    exact ⟨h1 x hx, pd_eq_zero_of_open o1 h1 j x hx⟩
  · have h1 := pd_eq_zero_of_open o2 (F := fun x => cb (x - z)) (a := 0)
      (fun x hx => cb_eq_zero (le_of_lt hx)) j
    have hx' : x ∈ {x : Pos d | 3 / 4 < ‖x - z‖} := by
      rw [mem_ofPred_eq]; linarith
    exact ⟨h1 x hx', pd_eq_zero_of_open o2 h1 j x hx'⟩

/-- `B1.far_le` for a bounded function `F`, and `R = f(hD)` or `R = 1`. -/
theorem far_opX (hF : LFrame B K v₀ t₀ m χ κ) (N : ℕ) (f : 𝓢(Pos d, ℂ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ (y : Pos d)
    (F : Pos d → ℝ) (Bc : ℕ → ℝ) (b : ℝ), CbB 1 Bc F → 0 < b → (∀ x, |F x| ≤ b) →
    (∀ x, ‖x - y‖ < 1 / 32 → F x = 0) →
      ‖opX F (Ug h m U t (pt h y χ))‖ ≤ A * b * h ^ N ∧
      ‖opX F (fourierMul (fun ζ => f ((2 * Real.pi * h) • ζ)) (Ug h m U t (pt h y χ)))‖ ≤
        A * b * h ^ N := by
  obtain ⟨A₁, hA₁, H₁⟩ := far_le hF N
  obtain ⟨A₂, hA₂, H₂⟩ := Op.InW_fourierMul (d := d) (2 * (N + d)) f
  refine ⟨A₁ * (1 + A₂), by positivity, fun U hU h hh hh1 t ht y F Bc b hFc hb hFb hF0 => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have e1 : (opX F : L2 d →L[ℂ] L2 d) = (b : ℂ) • mulFn fun x => ((b⁻¹ * F x : ℝ) : ℂ) := by
    rw [← Kinetic.mulFn_const_mul, opX]
    congr 1
    funext x
    rw [← ofReal_mul, mul_inv_cancel_left₀ hb.ne']
  have hm : MemLp (fun x => ((b⁻¹ * F x : ℝ) : ℂ)) ∞ (volume : Measure (Pos d)) :=
    (hFc.const_mul b⁻¹).memLp
  have key : ∀ (R : L2 d →L[ℂ] L2 d) (A' : ℝ), 0 ≤ A' → A' ≤ 1 + A₂ →
      (∀ (z : Phase d) (C : ℝ) (u : L2 d), 0 ≤ C → (cen h z).InW (2 * (N + d)) C u →
        (cen h z).InW (2 * (N + d)) (A' * C) (R u)) →
      ‖opX F (R (Ug h m U t (pt h y χ)))‖ ≤ A₁ * (1 + A₂) * b * h ^ N := fun R A' h0 h1 hR => by
    have h2 := H₁ U hU h hh hh1 t ht y R A' h0 hR _ hm (fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hb),
          inv_mul_le_one₀ hb]
        exact hFb x) (fun x hx => by rw [hF0 x hx, mul_zero, ofReal_zero])
    rw [e1, _root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    calc _ ≤ b * (A₁ * A' * h ^ N) := by gcongr
      _ ≤ b * (A₁ * (1 + A₂) * h ^ N) := by gcongr
      _ = _ := by ring
  constructor
  · simpa using key 1 1 zero_le_one (by linarith)
      fun z C u _ hu => by rw [one_mul, one_apply_eq_self]; exact hu
  · refine key _ A₂ hA₂ (by linarith) fun z C u hC hu => ?_
    have h3 := H₂ (cen h z) hs hs (Real.sqrt_le_one.2 hh1) C u hC hu
    rwa [show (cen h z).a * (cen h z).b = h from Real.mul_self_sqrt hh.le] at h3

/-- A cut-off function in momentum: `1` for `|p| ≤ r`. -/
theorem exists_cutoff (d : ℕ) {r : ℝ} (hr : 0 < r) : ∃ (θ : 𝓢(Pos d, ℂ)) (θ₀ : Pos d → ℝ),
    (∀ p, θ p = (θ₀ p : ℂ)) ∧ Continuous θ₀ ∧ (∀ p, θ₀ p ∈ Icc (0 : ℝ) 1) ∧
      ∀ p, ‖p‖ ≤ r → θ₀ p = 1 := by
  have h1 : ContDiff ℝ ∞ fun p : Pos d => cb ((2 * r)⁻¹ • p) :=
    contDiff_cb.comp (contDiff_const_smul _)
  have h2 : HasCompactSupport fun p : Pos d => cb ((2 * r)⁻¹ • p) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (2 * r)) fun p hp => cb_eq_zero (by
      rw [mem_closedBall_zero_iff, not_le] at hp
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      linarith)
  refine ⟨Kinetic.toTest _, _, Kinetic.toTest_apply h1 h2, h1.continuous, fun p => cb_mem _,
    fun p hp => cb_eq_one ?_⟩
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **The momenta `hD_jψ`, `(hD_j)²ψ`** as `g(hD)ψ + O(h^n)`, `g` a Schwartz function, and
`(|hD|² - m(hD))ψ = O(h^n)`. -/
theorem exists_momenta (hF : LFrame B K v₀ t₀ m χ κ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∃ g : Fin d → 𝓢(Pos d, ℂ),
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ y : Pos d,
    ∃ v₁ v₂ : Fin d → L2 d, (∀ j, (cen0 d h).Rel (.inr j) (Ug h m U t (pt h y χ)) (v₁ j)) ∧
      (∀ j, (cen0 d h).Rel (.inr j) (v₁ j) (v₂ j)) ∧
      (∀ j, ‖v₁ j - fourierMul (fun ζ => g j ((2 * Real.pi * h) • ζ)) (Ug h m U t (pt h y χ))‖ ≤
        A * h ^ n) ∧
      ‖∑ j, v₂ j - opP h m (Ug h m U t (pt h y χ))‖ ≤ A * h ^ n := by
  obtain ⟨A, hA, H⟩ := exists_mult hF n
  have hK := hF.frame.hK
  obtain ⟨θ, θ₀, hθ, hθc, hθm, hθ1⟩ := exists_cutoff d (r := K + 2) (by linarith)
  have hm := hF.frame.hm.cb
  have hB0 : 0 ≤ B 0 := hm.nonneg zero_le_one 0
  refine ⟨A * (1 + B 0), by positivity, fun j => mulp j θ, fun U hU h hh hh1 t ht y => ?_⟩
  set ψ := Ug h m U t (pt h y χ) with hψ
  have hcoord : ∀ (p : Pos d) (j : Fin d), |p j| ≤ ‖p‖ := fun p j => Op.abs_coord_le p j
  have h1θ : ∀ p : Pos d, |1 - θ₀ p| ≤ 1 := fun p =>
    abs_le.2 ⟨by linarith [(hθm p).2], by linarith [(hθm p).1]⟩
  -- the remainders of `p_j` and `p_j²`
  have r1 := fun j : Fin d => H U hU h hh hh1 t ht y (fun p => p j * (1 - θ₀ p)) (by fun_prop)
    (fun p => by
      rw [abs_mul]
      calc _ ≤ ‖p‖ * 1 := mul_le_mul (hcoord p j) (h1θ p) (abs_nonneg _) (norm_nonneg _)
        _ ≤ 1 + ‖p‖ ^ 2 := by nlinarith [sq_nonneg (‖p‖ - 1)])
    (fun p hp => by rw [hθ1 p hp.le, sub_self, mul_zero])
  have r2 := fun j : Fin d => H U hU h hh hh1 t ht y (fun p => p j ^ 2 * (1 - θ₀ p)) (by fun_prop)
    (fun p => by
      rw [abs_mul, abs_pow]
      calc _ ≤ ‖p‖ ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hcoord p j) 2) (h1θ p)
            (abs_nonneg _) (by positivity)
        _ ≤ 1 + ‖p‖ ^ 2 := by linarith)
    (fun p hp => by rw [hθ1 p hp.le, sub_self, mul_zero])
  choose u₁ hu₁ hu₁' using r1
  choose u₂ hu₂ hu₂' using r2
  -- the remainder of `|p|² - m(p)`
  obtain ⟨u₃, hu₃, hu₃'⟩ := H U hU h hh hh1 t ht y (fun p => (1 + B 0)⁻¹ * (‖p‖ ^ 2 - m p))
    (by have := hm.smooth.continuous; fun_prop)
    (fun p => by
      have e1 := hm.abs_le p
      have e2 : |‖p‖ ^ 2 - m p| ≤ ‖p‖ ^ 2 + B 0 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2)]
        linarith
      rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖p‖])
    (fun p hp => by rw [hF.wide p hp.le, sub_self, mul_zero])
  have hg : ∀ f : 𝓢(Pos d, ℂ), MemLp (fun ζ : Pos d => f ((2 * Real.pi * h) • ζ)) ∞ volume :=
    fun f => Ret.memLp_top_schwartz_smul f _
  -- the transforms
  have t1 : ∀ j, ∀ᵐ ζ, (𝓕 (fourierMul (fun ζ => mulp j θ ((2 * Real.pi * h) • ζ)) ψ + u₁ j) :
      L2 d) ζ = ((((2 * Real.pi * h) • ζ) j : ℝ) : ℂ) * (𝓕 ψ : L2 d) ζ := fun j => by
    rw [FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add (𝓕 (fourierMul (fun ζ => mulp j θ ((2 * Real.pi * h) • ζ)) ψ))
      (𝓕 (u₁ j)), Kinetic.fourier_fourierMul_ae (hg (mulp j θ)) ψ, hu₁' j] with ζ e1 e2 e3
    rw [e1, Pi.add_apply, e2, e3, Op.Point.mulp_apply, hθ, smul_eq_mul]
    push_cast
    ring
  have t2 : ∀ j, ∀ᵐ ζ, (𝓕 (fourierMul (fun ζ => mulp j (mulp j θ) ((2 * Real.pi * h) • ζ)) ψ +
      u₂ j) : L2 d) ζ = ((((2 * Real.pi * h) • ζ) j ^ 2 : ℝ) : ℂ) * (𝓕 ψ : L2 d) ζ := fun j => by
    rw [FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add
      (𝓕 (fourierMul (fun ζ => mulp j (mulp j θ) ((2 * Real.pi * h) • ζ)) ψ)) (𝓕 (u₂ j)),
      Kinetic.fourier_fourierMul_ae (hg (mulp j (mulp j θ))) ψ, hu₂' j] with ζ e1 e2 e3
    rw [e1, Pi.add_apply, e2, e3, Op.Point.mulp_apply, Op.Point.mulp_apply, hθ, smul_eq_mul]
    push_cast
    ring
  refine ⟨fun j => fourierMul (fun ζ => mulp j θ ((2 * Real.pi * h) • ζ)) ψ + u₁ j,
    fun j => fourierMul (fun ζ => mulp j (mulp j θ) ((2 * Real.pi * h) • ζ)) ψ + u₂ j,
    fun j => rel_of_fourier hh j (t1 j), fun j => rel_of_fourier hh j ?_, fun j => ?_, ?_⟩
  · filter_upwards [t1 j, t2 j] with ζ e1 e2
    rw [e1, e2]
    push_cast
    ring
  · rw [add_sub_cancel_left]
    refine (hu₁ j).trans ?_
    gcongr
    exact le_mul_of_one_le_right hA (by linarith)
  · have e : ∑ j, (fourierMul (fun ζ => mulp j (mulp j θ) ((2 * Real.pi * h) • ζ)) ψ + u₂ j) -
        opP h m ψ = ((1 + B 0 : ℝ) : ℂ) • u₃ := by
      refine Kinetic.fourier_injective (Lp.ext ?_)
      rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul, FourierTransform.fourier_sum]
      filter_upwards [Lp.coeFn_sub (∑ j, 𝓕 (fourierMul
          (fun ζ => mulp j (mulp j θ) ((2 * Real.pi * h) • ζ)) ψ + u₂ j)) (𝓕 (opP h m ψ)),
        Lp.coeFn_finsetSum Finset.univ fun j => 𝓕 (fourierMul
          (fun ζ => mulp j (mulp j θ) ((2 * Real.pi * h) • ζ)) ψ + u₂ j),
        ae_all_iff.2 t2, Kinetic.fourier_fourierMul_ae (hm.memLp_smul (2 * Real.pi * h)) ψ,
        Lp.coeFn_smul ((1 + B 0 : ℝ) : ℂ) (𝓕 u₃), hu₃'] with ζ e1 e2 e3 e4 e5 e6
      rw [e1, Pi.sub_apply, e2, Finset.sum_apply, Finset.sum_congr rfl fun j _ => e3 j, opP, e4, e5,
        Pi.smul_apply, e6, ← Finset.sum_mul, ← ofReal_sum, smul_eq_mul, smul_eq_mul]
      have e7 : ∑ j, ((2 * Real.pi * h) • ζ) j ^ 2 = ‖(2 * Real.pi * h) • ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
      have e8 : ((1 + B 0 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (1 + B 0 : ℝ) ≠ 0)
      rw [e7, ofReal_mul, ofReal_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ e8, one_mul,
        ofReal_sub]
      ring
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (1 + B 0) * (A * h ^ n) := by gcongr
      _ = _ := by ring

end B1

/-- **`-h²Δ - U` and `m(hD) - U` agree on `ψ(t)` near `y`, up to `O(h^∞)`**, in weak form: `w` is
an arbitrary smooth function without any bound (it will be an eigenfunction on the torus),
`cb(x-z)` a fixed cut-off function in the unit ball around `z`.  The remainder `r` contains the
commutator of `-h²Δ` with the cut-off function and `(-h²Δ - m(hD))ψ`. -/
theorem prop_pt_weak (hF : LFrame B K v₀ t₀ m χ κ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ y z : Pos d, ‖y - z‖ ≤ 1 / 16 →
    ∃ r : L2 d, ‖r‖ ≤ A * h ^ n ∧ (∀ᵐ x, 1 ≤ ‖x - z‖ → r x = 0) ∧
      ∀ w : Pos d → ℂ, ContDiff ℝ ∞ w →
        ∫ x, conj (Kop h U w x) * (cb (x - z) * (Ug h m U t (pt h y χ) : Pos d → ℂ) x) =
          (∫ x, conj (w x) * (cb (x - z) * (ham h m U (Ug h m U t (pt h y χ)) : Pos d → ℂ) x)) +
            ∫ x, conj (w x) * r x := by
  obtain ⟨Bc, hBc, hc⟩ := B1.exists_cbB_cb d
  obtain ⟨A₁, hA₁, g, H₁⟩ := B1.exists_momenta hF n
  choose A₂ hA₂ H₂ using fun j => B1.far_opX hF n (g j)
  set b := 1 + Bc 1 + Bc 2 with hb
  have hb1 := hBc 1
  have hb2 := hBc 2
  have hb0 : 0 < b := by positivity
  refine ⟨A₁ + ∑ j, (2 * (A₂ j * b + b * A₁) + A₂ j * b),
    add_nonneg hA₁ (Finset.sum_nonneg fun j _ => by have := hA₂ j; positivity),
    fun U hU h hh hh1 t ht y z hyz => ?_⟩
  obtain ⟨v₁, v₂, h₁, h₂, hv₁, hv₂⟩ := H₁ U hU h hh hh1 t ht y
  set ψ := Ug h m U t (pt h y χ) with hψ
  set c : Pos d → ℝ := fun x => cb (x - z) with hcdef
  have hcz : CbB 1 Bc c := hc z
  have hcc : HasCompactSupport c := B1.hasCompactSupport_cb z
  have hc1 : ∀ x, |c x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (cb_mem (x - z)).1]; exact (cb_mem (x - z)).2
  have hd1 : ∀ j x, |pd j c x| ≤ b := fun j x => ((hcz.pd_one j).abs_le x).trans (by
    rw [hb]; simp only [zero_add]; linarith)
  have hd2 : ∀ j x, |pd j (pd j c) x| ≤ b := fun j x => ((hcz.pd_pd j j).abs_le x).trans (by
    rw [hb]; simp only [zero_add]; linarith)
  have hnear : ∀ x, ‖x - y‖ < 1 / 32 → ‖x - z‖ < 1 / 2 := fun x hx => by
    have := norm_add_le (x - y) (y - z)
    rw [sub_add_sub_cancel] at this
    linarith
  refine ⟨opX c (∑ j, v₂ j - opP h m ψ) - ∑ j, ((2 * I * h) • opX (pd j c) (v₁ j) +
    (h ^ 2 : ℂ) • opX (pd j (pd j c)) ψ), ?_, ?_,
    fun w hw => B1.weak_form hcz hcc hU.cb h h₁ h₂ hw⟩
  · -- the norm
    have hhn : 0 ≤ h ^ n := by positivity
    have e1 : ‖opX c (∑ j, v₂ j - opP h m ψ)‖ ≤ A₁ * h ^ n :=
      (Op.norm_opX_le zero_le_one hc1 _).trans (by rw [one_mul]; exact hv₂)
    have e2 : ∀ j, ‖(2 * I * h : ℂ) • opX (pd j c) (v₁ j) + (h ^ 2 : ℂ) • opX (pd j (pd j c)) ψ‖ ≤
        (2 * (A₂ j * b + b * A₁) + A₂ j * b) * h ^ n := fun j => by
      have hA := hA₂ j
      obtain ⟨-, f1⟩ := H₂ j U hU h hh hh1 t ht y _ _ b (hcz.pd_one j) hb0 (hd1 j)
        fun x hx => (B1.pd_cb_eq_zero z j (.inl (hnear x hx))).1
      obtain ⟨f2, -⟩ := H₂ j U hU h hh hh1 t ht y _ _ b (hcz.pd_pd j j) hb0 (hd2 j)
        fun x hx => (B1.pd_cb_eq_zero z j (.inl (hnear x hx))).2
      rw [← hψ] at f1 f2
      have f3 : ‖opX (pd j c) (v₁ j)‖ ≤ (A₂ j * b + b * A₁) * h ^ n := by
        have f4 := Op.norm_opX_le hb0.le (hd1 j)
          (v₁ j - fourierMul (fun ζ => g j ((2 * Real.pi * h) • ζ)) ψ)
        rw [map_sub] at f4
        have f5 := norm_le_norm_add_norm_sub'
          (opX (pd j c) (v₁ j)) (opX (pd j c) (fourierMul (fun ζ => g j ((2 * Real.pi * h) • ζ)) ψ))
        have f6 := mul_le_mul_of_nonneg_left (hv₁ j) hb0.le
        linarith
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have n1 : ‖(2 * I * h : ℂ)‖ ≤ 2 := by
        simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hh.le]
        linarith
      have n2 : ‖(h ^ 2 : ℂ)‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
        exact pow_le_one₀ hh.le hh1
      calc _ ≤ 2 * ((A₂ j * b + b * A₁) * h ^ n) + 1 * (A₂ j * b * h ^ n) := by gcongr
        _ = _ := by ring
    calc _ ≤ A₁ * h ^ n + ∑ j, (2 * (A₂ j * b + b * A₁) + A₂ j * b) * h ^ n :=
          (norm_sub_le _ _).trans (add_le_add e1 (norm_sum_le_of_le _ fun j _ => e2 j))
      _ = _ := by rw [← Finset.sum_mul, ← add_mul]
  · -- the support
    have s1 := Lp.coeFn_sub (opX c (∑ j, v₂ j - opP h m ψ))
      (∑ j, ((2 * I * h : ℂ) • opX (pd j c) (v₁ j) + (h ^ 2 : ℂ) • opX (pd j (pd j c)) ψ))
    have s2 := Lp.coeFn_finsetSum Finset.univ
      fun j => (2 * I * h : ℂ) • opX (pd j c) (v₁ j) + (h ^ 2 : ℂ) • opX (pd j (pd j c)) ψ
    have s3 := ae_all_iff.2 fun j => Lp.coeFn_add ((2 * I * h : ℂ) • opX (pd j c) (v₁ j))
      ((h ^ 2 : ℂ) • opX (pd j (pd j c)) ψ)
    have s4 := ae_all_iff.2 fun j => Lp.coeFn_smul (2 * I * h : ℂ) (opX (pd j c) (v₁ j))
    have s5 := ae_all_iff.2 fun j => Lp.coeFn_smul (h ^ 2 : ℂ) (opX (pd j (pd j c)) ψ)
    filter_upwards [s1, s2, s3, s4, s5, Op.opX_ae hcz (∑ j, v₂ j - opP h m ψ),
      ae_all_iff.2 fun j => Op.opX_ae (hcz.pd_one j) (v₁ j),
      ae_all_iff.2 fun j => Op.opX_ae (hcz.pd_pd j j) ψ] with x e1 e2 e3 e4 e5 e6 e7 e8 hx
    have hc0 : c x = 0 := cb_eq_zero (by linarith)
    rw [e1, Pi.sub_apply, e2, Finset.sum_apply, e6, hc0, ofReal_zero, zero_mul, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨g1, g2⟩ := B1.pd_cb_eq_zero z j (.inr hx)
    rw [e3 j, Pi.add_apply, e4 j, e5 j, Pi.smul_apply, Pi.smul_apply, e7 j, e8 j, g1, g2]
    simp

end NextOrder.OneTheorem.Upper
