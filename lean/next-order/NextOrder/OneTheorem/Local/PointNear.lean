module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.Fourth.Rods.LocalityOrbit
public import NextOrder.Returns.Frame
public import NextOrder.Op.NoReturn
public import NextOrder.Op.TimeDecay
public import NextOrder.Assembly.Commutator

/-!
# A point under the propagator stays near the point (package B1, part 1)

`ψ(t) = e^{itH/h} χ(hD)δ_y`, `H = m(hD) - U`, `|t| ≤ t₀`.

* `B1.norm_le_of_weight`, `B1.norm_le_of_weight_fourier`: a function that is dominated by
  `M (1+|x-q|/a)^k |u|`, `u` in the ball `InW k C` at the centre, has a norm `≤ M (d+1)^{k+1} C`;
  the same for the Fourier transform and the momentum of the centre.
* `B1.norm_apply_pt_le`: the point vector is an integral of the packets `pkf h (y,ξ) χ g₀` over
  `ξ`; so a bound for `T pkf` with the factor `(1+|ξ|)^{-(d+1)}` gives a bound for `T χ(hD)δ_y`.
* `B1.exists_packet`: at the time `t`, `|t| ≤ t₀`, the packet is in the ball at a centre within
  `1/64` of `(y,ξ)`, whatever `ξ` is, because `|∇m|, |∇U| ≤ B 1`.
* `B1.far_le`: `F(x) R e^{itH/h} χ(hD)δ_y = O(h^∞)`, if `F = 0` for `|x-y| < 1/32` and `R` maps
  the balls `InW k` into themselves; `prop_pt_near` is the case `R = 1`.
* `pt_tail`, `norm_pt_le`: the case `t = 0`, from the explicit kernel.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex FourierTransform
open Kinetic (Pos fourierMul mulFn)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

namespace B1

/-! ## 1. Functions dominated by a weight -/

/-- `|v| ≤ M (1+|x-q|/a)^k |u|` with `u` in the ball `InW k C` at the centre `(q,·)`. -/
theorem norm_le_of_weight {c : Cen d} {k : ℕ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) {u v : L2 d}
    (hu : c.InW k C u)
    (h : ∀ᵐ x, ‖v x‖ ≤ M * ((1 + ‖c.a⁻¹ • (x - c.q)‖) ^ k * ‖u x‖)) :
    ‖v‖ ≤ M * (d + 1 : ℝ) ^ k * ((d + 1) * C) := by
  obtain ⟨w, hw, hae⟩ := Op.Point.exists_ae_weight_le hC hu
  have hm : ∀ i, MemLp (fun x => ‖w i x‖) 2 (volume : Measure (Pos d)) := fun i =>
    (Lp.memLp (w i)).norm
  let g : Lp ℝ 2 (volume : Measure (Pos d)) := ∑ i, (hm i).toLp
  have hg : ∀ᵐ x, g x = ∑ i, ‖w i x‖ := by
    have h1 := Lp.coeFn_finsetSum Finset.univ fun i => (hm i).toLp
    filter_upwards [h1, ae_all_iff.2 fun i => (hm i).coeFn_toLp] with x h2 h3
    rw [h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h3 i
  have hgn : ‖g‖ ≤ (d + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _i : Option (Fin d), C := Finset.sum_le_sum fun i _ => by
          rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]; exact hw i
      _ = _ := by simp
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := g) ?_).trans
    (mul_le_mul_of_nonneg_left hgn (by positivity))
  filter_upwards [h, hae, hg] with x h1 h2 h3
  have hS : 0 ≤ ∑ i, ‖w i x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [h3, Real.norm_eq_abs, abs_of_nonneg hS, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)

/-- The same for the Fourier transform; the variable is `p = 2πhζ`. -/
theorem norm_le_of_weight_fourier {h : ℝ} (hh : 0 < h) {z : Phase d} {k : ℕ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) {u v : L2 d} (hu : (cen h z).InW k C u)
    (hv : ∀ᵐ ζ, ‖(𝓕 v : L2 d) ζ‖ ≤
      M * ((1 + ‖(2 * Real.pi * h) • ζ - z.2‖ / √h) ^ k * ‖(𝓕 u : L2 d) ζ‖)) :
    ‖v‖ ≤ M * (d + 1 : ℝ) ^ k * ((d + 1) * C) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hpi := Real.pi_pos
  rw [← Lp.norm_fourier_eq]
  refine norm_le_of_weight hC hM ((Op.InW_fourier (cen h z) hs hs k C u).2 hu) ?_
  filter_upwards [hv] with ζ h1
  have e : (cen h z).dual.a⁻¹ • (ζ - (cen h z).dual.q) =
      (√h)⁻¹ • ((2 * Real.pi * h) • ζ - z.2) := by
    have e1 : (√h)⁻¹ * (2 * Real.pi * h) = 2 * Real.pi * √h := by
      rw [inv_mul_eq_iff_eq_mul₀ hs.ne']
      nth_rewrite 1 [← Real.mul_self_sqrt hh.le]
      ring
    have e2 : 2 * Real.pi * √h * (2 * Real.pi * (√h * √h))⁻¹ = (√h)⁻¹ := by
      field_simp
    simp only [Cen.dual, cen, inv_inv, smul_sub, smul_smul]
    rw [e1, e2]
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_eq_div]
  exact h1

/-! ## 2. The point as an integral over packets -/

/-- **From packets to the point.**  A bound for `T pkf h (y,ξ) f g₀` with the integrable factor
`(1+|ξ|)^{-(d+1)}` gives a bound for `T f(hD)δ_y`. -/
theorem norm_apply_pt_le (d : ℕ) : ∃ J : ℝ, 0 ≤ J ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (y : Pos d)
    (f : 𝓢(Pos d, ℂ)) (T : L2 d →L[ℂ] L2 d) (D : ℝ), 0 ≤ D →
    (∀ ξ : Pos d, ‖T (pkf h (y, ξ) f (gau0 0))‖ ≤ D * ((1 + ‖ξ‖) ^ (d + 1))⁻¹) →
      ‖T (pt h y f)‖ ≤ J * (h ^ d)⁻¹ * D := by
  have hi : Integrable (fun ξ : Pos d => ((1 + ‖ξ‖) ^ (d + 1))⁻¹) := by
    have := integrable_one_add_norm (E := Pos d) (μ := volume) (r := (d + 1 : ℕ)) (by simp)
    refine this.congr (.of_forall fun y => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ⟨∫ ξ : Pos d, ((1 + ‖ξ‖) ^ (d + 1))⁻¹, integral_nonneg fun _ => by positivity,
    fun h hh hh1 y f T D hD hT => ?_⟩
  set J := ∫ ξ : Pos d, ((1 + ‖ξ‖) ^ (d + 1))⁻¹ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hpi := Real.pi_gt_three
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hr : 0 < (2 * Real.pi * √h)⁻¹ := by positivity
  set a := T (pt h y f) with ha
  obtain ⟨M, hM, h1, h2⟩ := Ret.exists_symbol (ContinuousLinearMap.adjoint T a) f hh y
  have h3 : ∫ ξ : Pos d, ⟪a, T (pkf h (y, ξ) f (gau0 0))⟫_ℂ =
      ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ((((2 * Real.pi * √h)⁻¹ ^ d)⁻¹ : ℝ) * ⟪a, a⟫_ℂ) := by
    simp only [← ContinuousLinearMap.adjoint_inner_left, h2]
    rw [integral_const_mul, Ret.integral_conv _ _ hM hr, h1, Ret.integral_fourier_gau0, mul_one,
      ContinuousLinearMap.adjoint_inner_left]
  have h4 : ‖∫ ξ : Pos d, ⟪a, T (pkf h (y, ξ) f (gau0 0))⟫_ℂ‖ ≤ ‖a‖ * D * J := by
    rw [hJ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun ξ => ?_)
    rw [mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hT ξ) (norm_nonneg _))
  rw [h3, inner_self_eq_norm_sq_to_K, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    at h4
  have h4' : h ^ (d / 4 : ℝ) * (((2 * Real.pi * √h)⁻¹ ^ d)⁻¹ * ‖a‖ ^ 2) ≤ ‖a‖ * D * J := by
    simpa using h4
  -- the powers of `h`
  have h5 : h ^ d ≤ h ^ (d / 4 : ℝ) * ((2 * Real.pi * √h)⁻¹ ^ d)⁻¹ := by
    have e1 : h ^ d = h ^ (d / 2 : ℝ) * √h ^ d := by
      rw [← Real.rpow_natCast (√h), Ret.sqrt_rpow hh, ← Real.rpow_add hh, ← Real.rpow_natCast]
      congr 1; ring
    rw [e1, inv_pow, inv_inv]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_)
      (pow_le_pow_left₀ hs.le ?_ _) (by positivity) (by positivity)
    · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    · nlinarith
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h6 : h ^ d * ‖a‖ ≤ D * J := by
      refine le_of_mul_le_mul_left ?_ h0
      calc ‖a‖ * (h ^ d * ‖a‖) = h ^ d * ‖a‖ ^ 2 := by ring
        _ ≤ h ^ (d / 4 : ℝ) * ((2 * Real.pi * √h)⁻¹ ^ d)⁻¹ * ‖a‖ ^ 2 := by gcongr
        _ ≤ ‖a‖ * (D * J) := by linarith
    calc ‖a‖ = (h ^ d)⁻¹ * (h ^ d * ‖a‖) := by field_simp
      _ ≤ (h ^ d)⁻¹ * (D * J) := by gcongr
      _ = _ := by ring

/-! ## 3. The packets at the time `t` -/

/-- **The packet at the time `t`** is in the ball at a centre within `1/64` of `(y,ξ)`. -/
theorem exists_packet (hF : LFrame B K v₀ t₀ m χ κ) (k l : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ y ξ : Pos d,
    ∃ z : Phase d, ‖z.1 - y‖ ≤ 1 / 64 ∧ ‖z.2 - ξ‖ ≤ 1 / 64 ∧
      (cen h z).InW k (A * ((1 + ‖ξ‖) ^ l)⁻¹) (Ug h m U t (pkf h (y, ξ) χ (gau0 0))) := by
  obtain ⟨A₁, hA₁, H₁⟩ := Op.InW_pkf χ (gau0 (d := d) 0) k l
  obtain ⟨A₂, hA₂, H₂⟩ := Fourth.R5.propagation_one (d := d) B k t₀
  refine ⟨A₂ * A₁, by positivity, fun U hU h hh hh1 t ht y ξ => ?_⟩
  obtain ⟨q, p, hT, hq, hp⟩ := Op.exists_traj hF.frame.hm.cb hU.cb (y, ξ)
  have hB : 0 ≤ B 1 := hU.cb.nonneg zero_le_one 1
  have hsm : B 1 * |-t| ≤ 1 / 64 := by
    rw [abs_neg]; exact (mul_le_mul_of_nonneg_left ht hB).trans hF.slow
  have key : ∀ g g' : ℝ → Pos d, (∀ s, HasDerivAt g (g' s) s) → (∀ s, ‖g' s‖ ≤ B 1) →
      ‖g (-t) - g 0‖ ≤ 1 / 64 := fun g g' h1 h2 => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := univ)
      (fun r _ => (h1 r).hasDerivWithinAt) (fun r _ => h2 r) convex_univ (mem_univ 0)
      (mem_univ (-t))
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this.trans hsm
  refine ⟨(q (-t), p (-t)), ?_, ?_, ?_⟩
  · simpa [hq] using key q _ hT.hq fun s => hF.frame.hm.cb.norm_gradient_le (p s)
  · simpa [hp] using key p _ hT.hp fun s => hU.cb.norm_gradient_le (q s)
  · have h0 := H₁ h hh hh1 (y, ξ)
    rw [show ((y, ξ) : Phase d) = (q 0, p 0) by rw [hq, hp]] at h0
    have h1 := H₂ h hh hh1 m U hF.frame.hm.cb hU.cb q p hT (-t) (by rwa [abs_neg]) _ _
      (by positivity) h0
    rw [neg_neg, ← mul_assoc] at h1
    simpa only [hq, hp] using h1

/-! ## 4. The mass far from the point -/

/-- **`F(x) R e^{itH/h} χ(hD)δ_y = O(h^N)`**, if `F = 0` for `|x-y| < 1/32` and `R` maps the balls
`InW` into themselves. -/
theorem far_le (hF : LFrame B K v₀ t₀ m χ κ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ (y : Pos d)
    (R : L2 d →L[ℂ] L2 d) (A₁ : ℝ), 0 ≤ A₁ →
    (∀ (z : Phase d) (C : ℝ) (u : L2 d), 0 ≤ C → (cen h z).InW (2 * (N + d)) C u →
      (cen h z).InW (2 * (N + d)) (A₁ * C) (R u)) →
    ∀ F : Pos d → ℂ, MemLp F ∞ (volume : Measure (Pos d)) → (∀ x, ‖F x‖ ≤ 1) →
    (∀ x, ‖x - y‖ < 1 / 32 → F x = 0) →
      ‖mulFn F (R (Ug h m U t (pt h y χ)))‖ ≤ A * A₁ * h ^ N := by
  obtain ⟨A, hA, H⟩ := exists_packet hF (2 * (N + d)) (d + 1)
  obtain ⟨J, hJ, HJ⟩ := norm_apply_pt_le d
  set k := 2 * (N + d) with hk
  refine ⟨J * (64 ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * A)), by positivity,
    fun U hU h hh hh1 t ht y R A₁ hA₁ hR F hFm hF1 hF0 => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 := HJ h hh hh1 y χ ((mulFn F).comp (R.comp (Ug h m U t)))
    ((64 * √h) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * (A₁ * A))) (by positivity) fun ξ => by
      obtain ⟨z, hz, -, hu⟩ := H U hU h hh hh1 t ht y ξ
      have h2 := hR z _ _ (by positivity) hu
      refine (norm_le_of_weight (M := (64 * √h) ^ k) (by positivity) (by positivity) h2 ?_).trans
        (le_of_eq (by ring))
      filter_upwards [Kinetic.mulFn_ae hFm (R (Ug h m U t (pkf h (y, ξ) χ (gau0 0))))] with x hx
      simp only [ContinuousLinearMap.comp_apply]
      rw [hx, norm_smul, ← mul_assoc, ← mul_pow]
      by_cases hxy : ‖x - y‖ < 1 / 32
      · rw [hF0 x hxy, norm_zero, zero_mul]; positivity
      · refine mul_le_mul_of_nonneg_right ((hF1 x).trans (one_le_pow₀ ?_)) (norm_nonneg _)
        have h3 : 1 / 64 ≤ ‖x - z.1‖ := by
          have := norm_add_le (x - z.1) (z.1 - y)
          rw [sub_add_sub_cancel] at this
          linarith [not_lt.1 hxy]
        have e : 64 * √h * (1 + ‖(√h)⁻¹ • (x - z.1)‖) = 64 * √h + 64 * ‖x - z.1‖ := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
          field_simp
        simp only [cen]
        rw [e]
        linarith
  refine h1.trans (le_of_eq ?_)
  have e : √h ^ k = h ^ N * h ^ d := by
    rw [hk, pow_mul, Real.sq_sqrt hh.le, pow_add]
  rw [mul_pow, e]
  field_simp

end B1

/-- `ψ(t)` is `O(h^∞)` in `L²` at the distance `1/32` from `y`. -/
theorem prop_pt_near (hF : LFrame B K v₀ t₀ m χ κ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ t, |t| ≤ t₀ → ∀ y : Pos d,
      ∫ x in {x | 1 / 32 ≤ ‖x - y‖}, ‖(Ug h m U t (pt h y χ) : Pos d → ℂ) x‖ ^ 2 ≤ A * h ^ n := by
  obtain ⟨A, hA, H⟩ := B1.far_le hF n
  refine ⟨A ^ 2, by positivity, fun U hU h hh hh1 t ht y => ?_⟩
  set ψ := Ug h m U t (pt h y χ) with hψ
  set S : Set (Pos d) := {x | 1 / 32 ≤ ‖x - y‖} with hS
  have hSm : MeasurableSet S := by
    rw [hS]; exact measurableSet_le measurable_const (by fun_prop)
  have hFm := Kinetic.memLp_top_indicator hSm
  have h1 := H U hU h hh hh1 t ht y 1 1 zero_le_one
    (fun z C u _ hu => by rw [one_mul, one_apply_eq_self]; exact hu) _ hFm
    (fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; simp
      · rw [indicator_of_notMem hx]; simp)
    (fun x hx => indicator_of_notMem (by rw [hS, mem_ofPred_eq]; exact not_le.2 hx) _)
  rw [one_apply_eq_self, mul_one, ← hψ] at h1
  have h2 : ∫ x in S, ‖ψ x‖ ^ 2 = ‖mulFn (S.indicator fun _ => (1 : ℂ)) ψ‖ ^ 2 := by
    rw [← (Kinetic.integral_norm_sq_lp _).2, ← integral_indicator hSm]
    refine integral_congr_ae ?_
    filter_upwards [Kinetic.mulFn_ae hFm ψ] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp [indicator_of_mem hxS]
    · simp [indicator_of_notMem hxS]
  rw [h2]
  calc _ ≤ (A * h ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = A ^ 2 * h ^ n * h ^ n := by ring
    _ ≤ A ^ 2 * h ^ n * 1 := by gcongr; exact pow_le_one₀ hh.le hh1
    _ = _ := mul_one _

/-- The point vectors themselves are concentrated near the point: the case `t = 0`, for all Schwartz
functions `f` and all distances. -/
theorem pt_tail (f : 𝓢(Pos d, ℂ)) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (y : Pos d)
    (s : ℝ), 0 < s → ∫ x in {x | s ≤ ‖x - y‖}, ‖(pt h y f : Pos d → ℂ) x‖ ^ 2 ≤
      A * (h ^ d)⁻¹ * (h / s) ^ n := by
  set g : 𝓢(Pos d, ℂ) := 𝓕⁻ f with hg
  obtain ⟨C, hC, hCb⟩ := Ret.exists_norm_le_schwartz g
  have hi : Integrable fun x : Pos d => ‖x‖ ^ n * ‖g x‖ ^ 2 := by
    refine ((g.integrable_pow_mul volume n).const_mul C).mono' (by fun_prop)
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ = ‖x‖ ^ n * ‖g x‖ * ‖g x‖ := by ring
      _ ≤ ‖x‖ ^ n * ‖g x‖ * C := by gcongr; exact hCb x
      _ = _ := by ring
  have hpi := Real.pi_gt_three
  set I := ∫ x : Pos d, ‖x‖ ^ n * ‖g x‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  refine ⟨(2 * Real.pi) ^ n * I, by positivity, fun h hh hh1 y s hs => ?_⟩
  set c := 2 * Real.pi * h with hc
  have hc0 : 0 < c := by positivity
  set S : Set (Pos d) := {x | s ≤ ‖x - y‖} with hS
  have hSm : MeasurableSet S := by
    rw [hS]; exact measurableSet_le measurable_const (by fun_prop)
  set G : Pos d → ℝ := fun x => ((c ^ d)⁻¹) ^ 2 * (c / s) ^ n * (‖c⁻¹ • x‖ ^ n * ‖g (c⁻¹ • x)‖ ^ 2)
    with hG
  have hGi : Integrable G := (hi.comp_smul (inv_ne_zero hc0.ne')).const_mul _
  have hGv : ∫ x, G x = (c ^ d)⁻¹ * (c / s) ^ n * I := by
    have h1 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Pos d))
      (fun x => ‖x‖ ^ n * ‖g x‖ ^ 2) hc0.le
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at h1
    rw [hG, integral_const_mul, h1, ← hI]
    field_simp
  have h2 : ∫ x in S, ‖(pt h y f : Pos d → ℂ) x‖ ^ 2 ≤ ∫ x, G (x - y) := by
    rw [← integral_indicator hSm]
    refine integral_mono_ae ((Kinetic.integral_norm_sq_lp (pt h y f)).1.indicator hSm)
      (hGi.comp_sub_right y) ?_
    filter_upwards [Kinetic.shift_checkLp_ae (ptS h f) y] with x hx
    by_cases hxS : x ∈ S
    · have hx1 : 1 ≤ (c / s) ^ n * ‖c⁻¹ • (x - y)‖ ^ n := by
        rw [← mul_pow, norm_smul, norm_inv, Real.norm_of_nonneg hc0.le]
        refine one_le_pow₀ ?_
        rw [show c / s * (c⁻¹ * ‖x - y‖) = ‖x - y‖ / s by field_simp, one_le_div hs]
        exact hxS
      rw [indicator_of_mem hxS, pt, hx, Asm.fourierInv_ptS hh, norm_smul, norm_inv, norm_pow,
        Real.norm_of_nonneg hc0.le, mul_pow]
      calc _ = ((c ^ d)⁻¹) ^ 2 * ‖g (c⁻¹ • (x - y))‖ ^ 2 * 1 := by rw [mul_one]
        _ ≤ ((c ^ d)⁻¹) ^ 2 * ‖g (c⁻¹ • (x - y))‖ ^ 2 * ((c / s) ^ n * ‖c⁻¹ • (x - y)‖ ^ n) := by
          gcongr
        _ = _ := by rw [hG]; ring
    · rw [indicator_of_notMem hxS]
      simp only [hG]
      positivity
  rw [integral_sub_right_eq_self G y, hGv] at h2
  refine h2.trans ?_
  have e : (c / s) ^ n = (2 * Real.pi) ^ n * (h / s) ^ n := by
    rw [← mul_pow]; congr 1; rw [hc]; ring
  have h3 : (c ^ d)⁻¹ ≤ (h ^ d)⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hh.le ?_ _)
    rw [hc]; nlinarith
  calc _ ≤ (h ^ d)⁻¹ * (c / s) ^ n * I := by gcongr
    _ = _ := by rw [e]; ring

/-- The norm of the point vectors. -/
theorem norm_pt_le (f : 𝓢(Pos d, ℂ)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → ∀ y : Pos d,
    ‖pt h y f‖ ^ 2 ≤ A * (h ^ d)⁻¹ := by
  refine ⟨‖f.toLp 2 (volume : Measure (Pos d))‖ ^ 2, by positivity, fun h hh y => ?_⟩
  have hpi := Real.pi_gt_three
  rw [← Op.Point.norm_pt_sq hh y f, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le ?_ _) (by positivity)
  nlinarith

end NextOrder.OneTheorem.Upper
