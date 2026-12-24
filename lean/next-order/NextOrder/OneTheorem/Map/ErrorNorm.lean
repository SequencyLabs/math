module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Map.ClassM
public import NextOrder.OneTheorem.Map.RayBounds

/-!
# The size of the density errors (Lemma 15 of `PROOF.md`): `N19`

`NN2 = ∫ m_r² M^{-ups} |x|^{-d} + ∫ r² M^{-ups+2δ} j^d` is bounded for an error `r` with

* `|r| ≤ A' h M^be j^{-d}` outside `B_R`, `be = 1-1/d-δ`,
* `r = h(μχ₀+g)` in `B_R`, `‖g‖_{L²(B_R)} ≤ η`, `supp χ₀ ⊆ B_1`.

Notation: `u = ups = 7/4-2/d`, `w = -ups+2δ`, `aa A = |A 0|+1`.  Minkowski's inequality is replaced
by `(a+b)² ≤ 2a²+2b²`; the constants are free.  The integrals over the tail need no polar
coordinates.
The part `μχ₀` does not contribute to `m_r` for `|x| > r₀ ≥ 1`.  Exponents: `2be-ups = 1/4-2δ`,
`2be-ups+2δ = 1/4`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.E1

variable {d : ℕ} {ρ : Pos d → ℝ} {ε r₀ δ : ℝ} {A : ℕ → ℝ}

/-! ## The weights outside `B_R` -/

/-- A power of `ℓ` with a small exponent. -/
theorem H_pow {a σ h : ℝ} (hh : 0 < h) :
    ((1 + d : ℝ) * h ^ (-a)) ^ σ = (1 + d : ℝ) ^ σ * h ^ (-(a * σ)) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le]
  congr 2; ring

theorem spread {X Y s t : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X * s + Y * t ≤ (X + Y) * s + (X + Y) * t := by
  nlinarith [mul_nonneg hX ht, mul_nonneg hY hs]

theorem algebra_one (c N M G m D e s : ℝ) :
    c ^ 2 * (2 * ((N / e) ^ 2 + (M * G / s) ^ 2)) * m * D =
      2 * c ^ 2 / e ^ 2 * (N ^ 2 * m) * D + 2 * c ^ 2 / s ^ 2 * G ^ 2 * (M ^ 2 * m) * D := by
  ring

/-- The first integral in `NN2` outside `B_R`, pointwise. -/
theorem weight_one (hd : 2 ≤ d) (hε : 0 < ε) (hr : 1 ≤ r₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 32)
    (A : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : 2 * σ ≤ ε * (1 / 4 - 2 * δ))
    (hσ2 : 3 * (aa A * σ) ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h ℓ : ℝ) (f j : Pos d → ℝ) (R : ℝ), TorusD ρ ε r₀ δ A h ℓ f j → 0 < h →
      h ≤ 1 → (∀ x ∈ BR d R, M0 d h ≤ Mr ρ x) → r₀ ≤ R → ∀ x ∈ centredCell d ℓ, r₀ ≤ ‖x‖ →
      max 1 (R / ‖x‖) • x ∈ centredCell d ℓ →
      ((2 * aa A) ^ d * aa A ^ (1 - 1 / d - δ : ℝ) *
        (Mt f j (max 1 (R / ‖x‖) • x) ^ (1 - 1 / d - δ : ℝ) / (ε * (1 - 1 / d - δ : ℝ)) +
          M0 d h ^ (1 - 1 / d - δ : ℝ) * ((1 + d) * h ^ (-aa A)) ^ σ / σ)) ^ 2 *
        (Mt f j x ^ (-(7 / 4 - 2 / d) : ℝ) * (‖x‖ ^ d)⁻¹) ≤
      C * (R ^ (-σ) + h ^ (1 / 16 : ℝ)) * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  have hd0 : (0 : ℝ) < 1 / d := by positivity
  have hdd : (2 : ℝ) / d = 2 * (1 / d) := by ring
  set be : ℝ := 1 - 1 / d - δ with hbe
  set u : ℝ := 7 / 4 - 2 / d with hu
  set q : ℝ := 1 / 4 - 2 * δ with hq
  have hbe0 : 0 < be := by rw [hbe]; linarith
  have hu0 : 0 < u := by rw [hu, hdd]; linarith
  have hu1 : u ≤ 7 / 4 := by rw [hu, hdd]; linarith
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q ≤ 1 := by rw [hq]; linarith
  have ebq : be * 2 + -u = q := by rw [hbe, hu, hq, hdd]; ring
  have ha := aa_pos (A := A)
  set a : ℝ := aa A with ha'
  set c₁ : ℝ := (2 * a) ^ d * a ^ be with hc₁
  set c₂ : ℝ := (a ^ 2) ^ q * r₀ ^ (ε * q) with hc₂
  set K₁ : ℝ := 2 * c₁ ^ 2 * (2 * a) ^ u / (ε * be) ^ 2 with hK₁
  set K₂ : ℝ := 2 * c₁ ^ 2 * a ^ u / σ ^ 2 with hK₂
  set k : ℝ := 2 ^ (d + σ : ℝ) with hk
  have hr0 : 0 < r₀ := by linarith
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have hk0 : 0 < k := by positivity
  set D₁ : ℝ := (1 + d : ℝ) ^ σ with hD₁
  have hD₁0 : 0 < D₁ := by positivity
  refine ⟨(K₁ * c₂ + (K₁ * a ^ q * D₁ + K₂ * D₁ ^ 3)) * k, by positivity,
    fun h ℓ f j R T hh hh1 hΩ hR x hx hxr hc => ?_⟩
  have hx1 : 1 ≤ ‖x‖ := hr.trans hxr
  have hx0 : 0 < ‖x‖ := by linarith
  have hR0 : 0 < R := by linarith
  have hM0 := M0_pos (d := d) hh
  have hm := Mt_pos T x
  set m : ℝ := Mt f j x
  have hN := Mt_pos T (max 1 (R / ‖x‖) • x)
  have hedge := Mt_edge T hε hh hΩ hxr hr hc
  have htail := tail_pow T (by omega) hr hh hh1 hq0 hq1 hσ hσ1 hR hxr (y := max 1 (R / ‖x‖) • x)
    (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left hx0.le (le_max_left _ _))
    (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R = R / ‖x‖ * ‖x‖ := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _) hc
  set N : ℝ := Mt f j (max 1 (R / ‖x‖) • x)
  have hlow : h ^ δ * M0 d h ≤ a * m :=
    (T.lower x).trans (mul_le_mul_of_nonneg_right le_aa hm.le)
  have hD0 : 0 < (‖x‖ ^ d)⁻¹ := by positivity
  set D : ℝ := (‖x‖ ^ d)⁻¹
  have hP0 : 0 < (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by positivity
  have F1 : ‖x‖ ^ (-σ) * D ≤ k * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := norm_pow_one hσ hx1
  have F2 := norm_pow_two T hσ hh hh1 hx1 hx
  rw [H_pow hh] at F2 ⊢
  set P : ℝ := (1 + ‖x‖) ^ (-(d + σ) : ℝ)
  set g : ℝ := h ^ (-(aa A * σ)) with hg
  have hg0 : 0 < g := by positivity
  -- the two parts
  have a1 : (N ^ be) ^ 2 * m ^ (-u) ≤ (2 * a) ^ u * N ^ q := by
    have h1 : m ^ (-u) ≤ (N / (2 * a)) ^ (-u) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
        (by linarith)
    calc (N ^ be) ^ 2 * m ^ (-u) ≤ (N ^ be) ^ 2 * (N / (2 * a)) ^ (-u) := by gcongr
      _ = (2 * a) ^ u * (N ^ (be * 2) * N ^ (-u)) := by
          rw [Real.div_rpow hN.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2 * a),
            div_inv_eq_mul, Real.rpow_mul hN.le, Real.rpow_two]
          ring
      _ = _ := by rw [← Real.rpow_add hN, ebq]
  have a2 : (M0 d h ^ be) ^ 2 * m ^ (-u) ≤ a ^ u * h ^ (q - δ * u) := by
    have h1 : m ^ (-u) ≤ (h ^ δ * M0 d h / a) ^ (-u) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ ha]; linarith)
        (by linarith)
    calc (M0 d h ^ be) ^ 2 * m ^ (-u) ≤ (M0 d h ^ be) ^ 2 * (h ^ δ * M0 d h / a) ^ (-u) := by
          gcongr
      _ = a ^ u * (h ^ (-(δ * u)) * (M0 d h ^ (be * 2) * M0 d h ^ (-u))) := by
          rw [Real.div_rpow (by positivity) ha.le, Real.rpow_neg ha.le, div_inv_eq_mul,
            Real.mul_rpow (by positivity) hM0.le, ← Real.rpow_mul hh.le, Real.rpow_mul hM0.le,
            Real.rpow_two, mul_neg]
          ring
      _ = a ^ u * (h ^ (-(δ * u)) * M0 d h ^ q) := by rw [← Real.rpow_add hM0, ebq]
      _ ≤ a ^ u * (h ^ (-(δ * u)) * h ^ q) := by
          gcongr
          exact M0_le (by omega) hh hh1
      _ = _ := by rw [← Real.rpow_add hh]; congr 2; ring
  have b1 : h ^ q * g ≤ h ^ (1 / 16 : ℝ) := by
    rw [hg, ← Real.rpow_add hh]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
    rw [hq]
    have : 0 < aa A * σ := by positivity
    linarith
  have b2 : h ^ (q - δ * u) * g ^ 3 ≤ h ^ (1 / 16 : ℝ) := by
    have e1 : g ^ 3 = h ^ (-(3 * (aa A * σ))) := by
      rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
    rw [e1, ← Real.rpow_add hh]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
    have : δ * u ≤ 1 / 32 * (7 / 4) := mul_le_mul hδ1 hu1 hu0.le (by norm_num)
    rw [hq]
    linarith
  calc _ = c₁ ^ 2 * (N ^ be / (ε * be) + M0 d h ^ be * (D₁ * g) / σ) ^ 2 * m ^ (-u) * D := by
        rw [mul_pow, ← mul_assoc]
    _ ≤ c₁ ^ 2 * (2 * ((N ^ be / (ε * be)) ^ 2 + (M0 d h ^ be * (D₁ * g) / σ) ^ 2)) *
          m ^ (-u) * D := by
        gcongr
        exact add_sq_le
    _ = 2 * c₁ ^ 2 / (ε * be) ^ 2 * ((N ^ be) ^ 2 * m ^ (-u)) * D +
          2 * c₁ ^ 2 / σ ^ 2 * (D₁ * g) ^ 2 * ((M0 d h ^ be) ^ 2 * m ^ (-u)) * D :=
        algebra_one _ _ _ _ _ _ _ _
    _ ≤ 2 * c₁ ^ 2 / (ε * be) ^ 2 * ((2 * a) ^ u *
          (c₂ * (R ^ (-σ) * ‖x‖ ^ (-σ)) + a ^ q * h ^ q)) * D +
          2 * c₁ ^ 2 / σ ^ 2 * (D₁ * g) ^ 2 * (a ^ u * h ^ (q - δ * u)) * D := by
        have a1' := a1.trans (mul_le_mul_of_nonneg_left htail (by positivity))
        gcongr
    _ = K₁ * c₂ * R ^ (-σ) * (‖x‖ ^ (-σ) * D) +
          (K₁ * a ^ q * h ^ q + K₂ * D₁ ^ 2 * g ^ 2 * h ^ (q - δ * u)) * D := by
        rw [hK₁, hK₂]; ring
    _ ≤ K₁ * c₂ * R ^ (-σ) * (k * P) +
          (K₁ * a ^ q * h ^ q + K₂ * D₁ ^ 2 * g ^ 2 * h ^ (q - δ * u)) * (D₁ * g * (k * P)) := by
        gcongr
    _ = K₁ * c₂ * R ^ (-σ) * (k * P) +
          (K₁ * a ^ q * D₁ * (h ^ q * g) + K₂ * D₁ ^ 3 * (h ^ (q - δ * u) * g ^ 3)) *
            (k * P) := by ring
    _ ≤ K₁ * c₂ * R ^ (-σ) * (k * P) +
          (K₁ * a ^ q * D₁ * h ^ (1 / 16 : ℝ) + K₂ * D₁ ^ 3 * h ^ (1 / 16 : ℝ)) * (k * P) := by
        gcongr
    _ = (K₁ * c₂ * R ^ (-σ) + (K₁ * a ^ q * D₁ + K₂ * D₁ ^ 3) * h ^ (1 / 16 : ℝ)) * (k * P) := by
        ring
    _ ≤ ((K₁ * c₂ + (K₁ * a ^ q * D₁ + K₂ * D₁ ^ 3)) * R ^ (-σ) +
          (K₁ * c₂ + (K₁ * a ^ q * D₁ + K₂ * D₁ ^ 3)) * h ^ (1 / 16 : ℝ)) * (k * P) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact spread (by positivity) (by positivity) (by positivity) (by positivity)
    _ = _ := by ring

/-- The second integral in `NN2` outside `B_R`, pointwise. -/
theorem weight_two (hd : 1 ≤ d) (hr : 1 ≤ r₀) (A : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : 2 * σ ≤ ε * (1 / 4)) (hσ2 : 3 * (aa A * σ) ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h ℓ : ℝ) (f j : Pos d → ℝ) (R : ℝ), TorusD ρ ε r₀ δ A h ℓ f j → 0 < h →
      h ≤ 1 → r₀ ≤ R → ∀ x ∈ centredCell d ℓ, R ≤ ‖x‖ →
      Mt f j x ^ (1 / 4 : ℝ) * (j x ^ d)⁻¹ ≤
        C * (R ^ (-σ) + h ^ (1 / 16 : ℝ)) * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
  have ha := aa_pos (A := A)
  have hr0 : 0 < r₀ := by linarith
  set a : ℝ := aa A with ha'
  set c₂ : ℝ := (a ^ 2) ^ (1 / 4 : ℝ) * r₀ ^ (ε * (1 / 4)) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set k : ℝ := 2 ^ (d + σ : ℝ) with hk
  have hk0 : 0 < k := by positivity
  set D₁ : ℝ := (1 + d : ℝ) ^ σ with hD₁
  have hD₁0 : 0 < D₁ := by positivity
  set B : ℝ := (2 * a) ^ d with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * (c₂ + a ^ (1 / 4 : ℝ) * D₁) * k, by positivity,
    fun h ℓ f j R T hh hh1 hR x hx hxR => ?_⟩
  have hxr : r₀ ≤ ‖x‖ := hR.trans hxR
  have hx1 : 1 ≤ ‖x‖ := hr.trans hxr
  have hx0 : 0 < ‖x‖ := by linarith
  have hR0 : 0 < R := by linarith
  have htail := tail_pow T hd hr hh hh1 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hσ hσ1 hR hxr
    le_rfl hxR hx
  have hj : (j x ^ d)⁻¹ ≤ B * (‖x‖ ^ d)⁻¹ := by
    refine (jinv_le T hx).trans ?_
    gcongr; linarith
  have hj0 := (T.pos x).2
  have F1 : ‖x‖ ^ (-σ) * (‖x‖ ^ d)⁻¹ ≤ k * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := norm_pow_one hσ hx1
  have F2 := norm_pow_two T hσ hh hh1 hx1 hx
  rw [H_pow hh] at F2
  have hD0 : 0 < (‖x‖ ^ d)⁻¹ := by positivity
  set D : ℝ := (‖x‖ ^ d)⁻¹
  set g : ℝ := h ^ (-(aa A * σ)) with hg
  have hg0 : 0 < g := by positivity
  have b1 : h ^ (1 / 4 : ℝ) * g ≤ h ^ (1 / 16 : ℝ) := by
    rw [hg, ← Real.rpow_add hh]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
    have : 0 < aa A * σ := by positivity
    linarith
  have hP0 : 0 < (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by positivity
  set P : ℝ := (1 + ‖x‖) ^ (-(d + σ) : ℝ)
  calc _ ≤ (c₂ * (R ^ (-σ) * ‖x‖ ^ (-σ)) + a ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ)) * (B * D) := by
        gcongr
    _ = B * (c₂ * R ^ (-σ) * (‖x‖ ^ (-σ) * D) + a ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) * D) := by ring
    _ ≤ B * (c₂ * R ^ (-σ) * (k * P) + a ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) *
          (D₁ * g * (k * P))) := by gcongr
    _ = B * (c₂ * R ^ (-σ) + a ^ (1 / 4 : ℝ) * D₁ * (h ^ (1 / 4 : ℝ) * g)) * (k * P) := by ring
    _ ≤ B * (c₂ * R ^ (-σ) + a ^ (1 / 4 : ℝ) * D₁ * h ^ (1 / 16 : ℝ)) * (k * P) := by gcongr
    _ ≤ B * ((c₂ + a ^ (1 / 4 : ℝ) * D₁) * R ^ (-σ) + (c₂ + a ^ (1 / 4 : ℝ) * D₁) *
          h ^ (1 / 16 : ℝ)) * (k * P) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB0.le) (by positivity)
        exact spread (by positivity) (by positivity) (by positivity) (by positivity)
    _ = _ := by ring

/-! ## The first integral -/

theorem ennreal_add_sq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  have e : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  rw [e] at h
  simpa [ENNReal.rpow_two, mul_add] using h

/-- The part of the error in `B_R` that is not `μχ₀`. -/
def innerG (h μ R : ℝ) (r χ₀ : Pos d → ℝ) : Pos d → ℝ≥0∞ :=
  (BR d R).indicator fun y => ENNReal.ofReal |r y / h - μ * χ₀ y|

theorem measurable_innerG {h μ R : ℝ} {r χ₀ : Pos d → ℝ} (hr : Continuous r) (hχ : Continuous χ₀) :
    Measurable (innerG h μ R r χ₀) := by
  refine Measurable.indicator ?_ measurableSet_ball
  exact ENNReal.measurable_ofReal.comp
    ((hr.div_const h).sub (continuous_const.mul hχ)).abs.measurable

theorem lintegral_innerG_sq {h μ R η : ℝ} {r χ₀ : Pos d → ℝ} (hr : Continuous r)
    (hχ : Continuous χ₀) (hη : ∫ x in Metric.ball (0 : Pos d) R, (r x / h - μ * χ₀ x) ^ 2 ≤ η ^ 2) :
    ∫⁻ x, innerG h μ R r χ₀ x ^ 2 ≤ ENNReal.ofReal (η ^ 2) := by
  have hc : Continuous fun x => (r x / h - μ * χ₀ x) ^ 2 :=
    ((hr.div_const h).sub (continuous_const.mul hχ)).pow 2
  have e : (fun x => innerG h μ R r χ₀ x ^ 2) =
      (BR d R).indicator fun x => ENNReal.ofReal ((r x / h - μ * χ₀ x) ^ 2) := by
    funext x
    by_cases hx : x ∈ BR d R
    · simp only [innerG, indicator_of_mem hx]
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · simp only [innerG, indicator_of_notMem hx]; simp
  rw [e, lintegral_indicator measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal (intB hc) (.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hη

/-- **The mass of the error on a ray**: a part inside `B_R` and a part outside. -/
theorem rayMass_le {h ℓ R μ A' be : ℝ} {f j r χ₀ : Pos d → ℝ} (T : TorusD ρ ε r₀ δ A h ℓ f j)
    (hh : 0 < h) (hr : 1 ≤ r₀) (hR : r₀ ≤ R) (hχ : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (ho : ∀ x ∈ centredCell d ℓ, R ≤ ‖x‖ →
      |r x| ≤ A' * (h * Mt f j x ^ be * (j x ^ d)⁻¹)) {x : Pos d} (hx : r₀ < ‖x‖) :
    ENNReal.ofReal (rayMass ℓ r x) ≤
      ENNReal.ofReal (h * R ^ d) *
        (∫⁻ t in Icc 1 R, ENNReal.ofReal (t ^ (d - 1)) * innerG h μ R r χ₀ (t • x)) +
      ENNReal.ofReal (|A'| * h) * (ENNReal.ofReal (‖x‖ ^ d) *
        ∫⁻ t in {t : ℝ | max 1 (R / ‖x‖) ≤ t ∧ t • x ∈ centredCell d ℓ},
          ENNReal.ofReal (Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹ * t ^ (d - 1))) := by
  have hx1 : 1 < ‖x‖ := by linarith
  have hx0 : 0 < ‖x‖ := by linarith
  have hR0 : 0 < R := by linarith
  have hsm : Measurable fun t : ℝ => t • x := by fun_prop
  have hcell : MeasurableSet (centredCell d ℓ) :=
    (isTiling_centredCell (d := d) (by linarith [T.side] : 0 < ℓ)).measurableSet
  set S : Set ℝ := {t : ℝ | 1 ≤ t ∧ t • x ∈ centredCell d ℓ} with hS
  have hSm : MeasurableSet S := measurableSet_Ici.inter (hcell.preimage hsm)
  set E : Set ℝ := {t : ℝ | ‖t • x‖ < R} with hE
  have hEm : MeasurableSet E := measurableSet_lt hsm.norm measurable_const
  have hn : ∀ t : ℝ, 1 ≤ t → ‖t • x‖ = t * ‖x‖ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  -- inside
  have p1 : ENNReal.ofReal (‖x‖ ^ d) * ∫⁻ t in S ∩ E, ENNReal.ofReal (|r (t • x)| * t ^ (d - 1)) ≤
      ENNReal.ofReal (h * R ^ d) *
        ∫⁻ t in Icc 1 R, ENNReal.ofReal (t ^ (d - 1)) * innerG h μ R r χ₀ (t • x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' (hSm.inter hEm) fun t ht => ?_).trans
      (lintegral_mono_set fun t ht => ?_)
    · have ht1 : 1 ≤ t := ht.1.1
      have ht0 : 0 < t := by linarith
      have h1 : ‖t • x‖ < R := ht.2
      have h2 : t • x ∈ BR d R := by simpa [BR] using h1
      rw [hn t ht1] at h1
      have h3 : χ₀ (t • x) = 0 := hχ _ (by rw [hn t ht1]; nlinarith)
      have h4 : ‖x‖ ≤ R := by nlinarith
      rw [innerG, indicator_of_mem h2, h3, mul_zero, sub_zero, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : h * R ^ d * (t ^ (d - 1) * |r (t • x) / h|) =
          R ^ d * (|r (t • x)| * t ^ (d - 1)) := by
        rw [abs_div, abs_of_pos hh]; field_simp
      rw [e]
      gcongr
    · have ht1 : 1 ≤ t := ht.1.1
      have h1 : ‖t • x‖ < R := ht.2
      rw [hn t ht1] at h1
      exact ⟨ht1, by nlinarith⟩
  -- outside
  have p2 : ENNReal.ofReal (‖x‖ ^ d) * ∫⁻ t in S \ E, ENNReal.ofReal (|r (t • x)| * t ^ (d - 1)) ≤
      ENNReal.ofReal (|A'| * h) * (ENNReal.ofReal (‖x‖ ^ d) *
        ∫⁻ t in {t : ℝ | max 1 (R / ‖x‖) ≤ t ∧ t • x ∈ centredCell d ℓ},
          ENNReal.ofReal (Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹ * t ^ (d - 1))) := by
    rw [mul_left_comm]
    gcongr ENNReal.ofReal (‖x‖ ^ d) * ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' (hSm.diff hEm) fun t ht => ?_).trans
      (lintegral_mono_set fun t ht => ?_)
    · have ht0 : 0 < t := by linarith [ht.1.1]
      have h1 : R ≤ ‖t • x‖ := not_lt.1 ht.2
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := ho _ ht.1.2 h1
      have h3 := Mt_pos T (t • x)
      have h4 := (T.pos (t • x)).2
      have h5 : |r (t • x)| ≤ |A'| * (h * Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹) :=
        h2.trans (mul_le_mul_of_nonneg_right (le_abs_self A') (by positivity))
      calc |r (t • x)| * t ^ (d - 1) ≤
            |A'| * (h * Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹) * t ^ (d - 1) := by gcongr
        _ = _ := by ring
    · have ht1 : 1 ≤ t := ht.1.1
      have h1 : R ≤ ‖t • x‖ := not_lt.1 ht.2
      rw [hn t ht1] at h1
      exact ⟨max_le ht1 ((div_le_iff₀ hx0).2 h1), ht.1.2⟩
  calc ENNReal.ofReal (rayMass ℓ r x) = ENNReal.ofReal (‖x‖ ^ d) *
        ENNReal.ofReal (∫ t in S, |r (t • x)| * t ^ (d - 1)) := by
        rw [rayMass, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (‖x‖ ^ d) * ∫⁻ t in S, ENNReal.ofReal (|r (t • x)| * t ^ (d - 1)) := by
        gcongr
        refine ofReal_integral_le ((ae_restrict_iff' hSm).2 (.of_forall fun t ht => ?_))
        have ht0 : 0 ≤ t := by linarith [ht.1]
        exact mul_nonneg (abs_nonneg _) (pow_nonneg ht0 _)
    _ = (ENNReal.ofReal (‖x‖ ^ d) *
          ∫⁻ t in S ∩ E, ENNReal.ofReal (|r (t • x)| * t ^ (d - 1))) +
        ENNReal.ofReal (‖x‖ ^ d) * ∫⁻ t in S \ E, ENNReal.ofReal (|r (t • x)| * t ^ (d - 1)) := by
        rw [← mul_add, lintegral_inter_add_sdiff _ _ hEm]
    _ ≤ _ := add_le_add p1 p2

/-- `J = ∫ (1+|x|)^{-d-σ} dx`. -/
def JJ (d : ℕ) (σ : ℝ) : ℝ := ∫ x : Pos d, (1 + ‖x‖) ^ (-(d + σ) : ℝ)

theorem JJ_nonneg (d : ℕ) (σ : ℝ) : 0 ≤ JJ d σ := integral_nonneg fun x => by positivity

theorem integrable_JJ {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun x : Pos d => (1 + ‖x‖) ^ (-(d + σ) : ℝ) :=
  integrable_one_add_norm (by simpa using hσ)

/-- **The first integral in `NN2`.** -/
theorem first_int {h ℓ R μ A' be u σ K E η : ℝ} {f j r χ₀ : Pos d → ℝ}
    (T : TorusD ρ ε r₀ δ A h ℓ f j) (hd : 1 ≤ d) (hε : 0 < ε) (hh : 0 < h) (hh1 : h ≤ 1)
    (hr : 1 ≤ r₀) (hR : r₀ ≤ R) (hσ : 0 < σ) (hb : 0 < be) (hb1 : be ≤ 1)
    (hrc : Continuous r) (hχc : Continuous χ₀) (hχ : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (ho : ∀ x ∈ centredCell d ℓ, R ≤ ‖x‖ →
      |r x| ≤ A' * (h * Mt f j x ^ be * (j x ^ d)⁻¹))
    (hη : ∫ x in Metric.ball (0 : Pos d) R, (r x / h - μ * χ₀ x) ^ 2 ≤ η ^ 2)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hME : ∀ x ∈ BR d R, Mt f j x ^ (-u) ≤ E)
    (hW : ∀ x ∈ centredCell d ℓ, r₀ ≤ ‖x‖ → max 1 (R / ‖x‖) • x ∈ centredCell d ℓ →
      ((2 * aa A) ^ d * aa A ^ be * (Mt f j (max 1 (R / ‖x‖) • x) ^ be / (ε * be) +
          M0 d h ^ be * ((1 + d) * h ^ (-aa A)) ^ σ / σ)) ^ 2 *
        (Mt f j x ^ (-u) * (‖x‖ ^ d)⁻¹) ≤ K * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) :
    ∫⁻ x in centredCell d ℓ ∩ {x | r₀ < ‖x‖}, ENNReal.ofReal
        (rayMass ℓ r x ^ 2 * Mt f j x ^ (-u) * (‖x‖ ^ d)⁻¹) ≤
      ENNReal.ofReal (h ^ 2 * (2 * (R ^ d) ^ 2 * (R ^ d) ^ 2 * E * η ^ 2 +
        2 * |A'| ^ 2 * (K * JJ d σ))) := by
  have hR0 : 0 < R := by linarith
  have hcell : MeasurableSet (centredCell d ℓ) :=
    (isTiling_centredCell (d := d) (by linarith [T.side] : 0 < ℓ)).measurableSet
  have hSm : MeasurableSet (centredCell d ℓ ∩ {x | r₀ < ‖x‖}) :=
    hcell.inter (measurableSet_lt measurable_const measurable_norm)
  set I : Pos d → ℝ≥0∞ := fun x =>
    ∫⁻ t in Icc 1 R, ENNReal.ofReal (t ^ (d - 1)) * innerG h μ R r χ₀ (t • x) with hI
  have hJi := (integrable_JJ (d := d) hσ).const_mul K
  -- pointwise
  have key : ∀ x ∈ centredCell d ℓ ∩ {x | r₀ < ‖x‖},
      ENNReal.ofReal (rayMass ℓ r x ^ 2 * Mt f j x ^ (-u) * (‖x‖ ^ d)⁻¹) ≤
        ENNReal.ofReal (2 * (h * R ^ d) ^ 2 * E) * I x ^ 2 +
          ENNReal.ofReal (2 * (|A'| * h) ^ 2) *
            ENNReal.ofReal (K * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by
    rintro x ⟨hx, hxr⟩
    have hxr' : r₀ < ‖x‖ := hxr
    have hx1 : 1 ≤ ‖x‖ := by linarith
    have hx0 : 0 < ‖x‖ := by linarith
    have hm := Mt_pos T x
    set W : ℝ := Mt f j x ^ (-u) * (‖x‖ ^ d)⁻¹ with hWdef
    have hW0 : 0 ≤ W := by positivity
    have hrm : 0 ≤ rayMass ℓ r x := by
      refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
      refine (ae_restrict_iff' (measurableSet_Ici.inter (hcell.preimage (by fun_prop :
        Measurable fun t : ℝ => t • x)))).2 (.of_forall fun t ht => ?_)
      have ht0 : 0 ≤ t := zero_le_one.trans ht.1
      exact mul_nonneg (abs_nonneg _) (pow_nonneg ht0 _)
    have h1 := rayMass_le (μ := μ) T hh hr hR hχ ho hxr'
    set Q : ℝ≥0∞ := ENNReal.ofReal (‖x‖ ^ d) *
        ∫⁻ t in {t : ℝ | max 1 (R / ‖x‖) ≤ t ∧ t • x ∈ centredCell d ℓ},
          ENNReal.ofReal (Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹ * t ^ (d - 1)) with hQ
    have q1 : I x ^ 2 * ENNReal.ofReal W ≤ I x ^ 2 * ENNReal.ofReal E := by
      rcases lt_or_ge ‖x‖ R with hxR | hxR
      · gcongr
        rw [hWdef]
        refine (mul_le_of_le_one_right (by positivity) ?_).trans (hME x (by simpa [BR] using hxR))
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
      · have : I x = 0 := by
          rw [hI]
          refine (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_).trans lintegral_zero
          have : t • x ∉ BR d R := by
            simp only [BR, mem_ball_zero_iff, not_lt, norm_smul,
              Real.norm_of_nonneg (zero_le_one.trans ht.1)]
            nlinarith [ht.1]
          simp only [innerG, indicator_of_notMem this, mul_zero]
        rw [this]; simp
    have q2 : Q ^ 2 * ENNReal.ofReal W ≤ ENNReal.ofReal (K * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by
      by_cases hc : max 1 (R / ‖x‖) • x ∈ centredCell d ℓ
      · have h2 := ray_outer T hd hε hh hh1 hb hb1 hσ hx1 (le_max_left 1 (R / ‖x‖)) (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact hxr'.le.trans (le_mul_of_one_le_left hx0.le (le_max_left _ _)))
        have h3 := Mt_pos T (max 1 (R / ‖x‖) • x)
        have h4 := M0_pos (d := d) hh
        have h5 := aa_pos (A := A)
        calc Q ^ 2 * ENNReal.ofReal W ≤ ENNReal.ofReal _ ^ 2 * ENNReal.ofReal W := by gcongr
          _ = ENNReal.ofReal _ := by
              rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (hW x hx hxr'.le hc)
      · have : {t : ℝ | max 1 (R / ‖x‖) ≤ t ∧ t • x ∈ centredCell d ℓ} = ∅ := by
          refine eq_empty_of_forall_notMem fun t ht => hc ?_
          exact smul_mem_cell (zero_lt_one.trans_le (le_max_left _ _)) ht.1 ht.2
        rw [hQ, this]; simp
    calc ENNReal.ofReal (rayMass ℓ r x ^ 2 * Mt f j x ^ (-u) * (‖x‖ ^ d)⁻¹)
        = ENNReal.ofReal (rayMass ℓ r x) ^ 2 * ENNReal.ofReal W := by
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hrm]
      _ ≤ (ENNReal.ofReal (h * R ^ d) * I x + ENNReal.ofReal (|A'| * h) * Q) ^ 2 *
            ENNReal.ofReal W := by gcongr
      _ ≤ (2 * (ENNReal.ofReal (h * R ^ d) * I x) ^ 2 +
            2 * (ENNReal.ofReal (|A'| * h) * Q) ^ 2) * ENNReal.ofReal W := by
          gcongr; exact ennreal_add_sq _ _
      _ = 2 * ENNReal.ofReal (h * R ^ d) ^ 2 * (I x ^ 2 * ENNReal.ofReal W) +
            2 * ENNReal.ofReal (|A'| * h) ^ 2 * (Q ^ 2 * ENNReal.ofReal W) := by ring
      _ ≤ 2 * ENNReal.ofReal (h * R ^ d) ^ 2 * (I x ^ 2 * ENNReal.ofReal E) +
            2 * ENNReal.ofReal (|A'| * h) ^ 2 *
              ENNReal.ofReal (K * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (h * R ^ d) ^ 2),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_ofNat]
          ring
  have hm2 : Measurable fun x : Pos d => ENNReal.ofReal (2 * (|A'| * h) ^ 2) *
      ENNReal.ofReal (K * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by fun_prop
  calc _ ≤ ∫⁻ x in centredCell d ℓ ∩ {x | r₀ < ‖x‖},
          (ENNReal.ofReal (2 * (h * R ^ d) ^ 2 * E) * I x ^ 2 +
          ENNReal.ofReal (2 * (|A'| * h) ^ 2) *
            ENNReal.ofReal (K * (1 + ‖x‖) ^ (-(d + σ) : ℝ))) := setLIntegral_mono' hSm key
    _ ≤ ∫⁻ x : Pos d, (ENNReal.ofReal (2 * (h * R ^ d) ^ 2 * E) * I x ^ 2 +
          ENNReal.ofReal (2 * (|A'| * h) ^ 2) *
            ENNReal.ofReal (K * (1 + ‖x‖) ^ (-(d + σ) : ℝ))) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * (h * R ^ d) ^ 2 * E) * (∫⁻ x, I x ^ 2) +
          ENNReal.ofReal (2 * (|A'| * h) ^ 2) * ENNReal.ofReal (K * JJ d σ) := by
        rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hJi (.of_forall fun x => by
            simp only [Pi.zero_apply]; positivity), integral_const_mul, JJ]
    _ ≤ ENNReal.ofReal (2 * (h * R ^ d) ^ 2 * E) *
          (ENNReal.ofReal ((R ^ d) ^ 2) * ENNReal.ofReal (η ^ 2)) +
          ENNReal.ofReal (2 * (|A'| * h) ^ 2) * ENNReal.ofReal (K * JJ d σ) := by
        gcongr
        refine (inner_ray hd (measurable_innerG hrc hχc) (hr.trans hR)).trans ?_
        gcongr
        exact lintegral_innerG_sq hrc hχc hη
    _ = _ := by
        have := JJ_nonneg d σ
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; ring

/-! ## The second integral -/

/-- **The second integral in `NN2`.** -/
theorem second_int {h ℓ R μ A' be w σ K E₁ E₂ η : ℝ} {f j r χ₀ : Pos d → ℝ}
    (T : TorusD ρ ε r₀ δ A h ℓ f j) (hh : 0 < h) (hσ : 0 < σ)
    (hbw : be * 2 + w = 1 / 4)
    (hrc : Continuous r) (hχc : Continuous χ₀) (hχ : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (hχi : Integrable fun x => χ₀ x ^ 2)
    (ho : ∀ x ∈ centredCell d ℓ, R ≤ ‖x‖ →
      |r x| ≤ A' * (h * Mt f j x ^ be * (j x ^ d)⁻¹))
    (hη : ∫ x in Metric.ball (0 : Pos d) R, (r x / h - μ * χ₀ x) ^ 2 ≤ η ^ 2)
    (hK : 0 ≤ K) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hM₁ : ∀ x ∈ BR d 1, Mt f j x ^ w * j x ^ d ≤ E₁)
    (hM₂ : ∀ x ∈ BR d R, Mt f j x ^ w * j x ^ d ≤ E₂)
    (hW : ∀ x ∈ centredCell d ℓ, R ≤ ‖x‖ → Mt f j x ^ (1 / 4 : ℝ) * (j x ^ d)⁻¹ ≤
      K * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) :
    ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (r x ^ 2 * Mt f j x ^ w * j x ^ d) ≤
      ENNReal.ofReal (h ^ 2 * (2 * E₂ * η ^ 2 + 2 * E₁ * μ ^ 2 * (∫ x, χ₀ x ^ 2) +
        |A'| ^ 2 * (K * JJ d σ))) := by
  have hcell : MeasurableSet (centredCell d ℓ) :=
    (isTiling_centredCell (d := d) (by linarith [T.side] : 0 < ℓ)).measurableSet
  set g : Pos d → ℝ := fun x => (r x / h - μ * χ₀ x) ^ 2 with hg
  have hgc : Continuous g := ((hrc.div_const h).sub (continuous_const.mul hχc)).pow 2
  have hg0 : ∀ x, 0 ≤ g x := fun x => sq_nonneg _
  have i1 : Integrable ((BR d R).indicator g) :=
    (integrable_indicator_iff measurableSet_ball).2 (intB hgc)
  have i2 := integrable_JJ (d := d) hσ
  set G : Pos d → ℝ := fun x => 2 * h ^ 2 * E₂ * (BR d R).indicator g x +
    2 * h ^ 2 * E₁ * μ ^ 2 * χ₀ x ^ 2 +
      |A'| ^ 2 * h ^ 2 * K * (1 + ‖x‖) ^ (-(d + σ) : ℝ) with hG
  have hGi : Integrable G :=
    ((i1.const_mul _).add (hχi.const_mul _)).add (i2.const_mul _)
  have hi0 : ∀ x, 0 ≤ (BR d R).indicator g x := fun x => indicator_nonneg (fun y _ => hg0 y) x
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have := hi0 x
    positivity
  have key : ∀ x ∈ centredCell d ℓ, r x ^ 2 * Mt f j x ^ w * j x ^ d ≤ G x := by
    intro x hx
    have hm := Mt_pos T x
    have hj := (T.pos x).2
    have hw0 : 0 ≤ Mt f j x ^ w * j x ^ d := by positivity
    rcases lt_or_ge ‖x‖ R with hxR | hxR
    · have hxB : x ∈ BR d R := by simpa [BR] using hxR
      have e1 : r x = h * ((r x / h - μ * χ₀ x) + μ * χ₀ x) := by field_simp; ring
      have h1 : r x ^ 2 ≤ 2 * h ^ 2 * g x + 2 * h ^ 2 * μ ^ 2 * χ₀ x ^ 2 := by
        calc r x ^ 2 = h ^ 2 * ((r x / h - μ * χ₀ x) + μ * χ₀ x) ^ 2 := by
              conv_lhs => rw [e1, mul_pow]
          _ ≤ h ^ 2 * (2 * ((r x / h - μ * χ₀ x) ^ 2 + (μ * χ₀ x) ^ 2)) := by
              gcongr; exact add_sq_le
          _ = _ := by rw [hg]; ring
      have h2 : χ₀ x ^ 2 * (Mt f j x ^ w * j x ^ d) ≤ χ₀ x ^ 2 * E₁ := by
        rcases lt_or_ge ‖x‖ 1 with h3 | h3
        · exact mul_le_mul_of_nonneg_left (hM₁ x (by simpa [BR] using h3)) (sq_nonneg _)
        · rw [hχ x h3]; simp
      have h4 : g x * (Mt f j x ^ w * j x ^ d) ≤ g x * E₂ :=
        mul_le_mul_of_nonneg_left (hM₂ x hxB) (hg0 x)
      have h5 : 0 ≤ |A'| ^ 2 * h ^ 2 * K * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by positivity
      calc r x ^ 2 * Mt f j x ^ w * j x ^ d = r x ^ 2 * (Mt f j x ^ w * j x ^ d) := by ring
        _ ≤ (2 * h ^ 2 * g x + 2 * h ^ 2 * μ ^ 2 * χ₀ x ^ 2) * (Mt f j x ^ w * j x ^ d) := by
            gcongr
        _ = 2 * h ^ 2 * (g x * (Mt f j x ^ w * j x ^ d)) +
              2 * h ^ 2 * μ ^ 2 * (χ₀ x ^ 2 * (Mt f j x ^ w * j x ^ d)) := by ring
        _ ≤ 2 * h ^ 2 * (g x * E₂) + 2 * h ^ 2 * μ ^ 2 * (χ₀ x ^ 2 * E₁) := by gcongr
        _ ≤ _ := by
            rw [hG]; simp only [indicator_of_mem hxB]
            linarith
    · have h1 : |r x| ≤ |A'| * (h * Mt f j x ^ be * (j x ^ d)⁻¹) :=
        (ho x hx hxR).trans (mul_le_mul_of_nonneg_right (le_abs_self A') (by positivity))
      have h2 := hW x hx hxR
      have h3 := hi0 x
      have e2 : (Mt f j x ^ be) ^ 2 * Mt f j x ^ w = Mt f j x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hm.le, ← Real.rpow_add hm, hbw]
      calc r x ^ 2 * Mt f j x ^ w * j x ^ d = |r x| ^ 2 * Mt f j x ^ w * j x ^ d := by
            rw [sq_abs]
        _ ≤ (|A'| * (h * Mt f j x ^ be * (j x ^ d)⁻¹)) ^ 2 * Mt f j x ^ w * j x ^ d := by gcongr
        _ = |A'| ^ 2 * h ^ 2 * (((Mt f j x ^ be) ^ 2 * Mt f j x ^ w) * (j x ^ d)⁻¹) := by
            field_simp
        _ ≤ |A'| ^ 2 * h ^ 2 * (K * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by rw [e2]; gcongr
        _ ≤ _ := by
            rw [hG]
            have : 0 ≤ 2 * h ^ 2 * E₂ * (BR d R).indicator g x := by positivity
            have : 0 ≤ 2 * h ^ 2 * E₁ * μ ^ 2 * χ₀ x ^ 2 := by positivity
            simp only
            linarith
  calc _ ≤ ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (G x) :=
        setLIntegral_mono' hcell fun x hx => ENNReal.ofReal_le_ofReal (key x hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal (G x) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, G x) :=
        (ofReal_integral_eq_lintegral_ofReal hGi (.of_forall hG0)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e3 : ∫ x, G x = 2 * h ^ 2 * E₂ * (∫ x in BR d R, g x) +
            2 * h ^ 2 * E₁ * μ ^ 2 * (∫ x, χ₀ x ^ 2) + |A'| ^ 2 * h ^ 2 * K * JJ d σ := by
          rw [hG, integral_add (by exact (i1.const_mul _).add (hχi.const_mul _))
            (i2.const_mul _), integral_add (i1.const_mul _) (hχi.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_indicator measurableSet_ball, ← JJ]
        rw [e3]
        have h1 : 2 * h ^ 2 * E₂ * ∫ x in BR d R, g x ≤ 2 * h ^ 2 * E₂ * η ^ 2 := by gcongr
        linarith

/-! ## Bounds in a fixed ball -/

/-- `M_ρ` is bounded below on a ball. -/
theorem exists_Mr_lower (hρ : ClassD ρ) (R : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ BR d R, m ≤ Mr ρ x := by
  rcases (BR d R).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun x hx => by rw [h0] at hx; exact hx.elim⟩
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMinOn
    (h0.mono Metric.ball_subset_closedBall) (cont_Mr hρ.smooth.continuous).continuousOn
  exact ⟨Mr ρ x₀, Mr_pos hρ _, fun x hx => hx₀ (Metric.ball_subset_closedBall hx)⟩

/-- The weights in `B_R`, for small `h`: there `f = ρ` and `j = ⟨x⟩`. -/
theorem weight_ball {h ℓ R m p : ℝ} {f j : Pos d → ℝ} (T : TorusD ρ ε r₀ δ A h ℓ f j)
    (hΩ : ∀ x ∈ BR d R, M0 d h ≤ Mr ρ x) (hm : 0 < m) (hmR : ∀ x ∈ BR d R, m ≤ Mr ρ x)
    (hp : p ≤ 0) {x : Pos d} (hx : x ∈ BR d R) :
    Mt f j x ^ p ≤ m ^ p ∧ Mt f j x ^ p * j x ^ d ≤ m ^ p * (1 + R) ^ d := by
  obtain ⟨h1, h2⟩ := T.eq x (hΩ x hx)
  have e : Mt f j x = Mr ρ x := by rw [Mt, h1, h2, Mr]
  have h3 : Mt f j x ^ p ≤ m ^ p := by
    rw [e]; exact Real.rpow_le_rpow_of_nonpos hm (hmR x hx) hp
  have h4 : j x ≤ 1 + R := by
    have : ‖x‖ < R := by simpa [BR] using hx
    rw [h2]; linarith [jb_le x]
  exact ⟨h3, mul_le_mul h3 (pow_le_pow_left₀ (T.pos x).2.le h4 d)
    (pow_nonneg (T.pos x).2.le d) (by positivity)⟩

/-- `√a|x|+√b+√c y` squared. -/
theorem sq_sum_le {a b c x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : 0 ≤ y) :
    c * y ^ 2 + a * x ^ 2 + b ≤ (√a * |x| + √b + √c * y) ^ 2 := by
  have h1 : (√a * |x|) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha, sq_abs]
  have h2 : (√c * y) ^ 2 = c * y ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]
  have h3 := Real.sq_sqrt hb
  have p1 : 0 ≤ √a * |x| := by positivity
  have p2 : 0 ≤ √c * y := by positivity
  have p3 : 0 ≤ √b := Real.sqrt_nonneg b
  nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg p2 p3]

end NextOrder.OneTheorem.Upper.E1

namespace NextOrder.OneTheorem.Upper

open E1

/-- **N19 (Lemma 15).** -/
theorem n19 : N19 := by
  intro d hd ρ hρ ε r₀ hε hr
  refine ⟨1 / 32, by norm_num, fun δ hδ hδ1 A A' χ₀ hχs hχt => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd3 : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  have hd0 : (0 : ℝ) < 1 / d := by positivity
  have hdd : (2 : ℝ) / d = 2 * (1 / d) := by ring
  -- the exponents
  have hb : (0 : ℝ) < 1 - 1 / d - δ := by linarith
  have hb1 : (1 : ℝ) - 1 / d - δ ≤ 1 := by linarith
  have hu : -(7 / 4 - 2 / d : ℝ) ≤ 0 := by rw [hdd]; linarith
  have hw : -(7 / 4 - 2 / d : ℝ) + 2 * δ ≤ 0 := by rw [hdd]; linarith
  have hbw : (1 - 1 / d - δ : ℝ) * 2 + (-(7 / 4 - 2 / d) + 2 * δ) = 1 / 4 := by rw [hdd]; ring
  -- the small number `σ`
  have ha := aa_pos (A := A)
  obtain ⟨σ, hσ, hσ1, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ 2 * σ ≤ ε * (3 / 16) ∧
      3 * (aa A * σ) ≤ 1 / 16 := by
    refine ⟨min (ε * (3 / 32)) (1 / (48 * aa A)), by positivity, ?_, ?_⟩
    · linarith [min_le_left (ε * (3 / 32)) (1 / (48 * aa A))]
    · calc 3 * (aa A * min (ε * (3 / 32)) (1 / (48 * aa A)))
          ≤ 3 * (aa A * (1 / (48 * aa A))) := by gcongr; exact min_le_right _ _
        _ = 1 / 16 := by field_simp; norm_num
  obtain ⟨C₁, hC₁, W₁⟩ := weight_one (ρ := ρ) hd hε hr hδ hδ1 A hσ
    (hσ1.trans (by gcongr; linarith)) hσ2
  obtain ⟨C₂, hC₂, W₂⟩ := weight_two (ρ := ρ) (δ := δ) hd1 hr A hσ
    (hσ1.trans (mul_le_mul_of_nonneg_left (by norm_num) hε.le)) hσ2
  have hJ := JJ_nonneg d σ
  -- the function `χ₀`
  have hχc := hχs.continuous
  have hχ : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hχt h
    rw [mem_ball_zero_iff] at this
    linarith
  have hχK : HasCompactSupport χ₀ := HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 1)
    fun x hx => hχ x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)
  have hχi : Integrable fun x => χ₀ x ^ 2 := by
    refine (hχc.pow 2).integrable_of_hasCompactSupport ?_
    exact hχK.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hX : 0 ≤ ∫ x, χ₀ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  -- the constants
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_Mr_lower hρ 1
  set w : ℝ := -(7 / 4 - 2 / d) + 2 * δ with hwdef
  set E₁ : ℝ := m₁ ^ w * (1 + 1) ^ d with hE₁
  have hE₁0 : 0 ≤ E₁ := by positivity
  set B : ℝ := |A'| ^ 2 * ((2 * C₁ + C₂) * 2 * JJ d σ) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨√(2 * E₁ * ∫ x, χ₀ x ^ 2), fun R => √(B * R ^ (-σ)), ?_, ?_⟩
  · have h1 := ((tendsto_rpow_neg_atTop hσ).const_mul B)
    rw [mul_zero] at h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  filter_upwards [eventually_ge_atTop r₀] with R hR
  have hR1 : 1 ≤ R := hr.trans hR
  have hR0 : 0 < R := by linarith
  obtain ⟨m, hm, hm'⟩ := exists_Mr_lower hρ R
  set E : ℝ := m ^ (-(7 / 4 - 2 / d) : ℝ) with hE
  set E₂ : ℝ := m ^ w * (1 + R) ^ d with hE₂
  have hE0 : 0 ≤ E := by positivity
  have hE₂0 : 0 ≤ E₂ := by positivity
  set K : ℝ := 2 * (R ^ d) ^ 2 * (R ^ d) ^ 2 * E + 2 * E₂ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨√K, ?_⟩
  have hsm : ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ (1 / 16 : ℝ) < R ^ (-σ) := by
    have h1 := (Real.continuousAt_rpow_const 0 (1 / 16) (.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by positivity : 0 < R ^ (-σ)))
  filter_upwards [hsm, ball_in_Omega hd1 hρ R, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h hs hΩ (hh : 0 < h) hh1 ℓ f j F T' r μ η hrs hη0 ho hη
  have T := T'.toTorusD
  have hΩ1 : ∀ x ∈ BR d 1, M0 d h ≤ Mr ρ x := fun x hx =>
    hΩ x (Metric.ball_subset_ball hR1 hx)
  have hsum : R ^ (-σ) + h ^ (1 / 16 : ℝ) ≤ 2 * R ^ (-σ) := by linarith
  have hs0 : 0 ≤ R ^ (-σ) + h ^ (1 / 16 : ℝ) := by positivity
  have I₁ := first_int (u := 7 / 4 - 2 / d) T hd1 hε hh hh1.le hr hR hσ hb hb1 hrs.continuous
    hχc hχ ho hη (K := C₁ * (R ^ (-σ) + h ^ (1 / 16 : ℝ))) (by positivity) hE0
    (fun x hx => (weight_ball T hΩ hm hm' hu hx).1)
    (fun x hx hxr hc => W₁ h ℓ f j R T hh hh1.le hΩ hR x hx hxr hc)
  have I₂ := second_int (w := w) T hh hσ hbw hrs.continuous hχc hχ hχi ho hη
    (K := C₂ * (R ^ (-σ) + h ^ (1 / 16 : ℝ))) (by positivity) hE₁0 hE₂0
    (fun x hx => (weight_ball T hΩ1 hm₁ hm₁' hw hx).2)
    (fun x hx => (weight_ball T hΩ hm hm' hw hx).2)
    (fun x hx hxR => W₂ h ℓ f j R T hh hh1.le hR x hx hxR)
  refine (add_le_add I₁ I₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 := sq_sum_le (a := 2 * E₁ * ∫ x, χ₀ x ^ 2) (b := B * R ^ (-σ)) (c := K) (x := μ)
    (by positivity) (by positivity) hK0 hη0
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (sq_nonneg h))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  have h6 : |A'| ^ 2 * ((2 * C₁ + C₂) * (R ^ (-σ) + h ^ (1 / 16 : ℝ)) * JJ d σ) ≤
      B * R ^ (-σ) := by
    calc _ ≤ |A'| ^ 2 * ((2 * C₁ + C₂) * (2 * R ^ (-σ)) * JJ d σ) := by gcongr
      _ = _ := by rw [hB]; ring
  rw [hK]
  linarith

end NextOrder.OneTheorem.Upper
