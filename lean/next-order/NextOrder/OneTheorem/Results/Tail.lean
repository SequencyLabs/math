module

public import NextOrder.OneTheorem.Results.CellTools

/-!
# The bound (8.1) for the mass error outside `B_R`

`tail`: the integral of `M^{1-1/d-δ} j^{-d}` over the torus without `B_R` is at most `b(R)`, for
`h ≤ h₀(R)`, and `b(R) → 0`.  The bound `ℓ ≤ h^{-A₀}` for the side of the torus is used.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- **(8.1).**  The tail of `M^be j^{-d}` over the torus.  Here the bound for the side of the torus
is used. -/
theorem tail (hd : 2 ≤ d) {ρ : Pos d → ℝ} {ε r₀ δ : ℝ} (hε : 0 < ε) (hr : 1 ≤ r₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (A : ℕ → ℝ) (A' : ℝ) :
    ∃ b : ℝ → ℝ, (∀ R, 0 < R → 0 < b R) ∧ Tendsto b atTop (𝓝 0) ∧ ∀ R, r₀ ≤ R →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F →
        ∫ x in centredCell d ℓ \ BR d R,
          |A'| * (Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹) ≤ b R := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set be : ℝ := 1 - 1 / d - δ with hbe
  have hbe0 : 0 < be := by
    have : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    rw [hbe]; linarith
  have hbe1 : be ≤ 1 := by
    have : (0 : ℝ) < 1 / d := by positivity
    rw [hbe]; linarith
  set a : ℝ := |A 0| + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [abs_nonneg (A 0)]
  have haA : A 0 ≤ a := by rw [ha]; linarith [le_abs_self (A 0)]
  have haA' : -(A 0) ≥ -a := by linarith
  set s : ℝ := ε * be with hs
  have hs0 : 0 < s := by positivity
  set κ : ℝ := 2 * d / (d + 1) * be with hκ
  have hκ0 : 0 < κ := by positivity
  set σ : ℝ := κ / (2 * a) with hσ
  have hσ0 : 0 < σ := by positivity
  let J : ℝ → ℝ := fun q => ∫ x : Pos d, (1 + ‖x‖) ^ (-(d + q) : ℝ)
  have hJi : ∀ q : ℝ, 0 < q → Integrable fun x : Pos d => (1 + ‖x‖) ^ (-(d + q) : ℝ) := fun q hq =>
    integrable_one_add_norm (by simpa using hq)
  have hJ0 : ∀ q, 0 ≤ J q := fun q => integral_nonneg fun x => by positivity
  set C₁ : ℝ := |A'| * ((a ^ 2) ^ be * (2 * r₀) ^ s * (2 * a) ^ d) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ : ℝ := |A'| * (a ^ be * (2 * a) ^ d * (1 + d : ℝ) ^ σ) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨fun R => (C₁ * J (s / 2) + 1) * R ^ (-(s / 2)), fun R hR => ?_, ?_, fun R hR => ?_⟩
  · have := hJ0 (s / 2)
    positivity
  · simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < s / 2)).const_mul (C₁ * J (s / 2) + 1)
  have hR1 : 1 ≤ R := hr.trans hR
  have hR0 : 0 < R := by linarith
  -- the second part tends to zero
  have hlim : Tendsto (fun h : ℝ => C₂ * J σ * h ^ (κ / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (κ / 2) (.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul (C₂ * J σ)
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < R ^ (-(s / 2)))),
    self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h hsm (hh : 0 < h) hh1 ℓ f j F T
  have hM0 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  have hℓ := T.side
  have hjc : Continuous j := T.j_smooth.continuous
  have hfc : Continuous f := T.f_smooth.continuous
  have hMc : Continuous (Mt f j) := (hjc.pow d).mul hfc
  have hMp : ∀ x, 0 < Mt f j x := fun x => mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1
  have hFc : Continuous fun x => |A'| * (Mt f j x ^ be * (j x ^ d)⁻¹) :=
    continuous_const.mul ((hMc.rpow_const fun x => .inl (hMp x).ne').mul
      ((hjc.pow d).inv₀ fun x => (pow_pos (T.pos x).2 d).ne'))
  have hmc : MeasurableSet (centredCell d ℓ \ BR d R) :=
    (isTiling_centredCell (d := d) (by linarith : 0 < ℓ)).measurableSet.diff measurableSet_ball
  -- pointwise
  have key : ∀ x ∈ centredCell d ℓ \ BR d R, |A'| * (Mt f j x ^ be * (j x ^ d)⁻¹) ≤
      C₁ * R ^ (-(s / 2)) * (1 + ‖x‖) ^ (-(d + s / 2) : ℝ) +
        C₂ * h ^ (κ / 2) * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
    rintro x ⟨hx, hxR⟩
    have hxR' : R ≤ ‖x‖ := by simpa [BR] using hxR
    have hx0 : 0 < ‖x‖ := by linarith
    have hr0 : 0 < r₀ := by linarith
    have hx1 : 0 < 1 + ‖x‖ := by linarith
    -- the ray through `x`
    have h1 : Mt f j x ≤ a ^ 2 * (‖x‖ / r₀) ^ (-ε) + a * M0 d h := by
      have h2 := T.ray ((r₀ / ‖x‖) • x) (‖x‖ / r₀)
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp; exact le_rfl)
        ((one_le_div hr0).2 (hR.trans hxR'))
        (by rw [smul_smul]; field_simp; rwa [one_smul])
      have e0 : (‖x‖ / r₀) • (r₀ / ‖x‖) • x = x := by
        rw [smul_smul]; field_simp; rw [one_smul]
      rw [e0] at h2
      have h3 := T.upper ((r₀ / ‖x‖) • x)
      have h4 := hMp ((r₀ / ‖x‖) • x)
      have h5 : 0 ≤ (‖x‖ / r₀) ^ (-ε) := by positivity
      calc Mt f j x ≤ _ := h2
        _ ≤ a * ((‖x‖ / r₀) ^ (-ε) * a + M0 d h) := by
            gcongr
            exact h3.trans haA
        _ = _ := by ring
    have h6 : Mt f j x ^ be ≤ (a ^ 2) ^ be * ((2 * r₀) ^ s * (1 + ‖x‖) ^ (-s)) +
        a ^ be * h ^ κ := by
      calc Mt f j x ^ be ≤ (a ^ 2 * (‖x‖ / r₀) ^ (-ε) + a * M0 d h) ^ be :=
            Real.rpow_le_rpow (hMp x).le h1 hbe0.le
        _ ≤ (a ^ 2 * (‖x‖ / r₀) ^ (-ε)) ^ be + (a * M0 d h) ^ be :=
            Real.rpow_add_le_add_rpow (by positivity) (by positivity) hbe0.le hbe1
        _ ≤ _ := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hM0.le]
            have e1 : ((‖x‖ / r₀) ^ (-ε)) ^ be = (‖x‖ / r₀) ^ (-s) := by
              rw [← Real.rpow_mul (by positivity), hs]; congr 1; ring
            have e2 : M0 d h ^ be = h ^ κ := by rw [M0, ← Real.rpow_mul hh.le, hκ]
            rw [e1, e2]
            gcongr
            have e3 : (2 * r₀) ^ s * (1 + ‖x‖) ^ (-s) = ((1 + ‖x‖) / (2 * r₀)) ^ (-s) := by
              rw [Real.div_rpow hx1.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2 * r₀)]
              field_simp
            rw [e3]
            refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
            rw [div_le_div_iff₀ (by positivity) hr0]
            nlinarith
    have h7 : (j x ^ d)⁻¹ ≤ (2 * a) ^ d * (1 + ‖x‖) ^ (-(d : ℝ)) := by
      have h8 := (T.j_comp x hx).1
      have h9 := (T.pos x).2
      have h10 : (1 + ‖x‖) / (2 * a) ≤ j x := by
        rw [div_le_iff₀ (by positivity)]
        have := half_le_jb x
        nlinarith
      rw [Real.rpow_neg hx1.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      rw [inv_le_comm₀ h9 (by positivity), inv_div]
      exact h10
    have h11 : 1 + ‖x‖ ≤ (1 + d) * h ^ (-a) := by
      have h12 : ‖x‖ ≤ d * ℓ := by
        calc ‖x‖ ≤ ∑ i, |x i| := norm_le_sum x
          _ ≤ ∑ _i : Fin d, ℓ := Finset.sum_le_sum fun i _ => by
              have := hx i
              rw [abs_le]
              constructor <;> linarith [this.1, this.2]
          _ = _ := by simp
      have h13 : ℓ ≤ h ^ (-a) := T.side_le.trans
        (Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith))
      calc 1 + ‖x‖ ≤ ℓ + d * ℓ := by linarith
        _ = (1 + d) * ℓ := by ring
        _ ≤ _ := by gcongr
    have h14 : (1 + ‖x‖) ^ (-(d : ℝ)) ≤ (1 + d : ℝ) ^ σ * h ^ (-(κ / 2)) *
        (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
      have e4 : (1 + ‖x‖) ^ (-(d : ℝ)) = (1 + ‖x‖) ^ σ * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
        rw [← Real.rpow_add hx1]; congr 1; ring
      rw [e4]
      gcongr
      refine (Real.rpow_le_rpow hx1.le h11 hσ0.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le]
      congr 2
      rw [hσ]; field_simp
    have h15 : (1 + ‖x‖) ^ (-s) * (1 + ‖x‖) ^ (-(d : ℝ)) ≤
        R ^ (-(s / 2)) * (1 + ‖x‖) ^ (-(d + s / 2) : ℝ) := by
      have e5 : (1 + ‖x‖) ^ (-s) * (1 + ‖x‖) ^ (-(d : ℝ)) =
          (1 + ‖x‖) ^ (-(s / 2)) * (1 + ‖x‖) ^ (-(d + s / 2) : ℝ) := by
        rw [← Real.rpow_add hx1, ← Real.rpow_add hx1]; congr 1; ring
      rw [e5]
      gcongr ?_ * _
      exact Real.rpow_le_rpow_of_nonpos hR0 (by linarith) (by linarith)
    have h16 : h ^ κ * h ^ (-(κ / 2)) = h ^ (κ / 2) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    calc _ ≤ |A'| * (((a ^ 2) ^ be * ((2 * r₀) ^ s * (1 + ‖x‖) ^ (-s)) + a ^ be * h ^ κ) *
          ((2 * a) ^ d * (1 + ‖x‖) ^ (-(d : ℝ)))) := by
          have := (T.pos x).2
          gcongr
      _ = C₁ * ((1 + ‖x‖) ^ (-s) * (1 + ‖x‖) ^ (-(d : ℝ))) +
          |A'| * (a ^ be * (2 * a) ^ d) * h ^ κ * (1 + ‖x‖) ^ (-(d : ℝ)) := by rw [hC₁]; ring
      _ ≤ C₁ * (R ^ (-(s / 2)) * (1 + ‖x‖) ^ (-(d + s / 2) : ℝ)) +
          |A'| * (a ^ be * (2 * a) ^ d) * h ^ κ * ((1 + d : ℝ) ^ σ * h ^ (-(κ / 2)) *
            (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by gcongr
      _ = _ := by rw [← h16, hC₂]; ring
  have i1 := (hJi (s / 2) (by positivity)).const_mul (C₁ * R ^ (-(s / 2)))
  have i2 := (hJi σ hσ0).const_mul (C₂ * h ^ (κ / 2))
  calc _ ≤ ∫ x in centredCell d ℓ \ BR d R, (C₁ * R ^ (-(s / 2)) * (1 + ‖x‖) ^ (-(d + s / 2) : ℝ) +
          C₂ * h ^ (κ / 2) * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) :=
        setIntegral_mono_on ((intCell hFc).mono_set sdiff_subset) (i1.add i2).integrableOn hmc key
    _ ≤ ∫ x, (C₁ * R ^ (-(s / 2)) * (1 + ‖x‖) ^ (-(d + s / 2) : ℝ) +
          C₂ * h ^ (κ / 2) * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) :=
        setIntegral_le_integral (i1.add i2) (.of_forall fun x => by
          simp only [Pi.zero_apply]; positivity)
    _ = C₁ * R ^ (-(s / 2)) * J (s / 2) + C₂ * h ^ (κ / 2) * J σ := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ _ := by nlinarith

end NextOrder.OneTheorem.Upper
