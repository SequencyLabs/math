import Results.Wall.AmpCross.Average

/-! Cross terms of the limit amplitude (package A53). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open AmpCross in
/-- The limit amplitude is small if one orbital sits in a small ball, is orthogonal to the
polynomials of degree `< m`, and the other orbital stays away from that ball. -/
theorem amp_cross {ρ C r₂ c₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) (hc : 0 < c₃) (m : ℕ) :
    ∃ (C' : ℝ) (A : ℕ), 0 ≤ C' ∧ ∀ (𝒦 : Type) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
      [CompleteSpace 𝒦] (L : LimAmp ρ C r₂ c₃ 𝒦) (z : E3) (f g : Orbital) (σ h : ℝ), ‖z‖ ≤ 3 * ρ →
        0 < h → h ≤ σ / 32 → σ ≤ ρ → SuppIn (Metric.ball z h) f →
          SuppIn (win ρ 0 \ Metric.ball z σ) g →
            (∀ F : E3 → ℂ, IsPoly m F → ∀ s, ∫ x, starRingEnd ℂ ((f x) s) * F x = 0) →
              ‖L.U f g‖ ≤ C' * h ^ m / σ ^ A * ‖f‖ * ‖g‖ := by
  have _ := hρ
  have _ := hρ1
  refine ⟨16 * C * (8 / c₃) ^ m, 2 * m, by positivity, ?_⟩
  intro 𝒦 _ _ _ L z f g σ h hz hh hhσ hσρ hf hg horth
  have hσ : 0 < σ := by linarith
  have hpow : (8 * h / (c₃ * σ ^ 2)) ^ m = (8 / c₃) ^ m * h ^ m / σ ^ (2 * m) := by
    rw [pow_mul, div_pow, div_pow, mul_pow, mul_pow]
    ring
  by_cases h8 : 8 * h ≤ c₃ * σ ^ 2
  swap
  · have h1 : 1 ≤ (8 * h / (c₃ * σ ^ 2)) ^ m := by
      refine one_le_pow₀ ?_
      rw [one_le_div (by positivity)]
      linarith
    have h2 : C ≤ 16 * C * (8 / c₃) ^ m * h ^ m / σ ^ (2 * m) := by
      calc C ≤ 16 * C * (8 * h / (c₃ * σ ^ 2)) ^ m := by
            have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * C by positivity)
            linarith
        _ = 16 * C * (8 / c₃) ^ m * h ^ m / σ ^ (2 * m) := by
            rw [hpow]; ring
    exact (L.bound f g).trans (by gcongr)
  by_cases h0 : L.U f g = 0
  · rw [h0, norm_zero]
    positivity
  set k : 𝒦 := (‖L.U f g‖ : ℂ)⁻¹ • L.U f g with hk
  have hk1 : ‖k‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) h0
  have hkU : inner ℂ k (L.U f g) = (‖L.U f g‖ : ℂ) := by
    have hn : (‖L.U f g‖ : ℂ) ≠ 0 := by
      simpa using h0
    rw [hk, inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
    change (‖L.U f g‖ : ℂ)⁻¹ * (‖L.U f g‖ : ℂ) ^ 2 = _
    rw [pow_two, inv_mul_cancel_left₀ hn]
  let ℓ : Orbital →ₗ[ℂ] ℂ :=
    { toFun := fun q => inner ℂ (L.U q g) k
      map_add' := fun a b => by
        rw [map_add]
        exact inner_add_left _ _ _
      map_smul' := fun a q => by
        rw [map_smulₛₗ]
        refine (inner_smul_left _ _ _).trans ?_
        rw [Complex.conj_conj]
        rfl }
  have hℓ : ∀ q, ‖ℓ q‖ ≤ C * ‖g‖ * ‖q‖ := by
    intro q
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hk1, mul_one]
    exact (L.bound q g).trans_eq (by ring)
  set F : Orbital := (InnerProductSpace.toDual ℂ Orbital).symm (ℓ.mkContinuous _ hℓ) with hF
  have hFi : ∀ q, inner ℂ q F = inner ℂ k (L.U q g) := by
    intro q
    rw [← inner_conj_symm, hF, InnerProductSpace.toDual_symm_apply]
    change conj (inner ℂ (L.U q g) k) = _
    rw [inner_conj_symm]
  have H : Hol F z (σ / 4) (c₃ * σ ^ 2) (C * ‖g‖) := by
    intro q hq e he
    obtain ⟨Φ, hd, hb, hv⟩ := L.one z e σ q g hz he hσ hσρ hq hg
    refine ⟨fun t => inner ℂ k (Φ t), (innerSL ℂ k).differentiable.comp_differentiableOn hd,
      fun t ht => ?_, fun t ht => ?_⟩
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hk1, one_mul]
      exact (hb t ht).trans_eq (by ring)
    · rw [hFi]
      exact congrArg _ (hv t ht)
  obtain ⟨ι, _, P, c, hPc, hPp, hexp⟩ :=
    expansion H (by positivity) (mul_nonneg hC (norm_nonneg _)) m
  have hav := average_bound (z := z) (h := h) (f := f) hh h8 (mul_nonneg hC (norm_nonneg g)) F P c
    hPc hPp (fun q hq v hv => hexp q
      (by
        filter_upwards [hq] with x hx hxm
        exact hx fun hm => hxm (Metric.ball_subset_ball (by linarith) hm)) v hv) hf horth
  rw [hFi, hkU, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hav
  refine hav.trans ?_
  have h3 : (4 * h / (c₃ * σ ^ 2)) ^ m ≤ (8 / c₃) ^ m * h ^ m / σ ^ (2 * m) := by
    rw [← hpow]
    gcongr
    norm_num
  calc 16 * (C * ‖g‖) * ‖f‖ * (4 * h / (c₃ * σ ^ 2)) ^ m
      ≤ 16 * (C * ‖g‖) * ‖f‖ * ((8 / c₃) ^ m * h ^ m / σ ^ (2 * m)) := by gcongr
    _ = 16 * C * (8 / c₃) ^ m * h ^ m / σ ^ (2 * m) * ‖f‖ * ‖g‖ := by ring

end Results.Wall
