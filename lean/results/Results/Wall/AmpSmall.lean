import Results.Wall.AmpSmall.Translates
import Results.Wall.AmpSmall.Reduce
import Results.Wall.AmpSlow
import Results.Wall.AmpCross

/-! Package A54: Lemma 12.1, the limit amplitude is small on functions orthogonal to polynomials. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open AmpSmallAux

/-- Lemma 12.1: the limit amplitude is small on functions orthogonal to polynomials. -/
theorem amp_small {ρ C r₂ c₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) (hr : 0 < r₂)
    (hr1 : r₂ ≤ ρ / 8) (hc : 0 < c₃) {m : ℕ} (hm : 2 ≤ m) : ∃ C' h₀ : ℝ, 0 ≤ C' ∧ 0 < h₀ ∧
      ∀ (𝒦 : Type) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
        (L : LimAmp ρ C r₂ c₃ 𝒦) (h : ℝ) (q : E3) (f g : Orbital), 0 < h → h ≤ h₀ →
          cell h q ⊆ Metric.ball 0 (27 / 10 * ρ) → SuppIn (cell h q) f → SuppIn (cell h q) g →
            (∀ F : E3 → ℂ, IsPoly m F → ∀ s, ∫ x, starRingEnd ℂ ((f x) s) * F x = 0) →
              ‖L.U f g‖ ≤ C' * h ^ (m - 1) * ‖f‖ * ‖g‖ := by
  obtain ⟨ε₀, hs, ε0, -, hs0, -, slow⟩ := slow_variation (m - 1) hC hr
  obtain ⟨C'', A, C''0, cross⟩ := amp_cross (r₂ := r₂) hρ hρ1 hC hc m
  obtain ⟨h₁, h₁0, small⟩ := exists_small (C := C'') hρ ε0 hs0 A
  refine ⟨1, h₁, zero_le_one, h₁0, ?_⟩
  intro 𝒦 _ _ _ L h q f g h0 hle hcell hf hg horth
  obtain ⟨s1, sρ, sL, sLρ, s3, sA⟩ := small h h0 hle
  obtain ⟨z, hz, hsub⟩ := exists_centre h0 q
  have hzn : ‖z‖ < 27 / 10 * ρ := by simpa using hcell hz
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (1 / h) := ⟨_, rfl⟩
  rw [← hℓ] at sL sLρ s3 sA
  have ℓ0 : 0 < ℓ := lt_of_lt_of_le one_pos sL
  have ℓ3 : 0 < ℓ ^ 3 := pow_pos ℓ0 3
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ε₀ / ℓ ^ 3 / 2 := ⟨_, rfl⟩
  have σρ : σ ≤ ρ := by
    have h1 : ε₀ / ℓ ^ 3 ≤ ρ := by
      rw [div_le_iff₀ ℓ3]
      rw [div_le_iff₀ hρ] at sLρ
      refine sLρ.trans ?_
      rw [mul_comm ρ]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ sL (by norm_num)) hρ.le
    have h2 : 0 < ε₀ / ℓ ^ 3 := div_pos ε0 ℓ3
    linarith
  have hσ32 : h ≤ σ / 32 := by
    have h1 : h ≤ ε₀ / 64 / ℓ ^ 3 := (le_div_iff₀ ℓ3).2 s3
    refine h1.trans_eq ?_
    rw [hσ]
    ring
  have h2σ : 2 * σ = ε₀ / Real.log (1 / h) ^ 3 := by rw [hσ, hℓ]; ring
  have hcr : C'' * h ^ m / σ ^ A ≤ h ^ (m - 1) / 100 := by
    have h2 : C'' * h ^ m / σ ^ A
        = h ^ (m - 1) * (C'' * (h * ℓ ^ (3 * A)) * (2 / ε₀) ^ A) := by
      have hm1 : h ^ m = h ^ (m - 1) * h := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hσi : (σ ^ A)⁻¹ = ℓ ^ (3 * A) * (2 / ε₀) ^ A := by
        rw [← inv_pow, pow_mul, ← mul_pow, hσ]
        congr 1
        field_simp
      rw [div_eq_mul_inv, hσi, hm1]
      ring
    rw [h2, div_eq_mul_one_div (h ^ (m - 1))]
    exact mul_le_mul_of_nonneg_left sA (pow_nonneg h0.le _)
  rw [one_mul]
  refine reduce_unit L.U L.anti (SuppIn (cell h q)) (PolyOrth m) (fun _ h c => suppIn_smul h c)
    (fun _ _ h h' => suppIn_sub h h') (fun _ h c => polyOrth_smul h c) (h ^ (m - 1))
    (pow_nonneg h0.le _) (fun f g nf ng fg sf sg orth => ?_) f g hf hg horth
  refine core_bound L hr hr1 z hzn h h0 sρ σ hσ32 (fun Φ hΦd hΦb hbig => ?_)
    (fun c f' g' hc3 sf' sg' of' nf' ng' => ?_) f g nf ng fg (suppIn_mono hsub sf)
    (suppIn_mono hsub sg) orth
  · rw [h2σ]
    exact slow 𝒦 Φ h h0 s1 hΦd hΦb hbig
  · have h1 := cross 𝒦 L c f' g' σ h hc3 h0 hσ32 σρ sf' sg' of'
    rw [nf', ng', mul_one, mul_one] at h1
    exact h1.trans hcr

end Results.Wall
