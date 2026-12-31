import Results.Wall.Carleman.Estimate

/-! The Carleman estimate near a two-particle coalescence (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open Carl

/-- **Carleman estimate**: `τ³‖√q e^{τφ} W / |x|‖² ≤ C ‖e^{τφ} |x| P W‖²` for `W` supported in
`r₀ ≤ |x| ≤ δ ℓ`. -/
theorem carleman {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) (hC : 0 ≤ C₁) (hR : 6 * ρ ≤ R) :
    ∃ δ τ₀ c₂ : ℝ, 0 < δ ∧ δ < ρ / 4 ∧ δ ≤ 1 ∧ 0 < τ₀ ∧ 0 < c₂ ∧
      ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u)
        (W : Lab r n → H2Fun (n + 2)) (a : ZL r n), TailAnti (fun l => (W l).u) →
        (∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (W l).u) →
        (∃ r₀ > 0, ∀ l z, (W l).u z ≠ 0 → r₀ ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ δ * ell ρ z) →
        ∀ τ : ℝ, τ₀ ≤ τ →
          c₂ * τ ^ 3 * (∑ l, ∫ z, qq ρ z * Real.exp (2 * τ * phi ρ z) / ‖z 0‖ ^ 2 * ‖(W l).u z‖ ^ 2)
            ≤ ∑ l, ∫ z, Real.exp (2 * τ * phi ρ z) * ‖z 0‖ ^ 2 * ‖A.op W a l z‖ ^ 2 := by
  obtain ⟨δ₀, C, hδ₀, -, hδ₀4, hC0, hw⟩ := weight_bounds hρ
  obtain ⟨Cx, hCx, hx⟩ := pair_dx (R := R) (C₁ := C₁) hρ hK
  obtain ⟨Cz, hCz, hy⟩ := pair_dell (C₁ := C₁) hρ hK hR
  -- the constants
  set e : ℝ := 1 / (3 * K₀ * C + 1) with he
  have e0 : 0 < e := by positivity
  set B : ℝ := 4 * Cx + 32 * Cz + 3 * K₀ * (2 * C + 4) + 1 with hB
  have B0 : 0 < B := by positivity
  set δ : ℝ := min (min (δ₀ / 2) (1 / 8)) (min (ρ / 8) (1 / B)) with hδ
  have δ0 : 0 < δ := lt_min (lt_min (half_pos hδ₀) (by norm_num))
    (lt_min (by positivity) (by positivity))
  have d1 : δ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ ρ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ 1 / B := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := (2 * C + 4) * δ + C * e with hκ
  set T : ℝ := C * (1 / (4 * e) + 9) + 12 * C * κ + 4 * C₁ + 4 * Cz * C with hT
  refine ⟨δ, max 1 T, 1, δ0, by linarith, by linarith,
    lt_of_lt_of_le one_pos (le_max_left _ _), one_pos, ?_⟩
  intro ε r n u A W a hanti ha hsupp τ hτ
  obtain ⟨r₀, hr₀, hsup⟩ := hsupp
  have G : Good ρ r₀ δ := ⟨hρ, hr₀, δ0, d2⟩
  have hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun := by
    intro l z hz
    by_contra h
    exact hz (hsup l z h)
  have τ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have τ0 : 0 ≤ τ := zero_le_one.trans τ1
  -- the bounds of the weights on the support
  have wb : WB ρ r₀ δ C n := by
    have main := fun (z : Pos (n + 2)) (hz : z ∈ Sset ρ r₀ δ n) => by
      obtain ⟨hr, hl, -, -, -, -, -⟩ := S_facts G hz
      have h5 : ‖z 0‖ < δ₀ * ell ρ z :=
        lt_of_le_of_lt hz.2 (mul_lt_mul_of_pos_right (by linarith) hl)
      exact hw n z hr hl h5
    refine ⟨fun z hz => (main z hz).1, fun z hz => (main z hz).2.1,
      fun z hz => (main z hz).2.2.1, fun z hz => (main z hz).2.2.2.1,
      fun z hz => (main z hz).2.2.2.2.1, fun z hz => ?_⟩
    obtain ⟨-, hl, -, -, -, -, -⟩ := S_facts G hz
    have h5 : ‖z 0‖ < 2 * δ * ell ρ z :=
      lt_of_le_of_lt hz.2 (mul_lt_mul_of_pos_right (by linarith) hl)
    have h6 := (main z hz).2.2.2.2.2 (2 * δ) (by positivity) (by linarith) h5
    have e16 : (4 : ℝ) * (2 * δ) ^ 2 = 16 * δ ^ 2 := by ring
    simp only [e16] at h6
    exact h6
  -- the smallness conditions
  have h1 : (C + 4) * δ ≤ κ := by
    have h5 : 0 ≤ C * δ := mul_nonneg hC0 δ0.le
    have h6 : 0 ≤ C * e := mul_nonneg hC0 e0.le
    rw [hκ]
    linear_combination h5 + h6
  have h2 : C * e + C * δ ≤ κ := by
    have h5 : 0 ≤ (C + 4) * δ := mul_nonneg (by linarith) δ0.le
    rw [hκ]
    linear_combination h5
  have h3 : 4 * Cx * δ + 32 * Cz * δ ^ 2 + 3 * κ * K₀ ≤ 4 := by
    have h5 : B * δ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left d4 B0.le
      rwa [mul_one_div, div_self B0.ne'] at this
    have h6 : 3 * K₀ * C * e ≤ 1 := by
      rw [he, mul_one_div, div_le_one (by positivity)]
      linarith
    have h7 : δ ^ 2 ≤ δ := pow_le_of_le_one δ0.le (by linarith) two_ne_zero
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 32 * Cz by positivity)
    have h9 : B * δ = 4 * Cx * δ + 32 * Cz * δ + 3 * K₀ * (2 * C + 4) * δ + δ := by
      rw [hB]; ring
    have h10 : 3 * κ * K₀ = 3 * K₀ * (2 * C + 4) * δ + 3 * K₀ * C * e := by rw [hκ]; ring
    linarith [δ0.le]
  have h4 : C * (1 / (4 * e) + 9) + 12 * C * κ + 4 * C₁ + 4 * Cz * C ≤ τ ^ 2 := by
    rw [← hT]
    exact ((le_max_right _ _).trans hτ).trans (le_self_pow₀ τ1 two_ne_zero)
  have low := assembly G (by linarith : δ ≤ ρ) hR hK hC A W hanti hs hC0 hCx hCz e0 h1 h2 h3 h4
    wb (hx ε r n u A) (hy ε r n u A)
  have up := energy_ineq G τ A W hanti a ha hs
  have same : (∑ l, ∫ z, qq ρ z * Real.exp (2 * τ * phi ρ z) / ‖z 0‖ ^ 2 * ‖(W l).u z‖ ^ 2)
      = ∑ l, ∫ z, qq ρ z * ‖(wE G τ W l).u z‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Sset ρ r₀ δ n
    · have hU := InU.of_mem (S_sub_U G hz)
      have h2e : Real.exp (2 * τ * phi ρ z) = Real.exp (τ * phi ρ z) ^ 2 := by
        rw [pow_two, ← Real.exp_add]; ring_nf
      simp only [wE_u, F0_eq G hU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, div_pow, h2e]
      ring
    · have w0 : (W l).u z = 0 := hs l z hz
      simp [wE_u, w0]
  rw [one_mul, same]
  have h5 := mul_le_mul_of_nonneg_left low τ0
  refine le_trans ?_ (h5.trans up)
  rw [pow_succ' τ 2, mul_assoc]

end Results.Wall
