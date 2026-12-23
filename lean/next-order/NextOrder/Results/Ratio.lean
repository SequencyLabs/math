module

public import NextOrder.Results.Expansion

/-!
# The quotient `ℰ/P` and the maximum `m_h`

`tendsto_ratio_sub`, `tendsto_ratio_sub'`: `ℰ/P - β_d - m_h/P → 0`.  `expectedTerm_of_mh`,
`mh_le_of_limsup`: from `m_h` to the expected term and back.  Constant densities are treated
separately, because `P = 0` for them.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

/-- The two descriptions of the densities of the scaling lemma. -/
theorem energyP_slow_pos (hd : 2 ≤ d) (hρ : (g = .whole ∧ IsH1Density ρ) ∨ InClass g ρ)
    (hP : 0 < energyP g ρ) {N : ℝ} (hN : 0 < N) : 0 < energyP (slowGeom d g N) (slow ρ N) := by
  rw [(scalingRelations d hd g ρ hρ N hN).2.2.1]
  exact mul_pos (Real.rpow_pos_of_pos hN _) hP

/-- The expected term is right if and only if the quotient tends to `β_d`. -/
theorem expectedTerm_iff_ratio (hd : 2 ≤ d) (hρ : (g = .whole ∧ IsH1Density ρ) ∨ InClass g ρ)
    (hP : 0 < energyP g ρ) :
    ExpectedTerm g ρ ↔ Tendsto (ratio g ρ) atTop (𝓝 (expectedCoeff d)) := by
  have h0 : ∀ᶠ N : ℝ in atTop, 0 < energyP (slowGeom d g N) (slow ρ N) :=
    (eventually_gt_atTop 0).mono fun N hN => energyP_slow_pos hd hρ hP hN
  rw [ExpectedTerm, Asymptotics.isLittleO_iff_tendsto' (h0.mono fun N h h' => absurd h' h.ne')]
  refine Iff.trans (tendsto_congr' (h0.mono fun N h => ?_)) tendsto_sub_nhds_zero_iff
  rw [ratio, excess]; field_simp

/-- `h ↓ 0` and `N = h^{-d} → ∞`. -/
theorem tendsto_inv_pow (hd : 1 ≤ d) : Tendsto (fun h : ℝ => (h ^ d)⁻¹) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have := ((continuous_pow d).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_pow (by omega)] at this
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) using pow_pos hh d

theorem rpow_inv_pow (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) : ((h ^ d)⁻¹ : ℝ) ^ (-(1 / d) : ℝ) = h := by
  have : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le]
  field_simp; exact Real.rpow_one h

/-- The expansion for the quotient, in terms of `h`. -/
theorem tendsto_ratio_sub (hd : 2 ≤ d) (hρ : InClass g ρ) (hP : 0 < energyP g ρ) :
    Tendsto (fun h : ℝ => ratio g ρ (h ^ d)⁻¹ -
      (expectedCoeff d + mh g (potential ρ) h / energyP g ρ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_expErr hd hρ).div_const (energyP g ρ)
  rw [zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  obtain ⟨-, -, -, -, e⟩ := scalingRelations d hd g ρ (.inr hρ) (h ^ d)⁻¹ (by positivity)
  rw [e, rpow_inv_pow (by omega) hh, expErr]
  field_simp

/-- The same in terms of `N`. -/
theorem tendsto_ratio_sub' (hd : 2 ≤ d) (hρ : InClass g ρ) (hP : 0 < energyP g ρ) :
    Tendsto (fun N : ℝ => ratio g ρ N - (expectedCoeff d +
      mh g (potential ρ) (N ^ (-(1 / d) : ℝ)) / energyP g ρ)) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  refine ((tendsto_ratio_sub hd hρ hP).comp (tendsto_rpow_neg hd1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : ((N ^ (-(1 / d) : ℝ)) ^ d)⁻¹ = N := by
    have h0 : (d : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le]
    field_simp; exact Real.rpow_one N
  simp only [Function.comp, this]

/-- On the whole space the class contains no constant. -/
theorem InClass.exists_ne (hd : 1 ≤ d) (hρ : InClass .whole ρ) : ∃ x y, ρ x ≠ ρ y := by
  by_contra! h
  have h1 := hρ.mass_ne_top
  rw [lintegral_congr (g := fun _ => ENNReal.ofReal (ρ 0)) fun x => by rw [h x 0]] at h1
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : NoncompactSpace (Pos d) := inferInstance
  have h2 : volume (univ : Set (Pos d)) = ⊤ := measure_univ_of_isAddLeftInvariant _
  refine h1 ?_
  rw [lintegral_const, Geom.cell, Measure.restrict_univ, h2, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 (hρ.pos 0)).ne'

/-- Without weight, `m_h = 0`. -/
theorem mh_eq_zero (hd : 2 ≤ d) (hW : Adm g W) (h0 : orbitWeight g W = 0) (h : ℝ) :
    mh g W h = 0 := by
  have := Dyn.mh_bounds hd hW h
  rw [h0] at this
  linarith [this.1, this.2]

/-- Constant densities have no closed orbits. -/
theorem orbitWeight_eq_zero_of_const (hd : 2 ≤ d) (hρ : InClass g ρ) (h : ∀ x y, ρ x = ρ y) :
    orbitWeight g (potential ρ) = 0 := by
  have h1 : energyP g ρ = 0 := by
    have : ρ = fun _ => ρ 0 := funext fun x => h x 0
    rw [energyP_eq_gradR hρ, this]; simp [gradR]
  obtain ⟨-, h2, -, -⟩ := closedOrbitWeight d hd g ρ hρ
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hρ.gradE_ne_top) h2
  rw [ENNReal.toReal_mul] at h3
  change orbitWeight g (potential ρ) ≤ _ * energyP g ρ at h3
  rw [h1, mul_zero] at h3
  exact le_antisymm h3 ENNReal.toReal_nonneg

/-- Constants have the expected term (`T = B`), and their quotient is `0`. -/
theorem const_energy (hd : 2 ≤ d) (hρ : InClass g ρ) (h : ∀ x y, ρ x = ρ y) {N : ℝ} (hN : 0 < N) :
    excess (slowGeom d g N) (slow ρ N) = 0 ∧ energyP (slowGeom d g N) (slow ρ N) = 0 := by
  cases g with
  | whole => obtain ⟨x, y, hxy⟩ := hρ.exists_ne (by omega); exact absurd (h x y) hxy
  | periodic Λ =>
    have e : slow ρ N = fun _ => ρ 0 := funext fun x => h _ _
    obtain ⟨-, h1, h2⟩ := constantDensity d hd (N ^ (1 / d : ℝ) * Λ) (ρ 0)
      (mul_pos (Real.rpow_pos_of_pos hN _) hρ.geom.1) (hρ.pos 0)
    rw [e]
    exact ⟨sub_eq_zero.2 h2, h1⟩

/-- `m_h → 0` implies the expected term, also for constants. -/
theorem expectedTerm_of_mh (hd : 2 ≤ d) (hρ : InClass g ρ)
    (h : Tendsto (mh g (potential ρ)) (𝓝[>] 0) (𝓝 0)) : ExpectedTerm g ρ := by
  by_cases hne : ∃ x y, ρ x ≠ ρ y
  · have hP := energyP_pos hρ hne
    refine (expectedTerm_iff_ratio hd (.inr hρ) hP).2 ?_
    have h1 := tendsto_ratio_sub' hd hρ hP
    have h2 := ((h.comp (tendsto_rpow_neg (by omega : 1 ≤ d))).div_const (energyP g ρ)).const_add
      (expectedCoeff d)
    simpa [Function.comp_def] using h1.add h2
  · push Not at hne
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with N hN
    obtain ⟨h1, h2⟩ := const_energy hd hρ hne hN
    rw [h2, mul_zero, sub_zero]; exact h1.symm

/-- If the expected term is right, the limit superior is at most `β_d`. -/
theorem limsup_le_of_expectedTerm (hd : 2 ≤ d) (hρ : InClass g ρ) (h : ExpectedTerm g ρ) :
    limsupRatio g ρ ≤ ((expectedCoeff d : ℝ) : EReal) := by
  by_cases hne : ∃ x y, ρ x ≠ ρ y
  · exact ((continuous_coe_real_ereal.tendsto _).comp
      ((expectedTerm_iff_ratio hd (.inr hρ) (energyP_pos hρ hne)).1 h)).limsup_eq.le
  · push Not at hne
    have h0 : 0 ≤ expectedCoeff d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      unfold expectedCoeff; exact div_nonneg (by linarith) (by positivity)
    have : limsupRatio g ρ = 0 := by
      rw [limsupRatio, limsup_congr (v := fun _ => (0 : EReal)), limsup_const]
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [ratio, (const_energy hd hρ hne hN).1, zero_div]; rfl
    rw [this]; exact_mod_cast h0

/-- If the limit superior is at most `β_d`, then `limsup m_h ≤ 0`. -/
theorem mh_le_of_limsup (hd : 2 ≤ d) (hρ : InClass g ρ)
    (h : limsupRatio g ρ ≤ ((expectedCoeff d : ℝ) : EReal)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), mh g (potential ρ) h ≤ η := by
  by_cases hne : ∃ x y, ρ x ≠ ρ y
  · have hP := energyP_pos hρ hne
    set ε := η / (2 * energyP g ρ) with hε
    have hε0 : 0 < ε := by positivity
    have h1 : ∀ᶠ N in atTop, ((ratio g ρ N : ℝ) : EReal) < ((expectedCoeff d + ε : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt (h.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
    filter_upwards [(tendsto_inv_pow (by omega : 1 ≤ d)).eventually h1,
      (Metric.tendsto_nhds.1 (tendsto_ratio_sub hd hρ hP)) ε hε0] with h h2 h3
    rw [Real.dist_eq, sub_zero, abs_lt] at h3
    have h4 := EReal.coe_lt_coe_iff.1 h2
    have h5 : mh g (potential ρ) h / energyP g ρ < 2 * ε := by linarith [h3.1]
    rw [div_lt_iff₀ hP] at h5
    refine h5.le.trans (le_of_eq ?_)
    rw [hε]; field_simp
  · push Not at hne
    refine .of_forall fun h => ?_
    rw [mh_eq_zero hd (hρ.adm hd) (orbitWeight_eq_zero_of_const hd hρ hne)]; exact hη.le

end NextOrder
