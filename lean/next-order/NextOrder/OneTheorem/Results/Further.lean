module

public import NextOrder.OneTheorem.Results.Main

/-!
# One theorem for mixed states and determinants: conditions that cannot be dropped

Three remarks on the statements of `NextOrder/OneTheorem/Statement.lean`.

* `kineticDetE_one`: for one particle `T_S(ρ) = P(ρ) = ∫|∇√ρ|²`.
* `uniformBound_not_from_one`: in `UniformBoundsDet` the condition `N ≥ N₀(ρ)` is needed.  The upper
  bound `T_S < B + P/3` is false for one particle, `d = 20`, with the density `ρ_N`, `ρ` the
  fish-eye density `2^d L₀ (1+|x|²)^{-d}`.
* `partB_needs_integerMass`: in part (b) of the theorem the condition that `∫ρ_N` is an integer is
  needed.  If `N` runs through all real numbers, then `T_S(ρ_N) = ∞` for some of them, with the real
  value `0`, and the difference is not `o(N^{1-2/d})`.

The statements and proofs are those of the reviewer of `reviews/ONE-SANITY.md`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos OneBody dirichlet IsH1Density gradCost)
open scoped ENNReal

namespace NextOrder.OneTheorem

variable {d : ℕ}

/-- `P(ρ) ≤ T(ρ)` in `[0,∞]`, whole space, for mixed states of every number of particles. -/
theorem gradE_le_kineticE {ρ : Pos d → ℝ} (h : IsH1Density ρ) :
    gradE .whole ρ ≤ kineticE .whole ρ := by
  refine le_iInf₂ fun γ hγ => ?_
  by_cases hk : Kinetic.kinetic γ = ⊤
  · rw [hk]; exact le_top
  · exact (hγ.isH1Density h.aemeasurable h.nonneg hk).2

/-- **One particle**: `T_S(ρ) = ∫|∇√ρ|²` for `∫ρ = 1`. -/
theorem kineticDetE_one {ρ : Pos d → ℝ} (h : IsH1Density ρ) (hm : ∫ x, ρ x = 1) :
    kineticDetE .whole ρ = gradE .whole ρ := by
  refine le_antisymm ?_ ((gradE_le_kineticE h).trans (mixedLeDet d .whole ρ))
  let e : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hu : IsDeterminant (fun _ : Fin 1 => Kinetic.sqrtOrbital h e) ρ := by
    constructor
    · rw [orthonormal_iff_ite]
      intro i j
      rw [Subsingleton.elim i j, Kinetic.inner_sqrtOrbital, hm]
      simp [e]
    · filter_upwards [Kinetic.norm_sqrtOrbital_sq h he] with x hx
      simp [hx]
  refine (iInf_le_of_le 1 (iInf₂_le (fun _ : Fin 1 => Kinetic.sqrtOrbital h e) hu)).trans_eq ?_
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Kinetic.dirichlet_sqrtOrbital h he

/-- **Part (b) is false without the condition on the mass**: if `N` runs through all real numbers,
then `T_S(ρ_N) - T(ρ_N)`, with real values, is not `o(N^{1-2/d})`; this is so for every density in
`𝒟`. -/
theorem partB_needs_integerMass (hd : 2 ≤ d) (ρ : Pos d → ℝ) (h : ClassD ρ) :
    ¬ ((fun N : ℝ => energyTDet .whole (slow ρ N) - energyT .whole (slow ρ N))
      =o[atTop] fun N : ℝ => N ^ (1 - 2 / d : ℝ)) := by
  intro H
  have hρ := h.inClass
  have hd1 : 1 ≤ d := by omega
  have hm := InClass.mass_pos hρ
  have hP : 0 < energyP .whole ρ := by
    have := ((finiteDet d hd1 ρ).2 hρ).2.2.1
    obtain ⟨N, hN, h2⟩ := (eventually_energyP_pos hd hρ).exists
    rw [(scaling_whole hd1 ρ hN).2.2] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (Real.rpow_pos_of_pos hN _)
  have freq : ∃ᶠ N : ℝ in atTop, 0 < N ∧ energyTDet .whole (slow ρ N) = 0 := by
    have hs : Tendsto (fun k : ℕ => ((k : ℝ) + 1 / 2) / ∫ x, ρ x) atTop atTop :=
      Tendsto.atTop_div_const hm (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine hs.frequently (Eventually.frequently (Eventually.of_forall fun k => ?_))
    have hN : 0 < ((k : ℝ) + 1 / 2) / ∫ x, ρ x := by positivity
    have hni : ¬ Geom.whole.IntegerMass (slow ρ (((k : ℝ) + 1 / 2) / ∫ x, ρ x)) := by
      rw [integerMass_slow_iff hd1 hρ hN]
      rintro ⟨n, hn⟩
      rw [div_mul_cancel₀ _ hm.ne'] at hn
      have : (2 * k + 1 : ℤ) = 2 * n := by
        have : (2 * (k : ℝ) + 1) = 2 * n := by linarith
        exact_mod_cast this
      omega
    have : kineticDetE .whole (slow ρ (((k : ℝ) + 1 / 2) / ∫ x, ρ x)) = ⊤ := by
      by_contra hc
      exact hni ((kineticDetE_ne_top_iff hd1).1 hc).2
    exact ⟨hN, by rw [energyTDet, this, ENNReal.toReal_top]⟩
  obtain ⟨N, ⟨hN, h0⟩, h2⟩ := (freq.and_eventually (H.def (half_pos hP))).exists
  have hsl : IsH1Density (slow ρ N) :=
    (show InClass .whole (slow ρ N) from InClass.slow hd1 hρ hN).isH1Density
  have h3 : energyP .whole (slow ρ N) ≤ energyT .whole (slow ρ N) :=
    ENNReal.toReal_mono ((finiteWhole d hd ρ h).2.1 N hN).1.1 (gradE_le_kineticE hsl)
  rw [(scaling_whole hd1 ρ hN).2.2] at h3
  have hp : 0 < N ^ (1 - 2 / d : ℝ) := Real.rpow_pos_of_pos hN _
  have hT : 0 ≤ energyT .whole (slow ρ N) := ENNReal.toReal_nonneg
  rw [h0, zero_sub, norm_neg, Real.norm_of_nonneg hT, Real.norm_of_nonneg hp.le] at h2
  nlinarith [mul_pos hp hP]

theorem integral_fishEye (hd : 1 ≤ d) : ∫ x : Pos d, fishEye d x = 2 / d.factorial := by
  rw [Loc.fishEye_eq_rhoInf, ← Sphere.L0_mul_mom_one hd, Sphere.mom]
  simp only [Sphere.rhoInf]
  rw [integral_const_mul]; simp [Sphere.ev]

/-- **The upper bound in `UniformBoundsDet` is false from one particle on**: it needs `N ≥ N₀(ρ)`.
The counterexample is one particle in `d = 20` dimensions with a multiple of `(1+|x|²/R²)^{-d}` as
density. -/
theorem uniformBound_not_from_one : ¬ ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ → ∀ N : ℝ, 0 < N →
    Geom.whole.IntegerMass (slow ρ N) → energyTDet .whole (slow ρ N) <
      energyB .whole (slow ρ N) + 1 / 3 * energyP .whole (slow ρ N) := by
  intro H
  have hC : ClassD (fishEye 20) := (classDExamples 20 (by norm_num)).2.2.2.2.1
  have hρ := hC.inClass
  set N : ℝ := (Nat.factorial 20 : ℝ) / 2 with hNdef
  have hN : 0 < N := by positivity
  have hm : N * ∫ x : Pos 20, fishEye 20 x = 1 := by
    rw [integral_fishEye (by norm_num), hNdef]
    have : (Nat.factorial 20 : ℝ) ≠ 0 := by positivity
    field_simp
  have hi : Geom.whole.IntegerMass (slow (fishEye 20) N) :=
    (integerMass_slow_iff (by norm_num) hρ hN).2 ⟨1, by rw [hm]; norm_num⟩
  have h1 := H 20 (by norm_num) _ hC N hN hi
  have hsl : InClass .whole (slow (fishEye 20) N) := InClass.slow (by norm_num) hρ hN
  have hone : ∫ x, slow (fishEye 20) N x = 1 := by
    have h2 := lintegral_slow (by norm_num) hρ.isH1Density.integrable (fun x => (hρ.pos x).le) hN
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (hsl.pos x).le)
      hsl.isH1Density.integrable.aestronglyMeasurable, h2, hm]
    simp
  have h3 : energyTDet .whole (slow (fishEye 20) N) = energyP .whole (slow (fishEye 20) N) := by
    rw [energyTDet, kineticDetE_one hsl.isH1Density hone, energyP]
  obtain ⟨-, sB, sP⟩ := scaling_whole (d := 20) (by norm_num) (fishEye 20) hN
  have hB : energyB .whole (fishEye 20) = 20 / 21 * (2 / Nat.factorial 20) := by
    change (Kinetic.bulk 1 (fishEye 20)).toReal = _
    rw [Loc.fishEye_eq_rhoInf, Sphere.bulk_rho (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hP : energyP .whole (fishEye 20) = 20 ^ 3 / (2 * Nat.factorial 21) := by
    change (Kinetic.gradCost (fishEye 20)).toReal = _
    rw [Loc.fishEye_eq_rhoInf, Sphere.gradCost_rho (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [h3, sB, sP, hB, hP] at h1
  have e : N ^ (1 - 2 / (20 : ℕ) : ℝ) = N * (N ^ (1 / 10 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hN.le]
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    norm_num
  rw [e] at h1
  have hp : 0 < N ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hN _
  have hle : N ^ (1 / 10 : ℝ) ≤ 200 / 3 := by
    rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num, Real.rpow_inv_le_iff_of_pos hN.le (by norm_num)
      (by norm_num), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hNdef]
    norm_num [Nat.factorial]
  have hinv : 3 / 200 ≤ (N ^ (1 / 10 : ℝ))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hp]; norm_num; linarith
  have hN' : N = 1216451004088320000 := by rw [hNdef]; norm_num [Nat.factorial]
  set t := (N ^ (1 / 10 : ℝ))⁻¹
  rw [hN'] at h1
  norm_num [Nat.factorial] at h1
  linarith

end NextOrder.OneTheorem
