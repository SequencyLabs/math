module

public import NextOrder.Fourth.Stub.R1
public import NextOrder.Fourth.Stub.R3
public import NextOrder.Fourth.Stub.R11

/-!
# Theorem R: the final deductions

From the duality with the exact negative part (`lower_window`, package R1), the mean over `s`
(`mean_osc`, R3) and the Fourier coefficient (`fourier_osc`, R11): `rodsCore : RodsCore`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

theorem exists_kernel (δ : ℝ) (hδ : 0 < δ) : ∃ κ, IsKernel κ δ := by
  obtain ⟨κ, hκ⟩ := Op.exists_kernel
  have h := hκ.scale (inv_pos.2 hδ)
  rw [div_inv_eq_mul, one_mul] at h
  exact ⟨_, h⟩

theorem inClass_densityOf_bump (hd : d = 2 ∨ d = 3) :
    InClass (.periodic 6) (densityOf (bumpW d)) := by
  rw [← crystal_L0]
  rcases hd with rfl | rfl
  · rw [← Checks.discDensity_eq]; exact Checks.inClass_disc (Dyn.L0_pos 2)
  · rw [← Checks.rodDensity_eq]; exact Checks.inClass_rod (Dyn.L0_pos 3)

/-- The end of the proof, for functions of `h` and `s`. -/
theorem averaging {κ : ℝ → ℝ} (hκ0 : ∀ s, 0 ≤ κ s) (hκi : Integrable κ) (hκ1 : ∫ s, κ s = 1)
    {E : ℝ → ℝ} {w : Set ℝ} (hw : MeasurableSet w) {η m S : ℝ} (hη : 0 ≤ η)
    (hE : ∀ s ∈ w, -η ≤ E s) (hi : IntegrableOn (fun s => κ s * E s) w)
    (hm : ∫ s in w, κ s * E s ≤ m) :
    ‖∫ s in w, (κ s : ℂ) * cexp (I * S * s) * E s‖ ≤ m + 2 * η := by
  have h1 : ∀ s ∈ w, ‖(κ s : ℂ) * cexp (I * S * s) * E s‖ ≤
      κ s * E s + 2 * η * κ s := fun s hs => by
    have e : ‖cexp (I * S * s)‖ = 1 := by
      rw [show I * S * s = ((S * s : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, e, mul_one, norm_real, norm_real, Real.norm_of_nonneg (hκ0 s),
      Real.norm_eq_abs]
    have h2 : |E s| ≤ E s + 2 * η := abs_le.2 ⟨by linarith [hE s hs], by linarith⟩
    calc _ ≤ κ s * (E s + 2 * η) := mul_le_mul_of_nonneg_left h2 (hκ0 s)
      _ = _ := by ring
  have hi2 : IntegrableOn (fun s => κ s * E s + 2 * η * κ s) w :=
    hi.add (hκi.const_mul _).integrableOn
  refine (norm_integral_le_of_norm_le hi2 ((ae_restrict_iff' hw).2 (.of_forall h1))).trans ?_
  rw [integral_add hi (hκi.const_mul _).integrableOn, integral_const_mul]
  have h3 : ∫ s in w, κ s ≤ 1 := hκ1 ▸ setIntegral_le_integral hκi (.of_forall hκ0)
  nlinarith

/-- **Theorem R for `ρ = L₀ W^{d/2}`.** -/
theorem bump_order_aux (hd : d = 2 ∨ d = 3) :
    0 < limsupOrder (.periodic 6) (densityOf (bumpW d)) (2 + d / 2) := by
  have hd2 : 2 ≤ d := by omega
  have hdr : (2 : ℝ) + d / 2 ≤ 7 / 2 := by rcases hd with rfl | rfl <;> norm_num
  have hd0 : (0 : ℝ) ≤ d := by positivity
  set ρ := densityOf (bumpW d) with hρ
  have hcl : InClass (.periodic 6) ρ := inClass_densityOf_bump hd
  have hB : ∀ x, potential ρ x + 1 ≤ 7 := fun x => by
    rw [hρ, potential_bump hd2]; exact bumpW_le d x
  obtain ⟨C, hrad⟩ := exists_cut_radial d (B := 7) (by norm_num)
  obtain ⟨A, h₀, hA, hh₀, hlow⟩ := lower_window hd2 hcl hB C
  obtain ⟨δ₀, hδ₀, hmean⟩ := mean_osc hd2 hcl hB C hrad
  obtain ⟨S, δ₁, hδ₁, hfou⟩ := fourier_osc hd (bumpW_le d) C hrad
  obtain ⟨κ, hκ⟩ := exists_kernel (min δ₀ δ₁) (lt_min hδ₀ hδ₁)
  obtain ⟨A', h₁, hh₁, hm⟩ := hmean κ _ hκ (min_le_left _ _)
  obtain ⟨c, h₂, hc, hh₂, hf⟩ := hfou κ _ hκ (min_le_right _ _)
  by_contra hcon
  rw [not_lt] at hcon
  -- the constant
  set ν : ℝ := 2 + d / 2 with hν
  have hν0 : 0 < ν := by positivity
  set K : ℝ := 2 ^ (1 + d / 2 : ℝ) * 2 ^ ν with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := c / (8 * K) with hε
  have hε0 : 0 < ε := by positivity
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), rest (.periodic 6) ρ h ≤ ε * h ^ ν := by
    have h2 : limsupOrder (.periodic 6) ρ ν < ((ε : ℝ) : EReal) :=
      hcon.trans_lt (by exact_mod_cast hε0)
    filter_upwards [eventually_lt_of_limsup_lt h2, self_mem_nhdsWithin] with h h3 (h4 : 0 < h)
    have h5 : rest (.periodic 6) ρ h / h ^ ν < ε := by exact_mod_cast h3
    exact ((div_lt_iff₀ (by positivity)).1 h5).le
  obtain ⟨h₃, hh₃, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  -- one small `h`
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 / 16 ∧ h < h₀ ∧ h < h₁ ∧ h < h₂ ∧ 2 * h < h₃ ∧
      A' * h ^ (15 / 4 : ℝ) + 2 * (A * h ^ 4) ≤ c / 4 * h ^ ν := by
    have l0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id
    have lp : ∀ p : ℝ, 0 < p → Tendsto (fun h : ℝ => h ^ p) (𝓝[>] 0) (𝓝 0) := fun p hp => by
      have := (Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto
      rw [Real.zero_rpow hp.ne'] at this
      exact this.comp l0
    have l1 : Tendsto (fun h : ℝ => A' * h ^ (15 / 4 - ν) +
        2 * (A * h ^ (4 - ν))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((lp (15 / 4 - ν) (by linarith)).const_mul A').add
        (((lp (4 - ν) (by linarith)).const_mul A).const_mul 2)
    have l2 : Tendsto (fun h : ℝ => 2 * h) (𝓝[>] 0) (𝓝 0) := by simpa using l0.const_mul 2
    filter_upwards [l0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16),
      l0.eventually_lt_const hh₀, l0.eventually_lt_const hh₁, l0.eventually_lt_const hh₂,
      l2.eventually_lt_const hh₃, l1.eventually_lt_const (by positivity : 0 < c / 4),
      self_mem_nhdsWithin] with h e1 e2 e3 e4 e5 e6 (e7 : 0 < h)
    refine ⟨e1, e2, e3, e4, e5, ?_⟩
    have e8 : h ^ (15 / 4 : ℝ) = h ^ (15 / 4 - ν) * h ^ ν := by
      rw [← Real.rpow_add e7]; congr 1; ring
    have e9 : h ^ 4 = h ^ (4 - ν) * h ^ ν := by
      rw [← Real.rpow_add e7, sub_add_cancel]; norm_cast
    rw [e8, e9]
    have : 0 ≤ h ^ ν := by positivity
    calc _ = (A' * h ^ (15 / 4 - ν) + 2 * (A * h ^ (4 - ν))) * h ^ ν := by ring
      _ ≤ _ := by gcongr
  obtain ⟨h, ⟨g1, g2, g3, g4, g5, g6⟩, hh : 0 < h⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hwin : ∀ s ∈ win h, 1 / 2 ≤ 1 + 2 * h * s ∧ 1 + 2 * h * s ≤ 2 := fun s hs => by
    have h3 : |2 * h * s| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 2 * h * |s| ≤ 2 * h * h ^ (-(1 / 2) : ℝ) := by gcongr; exact hs
        _ = 2 * √h := by
          rw [mul_assoc, Real.sqrt_eq_rpow]
          congr 1
          nth_rewrite 1 [← Real.rpow_one h]
          rw [← Real.rpow_add hh]; norm_num
        _ ≤ 2 * (1 / 4) := by
          gcongr
          rw [show (1 / 4 : ℝ) = √(1 / 16) by
            rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt g1.le
        _ = 1 / 2 := by norm_num
    have := abs_le.1 h3
    exact ⟨by linarith, by linarith⟩
  set η : ℝ := K * ε * h ^ ν + A * h ^ 4 with hη
  have hEl : ∀ s ∈ win h, -η ≤ oscE 6 C ρ h s := fun s hs => by
    obtain ⟨a1, a2⟩ := hwin s hs
    have h3 := hlow h hh g2.le s hs
    set a := 1 + 2 * h * s with ha
    have ha0 : 0 < a := by linarith
    have b1 : a ^ (-(1 / 2) : ℝ) ≤ 2 := by
      calc a ^ (-(1 / 2) : ℝ) ≤ (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) a1 (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [Real.rpow_neg_one]; norm_num
    have b2 : 0 < h * a ^ (-(1 / 2) : ℝ) := by positivity
    have b3 : h * a ^ (-(1 / 2) : ℝ) ≤ 2 * h := by nlinarith
    have b4 : rest (.periodic 6) ρ (h * a ^ (-(1 / 2) : ℝ)) ≤ ε * (h * a ^ (-(1 / 2) : ℝ)) ^ ν :=
      h1 ⟨b2, b3.trans_lt g5⟩
    have b5 : (h * a ^ (-(1 / 2) : ℝ)) ^ ν ≤ 2 ^ ν * h ^ ν := by
      rw [← Real.mul_rpow (by norm_num) hh.le]
      exact Real.rpow_le_rpow b2.le b3 hν0.le
    have b6 : a ^ (1 + d / 2 : ℝ) ≤ 2 ^ (1 + d / 2 : ℝ) :=
        Real.rpow_le_rpow ha0.le a2 (by positivity)
    have b7 : a ^ (1 + d / 2 : ℝ) * rest (.periodic 6) ρ (h * a ^ (-(1 / 2) : ℝ)) ≤
        K * ε * h ^ ν := by
      calc _ ≤ a ^ (1 + d / 2 : ℝ) * (ε * (2 ^ ν * h ^ ν)) := by
            gcongr
            exact b4.trans (by gcongr)
        _ ≤ 2 ^ (1 + d / 2 : ℝ) * (ε * (2 ^ ν * h ^ ν)) := by gcongr
        _ = _ := by rw [hK]; ring
    rw [hη]
    linarith
  have hmw : MeasurableSet (win h) := measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hi, hm1⟩ := hm h hh g3.le
  have h5 := averaging (S := S) hκ.nonneg hκ.band.integrable hκ.mass hmw
    (by positivity) hEl hi (le_of_abs_le hm1)
  have h6 := (hf h hh g4.le).trans h5
  have h7 : K * ε = c / 8 := by rw [hε]; field_simp
  rw [hη, h7] at h6
  have h8 : 0 < h ^ ν := by positivity
  nlinarith

/-- **Theorem R**, the inequality from which `DiscsThirdOrder` and `RodsEveryCoefficient` follow. -/
theorem rodsCore : Checks.RodsCore := fun d hd =>
  ⟨L0 d, Dyn.L0_pos d, by rw [crystal_L0]; exact bump_order_aux hd⟩

end NextOrder.Fourth.Rods
