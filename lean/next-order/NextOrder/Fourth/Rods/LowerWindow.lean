module

public import NextOrder.Fourth.Rods.OneOrbital

/-!
# Duality with the exact negative part, uniformly in the window (node D3, package R1)

`ρ` is a density of the periodic class, `W = potential ρ`, `a = 1 + 2hs` with `|s| ≤ h^{-1/2}`,
`H_a = m(hD) - aW`, `Q` the cell, and `h' = h a^{-1/2}`.

* `R1.lower_one_cell`: `∫_Q U r ≤ h² T_per(r) + (1+Ah⁴) ∫_Q h ⟨e_x, (H/h)₋ e_x⟩ dx` from the bound
  for one orbital;
* `R1.energy_le`: `h^{d+1} ∫_Q ⟨e_x, (H/h)₋ e_x⟩ dx` is bounded, uniformly in `h > 0`;
* `R1.integral_potential_mul`: `∫_Q W ρ = B(ρ) + ∫_Q e_TF(W)`;
* `lower_window`: `a^{1+d/2} rest(h') ≥ -oscE(h,s) - A h⁴`.

**Proof of the last statement.**  Take `U = aW` and `r = h'^{-d} ρ` in the first bound and multiply
by `h^d = h'^d a^{d/2}`:

`a^{1+d/2} ∫_Q Wρ ≤ h^{d+2} T_per(h'^{-d}ρ) + (1+Ah⁴) h^{d+1} ∫_Q ⟨e_x, (H_a/h)₋ e_x⟩ dx`.

The first term on the right is `a^{1+d/2} T_{h'}(ρ)`, because `h = h' a^{1/2}`.  Insert
`T_{h'} = rest(h') + B + h'² β_d P` and `∫_Q Wρ = B + ∫_Q e_TF(W)`, and note
`a^{1+d/2} h'² = h² a^{d/2}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex
open Kinetic (Pos IsBessel dirichlet)
open scoped ENNReal ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

/-- **One cell.**  From the bound for one orbital to the infimum over the periodic families. -/
theorem R1.lower_one_cell {Λ B A h : ℝ} (hΛ : 0 < Λ) (C : Cut d B) (hA : 0 ≤ A) (hh : 0 < h)
    {U r : Pos d → ℝ} (hUc : Continuous U) (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ B + 1 / 2)
    (hUp : ∀ a x, U (x + latt Λ a) = U x) (hrc : Continuous r) (hr0 : ∀ x, 0 ≤ r x)
    (horb : ∀ f : L2 d, ∫⁻ x, ENNReal.ofReal (U x) * ‖f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (h ^ 2) * dirichlet (f : Pos d → ℂ) + ENNReal.ofReal (1 + A * h ^ 4) *
        ENNReal.ofReal (⟪opP h C.χ f, fcal (fun ε => h * negP ε)
          (hamh h C.m U) (opP h C.χ f)⟫_ℂ).re)
    (hfin : latInf (latt Λ) r ≠ ⊤) :
    ∫ x in Geom.cell d (.periodic Λ), U x * r x ≤ h ^ 2 * (latInf (latt Λ) r).toReal +
      (1 + A * h ^ 4) * (h * ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS negP x) := by
  set Q := Geom.cell d (.periodic Λ) with hQdef
  have hH := Op.isSelfAdjoint_hamh h C.m U
  set N := fcal (fun ε => h * negP ε) (hamh h C.m U) with hNdef
  have hN : 0 ≤ N := Asm.fcal_nonneg (fun ε => mul_nonneg hh.le (R1.negP_nonneg ε)) _
  have hNc : Asm.LatComm (latt Λ) N :=
    (Asm.latComm_hamh (Asm.memLp_potential hUc hU0 hu) hUp h C.m).fcal _
  set D := dens h C.m U C.χS negP with hD
  have hDc : Continuous D := Asm.continuous_dens C hh _
  have hD0 : ∀ x, 0 ≤ D x := Asm.dens_nonneg C hU0 hu hh fun ε _ => R1.negP_nonneg ε
  have hDe : ∀ x, (⟪pt h x C.χS, N (pt h x C.χS)⟫_ℂ).re = h * D x := fun x => by
    rw [hNdef, Asm.fcal_const_mul_apply R1.continuous_negP h hH, inner_smul_right, re_ofReal_mul]
    rfl
  have key : ∫⁻ x in Q, ENNReal.ofReal (U x) * ENNReal.ofReal (r x) ≤
      ENNReal.ofReal (h ^ 2) * latInf (latt Λ) r +
        ENNReal.ofReal (1 + A * h ^ 4) * ENNReal.ofReal (∫ x in Q, h * D x) := by
    refine Asm.le_mul_latInf_add (by simpa using hh.ne') ENNReal.ofReal_ne_top fun g hg hr => ?_
    refine (Asm.lower_cell C (isTiling_cell hΛ) hg hr hh hN hNc hUc.measurable hUp
      horb).trans_eq ?_
    congr 2
    simp_rw [hDe]
    exact Asm.lintegral_cell_ofReal (continuous_const.mul hDc)
      (fun x => mul_nonneg hh.le (hD0 x)) Λ
  have h1 : ∫⁻ x in Q, ENNReal.ofReal (U x) * ENNReal.ofReal (r x) =
      ENNReal.ofReal (∫ x in Q, U x * r x) := by
    rw [← Asm.lintegral_cell_ofReal (f := fun x => U x * r x) (hUc.mul hrc)
      (fun x => mul_nonneg (hU0 x) (hr0 x)) Λ]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (hU0 x)).symm
  have hI0 : 0 ≤ ∫ x in Q, h * D x := integral_nonneg fun x => mul_nonneg hh.le (hD0 x)
  set t := (latInf (latt Λ) r).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rwa [h1, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), integral_const_mul] at key

/-- The energy `h^{d+1} ∫_Q ⟨e_x, (H/h)₋ e_x⟩ dx` is bounded, uniformly in `h > 0` and in the
potential `0 ≤ U ≤ B + 1/2`. -/
theorem R1.energy_le (Λ : ℝ) {B : ℝ} (hB : 0 ≤ B) (C : Cut d B) : ∃ E, 0 ≤ E ∧
    ∀ U : Pos d → ℝ, Continuous U → (∀ x, 0 ≤ U x) → (∀ x, U x ≤ B + 1 / 2) → ∀ h, 0 < h →
      h ^ (d + 1) * ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS negP x ≤ E := by
  set Q := Geom.cell d (.periodic Λ) with hQdef
  set I := ∫ p, C.χ p ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun p => sq_nonneg _
  refine ⟨((2 * Real.pi) ^ d)⁻¹ * ((B + 1 / 2) * I) * volume.real Q, by positivity,
    fun U hUc hU0 hu h hh => ?_⟩
  have h1 : ∀ x, h ^ (d + 1) * dens h C.m U C.χS negP x ≤
      ((2 * Real.pi) ^ d)⁻¹ * ((B + 1 / 2) * I) := fun x => by
    have hp : (2 * Real.pi) ^ d ≠ 0 := by positivity
    have h2 := Asm.abs_dens_le C hUc hU0 hu hh R1.continuous_negP (c := (B + 1 / 2) / h)
      (fun ε hε => by
        rw [abs_of_nonneg (R1.negP_nonneg ε)]
        exact max_le (by linarith) (by positivity)) x
    have h3 := (mul_le_mul_of_nonneg_left (le_abs_self _)
      (by positivity : 0 ≤ (2 * Real.pi * h) ^ d)).trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ * h)
    calc _ = ((2 * Real.pi) ^ d)⁻¹ * h *
          ((2 * Real.pi * h) ^ d * dens h C.m U C.χS negP x) := by
            rw [mul_pow (2 * Real.pi) h d, pow_succ, mul_assoc ((2 * Real.pi) ^ d) (h ^ d)]
            generalize (2 * Real.pi) ^ d = c at hp
            field_simp
      _ ≤ _ := h4
      _ = _ := by rw [← hI]; field_simp
  have hQ : volume Q ≠ ⊤ := (Asm.volume_cell_lt_top Λ).ne
  calc _ = ∫ x in Q, h ^ (d + 1) * dens h C.m U C.χS negP x := (integral_const_mul _ _).symm
    _ ≤ ∫ _ in Q, ((2 * Real.pi) ^ d)⁻¹ * ((B + 1 / 2) * I) :=
        integral_mono (Asm.integrableOn_periodicCell_of_continuous
          (continuous_const.mul (Asm.continuous_dens C hh _)) Λ)
          (integrableOn_const hQ) h1
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- `∫_Q W ρ = B(ρ) + ∫_Q e_TF(W)` for `W = potential ρ`. -/
theorem R1.integral_potential_mul (hd : 1 ≤ d) {Λ : ℝ} {ρ : Pos d → ℝ}
    (hρ : InClass (.periodic Λ) ρ) :
    ∫ x in Geom.cell d (.periodic Λ), potential ρ x * ρ x =
      bulkR (Geom.cell d (.periodic Λ)) ρ +
        ∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x) := by
  have hd0 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hc := hρ.smooth.continuous
  have hi := Asm.integrableOn_periodicCell_of_continuous
    ((Asm.continuous_potential hc hρ.pos).mul hc) Λ
  have e1 : ∀ x, eTF d (potential ρ x) = 2 / (d + 2) * (potential ρ x * ρ x) := fun x =>
    Asm.eTF_potential hd (hρ.pos x)
  rw [bulkR, ← integral_const_mul]
  simp_rw [e1, Asm.tfConst_mul_rpow hd (hρ.pos _)]
  rw [integral_const_mul, integral_const_mul, ← add_mul, ← add_div, div_self hd0, one_mul]

/-- In the window `|s| ≤ h^{-1/2}`, for `h ≤ ε²`, `|2hs| ≤ 2ε`. -/
theorem R1.abs_two_mul_le {h s ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hle : h ≤ ε ^ 2)
    (hs : s ∈ win h) : |2 * h * s| ≤ 2 * ε := by
  have h1 : |s| ≤ h ^ (-(1 / 2) : ℝ) := hs
  have h2 : h * h ^ (-(1 / 2) : ℝ) = √h := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one h]
    rw [← Real.rpow_add hh]
    norm_num
  have h3 : √h ≤ ε := Real.sqrt_le_iff.2 ⟨hε, hle⟩
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
  calc 2 * h * |s| ≤ 2 * h * h ^ (-(1 / 2) : ℝ) := by gcongr
    _ = 2 * √h := by rw [mul_assoc, h2]
    _ ≤ _ := by gcongr

/-- **D3** (duality with the exact negative part, uniform in the window). -/
theorem lower_window {Λ B : ℝ} (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : InClass (.periodic Λ) ρ)
    (hB : ∀ x, potential ρ x + 1 ≤ B) (C : Cut d B) : ∃ A h₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ s ∈ win h,
      -oscE Λ C ρ h s - A * h ^ 4 ≤ (1 + 2 * h * s) ^ (1 + d / 2 : ℝ) *
        rest (.periodic Λ) ρ (h * (1 + 2 * h * s) ^ (-(1 / 2) : ℝ)) := by
  have hW : Adm (.periodic Λ) (potential ρ) := hρ.adm hd
  have hΛ : 0 < Λ := hW.proper
  have hB0 : 0 ≤ B := by linarith [hW.pos 0, hB 0]
  obtain ⟨M, a₀, ha₀, HU⟩ := R1.exists_mul_bounds hW hB
  obtain ⟨A, h₁, hA, hh₁, horb⟩ := R1.one_orbital_of_bound hB0 C M
  obtain ⟨E, hE, hen⟩ := R1.energy_le Λ hB0 C
  set ε := min (1 / 4) (a₀ / 2) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨A * E, min h₁ (ε ^ 2), by positivity, lt_min hh₁ (by positivity),
    fun h hh hle s hs => ?_⟩
  have h2s := R1.abs_two_mul_le hh hε0.le (hle.trans (min_le_right _ _)) hs
  have hs1 : |2 * h * s| ≤ 1 / 2 := by linarith [min_le_left (1 / 4) (a₀ / 2)]
  have hs2 : |2 * h * s| ≤ a₀ := by linarith [min_le_right (1 / 4) (a₀ / 2)]
  rw [oscE]
  set a := 1 + 2 * h * s with ha
  have ha0 : 0 < a := by linarith [(abs_le.1 hs1).1]
  obtain ⟨-, hU2, hUb, hU0, hu⟩ := HU a (by rwa [ha, add_sub_cancel_left])
  set Q := Geom.cell d (.periodic Λ) with hQdef
  set k := h * a ^ (-(1 / 2) : ℝ) with hk
  have hk0 : 0 < k := by positivity
  set q := a ^ (d / 2 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  -- the powers of `a`
  have e1 : a ^ (1 + d / 2 : ℝ) = a * q := by rw [Real.rpow_add ha0, Real.rpow_one]
  have e2 : k ^ 2 * a = h ^ 2 := by
    rw [hk, mul_pow, ← Real.rpow_natCast (a ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul ha0.le, mul_assoc]
    norm_num [Real.rpow_neg_one, ha0.ne']
  have e3 : k ^ d * q = h ^ d := by
    rw [hk, mul_pow, ← Real.rpow_natCast (a ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul ha0.le, hq,
      mul_assoc, ← Real.rpow_add ha0]
    ring_nf
    simp
  -- the energy
  have hm := hρ.mult (N := (k ^ d)⁻¹) (by positivity)
  have hT : semiT (.periodic Λ) k ρ =
      k ^ (d + 2) * (latInf (latt Λ) (mult (k ^ d)⁻¹ ρ)).toReal := by
    rw [semiT, energyT, kineticE_periodic (by omega) hm]
  have key := R1.lower_one_cell hΛ C hA hh hU2.continuous hU0 hu
    (fun j x => congrArg (a * ·) (hW.invariant j x)) hm.smooth.continuous (fun x => (hm.pos x).le)
    (horb _ hU2 hUb hU0 hu h hh (hle.trans (min_le_left _ _)))
    (Asm.latInf_mult_ne_top hd hρ (by positivity))
  have hen' := hen _ hU2.continuous hU0 hu h hh
  have e4 : ∫ x in Q, a * potential ρ x * mult (k ^ d)⁻¹ ρ x =
      a * (k ^ d)⁻¹ * (bulkR Q ρ + ∫ x in Q, eTF d (potential ρ x)) := by
    rw [← R1.integral_potential_mul (by omega) hρ, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp only [mult]; ring)
  rw [e4] at key
  rw [rest, hT, energyB_eq_bulkR hρ, energyP_eq_gradR hρ, e1]
  change -(h ^ (d + 1) * (∫ x in Q, dens h C.m (fun x => a * potential ρ x) C.χS negP x) -
    a * q * _ + _) - _ ≤ _
  set L := (latInf (latt Λ) (mult (k ^ d)⁻¹ ρ)).toReal
  set J := ∫ x in Q, dens h C.m (fun x => a * potential ρ x) C.χS negP x
  set G := ∫ x in Q, eTF d (potential ρ x)
  set P := expectedCoeff d * gradR Q ρ
  change _ ≤ a * q * (k ^ (d + 2) * L - (bulkR Q ρ + k ^ 2 * P))
  set b := bulkR Q ρ
  have hkd : 0 < k ^ d := by positivity
  have h3 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ h ^ d)
  have h4 : h ^ d * (a * (k ^ d)⁻¹ * (b + G)) = a * q * (b + G) := by
    rw [← e3]; field_simp
  have h5 : a * q * (k ^ (d + 2) * L - (b + k ^ 2 * P)) =
      h ^ (d + 2) * L - a * q * b - h ^ 2 * q * P := by
    rw [pow_add h, ← e3, ← e2]; ring
  have h6 : A * h ^ 4 * (h ^ (d + 1) * J) ≤ A * h ^ 4 * E := by gcongr
  rw [h4] at h3
  rw [h5]
  have h7 : h ^ d * (h ^ 2 * L + (1 + A * h ^ 4) * (h * J)) =
      h ^ (d + 2) * L + h ^ (d + 1) * J + A * h ^ 4 * (h ^ (d + 1) * J) := by ring
  rw [h7] at h3
  linarith

end NextOrder.Fourth.Rods
