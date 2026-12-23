module

public import NextOrder.Assembly.Defs
public import NextOrder.Stub.A1
public import NextOrder.Stub.A5
public import NextOrder.Stub.R7a

/-!
# The energy formulas (node A16 of ASSEMBLY)

Let `Q` be the cell, `W = potential ρ`, `V` smooth and periodic, `n̄ = ∫_Q n₀`, `v₁ = ∫ s² κ(s) ds`,
`v_η = η² v₁`, `v_* = t₀^{-2} v₁`, and `X_η(h) = orbitTerm`, the contribution of the closed orbits.

* `Asm.cPi_mul_liouville_le`: `(2π)^{-d} σ(𝒵) ≤ n̄` per cell;
* `Asm.tendsto_integral_dens`: for band limited `f` the integral over the cell,
  `h^{d-1} ∫_Q dens f - f^(0) n̄ - (2π)^{-d} ∫_𝒵 ksum f dσ → 0`;
* `Asm.energy_minus`:
  `h^{-2} (h^{d+1} ∫_Q dens F_η - ∫_Q e_TF(W+hV)) + β P - v_η n̄/2 + X_η(h) → 0`;
* `Asm.energy_plus`:
  `h^{-2} (h^{d+1} ∫_Q dens (ε g_η) + ∫_Q e_TF(W+hV))
    ≤ β P + v_η n̄/2 + X_η(h) + 2 v₁ η n̄/t₀ + o(1)`.

**Proof.**  With the kernel `κ_*` for `t₀` and `F(ε) = K(ε) - ε g(ε)` one has, for `S = F_* - F_η`,

`F_η = K_* - S - ε g_*`,   `ε g_η = ε g_* - K_* + S + K_η`.

The expansion for short times gives the term with `ε g_*`.  The functions `K_*`, `K_η`, `S` are band
limited, so the density theorem applies to them, and their sums over the returns are `0`, a small
number, and `(ω²/2) 𝖡₂^η`.  The coefficients of `n̄` are `v_* - (v_* - v_η)/2 - v_*/2 = v_η/2` and
`v_*/2 - v_* + (v_* - v_η)/2 + v_η = v_η/2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder

variable {d : ℕ} {W V ρ : Pos d → ℝ}

namespace Asm

/-! ## 1. The cell -/

theorem continuous_levelDensity {g : Geom} (hW : Adm g W) : Continuous (levelDensity W) := by
  unfold levelDensity
  exact continuous_const.mul (hW.smooth.continuous.rpow_const fun x => .inl (hW.pos x).ne')

/-- `(2π)^{-d} σ(𝒵) ≤ ∫ n₀` per cell. -/
theorem cPi_mul_liouville_le (hd : 1 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) :
    cPi d * (liouville (.periodic Λ) W).real (closedPts W) ≤
      ∫ x in Geom.cell d (.periodic Λ), levelDensity W x := by
  have hP := hW.toIsPotential
  have hfin := Ret.isFiniteMeasure_liouville hP Λ
  have h1 := Dyn.lintegral_fst_liouville hP (.periodic Λ) (F := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Dyn.trialMeas, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  have h2 : (liouville (.periodic Λ) W).real univ = (2 * Real.pi) ^ d *
      ∫ x in Geom.cell d (.periodic Λ), levelDensity W x := by
    rw [measureReal_def, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun x => (Dyn.levelDensity_pos hd hP x).le)
        (Dyn.measurable_levelDensity hP).aestronglyMeasurable]
  have h3 : cPi d * (2 * Real.pi) ^ d = 1 := by
    rw [cPi]; field_simp
  calc cPi d * (liouville (.periodic Λ) W).real (closedPts W)
      ≤ cPi d * (liouville (.periodic Λ) W).real univ := by
        have := (Dyn.cPi_pos d).le
        exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) this
    _ = _ := by rw [h2, ← mul_assoc, h3, one_mul]

/-! ## 2. Band limited functions of the energy -/

/-- The integral of `dens f` over the cell, for band limited `f`. -/
theorem tendsto_integral_dens (hd : 2 ≤ d) {Λ B : ℝ} (hW : Adm (.periodic Λ) W) (C : Cut d B)
    (hV : SmoothPer (latt Λ) V) {f : ℝ → ℝ} (hf : Band f)
    (hD : DensityInput (.periodic Λ) W C V f) :
    Tendsto (fun h : ℝ => h ^ (d - 1) * (∫ x in Geom.cell d (.periodic Λ),
        dens h C.m (fun x => W x + h * V x) C.χS f x) -
      (hatR f 0).re * (∫ x in Geom.cell d (.periodic Λ), levelDensity W x) -
      cPi d * ∫ z in closedPts W, ksum W f h V z ∂liouville (.periodic Λ) W) (𝓝[>] 0) (𝓝 0) := by
  set Q := Geom.cell d (.periodic Λ) with hQ
  set μ : Measure (Pos d) := volume.restrict Q with hμ
  have hvol : IsFiniteMeasure μ :=
    ⟨by rw [hμ, Measure.restrict_apply_univ]; exact (Ret.volume_cell_ne_top d Λ).lt_top⟩
  have hn := continuous_levelDensity hW
  have key : Tendsto (fun h : ℝ => eLpNorm (fun x => h ^ (d - 1) *
      dens h C.m (fun x => W x + h * V x) C.χS f x - (hatR f 0).re * levelDensity W x -
        D0 W f h V x) 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
    simpa using ENNReal.Tendsto.mul_const hD.l2 (.inr hc)
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hc := continuous_dens C (U := fun x => W x + h * V x) hh f
  obtain ⟨-, i3, e3⟩ := Ret.integral_D0 hd hW hV hf hh
  have i1 : Integrable (fun x => h ^ (d - 1) *
      dens h C.m (fun x => W x + h * V x) C.χS f x) μ :=
    (integrableOn_cell hc).const_mul _
  have i2 : Integrable (fun x => (hatR f 0).re * levelDensity W x) μ :=
    (integrableOn_cell hn).const_mul _
  have i12 := i1.sub i2
  have e : h ^ (d - 1) * (∫ x in Q, dens h C.m (fun x => W x + h * V x) C.χS f x) -
      (hatR f 0).re * (∫ x in Q, levelDensity W x) -
      cPi d * ∫ z in closedPts W, ksum W f h V z ∂liouville (.periodic Λ) W =
      ∫ x, (h ^ (d - 1) * dens h C.m (fun x => W x + h * V x) C.χS f x -
        (hatR f 0).re * levelDensity W x - D0 W f h V x) ∂μ := by
    rw [integral_sub (by exact i12) i3, integral_sub i1 i2, integral_const_mul,
      integral_const_mul, e3]
  have hm := (i12.sub i3).aestronglyMeasurable
  rw [e]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (by exact hm)]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hm

/-! ## 3. The energy formulas -/

section
variable {Λ B t₀ : ℝ} {κ : ℝ → ℝ}

/-- The three limits behind both formulas, for `S = F_* - F_η`, `K_*`, `K_η`. -/
theorem energy_limits (hd : 2 ≤ d) (hW : Adm (.periodic Λ) W) (hκ : IsKernel κ 1) (C : Cut d B)
    (ht₀ : 0 < t₀) (hτ : ∀ z ∈ closedPts W, t₀ ≤ period W z) (hV : SmoothPer (latt Λ) V)
    (hD : ∀ f, Band f → DensityInput (.periodic Λ) W C V f) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun h : ℝ => h ^ (d - 1) * (∫ x in Geom.cell d (.periodic Λ),
        dens h C.m (fun x => W x + h * V x) C.χS
          (fun ε => fOf (kscale κ t₀⁻¹) ε - fOf (kscale κ η) ε) x) -
      (varK (kscale κ t₀⁻¹) - varK (kscale κ η)) / 2 *
        (∫ x in Geom.cell d (.periodic Λ), levelDensity W x) -
      orbitTerm Λ W (kscale κ η) h V) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => h ^ (d - 1) * (∫ x in Geom.cell d (.periodic Λ),
        dens h C.m (fun x => W x + h * V x) C.χS (kOf (kscale κ t₀⁻¹)) x) -
      varK (kscale κ t₀⁻¹) * (∫ x in Geom.cell d (.periodic Λ), levelDensity W x))
        (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), h ^ (d - 1) * (∫ x in Geom.cell d (.periodic Λ),
        dens h C.m (fun x => W x + h * V x) C.χS (kOf (kscale κ η)) x) ≤
      (varK (kscale κ η) + 2 * varK κ * η / t₀) *
        (∫ x in Geom.cell d (.periodic Λ), levelDensity W x) + ε := by
  have hP := hW.toIsPotential
  have hZ := Dyn.measurableSet_closedPts hP
  have hs := hκ.scale (inv_pos.2 ht₀)
  have he := hκ.scale hη
  have hfin := Ret.isFiniteMeasure_liouville hP Λ
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · obtain ⟨b, h0, -⟩ := Op.band_fOf_sub hs he
    refine (tendsto_integral_dens hd hW C hV b (hD _ b)).congr fun h => ?_
    have h1 : ∫ z in closedPts W, ksum W (fun ε => fOf (kscale κ t₀⁻¹) ε - fOf (kscale κ η) ε)
        h V z ∂liouville (.periodic Λ) W = 1 / 2 * ∫ z in closedPts W, frequency W z ^ 2 *
          bernS bern2 (kscale κ η) (frequency W z)
            (phase W h z - orbitMean W V z / frequency W z) ∂liouville (.periodic Λ) W := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hZ fun z hz => ?_
      simp only [(ksum_eq hκ hP ht₀ hτ hη h V hz).1]
      ring
    rw [h0, ofReal_re, h1, orbitTerm]
    ring
  · obtain ⟨b, h0, -⟩ := Op.band_kOf hs
    refine (tendsto_integral_dens hd hW C hV b (hD _ b)).congr fun h => ?_
    have h1 : ∫ z in closedPts W, ksum W (kOf (kscale κ t₀⁻¹)) h V z
        ∂liouville (.periodic Λ) W = 0 := by
      rw [setIntegral_congr_fun hZ fun z hz => (ksum_eq hκ hP ht₀ hτ hη h V hz).2.2.1]
      simp
    rw [h0, ofReal_re, h1]
    ring
  · obtain ⟨b, h0, -⟩ := Op.band_kOf he
    have hc : 0 ≤ 2 * varK κ * η / t₀ := by have := hκ.varK_nonneg; positivity
    have h2 : ∀ h : ℝ, cPi d * ∫ z in closedPts W, ksum W (kOf (kscale κ η)) h V z
        ∂liouville (.periodic Λ) W ≤ 2 * varK κ * η / t₀ *
          ∫ x in Geom.cell d (.periodic Λ), levelDensity W x := fun h => by
      have h3 := norm_setIntegral_le_of_norm_le_const
        (measure_lt_top (liouville (.periodic Λ) W) (closedPts W))
        (f := ksum W (kOf (kscale κ η)) h V) (C := 2 * varK κ * η / t₀) fun z hz =>
          (ksum_eq hκ hP ht₀ hτ hη h V hz).2.2.2
      have h4 := (Real.le_norm_self _).trans h3
      have h5 := (Dyn.cPi_pos d).le
      calc _ ≤ cPi d * (2 * varK κ * η / t₀ *
            (liouville (.periodic Λ) W).real (closedPts W)) := by gcongr
        _ = 2 * varK κ * η / t₀ * (cPi d *
            (liouville (.periodic Λ) W).real (closedPts W)) := by ring
        _ ≤ _ := by gcongr; exact cPi_mul_liouville_le (by omega) hW
    have h3 := tendsto_integral_dens hd hW C hV b (hD _ b)
    rw [h0, ofReal_re] at h3
    filter_upwards [h3.eventually_lt_const hε] with h hh
    linarith [h2 h]

variable (C : Cut d B) {U : Pos d → ℝ} {h : ℝ}

/-- The integral of a difference of densities over the cell. -/
theorem integral_dens_sub (hh : 0 < h) {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (fun ε => f₁ ε - f₂ ε) x =
      (∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS f₁ x) -
        ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS f₂ x := by
  rw [← integral_sub (integrableOn_cell (continuous_dens C hh f₁))
    (integrableOn_cell (continuous_dens C hh f₂))]
  exact integral_congr_ae (.of_forall fun x => dens_sub C hh h₁ h₂ x)

/-- `F_η = K_* - S - ε g_*`. -/
theorem integral_dens_fOf (hh : 0 < h) {κ₁ κ₂ : ℝ → ℝ} {T₁ T₂ : ℝ} (h₁ : IsKernel κ₁ T₁)
    (h₂ : IsKernel κ₂ T₂) : ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (fOf κ₂) x =
      (∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (kOf κ₁) x) -
      (∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (fun ε => fOf κ₁ ε - fOf κ₂ ε) x) -
        ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (fun ε => ε * gOf κ₁ ε) x := by
  have c1 := h₁.continuous_kOf
  have c2 : Continuous fun ε => fOf κ₁ ε - fOf κ₂ ε := h₁.continuous_fOf.sub h₂.continuous_fOf
  have c3 : Continuous fun ε => ε * gOf κ₁ ε := continuous_id.mul h₁.continuous_gOf
  have c4 : Continuous fun ε => kOf κ₁ ε - (fOf κ₁ ε - fOf κ₂ ε) := c1.sub c2
  rw [← integral_dens_sub C hh c1 c2, ← integral_dens_sub C hh c4 c3]
  have e : fOf κ₂ = fun ε => kOf κ₁ ε - (fOf κ₁ ε - fOf κ₂ ε) - ε * gOf κ₁ ε := funext fun ε => by
    rw [Op.fOf_eq h₁]; ring
  rw [← e]

/-- `ε g_η = ε g_* - K_* + S + K_η`. -/
theorem integral_dens_id_mul_gOf (hh : 0 < h) {κ₁ κ₂ : ℝ → ℝ} {T₁ T₂ : ℝ} (h₁ : IsKernel κ₁ T₁)
    (h₂ : IsKernel κ₂ T₂) :
    ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (fun ε => ε * gOf κ₂ ε) x =
      (∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (fun ε => ε * gOf κ₁ ε) x) -
      (∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (kOf κ₁) x) +
      (∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (fun ε => fOf κ₁ ε - fOf κ₂ ε) x) +
        ∫ x in Geom.cell d (.periodic Λ), dens h C.m U C.χS (kOf κ₂) x := by
  have c1 := h₂.continuous_kOf
  have c2 := h₂.continuous_fOf
  have e : (fun ε => ε * gOf κ₂ ε) = fun ε => kOf κ₂ ε - fOf κ₂ ε := funext fun ε => by
    rw [Op.fOf_eq h₂]; ring
  rw [e, integral_dens_sub C hh c1 c2, integral_dens_fOf C hh h₁ h₂]
  ring

/-- A16, (E-). -/
theorem energy_minus (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (_hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (hV : SmoothPer (latt Λ) V)
    (hD : ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun h : ℝ => (h⁻¹) ^ 2 * (h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ),
        dens h C.m (fun x => potential ρ x + h * V x) C.χS (fOf (kscale κ η)) x) -
        ∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x + h * V x)) +
      expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ -
      η ^ 2 * varK κ / 2 * (∫ x in Geom.cell d (.periodic Λ), levelDensity (potential ρ) x) +
      orbitTerm Λ (potential ρ) (kscale κ η) h V) (𝓝[>] 0) (𝓝 0) := by
  have hW : Adm (.periodic Λ) (potential ρ) := hρ.adm hd
  obtain ⟨l1, l2, -⟩ := energy_limits hd hW hκ C ht₀ hτ hV hD hη
  have l3 := (l2.sub l1).sub (hS.energy.sub_const (expectedCoeff d *
    gradR (Geom.cell d (.periodic Λ)) ρ + varK (kscale κ t₀⁻¹) / 2 *
      ∫ x in Geom.cell d (.periodic Λ), levelDensity (potential ρ) x))
  rw [sub_self, sub_self, sub_self] at l3
  refine l3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := (mem_Ioi.1 hh).ne'
  have e1 : h ^ (d + 1) = h ^ 2 * h ^ (d - 1) := by rw [← pow_add]; congr 1; omega
  rw [integral_dens_fOf C hh (hκ.scale (inv_pos.2 ht₀)) (hκ.scale hη), ← varK_kscale κ hη, e1]
  field_simp
  ring

/-- A16, (E+). -/
theorem energy_plus (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (_hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (hV : SmoothPer (latt Λ) V)
    (hD : ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (h⁻¹) ^ 2 * (h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ),
        dens h C.m (fun x => potential ρ x + h * V x) C.χS (fun ε => ε * gOf (kscale κ η) ε) x) +
        ∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x + h * V x)) ≤
      expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ + orbitTerm Λ (potential ρ)
        (kscale κ η) h V + (η ^ 2 * varK κ / 2 + 2 * varK κ * η / t₀) *
          (∫ x in Geom.cell d (.periodic Λ), levelDensity (potential ρ) x) + ε := by
  have hW : Adm (.periodic Λ) (potential ρ) := hρ.adm hd
  obtain ⟨l1, l2, l4⟩ := energy_limits hd hW hκ C ht₀ hτ hV hD hη
  have l3 := (hS.energy.sub l2).add l1
  rw [sub_zero, add_zero] at l3
  filter_upwards [self_mem_nhdsWithin, l4 (ε / 2) (half_pos hε),
    l3.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))] with h hh h1 h2
  have hh0 : h ≠ 0 := (mem_Ioi.1 hh).ne'
  have e1 : h ^ (d + 1) = h ^ 2 * h ^ (d - 1) := by rw [← pow_add]; congr 1; omega
  rw [integral_dens_id_mul_gOf C hh (hκ.scale (inv_pos.2 ht₀)) (hκ.scale hη),
    ← varK_kscale κ hη]
  rw [e1] at h2 ⊢
  have e2 : ∀ a b c e f : ℝ, h⁻¹ ^ 2 * (h ^ 2 * h ^ (d - 1) * (a - b + c + e) + f) =
      h⁻¹ ^ 2 * (h ^ 2 * h ^ (d - 1) * a + f) - h ^ (d - 1) * b + h ^ (d - 1) * c +
        h ^ (d - 1) * e := fun a b c e f => by field_simp; ring
  rw [e2]
  linarith

end

end Asm

end NextOrder
