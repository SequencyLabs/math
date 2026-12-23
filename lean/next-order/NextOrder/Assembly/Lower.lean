module

public import NextOrder.Assembly.EnergyFormulas
public import NextOrder.Assembly.Nets
public import NextOrder.Locality.Nodes
public import NextOrder.Stub.A3

/-!
# The lower bound (node A17 of ASSEMBLY)

Let `T_h = h^{d+2} T_per(h^{-d}ρ)`, `B` the bulk term, `β = expectedCoeff d`, `P` the gradient term.

* `Asm.functionalJS_eq`: `J_h^η(V) = X_η(h) - ½ ∫ n₀V²`;
* `Asm.exists_le_functionalJ`: `J_h(V) ≥ -M` with `M` independent of `h`;
* `Asm.latInf_mult_ne_top`: the energy per cell is finite;
* `Asm.lower_one`: for one smooth periodic `V`, `h^{-2}(T_h - B) ≥ βP + J_h(V) - δ` for small `h`;
* `Asm.lower`: `h^{-2}(T_h - B) ≥ βP + m_h - δ` for small `h`.

**Proof.**  `Asm.lower_fixed` says `∫_Q (W+hV)ρ ≤ T_h + (1+h³)E` with `E = h^{d+1}∫_Q dens F_η`.
The expansion of the Thomas-Fermi functions gives
`∫_Q (W+hV)ρ = ∫_Q e_TF(W+hV) + B - (h²/2)∫ n₀V² + O(h³)`, and `Asm.energy_minus` gives `E` up to
`o(h²)`.  Together `h^{-2}(T_h - B) ≥ βP + J_h^η(V) - v_η n̄/2 - o(1) - hE`.  Since `J_h(V)` is
bounded from below, `E` is bounded from above, so `hE ≤ o(1)`.  Then `η` is chosen small, and
`Asm.net_lower` reduces the supremum `m_h` to finitely many `V`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder

variable {d : ℕ} {W V ρ : Pos d → ℝ}

namespace Asm

/-- `J_h^η(V) = X_η(h) - ½ ∫ n₀V²`. -/
theorem functionalJS_eq (Λ : ℝ) (W : Pos d → ℝ) (κ : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) :
    functionalJS (.periodic Λ) W κ h V =
      orbitTerm Λ W κ h V - quadTerm (.periodic Λ) W V / 2 := by
  rw [functionalJS, orbitTerm]; ring

/-- Smooth periodic functions are trial functions. -/
theorem isTrial_of_smoothPer (hd : 1 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W)
    (hV : SmoothPer (latt Λ) V) : IsTrial (.periodic Λ) W V := by
  refine ⟨fun k x => hV.per k x, ?_⟩
  have hn := continuous_levelDensity hW
  have hc := hV.smooth.continuous
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  exact (Dyn.integrable_trialMeas_iff hd hW.toIsPotential).2 (integrableOn_cell (hn.mul (hc.pow 2)))

/-- `J_h(V)` is bounded from below, uniformly in `h`. -/
theorem exists_le_functionalJ (hd : 2 ≤ d) {g : Geom} (hW : Adm g W) (hV : IsTrial g W V) :
    ∃ M, ∀ h, -M ≤ functionalJ g W h V := by
  refine ⟨orbitWeight g W / 24 + 1 / 2 * (√(quadTerm g W V) + √(quadTerm g W 0) +
    √(orbitWeight g W)) * √(quadTerm g W (V - 0)), fun h => ?_⟩
  have h0 := Dyn.isTrial_zero g W
  have h1 := (abs_le.1 (Dyn.functionalJ_lipschitz hd hW hV h0 h)).1
  have h2 := (Dyn.functionalJ_bounds hd hW h0 h).1
  linarith

/-- The lowest energy per cell is finite. -/
theorem latInf_mult_ne_top (hd : 2 ≤ d) {Λ : ℝ} (hρ : InClass (.periodic Λ) ρ) {c : ℝ}
    (hc : 0 < c) : latInf (latt Λ) (mult c ρ) ≠ ⊤ := by
  obtain ⟨_, _, h⟩ := percell_upper hd
  exact (h Λ (mult c ρ) hρ.geom.1 ((contDiff_const.mul hρ.smooth).of_le (by exact_mod_cast le_top))
    (fun x => mul_pos hc (hρ.pos x)) fun a x => congrArg (c * ·) (hρ.geom.2 a x)).1

/-- The arithmetic of the lower bound: `Y = ∫(W+hV)ρ`, `G = ∫e_TF(W+hV)`,
`E = h^{d+1}∫dens F_η`. -/
theorem lower_arith {h T E Y G b q A c X p M ε : ℝ} (hh : 0 < h) (h1 : Y ≤ T + (1 + h ^ 3) * E)
    (h2 : |Y - G - b + h ^ 2 / 2 * q| ≤ A * h ^ 3) (h3 : h⁻¹ ^ 2 * (E - G) + p - c + X < ε)
    (h4 : h * E ≤ M * h) : p + X - q / 2 - c - ε - (A + M) * h ≤ h⁻¹ ^ 2 * (T - b) := by
  have hi : 0 < h⁻¹ ^ 2 := by positivity
  have e1 : h⁻¹ ^ 2 * (T - b) = h⁻¹ ^ 2 * (T + (1 + h ^ 3) * E - Y) +
      h⁻¹ ^ 2 * (Y - G - b + h ^ 2 / 2 * q) - q / 2 - h⁻¹ ^ 2 * (E - G) - h * E := by
    field_simp; ring
  have h5 : 0 ≤ h⁻¹ ^ 2 * (T + (1 + h ^ 3) * E - Y) := mul_nonneg hi.le (by linarith)
  have h6 : -(A * h) ≤ h⁻¹ ^ 2 * (Y - G - b + h ^ 2 / 2 * q) := by
    calc -(A * h) = h⁻¹ ^ 2 * -(A * h ^ 3) := by field_simp
      _ ≤ _ := by gcongr; exact (abs_le.1 h2).1
  rw [e1]
  linarith

section
variable {Λ B t₀ : ℝ} {κ : ℝ → ℝ}

/-- The lower bound with one smooth periodic potential `V`. -/
theorem lower_one (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (hV : SmoothPer (latt Λ) V)
    (hD : ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ +
      functionalJ (.periodic Λ) (potential ρ) h V - δ ≤
        (h⁻¹) ^ 2 * (h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal -
          bulkR (Geom.cell d (.periodic Λ)) ρ) := by
  have hW : Adm (.periodic Λ) (potential ρ) := hρ.adm hd
  have hT := isTrial_of_smoothPer (by omega) hW hV
  obtain ⟨A₁, hA₁⟩ := Dyn.functionalJS_sub_le hd hW hκ.mollifier
  obtain ⟨M, hM⟩ := exists_le_functionalJ hd hW hT
  set n := ∫ x in Geom.cell d (.periodic Λ), levelDensity (potential ρ) x with hn
  have hn0 : 0 ≤ n :=
    integral_nonneg fun x => (Dyn.levelDensity_pos (by omega) hW.toIsPotential x).le
  have hv0 : 0 ≤ varK κ := hκ.varK_nonneg
  -- the choice of `η`
  set S := |A₁| + varK κ * n + 1 with hSdef
  have hS0 : 0 < S := by positivity
  set η := min 1 (δ / (4 * S)) with hηdef
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : A₁ * η + η ^ 2 * varK κ / 2 * n ≤ δ / 4 := by
    calc A₁ * η + η ^ 2 * varK κ / 2 * n ≤ |A₁| * η + 1 * η * (varK κ * n) := by
          have h1 : A₁ * η ≤ |A₁| * η := by gcongr; exact le_abs_self _
          have h2 : η ^ 2 ≤ 1 * η := by rw [pow_two]; gcongr
          have h3 : 0 ≤ varK κ * n := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h2 h3, mul_nonneg (sq_nonneg η) h3]
      _ ≤ S * η := by rw [hSdef]; nlinarith
      _ ≤ S * (δ / (4 * S)) := by gcongr; exact min_le_right _ _
      _ = δ / 4 := by field_simp
  -- the four inputs
  obtain ⟨h₁, hh₁, H1⟩ := lower_fixed hd hρ hκ hη hV hB C
  obtain ⟨A₂, h₂, hh₂, H2⟩ := tf_expansion hd hρ hV
  have H3 := energy_minus hd hρ hκ hB C ht₀ hτ hV hD hS hη
  have H4 : ∃ M', ∀ᶠ h in 𝓝[>] (0 : ℝ), h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ),
      dens h C.m (fun x => potential ρ x + h * V x) C.χS (fOf (kscale κ η)) x) ≤ M' := by
    set K := 1 - expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ + η ^ 2 * varK κ / 2 * n +
      M + A₁ * η - quadTerm (.periodic Λ) (potential ρ) V / 2 with hK
    set Y₀ := ∫ x in Geom.cell d (.periodic Λ), potential ρ x * ρ x with hY₀
    set Y₁ := ∫ x in Geom.cell d (.periodic Λ), V x * ρ x with hY₁
    have i0 : Integrable (fun x => potential ρ x * ρ x)
        (volume.restrict (Geom.cell d (.periodic Λ))) :=
      integrableOn_cell (hW.smooth.continuous.mul hρ.smooth.continuous)
    have i1 : Integrable (fun x => V x * ρ x) (volume.restrict (Geom.cell d (.periodic Λ))) :=
      integrableOn_cell (hV.smooth.continuous.mul hρ.smooth.continuous)
    have e1 : ∀ h : ℝ, ∫ x in Geom.cell d (.periodic Λ), (potential ρ x + h * V x) * ρ x =
        Y₀ + h * Y₁ := fun h => by
      rw [hY₀, hY₁, ← integral_const_mul, ← integral_add i0 (i1.const_mul h)]
      exact integral_congr_ae (.of_forall fun x => by ring)
    have h1 : Tendsto (fun h : ℝ => Y₀ + h * Y₁ - bulkR (Geom.cell d (.periodic Λ)) ρ +
        h ^ 2 / 2 * quadTerm (.periodic Λ) (potential ρ) V + A₂ * h ^ 3 + h ^ 2 * K) (𝓝[>] 0)
          (𝓝 (Y₀ - bulkR (Geom.cell d (.periodic Λ)) ρ)) := by
      have h2 : Continuous fun h : ℝ => Y₀ + h * Y₁ - bulkR (Geom.cell d (.periodic Λ)) ρ +
        h ^ 2 / 2 * quadTerm (.periodic Λ) (potential ρ) V + A₂ * h ^ 3 + h ^ 2 * K := by fun_prop
      have h3 := h2.tendsto 0
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine ⟨Y₀ - bulkR (Geom.cell d (.periodic Λ)) ρ + 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT hh₂, H3.eventually_lt_const one_pos,
      h1.eventually_lt_const (lt_add_one _)] with h hh a2 a3 a4
    have hh0 : 0 < h := hh
    have b1 := (abs_le.1 (H2 h hh a2.2)).1
    rw [e1] at b1
    have b2 := (abs_le.1 (hA₁ η hη hη1 h hh V hT)).1
    rw [functionalJS_eq] at b2
    refine le_trans ?_ a4.le
    set E := h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ),
      dens h C.m (fun x => potential ρ x + h * V x) C.χS (fOf (kscale κ η)) x)
    set G := ∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x + h * V x)
    have b3 : h⁻¹ ^ 2 * (E - G) ≤ K := by rw [hK]; linarith [hM h]
    have b4 : E - G ≤ h ^ 2 * K := by
      calc E - G = h ^ 2 * (h⁻¹ ^ 2 * (E - G)) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  obtain ⟨M', H4⟩ := H4
  have H5 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (A₂ + M') * h < δ / 4 := by
    have h1 : Tendsto (fun h : ℝ => (A₂ + M') * h) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun h : ℝ => (A₂ + M') * h) (𝓝 0) (𝓝 ((A₂ + M') * 0)) :=
        (continuous_const_mul _).tendsto 0
      rw [mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact h1.eventually_lt_const (by positivity)
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT hh₁, Ioc_mem_nhdsGT hh₂,
    H3.eventually_lt_const (show (0 : ℝ) < δ / 4 by positivity), H4, H5] with h hh a1 a2 a3 a4 a5
  have hh0 : 0 < h := hh
  have b1 := H1 h hh a1.2 (latInf_mult_ne_top hd hρ (by positivity))
  have b2 := lower_arith (M := M') hh0 b1 (H2 h hh a2.2) a3
    (by rw [mul_comm M']; exact mul_le_mul_of_nonneg_left a4 hh0.le)
  have b3 := (abs_le.1 (hA₁ η hη hη1 h hh V hT)).1
  rw [functionalJS_eq] at b3
  linarith

/-- A01–A03, A05, A06, A08–A12, A15–A17.  The lower bound. -/
theorem lower (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (hD : ∀ V, SmoothPer (latt Λ) V → ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ∀ V, SmoothPer (latt Λ) V → ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ + mh (.periodic Λ) (potential ρ) h - δ ≤
        (h⁻¹) ^ 2 * (h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal -
          bulkR (Geom.cell d (.periodic Λ)) ρ) := by
  have hW : Adm (.periodic Λ) (potential ρ) := hρ.adm hd
  obtain ⟨s, hs, hnet⟩ := net_lower hd hW (half_pos hδ)
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ V ∈ s,
      expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ +
        functionalJ (.periodic Λ) (potential ρ) h V - δ / 2 ≤
          (h⁻¹) ^ 2 * (h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal -
            bulkR (Geom.cell d (.periodic Λ)) ρ) :=
    (eventually_all_finset s).2 fun V hV => lower_one hd hρ hκ hB C ht₀ hτ (hs V hV)
      (hD V (hs V hV)) (hS V (hs V hV)) (half_pos hδ)
  filter_upwards [self_mem_nhdsWithin, h1] with h hh h2
  obtain ⟨V, hV, h3⟩ := hnet h hh
  linarith [h2 V hV]

end

end Asm

end NextOrder
