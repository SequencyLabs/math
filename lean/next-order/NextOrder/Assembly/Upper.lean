module

public import NextOrder.Assembly.Nets
public import NextOrder.Assembly.Correction
public import NextOrder.Assembly.TrialDensity
public import NextOrder.Stub.A4
public import NextOrder.Stub.A6

/-!
# The upper bound (node A20 of ASSEMBLY)

Let `T_h = h^{d+2} T_per(h^{-d}ρ)` be the lowest energy per cell and `m_h` the maximum of the
functional `J_h`.  Then `h⁻²(T_h - B(ρ)) ≤ β P(ρ) + m_h + o(1)`.

* `Asm.upper_one`: the bound with a fixed potential `V`, whose residual `resid` is at most `L t` in
  `L²`;
* `Asm.upper`: the bound, by the finite set of potentials of `Asm.net_upper`.

**Proof.**  The trial operator (`Asm.upper_fixed`) has the density `h^{-d}(ρ + h e₁)`.  Its energy
is `B + h ∫ W e₁ + h² (β P + J_h^η(V) + ∫ V e₁ + O(η)) + o(h²)` by `Asm.tf_expansion` and
`Asm.energy_plus`.  The correction of the density with the weight `t` (`Asm.correction`) cancels the
term `h ∫ W e₁` and costs `O(h² (t + t⁻¹ ‖e₁‖² + t⁻¹ ‖h∇e₁‖²))`.  By `Asm.trial_density`,
`‖e₁‖ ≤ (L+1) t` and `‖h∇e₁‖ ≤ t` for small `h`.  Order of the limits: first `h → 0`, then `t → 0`,
then `η → 0`; the constant `A₀` of `Asm.upper_one` does not depend on `t`, `η`, `V`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos IsBessel dirichlet)
open scoped ENNReal NNReal ContDiff

namespace NextOrder

variable {d : ℕ} {W V ρ : Pos d → ℝ}

namespace Asm

variable {Λ B t₀ : ℝ} {κ : ℝ → ℝ}

/-- From the norm in `L²` to a real integral. -/
theorem integral_norm_sq_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {a : ℝ} (ha : 0 ≤ a) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal a) :
    ∫ x, ‖f x‖ ^ 2 ∂μ ≤ a ^ 2 := by
  have hf : MemLp f 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top)
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.ofReal_le_ofReal_iff ha] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
  rw [← one_div, ← Real.sqrt_eq_rpow] at h
  exact (Real.sqrt_le_left ha).1 h

/-- Smooth periodic functions are trial functions. -/
theorem _root_.NextOrder.SmoothPer.isTrial (hd : 1 ≤ d) (hW : Adm (.periodic Λ) W)
    (hV : SmoothPer (latt Λ) V) : IsTrial (.periodic Λ) W V := by
  have hP := hW.toIsPotential
  have hVc := hV.smooth.continuous
  refine ⟨hV.invariant, (memLp_two_iff_integrable_sq hVc.aestronglyMeasurable).2 ?_⟩
  refine (Dyn.integrable_trialMeas_iff (g := .periodic Λ) (by omega) hP).2 (integrableOn_cell ?_)
  unfold levelDensity
  exact (continuous_const.mul
    (hP.smooth.continuous.rpow_const fun x => .inl (hP.pos x).ne')).mul (hVc.pow 2)

/-- A continuous function that is `O(h)`, uniformly, tends to `0` in `L²` of the cell. -/
theorem eventually_eLpNorm_le {E : Type*} [NormedAddCommGroup E] {F : ℝ → Pos d → E} {A ε : ℝ}
    (hε : 0 < ε) (hF : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F h)
      (volume.restrict (Geom.cell d (.periodic Λ))) ∧ ∀ x, ‖F h x‖ ≤ A * h) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), eLpNorm (F h) 2 (volume.restrict (Geom.cell d (.periodic Λ))) ≤
      ENNReal.ofReal ε := by
  have h1 : Tendsto (fun h : ℝ => (volume.restrict (Geom.cell d (.periodic Λ))) univ ^
      (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (A * h)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun h : ℝ => ENNReal.ofReal (A * h)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun h : ℝ => A * h) (𝓝[>] 0) (𝓝 (A * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.tendsto_ofReal h3
    have h4 := ENNReal.Tendsto.const_mul (a := (volume.restrict (Geom.cell d (.periodic Λ))) univ ^
      (2 : ℝ≥0∞).toReal⁻¹) h2 (.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
        rw [Measure.restrict_apply_univ]; exact (volume_cell_lt_top Λ).ne)))
    simpa using h4
  filter_upwards [hF, h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with h h2 h3
  exact (eLpNorm_le_of_ae_bound h2.1 (.of_forall h2.2)).trans h3.le

/-- The trial operator for one potential `V`, together with its density: `s = h^d r - ρ` is small in
`L^∞`, and `‖h⁻¹s‖`, `‖∇s‖` are small in `L²` of the cell. -/
theorem trial_family (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (hV : SmoothPer (latt Λ) V)
    (hD : ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V) {η : ℝ} (hη : 0 < η)
    {t c L : ℝ} (ht : 0 < t) (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ A : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      eLpNorm (resid (potential ρ) (kscale κ η) h V) 2
        (volume.restrict (Geom.cell d (.periodic Λ))) ≤ ENNReal.ofReal (L * t) →
      ∃ (g : ℕ → L2 d) (r : Pos d → ℝ),
        IsBessel (orbit (latt Λ) g) ∧ ContDiff ℝ 1 r ∧ (∀ x, 0 ≤ r x) ∧
        (∀ a x, r (x + latt Λ a) = r x) ∧
        (∀ᵐ x, ∑' p, ‖orbit (latt Λ) g p x‖ₑ ^ 2 = ENNReal.ofReal (r x)) ∧
        ∑' n, dirichlet (g n : Pos d → ℂ) ≠ ⊤ ∧ (∀ x, |h ^ d * r x - ρ x| ≤ c * t) ∧
        ∫ x in Geom.cell d (.periodic Λ), (h⁻¹ * (h ^ d * r x - ρ x)) ^ 2 ≤ ((L + 1) * t) ^ 2 ∧
        ∫ x in Geom.cell d (.periodic Λ), ‖h ^ d • fderiv ℝ r x - fderiv ℝ ρ x‖ ^ 2 ≤ t ^ 2 ∧
        h ^ (d + 2) * (∑' n, dirichlet (g n : Pos d → ℂ)).toReal ≤
          h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ), dens h C.m
            (fun x => potential ρ x + h * V x) C.χS (fun ε => ε * gOf (kscale κ η) ε) x) +
          (∫ x in Geom.cell d (.periodic Λ), (potential ρ x + h * V x) * (h ^ d * r x)) +
            A * h ^ 3 := by
  obtain ⟨⟨A₁, h₁, hh₁, H₁⟩, hl2, hgr⟩ := trial_density hd hρ hκ hB C ht₀ hτ hV hD hS hη
  obtain ⟨A₂, h₂, hh₂, H₂⟩ := upper_fixed hd hρ hκ hη hV hB C
  refine ⟨A₂, ?_⟩
  have hρ1 : ContDiff ℝ 1 ρ := hρ.smooth.of_le (by norm_cast)
  set μ := volume.restrict (Geom.cell d (.periodic Λ)) with hμ
  set D : ℝ → Pos d → ℝ := fun h => dens h C.m (fun x => potential ρ x + h * V x) C.χS
    (gOf (kscale κ η)) with hDdef
  -- choose the families
  choose! g₀ r hgrs using H₂
  have hA₂ : 0 ≤ A₂ := by
    have h1 := (hgrs h₂ hh₂ le_rfl).2.2.2.2.2.1 0
    exact nonneg_of_mul_nonneg_left
      ((mul_nonneg (pow_nonneg hh₂.le _) (abs_nonneg _)).trans h1) (pow_pos hh₂ 3)
  have hsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ a := by
    filter_upwards [Ioc_mem_nhdsGT ha] with h hh using hh
  -- the two errors in `L²`
  have hE₁ : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => h⁻¹ * (h ^ d * (r h x - D h x))) 2 μ ≤ ENNReal.ofReal (t / 2) := by
    refine eventually_eLpNorm_le (A := A₂) (half_pos ht) ?_
    filter_upwards [hsmall _ hh₂, hsmall 1 one_pos] with h ⟨hh, hle⟩ ⟨_, hle1⟩
    obtain ⟨-, k1, -, -, -, k2, -⟩ := hgrs h hh hle
    refine ⟨(continuous_const.mul (continuous_const.mul (k1.continuous.sub
      (continuous_dens C hh _)))).aestronglyMeasurable, fun x => ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hh), abs_of_pos (pow_pos hh d)]
    calc h⁻¹ * (h ^ d * |r h x - D h x|) ≤ h⁻¹ * (A₂ * h ^ 3) :=
          mul_le_mul_of_nonneg_left (k2 x) (inv_nonneg.2 hh.le)
      _ = A₂ * h * h := by field_simp
      _ ≤ A₂ * h := mul_le_of_le_one_right (by positivity) hle1
  have hE₂ : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => h ^ d • (fderiv ℝ (r h) x - fderiv ℝ (D h) x)) 2 μ ≤
        ENNReal.ofReal (t / 2) := by
    refine eventually_eLpNorm_le (A := A₂) (half_pos ht) ?_
    filter_upwards [hsmall _ hh₂] with h ⟨hh, hle⟩
    obtain ⟨-, -, -, -, -, -, k2, -⟩ := hgrs h hh hle
    refine ⟨(((measurable_fderiv ℝ _).sub (measurable_fderiv ℝ _)).const_smul
      (h ^ d)).aestronglyMeasurable, fun x => ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le d)]
    exact k2 x
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (t / 2) := ENNReal.ofReal_pos.2 (half_pos ht)
  have hq : 0 < c * t / (|A₁| + A₂ + 1) := by positivity
  filter_upwards [hE₁, hE₂, hl2.eventually (gt_mem_nhds hpos), hgr.eventually (gt_mem_nhds hpos),
    hsmall _ hh₁, hsmall _ hh₂, hsmall 1 one_pos, hsmall _ hq]
    with h e₁ e₂ e₃ e₄ ⟨hh, hle₁⟩ ⟨_, hle₂⟩ ⟨_, hle1⟩ ⟨_, hleq⟩ hres
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hgrs h hh hle₂
  refine ⟨g₀ h, r h, k1, k2, k3, k4, k5, k8, fun x => ?_, ?_, ?_, k9⟩
  · have a1 := H₁ h hh hle₁ x
    have a2 := k6 x
    calc |h ^ d * r h x - ρ x| = |h ^ d * (r h x - D h x) + (h ^ d * D h x - ρ x)| := by ring_nf
      _ ≤ h ^ d * |r h x - D h x| + |h ^ d * D h x - ρ x| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_pos (pow_pos hh d)]
      _ ≤ A₂ * h ^ 3 + A₁ * h := add_le_add a2 a1
      _ ≤ A₂ * h + |A₁| * h := by
          gcongr
          · exact pow_le_of_le_one hh.le hle1 three_ne_zero
          · exact le_abs_self _
      _ ≤ (|A₁| + A₂ + 1) * h := by nlinarith
      _ ≤ (|A₁| + A₂ + 1) * (c * t / (|A₁| + A₂ + 1)) := by gcongr
      _ = c * t := by field_simp
  · have a1 : eLpNorm (fun x => h⁻¹ * (h ^ d * r h x - ρ x)) 2 μ ≤
        ENNReal.ofReal ((L + 1) * t) := by
      have a2 : (fun x => h⁻¹ * (h ^ d * r h x - ρ x)) =
          ((fun x => h⁻¹ * (h ^ d * (r h x - D h x))) + fun x => h⁻¹ * (h ^ d * D h x - ρ x) -
            resid (potential ρ) (kscale κ η) h V x) + resid (potential ρ) (kscale κ η) h V := by
        funext x; simp only [Pi.add_apply]; ring
      rw [a2]
      refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans
        (add_le_add e₁ e₃.le)) hres).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    refine le_trans (le_of_eq ?_) (integral_norm_sq_le (by positivity) a1)
    simp only [Real.norm_eq_abs, sq_abs, hμ]
  · refine integral_norm_sq_le ht.le ?_
    have a2 : (fun x => h ^ d • fderiv ℝ (r h) x - fderiv ℝ ρ x) =
        (fun x => h ^ d • (fderiv ℝ (r h) x - fderiv ℝ (D h) x)) +
          fun x => h ^ d • fderiv ℝ (D h) x - fderiv ℝ ρ x := by
      funext x; simp only [Pi.add_apply, smul_sub]; abel
    rw [a2]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add e₂ e₄.le).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The sum of all terms, as an inequality between real numbers.  `E` is the energy of the trial
family times `h^{d+2}`, `y` the term with `ε g_η`, `F = ∫ eTF(U)`, `X₀ = ∫ Uρ`, `I = ∫ W s`,
`J = ∫ V e₁`, `S₀ = ∫ s²`, `S₁ = ∫ |∇s|²`, `O` the contribution of the closed orbits, `q = ∫ n₀V²`,
`K = M² + (L+1)²`. -/
theorem upper_arith {h t η δ b I P m O q K w a a' y F X₀ J E T S₀ S₁ A₁ A₂ A₃ : ℝ} (hh : 0 < h)
    (ht : 0 < t) (ht1 : t < 1) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA₁ : 0 ≤ A₁) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hm : -w ≤ m) (hh3 : (|A₂| + |A₃|) * h ≤ δ / 3)
    (hen : (h⁻¹) ^ 2 * (y + F) ≤ P + O + a * η + δ / 3)
    (htf : X₀ - F - b + h ^ 2 / 2 * q ≤ A₂ * h ^ 3) (hJ : O - q / 2 ≤ m + a' * η)
    (hVe : J ≤ t * K / 2) (hE : E ≤ y + (X₀ + I + h ^ 2 * J) + A₃ * h ^ 3)
    (hS₀ : S₀ ≤ h ^ 2 * (K * t ^ 2)) (hS₁ : S₁ ≤ t ^ 2)
    (hT : T ≤ (1 - t) * E + t * b - (1 - t) * I +
      A₁ * (t⁻¹ * S₀ + h ^ 2 * (t + t⁻¹ * S₁))) :
    (h⁻¹) ^ 2 * (T - b) ≤ P + m + (a + a' + |P| + w + 1 + 2 * A₁) * η +
      (a + a' + |P| + w + 1 + 2 * A₁) * t * (1 + K) + δ := by
  have h2 : 0 < h ^ 2 := by positivity
  have hYF : y + F ≤ h ^ 2 * (P + O + a * η + δ / 3) := by
    calc _ = h ^ 2 * ((h⁻¹) ^ 2 * (y + F)) := by field_simp
      _ ≤ _ := by gcongr
  have hh4 : (|A₂| + |A₃|) * h ^ 3 ≤ h ^ 2 * (δ / 3) := by
    calc _ = h ^ 2 * ((|A₂| + |A₃|) * h) := by ring
      _ ≤ _ := by gcongr
  have hE' : E ≤ b + I + h ^ 2 * (P + m + (a + a') * η + t * K / 2 + 2 * (δ / 3)) := by
    have h4 : A₂ * h ^ 3 ≤ |A₂| * h ^ 3 := by gcongr; exact le_abs_self _
    have h5 : A₃ * h ^ 3 ≤ |A₃| * h ^ 3 := by gcongr; exact le_abs_self _
    have h6 := mul_le_mul_of_nonneg_left hVe h2.le
    have h7 := mul_le_mul_of_nonneg_left hJ h2.le
    linarith
  have h3 : t⁻¹ * S₀ + h ^ 2 * (t + t⁻¹ * S₁) ≤ h ^ 2 * (t * (K + 2)) := by
    calc _ ≤ t⁻¹ * (h ^ 2 * (K * t ^ 2)) + h ^ 2 * (t + t⁻¹ * t ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have hT' : T - b ≤ h ^ 2 * ((1 - t) * (P + m + (a + a') * η + t * K / 2 + 2 * (δ / 3)) +
      A₁ * (t * (K + 2))) := by
    have h4 := mul_le_mul_of_nonneg_left h3 hA₁
    have h5 := mul_le_mul_of_nonneg_left hE' (show 0 ≤ 1 - t by linarith)
    linarith
  have hfin : (h⁻¹) ^ 2 * (T - b) ≤
      (1 - t) * (P + m + (a + a') * η + t * K / 2 + 2 * (δ / 3)) + A₁ * (t * (K + 2)) := by
    calc _ ≤ (h⁻¹) ^ 2 * (h ^ 2 * ((1 - t) * (P + m + (a + a') * η + t * K / 2 + 2 * (δ / 3)) +
          A₁ * (t * (K + 2)))) := by gcongr
      _ = _ := by field_simp
  refine hfin.trans ?_
  have g1 : (1 - t) * (P + m) ≤ P + m + t * (|P| + w) := by
    have h5 := mul_le_mul_of_nonneg_left (add_le_add (neg_abs_le P) hm) ht.le
    linarith
  have g2 : (1 - t) * ((a + a') * η + t * K / 2 + 2 * (δ / 3)) ≤
      (a + a') * η + t * K / 2 + 2 * (δ / 3) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have g3 : 0 ≤ (|P| + w + 1 + 2 * A₁) * η := by positivity
  have g4 : 0 ≤ t * (a + a' + 1 / 2 * K + 1 + (a + a' + |P| + w) * K + A₁ * K) := by positivity
  linarith

/-- A20 for one potential `V`.  The constant `A₀` depends on `ρ`, `κ`, `t₀` only, and not on `η`,
`t`, `V`, `M`, `L`. -/
theorem upper_one (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (hD : ∀ V, SmoothPer (latt Λ) V → ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ∀ V, SmoothPer (latt Λ) V → ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ η, 0 < η → η ≤ 1 → ∀ t, 0 < t → t < 1 → ∀ M L : ℝ, 0 ≤ M → 0 ≤ L →
      ∀ V, SmoothPer (latt Λ) V →
        eLpNorm V 2 (volume.restrict (Geom.cell d (.periodic Λ))) ≤ ENNReal.ofReal M →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0 : ℝ),
        eLpNorm (resid (potential ρ) (kscale κ η) h V) 2
          (volume.restrict (Geom.cell d (.periodic Λ))) ≤ ENNReal.ofReal (L * t) →
        (h⁻¹) ^ 2 * (h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal -
            bulkR (Geom.cell d (.periodic Λ)) ρ) ≤
          expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ + mh (.periodic Λ) (potential ρ) h +
            A₀ * η + A₀ * t * (1 + M ^ 2 + (L + 1) ^ 2) + δ := by
  have hW := hρ.adm hd
  have hP := hW.toIsPotential
  have hWc := hP.smooth.continuous
  have hρc := hρ.smooth.continuous
  obtain ⟨A₁, c, hA₁, hc, Hcor⟩ := correction hd hρ
  obtain ⟨CJ, HJ⟩ := Dyn.functionalJS_sub_le hd hW hκ.mollifier
  set Q := Geom.cell d (.periodic Λ)
  set βP := expectedCoeff d * gradR Q ρ
  set nb := ∫ x in Q, levelDensity (potential ρ) x
  have hnb0 : 0 ≤ nb := integral_nonneg fun x => (Dyn.levelDensity_pos (by omega) hP x).le
  have hv0 := hκ.varK_nonneg
  have ha : 0 ≤ (varK κ / 2 + 2 * varK κ / t₀) * nb := by positivity
  set w := orbitWeight (.periodic Λ) (potential ρ)
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  refine ⟨(varK κ / 2 + 2 * varK κ / t₀) * nb + |CJ| + |βP| + w + 1 + 2 * A₁, by positivity,
    fun η hη hη1 t ht ht1 M L hM hL V hV hVM δ hδ => ?_⟩
  have hVc := hV.smooth.continuous
  obtain ⟨A₂, h₂, hh₂, Htf⟩ := tf_expansion hd hρ hV
  obtain ⟨A₃, Hfam⟩ := trial_family hd hρ hκ hB C ht₀ hτ hV (hD V hV) (hS V hV) hη ht hc hL
  have hq : 0 < δ / (3 * (|A₂| + |A₃| + 1)) := by positivity
  filter_upwards [Hfam, energy_plus hd hρ hκ hB C ht₀ hτ hV (hD V hV) (hS V hV) hη
    (show 0 < δ / 3 by positivity), Ioc_mem_nhdsGT hh₂, Ioc_mem_nhdsGT hq]
    with h hfam hen ⟨hh, hle₂⟩ ⟨_, hleq⟩ hres
  obtain ⟨g, r, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hfam hres
  have hcor := Hcor h hh t ht ht1 g r k1 k2 k3 k4 k5 k6 k7
  have htf := Htf h hh hle₂
  have hJ := HJ η hη hη1 h hh V (hV.isTrial (by omega) hW)
  have hmh := (Dyn.isGreatest_mh hd hW h).2 ⟨V, hV.isTrial (by omega) hW, rfl⟩
  have hmb := Dyn.mh_bounds hd hW h
  have h2 : 0 < h ^ 2 := by positivity
  -- names for all integrals
  set E := (∑' n, dirichlet (g n : Pos d → ℂ)).toReal
  set T := (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal
  set Y := ∫ x in Q, dens h C.m (fun x => potential ρ x + h * V x) C.χS
    (fun ε => ε * gOf (kscale κ η) ε) x
  set F := ∫ x in Q, eTF d (potential ρ x + h * V x)
  set X₀ := ∫ x in Q, (potential ρ x + h * V x) * ρ x
  set b := bulkR Q ρ
  set I := ∫ x in Q, potential ρ x * (h ^ d * r x - ρ x) with hI
  set e : Pos d → ℝ := fun x => h⁻¹ * (h ^ d * r x - ρ x) with he
  have hec : Continuous e :=
    continuous_const.mul ((continuous_const.mul k2.continuous).sub hρc)
  have hse (x : Pos d) : h ^ d * r x - ρ x = h * e x := by simp only [he]; field_simp
  set qV := quadTerm (.periodic Λ) (potential ρ) V
  set m := mh (.periodic Λ) (potential ρ) h
  set O := orbitTerm Λ (potential ρ) (kscale κ η) h V with hO
  set S₁ := ∫ x in Q, ‖h ^ d • fderiv ℝ r x - fderiv ℝ ρ x‖ ^ 2
  -- `∫ U h^d r = ∫ U ρ + ∫ W s + h² ∫ V e`
  have hX : ∫ x in Q, (potential ρ x + h * V x) * (h ^ d * r x) =
      X₀ + I + h ^ 2 * ∫ x in Q, V x * e x := by
    have i1 : IntegrableOn (fun x => (potential ρ x + h * V x) * ρ x) Q :=
      integrableOn_cell ((hWc.add (continuous_const.mul hVc)).mul hρc)
    have i2 : IntegrableOn (fun x => potential ρ x * (h ^ d * r x - ρ x)) Q :=
      integrableOn_cell (hWc.mul ((continuous_const.mul k2.continuous).sub hρc))
    have i3 : IntegrableOn (fun x => h ^ 2 * (V x * e x)) Q :=
      integrableOn_cell (continuous_const.mul (hVc.mul hec))
    have i4 : IntegrableOn (fun x => (potential ρ x + h * V x) * ρ x +
        potential ρ x * (h ^ d * r x - ρ x)) Q := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i4 i3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    linear_combination h * V x * hse x
  -- `∫ V e ≤ t (M² + (L+1)²)/2`
  have hV2 : ∫ x in Q, V x ^ 2 ≤ M ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_le hM hVM
  have hVe : ∫ x in Q, V x * e x ≤ t * (M ^ 2 + (L + 1) ^ 2) / 2 := by
    have i1 : IntegrableOn (fun x => V x ^ 2) Q := integrableOn_cell (hVc.pow 2)
    have i2 : IntegrableOn (fun x => e x ^ 2) Q := integrableOn_cell (hec.pow 2)
    calc ∫ x in Q, V x * e x ≤ ∫ x in Q, (t / 2 * V x ^ 2 + t⁻¹ / 2 * e x ^ 2) := by
          refine integral_mono (integrableOn_cell (hVc.mul hec))
            ((i1.const_mul _).add (i2.const_mul _)) fun x => ?_
          have h3 : 0 ≤ t⁻¹ / 2 * (t * V x - e x) ^ 2 := by positivity
          have h4 : t⁻¹ / 2 * (t * V x - e x) ^ 2 =
              t / 2 * V x ^ 2 + t⁻¹ / 2 * e x ^ 2 - V x * e x := by field_simp; ring
          linarith
      _ = t / 2 * (∫ x in Q, V x ^ 2) + t⁻¹ / 2 * ∫ x in Q, e x ^ 2 := by
          rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ t / 2 * M ^ 2 + t⁻¹ / 2 * ((L + 1) * t) ^ 2 := by gcongr
      _ = _ := by field_simp
  -- `∫ s² ≤ h² ((L+1) t)²`
  have hs2 : ∫ x in Q, (h ^ d * r x - ρ x) ^ 2 ≤ h ^ 2 * ((L + 1) * t) ^ 2 := by
    calc _ = h ^ 2 * ∫ x in Q, e x ^ 2 := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x => by simp only [hse]; ring)
      _ ≤ _ := by gcongr
  set K := M ^ 2 + (L + 1) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  -- the functional
  have hJ2 : O - qV / 2 ≤ m + |CJ| * η := by
    have e1 : functionalJS (.periodic Λ) (potential ρ) (kscale κ η) h V = O - qV / 2 := by
      rw [functionalJS, hO, orbitTerm]; ring
    rw [← e1]
    have h3 := (abs_le.1 hJ).2
    have h4 : CJ * η ≤ |CJ| * η := by gcongr; exact le_abs_self _
    linarith
  have hη2 : (η ^ 2 * varK κ / 2 + 2 * varK κ * η / t₀) * nb ≤
      (varK κ / 2 + 2 * varK κ / t₀) * nb * η := by
    have h3 : η ^ 2 ≤ η := by nlinarith
    calc _ ≤ (η * varK κ / 2 + 2 * varK κ * η / t₀) * nb := by gcongr
      _ = _ := by ring
  have hh3 : (|A₂| + |A₃|) * h ≤ δ / 3 := by
    calc (|A₂| + |A₃|) * h ≤ (|A₂| + |A₃| + 1) * (δ / (3 * (|A₂| + |A₃| + 1))) :=
          mul_le_mul (by linarith) hleq hh.le (by positivity)
      _ = δ / 3 := by field_simp
  have hs3 : ∫ x in Q, (h ^ d * r x - ρ x) ^ 2 ≤ h ^ 2 * (K * t ^ 2) := by
    refine hs2.trans ?_
    rw [mul_pow, hK]
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg M)
  have hK1 : (1 : ℝ) + M ^ 2 + (L + 1) ^ 2 = 1 + K := by rw [hK]; ring
  rw [hX] at k10
  rw [hK1]
  exact upper_arith hh ht ht1 hη.le hδ.le hA₁ ha (abs_nonneg CJ) hK0 hw0 (by linarith [hmb.1]) hh3
    (hen.trans (by linarith)) (abs_le.1 htf).2 hJ2 hVe k10 hs3 k9 hcor

/-- A01–A03, A05–A10, A13–A16, A18–A20.  The upper bound. -/
theorem upper (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (hD : ∀ V, SmoothPer (latt Λ) V → ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ∀ V, SmoothPer (latt Λ) V → ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (h⁻¹) ^ 2 * (h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal -
          bulkR (Geom.cell d (.periodic Λ)) ρ) ≤
        expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ +
          mh (.periodic Λ) (potential ρ) h + δ := by
  obtain ⟨A₀, hA₀, H⟩ := upper_one hd hρ hκ hB C ht₀ hτ hD hS
  obtain ⟨M, HM⟩ := net_upper hd (hρ.adm hd) hκ
  -- first `η`
  set η := min 1 (δ / (3 * (A₀ + 1)))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : A₀ * η ≤ δ / 3 := by
    calc A₀ * η ≤ (A₀ + 1) * (δ / (3 * (A₀ + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = δ / 3 := by field_simp
  obtain ⟨L, HL⟩ := HM η hη0 (min_le_left _ _)
  -- then the weight `t` of the correction, which is also the distance in the net
  set K : ℝ := 1 + (M : ℝ) ^ 2 + ((L : ℝ) + 1) ^ 2
  have hK0 : 0 < K := by positivity
  set t := min (1 / 2) (δ / (3 * ((A₀ + 1) * K)))
  have ht0 : 0 < t := lt_min one_half_pos (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt one_half_lt_one
  have ht2 : A₀ * t * K ≤ δ / 3 := by
    calc A₀ * t * K ≤ (A₀ + 1) * (δ / (3 * ((A₀ + 1) * K))) * K := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = δ / 3 := by field_simp
  obtain ⟨s, hs, hnet⟩ := HL t.toNNReal (Real.toNNReal_pos.2 ht0)
    (Real.toNNReal_le_one.2 ht1.le)
  -- then `h`
  have hall : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ V ∈ s,
      eLpNorm (resid (potential ρ) (kscale κ η) h V) 2
          (volume.restrict (Geom.cell d (.periodic Λ))) ≤ ENNReal.ofReal (L * t) →
        (h⁻¹) ^ 2 * (h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal -
            bulkR (Geom.cell d (.periodic Λ)) ρ) ≤
          expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ + mh (.periodic Λ) (potential ρ) h +
            A₀ * η + A₀ * t * (1 + (M : ℝ) ^ 2 + ((L : ℝ) + 1) ^ 2) + δ / 3 :=
    (Filter.eventually_all_finset s).2 fun V hV =>
      H η hη0 (min_le_left _ _) t ht0 ht1 M L M.2 L.2 V (hs V hV).1
        ((hs V hV).2.trans_eq (ENNReal.ofReal_coe_nnreal).symm) (δ / 3) (by positivity)
  filter_upwards [hall, self_mem_nhdsWithin] with h h1 hh
  obtain ⟨V, hV, -, hres⟩ := hnet h hh
  have h2 := h1 V hV (hres.trans_eq (by
    rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal]))
  linarith

end Asm

end NextOrder
