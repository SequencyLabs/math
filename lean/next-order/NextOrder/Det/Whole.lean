module

public import NextOrder.Det.Basic
public import NextOrder.Det.Energy
public import NextOrder.Det.Periodic.Corollaries

/-!
# Determinants in the whole space

`detWholeTargets : DetWholeTargets`:

* `harrimanEnergy`, `finiteDet`: `T_S(ρ)` is finite if `√ρ ∈ H¹` and `∫ ρ` is an integer;
* `scalingDet`: `T_S(ρ_N) = N T_{S,h}(ρ)` with `h = N^{-1/d}`, by a dilation of the orbitals;
* `expansionDetForms`: the expansions in terms of `h` and of `N` are equivalent;
  `expansionDet_whole_iff`: what has to be proved for them to be true;
* `determinantsFailMeans`, `wholeNecessaryDet`, `wholeDetFails`: what follows from `T ≤ T_S`.

An upper bound of `T_S(ρ_N)` that is good enough for the second term is not proved in this file.
For the densities of the class `OneTheorem.ClassD` it is `OneTheorem.mainUpperBound`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos OneBody dirichlet IsH1Density dilateLp)
open scoped ENNReal

namespace NextOrder

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ}

/-! ## Scaling -/

/-- The dilation of a determinant: the orbitals `s^{d/2} u_i(s ·)` have the density `s^d ρ(s ·)`. -/
theorem IsDeterminant.dilate {n : ℕ} {u : Fin n → OneBody d 1} (hu : IsDeterminant u ρ) {s : ℝ}
    (hs : 0 < s) :
    IsDeterminant (fun i => dilateLp s hs (u i)) fun x => s ^ d * ρ (s • x) := by
  refine ⟨hu.1.comp_linearIsometry (dilateLp s hs), ?_⟩
  filter_upwards [ae_all_iff.2 fun i => Kinetic.coeFn_dilateLp hs (u i),
    Kinetic.ae_comp_dilation hu.2 hs] with x h1 h2
  rw [← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

theorem kineticDetE_dilation_le (ρ : Pos d → ℝ) {s : ℝ} (hs : 0 < s) :
    kineticDetE .whole (fun x => s ^ d * ρ (s • x)) ≤
      ENNReal.ofReal (s ^ 2) * kineticDetE .whole ρ := by
  have h0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  conv_rhs => rw [kineticDetE]
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun n => le_iInf₂ fun u hu => ?_
  refine (iInf_le_of_le n (iInf₂_le (fun i => dilateLp s hs (u i)) (hu.dilate hs))).trans_eq ?_
  simp_rw [Kinetic.dirichlet_dilateLp]
  rw [Finset.mul_sum]

/-- **Dilations.**  `T_S` of `s^d ρ(s ·)` is `s² T_S(ρ)`, as for `T`.  For every function `ρ`. -/
theorem kineticDetE_dilation (ρ : Pos d → ℝ) {s : ℝ} (hs : 0 < s) :
    kineticDetE .whole (fun x => s ^ d * ρ (s • x)) =
      ENNReal.ofReal (s ^ 2) * kineticDetE .whole ρ := by
  refine le_antisymm (kineticDetE_dilation_le ρ hs) ?_
  have h := kineticDetE_dilation_le (fun x => s ^ d * ρ (s • x)) (inv_pos.2 hs)
  have h1 : (fun x : Pos d => s⁻¹ ^ d * (s ^ d * ρ (s • s⁻¹ • x))) = ρ := by
    funext x
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hs.ne', one_pow, one_mul]
  rw [h1] at h
  calc ENNReal.ofReal (s ^ 2) * kineticDetE .whole ρ
      ≤ ENNReal.ofReal (s ^ 2) *
          (ENNReal.ofReal (s⁻¹ ^ 2) * kineticDetE .whole fun x => s ^ d * ρ (s • x)) := by gcongr
    _ = kineticDetE .whole fun x => s ^ d * ρ (s • x) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hs.ne',
        one_pow, ENNReal.ofReal_one, one_mul]

/-- `N ρ` is the dilation of `ρ_N` by `N^{1/d}`. -/
theorem mult_eq_dilation (hd : 1 ≤ d) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    mult N ρ = fun x => (N ^ (1 / d : ℝ)) ^ d * slow ρ N (N ^ (1 / d : ℝ) • x) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  funext x
  have h1 : N ^ (-(1 / d) : ℝ) * N ^ (1 / d : ℝ) = 1 := by rw [← Real.rpow_add hN]; simp
  have h2 : (N ^ (1 / d : ℝ)) ^ d = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div, inv_mul_cancel₀ hd0, Real.rpow_one]
  rw [mult, slow, smul_smul, h1, one_smul, h2]

/-- `T_S(Nρ) = N^{2/d} T_S(ρ_N)`, in `[0,∞]`, for every function `ρ`. -/
theorem kineticDetE_mult (hd : 1 ≤ d) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    kineticDetE .whole (mult N ρ) =
      ENNReal.ofReal ((N ^ (1 / d : ℝ)) ^ 2) * kineticDetE .whole (slow ρ N) := by
  rw [mult_eq_dilation hd ρ hN]
  exact kineticDetE_dilation _ (Real.rpow_pos_of_pos hN _)

/-- The powers of `N` in the scaling relations, with `k = N^{-1/d}`. -/
theorem scaling_powers (hd : 1 ≤ d) {N : ℝ} (hN : 0 < N) :
    ((N ^ (-(1 / d) : ℝ)) ^ d)⁻¹ = N ∧ N ^ (-(1 / d) : ℝ) * N ^ (1 / d : ℝ) = 1 ∧
      N ^ (1 - 2 / d : ℝ) = N * (N ^ (-(1 / d) : ℝ)) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  refine ⟨?_, by rw [← Real.rpow_add hN]; simp, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, neg_mul, one_div, inv_mul_cancel₀ hd0,
      Real.rpow_neg_one, inv_inv]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1; push_cast; ring

/-- The three energies of `ρ_N` in the whole space, for every function `ρ`. -/
theorem scaling_whole (hd : 1 ≤ d) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    energyTDet .whole (slow ρ N) = N * semiTDet .whole (N ^ (-(1 / d) : ℝ)) ρ ∧
      energyB .whole (slow ρ N) = N * energyB .whole ρ ∧
      energyP .whole (slow ρ N) = N ^ (1 - 2 / d : ℝ) * energyP .whole ρ := by
  obtain ⟨p1, p2, p3⟩ := scaling_powers hd hN
  set k : ℝ := N ^ (-(1 / d) : ℝ)
  set s : ℝ := N ^ (1 / d : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hN _
  have hk0 : 0 < k := Real.rpow_pos_of_pos hN _
  have conv : ∀ {a b : ℝ≥0∞}, a = ENNReal.ofReal (s ^ 2) * b → b.toReal = k ^ 2 * a.toReal :=
    fun h => by
      rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc, ← mul_pow, p2,
        one_pow, one_mul]
  have hkd : k ^ d = N⁻¹ := by rw [← p1, inv_inv]
  have hs2 : k ^ 2 * N ^ (1 + 2 / d : ℝ) = N := by
    have : N ^ (1 + 2 / d : ℝ) = N * s ^ 2 := by
      rw [Real.rpow_add hN, Real.rpow_one, hs, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      congr 2; push_cast; ring
    rw [this, mul_left_comm, ← mul_pow, p2, one_pow, mul_one]
  obtain ⟨b1, b2⟩ := Loc.energies_mult .whole ρ hN
  refine ⟨?_, ?_, ?_⟩
  · rw [semiTDet, p1, pow_add, hkd, energyTDet, conv (kineticDetE_mult hd ρ hN), energyTDet]
    field_simp
  · have h1 : bulkE .whole (mult N ρ) = ENNReal.ofReal (s ^ 2) * bulkE .whole (slow ρ N) := by
      rw [mult_eq_dilation hd ρ hN]; exact Kinetic.bulk_dilation hd 1 _ hs0
    rw [energyB, conv h1]
    change k ^ 2 * energyB .whole (mult N ρ) = _
    rw [b1, ← mul_assoc, hs2]
  · have h1 : gradE .whole (mult N ρ) = ENNReal.ofReal (s ^ 2) * gradE .whole (slow ρ N) := by
      rw [mult_eq_dilation hd ρ hN]; exact Kinetic.gradCost_dilation _ hs0
    rw [energyP, conv h1]
    change k ^ 2 * energyP .whole (mult N ρ) = _
    rw [b2, p3]; ring

/-- The three energies of `ρ_N` for determinants, in both settings. -/
theorem scaling_det (hd : 2 ≤ d) (hρ : g = .whole ∨ InClass g ρ) {N : ℝ} (hN : 0 < N) :
    energyTDet (slowGeom d g N) (slow ρ N) = N * semiTDet g (N ^ (-(1 / d) : ℝ)) ρ ∧
      energyB (slowGeom d g N) (slow ρ N) = N * energyB g ρ ∧
      energyP (slowGeom d g N) (slow ρ N) = N ^ (1 - 2 / d : ℝ) * energyP g ρ := by
  cases g with
  | whole => exact scaling_whole (by omega) ρ hN
  | periodic Λ =>
    have hc := hρ.resolve_left fun h => by cases h
    obtain ⟨h1, h2, h3, -⟩ := scalingRelations d hd _ ρ (.inr hc) N hN
    refine ⟨?_, h2, h3⟩
    rw [energyTDet_slow (by omega) hc.geom.1 ρ hN, semiTDet_periodic (by omega) hc.geom.1, h1]

/-- **Scaling for determinants.** -/
theorem scalingDet : ScalingDet := fun _ hd _ _ hρ _ hN => (scaling_det hd hρ hN).1

/-! ## The limits `h ↓ 0` and `N → ∞` -/

/-- `∫ N ρ` is an integer if and only if `∫ ρ_N` is one, for every function `ρ`. -/
theorem integerMass_mult_iff (hd : 1 ≤ d) (g : Geom) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    g.IntegerMass (mult N ρ) ↔ (slowGeom d g N).IntegerMass (slow ρ N) := by
  cases g with
  | periodic Λ => exact Iff.rfl
  | whole =>
    have hs := Real.rpow_pos_of_pos hN (1 / d : ℝ)
    have e : ∫⁻ x, ENNReal.ofReal (mult N ρ x) = ∫⁻ x, ENNReal.ofReal (slow ρ N x) := by
      have hsd : 0 < (N ^ (1 / d : ℝ)) ^ d := by positivity
      rw [mult_eq_dilation hd ρ hN]
      simp_rw [ENNReal.ofReal_mul hsd.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Kinetic.lintegral_comp_dilation (fun x => ENNReal.ofReal (slow ρ N x)) hs, ← mul_assoc,
        ← ENNReal.ofReal_mul hsd.le, mul_inv_cancel₀ hsd.ne', ENNReal.ofReal_one, one_mul]
    exact exists_congr fun n => by rw [e]

/-- `h ↓ 0` for determinants is `N → ∞` for determinants, with `h = N^{-1/d}`. -/
theorem detNhdsZero_eq_map (hd : 1 ≤ d) (g : Geom) (ρ : Pos d → ℝ) :
    detNhdsZero g ρ = map (fun N : ℝ => N ^ (-(1 / d) : ℝ)) (detAtTop g ρ) := by
  have a1 : Tendsto (fun N : ℝ => N ^ (-(1 / d) : ℝ)) (detAtTop g ρ) (detNhdsZero g ρ) := by
    have h : (0 : ℝ) < 1 / d := by positivity
    refine tendsto_inf.2 ⟨(tendsto_nhdsWithin_iff.2 ⟨tendsto_rpow_neg_atTop h, ?_⟩).mono_left
      inf_le_left, tendsto_principal.2 ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with N hN using Real.rpow_pos_of_pos hN _
    · rw [detAtTop, eventually_inf_principal]
      filter_upwards [eventually_gt_atTop 0] with N hN h1
      rw [(scaling_powers hd hN).1]
      exact (integerMass_mult_iff hd g ρ hN).2 h1
  have a2 : Tendsto (fun h : ℝ => (h ^ d)⁻¹) (detNhdsZero g ρ) (detAtTop g ρ) := by
    refine tendsto_inf.2 ⟨(tendsto_inv_pow hd).mono_left inf_le_left, tendsto_principal.2 ?_⟩
    rw [detNhdsZero, eventually_inf_principal]
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) h1
    exact (integerMass_mult_iff hd g ρ (by positivity)).1 h1
  refine le_antisymm ?_ a1
  have e : (fun N : ℝ => N ^ (-(1 / d) : ℝ)) ∘ (fun h : ℝ => (h ^ d)⁻¹) =ᶠ[detNhdsZero g ρ] id := by
    refine Eventually.filter_mono inf_le_left ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) using rpow_inv_pow hd hh
  calc detNhdsZero g ρ = map (fun N : ℝ => N ^ (-(1 / d) : ℝ))
        (map (fun h : ℝ => (h ^ d)⁻¹) (detNhdsZero g ρ)) := by
        rw [map_map, map_congr e, map_id]
    _ ≤ _ := map_mono a2

theorem detAtTop_le (g : Geom) (ρ : Pos d → ℝ) : detAtTop g ρ ≤ atTop := inf_le_left

theorem detNhdsZero_le (g : Geom) (ρ : Pos d → ℝ) : detNhdsZero g ρ ≤ 𝓝[>] 0 := inf_le_left

/-- For the densities of the paper on `ℝ^d` the limit `h ↓ 0` for determinants is the one along
`h = (n/∫ρ)^{-1/d}`, `n = 1, 2, 3, …`. -/
theorem detNhdsZero_whole (hd : 1 ≤ d) (hρ : InClass .whole ρ) : detNhdsZero .whole ρ =
    map (fun n : ℕ => ((n : ℝ) / ∫ x, ρ x) ^ (-(1 / d) : ℝ)) atTop := by
  rw [detNhdsZero_eq_map hd, (particleNumbers d hd ρ hρ).1, map_map]
  rfl

theorem InClass.mass_pos (hρ : InClass .whole ρ) : 0 < ∫ x, ρ x := by
  simpa [Geom.cell] using hρ.integral_pos.2

/-! ## The energies are finite -/

/-- **`T_S` is finite** for all numbers of particles. -/
theorem finiteDet : FiniteDet := fun d hd ρ => by
  refine ⟨kineticDetE_ne_top_iff hd, fun hρ => ⟨fun N hN h => ?_, fun h hh h1 => ?_, ?_, ?_⟩⟩
  · exact (kineticDetE_ne_top_iff hd).2 ⟨(hρ.slow hd hN).isH1Density, h⟩
  · exact (kineticDetE_ne_top_iff hd).2 ⟨(hρ.mult (by positivity)).isH1Density, h1⟩
  · rw [(particleNumbers d hd ρ hρ).1]; infer_instance
  · rw [detNhdsZero_whole hd hρ]; infer_instance

/-- `T(ρ_N) ≤ T_S(ρ_N) < ∞` for the `N` of the limit, as real numbers. -/
theorem energyT_le_energyTDet (hd : 1 ≤ d) (hρ : InClass .whole ρ) :
    ∀ᶠ N : ℝ in detAtTop .whole ρ, 0 < N ∧ kineticDetE .whole (slow ρ N) ≠ ⊤ ∧
      energyT .whole (slow ρ N) ≤ energyTDet .whole (slow ρ N) := by
  rw [detAtTop, eventually_inf_principal]
  filter_upwards [eventually_gt_atTop 0] with N hN h
  have h1 := ((finiteDet d hd ρ).2 hρ).1 N hN h
  exact ⟨hN, h1, ENNReal.toReal_mono h1 (mixedLeDet d .whole _)⟩

/-- `T_h(ρ) ≤ T_{S,h}(ρ)` for the `h` of the limit. -/
theorem semiT_le_semiTDet (hd : 1 ≤ d) (hρ : InClass .whole ρ) :
    ∀ᶠ h : ℝ in detNhdsZero .whole ρ, 0 < h ∧ semiT .whole h ρ ≤ semiTDet .whole h ρ := by
  rw [detNhdsZero, eventually_inf_principal]
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) h1
  exact ⟨hh, mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (((finiteDet d hd ρ).2 hρ).2.1 h hh h1) (mixedLeDet d .whole _))
    (by positivity)⟩

/-! ## The two forms of the expansion -/

/-- A positive factor on both sides of `o`. -/
theorem isLittleO_mul_pos_iff {l : Filter ℝ} {m u v : ℝ → ℝ} (hm : ∀ᶠ N in l, 0 < m N) :
    (fun N => m N * u N) =o[l] (fun N => m N * v N) ↔ u =o[l] v := by
  simp only [isLittleO_iff]
  refine forall₂_congr fun c _ => ⟨fun h => ?_, fun h => ?_⟩ <;>
    filter_upwards [h, hm] with N h1 h2
  · rw [norm_mul, norm_mul, mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 h2.ne')
  · rw [norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- **The expansions for determinants in terms of `h` and of `N` are equivalent.** -/
theorem expansionDetForms : ExpansionDetForms := fun d hd g ρ hρ => by
  have h0 : ∀ᶠ N : ℝ in detAtTop g ρ, 0 < N := (eventually_gt_atTop 0).filter_mono inf_le_left
  rw [ExpansionDet, ExpansionDetInN, detNhdsZero_eq_map (by omega), isLittleO_map,
    ← isLittleO_mul_pos_iff h0]
  refine isLittleO_congr (h0.mono fun N hN => ?_) (h0.mono fun N hN => ?_)
  · obtain ⟨h1, h2, -⟩ := scaling_det hd hρ hN
    simp only [Function.comp_apply]
    rw [h1, h2, (scaling_powers (by omega) hN).2.2]
    ring
  · simp only [Function.comp_apply]
    rw [(scaling_powers (by omega) hN).2.2]

/-- **What is needed for the second term in the whole space.**  The expansion is true for
determinants if and only if `T_{S,h}(ρ) ≤ T_h(ρ) + ε h²` for every `ε > 0` and small `h`, because it
is true for `T` (`expansion`) and because `T ≤ T_S`.  The upper bound is proved in
`NextOrder/OneTheorem/` for the densities of the class `OneTheorem.ClassD`
(`OneTheorem.mainUpperBound`). -/
theorem expansionDet_whole_iff (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    ExpansionDet .whole ρ ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in detNhdsZero .whole ρ,
      semiTDet .whole h ρ ≤ semiT .whole h ρ + ε * h ^ 2 := by
  have h1 := (expansion d hd .whole ρ hρ).2.2.1.mono (detNhdsZero_le .whole ρ)
  have h2 := semiT_le_semiTDet (by omega) hρ
  have e : ExpansionDet .whole ρ ↔ (fun h : ℝ => semiTDet .whole h ρ - semiT .whole h ρ)
      =o[detNhdsZero .whole ρ] fun h : ℝ => h ^ 2 := by
    refine ⟨fun h => (IsLittleO.sub h h1).congr (fun h => ?_) fun _ => rfl,
      fun h => (h.add h1).congr (fun h => ?_) fun _ => rfl⟩ <;> ring
  rw [e, isLittleO_iff]
  refine forall₂_congr fun ε _ => eventually_congr (h2.mono fun h h3 => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 h3.2), Real.norm_of_nonneg (by positivity),
    sub_le_iff_le_add']

/-! ## The expected term -/

theorem expectedCoeff_nonneg (hd : 2 ≤ d) : 0 ≤ expectedCoeff d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_nonneg (by linarith) (by positivity)

/-- `P(ρ_N) > 0` for the `N` of the limit. -/
theorem eventually_energyP_pos (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    ∀ᶠ N : ℝ in detAtTop .whole ρ, 0 < N ∧ 0 < energyP .whole (slow ρ N) := by
  refine Eventually.filter_mono (detAtTop_le _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hs := hρ.slow (by omega) hN
  exact ⟨hN, energyP_pos hs (InClass.exists_ne (by omega) hs)⟩

/-- The expected term is right for determinants if and only if the quotient tends to `β_d`. -/
theorem expectedTermDet_iff_ratio (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    ExpectedTermDet .whole ρ ↔
      Tendsto (ratioDet .whole ρ) (detAtTop .whole ρ) (𝓝 (expectedCoeff d)) := by
  have h0 : ∀ᶠ N : ℝ in detAtTop .whole ρ, 0 < energyP (slowGeom d .whole N) (slow ρ N) :=
    (eventually_energyP_pos hd hρ).mono fun N h => h.2
  rw [ExpectedTermDet, isLittleO_iff_tendsto' (h0.mono fun N h h' => absurd h' h.ne')]
  refine Iff.trans (tendsto_congr' (h0.mono fun N h => ?_)) tendsto_sub_nhds_zero_iff
  rw [ratioDet]; field_simp

/-- The quotient for `T` is at most the one for `T_S`. -/
theorem ratio_le_ratioDet (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    ∀ᶠ N : ℝ in detAtTop .whole ρ, ratio .whole ρ N ≤ ratioDet .whole ρ N := by
  filter_upwards [energyT_le_energyTDet (by omega) hρ, eventually_energyP_pos hd hρ]
    with N h1 h2
  exact div_le_div_of_nonneg_right (sub_le_sub_right h1.2.2 _) h2.2.le

/-- **`limsup` for `T` is at most `limsup` for `T_S`.** -/
theorem limsupRatio_le_limsupRatioDet (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    limsupRatio .whole ρ ≤ limsupRatioDet .whole ρ := by
  have h1 := ratio_le_ratioDet hd hρ
  rw [limsupRatioDet]
  rw [(particleNumbers d (by omega) ρ hρ).1, eventually_map] at *
  rw [← integer_limsup hd hρ hρ.mass_pos]
  exact limsup_le_limsup (h1.mono fun n hn => EReal.coe_le_coe hn)

/-- `DeterminantsFail` says that `limsup_N (T_S(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`. -/
theorem determinantsFail_iff_limsup (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    DeterminantsFail ρ ↔ ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet .whole ρ := by
  have hT := (energyT_le_energyTDet (by omega) hρ).and (eventually_energyP_pos hd hρ)
  rw [limsupRatioDet]
  rw [(particleNumbers d (by omega) ρ hρ).1] at *
  rw [eventually_map] at hT
  constructor
  · rintro ⟨c, hc, h⟩
    refine lt_of_lt_of_le (EReal.coe_lt_coe hc)
      (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
    refine frequently_map.2 ((h.and_eventually hT).mono fun n hn => EReal.coe_le_coe ?_)
    obtain ⟨h1, ⟨h6, h2, -⟩, -, h3⟩ := hn
    have h4 : ENNReal.ofReal (energyB .whole (slow ρ (n / ∫ x, ρ x)) +
        c * energyP .whole (slow ρ (n / ∫ x, ρ x))) ≤
          kineticDetE .whole (slow ρ (n / ∫ x, ρ x)) := by
      refine le_iInf fun m => le_iInf₂ fun v hv => ?_
      -- every determinant with this density has `n` orbitals
      have hM := hρ.mass_pos
      have h5 : ∫⁻ x, ENNReal.ofReal (slow ρ (n / ∫ x, ρ x) x) = n := by
        rw [lintegral_slow (by omega) hρ.isH1Density.integrable (fun x => (hρ.pos x).le) h6,
          div_mul_cancel₀ _ hM.ne', ENNReal.ofReal_natCast]
      obtain rfl : m = n := by exact_mod_cast hv.mass.2.2.symm.trans h5
      exact (h1 v hv).le
    have h5 := (ENNReal.ofReal_le_iff_le_toReal h2).1 h4
    refine (le_div_iff₀ h3).2 ?_
    change _ ≤ energyTDet .whole (slow ρ (n / ∫ x, ρ x)) - energyB .whole (slow ρ (n / ∫ x, ρ x))
    change _ ≤ energyTDet .whole (slow ρ (n / ∫ x, ρ x)) at h5
    linarith
  · intro h
    obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.1 h
    have hc1 : expectedCoeff d < c := EReal.coe_lt_coe_iff.1 hc
    refine ⟨c, hc1, ?_⟩
    have h1 := frequently_map.1 (frequently_lt_of_lt_limsup (by isBoundedDefault) hc')
    refine (h1.and_eventually hT).mono fun n hn u hu => ?_
    obtain ⟨h2, ⟨-, h3, -⟩, -, h4⟩ := hn
    have h5 := (lt_div_iff₀ h4).1 (EReal.coe_lt_coe_iff.1 h2)
    change _ < energyTDet .whole (slow ρ (n / ∫ x, ρ x)) - energyB .whole (slow ρ (n / ∫ x, ρ x))
      at h5
    have h6 : 0 ≤ energyB .whole (slow ρ (n / ∫ x, ρ x)) := ENNReal.toReal_nonneg
    have h7 := mul_nonneg ((expectedCoeff_nonneg hd).trans hc1.le) h4.le
    refine ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) h3).2 ?_).trans_le
      (iInf_le_of_le n (iInf₂_le u hu))
    change _ < energyTDet .whole (slow ρ (n / ∫ x, ρ x))
    linarith

/-- If the expected term is right for determinants, then the limit superior for `T_S` is `β_d`. -/
theorem ExpectedTermDet.limsup_eq (hd : 2 ≤ d) (hρ : InClass .whole ρ)
    (h : ExpectedTermDet .whole ρ) :
    limsupRatioDet .whole ρ = ((expectedCoeff d : ℝ) : EReal) := by
  have := ((finiteDet d (by omega) ρ).2 hρ).2.2.1
  exact ((continuous_coe_real_ereal.tendsto _).comp
    ((expectedTermDet_iff_ratio hd hρ).1 h)).limsup_eq

/-- **What `DeterminantsFail` means.** -/
theorem determinantsFailMeans : DeterminantsFailMeans := fun d hd ρ hρ => by
  have h1 := determinantsFail_iff_limsup hd hρ
  have h2 : DeterminantsFail ρ → ¬ ExpectedTermDet .whole ρ := fun h h' =>
    (h1.1 h).ne' (h'.limsup_eq hd hρ)
  refine ⟨h1, h2, fun hg => ⟨h2, fun h => ?_⟩⟩
  by_contra hf
  -- then the limit superior is at most `β_d`, so `T` has the expected term
  have h3 : limsupRatioDet .whole ρ ≤ ((expectedCoeff d : ℝ) : EReal) :=
    not_lt.1 fun h' => hf (h1.2 h')
  obtain ⟨c1, c2, -⟩ := criterion d hd .whole ρ hρ
  have h4 := c1 (c2 hg ((limsupRatio_le_limsupRatioDet hd hρ).trans h3))
  have h5 := ((expectedTerm_iff_ratio hd (.inr hρ)
    (energyP_pos hρ (hρ.exists_ne (by omega)))).1 h4).mono_left (detAtTop_le .whole ρ)
  refine h ((expectedTermDet_iff_ratio hd hρ).2 (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩))
  · filter_upwards [ratio_le_ratioDet hd hρ, h5.eventually (lt_mem_nhds ha)] with N a1 a2
      using a2.trans_le a1
  · exact (eventually_lt_of_limsup_lt (h3.trans_lt (EReal.coe_lt_coe ha))
      (by isBoundedDefault)).mono fun N hN => EReal.coe_lt_coe_iff.1 hN

/-- **What follows from `T ≤ T_S`.** -/
theorem wholeNecessaryDet : WholeNecessaryDet := fun d hd ρ hρ => by
  have h1 := limsupRatio_le_limsupRatioDet hd hρ
  refine ⟨h1, fun hg h => ?_⟩
  obtain ⟨c1, c2, -⟩ := criterion d hd .whole ρ hρ
  have h2 := c2 hg (h1.trans (h.limsup_eq hd hρ).le)
  exact ⟨c1 h2, h2⟩

/-- **Theorem 1.1 for determinants**, in terms of `T_S`. -/
theorem wholeDetFails : WholeDetFails := fun d hd => by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have key {ρ : Pos d → ℝ} (hρ : InClass .whole ρ)
      (h : ((expectedCoeff d : ℝ) : EReal) < limsupRatio .whole ρ) :
      ¬ ExpectedTermDet .whole ρ ∧
        ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet .whole ρ := by
    have h3 := h.trans_le (limsupRatio_le_limsupRatioDet hd hρ)
    exact ⟨fun h' => h3.ne' (h'.limsup_eq hd hρ), h3⟩
  have hp : InClass .whole (powerDensity d d) := inClass_power hd (by linarith)
  refine ⟨⟨hp, key hp (expectedTermFails d hd).1.2⟩, ?_⟩
  obtain ⟨R, hR, h⟩ := (gaussianCounterexample d hd).1
  have hc := inClass_cutFishEye hd hR
  exact ⟨_, hc, (cutDensityDecay d hd R hR).2.2.2, key hc (by
    rw [Loc.limsupRatio_whole_eq (by omega)]
    exact h R le_rfl)⟩

/-- **What is proved on determinants in the whole space.** -/
theorem detWholeTargets : DetWholeTargets :=
  ⟨harrimanEnergy, finiteDet, scalingDet, expansionDetForms, determinantsFailMeans,
    wholeNecessaryDet, wholeDetFails⟩

end NextOrder
