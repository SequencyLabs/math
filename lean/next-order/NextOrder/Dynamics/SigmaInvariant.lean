module

public import NextOrder.Dynamics.Shells

/-!
# `σ` is invariant under the flow

Over all positions in `ℝ^d` this follows from the description of `σ` by thin energy shells, because
the flow preserves Lebesgue measure and the energy.  Per cell of a lattice it holds for periodic
functions (`lintegral_flow_liouville`): sum over the translates of the cell.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

theorem continuous_flow (hW : IsPotential W) (t : ℝ) : Continuous (flow W t) :=
  hW.isGlobalFlow.cont.comp (by fun_prop : Continuous fun z : Phase d => (t, z))

theorem flow_neg_flow (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    flow W (-t) (flow W t z) = z := by
  rw [← hW.isGlobalFlow.add]; simp [hW.isGlobalFlow.zero]

theorem flow_flow_neg (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    flow W t (flow W (-t) z) = z := by
  rw [← hW.isGlobalFlow.add]; simp [hW.isGlobalFlow.zero]

/-- The flow at the time `t` as a homeomorphism of phase space. -/
noncomputable def flowHomeo (hW : IsPotential W) (t : ℝ) : Phase d ≃ₜ Phase d where
  toFun := flow W t
  invFun := flow W (-t)
  left_inv := flow_neg_flow hW t
  right_inv := flow_flow_neg hW t
  continuous_toFun := continuous_flow hW t
  continuous_invFun := continuous_flow hW (-t)

/-- `∫ F∘Φ^t dσ = ∫ F dσ` for continuous `F` with compact support. -/
theorem integral_flow_liouvilleOn (hd : 0 < d) (hW : IsPotential W) (t : ℝ) {F : Phase d → ℝ}
    (hF : Continuous F) (hc : HasCompactSupport F) :
    ∫ z, F (flow W t z) ∂liouvilleOn W univ = ∫ z, F z ∂liouvilleOn W univ := by
  have h1 := tendsto_shell_integral hd hW.continuous hW.pos hF hc
  have h2 := tendsto_shell_integral hd hW.continuous hW.pos (hF.comp (continuous_flow hW t))
    (hc.comp_homeomorph (flowHomeo hW t))
  refine tendsto_nhds_unique h2 (h1.congr fun ε => ?_)
  congr 1
  set S : Set (Phase d) := {z | |‖z.2‖ ^ 2 - W z.1| < ε} with hS
  have hSm : MeasurableSet S := by
    have := hW.continuous
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h3 : flow W t ⁻¹' S = S := by
    ext z
    have := ham_flow hW t z
    simp only [ham] at this
    simp only [hS, mem_preimage, mem_ofPred_eq, this]
  have h4 := (measurePreserving_flow hW t).setIntegral_preimage_emb
    (flowHomeo hW t).measurableEmbedding F S
  rw [h3] at h4
  exact h4.symm

/-- **`σ` is invariant under the flow** (all positions in `ℝ^d`). -/
theorem measurePreserving_flow_liouvilleOn (hd : 0 < d) (hW : IsPotential W) (t : ℝ) :
    MeasurePreserving (flow W t) (liouvilleOn W univ) (liouvilleOn W univ) := by
  have h1 := isFiniteMeasureOnCompacts_liouvilleOn hW.continuous hW.pos univ
  refine ⟨(continuous_flow hW t).measurable, ?_⟩
  have h2 : IsFiniteMeasureOnCompacts ((liouvilleOn W univ).map (flow W t)) :=
    ⟨fun K hK => by
      rw [Measure.map_apply (continuous_flow hW t).measurable hK.measurableSet]
      exact ((flowHomeo hW t).isCompact_preimage.2 hK).measure_lt_top⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  rw [integral_map (f := (f : Phase d → ℝ)) (continuous_flow hW t).aemeasurable
    f.continuous.aestronglyMeasurable]
  exact integral_flow_liouvilleOn hd hW t f.continuous f.hasCompactSupport

/-- `σ` is invariant under the translations under which `W` is invariant. -/
theorem measurePreserving_translate (hW : Measurable W) {a : Pos d} (h : ∀ x, W (x + a) = W x) :
    MeasurePreserving (fun z : Phase d => (z.1 + a, z.2)) (liouvilleOn W univ)
      (liouvilleOn W univ) := by
  have hT : Measurable fun z : Phase d => (z.1 + a, z.2) := by fun_prop
  refine ⟨hT, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have hF' : Measurable fun z : Phase d => F (z.1 + a, z.2) := hF.comp hT
  rw [lintegral_map hF hT, lintegral_liouvilleOn hW _ hF', lintegral_liouvilleOn hW _ hF,
    Measure.restrict_univ]
  refine Eq.trans (lintegral_congr fun x => ?_)
    (lintegral_add_right_eq_self (μ := (volume : Measure (Pos d))) (fun x =>
      ENNReal.ofReal (shellDens W x) * ∫⁻ ζ : Sph d, F (x, √(W x) • (ζ : Pos d)) ∂sphMeas d) a)
  simp only [shellDens, h x]

/-! ### Cells -/

theorem measurableSet_cell (g : Geom) : MeasurableSet (g.cell d) := by
  cases g with
  | whole => exact .univ
  | periodic Λ =>
    have : Geom.cell d (.periodic Λ) = ⋂ i, {x : Pos d | 0 ≤ x i ∧ x i < Λ} := by
      ext x; simp [Geom.cell]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have hm : Measurable fun x : Pos d => x i := by fun_prop
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

/-- The lattice vector that moves `x` to the cell is `-Λ⌊x/Λ⌋`. -/
theorem translate_mem_cell_iff {Λ : ℝ} (hΛ : 0 < Λ) (x : Pos d) (k : Fin d → ℤ) :
    x + latticeVec Λ k ∈ Geom.cell d (.periodic Λ) ↔ ∀ i, k i = -⌊x i / Λ⌋ := by
  refine forall_congr' fun i => ?_
  have e : (x + latticeVec Λ k : Pos d) i = Λ * (x i / Λ + k i) := by
    simp only [latticeVec, PiLp.add_apply]; field_simp
  rw [e]
  have h1 : 0 ≤ Λ * (x i / Λ + k i) ↔ 0 ≤ x i / Λ + k i := mul_nonneg_iff_of_pos_left hΛ
  have h2 : Λ * (x i / Λ + k i) < Λ ↔ x i / Λ + k i < 1 := by
    conv_lhs => rhs; rw [← mul_one Λ]
    exact mul_lt_mul_iff_right₀ hΛ
  rw [h1, h2]
  constructor
  · rintro ⟨a, b⟩
    have : ⌊x i / Λ⌋ = -k i :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  · intro h
    have := Int.floor_eq_iff.1 (show ⌊x i / Λ⌋ = -k i by omega)
    push_cast at this
    constructor <;> linarith [this.1, this.2]

/-- Every point has exactly one translate in the cell. -/
theorem existsUnique_translate {Λ : ℝ} (hΛ : 0 < Λ) (x : Pos d) :
    ∃! k : Fin d → ℤ, x + latticeVec Λ k ∈ Geom.cell d (.periodic Λ) :=
  ⟨fun i => -⌊x i / Λ⌋, (translate_mem_cell_iff hΛ x _).2 fun _ => rfl,
    fun k hk => funext ((translate_mem_cell_iff hΛ x k).1 hk)⟩

theorem tsum_cell {Λ : ℝ} (hΛ : 0 < Λ) (x : Pos d) :
    ∑' k : Fin d → ℤ, (Geom.cell d (.periodic Λ)).indicator (1 : Pos d → ℝ≥0∞)
      (x + latticeVec Λ k) = 1 := by
  obtain ⟨k, hk, hu⟩ := existsUnique_translate hΛ x
  rw [tsum_eq_single k fun k' hk' => indicator_of_notMem (fun h => hk' (hu k' h)) _,
    indicator_of_mem hk]
  rfl

theorem latticeVec_neg (Λ : ℝ) (k : Fin d → ℤ) : latticeVec Λ (-k) = -latticeVec Λ k := by
  ext i; simp [latticeVec]

/-- The integral over the cell as an integral over the whole energy surface. -/
theorem lintegral_liouville_eq (hW : Measurable W) (g : Geom) (F : Phase d → ℝ≥0∞) :
    ∫⁻ z, F z ∂liouville g W =
      ∫⁻ z, (g.cell d).indicator 1 z.1 * F z ∂liouvilleOn W univ := by
  have hm : MeasurableSet {z : Phase d | z.1 ∈ g.cell d} := measurable_fst (measurableSet_cell g)
  rw [liouville, liouvilleOn_eq_restrict hW (measurableSet_cell g), ← lintegral_indicator hm]
  refine lintegral_congr fun z => ?_
  by_cases h : z.1 ∈ g.cell d <;> simp [indicator, h]

/-- **`σ` per cell is invariant under the flow**, for periodic functions. -/
theorem lintegral_flow_liouville (hd : 0 < d) (hW : IsPotential W) {g : Geom}
    (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) (hWg : g.Invariant W) {F : Phase d → ℝ≥0∞}
    (hF : Measurable F) (hFg : ∀ p : Pos d, g.Invariant fun x => F (x, p)) (t : ℝ) :
    ∫⁻ z, F (flow W t z) ∂liouville g W = ∫⁻ z, F z ∂liouville g W := by
  have hWm := hW.continuous.measurable
  cases g with
  | whole => exact (measurePreserving_flow_liouvilleOn hd hW t).lintegral_comp hF
  | periodic Λ =>
    have hΛ := hg Λ rfl
    set c : Pos d → ℝ≥0∞ := (Geom.cell d (.periodic Λ)).indicator 1 with hc
    have hcm : Measurable c := measurable_one.indicator (measurableSet_cell _)
    have hΦ := fun t => (continuous_flow hW t).measurable
    rw [lintegral_liouville_eq hWm, lintegral_liouville_eq hWm]
    calc ∫⁻ z, c z.1 * F (flow W t z) ∂liouvilleOn W univ
        = ∫⁻ z, c (flow W (-t) z).1 * F z ∂liouvilleOn W univ := by
          have := (measurePreserving_flow_liouvilleOn hd hW t).lintegral_comp
            (f := fun z => c (flow W (-t) z).1 * F z) (by fun_prop)
          simpa only [flow_neg_flow hW] using this
      _ = ∫⁻ z, ∑' k : Fin d → ℤ, c (z.1 + latticeVec Λ k) * (c (flow W (-t) z).1 * F z)
            ∂liouvilleOn W univ := by
          refine lintegral_congr fun z => ?_
          rw [ENNReal.tsum_mul_right, tsum_cell hΛ, one_mul]
      _ = ∑' k : Fin d → ℤ, ∫⁻ z, c (z.1 + latticeVec Λ k) * (c (flow W (-t) z).1 * F z)
            ∂liouvilleOn W univ := lintegral_tsum fun k => by fun_prop
      _ = ∑' k : Fin d → ℤ, ∫⁻ z, c z.1 * (c ((flow W (-t) z).1 + latticeVec Λ (-k)) * F z)
            ∂liouvilleOn W univ := by
          refine tsum_congr fun k => ?_
          rw [← (measurePreserving_translate hWm (hWg k)).lintegral_comp
            (f := fun z => c z.1 * (c ((flow W (-t) z).1 + latticeVec Λ (-k)) * F z))
            (by fun_prop)]
          refine lintegral_congr fun z => ?_
          simp only
          rw [flow_translate hW (hWg k), latticeVec_neg, add_neg_cancel_right]
          have h1 : F (z.1 + latticeVec Λ k, z.2) = F z := hFg z.2 k z.1
          rw [h1]
      _ = ∫⁻ z, ∑' k : Fin d → ℤ, c z.1 * (c ((flow W (-t) z).1 + latticeVec Λ (-k)) * F z)
            ∂liouvilleOn W univ := (lintegral_tsum fun k => by fun_prop).symm
      _ = ∫⁻ z, c z.1 * F z ∂liouvilleOn W univ := by
          refine lintegral_congr fun z => ?_
          have h1 := (Equiv.neg (Fin d → ℤ)).tsum_eq fun k =>
            c ((flow W (-t) z).1 + latticeVec Λ k)
          simp only [Equiv.neg_apply] at h1
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, h1, tsum_cell hΛ, one_mul]

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- The proposition `LiouvilleMeasure` of the statement file. -/
theorem liouvilleMeasure : LiouvilleMeasure := by
  intro d hd g ρ h
  have hW := isPotential_of_inClass h
  have hWm := hW.continuous.measurable
  refine ⟨?_, map_fst_liouvilleOn hWm hW.pos _, fun F hF hFg t => ?_⟩
  · exact (ae_mem_shell hW.continuous hW.pos _).and (ae_fst_mem hWm (measurableSet_cell g))
  · refine lintegral_flow_liouville (by omega) hW ?_ (invariant_potential h) hF hFg t
    rintro Λ rfl
    exact h.geom.1

end NextOrder
