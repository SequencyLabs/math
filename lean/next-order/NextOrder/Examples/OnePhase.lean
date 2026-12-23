module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Stub.X1

/-!
# One phase: Corollary 8.3 (node X13)

If the action and the sign exponent have the same values `S₀`, `μ₀` on almost all closed orbits,
then `m_h` takes every value of `[-𝒜/24, 𝒜/12]` for arbitrarily small `h` (`mh_onePhase`).

*Proof.*  Let `M(α)` be the supremum over the trial functions of the functional with the constant
phase `α` (`supConst`).  So `m_h = M(-S₀/(2πh) + μ₀/2)`.

* `M` has period `1`, and `|M(α) - M(β)| ≤ ½𝒜|α - β|`, because `𝖡₂` has the Lipschitz constant `1`.
* `M(0) = 𝒜/12`: take `V = 0` and use `𝖡₂ ≤ 1/6 = 𝖡₂(0)`.
* `M(1/2) = -𝒜/24`: `V = 0` gives `≥`.  For `≤` use `ω² 𝖡₂(1/2 - V̄/ω) ≤ V̄² - ω²/12` and
  `(2π)^{-d} ∫_𝒵 V̄² dσ ≤ ∫ n₀ V² dx`.

The intermediate value theorem gives `α ∈ [0,1/2]` with `M(α) = y`, and `h_n` is chosen such that
the phase is `α - n - 1`.  In this proof no concavity and no derivative occurs.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)

namespace NextOrder.Ex

variable {d : ℕ} {g : Geom} {W V : Pos d → ℝ}

/-- The functional `J_h` with the constant phase `α` instead of `α_h`. -/
def funcConst (g : Geom) (W : Pos d → ℝ) (α : ℝ) (V : Pos d → ℝ) : ℝ :=
  1 / 2 * (-quadTerm g W V + cPi d * ∫ z,
    frequency W z ^ 2 * bern2 (α - orbitMean W V z / frequency W z) ∂Dyn.orbMeas g W)

/-- `M(α)`: the supremum of the functional with the constant phase `α`. -/
def supConst (g : Geom) (W : Pos d → ℝ) (α : ℝ) : ℝ :=
  sSup (funcConst g W α '' {V | IsTrial g W V})

theorem integrable_constTerm (hd : 0 < d) (hS : Dyn.Setting g W) (hV : IsTrial g W V) (α : ℝ) :
    Integrable (fun z => frequency W z ^ 2 * bern2 (α - orbitMean W V z / frequency W z))
      (Dyn.orbMeas g W) := by
  have hω := Dyn.aemeasurable_frequency (g := g) hS.pot
  have hm : AEMeasurable (fun z => frequency W z ^ 2 *
      bern2 (α - orbitMean W V z / frequency W z)) (Dyn.orbMeas g W) :=
    (hω.pow_const 2).mul (Dyn.measurable_bern2.comp_aemeasurable (aemeasurable_const.sub
      ((Dyn.memLp_orbitMean hd hS hV).aestronglyMeasurable.aemeasurable.div hω)))
  refine ((Dyn.integrable_sq (Dyn.memLp_frequency hS)).mul_const (1 / 6)).mono'
    hm.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact Dyn.abs_bern2_le _

/-- `J ≤ 𝒜/12` for every phase. -/
theorem funcConst_le (hd : 0 < d) (hS : Dyn.Setting g W) (hV : IsTrial g W V) (α : ℝ) :
    funcConst g W α V ≤ orbitWeight g W / 12 := by
  have h1 : ∫ z, frequency W z ^ 2 * bern2 (α - orbitMean W V z / frequency W z) ∂Dyn.orbMeas g W ≤
      (∫ z, frequency W z ^ 2 ∂Dyn.orbMeas g W) * (1 / 6) := by
    rw [← integral_mul_const]
    exact integral_mono (integrable_constTerm hd hS hV α)
      ((Dyn.integrable_sq (Dyn.memLp_frequency hS)).mul_const _) fun z =>
        mul_le_mul_of_nonneg_left (bern2_le _) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (Dyn.cPi_pos d).le
  have h3 := Dyn.quadTerm_nonneg (g := g) hd hS.pot V
  rw [funcConst, Dyn.orbitWeight_eq hS]
  linarith

theorem bddAbove_funcConst (hd : 0 < d) (hS : Dyn.Setting g W) (α : ℝ) :
    BddAbove (funcConst g W α '' {V | IsTrial g W V}) :=
  ⟨_, by rintro _ ⟨V, hV, rfl⟩; exact funcConst_le hd hS hV α⟩

theorem funcConst_zero (hS : Dyn.Setting g W) (α : ℝ) :
    funcConst g W α 0 = orbitWeight g W * bern2 α / 2 := by
  have h1 : quadTerm g W 0 = 0 := by simp [quadTerm]
  have h2 : ∀ z, orbitMean W 0 z = 0 := fun z => by simp [orbitMean]
  simp only [funcConst, h1, h2, zero_div, sub_zero, integral_mul_const]
  rw [Dyn.orbitWeight_eq hS]; ring

theorem funcConst_sub_le (hd : 0 < d) (hS : Dyn.Setting g W) (hV : IsTrial g W V) (α β : ℝ) :
    funcConst g W α V ≤ funcConst g W β V + orbitWeight g W / 2 * |α - β| := by
  have h1 : ∫ z, frequency W z ^ 2 * bern2 (α - orbitMean W V z / frequency W z) ∂Dyn.orbMeas g W ≤
      ∫ z, frequency W z ^ 2 * bern2 (β - orbitMean W V z / frequency W z) ∂Dyn.orbMeas g W +
        (∫ z, frequency W z ^ 2 ∂Dyn.orbMeas g W) * |α - β| := by
    have i1 := integrable_constTerm hd hS hV β
    have i2 := (Dyn.integrable_sq (Dyn.memLp_frequency hS)).mul_const |α - β|
    rw [← integral_mul_const, ← integral_add i1 i2]
    refine integral_mono (integrable_constTerm hd hS hV α) (i1.add i2) fun z => ?_
    have h2 := (le_abs_self _).trans (Dyn.abs_bern2_sub_le
      (α - orbitMean W V z / frequency W z) (β - orbitMean W V z / frequency W z))
    rw [sub_sub_sub_cancel_right] at h2
    simp only [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (Dyn.cPi_pos d).le
  rw [funcConst, funcConst, Dyn.orbitWeight_eq hS]
  linarith

theorem supConst_sub_le (hd : 0 < d) (hS : Dyn.Setting g W) (α β : ℝ) :
    supConst g W α ≤ supConst g W β + orbitWeight g W / 2 * |α - β| := by
  refine csSup_le ⟨_, 0, Dyn.isTrial_zero g W, rfl⟩ ?_
  rintro _ ⟨V, hV, rfl⟩
  have h1 := le_csSup (bddAbove_funcConst hd hS β) ⟨V, hV, rfl⟩
  have h2 := funcConst_sub_le hd hS hV α β
  exact h2.trans (by gcongr; exact h1)

theorem continuous_supConst (hd : 0 < d) (hS : Dyn.Setting g W) :
    Continuous (supConst g W) := by
  have h0 : 0 ≤ orbitWeight g W / 2 := by have := Dyn.orbitWeight_nonneg g W; positivity
  refine (LipschitzWith.of_le_add_mul ⟨orbitWeight g W / 2, h0⟩ fun α β => ?_).continuous
  rw [Real.dist_eq]
  exact supConst_sub_le hd hS α β

theorem supConst_zero (hd : 0 < d) (hS : Dyn.Setting g W) :
    supConst g W 0 = orbitWeight g W / 12 := by
  refine le_antisymm (csSup_le ⟨_, 0, Dyn.isTrial_zero g W, rfl⟩ ?_) ?_
  · rintro _ ⟨V, hV, rfl⟩
    exact funcConst_le hd hS hV 0
  · refine (le_of_eq ?_).trans
      (le_csSup (bddAbove_funcConst hd hS 0) ⟨0, Dyn.isTrial_zero g W, rfl⟩)
    rw [funcConst_zero hS, bern2_zero]; ring

theorem supConst_half (hd : 0 < d) (hS : Dyn.Setting g W) :
    supConst g W (1 / 2) = -(orbitWeight g W) / 24 := by
  refine le_antisymm (csSup_le ⟨_, 0, Dyn.isTrial_zero g W, rfl⟩ ?_) ?_
  · rintro _ ⟨V, hV, rfl⟩
    have i1 := Dyn.integrable_sq (Dyn.memLp_orbitMean hd hS hV)
    have i2 := (Dyn.integrable_sq (Dyn.memLp_frequency hS)).mul_const (1 / 12)
    have h1 : ∫ z, frequency W z ^ 2 * bern2 (1 / 2 - orbitMean W V z / frequency W z)
        ∂Dyn.orbMeas g W ≤ ∫ z, orbitMean W V z ^ 2 ∂Dyn.orbMeas g W -
          (∫ z, frequency W z ^ 2 ∂Dyn.orbMeas g W) * (1 / 12) := by
      rw [← integral_mul_const, ← integral_sub i1 i2]
      refine integral_mono_ae (integrable_constTerm hd hS hV _) (i1.sub i2) ?_
      filter_upwards [Dyn.ae_mem_closedPts hS.pot] with z hz
      have h2 := Dyn.frequency_pos hS.pot hz
      have h3 := mul_le_mul_of_nonneg_left
        (bern2_half_sub_le (orbitMean W V z / frequency W z)) (sq_nonneg (frequency W z))
      refine h3.trans_eq ?_
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 (Dyn.cPi_pos d).le
    have h3 := Dyn.integral_orbitMean_sq_le hd hS hV
    rw [funcConst, Dyn.orbitWeight_eq hS]
    linarith
  · refine (le_of_eq ?_).trans
      (le_csSup (bddAbove_funcConst hd hS _) ⟨0, Dyn.isTrial_zero g W, rfl⟩)
    have h1 : bern2 (1 / 2) = -(1 / 12) := by
      have h2 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.2 (by norm_num)
      rw [bern2, h2]; norm_num
    rw [funcConst_zero hS, h1]; ring

/-- If the phase is `α` modulo `ℤ` almost everywhere, then `m_h = M(α)`. -/
theorem mh_eq_supConst (hW : IsPotential W) {h α : ℝ} {n : ℤ}
    (hα : ∀ᵐ z ∂liouville g W, z ∈ closedPts W → phase W h z = α + n) :
    mh g W h = supConst g W α := by
  rw [mh, supConst]
  congr 1
  refine image_congr fun V _ => ?_
  rw [Dyn.functionalJ_eq, funcConst]
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [Dyn.ae_orbMeas hW hα] with z hz
  rw [Dyn.phaseTerm, hz, add_sub_right_comm, bern2_add_int]

/-- X13.  With one phase, `m_h` takes every value of the interval for arbitrarily small `h`. -/
theorem mh_onePhase (hd : 2 ≤ d) (hW : Adm g W) (h0 : 0 < liouville g W (closedPts W)) {S₀ : ℝ}
    {μ₀ : ℕ} (hS : ∀ᵐ z ∂liouville g W, z ∈ closedPts W → action W z = S₀ ∧ signExp W z = μ₀)
    {y : ℝ} (hy : y ∈ Icc (-(orbitWeight g W) / 24) (orbitWeight g W / 12)) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧ ∀ n, mh g W (h n) = y := by
  have hd0 : 0 < d := by omega
  have hP := hW.toIsPotential
  have hSet := Dyn.setting_of_adm hd hW
  -- the common action is positive
  have hS₀ : 0 < S₀ := by
    have h1 : ∃ᵐ z ∂liouville g W, z ∈ closedPts W := by
      rw [frequently_ae_iff]; exact h0.ne'
    obtain ⟨z, hz, h2⟩ := (h1.and_eventually hS).exists
    rw [← (h2 hz).1]
    exact Dyn.action_pos hP hz
  -- the intermediate value theorem
  obtain ⟨α, hα, hαy⟩ : ∃ α ∈ Icc (0 : ℝ) (1 / 2), supConst g W α = y := by
    have h1 := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (continuous_supConst hd0 hSet).continuousOn
    rw [supConst_zero hd0 hSet, supConst_half hd0 hSet] at h1
    exact h1 hy
  -- the values of `h`
  set q : ℕ → ℝ := fun n => 2 * Real.pi * (n + 1 + μ₀ / 2 - α) with hq
  have hq0 : ∀ n, 0 < q n := fun n => by
    have h1 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h2 : (0 : ℝ) ≤ μ₀ := μ₀.cast_nonneg
    have h3 := hα.2
    have h4 : 0 < (n + 1 + μ₀ / 2 - α : ℝ) := by linarith
    simp only [hq]; positivity
  refine ⟨fun n => S₀ / q n, fun n => div_pos hS₀ (hq0 n), ?_, fun n => ?_⟩
  · refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
    refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  · rw [← hαy]
    refine mh_eq_supConst hP (n := -(n + 1 : ℤ)) (hS.mono fun z h hz => ?_)
    obtain ⟨h1, h2⟩ := h hz
    have h3 := (hq0 n).ne'
    have h4 : 2 * Real.pi * (S₀ / q n) = S₀ / (n + 1 + μ₀ / 2 - α) := by
      have h5 : (n + 1 + μ₀ / 2 - α : ℝ) ≠ 0 := fun h => h3 (by simp only [hq, h, mul_zero])
      simp only [hq]
      field_simp
    rw [phase, h1, h2, h4, div_div_eq_mul_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hS₀.ne']
    push_cast; ring

end NextOrder.Ex
