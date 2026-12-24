/-
The map `(t, z) ↦ t z / |z|` on the set `t ≤ 2 |z|`, and the corrected field.
-/
module

public import Determinant.Energy.Basic

/-!
# Restoring the length of a corrected vector

`|t z/|z| - t' z'/|z'|| ≤ |t - t'| + 4 |z - z'|` if `t ≤ 2 |z|` and `t' ≤ 2 |z'|`
(`norm_rescale_sub_le`).  It is applied to `z = u + H u + T v` with `|v| ≤ |u| = t` and
`‖H‖, ‖T‖ ≤ 1/4`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `|t z/|z|| ≤ t`. -/
theorem norm_rescale_le {t : ℝ} (ht : 0 ≤ t) (z : E) : ‖(t / ‖z‖) • z‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne ‖z‖ 0 with h | h
  · rw [h, mul_zero]; exact ht
  · rw [div_mul_cancel₀ _ h]

/-- `(t, z) ↦ t z/|z|` is Lipschitz on the set `t ≤ 2 |z|`. -/
theorem norm_rescale_sub_le {t t' : ℝ} {z z' : E} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : t ≤ 2 * ‖z‖) (h' : t' ≤ 2 * ‖z'‖) :
    ‖(t / ‖z‖) • z - (t' / ‖z'‖) • z'‖ ≤ |t - t'| + 4 * ‖z - z'‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : t = 0 := le_antisymm (by simpa using h) ht
    have h1 := norm_rescale_le ht' z'
    have h2 : |t - t'| = t' := by rw [h0, zero_sub, abs_neg, abs_of_nonneg ht']
    rw [h2, smul_zero, zero_sub, norm_neg]
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  rcases eq_or_ne z' 0 with rfl | hz'
  · have h0 : t' = 0 := le_antisymm (by simpa using h') ht'
    have h1 := norm_rescale_le ht z
    have h2 : |t - t'| = t := by rw [h0, sub_zero, abs_of_nonneg ht]
    rw [h2, smul_zero, sub_zero]
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn' : 0 < ‖z'‖ := norm_pos_iff.2 hz'
  have e : (t / ‖z‖) • z - (t' / ‖z'‖) • z' = ((t - t') / ‖z‖) • z + (t' / ‖z'‖) • (z - z') +
      (t' / ‖z‖ - t' / ‖z'‖) • z := by
    rw [smul_sub, sub_smul, sub_div, sub_smul]; abel
  have hq : t' / ‖z'‖ ≤ 2 := (div_le_iff₀ hn').2 h'
  have h1 : ‖((t - t') / ‖z‖) • z‖ = |t - t'| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm]; field_simp
  have h2 : ‖(t' / ‖z'‖) • (z - z')‖ ≤ 2 * ‖z - z'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr
  have h3 : ‖(t' / ‖z‖ - t' / ‖z'‖) • z‖ ≤ 2 * ‖z - z'‖ := by
    have h4 : (t' / ‖z‖ - t' / ‖z'‖) = t' / ‖z'‖ * ((‖z'‖ - ‖z‖) / ‖z‖) := by field_simp
    rw [h4, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t' / ‖z'‖),
      abs_div, abs_norm, mul_assoc, div_mul_cancel₀ _ hn.ne']
    gcongr
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le z' z
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [h1]
  linarith

/-- The corrected vector `|u| z/|z|`, `z = u + H u + T v`, is a Lipschitz function of `(u, v)` on
the set `|v| ≤ |u|`. -/
theorem norm_correction_sub_sq_le {H T : E →L[ℝ] E} (hH : ‖H‖ ≤ 1 / 4) (hT : ‖T‖ ≤ 1 / 4)
    {u v u' v' : E} (h : ‖v‖ ≤ ‖u‖) (h' : ‖v'‖ ≤ ‖u'‖) :
    ‖(‖u‖ / ‖u + H u + T v‖) • (u + H u + T v) -
        (‖u'‖ / ‖u' + H u' + T v'‖) • (u' + H u' + T v')‖ ^ 2 ≤
      72 * ‖u - u'‖ ^ 2 + 72 * ‖v - v'‖ ^ 2 := by
  have hHb (w : E) : ‖H w‖ ≤ 1 / 4 * ‖w‖ := (H.le_opNorm w).trans (by gcongr)
  have hTb (w : E) : ‖T w‖ ≤ 1 / 4 * ‖w‖ := (T.le_opNorm w).trans (by gcongr)
  have hlow {u v : E} (h : ‖v‖ ≤ ‖u‖) : ‖u‖ ≤ 2 * ‖u + H u + T v‖ := by
    have h1 : ‖u‖ ≤ ‖u + H u + T v‖ + ‖H u‖ + ‖T v‖ := by
      calc ‖u‖ = ‖(u + H u + T v) - H u - T v‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    have h2 := hHb u
    have h3 := hTb v
    linarith
  have h1 := norm_rescale_sub_le (norm_nonneg u) (norm_nonneg u') (hlow h) (hlow h')
  have h2 : ‖(u + H u + T v) - (u' + H u' + T v')‖ ≤ 5 / 4 * ‖u - u'‖ + 1 / 4 * ‖v - v'‖ := by
    have e : (u + H u + T v) - (u' + H u' + T v') = (u - u') + H (u - u') + T (v - v') := by
      rw [map_sub, map_sub]; abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    have h2 := hHb (u - u')
    have h3 := hTb (v - v')
    linarith
  have h3 := abs_norm_sub_norm_le u u'
  have h4 := h1.trans (show _ ≤ 6 * ‖u - u'‖ + ‖v - v'‖ by linarith)
  calc _ ≤ (6 * ‖u - u'‖ + ‖v - v'‖) ^ 2 := by gcongr
    _ ≤ _ := by
      have h5 := norm_nonneg (u - u')
      have h6 := norm_nonneg (v - v')
      nlinarith [sq_nonneg (6 * ‖u - u'‖ - ‖v - v'‖)]

end Vector

/-- The energy of a function whose squared differences are bounded by those of `U` and `V`. -/
theorem energy_le_of_sq_le {d n m k : ℕ} {W : Rd d → Vec n} {U : Rd d → Vec m} {V : Rd d → Vec k}
    (hW : MemLp W 2 volume) (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y, ‖W x - W y‖ ^ 2 ≤ a * ‖U x - U y‖ ^ 2 + a * ‖V x - V y‖ ^ 2) :
    energy W ≤ ENNReal.ofReal a * (energy U + energy V) := by
  refine (energy_le_iff hW).2 fun t => ?_
  calc _ ≤ ∑ j, (ENNReal.ofReal a * Kinetic.diffSq U (t • ev j) +
        ENNReal.ofReal a * Kinetic.diffSq V (t • ev j)) :=
        Finset.sum_le_sum fun j _ => diffSq_le_of_sq_le hU.aestronglyMeasurable ha ha h _
    _ = ENNReal.ofReal a * (∑ j, Kinetic.diffSq U (t • ev j) +
        ∑ j, Kinetic.diffSq V (t • ev j)) := by
        rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal a * (‖t‖ₑ ^ 2 * energy U + ‖t‖ₑ ^ 2 * energy V) := by
        gcongr
        exacts [sum_diffSq_le_energy hU t, sum_diffSq_le_energy hV t]
    _ = _ := by ring

/-- The corrected field is in `L²`. -/
theorem memLp_correction {d N : ℕ} {U V : Rd d → Vec N} (hU : MemLp U 2 volume)
    (hV : MemLp V 2 volume) (H T : Vec N →L[ℝ] Vec N) :
    MemLp (fun x => (‖U x‖ / ‖U x + H (U x) + T (V x)‖) • (U x + H (U x) + T (V x))) 2
      volume := by
  have h1 : AEMeasurable (fun x => U x + H (U x) + T (V x)) :=
    (hU.aestronglyMeasurable.aemeasurable.add
      (H.continuous.comp_aestronglyMeasurable hU.aestronglyMeasurable).aemeasurable).add
      (T.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable).aemeasurable
  have h2 : AEMeasurable fun x => ‖U x‖ / ‖U x + H (U x) + T (V x)‖ :=
    hU.aestronglyMeasurable.norm.aemeasurable.div h1.norm
  have h3 : AEStronglyMeasurable
      (fun x => (‖U x‖ / ‖U x + H (U x) + T (V x)‖) • (U x + H (U x) + T (V x))) :=
    (h2.smul h1).aestronglyMeasurable
  exact MemLp.mono hU h3 (.of_forall fun x => norm_rescale_le (norm_nonneg _) _)

end Determinant
