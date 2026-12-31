/-
D69N formalization, the route to `WitnessHartree`: auxiliary file for the nodes S1-S7 (cubical
shells of polar clusters).  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.BranchInequalityAuxMean
public import D69N.Route.MeanField
public import D69N.Route.StatementsStage3

/-!
# Lemmas shared by the nodes S1, S2, S3, S4a, S4b, S5, S7

* `S1.exc_nonneg`, `S1.mis_nonneg`: the excited mass and the misplaced charge are nonnegative.
* `S1.abs_mean_le`: `|⟨F⟩_v| ≤ M ‖v‖²` if `|F| ≤ M` where `v ≠ 0`.
* `S1.pot_bdd`, `S1.pot_meas`: the smeared potential of the charge
  `∑_{a ∈ Y} δ_a - ∑_{j ∈ S} δ_{x_j}` at a point `z` is a bounded measurable function of `x`.
* `S1.ctr_dist`: different centres of unit cells have distance at least `1`.
* `S1.cPot`: the mean potential of one moved cell.
* `S1.div_pow_le`: `X bᵏ / bˡ ≤ X / b` for `k < l` and `b ≥ 1`.

Facts of the same kind that were there before: `M5.nSq_nonneg`, `M5.frame_nSq`, `M5.defect_nonneg`,
`M5.l2_fibre`, `M5.excOn_nonneg`, `M5.mean_const`, `M5.mean_mono` (`BranchInequalityAuxMean`);
`K10.sum_chg`, `K10.pot_chg`, `K10.neutralIn_chg`, `K10.absCharge_chg_le` (`MeanFieldAux`);
`K10.refPot_eq` (`MeanField`); `mean_branch` (`Localisation`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N.S1

variable {n k : ℕ}

/-! ## Excited mass and misplaced charge -/

/-- The excited mass is nonnegative. -/
theorem exc_nonneg {q : Quality} {A : Arr} {b η d row : ℝ} (h : A.Ok q b η d row)
    {χ : Option (Fin A.m) → E3 → ℝ} {Ψ : Wavefn n} (hs : ∀ lab, Smooth (branch χ lab Ψ)) :
    0 ≤ A.exc χ Ψ := by
  refine Finset.sum_nonneg fun lab _ => Finset.sum_nonneg fun i _ => ?_
  split_ifs with hh
  · exact M5.excOn_nonneg (h.cell i).frame hh (hs lab)
  · exact le_rfl

/-- The misplaced charge is nonnegative. -/
theorem mis_nonneg (A : Arr) (χ : Option (Fin A.m) → E3 → ℝ) (Ψ : Wavefn n) : 0 ≤ A.mis χ Ψ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (M5.nSq_nonneg _)

/-! ## Means and potentials of charges -/

/-- `|⟨F⟩_v| ≤ M ‖v‖²` if `|F| ≤ M` where `v ≠ 0`. -/
theorem abs_mean_le {v : Wavefn k} (hi : ∀ s, Integrable fun x => ‖v s x‖ ^ 2) {F : Pos k → ℝ}
    {M : ℝ} (h : ∀ s x, v s x ≠ 0 → |F x| ≤ M) : |mean v F| ≤ M * nSq v := by
  rw [mean, nSq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi s).const_mul M) (Filter.Eventually.of_forall fun x => ?_)
  by_cases h0 : v s x = 0
  · simp [h0]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact h s x h0

/-- The smeared potential of `|Y|` protons and `|S|` electrons is at most `(|Y| + |S|) c₀/s`. -/
theorem pot_bdd {w : E3 → ℝ} {c₀ s : ℝ} (hw : IsKernel c₀ s w) (Y : Finset E3)
    (S : Finset (Fin n)) (x : Pos n) (z : E3) :
    |pot w (chg Y S x) z| ≤ (Y.card + S.card) * (c₀ / s) := by
  refine (K10.abs_pot_le hw _ z).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (K10.absCharge_chg_le Y S x)
    ((hw.nonneg 0).trans (hw.le_const 0))

/-- The smeared potential is a measurable function of the electron positions. -/
theorem pot_meas {w : E3 → ℝ} {c₀ s : ℝ} (hw : IsKernel c₀ s w) (Y : Finset E3)
    (S : Finset (Fin n)) (z : E3) : Measurable fun x : Pos n => pot w (chg Y S x) z := by
  simp only [K10.pot_chg]
  have := hw.meas
  fun_prop

/-! ## The lattice and the mean potential of one moved cell -/

/-- Different centres of unit cells have distance at least `1`. -/
theorem ctr_dist {i j : Fin 3 → ℤ} (h : i ≠ j) : 1 ≤ ‖ctr i - ctr j‖ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine le_trans ?_ (PiLp.norm_apply_le (ctr i - ctr j) a)
  have h1 : (ctr i - ctr j) a = ((i a - j a : ℤ) : ℝ) := by simp [ctr]
  rw [h1, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 ha)

/-- The mean potential at `z` of the cell `c`, turned by `O` and moved to the site
`d (nn + (½,½,½))`, for the kernel `w`. -/
noncomputable def cPot (w : E3 → ℝ) (d : ℝ) (nn : Fin 3 → ℤ) (O : Isom3) (c : CellData)
    (z : E3) : ℝ :=
  ∑ a ∈ c.Y.image (fun a => d • ctr nn + O a), w (z - a)
    - mean (tp O (d • ctr nn) (c.u 0)) fun x => ∑ j, w (z - x j)

/-! ## Powers -/

/-- `X bᵏ / bˡ ≤ X / b` for `k < l` and `b ≥ 1`. -/
theorem div_pow_le {X : ℝ} (hX : 0 ≤ X) {b : ℝ} (hb : 1 ≤ b) {k l : ℕ} (h : k + 1 ≤ l) :
    X * b ^ k / b ^ l ≤ X / b := by
  have hb0 : 0 < b := by linarith
  rw [div_le_div_iff₀ (pow_pos hb0 _) hb0, mul_assoc, ← pow_succ]
  gcongr

end D69N.S1
