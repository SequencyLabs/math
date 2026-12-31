import Results.Exchange.OneElectron.Regimes

/-! Package B13, helpers: the residual of `exp (-|y - C j| + H)`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

variable {n : ℕ}

/-- The pole at `C j` cancels: the residual of `-|y - C j| + H`. -/
theorem rho_eq {C : Fin n → E3} {j : Fin n} {y gH : E3} {lH : ℝ} {g H : E3 → ℝ}
    (hy : y ≠ C j) (hH : Jet H y gH lH) (e : ∀ z, g z = -‖z - C j‖ + H z) :
    rho C g y = Lq (nv (C j) y) gH lH - ∑ l ∈ Finset.univ.erase j, 1 / ‖y - C l‖ := by
  have hG : Jet g y (gH + (-1 : ℝ) • nv (C j) y) (lH + -1 * (2 / ‖y - C j‖)) := by
    refine (hH.add ((jet_dist hy).const_mul (-1))).congr (Eventually.of_forall fun z => ?_)
    have := e z
    beta_reduce
    linarith
  have hsum : ∑ l, 1 / ‖y - C l‖
      = 1 / ‖y - C j‖ + ∑ l ∈ Finset.univ.erase j, 1 / ‖y - C l‖ :=
    (Finset.add_sum_erase Finset.univ (fun l => 1 / ‖y - C l‖) (Finset.mem_univ j)).symm
  unfold rho Lq
  rw [hG.gradient_eq, hG.lap, hsum, norm_add_sq_real, norm_smul, norm_nv hy,
    real_inner_smul_right, real_inner_comm (nv (C j) y) gH]
  norm_num
  ring

/-- Two nuclei at distance `a > 0` are different. -/
theorem ne_of_equi {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {i j : Fin n}
    (h : i ≠ j) : C i ≠ C j := by
  intro e
  have := hC i j h
  rw [e, sub_self, norm_zero] at this
  linarith

end Results.Exchange.OneE
