import Results.Wall.AmpSmall.Basic

/-! Eight nearly equal diagonal amplitudes with small cross terms are impossible. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.AmpSmallAux

/-- Eight diagonal terms near `v` and small cross terms contradict "no filter works". -/
lemma no_vector {𝒦 : Type} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (W : Fin 8 → Fin 8 → 𝒦) (v : 𝒦) (hv : 0 < ‖v‖)
    (hd : ∀ i, ‖W i i - v‖ ≤ ‖v‖ / 100) (hdn : ∀ i, ‖W i i‖ ≤ 101 / 100 * ‖v‖)
    (ho : ∀ i l, i ≠ l → ‖W i l‖ ≤ ‖v‖ / 100)
    (h : Real.log 2 / 8 * ‖∑ i, W i i‖ ^ 2 ≤ Real.log (3 / 2) * ∑ i, ∑ l, ‖W i l‖ ^ 2) :
    False := by
  set V := ‖v‖ with hV
  have low : 792 / 100 * V ≤ ‖∑ i, W i i‖ := by
    have h1 : ‖∑ i : Fin 8, (W i i - v)‖ ≤ 8 * (V / 100) := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun i _ => hd i) ?_)
      simp
    have h2 : ∑ i : Fin 8, (W i i - v) = (∑ i, W i i) - (8 : ℕ) • v := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h3 : ‖(8 : ℕ) • v‖ = 8 * V := by
      rw [RCLike.norm_nsmul ℂ, nsmul_eq_mul, Nat.cast_ofNat]
    have h4 := norm_sub_norm_le ((8 : ℕ) • v) (∑ i, W i i)
    rw [norm_sub_rev, ← h2, h3] at h4
    linarith
  have up : ∑ i, ∑ l, ‖W i l‖ ^ 2 ≤ 82 / 10 * V ^ 2 := by
    have h1 : ∀ i l, ‖W i l‖ ^ 2
        ≤ (V / 100) ^ 2 + if i = l then (101 / 100 * V) ^ 2 else 0 := fun i l => by
      split_ifs with hil
      · subst hil
        have := pow_le_pow_left₀ (norm_nonneg _) (hdn i) 2
        nlinarith [sq_nonneg (V / 100)]
      · rw [add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (ho i l hil) 2
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => h1 i l) ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    nlinarith [sq_nonneg V]
  have l2 : (693 / 1000 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have l3 : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have l30 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have A : 693 / 1000 / 8 * (792 / 100 * V) ^ 2 ≤ Real.log 2 / 8 * ‖∑ i, W i i‖ ^ 2 := by
    refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) low 2) (sq_nonneg _) ?_
    linarith
  have B : Real.log (3 / 2) * ∑ i, ∑ l, ‖W i l‖ ^ 2 ≤ 1 / 2 * (82 / 10 * V ^ 2) :=
    mul_le_mul l3 up (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
      (by norm_num)
  have C := le_trans A (le_trans h B)
  nlinarith [mul_pos hv hv]

end Results.Wall.AmpSmallAux
