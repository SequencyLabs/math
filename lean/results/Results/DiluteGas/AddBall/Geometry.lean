import Results.DiluteGas.Defs

/-! Package C15: the electrostatic energy under isometries and unions. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.AddBall

/-- `U_S` is invariant under an isometry that preserves the volume. -/
theorem jell_image (e : E3 ≃ᵢ E3) (he : MeasurePreserving e volume volume) (S : Set E3) {N : ℕ}
    (x : Pos N) : jell (e '' S) (fun i => e (x i)) = jell S x := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hn : ∀ a b, ‖e a - e b‖ = ‖a - b‖ := fun a b => by
    rw [← dist_eq_norm, ← dist_eq_norm, e.dist_eq]
  have hbg : ∀ y, bg (e '' S) (e y) = bg S y := by
    intro y
    unfold bg
    rw [he.setIntegral_image_emb hm]
    simp only [hn]
  have hI : ∫ y in e '' S, bg (e '' S) y = ∫ y in S, bg S y := by
    rw [he.setIntegral_image_emb hm]
    simp only [hbg]
  have hc : coul (fun i => e (x i)) = coul x := by
    unfold coul
    simp only [hn]
  unfold jell
  simp only [hbg, hI, hc]

/-- The open and the closed ball give the same potential. -/
theorem bg_closedBall (c : E3) (r : ℝ) (y : E3) :
    bg (Metric.closedBall c r) y = bg (Metric.ball c r) y := by
  have h : Metric.ball c r =ᵐ[volume] Metric.closedBall c r :=
    ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume c r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  unfold bg
  exact (setIntegral_congr_set h).symm

/-- The open and the closed ball give the same energy. -/
theorem jell_closedBall (c : E3) (r : ℝ) {N : ℕ} (x : Pos N) :
    jell (Metric.closedBall c r) x = jell (Metric.ball c r) x := by
  have h : Metric.ball c r =ᵐ[volume] Metric.closedBall c r :=
    ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume c r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have hb : bg (Metric.closedBall c r) = bg (Metric.ball c r) := funext (bg_closedBall c r)
  unfold jell
  rw [hb, setIntegral_congr_set h]

/-- `1/|y - z|` is integrable in `z` on bounded sets. -/
theorem integrableOn_inv {S : Set E3} (hb : Bornology.IsBounded S) (y : E3) :
    IntegrableOn (fun z => 1 / ‖y - z‖) S := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : E3)
  exact (integrableOn_inv_dist R y).mono_set hR

/-- The potential of a disjoint union. -/
theorem bg_union {A B : Set E3} (hB : MeasurableSet B) (hAb : Bornology.IsBounded A)
    (hBb : Bornology.IsBounded B) (hd : Disjoint A B) (y : E3) :
    bg (A ∪ B) y = bg A y + bg B y :=
  setIntegral_union hd hB (integrableOn_inv hAb y) (integrableOn_inv hBb y)

/-- The repulsion between two groups of particles. -/
theorem coul_append {n m : ℕ} (x : Pos n) (y : Pos m) :
    coul (Fin.append x y) = coul x + coul y + ∑ i, ∑ j, 1 / ‖x i - y j‖ := by
  have h1 : ∀ (i j : Fin n), (Fin.castAdd m i < Fin.castAdd m j) = (i < j) := fun i j => rfl
  have h2 : ∀ (i : Fin n) (j : Fin m), Fin.castAdd m i < Fin.natAdd n j := fun i j => by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h3 : ∀ (i : Fin m) (j : Fin n), ¬ Fin.natAdd n i < Fin.castAdd m j := fun i j => by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h4 : ∀ (i j : Fin m), (Fin.natAdd n i < Fin.natAdd n j) = (i < j) := fun i j => by
    simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  unfold coul
  simp only [Finset.sum_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right, h1, h2, h3,
    h4, ite_true, ite_false, Finset.sum_const_zero, Finset.sum_add_distrib]
  ring

end Results.DiluteGas.AddBall
