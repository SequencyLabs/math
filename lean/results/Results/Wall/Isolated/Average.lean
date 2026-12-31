import Results.Wall.Defs
import Results.Wall.Fields

/-! Averages of indicator functions in an antisymmetric state: monotonicity, permutations of the
electrons, the union over all ordered pairs, and the norm of the projected state. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.IsolatedAux

/-- The indicator of a measurable set times `|ψ|²` is integrable. -/
lemma integrable_ind {n : ℕ} (ψ : H1State n) {E : Set (Pos n)} (hE : MeasurableSet E)
    (s : Spin n) : Integrable (fun x => E.indicator (fun _ => (1 : ℝ)) x * ‖ψ.ψ s x‖ ^ 2) := by
  have h : Integrable (fun x => ‖ψ.ψ s x‖ ^ 2) := (ψ.ψ_memLp s).integrable_norm_pow two_ne_zero
  refine (h.indicator hE).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ E <;> simp [hx]

/-- The average of an indicator is nonnegative. -/
lemma avg_ind_nonneg {n : ℕ} (ψ : Wavefn n) (E : Set (Pos n)) :
    0 ≤ avg (E.indicator fun _ => (1 : ℝ)) ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)

/-- A larger event has a larger average. -/
lemma avg_ind_mono {n : ℕ} (ψ : H1State n) {E E' : Set (Pos n)} (hE : MeasurableSet E)
    (hE' : MeasurableSet E') (h : E ⊆ E') :
    avg (E.indicator fun _ => (1 : ℝ)) ψ.ψ ≤ avg (E'.indicator fun _ => (1 : ℝ)) ψ.ψ :=
  Finset.sum_le_sum fun s _ => integral_mono (integrable_ind ψ hE s) (integrable_ind ψ hE' s)
    fun x => mul_le_mul_of_nonneg_right
      (Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) x) (sq_nonneg _)

/-- The class of a state has the same averages as the state. -/
lemma avg_toL2 {n : ℕ} (ψ : H1State n) (F : Pos n → ℝ) :
    avg F (wf ψ.toL2) = avg F ψ.ψ := by
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toL2 s] with x hx
  show F x * ‖(((ψ.toL2 : L2Spin n) s : Pos n → ℂ)) x‖ ^ 2 = _
  rw [hx]

/-- The norm of the class of a state. -/
lemma norm_toL2_sq {n : ℕ} (ψ : H1State n) : ‖ψ.toL2‖ ^ 2 = ψ.normSq := by
  rw [← avg_one, avg_toL2]
  simp only [avg, one_mul, H1State.normSq]

/-- Permuting the electrons of the event does not change its probability. -/
lemma avg_ind_perm {n : ℕ} (ψ : H1State n) (Q : Set (Pos n)) (π : Equiv.Perm (Fin n)) :
    avg (fun y => Q.indicator (fun _ => (1 : ℝ)) (y ∘ π)) ψ.ψ
      = avg (Q.indicator fun _ => (1 : ℝ)) ψ.ψ := by
  set h : Spin n → Pos n → ℝ := fun s y => Q.indicator (fun _ => (1 : ℝ)) y * ‖ψ.ψ s y‖ ^ 2
  have h1 : ∀ s, ∫ y, Q.indicator (fun _ => (1 : ℝ)) (y ∘ π) * ‖ψ.ψ s y‖ ^ 2
      = ∫ y, h (s ∘ π) y := by
    intro s
    have e : (fun y => Q.indicator (fun _ => (1 : ℝ)) (y ∘ π) * ‖ψ.ψ s y‖ ^ 2)
        = fun y => h (s ∘ π) (y ∘ π) := by
      funext y
      have hn : ‖ψ.ψ (s ∘ π) (y ∘ π)‖ = ‖ψ.ψ s y‖ := by
        rw [ψ.antisymm π s y, norm_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      simp only [h, hn]
    rw [e]
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) π).symm.integral_comp' _
  unfold avg
  simp only [h1]
  exact Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) fun s => ∫ y, h s y

/-- If on `E` some ordered pair of electrons, moved to the first two places, lies in `Q`, then
`P(E)` is at most the number of ordered pairs times `P(Q)`. -/
lemma avg_le_pairs {n : ℕ} (ψ : H1State (n + 2)) {E Q : Set (Pos (n + 2))} (hE : MeasurableSet E)
    (hQ : MeasurableSet Q)
    (h : ∀ y ∈ E, ∃ a b : Fin (n + 2), a ≠ b ∧
      ∀ π : Equiv.Perm (Fin (n + 2)), π 0 = a → π 1 = b → y ∘ π ∈ Q) :
    avg (E.indicator fun _ => (1 : ℝ)) ψ.ψ
      ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * avg (Q.indicator fun _ => (1 : ℝ)) ψ.ψ := by
  set I : Finset (Fin (n + 2) × Fin (n + 2)) := Finset.univ.offDiag with hI
  have hπ : ∀ p : Fin (n + 2) × Fin (n + 2), ∃ π : Equiv.Perm (Fin (n + 2)),
      p.1 ≠ p.2 → π 0 = p.1 ∧ π 1 = p.2 := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, fun h => absurd hp h⟩
    refine ⟨(Equiv.swap 0 p.1).trans (Equiv.swap (Equiv.swap 0 p.1 1) p.2), fun _ => ⟨?_, ?_⟩⟩
    · have h1 : p.1 ≠ Equiv.swap 0 p.1 1 := by
        intro h
        have : Equiv.swap (0 : Fin (n + 2)) p.1 0 = Equiv.swap 0 p.1 1 := by
          rw [Equiv.swap_apply_left]; exact h
        exact zero_ne_one ((Equiv.swap 0 p.1).injective this)
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 hp]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  choose π hπ using hπ
  have hQm : ∀ p, MeasurableSet ((fun y : Pos (n + 2) => y ∘ π p) ⁻¹' Q) := fun p =>
    (D69N.measurePreserving_comp_perm (π p)).measurable hQ
  have hint : ∀ p s, Integrable (fun y => Q.indicator (fun _ => (1 : ℝ)) (y ∘ π p)
      * ‖ψ.ψ s y‖ ^ 2) := fun p s => integrable_ind ψ (hQm p) s
  have hpt : ∀ y : Pos (n + 2), E.indicator (fun _ => (1 : ℝ)) y
      ≤ ∑ p ∈ I, Q.indicator (fun _ => (1 : ℝ)) (y ∘ π p) := by
    intro y
    have h0 : ∀ p ∈ I, 0 ≤ Q.indicator (fun _ => (1 : ℝ)) (y ∘ π p) := fun p _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hy : y ∈ E
    · obtain ⟨a, b, hab, hy'⟩ := h y hy
      have hp : (a, b) ∈ I := by simp [hI, hab]
      refine le_trans ?_ (Finset.single_le_sum h0 hp)
      have := hπ (a, b) hab
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hy' _ this.1 this.2)]
    · rw [Set.indicator_of_notMem hy]
      exact Finset.sum_nonneg h0
  have h1 : avg (E.indicator fun _ => (1 : ℝ)) ψ.ψ
      ≤ ∑ p ∈ I, avg (fun y => Q.indicator (fun _ => (1 : ℝ)) (y ∘ π p)) ψ.ψ := by
    unfold avg
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← integral_finsetSum _ fun p _ => hint p s]
    refine integral_mono (integrable_ind ψ hE s) (integrable_finsetSum _ fun p _ => hint p s)
      fun y => ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hpt y) (sq_nonneg _)
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun p _ => avg_ind_perm ψ Q (π p), Finset.sum_const, nsmul_eq_mul]
  have hc : I.card = (n + 2) * (n + 1) := by
    rw [hI, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have : (n + 2) * (n + 2) = (n + 2) * (n + 1) + (n + 2) := by ring
    omega
  rw [hc]
  push_cast
  ring

/-- The projection onto a symmetric event: it is a contraction, and its expectation is the
probability of the event. -/
lemma mulOp_ind {n : ℕ} {E : Set (Pos n)} (hE : MeasurableSet E)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, (x ∘ π ∈ E ↔ x ∈ E)) :
    ∃ A : Sec n →L[ℂ] Sec n, (∀ b, ‖A b‖ ≤ ‖b‖) ∧
      (∀ b, inner ℂ b (A b) = ((avg (E.indicator fun _ => (1 : ℝ)) (wf b) : ℝ) : ℂ)) ∧
      ∀ b, ‖A b‖ ^ 2 = avg (E.indicator fun _ => (1 : ℝ)) (wf b) := by
  set F : Pos n → ℂ := E.indicator fun _ => (1 : ℂ) with hF
  have hm : Measurable F := measurable_const.indicator hE
  have hC : ∀ x, ‖F x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [hF, hx]
  have hsym : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x := by
    intro π x
    by_cases hx : x ∈ E
    · simp [hF, hx, (hs π x).2 hx]
    · simp [hF, hx, mt (hs π x).1 hx]
  obtain ⟨hA, hnorm⟩ := isMul_mulOp hm hC hsym
  set A : Sec n →L[ℂ] Sec n := mulOp F
  have hinner : ∀ b : Sec n, inner ℂ b (A b)
      = ((avg (E.indicator fun _ => (1 : ℝ)) (wf b) : ℝ) : ℂ) := by
    intro b
    rw [Submodule.coe_inner, PiLp.inner_apply]
    unfold avg
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hA b s] with x hx
    rw [hx, RCLike.inner_apply]
    show F x * wf b s x * conj (wf b s x)
      = ((E.indicator (fun _ => (1 : ℝ)) x * ‖wf b s x‖ ^ 2 : ℝ) : ℂ)
    rw [mul_assoc, Complex.mul_conj']
    by_cases hx' : x ∈ E <;> simp [hF, hx']
  refine ⟨A, fun b => ?_, hinner, fun b => ?_⟩
  · exact (A.le_opNorm b).trans (by
      have : ‖A‖ ≤ 1 := hnorm.trans (by norm_num)
      exact (mul_le_mul_of_nonneg_right this (norm_nonneg b)).trans_eq (one_mul _))
  have hsq : ‖A b‖ ^ 2 = avg (E.indicator fun _ => (1 : ℝ)) (wf b) := by
    have h1 : avg (E.indicator fun _ => (1 : ℝ)) (wf b) = avg (fun _ => 1) (wf (A b)) := by
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
      filter_upwards [hA b s] with x hx
      have : wf (A b) s x = F x * wf b s x := hx
      rw [this]
      by_cases hx' : x ∈ E <;> simp [hF, hx']
    rw [h1, avg_one]
  exact hsq

end Results.Wall.IsolatedAux
