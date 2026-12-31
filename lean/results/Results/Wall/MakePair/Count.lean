import Results.Wall.MakePair.Geom

/-! Package A39: an antisymmetric function puts each ordered pair of electrons into `U` with the
same weight. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn)

noncomputable section

namespace Results.Wall.MakePairAux

variable {n : ℕ}

/-- The indicator of "electrons `i` and `k` are in `U`". -/
def both (U : Set E3) {m : ℕ} (i k : Fin m) (x : Pos m) : ℝ :=
  U.indicator (fun _ => (1 : ℝ)) (x i) * U.indicator (fun _ => (1 : ℝ)) (x k)

/-- `both` times `|ψ|²` is integrable. -/
theorem integrable_both {U : Set E3} (hU : MeasurableSet U) {m : ℕ} (i k : Fin m)
    {ψ : Pos m → ℂ} (hψ : MemLp ψ 2 volume) : Integrable fun x => both U i k x * ‖ψ x‖ ^ 2 := by
  have h1 : ∀ i : Fin m, Measurable fun x : Pos m => U.indicator (fun _ => (1 : ℝ)) (x i) :=
    fun i => (measurable_const.indicator hU).comp (measurable_pi_apply i)
  have h2 : ∀ y : E3, |U.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
    intro y
    by_cases h : y ∈ U <;> simp [h]
  refine integrable_bdd_sq (F := both U i k) ((h1 i).mul (h1 k)) (C := 1) (fun x => ?_) hψ
  rw [both, abs_mul]
  exact (mul_le_mul (h2 _) (h2 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Every ordered pair has the weight of the pair `(0, 1)`. -/
theorem both_perm (Φ : Wavefn (n + 2))
    (ha : ∀ (π : Equiv.Perm (Fin (n + 2))) (s : Spin (n + 2)),
      ∀ᵐ x : Pos (n + 2), Φ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ s x)
    (U : Set E3) {i k : Fin (n + 2)} (hik : i ≠ k) :
    ∑ s, ∫ x, both U i k x * ‖Φ s x‖ ^ 2 = ∑ s, ∫ x, both U 0 1 x * ‖Φ s x‖ ^ 2 := by
  set σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i with hσ
  have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (n + 1))
  have hk : σ k ≠ 0 := by
    intro h
    have : σ k = σ i := by rw [h, hσ, Equiv.swap_apply_right]
    exact hik (σ.injective this).symm
  set π : Equiv.Perm (Fin (n + 2)) := σ * Equiv.swap 1 (σ k) with hπ
  have p0 : π 0 = i := by
    rw [hπ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h10.symm hk.symm, hσ,
      Equiv.swap_apply_left]
  have p1 : π 1 = k := by
    rw [hπ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσ, Equiv.swap_apply_self]
  have key : ∀ s, ∫ x, both U i k x * ‖Φ s x‖ ^ 2
      = ∫ x, both U 0 1 x * ‖Φ (s ∘ π) x‖ ^ 2 := by
    intro s
    have mp := D69N.measurePreserving_comp_perm π
    have me : MeasurableEmbedding (fun x : Pos (n + 2) => x ∘ π) :=
      (MeasurableEquiv.arrowCongr' π.symm (MeasurableEquiv.refl E3)).measurableEmbedding
    rw [← mp.integral_comp me (fun x => both U 0 1 x * ‖Φ (s ∘ π) x‖ ^ 2)]
    refine integral_congr_ae ?_
    filter_upwards [ha π s] with x hx
    have e : both U 0 1 (x ∘ π) = both U i k x := by
      simp only [both, Function.comp_apply, p0, p1]
    have hs : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [e, hx, norm_mul, hs, one_mul]
  simp only [key]
  exact (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))).sum_comp
    fun s => ∫ x, both U 0 1 x * ‖Φ s x‖ ^ 2

/-- `(n+2)(n+1) ∫_{x₀,x₁ ∈ U} |Φ|² ≤ ⟨n_U²⟩`. -/
theorem count_pairs (Φ : Wavefn (n + 2)) (hm : ∀ s, MemLp (Φ s) 2 volume)
    (ha : ∀ (π : Equiv.Perm (Fin (n + 2))) (s : Spin (n + 2)),
      ∀ᵐ x : Pos (n + 2), Φ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ s x)
    {U : Set E3} (hU : MeasurableSet U) :
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * ∑ s, ∫ x in {x : Pos (n + 2) | x 0 ∈ U ∧ x 1 ∈ U},
        ‖Φ s x‖ ^ 2 ≤ avg (fun x => cnt U x ^ 2) Φ := by
  set B : ℝ := ∑ s, ∫ x, both U 0 1 x * ‖Φ s x‖ ^ 2 with hB
  have e0 : ∑ s, ∫ x in {x : Pos (n + 2) | x 0 ∈ U ∧ x 1 ∈ U}, ‖Φ s x‖ ^ 2 = B := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hS : MeasurableSet {x : Pos (n + 2) | x 0 ∈ U ∧ x 1 ∈ U} :=
      (measurable_pi_apply 0 hU).inter (measurable_pi_apply 1 hU)
    rw [← integral_indicator hS]
    congr 1
    funext x
    by_cases h0 : x 0 ∈ U <;> by_cases h1 : x 1 ∈ U <;> simp [both, h0, h1]
  have e1 : avg (fun x => cnt U x ^ 2) Φ
      = ∑ i, ∑ k, ∑ s, ∫ x, both U i k x * ‖Φ s x‖ ^ 2 := by
    have : ∀ s, ∫ x, cnt U x ^ 2 * ‖Φ s x‖ ^ 2
        = ∑ i, ∑ k, ∫ x, both U i k x * ‖Φ s x‖ ^ 2 := by
      intro s
      have e : ∀ x : Pos (n + 2), cnt U x ^ 2 * ‖Φ s x‖ ^ 2
          = ∑ i, ∑ k, both U i k x * ‖Φ s x‖ ^ 2 := by
        intro x
        rw [cnt, sq, Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      simp only [e]
      rw [integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun k _ => integrable_both hU i k (hm s)]
      exact Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun k _ => integrable_both hU i k (hm s)
    unfold avg
    simp only [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h0 : ∀ i k : Fin (n + 2), 0 ≤ ∑ s, ∫ x, both U i k x * ‖Φ s x‖ ^ 2 := by
    intro i k
    refine Finset.sum_nonneg fun s _ => integral_nonneg fun x => ?_
    refine mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _) <;>
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : ∀ i : Fin (n + 2),
      ((n : ℝ) + 1) * B ≤ ∑ k, ∑ s, ∫ x, both U i k x * ‖Φ s x‖ ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have e : ∑ k ∈ Finset.univ.erase i, ∑ s, ∫ x, both U i k x * ‖Φ s x‖ ^ 2
        = ∑ _k ∈ Finset.univ.erase i, B :=
      Finset.sum_congr rfl fun k hk =>
        both_perm Φ ha U (Finset.ne_of_mem_erase hk).symm
    rw [e, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    have : n + 2 - 1 = n + 1 := by omega
    rw [this, nsmul_eq_mul]
    push_cast
    exact le_add_of_nonneg_left (h0 i i)
  rw [e0, e1]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  rw [mul_assoc]
  exact h2

end Results.Wall.MakePairAux
