import Results.Wall.Insertion.Op
import Results.Wall.Hole

/-! Package A26, part 4: kinetic and potential energy of the trial state. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin HasWeakPartial IsTestFunction
  IsFormWeight)

noncomputable section

namespace Results.Wall.Insertion

variable {n : ℕ} (d : Data n)

/-! ### Relabelling the terms -/

/-- Relabelling spins and positions does not change the sum of the integrals. -/
theorem sum_integral_perm {m : ℕ} (π : Equiv.Perm (Fin m)) (F : Spin m → Pos m → ℝ) :
    ∑ s, ∫ x, F (s ∘ π) (x ∘ π) = ∑ s, ∫ x, F s x := by
  have h1 : ∀ s : Spin m, ∫ x, F (s ∘ π) (x ∘ π) = ∫ x, F (s ∘ π) x := fun s =>
    (D69N.measurePreserving_comp_perm π).integral_comp
      (D69N.permHomeomorph π).measurableEmbedding (F (s ∘ π))
  have e : ∀ G : Spin m → ℝ, ∑ s, G (s ∘ π) = ∑ s, G s := fun G => by
    refine Fintype.sum_bijective (fun s => s ∘ π) (Function.bijective_iff_has_inverse.2
      ⟨fun s => s ∘ π.symm, fun s => ?_, fun s => ?_⟩) _ _ (fun _ => rfl)
    · funext k
      simp
    · funext k
      simp
  rw [Finset.sum_congr rfl fun s _ => h1 s]
  exact e fun s => ∫ x, F s x

/-- The derivative of a term is that of the first term at permuted electrons. -/
theorem DT_cycle (i k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) (x : Pos (n + 1)) :
    d.DT i k a s x
      = d.DT 0 (i.cycleRange k) a (s ∘ i.cycleRange.symm) (x ∘ i.cycleRange.symm) := by
  have h1 : ∀ {α : Type} (z : Fin (n + 1) → α),
      (z ∘ i.cycleRange.symm) ∘ (0 : Fin (n + 1)).succAbove = z ∘ i.succAbove := by
    intro α z
    funext j
    simp [Fin.cycleRange_symm_succ]
  rcases eq_or_ne k i with rfl | hk
  · rw [Fin.cycleRange_self, DT_self, DT_self, h1 s, h1 x]
    simp [Fin.cycleRange_symm_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    have h2 : i.cycleRange (i.succAbove j) = (0 : Fin (n + 1)).succAbove j := by
      rw [Fin.zero_succAbove, Fin.cycleRange_succAbove]
    rw [h2, DT_succAbove, DT_succAbove, h1 s, h1 x]
    simp [Fin.cycleRange_symm_zero]

/-! ### The kinetic energy -/

/-- The integrability of a bounded coefficient times a square. -/
theorem integrable_alpha {m : ℕ} {α : E3 → ℝ} (hm : Measurable α) (h0 : ∀ x, 0 ≤ α x)
    (h1 : ∀ x, α x ≤ 1) (k : Fin m) {f : Pos m → ℂ} (hf : MemLp f 2 volume) :
    Integrable fun x : Pos m => α (x k) / 2 * ‖f x‖ ^ 2 := by
  refine Integrable.bdd_mul (c := 1)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    ((hm.comp (measurable_pi_apply k)).div_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by linarith [h0 (x k)])]
  linarith [h1 (x k)]

/-- The squares of the derivatives of `b`. -/
theorem integrable_dβ (σ : Fin 2) (a : Fin 3) : Integrable fun y => ‖d.dβ σ a y‖ ^ 2 := by
  have h : MemLp (fun y => d.dβ σ a y) 2 volume :=
    Continuous.memLp_of_hasCompactSupport
      (((β_smooth d σ).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((β_compact d σ).fderiv_apply ℝ _)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

/-- `|b|²` is integrable. -/
theorem integrable_b : Integrable fun y => ‖d.b y‖ ^ 2 := by
  have h : MemLp d.b 2 volume :=
    Continuous.memLp_of_hasCompactSupport d.smooth.continuous d.compact
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

/-- The kinetic energy of the first term. -/
theorem kin_T_zero {α : E3 → ℝ} (_hm : Measurable α) (h0 : ∀ x, 0 ≤ α x) (h1 : ∀ x, α x ≤ 1)
    (hb : ∫ y, ‖d.b y‖ ^ 2 = 1) (hw : d.w.normSq = 1) :
    ∑ s, ∑ k, ∑ a, ∫ x, α (x k) / 2 * ‖d.DT 0 k a s x‖ ^ 2
      ≤ (∑ a, ∫ y, ‖d.dβ 0 a y‖ ^ 2) / 2 + Hole.kin α d.w := by
  have hz : ∀ {β : Type} (c : β) (z : Fin n → β),
      (Fin.cons c z : Fin (n + 1) → β) ∘ (0 : Fin (n + 1)).succAbove = z := by
    intro β c z
    funext j
    simp
  have hsplit : ∀ (σ : Fin 2) (s : Spin n), ∑ k, ∑ a, ∫ x,
        α (x k) / 2 * ‖d.DT 0 k a (Fin.cons σ s) x‖ ^ 2
      = (∑ a, ∫ p : E3 × Pos n, (α p.1 / 2 * ‖d.dβ σ a p.1‖ ^ 2) * ‖d.w.ψ s p.2‖ ^ 2
            ∂(volume.prod volume))
        + ∑ j, ∑ a, ∫ p : E3 × Pos n, ‖d.β σ p.1‖ ^ 2 * (α (p.2 j) / 2 * ‖d.w.grad j a s p.2‖ ^ 2)
            ∂(volume.prod volume) := by
    intro σ s
    rw [Fin.sum_univ_succ]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_cons]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [DT_self, hz, Fin.cons_zero, norm_mul, mul_pow]
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      rw [integral_cons]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have e := DT_succAbove d 0 j a (Fin.cons σ s) (Fin.cons p.1 p.2)
      simp only [hz] at e
      simp only [Fin.zero_succAbove, Fin.cons_zero] at e
      simp only [e, Fin.cons_succ, norm_mul, mul_pow]
      ring
  have hβ1 : d.β 1 = 0 := rfl
  have hdβ1 : ∀ a y, d.dβ 1 a y = 0 := fun a y => by simp [Data.dβ, hβ1]
  have hβ0 : d.β 0 = d.b := rfl
  have hwsum : ∑ s, ∫ x, ‖d.w.ψ s x‖ ^ 2 = 1 := hw
  rw [sum_spin_cons, Fin.sum_univ_two]
  simp only [hsplit, hβ1, hdβ1, hβ0, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, integral_zero, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · have key : ∀ (a : Fin 3) (s : Spin n),
        ∫ p : E3 × Pos n, (α p.1 / 2 * ‖d.dβ 0 a p.1‖ ^ 2) * ‖d.w.ψ s p.2‖ ^ 2
          ∂(volume.prod volume)
        ≤ (∫ y, ‖d.dβ 0 a y‖ ^ 2) / 2 * ∫ x, ‖d.w.ψ s x‖ ^ 2 := by
      intro a s
      rw [integral_prod_mul (fun y => α y / 2 * ‖d.dβ 0 a y‖ ^ 2) fun x => ‖d.w.ψ s x‖ ^ 2]
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => sq_nonneg _)
      rw [← integral_div]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
        mul_nonneg (by linarith [h0 y]) (sq_nonneg _)) ((integrable_dβ d 0 a).div_const 2)
        (Eventually.of_forall fun y => ?_)
      have := mul_le_mul_of_nonneg_right (h1 y) (sq_nonneg ‖d.dβ 0 a y‖)
      dsimp only
      linarith
    refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => key a s).trans
      (le_of_eq ?_)
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hwsum, mul_one]
    rw [Finset.sum_div]
  · unfold Hole.kin
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [integral_prod_mul (fun y => ‖d.b y‖ ^ 2)
      fun x => α (x j) / 2 * ‖d.w.grad j a s x‖ ^ 2, hb, one_mul]

/-- The kinetic energy of the trial state. -/
theorem kin_state {α : E3 → ℝ} (hm : Measurable α) (h0 : ∀ x, 0 ≤ α x) (h1 : ∀ x, α x ≤ 1)
    (hb : ∫ y, ‖d.b y‖ ^ 2 = 1) (hw : d.w.normSq = 1) :
    Hole.kin α d.state ≤ (∑ a, ∫ y, ‖d.dβ 0 a y‖ ^ 2) / 2 + Hole.kin α d.w := by
  refine le_trans (le_of_eq ?_) (kin_T_zero d hm h0 h1 hb hw)
  set K := ∑ s, ∑ k, ∑ a, ∫ x, α (x k) / 2 * ‖d.DT 0 k a s x‖ ^ 2 with hK
  have hint : ∀ (i k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)),
      Integrable fun x => α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2 := fun i k a s =>
    integrable_alpha hm h0 h1 k (memLp_DT d i k a s)
  -- all terms give the same energy
  have hterm : ∀ i : Fin (n + 1),
      ∑ s, ∑ k, ∑ a, ∫ x, α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2 = K := by
    intro i
    set π := i.cycleRange.symm with hπ
    have hF : ∀ s x, ∑ k, ∑ a, α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2
        = ∑ k, ∑ a, α ((x ∘ π) k) / 2 * ‖d.DT 0 k a (s ∘ π) (x ∘ π)‖ ^ 2 := by
      intro s x
      rw [← Equiv.sum_comp i.cycleRange
        (fun k => ∑ a, α ((x ∘ π) k) / 2 * ‖d.DT 0 k a (s ∘ π) (x ∘ π)‖ ^ 2)]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
      rw [DT_cycle d i k a s x, hπ, Function.comp_apply, Equiv.symm_apply_apply]
    have hsum : ∀ (i : Fin (n + 1)) (s : Spin (n + 1)),
        ∑ k, ∑ a, ∫ x, α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2
          = ∫ x, ∑ k, ∑ a, α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2 := by
      intro i s
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun a _ => hint i k a s]
      exact Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun a _ => hint i k a s).symm
    rw [hK]
    simp only [hsum]
    simp only [hF]
    exact sum_integral_perm π fun s x => ∑ k, ∑ a, α (x k) / 2 * ‖d.DT 0 k a s x‖ ^ 2
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hG : ∀ (s : Spin (n + 1)) (k : Fin (n + 1)) (a : Fin 3),
      ∫ x, α (x k) / 2 * ‖d.state.grad k a s x‖ ^ 2
        = ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ∫ x, α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2 := by
    intro s k a
    rw [← integral_finsetSum _ fun i _ => hint i k a s, ← integral_const_mul, state_grad]
    refine integral_congr_ae ?_
    filter_upwards [norm_G_sq d k a s] with x hx
    rw [hx, ← Finset.mul_sum]
    ring
  unfold Hole.kin
  simp only [hG, ← Finset.mul_sum]
  have hswap : ∑ s, ∑ k, ∑ a, ∑ i : Fin (n + 1), ∫ x, α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2
      = ∑ i : Fin (n + 1), ∑ s, ∑ k, ∑ a, ∫ x, α (x k) / 2 * ‖d.DT i k a s x‖ ^ 2 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-! ### The potential energy -/

/-- A symmetric function has the same mean in the trial state as in the first term. -/
theorem avg_state (V : Pos (n + 1) → ℝ) (hV : ∀ (π : Equiv.Perm (Fin (n + 1))) x, V (x ∘ π) = V x)
    (hm : AEStronglyMeasurable V volume)
    (hi : ∀ s, Integrable fun x => V x * ‖d.state.ψ s x‖ ^ 2) :
    avg V d.state.ψ = ∑ s, ∫ x, V x * ‖d.T 0 s x‖ ^ 2 := by
  have hint : ∀ (i : Fin (n + 1)) s, Integrable fun x => V x * ‖d.T i s x‖ ^ 2 := by
    intro i s
    have hmeas : AEStronglyMeasurable (fun x => V x * ‖d.T i s x‖ ^ 2) volume :=
      hm.mul ((memLp_T d i s).aestronglyMeasurable.norm.pow 2)
    refine ((hi s).norm.const_mul ((n : ℝ) + 1)).mono' hmeas (Eventually.of_forall fun x => ?_)
    have h : ‖d.T i s x‖ ^ 2 ≤ ((n : ℝ) + 1) * ‖d.state.ψ s x‖ ^ 2 := by
      rw [state_ψ, norm_Ψ_sq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      exact Finset.single_le_sum (f := fun i => ‖d.T i s x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  set I := ∑ s, ∫ x, V x * ‖d.T 0 s x‖ ^ 2 with hI
  have hterm : ∀ i : Fin (n + 1), ∑ s, ∫ x, V x * ‖d.T i s x‖ ^ 2 = I := by
    intro i
    have h : ∀ s x, V x * ‖d.T i s x‖ ^ 2
        = V (x ∘ i.cycleRange.symm)
          * ‖d.T 0 (s ∘ i.cycleRange.symm) (x ∘ i.cycleRange.symm)‖ ^ 2 := by
      intro s x
      rw [hV, ← T_cycle]
    simp only [h]
    exact sum_integral_perm i.cycleRange.symm fun s x => V x * ‖d.T 0 s x‖ ^ 2
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ∀ s, ∫ x, V x * ‖d.state.ψ s x‖ ^ 2
      = ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ∫ x, V x * ‖d.T i s x‖ ^ 2 := by
    intro s
    rw [← integral_finsetSum _ fun i _ => hint i s, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [state_ψ, norm_Ψ_sq, ← Finset.mul_sum]
    ring
  unfold avg
  simp only [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end Results.Wall.Insertion
