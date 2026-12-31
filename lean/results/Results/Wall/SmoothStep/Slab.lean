import Results.Wall.SmoothStep.L2

/-! The integral operators `G ↦ χ(x) ∫ θ(x') G(x', c, y) dx'`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos HasWeakPartial IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.SS

variable {n : ℕ}

/-- `∫ θ(x') G(x', c, y) dx'`. -/
def xint (θ : E3 → ℂ) (G : Pos (n + 1) → ℂ) (z : Pos (n + 1)) : ℂ :=
  ∫ x, θ x * G (Function.update z 0 x)

/-- `χ(x) ∫ θ(x') G(x', c, y) dx'`. -/
def ten (χ θ : E3 → ℂ) (G : Pos (n + 1) → ℂ) (z : Pos (n + 1)) : ℂ :=
  χ (z 0) * xint θ G z

/-- `F` does not depend on `x`. -/
def XFree {β : Type*} (F : Pos (n + 1) → β) : Prop := ∀ z x, F (Function.update z 0 x) = F z

/-- Lebesgue measure as a product. -/
theorem mp_cons :
    MeasurePreserving (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1)))
      (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have e : (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1)))
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm := by
    funext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  rw [e]
  exact h

/-- The product decomposition is a measurable embedding. -/
theorem me_cons :
    MeasurableEmbedding (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1))) := by
  have e : (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1)))
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm := by
    funext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  rw [e]
  exact (MeasurableEquiv.measurableEmbedding _)

/-- Measurability can be checked after `Fin.cons`. -/
theorem aesm_of_cons {β : Type*} [TopologicalSpace β] {F : Pos (n + 1) → β}
    (hF : AEStronglyMeasurable (fun p : E3 × Pos n => F (Fin.cons p.1 p.2))
      (volume.prod volume)) : AEStronglyMeasurable F volume := by
  have h := hF.comp_measurePreserving
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- `xint` on a consed point. -/
theorem xint_cons (θ : E3 → ℂ) (G : Pos (n + 1) → ℂ) (x : E3) (w : Pos n) :
    xint θ G (Fin.cons x w) = ∫ x', θ x' * G (Fin.cons x' w) := by
  simp only [xint, Fin.update_cons_zero]

/-- `ten` on a consed point. -/
theorem ten_cons (χ θ : E3 → ℂ) (G : Pos (n + 1) → ℂ) (x : E3) (w : Pos n) :
    ten χ θ G (Fin.cons x w) = χ x * ∫ x', θ x' * G (Fin.cons x' w) := by
  simp only [ten, xint_cons, Fin.cons_zero]

/-- Fubini for the first variable. -/
theorem int_cons {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (F : Pos (n + 1) → β) :
    ∫ z, F z = ∫ p : E3 × Pos n, F (Fin.cons p.1 p.2) ∂(volume.prod volume) :=
  (mp_cons.integral_comp me_cons F).symm

/-- Integrability and `Fin.cons`. -/
theorem integrable_cons {β : Type*} [NormedAddCommGroup β] {F : Pos (n + 1) → β} :
    Integrable (fun p : E3 × Pos n => F (Fin.cons p.1 p.2)) (volume.prod volume)
      ↔ Integrable F volume :=
  mp_cons.integrable_comp_emb me_cons

/-- Measurability after `Fin.cons`. -/
theorem aesm_cons {β : Type*} [TopologicalSpace β] {F : Pos (n + 1) → β}
    (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun p : E3 × Pos n => F (Fin.cons p.1 p.2)) (volume.prod volume) :=
  hF.comp_measurePreserving mp_cons

/-- The integral in `x` is measurable. -/
theorem aesm_xint {θ : E3 → ℂ} {G : Pos (n + 1) → ℂ} (hθ : AEStronglyMeasurable θ volume)
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (fun w : Pos n => ∫ x, θ x * G (Fin.cons x w)) volume := by
  have h : AEStronglyMeasurable (fun p : Pos n × E3 => θ p.2 * G (Fin.cons p.2 p.1))
      (volume.prod volume) :=
    (hθ.comp_snd (μ := (volume : Measure (Pos n)))).mul (aesm_cons hG).prod_swap
  exact h.integral_prod_right'

/-- The basic bound, with a weight `V(c, y) ≥ 0`. -/
theorem xint_sq {θ : E3 → ℂ} {G : Pos (n + 1) → ℂ} {V : Pos n → ℝ} (hθ : MemLp θ 2 volume)
    (hG : AEStronglyMeasurable G volume) (hV : AEStronglyMeasurable V volume) (hV0 : ∀ w, 0 ≤ V w)
    (hi : Integrable (fun p : E3 × Pos n => V p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)
      (volume.prod volume)) :
    Integrable (fun w => V w * ‖∫ x, θ x * G (Fin.cons x w)‖ ^ 2) ∧
      ∫ w, V w * ‖∫ x, θ x * G (Fin.cons x w)‖ ^ 2
        ≤ (∫ x, ‖θ x‖ ^ 2) * ∫ p : E3 × Pos n, V p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2
          ∂(volume.prod volume) := by
  have hT : (0 : ℝ) ≤ ∫ x, ‖θ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hb : ∀ᵐ w : Pos n, V w * ‖∫ x, θ x * G (Fin.cons x w)‖ ^ 2
      ≤ (∫ x, ‖θ x‖ ^ 2) * ∫ x, V w * ‖G (Fin.cons x w)‖ ^ 2 := by
    filter_upwards [hi.prod_left_ae, (aesm_cons hG).prod_swap.prodMk_left] with w h1 h2
    rcases eq_or_lt_of_le (hV0 w) with h | h
    · simp [← h]
    have h3 : Integrable (fun x => ‖G (Fin.cons x w)‖ ^ 2) := by
      have := h1.const_mul (V w)⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ h.ne'] using this
    have h4 : MemLp (fun x => G (Fin.cons x w)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm h2).2 h3
    have h5 : ‖∫ x, θ x * G (Fin.cons x w)‖
        ≤ Real.sqrt (∫ x, ‖θ x‖ ^ 2) * Real.sqrt (∫ x, ‖G (Fin.cons x w)‖ ^ 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul]
      exact int_norm_mul_le hθ h4
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [mul_pow, Real.sq_sqrt hT, Real.sq_sqrt (integral_nonneg fun x => by positivity)] at h6
    rw [integral_const_mul]
    calc V w * ‖∫ x, θ x * G (Fin.cons x w)‖ ^ 2
        ≤ V w * ((∫ x, ‖θ x‖ ^ 2) * ∫ x, ‖G (Fin.cons x w)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h6 (hV0 w)
      _ = _ := by ring
  have hr : Integrable (fun w => (∫ x, ‖θ x‖ ^ 2) * ∫ x, V w * ‖G (Fin.cons x w)‖ ^ 2) :=
    hi.integral_prod_right.const_mul _
  have hl : Integrable (fun w => V w * ‖∫ x, θ x * G (Fin.cons x w)‖ ^ 2) := by
    refine hr.mono' (hV.mul ((aesm_xint hθ.aestronglyMeasurable hG).norm.pow 2)) ?_
    filter_upwards [hb] with w hw
    rwa [Real.norm_of_nonneg (mul_nonneg (hV0 w) (by positivity))]
  refine ⟨hl, (integral_mono_ae hl hr hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_prod_symm _ hi]

/-- `ten χ θ G` is in `L²` with `‖ten χ θ G‖ ≤ ‖χ‖ ‖θ‖ ‖G‖`. -/
theorem ten_bound {χ θ : E3 → ℂ} {G : Pos (n + 1) → ℂ} (hχ : MemLp χ 2 volume)
    (hθ : MemLp θ 2 volume) (hG : MemLp G 2 volume) :
    MemLp (ten χ θ G) 2 volume ∧
      ∫ z, ‖ten χ θ G z‖ ^ 2
        ≤ (∫ x, ‖χ x‖ ^ 2) * (∫ x, ‖θ x‖ ^ 2) * ∫ z, ‖G z‖ ^ 2 := by
  have hi : Integrable (fun p : E3 × Pos n => (1 : ℝ) * ‖G (Fin.cons p.1 p.2)‖ ^ 2)
      (volume.prod volume) := by
    simpa only [one_mul] using integrable_cons.2 (sq_int hG)
  have hX := xint_sq (V := fun _ => 1) hθ hG.aestronglyMeasurable aestronglyMeasurable_const
    (fun _ => zero_le_one) hi
  simp only [one_mul] at hX
  rw [← int_cons (fun z => ‖G z‖ ^ 2)] at hX
  have hp : Integrable (fun p : E3 × Pos n =>
      ‖χ p.1‖ ^ 2 * ‖∫ x, θ x * G (Fin.cons x p.2)‖ ^ 2) (volume.prod volume) :=
    (sq_int hχ).mul_prod hX.1
  have e : ∀ p : E3 × Pos n, ‖ten χ θ G (Fin.cons p.1 p.2)‖ ^ 2
      = ‖χ p.1‖ ^ 2 * ‖∫ x, θ x * G (Fin.cons x p.2)‖ ^ 2 := by
    intro p
    rw [ten_cons, norm_mul, mul_pow]
  have hm : AEStronglyMeasurable (ten χ θ G) volume := by
    refine aesm_of_cons ?_
    simp only [ten_cons]
    exact hχ.aestronglyMeasurable.comp_fst.mul (aesm_xint hθ.aestronglyMeasurable
      hG.aestronglyMeasurable).comp_snd
  have hs : Integrable (fun z => ‖ten χ θ G z‖ ^ 2) := by
    refine integrable_cons.1 ?_
    simpa only [e] using hp
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hs, ?_⟩
  rw [int_cons (fun z => ‖ten χ θ G z‖ ^ 2)]
  simp only [e]
  rw [integral_prod_mul (fun x => ‖χ x‖ ^ 2) fun w : Pos n => ‖∫ x, θ x * G (Fin.cons x w)‖ ^ 2,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hX.2 (integral_nonneg fun x => by positivity)

end Results.Wall.SS
