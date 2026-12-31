import Results.Wall.Slices

/-! The kinetic energy of a region as the integral of the gradient field. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.TightAux

open SlicesAux

/-- `Σ_σ Σ_a ∫_U ‖G_a(x,σ)‖² dx` is the kinetic energy of `Φ` in `U`. -/
theorem sum_integral_grad_eq_kinOn {n : ℕ} (Φ : H1State (n + 1))
    (G : Fin 3 → E3 → Fin 2 → Sec n) (h1 : ∀ a σ, MemLp (fun x => G a x σ) 2 volume)
    (h2 : ∀ a σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (G a x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y))
    {U : Set E3} (hU : MeasurableSet U) :
    ∑ σ, ∑ a, ∫ x, U.indicator (fun _ => (1 : ℝ)) x * ‖G a x σ‖ ^ 2 = kinOn U Φ := by
  have _ := h1
  obtain ⟨H, hH⟩ : ∃ H : Spin (n + 1) → Fin 3 → Pos (n + 1) → ℝ, ∀ t a z,
      H t a z = U.indicator (fun _ => (1 : ℝ)) (z 0) * ‖Φ.grad 0 a t z‖ ^ 2 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hHi : ∀ t a, Integrable (H t a) := by
    intro t a
    have hi : Integrable fun z => ‖Φ.grad 0 a t z‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (Φ.grad_memLp 0 a t).aestronglyMeasurable).1
        (Φ.grad_memLp 0 a t)
    have hm : Measurable fun z : Pos (n + 1) => U.indicator (fun _ => (1 : ℝ)) (z 0) :=
      (measurable_const.indicator hU).comp (measurable_pi_apply 0)
    have h : Integrable fun z => U.indicator (fun _ => (1 : ℝ)) (z 0) * ‖Φ.grad 0 a t z‖ ^ 2 := by
      refine hi.bdd_mul (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      refine (norm_indicator_le_norm_self _ _).trans ?_
      simp
    rwa [← funext (hH t a)] at h
  have key : ∀ σ a, ∫ x, U.indicator (fun _ => (1 : ℝ)) x * ‖G a x σ‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ z, H (Fin.cons σ s) a z := by
    intro σ a
    have e : ∀ᵐ x : E3, U.indicator (fun _ => (1 : ℝ)) x * ‖G a x σ‖ ^ 2
        = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ y, H (Fin.cons σ s) a (Fin.cons x y) := by
      filter_upwards [ae_all_iff.2 fun s => h2 a σ s] with x hx
      rw [FieldsAux.norm_sq_sec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hx s] with y hy
      rw [hy, hH, Fin.cons_zero, ← rt, norm_rt_mul_sq]
      ring
    rw [integral_congr_ae e, integral_const_mul,
      integral_finsetSum _ fun s _ => (fubini_cons (hHi (Fin.cons σ s) a)).2.1]
    congr 1
    exact Finset.sum_congr rfl fun s _ => (fubini_cons (hHi (Fin.cons σ s) a)).2.2
  rw [kinOn_eq_first Φ hU, sum_spin_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl fun a _ => key σ a, ← Finset.mul_sum, Finset.sum_comm]
  simp only [hH]

end Results.Wall.TightAux
