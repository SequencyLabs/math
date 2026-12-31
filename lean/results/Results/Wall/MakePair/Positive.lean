import Results.Wall.MakePair.Slice

/-! Package A39: the positivity (7.3), integrated over `(x, c)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State L2Spin AntisymL2 coulomb energy)

noncomputable section

namespace Results.Wall.MakePairAux

variable {n r : ℕ}

/-- The sum over the labels, the two spins of the pair separately. -/
theorem sum_lab (F : Lab r n → ℝ) :
    ∑ l, F l = ∑ i : Fin r, ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ s : Spin n,
      F (i, Fin.cons σ₁ (Fin.cons σ₂ s)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ (m : ℕ) (f : Spin (m + 1) → ℝ),
      ∑ t, f t = ∑ σ : Fin 2, ∑ s : Spin m, f (Fin.cons σ s) := by
    intro m f
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin 2).sum_comp f, Fintype.sum_prod_type]
    rfl
  rw [h (n + 1) fun t => F (i, t)]
  exact Finset.sum_congr rfl fun σ₁ _ => h n fun t => F (i, Fin.cons σ₁ t)

/-- An inequality between sums of integrals over `y`, for a.e. `(x, c)`, can be integrated. -/
theorem integrate_le {ι : Type*} [Fintype ι] (F G : ι → Pos (n + 2) → ℝ)
    (hF : ∀ k, Integrable (F k)) (hG : ∀ k, Integrable (G k))
    (h : ∀ᵐ p : E3 × E3, ∑ k, ∫ y : Pos n, F k (Fin.cons p.1 (Fin.cons p.2 y))
      ≤ ∑ k, ∫ y : Pos n, G k (Fin.cons p.1 (Fin.cons p.2 y))) :
    ∑ k, ∫ z, F k z ≤ ∑ k, ∫ z, G k z := by
  have i1 := fun k => (fubini2 (hF k)).2.1
  have i2 := fun k => (fubini2 (hG k)).2.1
  simp only [← fun k => (fubini2 (hF k)).2.2, ← fun k => (fubini2 (hG k)).2.2]
  rw [← integral_finsetSum _ fun k _ => i1 k, ← integral_finsetSum _ fun k _ => i2 k]
  exact integral_mono_ae (integrable_finsetSum _ fun k _ => i1 k)
    (integrable_finsetSum _ fun k _ => i2 k) h

/-- The inner product on `Sec n` as an integral. -/
theorem inner_wf (a b : Sec n) :
    (inner ℂ a b : ℂ) = ∑ s, ∫ y, conj (wf a s y) * wf b s y := by
  rw [Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [RCLike.inner_apply, wf]
  exact mul_comm _ _

/-- The product of two `L²` functions, the first conjugated, is integrable. -/
theorem integrable_conj_mul {m : ℕ} {f g : Pos m → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable fun x => conj (f x) * g x := by
  have h : MemLp (fun x => conj (f x)) 2 volume :=
    MemLp.of_le hf (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => (RCLike.norm_conj (f x)).le)
  exact h.integrable_mul hg

/-- `w` as an element of the Hilbert space is antisymmetric in the spectators. -/
theorem tailAnti_toZL (w : ZState r n) :
    TailAnti (fun l => (w.toZL l : Pos (n + 2) → ℂ)) := by
  intro π i s
  have e : ∀ l, (w.toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] w.w l := fun l =>
    (w.w_memLp l).coeFn_toLp
  have mp := D69N.measurePreserving_comp_perm (liftE π)
  rw [coe_liftE] at mp
  filter_upwards [w.anti π i s, e (i, s), mp.quasiMeasurePreserving.ae (e (i, s ∘ liftP π))] with
    z h1 h2 h3
  rw [h3, h2]
  exact h1

/-- The inequality for one slice. -/
theorem slice_ineq (mol : Molecule) (E γ c C' ρ Rad : ℝ) (hρ : 0 ≤ ρ)
    (B : Sec n →L[ℂ] Sec n)
    (hpp : ∀ x₁ x₂ : E3, ‖x₁‖ ≤ 4 * ρ → ‖x₂‖ ≤ 4 * ρ → ∀ Φ : H1State n,
      c * (kinOn (Metric.ball 0 Rad) Φ + avg (fun y => cnt (Metric.ball 0 Rad) y ^ 2) Φ.ψ
          + Φ.normSq)
        ≤ energy (1 / 2) 1 mol Φ + (inner ℂ Φ.toL2 (((γ : ℂ) • B) Φ.toL2) : ℂ).re
          + avg (fun y => ∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) Φ.ψ
          - (npot cou mol x₁ + npot cou mol x₂) * Φ.normSq - E * Φ.normSq + C' * Φ.normSq)
    (x cc : E3) (Ξ : H1State n)
    (hz : ¬ (‖x‖ ≤ 2 * ρ ∧ ‖cc‖ ≤ 3 * ρ) → ∀ s, ∀ᵐ y, Ξ.ψ s y = 0) :
    c * (kinOn (Metric.ball 0 Rad) Ξ + avg (fun y => cnt (Metric.ball 0 Rad) y ^ 2) Ξ.ψ
        + Ξ.normSq)
      ≤ 1 / 2 * Ξ.kinetic + (∑ s, ∫ y, (zpot mol E x cc y + C') * ‖Ξ.ψ s y‖ ^ 2)
        + (inner ℂ Ξ.toL2 (((γ : ℂ) • B) Ξ.toL2) : ℂ).re := by
  by_cases h : ‖x‖ ≤ 2 * ρ ∧ ‖cc‖ ≤ 3 * ρ
  swap
  · have h0 := hz h
    have zero : ∀ F : Pos n → ℝ, ∀ s, ∫ y, F y * ‖Ξ.ψ s y‖ ^ 2 = 0 := by
      intro F s
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0 s] with y hy
      simp [hy]
    have hav : ∀ F : Pos n → ℝ, avg F Ξ.ψ = 0 := fun F =>
      Finset.sum_eq_zero fun s _ => zero F s
    have hN : Ξ.normSq = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simpa using zero (fun _ => 1) s
    have h00 : ‖(0 : E3)‖ ≤ 4 * ρ := by
      rw [norm_zero]
      linarith
    refine (hpp 0 0 h00 h00 Ξ).trans (le_of_eq ?_)
    have hpot : Ξ.potential mol = 0 := Finset.sum_eq_zero fun s _ => zero _ s
    have hsum : ∑ s, ∫ y, (zpot mol E x cc y + C') * ‖Ξ.ψ s y‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun s _ => zero _ s
    simp only [energy, hpot, hsum, hav, hN]
    ring
  · have hx : ‖(1 / 2 : ℝ) • x‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [h.1]
    have n1 : ‖cc + (1 / 2 : ℝ) • x‖ ≤ 4 * ρ :=
      (norm_add_le _ _).trans (by linarith [h.2])
    have n2 : ‖cc - (1 / 2 : ℝ) • x‖ ≤ 4 * ρ :=
      (norm_sub_le _ _).trans (by linarith [h.2])
    set x₁ := cc + (1 / 2 : ℝ) • x with h1
    set x₂ := cc - (1 / 2 : ℝ) • x with h2
    refine (hpp x₁ x₂ n1 n2 Ξ).trans (le_of_eq ?_)
    have icou : ∀ (x₀ : E3) (i : Fin n) (s : Spin n),
        Integrable fun y => cou (x₀ - y i) * ‖Ξ.ψ s y‖ ^ 2 := by
      intro x₀ i s
      refine ((Ξ.coulomb_integrable s).1 i x₀).congr (Eventually.of_forall fun y => ?_)
      simp only [cou, norm_sub_rev (y i)]
      ring
    have ipot : ∀ s, Integrable fun y =>
        (∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) * ‖Ξ.ψ s y‖ ^ 2 := by
      intro s
      simp only [Finset.sum_mul, add_mul]
      exact integrable_finsetSum _ fun i _ => (icou x₁ i s).add (icou x₂ i s)
    have iC : ∀ s, Integrable fun y => coulomb mol n y * ‖Ξ.ψ s y‖ ^ 2 := fun s =>
      D69N.H1State.integrable_coulomb_mul mol Ξ s
    have isq : ∀ s, Integrable fun y => ‖Ξ.ψ s y‖ ^ 2 := fun s => integrable_sq (Ξ.ψ_memLp s)
    have key : ∀ s, ∫ y, (zpot mol E x cc y + C') * ‖Ξ.ψ s y‖ ^ 2
        = (∫ y, coulomb mol n y * ‖Ξ.ψ s y‖ ^ 2)
          + (∫ y, (∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) * ‖Ξ.ψ s y‖ ^ 2)
          + (C' - E - npot cou mol x₁ - npot cou mol x₂) * ∫ y, ‖Ξ.ψ s y‖ ^ 2 := by
      intro s
      have e : ∀ y : Pos n, (zpot mol E x cc y + C') * ‖Ξ.ψ s y‖ ^ 2
          = coulomb mol n y * ‖Ξ.ψ s y‖ ^ 2
            + (∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) * ‖Ξ.ψ s y‖ ^ 2
            + (C' - E - npot cou mol x₁ - npot cou mol x₂) * ‖Ξ.ψ s y‖ ^ 2 := by
        intro y
        simp only [zpot, wpot, ← h1, ← h2]
        ring
      simp only [e]
      have iA : Integrable fun y => coulomb mol n y * ‖Ξ.ψ s y‖ ^ 2
          + (∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) * ‖Ξ.ψ s y‖ ^ 2 := (iC s).add (ipot s)
      rw [integral_add iA ((isq s).const_mul _),
        integral_add (iC s) (ipot s), integral_const_mul]
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold energy D69N.H1State.potential avg D69N.H1State.normSq
    ring

end Results.Wall.MakePairAux
