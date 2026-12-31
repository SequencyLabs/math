import Results.Wall.Slices

/-! Symmetry of the electrons and Fubini for fields `x ↦ a(x)Ψ` and `x ↦ ∇a(x)Ψ`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.LocalBounds

variable {n : ℕ}

/-! ### Integrability -/

/-- A bounded measurable weight times `|f|²` is integrable if `f` is in `L²`. -/
theorem integrable_weight {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) {w : α → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) : Integrable (fun x => w x * ‖f x‖ ^ 2) μ :=
  ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).bdd_mul
    hw.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC x))

/-! ### Symmetry -/

/-- A permutation of the electrons does not change an average in an antisymmetric state. -/
theorem avg_comp_perm (Φ : H1State n) (π : Equiv.Perm (Fin n)) (F : Pos n → ℝ) :
    avg (fun x => F (x ∘ π)) Φ.ψ = avg F Φ.ψ := by
  have hsign : ∀ s x, ‖Φ.ψ s x‖ = ‖Φ.ψ (s ∘ π) (x ∘ π)‖ := by
    intro s x
    rw [Φ.antisymm π s x, norm_mul]
    have : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [this, one_mul]
  have hs : ∀ s, ∫ x, F (x ∘ π) * ‖Φ.ψ s x‖ ^ 2 = ∫ y, F y * ‖Φ.ψ (s ∘ π) y‖ ^ 2 := by
    intro s
    have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) π).symm.integral_comp'
      (fun y => F y * ‖Φ.ψ (s ∘ π) y‖ ^ 2)
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show F (x ∘ π) * ‖Φ.ψ s x‖ ^ 2 = F (x ∘ π) * ‖Φ.ψ (s ∘ π) (x ∘ π)‖ ^ 2
    rw [hsign s x]
  unfold avg
  simp only [hs]
  exact Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2)))
    (fun s => ∫ y, F y * ‖Φ.ψ s y‖ ^ 2)

/-- Averages are additive over finitely many bounded measurable functions. -/
theorem avg_sum {ι : Type*} (t : Finset ι) (Φ : H1State n) (F : ι → Pos n → ℝ)
    (hF : ∀ i, Measurable (F i)) {C : ℝ} (hC : ∀ i x, |F i x| ≤ C) :
    avg (fun x => ∑ i ∈ t, F i x) Φ.ψ = ∑ i ∈ t, avg (F i) Φ.ψ := by
  unfold avg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_finsetSum _ fun i _ => integrable_weight (Φ.ψ_memLp s) (hF i) (hC i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Finset.sum_mul _ _ _

/-- A one-body average is `n + 1` times the average over the first electron. -/
theorem avg_one_body (Φ : H1State (n + 1)) {f : E3 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    avg (fun x => ∑ i, f (x i)) Φ.ψ = ((n : ℝ) + 1) * avg (fun x => f (x 0)) Φ.ψ := by
  rw [avg_sum Finset.univ Φ (fun i x => f (x i)) (fun i => hf.comp (measurable_pi_apply i))
    (C := C) (fun i x => hC _)]
  have h : ∀ i : Fin (n + 1), avg (fun x => f (x i)) Φ.ψ = avg (fun x => f (x 0)) Φ.ψ := by
    intro i
    rw [← avg_comp_perm Φ (Equiv.swap 0 i) (fun x => f (x 0))]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- A two-body average is `n + 1` times the average over the pairs with the first electron. -/
theorem avg_two_body (Φ : H1State (n + 1)) {f : E3 → E3 → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hC : ∀ x y, |f x y| ≤ C) :
    avg (fun x => ∑ i, ∑ j with j ≠ i, f (x i) (x j)) Φ.ψ
      = ((n : ℝ) + 1) * avg (fun x => ∑ j : Fin n, f (x 0) (x j.succ)) Φ.ψ := by
  set g : Pos (n + 1) → ℝ := fun x => ∑ j : Fin n, f (x 0) (x j.succ) with hg
  have hpair : ∀ i j : Fin (n + 1), Measurable fun x : Pos (n + 1) => f (x i) (x j) :=
    fun i j => by
      have h : Measurable fun x : Pos (n + 1) => (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hf.comp h
  have hgm : Measurable g := Finset.measurable_sum _ fun j _ => hpair 0 j.succ
  have hgC : ∀ x, |g x| ≤ (n : ℝ) * C := by
    intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hC (x 0) (x j.succ)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsplit : ∀ (i : Fin (n + 1)) (x : Pos (n + 1)),
      ∑ j with j ≠ i, f (x i) (x j) = g (x ∘ Equiv.swap 0 i) := by
    intro i x
    have h1 : g (x ∘ Equiv.swap 0 i)
        = ∑ j : Fin n, f (x i) (x (Equiv.swap 0 i j.succ)) := by
      simp only [hg, Function.comp_apply, Equiv.swap_apply_left]
    have h2 : ∑ k : Fin (n + 1), (if k ≠ i then f (x i) (x k) else 0)
        = ∑ k : Fin (n + 1), (if Equiv.swap 0 i k ≠ i then f (x i) (x (Equiv.swap 0 i k))
            else 0) :=
      (Equiv.sum_comp (Equiv.swap 0 i)
        (fun k => if k ≠ i then f (x i) (x k) else 0)).symm
    have h3 : ∀ k : Fin (n + 1), Equiv.swap 0 i k ≠ i ↔ k ≠ 0 := by
      intro k
      refine not_congr ⟨fun h => ?_, fun h => by rw [h, Equiv.swap_apply_left]⟩
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
    rw [h1, Finset.sum_filter, h2, Fin.sum_univ_succ]
    simp only [h3, ne_eq, not_true_eq_false, ite_false, zero_add, Fin.succ_ne_zero,
      not_false_eq_true, ite_true]
  have e : (fun x : Pos (n + 1) => ∑ i, ∑ j with j ≠ i, f (x i) (x j))
      = fun x => ∑ i, g (x ∘ Equiv.swap 0 i) := by
    funext x
    exact Finset.sum_congr rfl fun i _ => hsplit i x
  rw [e, avg_sum Finset.univ Φ (fun i x => g (x ∘ Equiv.swap 0 i))
    (fun i => hgm.comp (D69N.measurePreserving_comp_perm (Equiv.swap 0 i)).measurable)
    (C := (n : ℝ) * C) (fun i x => hgC _)]
  rw [Finset.sum_congr rfl fun i _ => avg_comp_perm Φ (Equiv.swap 0 i) g, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Fubini -/

/-- Integration over the first electron and then over the others. -/
theorem integral_cons {F : Pos (n + 1) → ℝ} (hF : Integrable F) :
    Integrable (fun x : E3 => ∫ y : Pos n, F (Fin.cons x y)) ∧
      ∫ x : E3, ∫ y : Pos n, F (Fin.cons x y) = ∫ z, F z := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have hG : Integrable (fun p : E3 × Pos n => F (Fin.cons p.1 p.2)) (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_zero']
  refine ⟨hG.integral_prod_left, ?_⟩
  rw [← hmp.integral_comp' F, Measure.volume_eq_prod,
    integral_prod _ (by
      refine hG.congr (Eventually.of_forall fun p => ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_zero'])]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_zero']

/-- A property of almost every configuration holds for almost every first electron and almost
every position of the others. -/
theorem ae_cons {p : Pos (n + 1) → Prop} (h : ∀ᵐ z, p z) :
    ∀ᵐ x : E3, ∀ᵐ y : Pos n, p (Fin.cons x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have h1 := hmp.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h1
  refine (Measure.ae_ae_of_ae_prod h1).mono fun x hx => hx.mono fun y hy => ?_
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_zero'] using hy

/-- The squared norm of an element of `Sec n` through its representative. -/
theorem norm_sq_sec (a : Sec n) : ‖a‖ ^ 2 = ∑ s, ∫ y, ‖wf a s y‖ ^ 2 := by
  have h : ‖a‖ ^ 2 = ∑ s, ‖(a : L2Spin n) s‖ ^ 2 := by
    rw [← PiLp.norm_sq_eq_of_L2]
    rfl
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 : (‖(a : L2Spin n) s‖ : ℝ) ^ 2 = (inner ℂ ((a : L2Spin n) s) ((a : L2Spin n) s)).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2, L2.inner_def,
    show (∫ y, inner ℂ (((a : L2Spin n) s : Pos n → ℂ) y) (((a : L2Spin n) s : Pos n → ℂ) y))
      = ∫ y, ((‖wf a s y‖ ^ 2 : ℝ) : ℂ) from
      integral_congr_ae (Eventually.of_forall fun y => by
        simp only [wf, inner_self_eq_norm_sq_to_K]
        norm_cast),
    integral_complex_ofReal, Complex.ofReal_re]

/-- **Fubini for a field.**  If `v σ x` is `√(n+1) f((x,σ), ·)`, then the weighted integral of
`‖v σ x‖²` is `n + 1` times the integral of `|f|²` with the weight on the first electron. -/
theorem sum_integral_field (v : Fin 2 → E3 → Sec n) (f : Wavefn (n + 1))
    (hf : ∀ s, MemLp (f s) 2 volume)
    (hv : ∀ σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (v σ x) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * f (Fin.cons σ s) (Fin.cons x y))
    {w : E3 → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    ∑ σ, ∫ x, w x * ‖v σ x‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin (n + 1), ∫ z, w (z 0) * ‖f s z‖ ^ 2 := by
  have hI : ∀ s : Spin (n + 1), Integrable fun z : Pos (n + 1) => w (z 0) * ‖f s z‖ ^ 2 :=
    fun s => integrable_weight (hf s) (hw.comp (measurable_pi_apply 0)) fun z => hC _
  have hσ : ∀ σ, ∫ x, w x * ‖v σ x‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ z, w (z 0) * ‖f (Fin.cons σ s) z‖ ^ 2 := by
    intro σ
    have hae : ∀ᵐ x : E3, w x * ‖v σ x‖ ^ 2
        = ((n : ℝ) + 1) * ∑ s : Spin n,
            ∫ y : Pos n, w x * ‖f (Fin.cons σ s) (Fin.cons x y)‖ ^ 2 := by
      have h := ae_all_iff.2 (hv σ)
      filter_upwards [h] with x hx
      rw [norm_sq_sec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ((hx s).mono fun y hy => ?_)
      simp only
      rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    have hc : ∀ s : Spin n,
        Integrable (fun x : E3 => ∫ y : Pos n, w x * ‖f (Fin.cons σ s) (Fin.cons x y)‖ ^ 2) ∧
          ∫ x : E3, ∫ y : Pos n, w x * ‖f (Fin.cons σ s) (Fin.cons x y)‖ ^ 2
            = ∫ z, w (z 0) * ‖f (Fin.cons σ s) z‖ ^ 2 := by
      intro s
      have h := integral_cons (hI (Fin.cons σ s))
      simpa only [Fin.cons_zero] using h
    rw [integral_congr_ae hae, integral_const_mul, integral_finsetSum _ fun s _ => (hc s).1]
    congr 1
    exact Finset.sum_congr rfl fun s _ => (hc s).2
  rw [Finset.sum_congr rfl fun σ _ => hσ σ, ← Finset.mul_sum]
  congr 1
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp, Fintype.sum_prod_type]
  rfl

end Results.Wall.LocalBounds
