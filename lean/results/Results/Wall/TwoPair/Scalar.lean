import Results.Wall.ConjField
import Results.Wall.Smear

/-! Package A15: the short repulsion as a double integral of the two-electron field. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3 Pos Spin Wavefn H1State L2Spin)

noncomputable section

namespace Results.Wall.TwoPairAux

/-! ### The kernel -/

variable (σ : Smear)

theorem g0_measurable : Measurable σ.g0 :=
  (measurable_const.div measurable_norm).sub σ.g_smooth.continuous.measurable

theorem g0_even (x : E3) : σ.g0 (-x) = σ.g0 x := by
  rw [Smear.g0, Smear.g0, norm_neg, σ.g_neg]

theorem g0_nonneg {x : E3} (hx : x ≠ 0) : 0 ≤ σ.g0 x :=
  sub_nonneg.2 (σ.g_le hx)

theorem g0_abs_le (x : E3) : |σ.g0 x| ≤ 1 / ‖x‖ + σ.g 0 := by
  have h := σ.g_bounds x
  have h0 : 0 ≤ 1 / ‖x‖ := by positivity
  rw [Smear.g0, abs_le]
  constructor <;> linarith [h.1, h.2, (σ.g_bounds 0).1]

/-- The kernel against a function of the first variable. -/
theorem integrable_g0_fst {f : E3 → ℝ} (hf : Integrable f) :
    Integrable (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * f z.1) ∧
      ∫ z : E3 × E3, σ.g0 (z.1 - z.2) * f z.1 = (∫ x, σ.g0 x) * ∫ x, f x := by
  have mp := measurePreserving_prod_sub (volume : Measure E3) (volume : Measure E3)
  have hi : Integrable (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * f z.1) := by
    have h := mp.integrable_comp_of_integrable (hf.mul_prod σ.integrable_g0)
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply]
    rw [← g0_even σ (z.2 - z.1), neg_sub, mul_comm]
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_mul_const, integral_sub_left_eq_self σ.g0 volume x]

/-- The kernel against a function of the second variable. -/
theorem integrable_g0_snd {f : E3 → ℝ} (hf : Integrable f) :
    Integrable (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * f z.2) ∧
      ∫ z : E3 × E3, σ.g0 (z.1 - z.2) * f z.2 = (∫ x, σ.g0 x) * ∫ x, f x := by
  obtain ⟨h1, h2⟩ := integrable_g0_fst σ hf
  have e : (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * f z.2)
      = fun z : E3 × E3 => σ.g0 (z.swap.1 - z.swap.2) * f z.swap.1 := by
    funext z
    rw [Prod.fst_swap, Prod.snd_swap, ← g0_even σ (z.1 - z.2), neg_sub]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod] at h1 ⊢
    exact h1.swap
  · rw [← h2, Measure.volume_eq_prod]
    exact integral_prod_swap (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * f z.1)

/-! ### Splitting off two electrons -/

/-- `((x, y), z) ↦ (x, y, z)`. -/
def cons2 (N : ℕ) : (E3 × E3) × Pos N ≃ᵐ Pos (N + 2) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl E3).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => E3) 0).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => E3) 0).symm)

theorem piSymm_apply {n : ℕ} (z : E3 × Pos n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm z
      = Fin.cons z.1 z.2 := by
  change Fin.insertNth (α := fun _ => E3) 0 z.1 z.2 = _
  rw [Fin.insertNth_zero']

theorem cons2_apply {N : ℕ} (z : (E3 × E3) × Pos N) :
    cons2 N z = Fin.cons z.1.1 (Fin.cons z.1.2 z.2) := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => E3) 0).symm
    (z.1.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => E3) 0).symm (z.1.2, z.2)) = _
  rw [piSymm_apply, piSymm_apply]

theorem mp_cons (n : ℕ) : MeasurePreserving
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
    (volume : Measure (E3 × Pos n)) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm _

theorem mp_cons2 (N : ℕ) : MeasurePreserving (cons2 N)
    (volume : Measure ((E3 × E3) × Pos N)) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (E3 × E3) × Pos N ≃ᵐ _)
      volume volume := volume_preserving_prodAssoc
  have h2 : MeasurePreserving ((MeasurableEquiv.refl E3).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => E3) 0).symm)
      (volume : Measure (E3 × E3 × Pos N)) volume :=
    (MeasurePreserving.id (volume : Measure E3)).prod (mp_cons N)
  exact h1.trans (h2.trans (mp_cons (N + 1)))

/-- An almost everywhere statement in `n + 1` positions, split into the first and the rest. -/
theorem ae_cons {n : ℕ} {P : Pos (n + 1) → Prop} (h : ∀ᵐ Y, P Y) :
    ∀ᵐ y : E3, ∀ᵐ z : Pos n, P (Fin.cons y z) := by
  have h' := (mp_cons n).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h'
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with y hy
  filter_upwards [hy] with z hz
  rwa [piSymm_apply] at hz

/-! ### The two-electron field -/

/-- `⟨a, b⟩` in terms of representatives. -/
theorem inner_wf {n : ℕ} (a b : Sec n) :
    ⟪a, b⟫_ℂ = ∑ s, ∫ x, starRingEnd ℂ (wf a s x) * wf b s x := by
  change ⟪(a : L2Spin n), (b : L2Spin n)⟫_ℂ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [wf, RCLike.inner_apply']

/-- The spins of `n + 2` electrons, split into the first two and the rest. -/
theorem sum_spin2 {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Spin (n + 2) → M) :
    ∑ S, f S = ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ s : Spin n, f (Fin.cons σ (Fin.cons τ s)) := by
  have one : ∀ {k : ℕ} (g : Spin (k + 1) → M),
      ∑ S, g S = ∑ σ : Fin 2, ∑ s : Spin k, g (Fin.cons σ s) := by
    intro k g
    rw [← Fintype.sum_prod_type']
    exact ((Fin.consEquiv fun _ : Fin (k + 1) => Fin 2).sum_comp g).symm
  rw [one]
  exact Finset.sum_congr rfl fun σ _ => one _

/-- `Σ_s ∫ conj Φ₁ Φ₂ dz` at two fixed electrons. -/
def fr {N : ℕ} (Φ₁ Φ₂ : H1State (N + 2)) (σ τ : Fin 2) (z : E3 × E3) : ℂ :=
  ∑ s : Spin N, ∫ u : Pos N,
    starRingEnd ℂ (Φ₁.ψ (Fin.cons σ (Fin.cons τ s)) (Fin.cons z.1 (Fin.cons z.2 u)))
      * Φ₂.ψ (Fin.cons σ (Fin.cons τ s)) (Fin.cons z.1 (Fin.cons z.2 u))

/-- Representatives of the two-electron field. -/
theorem two_fld_ae {N : ℕ} (Φ : H1State (N + 2)) (σ τ : Fin 2) :
    ∀ᵐ x : E3, ∀ᵐ y : E3, ∀ s : Spin N, ∀ᵐ u : Pos N,
      wf (fld (fld Φ.toL2 x σ) y τ) s u
        = ((Real.sqrt ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2) : ℝ) : ℂ)
          * Φ.ψ (Fin.cons σ (Fin.cons τ s)) (Fin.cons x (Fin.cons y u)) := by
  have h1 : ∀ᵐ x : E3, ∀ S : Spin (N + 1), ∀ᵐ Y : Pos (N + 1), wf (fld Φ.toL2 x σ) S Y
      = (Real.sqrt ((N : ℝ) + 2) : ℂ) * Φ.ψ (Fin.cons σ S) (Fin.cons x Y) := by
    refine ae_all_iff.2 fun S => ?_
    have c : ∀ᵐ X : Pos (N + 2), wf (Φ.toL2 : Sec (N + 2)) (Fin.cons σ S) X
        = Φ.ψ (Fin.cons σ S) X := Φ.coeFn_toL2 _
    filter_upwards [fld_ae (Φ.toL2 : Sec (N + 2)) σ S, ae_cons c] with x a b
    filter_upwards [a, b] with Y a b
    rw [a, b]
    congr 3
    push_cast
    ring
  filter_upwards [h1] with x hx
  refine ae_all_iff.2 fun s => ?_
  filter_upwards [fld_ae (fld Φ.toL2 x σ) τ s, ae_cons (hx (Fin.cons τ s))] with y a b
  filter_upwards [a, b] with u a b
  rw [a, b, Complex.ofReal_mul, mul_assoc]

/-- The inner product of two two-electron fields. -/
theorem inner_two_fld {N : ℕ} (Φ₁ Φ₂ : H1State (N + 2)) (σ τ : Fin 2) :
    ∀ᵐ x : E3, ∀ᵐ y : E3, ⟪fld (fld Φ₁.toL2 x σ) y τ, fld (fld Φ₂.toL2 x σ) y τ⟫_ℂ
      = ((((N : ℝ) + 1) * ((N : ℝ) + 2) : ℝ) : ℂ) * fr Φ₁ Φ₂ σ τ (x, y) := by
  filter_upwards [two_fld_ae Φ₁ σ τ, two_fld_ae Φ₂ σ τ] with x h1 h2
  filter_upwards [h1, h2] with y a1 a2
  rw [inner_wf, fr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [a1 s, a2 s] with u b1 b2
  rw [b1, b2, map_mul, Complex.conj_ofReal]
  have c : (Real.sqrt ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2))
      * (Real.sqrt ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2))
      = ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]
  rw [← c]
  push_cast
  ring

/-! ### The pair integrals -/

/-- `⟨Φ₁, G°(x_i - x_j) Φ₂⟩`. -/
def pairI {n : ℕ} (Φ₁ Φ₂ : H1State n) (i j : Fin n) : ℂ :=
  ∑ s, ∫ x : Pos n, (σ.g0 (x i - x j) : ℂ) * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x)

theorem pair_integrable {n : ℕ} (Φ₁ Φ₂ : H1State n) {i j : Fin n} (hij : i ≠ j) (s : Spin n) :
    Integrable (fun x : Pos n =>
      (σ.g0 (x i - x j) : ℂ) * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x)) := by
  have sq : ∀ Φ : H1State n, Integrable (fun x => ‖Φ.ψ s x‖ ^ 2) := fun Φ =>
    (memLp_two_iff_integrable_sq_norm (Φ.ψ_memLp s).aestronglyMeasurable).1 (Φ.ψ_memLp s)
  have c : ∀ Φ : H1State n, Integrable (fun x => ‖Φ.ψ s x‖ ^ 2 / ‖x i - x j‖) := fun Φ =>
    (Φ.coulomb_integrable s).2 i j hij
  have B := (((c Φ₁).add (c Φ₂)).add (((sq Φ₁).add (sq Φ₂)).const_mul (σ.g 0))).div_const 2
  refine B.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (Complex.measurable_ofReal.comp ((g0_measurable σ).comp
      ((measurable_pi_apply i).sub (measurable_pi_apply j)))).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        (Φ₁.ψ_memLp s).aestronglyMeasurable).mul (Φ₂.ψ_memLp s).aestronglyMeasurable)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have h1 : ‖Φ₁.ψ s x‖ * ‖Φ₂.ψ s x‖ ≤ (‖Φ₁.ψ s x‖ ^ 2 + ‖Φ₂.ψ s x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖Φ₁.ψ s x‖ - ‖Φ₂.ψ s x‖)]
    refine (mul_le_mul (g0_abs_le σ _) h1 (by positivity)
      (add_nonneg (by positivity) (σ.g_bounds 0).1)).trans_eq ?_
    simp only [Pi.add_apply]
    ring

/-- All pairs give the same integral. -/
theorem pairI_perm {n : ℕ} (Φ₁ Φ₂ : H1State n) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairI σ Φ₁ Φ₂ i j = pairI σ Φ₁ Φ₂ (π i) (π j) := by
  set E : Pos n ≃ᵐ Pos n :=
    { toFun := fun x => x ∘ π
      invFun := fun x => x ∘ π.symm
      left_inv := fun x => funext fun a => by simp
      right_inv := fun x => funext fun a => by simp
      measurable_toFun := Measurable.of_eval fun a => measurable_pi_apply (π a)
      measurable_invFun := Measurable.of_eval fun a => measurable_pi_apply (π.symm a) }
    with hE
  have mp : MeasurePreserving E (volume : Measure (Pos n)) volume :=
    D69N.measurePreserving_comp_perm π
  have key : ∀ s : Spin n,
      (∫ x : Pos n, (σ.g0 (x i - x j) : ℂ)
          * (starRingEnd ℂ (Φ₁.ψ (s ∘ π) x) * Φ₂.ψ (s ∘ π) x))
        = ∫ x : Pos n, (σ.g0 (x (π i) - x (π j)) : ℂ)
          * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x) := by
    intro s
    rw [← mp.integral_comp E.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have eE : E x = x ∘ π := rfl
    simp only [eE, Φ₁.antisymm π s x, Φ₂.antisymm π s x, Function.comp_apply, map_mul,
      map_intCast]
    have sq : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> simp
    rw [mul_mul_mul_comm, sq, one_mul]
  unfold pairI
  simp only [← key]
  exact (Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) fun s : Spin n =>
    ∫ x : Pos n, (σ.g0 (x i - x j) : ℂ)
      * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x)).symm

theorem pairI_eq {N : ℕ} (Φ₁ Φ₂ : H1State (N + 2)) {i j : Fin (N + 2)} (hij : i ≠ j) :
    pairI σ Φ₁ Φ₂ i j = pairI σ Φ₁ Φ₂ 0 1 := by
  set k := Equiv.swap 0 i (1 : Fin (N + 2)) with hk
  have ik : i ≠ k := by
    intro h
    have h' : Equiv.swap 0 i (0 : Fin (N + 2)) = Equiv.swap 0 i 1 := by
      rw [Equiv.swap_apply_left, ← hk, ← h]
    exact zero_ne_one ((Equiv.swap 0 i).injective h')
  set π : Equiv.Perm (Fin (N + 2)) := (Equiv.swap 0 i).trans (Equiv.swap k j) with hπ
  have h0 : π 0 = i := by
    rw [hπ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ik hij]
  have h1 : π 1 = j := by
    rw [hπ, Equiv.trans_apply, ← hk, Equiv.swap_apply_left]
  rw [pairI_perm σ Φ₁ Φ₂ π 0 1, h0, h1]

/-- The number of pairs. -/
theorem sum_pairs (n : ℕ) (c : ℂ) :
    ∑ i : Fin n, ∑ _j : Fin n with i < _j, c = ((n : ℂ) * ((n : ℂ) - 1) / 2) * c := by
  have h : ∀ n : ℕ, (∑ i : Fin n, ∑ _j : Fin n with i < _j, c)
      = ((n : ℂ) * ((n : ℂ) - 1) / 2) * c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have inner : ∀ i : Fin n, (∑ _j : Fin (n + 1) with i.succ < _j, c)
          = ∑ _j : Fin n with i < _j, c := by
        intro i
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
        simp [Fin.succ_lt_succ_iff]
      have first : (∑ _j : Fin (n + 1) with (0 : Fin (n + 1)) < _j, c) = (n : ℂ) * c := by
        rw [Finset.sum_filter, Fin.sum_univ_succ]
        simp [Fin.succ_pos]
      rw [Fin.sum_univ_succ, first]
      simp only [inner, ih]
      push_cast
      ring
  exact h n

/-- `⟨Φ₁, 𝕍° Φ₂⟩` is the number of pairs times one pair integral. -/
theorem vshort_eq {N : ℕ} (Φ₁ Φ₂ : H1State (N + 2)) :
    (∑ s, ∫ x, (vshort σ x : ℂ) * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x))
      = ((((N : ℝ) + 2) * ((N : ℝ) + 1) / 2 : ℝ) : ℂ) * pairI σ Φ₁ Φ₂ 0 1 := by
  have ne : ∀ i j : Fin (N + 2), j ∈ Finset.univ.filter (fun j => i < j) → i ≠ j :=
    fun i j h => ne_of_lt (Finset.mem_filter.1 h).2
  have split : (∑ s, ∫ x, (vshort σ x : ℂ) * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x))
      = ∑ i, ∑ j with i < j, pairI σ Φ₁ Φ₂ i j := by
    have one : ∀ s, (∫ x, (vshort σ x : ℂ) * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x))
        = ∑ i, ∑ j with i < j, ∫ x : Pos (N + 2), (σ.g0 (x i - x j) : ℂ)
          * (starRingEnd ℂ (Φ₁.ψ s x) * Φ₂.ψ s x) := by
      intro s
      simp only [vshort, Complex.ofReal_sum, Finset.sum_mul]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j hj => ?_
        exact pair_integrable σ Φ₁ Φ₂ (ne i j hj) s
      · exact fun i _ => integrable_finsetSum _ fun j hj =>
          pair_integrable σ Φ₁ Φ₂ (ne i j hj) s
    simp only [one, pairI]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [split, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    pairI_eq σ Φ₁ Φ₂ (ne i j hj), sum_pairs]
  congr 1
  push_cast
  ring

/-- The pair integral as a double integral over the first two electrons. -/
theorem pairI_split {N : ℕ} (Φ₁ Φ₂ : H1State (N + 2)) :
    (∀ a b, Integrable (fun z : E3 × E3 => (σ.g0 (z.1 - z.2) : ℂ) * fr Φ₁ Φ₂ a b z)) ∧
      pairI σ Φ₁ Φ₂ 0 1 = ∑ a, ∑ b,
        ∫ z : E3 × E3, (σ.g0 (z.1 - z.2) : ℂ) * fr Φ₁ Φ₂ a b z := by
  have one : ∀ S : Spin (N + 2),
      Integrable (fun z : E3 × E3 => (σ.g0 (z.1 - z.2) : ℂ) * ∫ u : Pos N,
        starRingEnd ℂ (Φ₁.ψ S (Fin.cons z.1 (Fin.cons z.2 u)))
          * Φ₂.ψ S (Fin.cons z.1 (Fin.cons z.2 u))) ∧
      (∫ x : Pos (N + 2), (σ.g0 (x 0 - x 1) : ℂ) * (starRingEnd ℂ (Φ₁.ψ S x) * Φ₂.ψ S x))
        = ∫ z : E3 × E3, (σ.g0 (z.1 - z.2) : ℂ) * ∫ u : Pos N,
          starRingEnd ℂ (Φ₁.ψ S (Fin.cons z.1 (Fin.cons z.2 u)))
            * Φ₂.ψ S (Fin.cons z.1 (Fin.cons z.2 u)) := by
    intro S
    have hi := pair_integrable σ Φ₁ Φ₂ (i := (0 : Fin (N + 2))) (j := 1) zero_ne_one S
    have hc := (mp_cons2 N).integrable_comp_of_integrable hi
    have e : ∀ q : (E3 × E3) × Pos N, (σ.g0 ((cons2 N q) 0 - (cons2 N q) 1) : ℂ)
          * (starRingEnd ℂ (Φ₁.ψ S (cons2 N q)) * Φ₂.ψ S (cons2 N q))
        = (σ.g0 (q.1.1 - q.1.2) : ℂ)
          * (starRingEnd ℂ (Φ₁.ψ S (Fin.cons q.1.1 (Fin.cons q.1.2 q.2)))
            * Φ₂.ψ S (Fin.cons q.1.1 (Fin.cons q.1.2 q.2))) := by
      intro q
      rw [cons2_apply]
      rfl
    have hc' : Integrable (fun q : (E3 × E3) × Pos N => (σ.g0 (q.1.1 - q.1.2) : ℂ)
        * (starRingEnd ℂ (Φ₁.ψ S (Fin.cons q.1.1 (Fin.cons q.1.2 q.2)))
          * Φ₂.ψ S (Fin.cons q.1.1 (Fin.cons q.1.2 q.2)))) :=
      hc.congr (Eventually.of_forall e)
    rw [Measure.volume_eq_prod] at hc'
    have hl := hc'.integral_prod_left
    simp only [integral_const_mul] at hl
    refine ⟨hl, ?_⟩
    rw [← (mp_cons2 N).integral_comp (cons2 N).measurableEmbedding]
    simp only [e]
    rw [Measure.volume_eq_prod, integral_prod _ hc']
    simp only [integral_const_mul]
  have int : ∀ a b, Integrable (fun z : E3 × E3 =>
      (σ.g0 (z.1 - z.2) : ℂ) * fr Φ₁ Φ₂ a b z) := by
    intro a b
    simp only [fr, Finset.mul_sum]
    exact integrable_finsetSum _ fun s _ => (one (Fin.cons a (Fin.cons b s))).1
  refine ⟨int, ?_⟩
  rw [pairI, sum_spin2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [fr, Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun s _ => (one _).2
  · exact fun s _ => (one (Fin.cons a (Fin.cons b s))).1

end Results.Wall.TwoPairAux
