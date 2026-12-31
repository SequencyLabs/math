import Results.Wall.Slices.Weak
import Results.Wall.Fields

/-! Package A6: splitting off the first electron, the slice of a state, permutations. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin HasWeakPartial IsTestFunction)

noncomputable section

namespace Results.Wall.SlicesAux

variable {n N : ℕ}

/-- A weak partial derivative is a weak directional derivative. -/
theorem weakD_of_partial {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3} (h : HasWeakPartial f g j a) :
    WeakD volume f g (Pi.single j (EuclideanSpace.single a 1)) := fun φ h1 h2 => h φ ⟨h1, h2⟩

/-- The converse. -/
theorem partial_of_weakD {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h : WeakD volume f g (Pi.single j (EuclideanSpace.single a 1))) : HasWeakPartial f g j a :=
  fun φ hφ => h φ hφ.1 hφ.2

/-! ### The first electron -/

/-- `(x, y) ↦ (x, y₁, …, yₙ)`. -/
def eL (n : ℕ) : (E3 × Pos n) ≃L[ℝ] Pos (n + 1) := Fin.consEquivL ℝ fun _ : Fin (n + 1) => E3

/-- `eL` is `Fin.cons`. -/
theorem eL_apply (x : E3) (y : Pos n) : eL n (x, y) = Fin.cons x y := rfl

/-- `eL` preserves the measure. -/
theorem mp_eL (n : ℕ) : MeasurePreserving (eL n) (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have e : ⇑(eL n) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm := by
    funext p
    change Fin.cons p.1 p.2
      = Fin.insertNth (α := fun _ : Fin (n + 1) => E3) 0 p.1 p.2
    rw [Fin.insertNth_zero']
  rw [e]
  exact h

/-- The same with the first electron second. -/
def eS (n : ℕ) : (Pos n × E3) ≃L[ℝ] Pos (n + 1) :=
  (ContinuousLinearEquiv.prodComm ℝ (Pos n) E3).trans (eL n)

/-- `eS` is `Fin.cons`. -/
theorem eS_apply (x : E3) (y : Pos n) : eS n (y, x) = Fin.cons x y := rfl

/-- `eS` preserves the measure. -/
theorem mp_eS (n : ℕ) : MeasurePreserving (eS n) (volume.prod volume) volume :=
  (mp_eL n).comp Measure.measurePreserving_swap

/-- Direction of another electron. -/
theorem eS_symm_succ (j : Fin n) (v : E3) :
    (eS n).symm (Pi.single j.succ v) = (Pi.single j v, 0) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, eS_apply]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Fin.cons_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
  · rw [Fin.cons_succ]
    by_cases h : k = j
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Fin.succ_injective _ h')]

/-- Direction of the first electron. -/
theorem eL_zero (v : E3) : eL n (v, 0) = Pi.single 0 v := by
  rw [eL_apply]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Fin.cons_zero, Pi.single_eq_same]
  · rw [Fin.cons_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero k), Pi.zero_apply]

/-- Almost every `x` and almost every `y`. -/
theorem ae_ae_cons {p : Pos (n + 1) → Prop} (h : ∀ᵐ z, p z) :
    ∀ᵐ x : E3, ∀ᵐ y : Pos n, p (Fin.cons x y) :=
  Measure.ae_ae_of_ae_prod ((mp_eL n).quasiMeasurePreserving.ae h)

/-- Fubini for the first electron. -/
theorem fubini_cons {G : Pos (n + 1) → ℝ} (hG : Integrable G) :
    (∀ᵐ x : E3, Integrable fun y : Pos n => G (Fin.cons x y)) ∧
      Integrable (fun x : E3 => ∫ y : Pos n, G (Fin.cons x y)) ∧
      ∫ x : E3, ∫ y : Pos n, G (Fin.cons x y) = ∫ z, G z := by
  have h : Integrable (fun p => G (eL n p)) (volume.prod volume) :=
    (mp_eL n).integrable_comp_of_integrable hG
  refine ⟨h.prod_right_ae, h.integral_prod_left, ?_⟩
  rw [← (mp_eL n).integral_comp (eL n).toHomeomorph.measurableEmbedding G, integral_prod _ h]
  rfl

/-- The sum over spins, first electron separately. -/
theorem sum_spin_cons {M : Type*} [AddCommMonoid M] (f : Spin (n + 1) → M) :
    ∑ t, f t = ∑ σ : Fin 2, ∑ s : Spin n, f (Fin.cons σ s) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp f, Fintype.sum_prod_type]
  rfl

/-! ### The slice -/

/-- The factor `√(n+1)`. -/
def rt (n : ℕ) : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ)

/-- `√(n+1)` is not zero. -/
theorem rt_ne_zero (n : ℕ) : rt n ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  exact Complex.ofReal_ne_zero.2 h.ne'

/-- `|√(n+1) z|² = (n+1)|z|²`. -/
theorem norm_rt_mul_sq (z : ℂ) : ‖rt n * z‖ ^ 2 = ((n : ℝ) + 1) * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, rt, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-- Almost every section `y ↦ f(x, y)` of an `L²` function is in `L²`. -/
theorem ae_memLp_cons {f : Pos (n + 1) → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ x : E3, MemLp (fun y : Pos n => f (Fin.cons x y)) 2 volume :=
  ae_memLp_prod_left (hf.comp_measurePreserving (mp_eS n))

/-- Derivatives in the other electrons pass to almost every section. -/
theorem ae_partial_cons {f g : Pos (n + 1) → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {j : Fin n} {a : Fin 3} (h : HasWeakPartial f g j.succ a) :
    ∀ᵐ x : E3, HasWeakPartial (fun y : Pos n => f (Fin.cons x y))
      (fun y => g (Fin.cons x y)) j a := by
  have W := (weakD_of_partial h).comp_equiv (eS n) (mp_eS n)
  rw [eS_symm_succ] at W
  have := W.sect (hf.comp_measurePreserving (mp_eS n)) (hg.comp_measurePreserving (mp_eS n))
  exact this.mono fun x hx => partial_of_weakD hx

/-- The slices of a state are states, for almost every position of the first electron. -/
theorem ae_slice (Φ : H1State (n + 1)) : ∀ᵐ x : E3, ∀ σ : Fin 2, ∃ Ξ : H1State n,
    (∀ s y, Ξ.ψ s y = rt n * Φ.ψ (Fin.cons σ s) (Fin.cons x y)) ∧
    ∀ j a s y, Ξ.grad j a s y = rt n * Φ.grad j.succ a (Fin.cons σ s) (Fin.cons x y) := by
  have h1 : ∀ᵐ x : E3, ∀ t : Spin (n + 1),
      MemLp (fun y : Pos n => Φ.ψ t (Fin.cons x y)) 2 volume :=
    ae_all_iff.2 fun t => ae_memLp_cons (Φ.ψ_memLp t)
  have h2 : ∀ᵐ x : E3, ∀ (j : Fin (n + 1)) (a : Fin 3) (t : Spin (n + 1)),
      MemLp (fun y : Pos n => Φ.grad j a t (Fin.cons x y)) 2 volume :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun t =>
      ae_memLp_cons (Φ.grad_memLp j a t)
  have h3 : ∀ᵐ x : E3, ∀ (j : Fin n) (a : Fin 3) (t : Spin (n + 1)),
      HasWeakPartial (fun y : Pos n => Φ.ψ t (Fin.cons x y))
        (fun y => Φ.grad j.succ a t (Fin.cons x y)) j a :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun t =>
      ae_partial_cons (Φ.ψ_memLp t) (Φ.grad_memLp j.succ a t) (Φ.weak j.succ a t)
  filter_upwards [h1, h2, h3] with x m1 m2 m3
  intro σ
  refine ⟨D69N.H1State.mk' (fun s y => rt n * Φ.ψ (Fin.cons σ s) (Fin.cons x y))
    (fun j a s y => rt n * Φ.grad j.succ a (Fin.cons σ s) (Fin.cons x y))
    (fun s => (m1 _).const_mul _) (fun j a s => (m2 _ _ _).const_mul _)
    (fun j a s => partial_of_weakD ((weakD_of_partial (m3 j a _)).const_mul _))
    (fun π s y => ?_), fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have e : ∀ {α : Type} (b : α) (f : Fin n → α), (Fin.cons b (f ∘ π) : Fin (n + 1) → α)
      = (Fin.cons b f : Fin (n + 1) → α) ∘ Equiv.Perm.decomposeFin.symm (0, π) := by
    intro α b f
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp
  rw [e σ s, e x y, Φ.antisymm, Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul]
  ring

/-- The zero state. -/
def zeroState (n : ℕ) : H1State n := by
  refine D69N.H1State.mk' (fun _ _ => 0) (fun _ _ _ _ => 0) (fun _ => MemLp.zero)
    (fun _ _ _ => MemLp.zero) (fun j a _ => partial_of_weakD fun φ _ _ => ?_)
    fun _ _ _ => (mul_zero _).symm
  simp only [zero_mul, integral_zero, neg_zero]

/-! ### Permutations -/

/-- `x ↦ x ∘ π`. -/
def permL (π : Equiv.Perm (Fin N)) : Pos N ≃L[ℝ] Pos N :=
  (LinearEquiv.funCongrLeft ℝ E3 π).toContinuousLinearEquiv

/-- `permL` as a function. -/
theorem permL_apply (π : Equiv.Perm (Fin N)) (x : Pos N) : permL π x = x ∘ π := rfl

/-- `permL` preserves the measure. -/
theorem mp_permL (π : Equiv.Perm (Fin N)) : MeasurePreserving (permL π) volume volume :=
  D69N.measurePreserving_comp_perm π

/-- Directions under a permutation. -/
theorem permL_symm_single (π : Equiv.Perm (Fin N)) (j : Fin N) (v : E3) :
    (permL π).symm (Pi.single j v) = Pi.single (π j) v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, permL_apply]
  funext i
  by_cases h : i = j
  · subst h
    simp
  · rw [Function.comp_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (π.injective h')]

/-- The weak gradient of a state is antisymmetric almost everywhere. -/
theorem grad_perm (Φ : H1State N) (π : Equiv.Perm (Fin N)) (j : Fin N) (a : Fin 3) (s : Spin N) :
    ∀ᵐ x : Pos N, Φ.grad j a (s ∘ π) (x ∘ π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ.grad (π j) a s x := by
  have W := (weakD_of_partial (Φ.weak j a (s ∘ π))).comp_equiv (permL π) (mp_permL π)
  rw [permL_symm_single] at W
  have W' : WeakD volume (fun x => ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ.ψ s x)
      (fun x => Φ.grad j a (s ∘ π) (x ∘ π)) (Pi.single (π j) (EuclideanSpace.single a 1)) :=
    W.congr (Eventually.of_forall fun x => Φ.antisymm π s x) (Eventually.of_forall fun _ => rfl)
  exact W'.unique ((weakD_of_partial (Φ.weak (π j) a s)).const_mul _)
    ((Φ.grad_memLp j a (s ∘ π)).comp_measurePreserving (mp_permL π))
    ((Φ.grad_memLp (π j) a s).const_mul _)

/-- The sign of a permutation has modulus one. -/
theorem norm_sign (π : Equiv.Perm (Fin N)) : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- All electrons have the same kinetic energy in a region. -/
theorem kin_region_eq (Φ : H1State N) (j k : Fin N) {U : Set E3} :
    ∑ s, ∑ a, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x j) * ‖Φ.grad j a s x‖ ^ 2
      = ∑ s, ∑ a, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k) * ‖Φ.grad k a s x‖ ^ 2 := by
  set π : Equiv.Perm (Fin N) := Equiv.swap k j with hπ
  have hk : π k = j := Equiv.swap_apply_left k j
  have e : ∀ s a, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x j) * ‖Φ.grad j a s x‖ ^ 2
      = ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k) * ‖Φ.grad k a (s ∘ π) x‖ ^ 2 := by
    intro s a
    rw [← (mp_permL π).integral_comp (permL π).toHomeomorph.measurableEmbedding
      (fun x => U.indicator (fun _ => (1 : ℝ)) (x k) * ‖Φ.grad k a (s ∘ π) x‖ ^ 2)]
    refine integral_congr_ae ?_
    filter_upwards [grad_perm Φ π k a s] with x hx
    rw [permL_apply, hx, norm_mul, norm_sign, one_mul, Function.comp_apply, hk]
  simp only [e]
  exact (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))).sum_comp
    fun s => ∑ a, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k) * ‖Φ.grad k a s x‖ ^ 2

end Results.Wall.SlicesAux
