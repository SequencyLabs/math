/-
D69N formalization, the route to `WitnessHartree`: node F7, products and linear combinations.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Glue
public import D69N.Route.ScalarSpace

/-!
# Node F7: products and linear combinations of scalar `H¹` functions

The `n` electrons are divided into two blocks of `m` and `k` electrons by a bijection
`e : Fin m ⊕ Fin k ≃ Fin n`.  `join e y z` is the configuration with the first block at `y` and the
second at `z`, `resL e x` and `resR e x` are the two blocks of `x`, and
`tens e f g x = f (resL e x) * g (resR e x)` is the product `f ⊗ g`.

* `joinEquiv`, `measurePreserving_joinEquiv`, `integral_join`: `(y, z) ↦ join e y z` preserves the
  Lebesgue measure, and Fubini's theorem along it.
* `isTestFunction_join`, `partialDeriv_join`: for a test function `φ` of all variables,
  `y ↦ φ(y, z)` is a test function, and its derivatives are those of `φ`.
* `memLp_tens`, `integral_norm_sq_tens`: `f ⊗ g ∈ L²` and `‖f ⊗ g‖² = ‖f‖² ‖g‖²`.
* `hasWeakPartial_tens_left`: weak derivatives in the variables of the first block.
* `weakEq_tens_left`: `(-½Δ₁ + V₁)(f ⊗ u) = G ⊗ u` if `(-½Δ₁ + V₁) f = G`.
* `H1Fun.tens`, `H1Fun.comb`: `f ⊗ g` and `a f + b g` as elements of `H¹`.
* `F7_Tensor_holds`: the node.

Statements about the second block follow from those about the first by exchanging the blocks
(`swapB`).  A2 enters through its reindexing lemma `mPiCongrLeft_const`; that `V conj(φ) f` is
integrable for a labelled Coulomb potential `V` comes from the weights of `ScalarSpace.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {m k n : ℕ}

/-! ## Two blocks of electrons -/

/-- The configuration with the first block at `y` and the second block at `z`. -/
def join (e : Fin m ⊕ Fin k ≃ Fin n) (y : Pos m) (z : Pos k) : Pos n :=
  fun i => Sum.elim y z (e.symm i)

/-- The first block of a configuration. -/
def resL (e : Fin m ⊕ Fin k ≃ Fin n) (x : Pos n) : Pos m := fun i => x (e (Sum.inl i))

/-- The second block of a configuration. -/
def resR (e : Fin m ⊕ Fin k ≃ Fin n) (x : Pos n) : Pos k := fun i => x (e (Sum.inr i))

/-- The product `(f ⊗ g)(y, z) = f(y) g(z)`. -/
def tens (e : Fin m ⊕ Fin k ≃ Fin n) (f : Pos m → ℂ) (g : Pos k → ℂ) (x : Pos n) : ℂ :=
  f (resL e x) * g (resR e x)

/-- The same division with the two blocks exchanged. -/
def swapB (e : Fin m ⊕ Fin k ≃ Fin n) : Fin k ⊕ Fin m ≃ Fin n := (Equiv.sumComm _ _).trans e

theorem resL_join (e : Fin m ⊕ Fin k ≃ Fin n) (y : Pos m) (z : Pos k) :
    resL e (join e y z) = y := by
  funext i
  simp [resL, join]

theorem resR_join (e : Fin m ⊕ Fin k ≃ Fin n) (y : Pos m) (z : Pos k) :
    resR e (join e y z) = z := by
  funext i
  simp [resR, join]

/-- Joining the two blocks of a configuration gives it back. -/
theorem join_res (e : Fin m ⊕ Fin k ≃ Fin n) (x : Pos n) : join e (resL e x) (resR e x) = x := by
  funext i
  obtain ⟨p, rfl⟩ := e.surjective i
  cases p <;> simp [resL, resR, join]

theorem tens_join (e : Fin m ⊕ Fin k ≃ Fin n) (f : Pos m → ℂ) (g : Pos k → ℂ) (y : Pos m)
    (z : Pos k) : tens e f g (join e y z) = f y * g z := by
  rw [tens, resL_join, resR_join]

/-- Exchanging the blocks exchanges the factors. -/
theorem tens_swapB (e : Fin m ⊕ Fin k ≃ Fin n) (f : Pos m → ℂ) (g : Pos k → ℂ) :
    tens (swapB e) g f = tens e f g :=
  funext fun _ => mul_comm _ _

/-! ## Fubini along the division into blocks -/

/-- `(y, z) ↦ join e y z` as a measurable equivalence. -/
noncomputable def joinEquiv (e : Fin m ⊕ Fin k ≃ Fin n) : (Pos m × Pos k) ≃ᵐ Pos n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => E3)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) e)

theorem joinEquiv_apply (e : Fin m ⊕ Fin k ≃ Fin n) (p : Pos m × Pos k) :
    joinEquiv e p = join e p.1 p.2 := by
  funext i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) e
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => E3)).symm p) i
    = Sum.elim p.1 p.2 (e.symm i)
  rw [mPiCongrLeft_const, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  cases e.symm i <;> rfl

theorem joinEquiv_symm_apply (e : Fin m ⊕ Fin k ≃ Fin n) (x : Pos n) :
    (joinEquiv e).symm x = (resL e x, resR e x) := by
  rw [MeasurableEquiv.symm_apply_eq, joinEquiv_apply, join_res]

/-- `(y, z) ↦ join e y z` preserves the Lebesgue measure. -/
theorem measurePreserving_joinEquiv (e : Fin m ⊕ Fin k ≃ Fin n) :
    MeasurePreserving (joinEquiv e) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin k => E3))

/-- A function of all variables is integrable if and only if it is so as a function of `(y, z)`. -/
theorem integrable_join_iff {F : Type*} [NormedAddCommGroup F] (e : Fin m ⊕ Fin k ≃ Fin n)
    {K : Pos n → F} : Integrable (fun p : Pos m × Pos k => K (join e p.1 p.2))
      (volume.prod volume) ↔ Integrable K := by
  have h := (measurePreserving_joinEquiv e).integrable_comp_emb (g := K)
    (joinEquiv e).measurableEmbedding
  simpa only [Function.comp_def, joinEquiv_apply, Measure.volume_eq_prod] using h

/-- `∫ K = ∫ K(join e y z) d(y, z)`, for every function `K`. -/
theorem integral_join_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Fin m ⊕ Fin k ≃ Fin n) (K : Pos n → F) :
    ∫ x, K x = ∫ p : Pos m × Pos k, K (join e p.1 p.2) ∂(volume.prod volume) := by
  rw [← (measurePreserving_joinEquiv e).integral_comp' K, Measure.volume_eq_prod]
  simp only [joinEquiv_apply]

/-- Fubini: `∫ K = ∫ dz ∫ dy K(y, z)` for integrable `K`. -/
theorem integral_join {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Fin m ⊕ Fin k ≃ Fin n) {K : Pos n → F} (hK : Integrable K) :
    ∫ x, K x = ∫ z, ∫ y, K (join e y z) := by
  rw [integral_join_prod e]
  exact integral_prod_symm _ ((integrable_join_iff e).2 hK)

/-- Fubini for an integrable function of the form `K(y, z) = A(y, z) u(z)`:
`z ↦ (∫ A(y, z) dy) u(z)` is integrable, with integral `∫ K`. -/
theorem integral_join_mul (e : Fin m ⊕ Fin k ≃ Fin n) {K : Pos n → ℂ} (hK : Integrable K)
    {A : Pos m → Pos k → ℂ} {u : Pos k → ℂ} (h : ∀ y z, K (join e y z) = A y z * u z) :
    Integrable (fun z => (∫ y, A y z) * u z) ∧ ∫ x, K x = ∫ z, (∫ y, A y z) * u z := by
  constructor
  · have h1 := ((integrable_join_iff e).2 hK).integral_prod_right
    simpa only [h, integral_mul_const] using h1
  · simp only [integral_join e hK, h, integral_mul_const]

/-! ## Products in `L²` -/

/-- `f ⊗ g ∈ L²` for `f, g ∈ L²`. -/
theorem memLp_tens (e : Fin m ⊕ Fin k ≃ Fin n) {f : Pos m → ℂ} {g : Pos k → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : MemLp (tens e f g) 2 volume := by
  have h1 : AEStronglyMeasurable (fun p : Pos m × Pos k => f p.1 * g p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  have h2 := h1.comp_measurePreserving (measurePreserving_joinEquiv e).symm
  simp only [Function.comp_def, joinEquiv_symm_apply] at h2
  refine (memLp_two_iff _).2 ⟨h2, (integrable_join_iff e).1 ?_⟩
  simp only [tens_join, norm_mul, mul_pow]
  exact ((memLp_two_iff f).1 hf).2.mul_prod ((memLp_two_iff g).1 hg).2

/-- `‖f ⊗ g‖² = ‖f‖² ‖g‖²`. -/
theorem integral_norm_sq_tens (e : Fin m ⊕ Fin k ≃ Fin n) (f : Pos m → ℂ) (g : Pos k → ℂ) :
    ∫ x, ‖tens e f g x‖ ^ 2 = (∫ y, ‖f y‖ ^ 2) * ∫ z, ‖g z‖ ^ 2 := by
  rw [integral_join_prod e]
  simp only [tens_join, norm_mul, mul_pow]
  exact integral_prod_mul (fun y => ‖f y‖ ^ 2) fun z => ‖g z‖ ^ 2

/-! ## Test functions on the fibres -/

/-- The linear part of `y ↦ join e y z`. -/
noncomputable def joinL (e : Fin m ⊕ Fin k ≃ Fin n) : Pos m →L[ℝ] Pos n :=
  ContinuousLinearMap.pi fun i =>
    Sum.elim (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) j) (fun _ => 0)
      (e.symm i)

theorem joinL_single (e : Fin m ⊕ Fin k ≃ Fin n) (j : Fin m) (v : E3) :
    joinL e (Pi.single j v) = Pi.single (e (Sum.inl j)) v := by
  funext i
  obtain ⟨p, rfl⟩ := e.surjective i
  rcases p with l | l
  · by_cases h : l = j
    · subst h
      simp [joinL]
    · simp [joinL, h]
  · simp [joinL]

theorem hasFDerivAt_join (e : Fin m ⊕ Fin k ≃ Fin n) (z : Pos k) (y : Pos m) :
    HasFDerivAt (fun y => join e y z) (joinL e) y := by
  refine hasFDerivAt_pi.2 fun i => ?_
  obtain ⟨p, rfl⟩ := e.surjective i
  rcases p with l | l
  · simpa [join] using hasFDerivAt_apply l y
  · simpa [join] using hasFDerivAt_const (z l) y

/-- For a test function `φ` of all variables, `y ↦ φ(y, z)` is a test function. -/
theorem isTestFunction_join (e : Fin m ⊕ Fin k ≃ Fin n) {φ : Pos n → ℂ} (hφ : IsTestFunction φ)
    (z : Pos k) : IsTestFunction fun y => φ (join e y z) := by
  refine ⟨hφ.1.comp (contDiff_pi.2 fun i => ?_), ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective i
    rcases p with l | l
    · simpa [join] using contDiff_apply (n := ∞) ℝ (fun _ : Fin m => E3) l
    · simpa [join] using contDiff_const
  · have hc : Continuous (resL e) := continuous_pi fun i => continuous_apply _
    refine HasCompactSupport.intro (hφ.2.isCompact.image hc) fun y hy => ?_
    by_contra h
    exact hy ⟨join e y z, subset_tsupport _ h, resL_join e y z⟩

/-- `∂/∂y_{j,a} [φ(y, z)] = (∂φ/∂x_{j,a})(y, z)` for `j` in the first block. -/
theorem partialDeriv_join (e : Fin m ⊕ Fin k ≃ Fin n) {φ : Pos n → ℂ} (hφ : IsTestFunction φ)
    (z : Pos k) (j : Fin m) (a : Fin 3) (y : Pos m) :
    partialDeriv (fun y => φ (join e y z)) j a y
      = partialDeriv φ (e (Sum.inl j)) a (join e y z) := by
  have h := ((hφ.1.differentiable (by simp) (join e y z)).hasFDerivAt).comp y
    (hasFDerivAt_join e z y)
  have h1 : fderiv ℝ (fun y => φ (join e y z)) y = (fderiv ℝ φ (join e y z)).comp (joinL e) :=
    h.fderiv
  rw [partialDeriv, partialDeriv, h1, ContinuousLinearMap.comp_apply, joinL_single]

/-! ## Weak derivatives and weak equations in one block -/

/-- `∂_{j,a} (f ⊗ u) = (∂_{j,a} f) ⊗ u` weakly, for `j` in the first block. -/
theorem hasWeakPartial_tens_left (e : Fin m ⊕ Fin k ≃ Fin n) {f g : Pos m → ℂ} {u : Pos k → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hu : MemLp u 2 volume) {j : Fin m}
    {a : Fin 3} (h : HasWeakPartial f g j a) :
    HasWeakPartial (tens e f u) (tens e g u) (e (Sum.inl j)) a := by
  intro φ hφ
  have h1 := (integral_join_mul e
    ((memLp_tens e hf hu).integrable_mul (hφ.partialDeriv (e (Sum.inl j)) a).memLp_two)
    (A := fun y z => f y * partialDeriv (fun y => φ (join e y z)) j a y) (u := u)
    fun y z => by
      rw [Pi.mul_apply, tens_join, partialDeriv_join e hφ]
      ring).2
  have h2 := (integral_join_mul e ((memLp_tens e hg hu).integrable_mul hφ.memLp_two)
    (A := fun y z => g y * φ (join e y z)) (u := u) fun y z => by
      rw [Pi.mul_apply, tens_join]
      ring).2
  simp only [Pi.mul_apply] at h1 h2
  rw [h1, h2, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [h _ (isTestFunction_join e hφ z), neg_mul]

/-- `V(x_{ι 1}, …, x_{ι m}) conj(f) g` is integrable for `f, g ∈ H¹` and a labelled Coulomb
potential `V` of `m` of the electrons. -/
theorem integrable_labPot_comp (C : Fin m → Finset E3) (R : Finset (Fin m × Fin m)) (c : ℝ)
    (ι : Fin m → Fin n) (f g : H1Fun n) :
    Integrable fun x : Pos n =>
      (labPot C R c (fun i => x (ι i)) : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  have hq := (ScalarSpace.IsWeight.sum Finset.univ fun j => ScalarSpace.IsWeight.sum (C j)
    fun a => ScalarSpace.isWeight_attraction (ι j) a).integrable_conj_mul f g
  have hr := (ScalarSpace.IsWeight.sum R fun p =>
    ScalarSpace.isWeight_repulsion (ι p.1) (ι p.2)).integrable_conj_mul f g
  have hc := (integrable_conj_mul f.ψ_memLp g.ψ_memLp).const_mul (c : ℂ)
  refine ((hr.sub hq).add hc).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, labPot]
  push_cast
  ring

/-- `V conj(φ) f` is integrable for a labelled Coulomb potential `V`, a test function `φ` and
`f ∈ H¹`. -/
theorem integrable_labPot_mul (C : Fin n → Finset E3) (R : Finset (Fin n × Fin n)) (c : ℝ)
    {φ : Pos n → ℂ} (hφ : IsTestFunction φ) (f : H1Fun n) :
    Integrable fun x : Pos n => (labPot C R c x : ℂ) * (conj (φ x) * f.ψ x) :=
  integrable_labPot_comp C R c id (.ofTest φ hφ) f

/-- If `(-½Δ + V) f = G` weakly in the variables of the first block, then
`(-½Δ₁ + V)(f ⊗ u) = G ⊗ u` weakly in all variables, `Δ₁` the Laplacian of the first block. -/
theorem weakEq_tens_left (e : Fin m ⊕ Fin k ≃ Fin n) {C : Fin m → Finset E3}
    {R : Finset (Fin m × Fin m)} {c : ℝ} {f : H1Fun m} {G : Pos m → ℂ} {u : Pos k → ℂ}
    (hG : MemLp G 2 volume) (hu : MemLp u 2 volume) (h : WeakEq (labPot C R c) f G)
    (T : H1Fun n) (hT : T.ψ = tens e f.ψ u) {φ : Pos n → ℂ} (hφ : IsTestFunction φ) :
    1 / 2 * (∑ j, ∑ a, ∫ x, conj (partialDeriv φ (e (Sum.inl j)) a x)
        * tens e (f.grad j a) u x)
      + ∫ x, (labPot C R c (resL e x) : ℂ) * (conj (φ x) * tens e f.ψ u x)
      = ∫ x, conj (φ x) * tens e G u x := by
  have h1 := fun j a => integral_join_mul e
    (integrable_conj_mul (hφ.partialDeriv (e (Sum.inl j)) a).memLp_two
      (memLp_tens e (f.grad_memLp j a) hu))
    (A := fun y z => conj (partialDeriv (fun y => φ (join e y z)) j a y) * f.grad j a y) (u := u)
    fun y z => by
      rw [tens_join, partialDeriv_join e hφ]
      ring
  have h2 := integral_join_mul e
    (integrable_labPot_comp C R c (fun i => e (Sum.inl i)) (.ofTest φ hφ) T)
    (A := fun y z => (labPot C R c y : ℂ) * (conj (φ (join e y z)) * f.ψ y)) (u := u)
    fun y z => by
      have h3 : (fun i => join e y z (e (Sum.inl i))) = y := resL_join e y z
      rw [hT, tens_join, h3, H1Fun.ofTest]
      ring
  have h3 := integral_join_mul e (integrable_conj_mul hφ.memLp_two (memLp_tens e hG hu))
    (A := fun y z => conj (φ (join e y z)) * G y) (u := u) fun y z => by
      rw [tens_join]
      ring
  have h4 : ∫ x, (labPot C R c (resL e x) : ℂ) * (conj (φ x) * tens e f.ψ u x)
      = ∫ z, (∫ y, (labPot C R c y : ℂ) * (conj (φ (join e y z)) * f.ψ y)) * u z := by
    rw [← h2.2, hT]
    rfl
  simp only [fun j a => (h1 j a).2]
  rw [h4, h3.2]
  simp only [← h _ (isTestFunction_join e hφ _), add_mul, mul_assoc, Finset.sum_mul]
  rw [integral_add ?_ h2.1, integral_const_mul, integral_finsetSum _ fun j _ => ?_]
  · simp only [integral_finsetSum _ fun a _ => (h1 _ a).1]
  · exact integrable_finsetSum _ fun a _ => (h1 j a).1
  · exact (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      (h1 j a).1).const_mul _

/-! ## Products and linear combinations in `H¹` -/

/-- The product `f ⊗ g` in `H¹`, with gradient `(∇f) ⊗ g` and `f ⊗ ∇g` in the two blocks. -/
noncomputable def H1Fun.tens (e : Fin m ⊕ Fin k ≃ Fin n) (f : H1Fun m) (g : H1Fun k) :
    H1Fun n where
  ψ := D69N.tens e f.ψ g.ψ
  grad := fun i a => Sum.elim (fun j => D69N.tens e (f.grad j a) g.ψ)
    (fun j => D69N.tens e f.ψ (g.grad j a)) (e.symm i)
  ψ_memLp := memLp_tens e f.ψ_memLp g.ψ_memLp
  grad_memLp := fun i a => by
    cases e.symm i
    · exact memLp_tens e (f.grad_memLp _ a) g.ψ_memLp
    · exact memLp_tens e f.ψ_memLp (g.grad_memLp _ a)
  weak := fun i a => by
    obtain ⟨p, rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply]
    rcases p with j | j
    · exact hasWeakPartial_tens_left e f.ψ_memLp (f.grad_memLp j a) g.ψ_memLp (f.weak j a)
    · have h := hasWeakPartial_tens_left (swapB e) g.ψ_memLp (g.grad_memLp j a) f.ψ_memLp
        (g.weak j a)
      rw [tens_swapB, tens_swapB] at h
      exact h

theorem H1Fun.tens_grad_left (e : Fin m ⊕ Fin k ≃ Fin n) (f : H1Fun m) (g : H1Fun k) (j : Fin m)
    (a : Fin 3) : (H1Fun.tens e f g).grad (e (Sum.inl j)) a = D69N.tens e (f.grad j a) g.ψ := by
  simp [H1Fun.tens]

theorem H1Fun.tens_grad_right (e : Fin m ⊕ Fin k ≃ Fin n) (f : H1Fun m) (g : H1Fun k) (j : Fin k)
    (a : Fin 3) : (H1Fun.tens e f g).grad (e (Sum.inr j)) a = D69N.tens e f.ψ (g.grad j a) := by
  simp [H1Fun.tens]

/-- `(-½Δ + V₁ + V₂)(f₁ ⊗ f₂) = G₁ ⊗ f₂ + f₁ ⊗ G₂` if `(-½Δ + V_i) f_i = G_i`, for labelled
Coulomb potentials `V_i` and `G_i ∈ L²`. -/
theorem weakEq_tens (e : Fin m ⊕ Fin k ≃ Fin n) {C₁ : Fin m → Finset E3}
    {R₁ : Finset (Fin m × Fin m)} {c₁ : ℝ} {C₂ : Fin k → Finset E3}
    {R₂ : Finset (Fin k × Fin k)} {c₂ : ℝ} {f₁ : H1Fun m} {f₂ : H1Fun k} {G₁ : Pos m → ℂ}
    {G₂ : Pos k → ℂ} (hG₁ : MemLp G₁ 2 volume) (hG₂ : MemLp G₂ 2 volume)
    (h₁ : WeakEq (labPot C₁ R₁ c₁) f₁ G₁) (h₂ : WeakEq (labPot C₂ R₂ c₂) f₂ G₂) :
    WeakEq (fun x => labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x)) (H1Fun.tens e f₁ f₂)
      fun x => tens e G₁ f₂.ψ x + tens e f₁.ψ G₂ x := by
  intro φ hφ
  have a₁ := weakEq_tens_left e hG₁ f₂.ψ_memLp h₁ (H1Fun.tens e f₁ f₂) rfl hφ
  have a₂ := weakEq_tens_left (swapB e) hG₂ f₁.ψ_memLp h₂ (H1Fun.tens e f₁ f₂)
    (tens_swapB e _ _).symm hφ
  have b₁ : ∀ j, swapB e (Sum.inl j) = e (Sum.inr j) := fun _ => rfl
  have b₂ : ∀ x, resL (swapB e) x = resR e x := fun _ => rfl
  simp only [tens_swapB, b₁, b₂] at a₂
  have i₁ := integrable_labPot_comp C₁ R₁ c₁ (fun i => e (Sum.inl i)) (.ofTest φ hφ)
    (H1Fun.tens e f₁ f₂)
  have i₂ := integrable_labPot_comp C₂ R₂ c₂ (fun i => e (Sum.inr i)) (.ofTest φ hφ)
    (H1Fun.tens e f₁ f₂)
  have j₁ := integrable_conj_mul hφ.memLp_two (memLp_tens e hG₁ f₂.ψ_memLp)
  have j₂ := integrable_conj_mul hφ.memLp_two (memLp_tens e f₁.ψ_memLp hG₂)
  have s : ∑ i, ∑ a, ∫ x, conj (partialDeriv φ i a x) * (H1Fun.tens e f₁ f₂).grad i a x
      = (∑ j, ∑ a, ∫ x, conj (partialDeriv φ (e (Sum.inl j)) a x)
          * tens e (f₁.grad j a) f₂.ψ x)
        + ∑ j, ∑ a, ∫ x, conj (partialDeriv φ (e (Sum.inr j)) a x)
          * tens e f₁.ψ (f₂.grad j a) x := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [H1Fun.tens_grad_left, H1Fun.tens_grad_right]
  have p : ∫ x, ((labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x) : ℝ) : ℂ)
        * (conj (φ x) * (H1Fun.tens e f₁ f₂).ψ x)
      = (∫ x, (labPot C₁ R₁ c₁ (resL e x) : ℂ) * (conj (φ x) * tens e f₁.ψ f₂.ψ x))
        + ∫ x, (labPot C₂ R₂ c₂ (resR e x) : ℂ) * (conj (φ x) * tens e f₁.ψ f₂.ψ x) := by
    simp only [Complex.ofReal_add, add_mul]
    exact integral_add i₁ i₂
  rw [s, p]
  simp only [mul_add]
  rw [integral_add j₁ j₂, ← a₁, ← a₂]
  ring

/-- The linear combination `a f + b g` in `H¹`, with gradient `a ∇f + b ∇g`. -/
noncomputable def H1Fun.comb (a b : ℂ) (f g : H1Fun n) : H1Fun n where
  ψ := fun x => a * f.ψ x + b * g.ψ x
  grad := fun j c x => a * f.grad j c x + b * g.grad j c x
  ψ_memLp := (f.ψ_memLp.const_mul a).add (g.ψ_memLp.const_mul b)
  grad_memLp := fun j c => ((f.grad_memLp j c).const_mul a).add ((g.grad_memLp j c).const_mul b)
  weak := fun j c => StateOps.hasWeakPartial_add (f.ψ_memLp.const_mul a)
    ((f.grad_memLp j c).const_mul a) (g.ψ_memLp.const_mul b) ((g.grad_memLp j c).const_mul b)
    (StateOps.hasWeakPartial_const_mul a (f.weak j c))
    (StateOps.hasWeakPartial_const_mul b (g.weak j c))

/-- `∫ w (a p + b q) = a ∫ w p + b ∫ w q` for integrable `w p`, `w q`. -/
theorem integral_mul_comb {w p q : Pos n → ℂ} (a b : ℂ) (hp : Integrable fun x => w x * p x)
    (hq : Integrable fun x => w x * q x) :
    ∫ x, w x * (a * p x + b * q x) = a * (∫ x, w x * p x) + b * ∫ x, w x * q x := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hp.const_mul a) (hq.const_mul b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- `(-½Δ + V)(a f + b g) = a G + b G'` if `(-½Δ + V) f = G` and `(-½Δ + V) g = G'`, for a
labelled Coulomb potential `V` and `G, G' ∈ L²`. -/
theorem weakEq_comb {C : Fin n → Finset E3} {R : Finset (Fin n × Fin n)} {c : ℝ} {f g : H1Fun n}
    {G G' : Pos n → ℂ} (a b : ℂ) (hG : MemLp G 2 volume) (hG' : MemLp G' 2 volume)
    (hf : WeakEq (labPot C R c) f G) (hg : WeakEq (labPot C R c) g G') :
    WeakEq (labPot C R c) (H1Fun.comb a b f g) fun x => a * G x + b * G' x := by
  intro φ hφ
  have e₁ := fun j d => integral_mul_comb a b
    (integrable_conj_mul (hφ.partialDeriv j d).memLp_two (f.grad_memLp j d))
    (integrable_conj_mul (hφ.partialDeriv j d).memLp_two (g.grad_memLp j d))
  have e₂ := integral_mul_comb (w := fun x => (labPot C R c x : ℂ) * conj (φ x)) (p := f.ψ)
    (q := g.ψ) a b
    (by simpa only [mul_assoc] using integrable_labPot_mul C R c hφ f)
    (by simpa only [mul_assoc] using integrable_labPot_mul C R c hφ g)
  have e₃ := integral_mul_comb a b (integrable_conj_mul hφ.memLp_two hG)
    (integrable_conj_mul hφ.memLp_two hG')
  simp only [mul_assoc] at e₂
  simp only [H1Fun.comb, e₁, e₂, e₃, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hf φ hφ, ← hg φ hφ]
  ring

/-! ## The node -/

/-- **F7, products and linear combinations.**

1. For scalar `f₁ ∈ H¹((ℝ³)^{N₁})`, `f₂ ∈ H¹((ℝ³)^{N₂})` the product `f₁ ⊗ f₂` is in `H¹`, with
   gradient `(∇f₁) ⊗ f₂` in the first `N₁` electrons and `f₁ ⊗ ∇f₂` in the last `N₂`, and
   `‖f₁ ⊗ f₂‖² = ‖f₁‖² ‖f₂‖²`; if `(-½Δ + V_i) f_i = G_i` weakly with labelled Coulomb potentials
   `V_i` and `G_i ∈ L²`, then `(-½Δ + V₁ + V₂)(f₁ ⊗ f₂) = G₁ ⊗ f₂ + f₁ ⊗ G₂` weakly.
2. For `f, g ∈ H¹` and `a, b ∈ ℂ` the function `a f + b g` is in `H¹` with gradient `a ∇f + b ∇g`,
   and for a labelled Coulomb potential `V` the weak equations add:
   `(-½Δ + V)(a f + b g) = a G + b G'`. -/
theorem F7_Tensor_holds : F7_Tensor := by
  refine ⟨fun N₁ N₂ f₁ f₂ => ⟨H1Fun.tens finSumFinEquiv f₁ f₂, fun x => rfl, fun j a x => ?_,
    fun j a x => ?_, integral_norm_sq_tens finSumFinEquiv f₁.ψ f₂.ψ, ?_⟩,
    fun N f g a b => ⟨H1Fun.comb a b f g, fun _ => rfl, fun _ _ _ => rfl, ?_⟩⟩
  · exact congrFun (H1Fun.tens_grad_left finSumFinEquiv f₁ f₂ j a) x
  · exact congrFun (H1Fun.tens_grad_right finSumFinEquiv f₁ f₂ j a) x
  · rintro _ _ G₁ G₂ ⟨C₁, R₁, c₁, rfl⟩ ⟨C₂, R₂, c₂, rfl⟩ hG₁ hG₂ h₁ h₂
    exact weakEq_tens finSumFinEquiv hG₁ hG₂ h₁ h₂
  · intro C R c G G' hG hG' hf hg
    exact weakEq_comb a b hG hG' hf hg

end D69N
