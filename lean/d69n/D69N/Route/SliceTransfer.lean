/-
D69N formalization, the route to `WitnessHartree`: node A3, transfer to slices.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Glue
public import D69N.Route.ScalarSpace

/-!
# Node A3: transfer of an energy inequality to a group of electrons

`S` is a group of `k` among `n` electrons.  For a function `J` of `n` electrons,
`fibre S h J t' z` is the function of the `k` electrons in `S` obtained by fixing the spins `t'` and
the positions `z` of the others.

## Facts about fibres (also for A5, A9 and later nodes)

* `smooth_fibre`, `antisymm_fibre`, `suppIn_fibre`: the fibre at *every* `(t', z)` of a function in
  `C_c^∞` is in `C_c^∞`; it is antisymmetric if `J` is antisymmetric on `S`; its electrons are in
  `U` if those of `S` in `J` are.  `ae_l2_fibre`: almost every fibre of an `L²` function is in `L²`.
* `partialDeriv_fibre`: derivatives in the electrons of `S` commute with taking fibres.
* `coulOn_glue`, `sum_glue`: sums over `S` become sums over `Fin k`.
* `mean_fibre`, `nSq_fibre`, `kinOn_fibre`, `formOn_fibre`: every quadratic expression in `J` is the
  integral of the same expression in the fibres, and the integrand is integrable.
* `norm_ovl_sq_le`: Cauchy–Schwarz, `|⟨f, g⟩|² ≤ ‖f‖² ‖g‖²`.
* `integrable_norm_ovl_fibre_sq`, `integrable_defect_fibre`, `excOn_eq`: the coefficients
  `z ↦ |⟨u_i, fibre⟩|²` are integrable.  No orthonormality of `u` is used.

`A3_SliceTransfer_holds` applies the hypothesis to every fibre and integrates.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {n k r : ℕ}

/-! ## Gluing: pointwise facts -/

/-- The `i`-th electron of the group is at `y i`. -/
theorem glue_orderIso {α : Type} (S : Finset (Fin n)) (h : S.card = k) (y : Fin k → α)
    (z : {j // j ∉ S} → α) (i : Fin k) : glue S h y z (S.orderIsoOfFin h i) = y i := by
  rw [glue_of_mem h y z (S.orderIsoOfFin h i).2, Subtype.coe_eta, OrderIso.symm_apply_apply]

/-- An electron of the group, written as the `i`-th one. -/
theorem exists_orderIso {S : Finset (Fin n)} (h : S.card = k) {j : Fin n} (hj : j ∈ S) :
    ∃ i : Fin k, (S.orderIsoOfFin h i : Fin n) = j :=
  ⟨(S.orderIsoOfFin h).symm ⟨j, hj⟩, by rw [OrderIso.apply_symm_apply]⟩

/-- A sum over the group `S` is a sum over `Fin k`. -/
theorem sum_orderIso {M : Type*} [AddCommMonoid M] (S : Finset (Fin n)) (h : S.card = k)
    (f : Fin n → M) : ∑ j ∈ S, f j = ∑ i : Fin k, f (S.orderIsoOfFin h i) := by
  rw [← Finset.sum_coe_sort S f]
  exact ((S.orderIsoOfFin h).toEquiv.sum_comp fun j : S => f j).symm

/-- `∑_{j ∈ S} D(x_j) = ∑_i D(y_i)` for the glued configuration `x`. -/
theorem sum_glue {α : Type} {M : Type*} [AddCommMonoid M] (S : Finset (Fin n)) (h : S.card = k)
    (D : α → M) (y : Fin k → α) (z : {j // j ∉ S} → α) :
    ∑ j ∈ S, D (glue S h y z j) = ∑ i, D (y i) := by
  rw [sum_orderIso S h]
  simp only [glue_orderIso]

/-- The Coulomb energy of the electrons in `S` depends only on their positions. -/
theorem coulOn_glue (Y : Finset E3) (S : Finset (Fin n)) (h : S.card = k) (y : Pos k)
    (z : {j // j ∉ S} → E3) : coulOn Y S (glue S h y z) = coulOn Y Finset.univ y := by
  have h1 : ∀ i i' : Fin k,
      (S.orderIsoOfFin h i : Fin n) < S.orderIsoOfFin h i' ↔ i < i' := fun i i' =>
    Subtype.coe_lt_coe.trans (S.orderIsoOfFin h).lt_iff_lt
  simp only [coulOn, Finset.sum_filter, sum_orderIso S h, glue_orderIso, h1]

/-- A sum over all spins is a sum over the spins outside and inside the group. -/
theorem sum_spin_glue {M : Type*} [AddCommMonoid M] (S : Finset (Fin n)) (h : S.card = k)
    (f : Spin n → M) : ∑ s, f s = ∑ t', ∑ t, f (glue S h t t') := by
  have hb := (A2_Glue_holds n k S h).1
  rw [← hb.sum_comp f, Fintype.sum_prod_type_right]

/-- Permuting the electrons of the group before gluing is a permutation of all electrons that moves
only electrons of `S`. -/
theorem glue_comp_perm {α : Type} (S : Finset (Fin n)) (h : S.card = k) (π : Equiv.Perm (Fin k))
    (y : Fin k → α) (z : {j // j ∉ S} → α) :
    glue S h (y ∘ π) z = glue S h y z ∘ π.extendDomain (S.orderIsoOfFin h).toEquiv := by
  funext j
  by_cases hj : j ∈ S
  · obtain ⟨i, rfl⟩ := exists_orderIso h hj
    have h1 : π.extendDomain (S.orderIsoOfFin h).toEquiv (S.orderIsoOfFin h i : Fin n)
        = (S.orderIsoOfFin h (π i) : Fin n) :=
      Equiv.Perm.extendDomain_apply_image π (S.orderIsoOfFin h).toEquiv i
    rw [Function.comp_apply, h1, glue_orderIso, glue_orderIso, Function.comp_apply]
  · rw [Function.comp_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _ hj,
      glue_of_notMem h _ _ hj, glue_of_notMem h _ _ hj]

/-! ## Smoothness, antisymmetry and support of the fibres -/

/-- The linear part of `y ↦ glue S h y z`. -/
noncomputable def glueL (S : Finset (Fin n)) (h : S.card = k) : Pos k →L[ℝ] Pos n :=
  ContinuousLinearMap.pi fun j => if hj : j ∈ S then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => E3)
      ((S.orderIsoOfFin h).symm ⟨j, hj⟩) else 0

theorem glueL_apply (S : Finset (Fin n)) (h : S.card = k) (y : Pos k) :
    glueL S h y = glue S h y 0 := by
  funext j
  by_cases hj : j ∈ S
  · simp [glueL, glue, hj]
  · simp [glueL, glue, hj]

/-- `glue` is affine in the positions of the group. -/
theorem glue_eq_add (S : Finset (Fin n)) (h : S.card = k) (y : Pos k) (z : {j // j ∉ S} → E3) :
    glue S h y z = glueL S h y + glue S h 0 z := by
  rw [glueL_apply]
  funext j
  by_cases hj : j ∈ S
  · simp [glue, hj]
  · simp [glue, hj]

theorem glueL_single (S : Finset (Fin n)) (h : S.card = k) (i : Fin k) (v : E3) :
    glueL S h (Pi.single i v) = Pi.single (S.orderIsoOfFin h i : Fin n) v := by
  rw [glueL_apply]
  funext j
  by_cases hj : j ∈ S
  · obtain ⟨l, rfl⟩ := exists_orderIso h hj
    rw [glue_orderIso]
    by_cases hl : l = i
    · subst hl
      simp
    · have h1 : (S.orderIsoOfFin h l : Fin n) ≠ S.orderIsoOfFin h i := fun h2 =>
        hl ((S.orderIsoOfFin h).injective (Subtype.ext h2))
      rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne h1]
  · have h1 : j ≠ S.orderIsoOfFin h i := fun h2 => hj (h2 ▸ (S.orderIsoOfFin h i).2)
    rw [glue_of_notMem h _ _ hj, Pi.single_eq_of_ne h1, Pi.zero_apply]

theorem hasFDerivAt_glue (S : Finset (Fin n)) (h : S.card = k) (z : {j // j ∉ S} → E3)
    (y : Pos k) : HasFDerivAt (fun y => glue S h y z) (glueL S h) y := by
  have h1 : (fun y => glue S h y z) = fun y => glueL S h y + glue S h 0 z :=
    funext fun y => glue_eq_add S h y z
  rw [h1]
  exact (glueL S h).hasFDerivAt.add_const _

/-- For a test function `φ` of all electrons, `y ↦ φ(glue y z)` is a test function, for every
`z`. -/
theorem isTestFunction_glue (S : Finset (Fin n)) (h : S.card = k) {φ : Pos n → ℂ}
    (hφ : IsTestFunction φ) (z : {j // j ∉ S} → E3) :
    IsTestFunction fun y => φ (glue S h y z) := by
  constructor
  · have h1 : (fun y => φ (glue S h y z)) = fun y => φ (glueL S h y + glue S h 0 z) :=
      funext fun y => by rw [glue_eq_add]
    rw [h1]
    exact hφ.1.comp ((glueL S h).contDiff.add contDiff_const)
  · have hc : Continuous fun (x : Pos n) (i : Fin k) => x (S.orderIsoOfFin h i) :=
      continuous_pi fun i => continuous_apply _
    refine HasCompactSupport.intro (hφ.2.isCompact.image hc) fun y hy => ?_
    by_contra h1
    exact hy ⟨glue S h y z, subset_tsupport _ h1, funext fun i => glue_orderIso S h y z i⟩

/-- The derivative in the `i`-th electron of the group commutes with gluing. -/
theorem partialDeriv_glue (S : Finset (Fin n)) (h : S.card = k) {φ : Pos n → ℂ}
    (hφ : IsTestFunction φ) (z : {j // j ∉ S} → E3) (i : Fin k) (a : Fin 3) (y : Pos k) :
    partialDeriv (fun y => φ (glue S h y z)) i a y
      = partialDeriv φ (S.orderIsoOfFin h i) a (glue S h y z) := by
  have h1 := ((hφ.1.differentiable (by simp) (glue S h y z)).hasFDerivAt).comp y
    (hasFDerivAt_glue S h z y)
  have h2 : fderiv ℝ (fun y => φ (glue S h y z)) y
      = (fderiv ℝ φ (glue S h y z)).comp (glueL S h) := h1.fderiv
  rw [partialDeriv, partialDeriv, h2, ContinuousLinearMap.comp_apply, glueL_single]

/-- Every fibre of a function in `C_c^∞` is in `C_c^∞`. -/
theorem smooth_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n} (hJ : Smooth J)
    (t' : {j // j ∉ S} → Fin 2) (z : {j // j ∉ S} → E3) : Smooth (fibre S h J t' z) :=
  fun t => isTestFunction_glue S h (hJ (glue S h t t')) z

/-- `∂/∂y_{i,a}` of a fibre is the fibre of the derivative in the `i`-th electron of `S`. -/
theorem partialDeriv_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n} (hJ : Smooth J)
    (t' : {j // j ∉ S} → Fin 2) (z : {j // j ∉ S} → E3) (t : Spin k) (i : Fin k) (a : Fin 3)
    (y : Pos k) : partialDeriv (fibre S h J t' z t) i a y
      = partialDeriv (J (glue S h t t')) (S.orderIsoOfFin h i) a (glue S h y z) :=
  partialDeriv_glue S h (hJ (glue S h t t')) z i a y

/-- Every fibre of a function that is antisymmetric in the electrons of `S` is antisymmetric. -/
theorem antisymm_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n}
    (hJ : AntisymmOn S J) (t' : {j // j ∉ S} → Fin 2) (z : {j // j ∉ S} → E3) :
    Antisymm (fibre S h J t' z) := by
  intro π _ t y
  rw [fibre, glue_comp_perm, glue_comp_perm,
    hJ _ (fun j hj => Equiv.Perm.extendDomain_apply_not_subtype _ _ hj),
    Equiv.Perm.sign_extendDomain, fibre]

/-- If the electrons of `S` in `J` are in `U`, so are all electrons of every fibre. -/
theorem suppIn_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n} {U : Set E3}
    (hJ : SuppIn U S J) (t' : {j // j ∉ S} → Fin 2) (z : {j // j ∉ S} → E3) :
    SuppIn U Finset.univ (fibre S h J t' z) := fun t y h1 i _ => by
  have h2 := hJ _ _ h1 (S.orderIsoOfFin h i) (S.orderIsoOfFin h i).2
  rwa [glue_orderIso] at h2

/-! ## Integration over the fibres -/

/-- Integrability in the glued configuration is integrability in the pair (inside, outside). -/
theorem integrable_glue_iff {E : Type*} [NormedAddCommGroup E] (S : Finset (Fin n))
    (h : S.card = k) {G : Pos n → E} :
    Integrable (fun p : Pos k × ({j // j ∉ S} → E3) => G (glue S h p.1 p.2))
      (volume.prod volume) ↔ Integrable G := by
  have h1 := (measurePreserving_gluePos S h).integrable_comp_emb (g := G)
    (gluePos S h).measurableEmbedding
  simpa only [Function.comp_def, gluePos_apply, Measure.volume_eq_prod] using h1

/-- Fubini along the gluing, for functions with values in a normed space: the inner integral is
integrable, and `∫ G = ∫ dz ∫ dy G(glue y z)`. -/
theorem integral_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset (Fin n))
    (h : S.card = k) {G : Pos n → E} (hG : Integrable G) :
    Integrable (fun z : {j // j ∉ S} → E3 => ∫ y, G (glue S h y z)) ∧
      ∫ x, G x = ∫ z, ∫ y, G (glue S h y z) := by
  have h1 := (integrable_glue_iff S h).2 hG
  refine ⟨h1.integral_prod_right, ?_⟩
  rw [← (measurePreserving_gluePos S h).integral_comp' G, Measure.volume_eq_prod]
  simp only [gluePos_apply]
  exact integral_prod_symm _ h1

/-- Fubini with spins: `∑_s ∫ F_s = ∑_{t'} ∫ dz ∑_t ∫ dy F_{glue t t'}(glue y z)`, and the function
of `z` on the right is integrable. -/
theorem sum_integral_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (Fin n)) (h : S.card = k) {F : Spin n → Pos n → E}
    (hF : ∀ s, Integrable (F s)) :
    (∀ t', Integrable fun z : {j // j ∉ S} → E3 =>
      ∑ t, ∫ y, F (glue S h t t') (glue S h y z)) ∧
    ∑ s, ∫ x, F s x = ∑ t', ∫ z, ∑ t, ∫ y, F (glue S h t t') (glue S h y z) := by
  refine ⟨fun t' => integrable_finsetSum _ fun t _ => (integral_glue S h (hF _)).1, ?_⟩
  rw [sum_spin_glue S h]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [integral_finsetSum _ fun t _ => (integral_glue S h (hF _)).1]
  exact Finset.sum_congr rfl fun t _ => (integral_glue S h (hF _)).2

/-- `⟨F⟩_J` is the integral over the other electrons of `⟨F(·, z)⟩` in the fibres, if `F |J|²` is
integrable. -/
theorem mean_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n} {F : Pos n → ℝ}
    (hF : ∀ s, Integrable fun x => F x * ‖J s x‖ ^ 2) :
    (∀ t', Integrable fun z => mean (fibre S h J t' z) fun y => F (glue S h y z)) ∧
    mean J F = ∑ t', ∫ z, mean (fibre S h J t' z) fun y => F (glue S h y z) :=
  sum_integral_glue S h hF

/-- `‖J‖² = ∑_{t'} ∫ dz ‖fibre‖²` for `J ∈ L²`. -/
theorem nSq_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n} (hJ : L2 J) :
    (∀ t', Integrable fun z => nSq (fibre S h J t' z)) ∧
    nSq J = ∑ t', ∫ z, nSq (fibre S h J t' z) :=
  sum_integral_glue S h fun s => ((memLp_two_iff (J s)).1 (hJ s)).2

/-- Functions in `C_c^∞` are in `L²`. -/
theorem Smooth.l2 {J : Wavefn n} (hJ : Smooth J) : L2 J := fun s => (hJ s).memLp_two

/-- The kinetic energy of the electrons in `S` is the integral over the other electrons of the
kinetic energies of the fibres. -/
theorem kinOn_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n} (hJ : Smooth J) :
    (∀ t', Integrable fun z => kinOn Finset.univ (fibre S h J t' z)) ∧
    kinOn S J = ∑ t', ∫ z, kinOn Finset.univ (fibre S h J t' z) := by
  have hi : ∀ (i : Fin k) (a : Fin 3) (s : Spin n),
      Integrable fun x => ‖partialDeriv (J s) (S.orderIsoOfFin h i) a x‖ ^ 2 := fun i a s =>
    ((memLp_two_iff _).1 ((hJ s).partialDeriv _ a).memLp_two).2
  have h1 : ∀ t' (z : {j // j ∉ S} → E3), kinOn Finset.univ (fibre S h J t' z)
      = ∑ i : Fin k, ∑ a, ∑ t, ∫ y,
        ‖partialDeriv (J (glue S h t t')) (S.orderIsoOfFin h i) a (glue S h y z)‖ ^ 2 := by
    intro t' z
    simp only [kinOn, partialDeriv_fibre S h hJ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : kinOn S J = ∑ i : Fin k, ∑ a, ∑ s, ∫ x,
      ‖partialDeriv (J s) (S.orderIsoOfFin h i) a x‖ ^ 2 := by
    rw [kinOn, Finset.sum_comm, sum_orderIso S h]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h3 := fun i a => sum_integral_glue S h (hi i a)
  simp only [h1]
  refine ⟨fun t' => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    (h3 i a).1 t', ?_⟩
  rw [h2]
  simp only [fun i a => (h3 i a).2]
  have h4 : ∀ t', ∫ z : {j // j ∉ S} → E3, ∑ i : Fin k, ∑ a, ∑ t, ∫ y,
        ‖partialDeriv (J (glue S h t t')) (S.orderIsoOfFin h i) a (glue S h y z)‖ ^ 2
      = ∑ i : Fin k, ∑ a, ∫ z : {j // j ∉ S} → E3, ∑ t, ∫ y,
        ‖partialDeriv (J (glue S h t t')) (S.orderIsoOfFin h i) a (glue S h y z)‖ ^ 2 := by
    intro t'
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => (h3 i a).1 t']
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun a _ => (h3 i a).1 t'
  simp only [h4]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

/-- `coulOn Y S |J_s|²` is integrable for `J ∈ C_c^∞`. -/
theorem integrable_coulOn_mul_sq (Y : Finset E3) (S : Finset (Fin n)) {J : Wavefn n}
    (hJ : Smooth J) (s : Spin n) : Integrable fun x => coulOn Y S x * ‖J s x‖ ^ 2 := by
  have h1 := (ScalarSpace.IsWeight.sum S fun j => ScalarSpace.IsWeight.sum Y fun a =>
    ScalarSpace.isWeight_attraction j a).integrable (.ofTest _ (hJ s))
  have h2 := (ScalarSpace.IsWeight.sum S fun j => ScalarSpace.IsWeight.sum
    (S.filter fun l => j < l) fun l =>
      ScalarSpace.isWeight_repulsion j l).integrable (.ofTest _ (hJ s))
  have h3 := ((memLp_two_iff (J s)).1 (hJ s).memLp_two).2.const_mul (nucRep Y)
  refine ((h1.neg.add h2).add h3).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.neg_apply, H1Fun.ofTest, coulOn]
  ring

/-- `form_Y(S; J)` is the integral over the other electrons of the energies of the fibres. -/
theorem formOn_fibre (Y : Finset E3) (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n}
    (hJ : Smooth J) :
    (∀ t', Integrable fun z => formOn Y Finset.univ (fibre S h J t' z)) ∧
    formOn Y S J = ∑ t', ∫ z, formOn Y Finset.univ (fibre S h J t' z) := by
  obtain ⟨h1, h2⟩ := kinOn_fibre S h hJ
  obtain ⟨h3, h4⟩ := mean_fibre S h (integrable_coulOn_mul_sq Y S hJ)
  simp only [coulOn_glue] at h3 h4
  refine ⟨fun t' => ((h1 t').const_mul (1 / 2)).add (h3 t'), ?_⟩
  rw [formOn, h2, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← integral_const_mul, ← integral_add ((h1 t').const_mul (1 / 2)) (h3 t')]
  rfl

/-! ## The overlap of the fibres with a fixed function -/

/-- Cauchy–Schwarz: `|⟨f, g⟩|² ≤ ‖f‖² ‖g‖²`. -/
theorem norm_ovl_sq_le {f g : Wavefn k} (hf : L2 f) (hg : L2 g) :
    ‖ovl f g‖ ^ 2 ≤ nSq f * nSq g := by
  have h0 : ∀ (φ : Wavefn k) s, 0 ≤ ∫ x, ‖φ s x‖ ^ 2 := fun φ s =>
    integral_nonneg fun _ => sq_nonneg _
  have h1 : ∀ s, ‖∫ x, conj (f s x) * g s x‖
      ≤ Real.sqrt (∫ x, ‖f s x‖ ^ 2) * Real.sqrt (∫ x, ‖g s x‖ ^ 2) := fun s => by
    rw [← inner_toLp (hf s) (hg s), ← norm_toLp_sq (hf s), ← norm_toLp_sq (hg s),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact norm_inner_le_norm _ _
  have h2 : ‖ovl f g‖
      ≤ ∑ s, Real.sqrt (∫ x, ‖f s x‖ ^ 2) * Real.sqrt (∫ x, ‖g s x‖ ^ 2) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => h1 s)
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  simp only [Real.sq_sqrt (h0 _ _), nSq]

/-- For almost all positions of the other electrons the fibre of an `L²` function is in `L²`. -/
theorem ae_l2_fibre (S : Finset (Fin n)) (h : S.card = k) {J : Wavefn n} (hJ : L2 J)
    (t' : {j // j ∉ S} → Fin 2) : ∀ᵐ z, L2 (fibre S h J t' z) := by
  refine Filter.eventually_all.2 fun t => ?_
  have h1 := ((memLp_two_iff _).1 (hJ (glue S h t t')))
  have h2 : AEStronglyMeasurable
      (fun p : Pos k × ({j // j ∉ S} → E3) => J (glue S h t t') (glue S h p.1 p.2))
      (volume.prod volume) := by
    have := h1.1.comp_measurePreserving (measurePreserving_gluePos S h)
    simpa only [Function.comp_def, gluePos_apply, Measure.volume_eq_prod] using this
  filter_upwards [h2.prodMk_right, ((integrable_glue_iff S h).2 h1.2).prod_left_ae] with z h3 h4
  exact (memLp_two_iff _).2 ⟨h3, h4⟩

/-- `z ↦ ⟨u, fibre⟩` is measurable (Fubini). -/
theorem aestronglyMeasurable_ovl_fibre (S : Finset (Fin n)) (h : S.card = k) {u : Wavefn k}
    (hu : L2 u) {J : Wavefn n} (hJ : L2 J) (t' : {j // j ∉ S} → Fin 2) :
    AEStronglyMeasurable (fun z => ovl u (fibre S h J t' z)) volume := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun t _ => ?_
  have h1 : AEStronglyMeasurable
      (fun p : Pos k × ({j // j ∉ S} → E3) => J (glue S h t t') (glue S h p.1 p.2))
      (volume.prod volume) := by
    have := (hJ (glue S h t t')).aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_gluePos S h)
    simpa only [Function.comp_def, gluePos_apply, Measure.volume_eq_prod] using this
  exact ((Complex.continuous_conj.comp_aestronglyMeasurable
    (hu t).aestronglyMeasurable.comp_fst).mul h1).prod_swap.integral_prod_right'

/-- `z ↦ |⟨u, fibre⟩|²` is integrable for `u, J ∈ L²`, being at most `‖u‖² ‖fibre‖²`. -/
theorem integrable_norm_ovl_fibre_sq (S : Finset (Fin n)) (h : S.card = k) {u : Wavefn k}
    (hu : L2 u) {J : Wavefn n} (hJ : L2 J) (t' : {j // j ∉ S} → Fin 2) :
    Integrable fun z => ‖ovl u (fibre S h J t' z)‖ ^ 2 := by
  refine (((nSq_fibre S h hJ).1 t').const_mul (nSq u)).mono'
    ((aestronglyMeasurable_ovl_fibre S h hu hJ t').norm.pow 2) ?_
  filter_upwards [ae_l2_fibre S h hJ t'] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_ovl_sq_le hu hz

/-- `z ↦ ‖fibre‖² - ∑_i |⟨u_i, fibre⟩|²` is integrable for `u_i, J ∈ L²`; so `excOn u S J` is an
integral of an integrable function. -/
theorem integrable_defect_fibre (S : Finset (Fin n)) (h : S.card = k) {u : Fin r → Wavefn k}
    (hu : ∀ i, L2 (u i)) {J : Wavefn n} (hJ : L2 J) (t' : {j // j ∉ S} → Fin 2) :
    Integrable fun z => defect u (fibre S h J t' z) :=
  ((nSq_fibre S h hJ).1 t').sub
    (integrable_finsetSum _ fun i _ => integrable_norm_ovl_fibre_sq S h (hu i) hJ t')

/-- `excOn u S J = ‖J‖² - ∑_i ∑_{t'} ∫ dz |⟨u_i, fibre⟩|²`. -/
theorem excOn_eq (S : Finset (Fin n)) (h : S.card = k) {u : Fin r → Wavefn k}
    (hu : ∀ i, L2 (u i)) {J : Wavefn n} (hJ : L2 J) :
    excOn u S h J = nSq J - ∑ i, ∑ t', ∫ z, ‖ovl (u i) (fibre S h J t' z)‖ ^ 2 := by
  have h1 := fun i t' => integrable_norm_ovl_fibre_sq S h (hu i) hJ t'
  rw [(nSq_fibre S h hJ).2, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← integral_finsetSum _ fun i _ => h1 i t',
    ← integral_sub ((nSq_fibre S h hJ).1 t') (integrable_finsetSum _ fun i _ => h1 i t')]
  rfl

/-! ## The node -/

/-- `∑_{j ∈ S} D(x_j) |J_s|²` is integrable for bounded measurable `D` and `J ∈ L²`. -/
theorem integrable_sum_mul_sq (S : Finset (Fin n)) {D : E3 → ℝ} (hD : Measurable D)
    (hM : ∃ M, ∀ x, |D x| ≤ M) {J : Wavefn n} (hJ : L2 J) (s : Spin n) :
    Integrable fun x => (∑ j ∈ S, D (x j)) * ‖J s x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hM
  have h1 : Measurable fun x : Pos n => ∑ j ∈ S, D (x j) :=
    Finset.measurable_fun_sum _ fun j _ => hD.comp (measurable_pi_apply j)
  refine ((memLp_two_iff _).1 (hJ s)).2.bdd_mul (c := ∑ _j ∈ S, M) h1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hM (x j))

/-- **A3, transfer to slices.**  If
`e ‖f‖² + γ (‖f‖² - ‖P_u f‖²) ≤ form_Y(f) - ⟨∑_j D(x_j)⟩_f` for all `f ∈ C_c^∞` of `k` electrons in
`U` (antisymmetric, if `anti`), then `e ‖J‖² + γ excOn u S J ≤ form_Y(S; J) - ⟨∑_{j ∈ S} D(x_j)⟩_J`
for every `J ∈ C_c^∞` of `n` electrons whose electrons of the group `S`, `|S| = k`, are in `U`
(antisymmetric on `S`, if `anti`). -/
theorem A3_SliceTransfer_holds : A3_SliceTransfer := by
  intro anti n k r S h Y U D e γ u hD hM hu hyp J hJ ha hs
  obtain ⟨i1, e1⟩ := nSq_fibre S h hJ.l2
  have i2 := integrable_defect_fibre S h hu hJ.l2
  obtain ⟨i3, e3⟩ := formOn_fibre Y S h hJ
  obtain ⟨i4, e4⟩ := mean_fibre S h (integrable_sum_mul_sq S hD hM hJ.l2)
  simp only [sum_glue] at i4 e4
  rw [e1, excOn, e3, e4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t' _ => ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i1 t').const_mul e) ((i2 t').const_mul γ), ← integral_sub (i3 t') (i4 t')]
  exact integral_mono (((i1 t').const_mul e).add ((i2 t').const_mul γ)) ((i3 t').sub (i4 t'))
    fun z => hyp _ (smooth_fibre S h hJ t' z) (fun h1 => antisymm_fibre S h (ha h1) t' z)
      (suppIn_fibre S h hs t' z)

end D69N
