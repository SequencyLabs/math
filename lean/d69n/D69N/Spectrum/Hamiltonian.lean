/-
D69N formalization, spectral bridge: the Hamiltonian of the papers and the bottom of its spectrum.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Spectrum.HamiltonianAux

/-!
# The Hamiltonian of the papers and the bottom of its spectrum

The papers define `E_N(Y,Z) := min σ(H_N(Y,Z))` for the self-adjoint operator
`H_N(Y,Z) = κ Σ_j (−Δ_{x_j}) + g I_N(Y,Z)` on the antisymmetric space `L²_a`, with domain `H²_a`
(AL p. 4; AOZ p. 5 with (1.12)).  The project defines `groundEnergy κ g N mol` as the infimum of the
quadratic form over the normalized states.  This file proves that the two numbers are equal.

* `formalHamiltonian` is the differential expression, `IsPaperHamiltonian` says what is used of the
  papers' assertions: the operator is self-adjoint on `L²_a`, it acts by the differential expression
  on antisymmetric `C_c^∞` functions, and its domain is contained in `H¹`.  The papers' wording
  implies this (`StatedByPapers.isPaperHamiltonian` in `PaperOperator.lean`).
* `exists_paperHamiltonian`, `IsPaperHamiltonian.unique`: for `κ > 0`, `g ≥ 0` there is exactly one
  such operator.
* `IsPaperHamiltonian.isLeast_spectrum`: `groundEnergy κ g N mol` is the least real number outside
  its resolvent set.  By `IsPaperHamiltonian.im_eq_zero` there are no other points outside the
  resolvent set than real ones, so `groundEnergy κ g N mol = min σ(H_N(Y,Z))`.

## Method

The operator is the operator of the closed form `energyForm` on `H¹_a` (`FormOperator.lean`).  If
`H` satisfies `IsPaperHamiltonian` and `f ∈ D(H)`, then `a(f, ψ) = ⟪H f, ψ⟫` for antisymmetric
`ψ ∈ C_c^∞`, hence for all `ψ ∈ H¹_a` by density: `H` is contained in the operator of the form.
A self-adjoint operator has no proper self-adjoint extension, so the two are equal.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## The operator of the papers -/

/-- The differential expression `κ Σ_j (−Δ_{x_j}) φ + g I_N(Y,Z) φ` on a smooth function. -/
noncomputable def formalHamiltonian (κ g : ℝ) (mol : Molecule) {N : ℕ} (φ : Pos N → ℂ)
    (x : Pos N) : ℂ :=
  (κ : ℂ) * ∑ j : Fin N, ∑ a : Fin 3, -partialDeriv (partialDeriv φ j a) j a x
    + ((g * coulomb mol N x : ℝ) : ℂ) * φ x

/-- What we use of the papers' assertions about their Hamiltonian (AL p. 4 after (2); AOZ p. 5 after
(1.6), (1.12), (1.14)): it is self-adjoint on `L²_a`, it acts by the differential expression on
antisymmetric `C_c^∞` functions, and its domain is contained in `H¹`.  The papers say more, namely
that the domain is `H²_a`; this implies the last two clauses and is not proved here.  By
`exists_paperHamiltonian` and `IsPaperHamiltonian.unique` exactly one operator has these properties
when `κ > 0`, `g ≥ 0`.  For a molecule that is not `Valid` (two nuclei at one point) `coulomb` omits
the infinite repulsion, and the operator is not one of the papers'. -/
structure IsPaperHamiltonian (κ g : ℝ) (N : ℕ) (mol : Molecule)
    (H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N) : Prop where
  selfAdjoint : IsSelfAdjoint H
  apply_core : ∀ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x),
    ∃ hf : (H1State.ofTestFunction ψ hψ hanti).toL2 ∈ H.domain, ∀ s,
      ((H ⟨_, hf⟩ : L2Spin N) s : Pos N → ℂ) =ᵐ[volume] formalHamiltonian κ g mol (ψ s)
  domain_le : ∀ f ∈ H.domain, ∃ Φ : H1State N, Φ.toL2 = f

/-! ## The differential expression on antisymmetric test functions -/

variable {N : ℕ}

/-- The differential expression maps antisymmetric wavefunctions to antisymmetric wavefunctions. -/
theorem formalHamiltonian_antisymm (κ g : ℝ) (mol : Molecule) {ψ : Wavefn N}
    (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x)
    (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N) :
    formalHamiltonian κ g mol (ψ (s ∘ π)) (x ∘ π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * formalHamiltonian κ g mol (ψ s) x := by
  have h1 := fun (j : Fin N) (a : Fin 3) =>
    partialDeriv_perm_relation (hψ s) (hψ (s ∘ π)) (hanti π s) j a
  have h2 := fun (j : Fin N) (a : Fin 3) => partialDeriv_perm_relation
    ((hψ s).partialDeriv (π j) a) ((hψ (s ∘ π)).partialDeriv j a) (h1 j a) j a x
  have h3 : ∑ j : Fin N, ∑ a : Fin 3, -partialDeriv (partialDeriv (ψ (s ∘ π)) j a) j a (x ∘ π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ)
        * ∑ j : Fin N, ∑ a : Fin 3, -partialDeriv (partialDeriv (ψ s) j a) j a x := by
    simp only [h2, ← mul_neg, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp π fun j => ∑ a : Fin 3, -partialDeriv (partialDeriv (ψ s) j a) j a x
  rw [formalHamiltonian, formalHamiltonian, h3, coulomb_comp_perm, hanti]
  ring

/-- The differential expression maps `C_c^∞` into `L²`. -/
theorem memLp_formalHamiltonian (κ g : ℝ) (mol : Molecule) {φ : Pos N → ℂ}
    (hφ : IsTestFunction φ) : MemLp (formalHamiltonian κ g mol φ) 2 volume := by
  have h1 : MemLp (fun x => (κ : ℂ) *
      ∑ j : Fin N, ∑ a : Fin 3, -partialDeriv (partialDeriv φ j a) j a x) 2 volume :=
    (memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun a _ =>
      ((hφ.partialDeriv j a).partialDeriv j a).memLp_two.neg).const_mul _
  have h2 : MemLp (fun x => ((g * coulomb mol N x : ℝ) : ℂ) * φ x) 2 volume := by
    simpa only [Complex.ofReal_mul, mul_assoc] using (memLp_coulomb_mul mol hφ).const_mul (g : ℂ)
  exact h1.add h2

/-- The class in `L²_a` of the differential expression applied to an antisymmetric wavefunction with
`C_c^∞` components. -/
noncomputable def coreAction (κ g : ℝ) (mol : Molecule) (ψ : Wavefn N)
    (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) : AntisymL2 N :=
  ⟨WithLp.toLp 2 fun s => (memLp_formalHamiltonian κ g mol (hψ s)).toLp _, fun π s => by
    filter_upwards [(memLp_formalHamiltonian κ g mol (hψ s)).coeFn_toLp,
      (measurePreserving_comp_perm π).quasiMeasurePreserving.ae
        (memLp_formalHamiltonian κ g mol (hψ (s ∘ π))).coeFn_toLp] with x h1 h2
    rw [h1, h2, formalHamiltonian_antisymm κ g mol hψ hanti π s x]⟩

/-- The components of `coreAction` are represented by the differential expression. -/
theorem coeFn_coreAction (κ g : ℝ) (mol : Molecule) (ψ : Wavefn N)
    (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) (s : Spin N) :
    ((coreAction κ g mol ψ hψ hanti : L2Spin N) s : Pos N → ℂ)
      =ᵐ[volume] formalHamiltonian κ g mol (ψ s) :=
  (memLp_formalHamiltonian κ g mol (hψ s)).coeFn_toLp

/-- One spin component of Green's formula: `∫ conj(κ Σ_j (−Δ_j)φ + g I_N φ) F
= κ Σ_j Σ_a ∫ conj(∂_{j,a}φ) ∂_{j,a}F + g ∫ I_N conj(φ) F` for `φ ∈ C_c^∞` and `F ∈ H¹`. -/
theorem integral_conj_formalHamiltonian_mul (κ g : ℝ) (mol : Molecule) {φ : Pos N → ℂ}
    (hφ : IsTestFunction φ) (Φ : H1State N) (s : Spin N) :
    ∫ x, starRingEnd ℂ (formalHamiltonian κ g mol φ x) * Φ.ψ s x
      = κ * (∑ j : Fin N, ∑ a : Fin 3,
            ∫ x, starRingEnd ℂ (partialDeriv φ j a x) * Φ.grad j a s x)
        + g * ∫ x, (coulomb mol N x : ℂ) * (starRingEnd ℂ (φ x) * Φ.ψ s x) := by
  have h1 : ∀ (j : Fin N) (a : Fin 3), Integrable fun x =>
      starRingEnd ℂ (-partialDeriv (partialDeriv φ j a) j a x) * Φ.ψ s x := fun j a =>
    integrable_conj_mul ((hφ.partialDeriv j a).partialDeriv j a).memLp_two.neg (Φ.ψ_memLp s)
  have h2 : Integrable fun x => (coulomb mol N x : ℂ) * (starRingEnd ℂ (φ x) * Φ.ψ s x) := by
    simpa only [map_mul, Complex.conj_ofReal, mul_assoc] using
      integrable_conj_mul (memLp_coulomb_mul mol hφ) (Φ.ψ_memLp s)
  have e : ∀ x, starRingEnd ℂ (formalHamiltonian κ g mol φ x) * Φ.ψ s x
      = κ * (∑ j : Fin N, ∑ a : Fin 3,
            starRingEnd ℂ (-partialDeriv (partialDeriv φ j a) j a x) * Φ.ψ s x)
        + g * ((coulomb mol N x : ℂ) * (starRingEnd ℂ (φ x) * Φ.ψ s x)) := fun x => by
    simp only [formalHamiltonian, map_add, map_mul, map_sum, Complex.conj_ofReal,
      Complex.ofReal_mul, ← Finset.sum_mul]
    ring
  have h3 : ∀ j : Fin N, Integrable fun x => ∑ a : Fin 3,
      starRingEnd ℂ (-partialDeriv (partialDeriv φ j a) j a x) * Φ.ψ s x := fun j =>
    integrable_finsetSum _ fun a _ => h1 j a
  simp only [e]
  rw [integral_add ((integrable_finsetSum _ fun j _ => h3 j).const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => h3 j]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun a _ => h1 j a]
  exact Finset.sum_congr rfl fun a _ => (integral_conj_partialDeriv_mul hφ (Φ.weak j a s)).symm

/-- **Green's formula.**  For an antisymmetric wavefunction `ψ` with `C_c^∞` components and
`v ∈ H¹_a`: `a(ψ, v) = ⟪κ Σ_j (−Δ_{x_j}) ψ + g I_N(Y,Z) ψ, v⟫`. -/
theorem energyForm_core (κ g : ℝ) (mol : Molecule) (ψ : Wavefn N)
    (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) (v : FormSpace N) :
    energyForm κ g N mol (H1State.ofTestFunction ψ hψ hanti).toForm v
      = inner ℂ (coreAction κ g mol ψ hψ hanti) (formIncl N v) := by
  obtain ⟨Φ, rfl⟩ := FormSpace.exists_state v
  have h : inner ℂ (coreAction κ g mol ψ hψ hanti) Φ.toL2
      = ∑ s : Spin N, ∫ x, starRingEnd ℂ (formalHamiltonian κ g mol (ψ s) x) * Φ.ψ s x := by
    rw [Submodule.coe_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun s _ =>
      inner_toLp (memLp_formalHamiltonian κ g mol (hψ s)) (Φ.ψ_memLp s)
  rw [energyForm_toForm_eq, Φ.formIncl_toForm, h]
  simp only [integral_conj_formalHamiltonian_mul κ g mol (hψ _), Finset.sum_add_distrib,
    ← Finset.mul_sum, H1State.ofTestFunction_ψ, H1State.ofTestFunction_grad]

/-! ## Existence and uniqueness -/

/-- The energy form is a closed, densely defined Hermitian form on `L²_a`, bounded from below. -/
theorem isClosedForm_energyForm {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (N : ℕ) (mol : Molecule) :
    IsClosedForm (V := FormSpace N) (formIncl N) (energyForm κ g N mol) where
  injective := formIncl_injective N
  denseRange := formIncl_denseRange N
  hermitian := energyForm_hermitian κ g mol
  garding := energyForm_garding hκ hg N mol

/-- The operator of the energy form is a Hamiltonian in the sense of the papers. -/
theorem isPaperHamiltonian_of_isFormOperator {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g)
    {mol : Molecule} {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N}
    (hH : IsFormOperator (V := FormSpace N) (formIncl N) (energyForm κ g N mol) H) :
    IsPaperHamiltonian κ g N mol H where
  selfAdjoint := (isClosedForm_energyForm hκ hg N mol).isSelfAdjoint hH
  apply_core := fun ψ hψ hanti => by
    obtain ⟨hf, h⟩ := hH.exists_apply_eq (energyForm_core κ g mol ψ hψ hanti)
    refine ⟨hf, fun s => ?_⟩
    have e : H ⟨(H1State.ofTestFunction ψ hψ hanti).toL2, hf⟩ = coreAction κ g mol ψ hψ hanti := h
    rw [e]
    exact coeFn_coreAction κ g mol ψ hψ hanti s
  domain_le := fun f hf => by
    obtain ⟨u, hu, -⟩ := hH.exists_rep ⟨f, hf⟩
    obtain ⟨Φ, rfl⟩ := FormSpace.exists_state u
    exact ⟨Φ, hu⟩

/-- **Existence of the Hamiltonian.**  For `κ > 0` and `g ≥ 0` there is a self-adjoint operator on
`L²_a`, with domain contained in `H¹`, which acts by `κ Σ_j (−Δ_{x_j}) + g I_N(Y,Z)` on
antisymmetric `C_c^∞` functions. -/
theorem exists_paperHamiltonian {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (N : ℕ) (mol : Molecule) :
    ∃ H, IsPaperHamiltonian κ g N mol H := by
  obtain ⟨H, hH⟩ := (isClosedForm_energyForm hκ hg N mol).exists_formOperator
  exact ⟨H, isPaperHamiltonian_of_isFormOperator hκ hg hH⟩

/-- On antisymmetric `C_c^∞` functions the operator is given by `coreAction`. -/
theorem IsPaperHamiltonian.apply_core_eq {κ g : ℝ} {mol : Molecule}
    {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : IsPaperHamiltonian κ g N mol H) (ψ : Wavefn N)
    (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) :
    ∃ hf : (H1State.ofTestFunction ψ hψ hanti).toL2 ∈ H.domain,
      H ⟨_, hf⟩ = coreAction κ g mol ψ hψ hanti := by
  obtain ⟨hf, hs⟩ := h.apply_core ψ hψ hanti
  exact ⟨hf, Subtype.ext (PiLp.ext fun s => Lp.ext
    ((hs s).trans (coeFn_coreAction κ g mol ψ hψ hanti s).symm))⟩

/-- If `f = Φ` is in the domain of `H`, then `a(Φ, v) = ⟪H f, v⟫` for all `v ∈ H¹_a`: this holds for
antisymmetric `v ∈ C_c^∞` because `H` is symmetric, and these are dense in `H¹_a`. -/
theorem IsPaperHamiltonian.energyForm_eq_inner {κ g : ℝ} {mol : Molecule}
    {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : IsPaperHamiltonian κ g N mol H) (Φ : H1State N)
    (hf : Φ.toL2 ∈ H.domain) (v : FormSpace N) :
    energyForm κ g N mol Φ.toForm v = inner ℂ (H ⟨_, hf⟩) (formIncl N v) := by
  have hsymm : H.IsFormalAdjoint H := by
    have h1 := LinearPMap.adjoint_isFormalAdjoint h.selfAdjoint.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp h.selfAdjoint] at h1
  refine congrFun (Continuous.ext_on (dense_testFunctions_formSpace N)
    (energyForm κ g N mol Φ.toForm).continuous
    (continuous_const.inner (formIncl N).continuous) ?_) v
  rintro _ ⟨ψ, hψ, hanti, rfl⟩
  obtain ⟨hf', hs⟩ := h.apply_core_eq ψ hψ hanti
  change energyForm κ g N mol Φ.toForm (H1State.ofTestFunction ψ hψ hanti).toForm
    = inner ℂ (H ⟨_, hf⟩) (H1State.ofTestFunction ψ hψ hanti).toL2
  rw [energyForm_hermitian, energyForm_core, inner_conj_symm, Φ.formIncl_toForm, ← hs]
  exact (hsymm ⟨_, hf⟩ ⟨_, hf'⟩).symm

/-- A Hamiltonian in the sense of the papers is the operator of the energy form. -/
theorem IsPaperHamiltonian.isFormOperator {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {mol : Molecule}
    {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : IsPaperHamiltonian κ g N mol H) :
    IsFormOperator (V := FormSpace N) (formIncl N) (energyForm κ g N mol) H := by
  obtain ⟨T, hT⟩ := (isClosedForm_energyForm hκ hg N mol).exists_formOperator
  have key : ∀ x : H.domain, ∃ hf : (x : AntisymL2 N) ∈ T.domain, T ⟨x, hf⟩ = H x := by
    rintro ⟨f, hf⟩
    obtain ⟨Φ, rfl⟩ := h.domain_le f hf
    exact hT.exists_apply_eq (h.energyForm_eq_inner Φ hf)
  have hle : H ≤ T := by
    refine ⟨fun f hf => (key ⟨f, hf⟩).1, fun x y hxy => ?_⟩
    obtain ⟨hf, hx⟩ := key x
    rw [← hx]
    exact congrArg T (Subtype.ext hxy)
  rwa [eq_of_le_of_isSelfAdjoint h.selfAdjoint
    ((isClosedForm_energyForm hκ hg N mol).isSelfAdjoint hT) hle]

/-- **Uniqueness of the Hamiltonian.**  For `κ > 0` and `g ≥ 0` there is at most one self-adjoint
operator on `L²_a`, with domain contained in `H¹`, which acts by `κ Σ_j (−Δ_{x_j}) + g I_N(Y,Z)` on
antisymmetric `C_c^∞` functions. -/
theorem IsPaperHamiltonian.unique {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {N : ℕ} {mol : Molecule}
    {H H' : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : IsPaperHamiltonian κ g N mol H)
    (h' : IsPaperHamiltonian κ g N mol H') : H = H' :=
  (h.isFormOperator hκ hg).unique (h'.isFormOperator hκ hg)

/-! ## The bottom of the spectrum -/

/-- The values of the energy form on the unit sphere of `L²_a` are the energies of the normalized
states. -/
theorem formValues_eq_energySet (κ g : ℝ) (N : ℕ) (mol : Molecule) :
    {e : ℝ | ∃ u : FormSpace N, ‖formIncl N u‖ = 1 ∧ (energyForm κ g N mol u u).re = e}
      = energySet κ g N mol := by
  have hn : ∀ Φ : H1State N, ‖Φ.toL2‖ = 1 ↔ Φ.normSq = 1 := fun Φ => by
    rw [← Φ.norm_toL2_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  ext e
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨Φ, rfl⟩ := FormSpace.exists_state u
    exact ⟨Φ, (hn Φ).1 hu, by rw [energyForm_self, Complex.ofReal_re]⟩
  · rintro ⟨Φ, hΦ, rfl⟩
    exact ⟨Φ.toForm, (hn Φ).2 hΦ, by rw [energyForm_self, Complex.ofReal_re]⟩

/-- Bridge B0: `E_N = min σ(H_N)`.  For `κ > 0` and `g ≥ 0` the number `groundEnergy κ g N mol`,
defined as the infimum of the energy over the normalized states, is the least real number outside
the resolvent set of the Hamiltonian of the papers. -/
theorem IsPaperHamiltonian.isLeast_spectrum {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {N : ℕ}
    {mol : Molecule} {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : IsPaperHamiltonian κ g N mol H) :
    IsLeast {t : ℝ | (t : ℂ) ∉ H.resolventSet} (groundEnergy κ g N mol) := by
  have hne : (energySet κ g N mol).Nonempty := by
    obtain ⟨Φ, hΦ⟩ := S1_holds N
    exact ⟨_, Φ, hΦ, rfl⟩
  refine (isClosedForm_energyForm hκ hg N mol).isLeast_spectrum (h.isFormOperator hκ hg) ?_ ?_
  · rw [formValues_eq_energySet]
    exact isGLB_csInf hne (S2_holds κ g hκ hg N mol)
  · rwa [formValues_eq_energySet]

/-- The spectrum is real, so the previous theorem is about the whole spectrum. -/
theorem IsPaperHamiltonian.im_eq_zero {κ g : ℝ} {N : ℕ} {mol : Molecule}
    {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : IsPaperHamiltonian κ g N mol H) {z : ℂ}
    (hz : z ∉ H.resolventSet) : z.im = 0 := by
  by_contra hne
  exact hz (mem_resolventSet_of_im_ne_zero h.selfAdjoint hne)

end D69N
