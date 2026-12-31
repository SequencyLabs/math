module

public import D69N.Spectrum.Hamiltonian

/-!
# From the wording of the papers to `IsPaperHamiltonian`

The papers assert that `H_N(Y,Z)` is self-adjoint on the antisymmetric space, has domain `H²_a` and
acts by the differential expression with the distributional Laplacian (AL p. 4; AOZ p. 5, (1.12)).
`StatedByPapers` is that wording. `StatedByPapers.isPaperHamiltonian` shows that it implies the
structure used in `Hamiltonian.lean`, so that `E_AL_isLeast_spectrum` and `E_AOZ_isLeast_spectrum`
read `E_N = min σ(H_N)` in the units of each paper.

That an operator with domain exactly `H²_a` exists (Kato's theorem) is asserted by the papers and is
not proved here. The project does not use it: `exists_paperHamiltonian` is unconditional.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {N : ℕ}

/-- `f ∈ H²`: first and second weak partial derivatives in `L²` (all of them, mixed included). -/
structure H2Data (f : AntisymL2 N) where
  d1 : Fin N → Fin 3 → Wavefn N
  d2 : Fin N → Fin 3 → Fin N → Fin 3 → Wavefn N
  d1_memLp : ∀ j a s, MemLp (d1 j a s) 2 volume
  d2_memLp : ∀ j a k b s, MemLp (d2 j a k b s) 2 volume
  weak1 : ∀ j a s, HasWeakPartial ((f : L2Spin N) s) (d1 j a s) j a
  weak2 : ∀ j a k b s, HasWeakPartial (d1 j a s) (d2 j a k b s) k b

/-- Verbatim papers: self-adjoint on `L²_a`, domain `H²_a`, action (1) resp. (1.5) with the
distributional Laplacian. -/
structure StatedByPapers (κ g : ℝ) (N : ℕ) (mol : Molecule)
    (H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N) : Prop where
  selfAdjoint : IsSelfAdjoint H
  domain_eq : ∀ f, f ∈ H.domain ↔ Nonempty (H2Data f)
  apply : ∀ (f : AntisymL2 N) (hf : f ∈ H.domain) (D : H2Data f) (s : Spin N),
    ((H ⟨f, hf⟩ : L2Spin N) s : Pos N → ℂ) =ᵐ[volume] fun x =>
      (κ : ℂ) * ∑ j : Fin N, ∑ a : Fin 3, -D.d2 j a j a s x
        + ((g * coulomb mol N x : ℝ) : ℂ) * (f : L2Spin N) s x

/-- `f ∈ L²_a` with `L²` weak first derivatives is the class of a state. -/
theorem exists_state_iff (f : AntisymL2 N) : (∃ Φ : H1State N, Φ.toL2 = f) ↔
    ∃ d : Fin N → Fin 3 → Wavefn N, (∀ j a s, MemLp (d j a s) 2 volume) ∧
      ∀ j a s, HasWeakPartial ((f : L2Spin N) s) (d j a s) j a := by
  constructor
  · rintro ⟨Φ, rfl⟩
    exact ⟨Φ.grad, Φ.grad_memLp, fun j a s =>
      (Φ.weak j a s).congr_ae (Φ.coeFn_toL2 s).symm (Filter.EventuallyEq.refl _ _)⟩
  · rintro ⟨d, hd, hw⟩
    let u : FormSpace N := ⟨WithLp.toLp 2 ((f : L2Spin N), WithLp.toLp 2 fun p =>
      WithLp.toLp 2 fun s => (hd p.1 p.2 s).toLp (d p.1 p.2 s)), f.2, fun j a s =>
        (hw j a s).congr_ae (Filter.EventuallyEq.refl _ _) (hd j a s).coeFn_toLp.symm⟩
    obtain ⟨Φ, hΦ⟩ := FormSpace.exists_state u
    refine ⟨Φ, ?_⟩
    rw [← Φ.formIncl_toForm, hΦ]
    exact Subtype.ext rfl

noncomputable def coreH2 (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) :
    H2Data (H1State.ofTestFunction ψ hψ hanti).toL2 where
  d1 := fun j a s => partialDeriv (ψ s) j a
  d2 := fun j a k b s => partialDeriv (partialDeriv (ψ s) j a) k b
  d1_memLp := fun j a s => ((hψ s).partialDeriv j a).memLp_two
  d2_memLp := fun j a k b s => (((hψ s).partialDeriv j a).partialDeriv k b).memLp_two
  weak1 := fun j a s => (hasWeakPartial_of_contDiff ((hψ s).1.of_le (by norm_cast)) j a).congr_ae
    ((H1State.ofTestFunction ψ hψ hanti).coeFn_toL2 s).symm (Filter.EventuallyEq.refl _ _)
  weak2 := fun j a k b s =>
    hasWeakPartial_of_contDiff (((hψ s).partialDeriv j a).1.of_le (by norm_cast)) k b

/-- What the papers state implies `IsPaperHamiltonian`. -/
theorem StatedByPapers.isPaperHamiltonian {κ g : ℝ} {mol : Molecule}
    {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : StatedByPapers κ g N mol H) :
    IsPaperHamiltonian κ g N mol H where
  selfAdjoint := h.selfAdjoint
  apply_core := fun ψ hψ hanti => by
    refine ⟨(h.domain_eq _).2 ⟨coreH2 ψ hψ hanti⟩, fun s => ?_⟩
    refine (h.apply _ ((h.domain_eq _).2 ⟨coreH2 ψ hψ hanti⟩) (coreH2 ψ hψ hanti) s).trans ?_
    filter_upwards [(H1State.ofTestFunction ψ hψ hanti).coeFn_toL2 s] with x hx
    rw [hx]
    rfl
  domain_le := fun f hf => by
    obtain ⟨D⟩ := (h.domain_eq f).1 hf
    exact (exists_state_iff f).2 ⟨D.d1, D.d1_memLp, D.weak1⟩

/-- AL: `E_N = min σ(H_N)`. -/
theorem E_AL_isLeast_spectrum {N : ℕ} {mol : Molecule} {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N}
    (h : IsPaperHamiltonian 1 1 N mol H) :
    IsLeast {t : ℝ | (t : ℂ) ∉ H.resolventSet} (E_AL N mol) :=
  h.isLeast_spectrum one_pos zero_le_one

/-- AOZ: `E_N = min σ(Ĥ_N)`. -/
theorem E_AOZ_isLeast_spectrum {α : ℝ} (hα : 0 ≤ α) {N : ℕ} {mol : Molecule}
    {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (h : IsPaperHamiltonian (1 / 2) α N mol H) :
    IsLeast {t : ℝ | (t : ℂ) ∉ H.resolventSet} (E_AOZ α N mol) :=
  h.isLeast_spectrum one_half_pos hα

theorem existsUnique_paperHamiltonian {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (N : ℕ)
    (mol : Molecule) : ∃! H, IsPaperHamiltonian κ g N mol H := by
  obtain ⟨H, hH⟩ := exists_paperHamiltonian hκ hg N mol
  exact ⟨H, hH, fun _ h' => h'.unique hκ hg hH⟩

/-- The whole complex spectrum. -/
theorem compl_resolventSet_eq {κ g : ℝ} {mol : Molecule} {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N}
    (h : IsPaperHamiltonian κ g N mol H) :
    (H.resolventSet)ᶜ = (fun t : ℝ => (t : ℂ)) '' {t : ℝ | (t : ℂ) ∉ H.resolventSet} := by
  ext z
  constructor
  · intro hz
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using (h.im_eq_zero hz).symm)
    exact ⟨z.re, show ((z.re : ℝ) : ℂ) ∉ H.resolventSet by rw [e]; exact hz, e⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht

/-- `N = 0`: the bottom of the spectrum is `g` times the nuclear repulsion. -/
theorem zero_electrons {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {mol : Molecule}
    {H : AntisymL2 0 →ₗ.[ℂ] AntisymL2 0} (h : IsPaperHamiltonian κ g 0 mol H) :
    IsLeast {t : ℝ | (t : ℂ) ∉ H.resolventSet} (g * nuclearRepulsion mol) :=
  groundEnergy_zero κ g mol ▸ h.isLeast_spectrum hκ hg

theorem formalHamiltonian_zero (κ g : ℝ) (mol : Molecule) (φ : Pos 0 → ℂ) (x : Pos 0) :
    formalHamiltonian κ g mol φ x = ((g * nuclearRepulsion mol : ℝ) : ℂ) * φ x := by
  simp [formalHamiltonian, coulomb]

/-- For a closed operator, Mathlib's algebraic resolvent set is the usual one: the inverse is
bounded (closed graph theorem). -/
theorem continuous_resolventLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {T : X →ₗ.[ℂ] X} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z ∈ T.resolventSet) :
    Continuous (T.resolventLM z) := by
  have hc : IsClosed (T.graph : Set (X × X)) := hT.isClosed
  refine LinearMap.continuous_of_isClosed_graph _ ?_
  have e : ((T.resolventLM z).graph : Set (X × X))
      = (fun p : X × X => (p.2, z • p.2 - p.1)) ⁻¹' (T.graph : Set (X × X)) := by
    ext ⟨y, x⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
      LinearPMap.mem_graph_iff, Subtype.exists, exists_and_left, exists_eq_left]
    constructor
    · rintro rfl
      refine ⟨LinearPMap.resolventLM_apply_mem_domain hz y, ?_⟩
      have := LinearPMap.smul_resolventLM_apply_sub_apply hz y
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
      exact this.symm
    · rintro ⟨hx, hxy⟩
      exact (LinearPMap.resolventLM_apply_eq hz hx (by rw [hxy]; abel)).symm
  rw [e]
  exact hc.preimage (by fun_prop)

/-- The classes of antisymmetric `C_c^∞` functions. -/
def coreSet (N : ℕ) : Set (AntisymL2 N) := {f | ∃ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
  (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
    ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x),
  (H1State.ofTestFunction ψ hψ hanti).toL2 = f}

/-- AL's first sentence alone, "essentially self-adjoint on `C_c^∞`": if `H` is self-adjoint, acts
by the differential expression on the core and is the closure of its restriction to it, then
`IsPaperHamiltonian` holds; the `H¹` clause follows. -/
theorem isPaperHamiltonian_of_hasCore {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {mol : Molecule}
    {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N} (hsa : IsSelfAdjoint H)
    (happ : ∀ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
      (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x),
      ∃ hf : (H1State.ofTestFunction ψ hψ hanti).toL2 ∈ H.domain, ∀ s,
        ((H ⟨_, hf⟩ : L2Spin N) s : Pos N → ℂ) =ᵐ[volume] formalHamiltonian κ g mol (ψ s))
    (hcore : H.HasCore (Submodule.span ℂ (coreSet N))) : IsPaperHamiltonian κ g N mol H := by
  obtain ⟨T, hT⟩ := exists_paperHamiltonian hκ hg N mol
  have h1 : Submodule.span ℂ (coreSet N) ≤ H.eqLocus T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ψ, hψ, hanti, rfl⟩
    obtain ⟨hf, hs⟩ := happ ψ hψ hanti
    obtain ⟨hf', hs'⟩ := hT.apply_core ψ hψ hanti
    exact ⟨hf, hf', Subtype.ext (PiLp.ext fun s => Lp.ext ((hs s).trans (hs' s).symm))⟩
  have h2 : H.domRestrict (Submodule.span ℂ (coreSet N)) ≤ T := by
    refine ⟨fun x hx => (h1 hx.1).2.1, fun x y hxy => ?_⟩
    obtain ⟨hf, hf', h⟩ := h1 x.2.1
    have h6 : H.domRestrict (Submodule.span ℂ (coreSet N)) x = H ⟨x, hf⟩ :=
      LinearPMap.domRestrict_apply rfl
    exact (h6.trans h).trans (congrArg T (Subtype.ext hxy))
  have h3 : H ≤ T := by
    have hc : T.IsClosed := hT.selfAdjoint.isClosed
    have h4 := hc.isClosable.closure_mono h2
    rw [hcore.closure_eq] at h4
    have h5 : T.closure = T := by
      refine LinearPMap.eq_of_eq_graph ?_
      rw [← hc.isClosable.graph_closure_eq_closure_graph]
      exact hc.submodule_topologicalClosure_eq
    rwa [h5] at h4
  rwa [eq_of_le_of_isSelfAdjoint hsa hT.selfAdjoint h3]

/-- Instances: the star is the Hilbert space adjoint. -/
example (H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N) : IsSelfAdjoint H ↔ H.adjoint = H := Iff.rfl

/-- The inner product of `L²_a` is the one of AOZ p. 5. -/
theorem inner_antisymL2 (f h : AntisymL2 N) : inner ℂ f h
    = ∑ s : Spin N, ∫ x : Pos N, starRingEnd ℂ ((f : L2Spin N) s x) * (h : L2Spin N) s x := by
  rw [Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by simp only [RCLike.inner_apply, mul_comm])

theorem normSq_antisymL2 (f : AntisymL2 N) :
    ‖f‖ ^ 2 = ∑ s : Spin N, ∫ x : Pos N, ‖(f : L2Spin N) s x‖ ^ 2 := by
  rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs => rw [← Lp.toLp_coeFn ((f : L2Spin N) s) (Lp.memLp _)]
  exact norm_toLp_sq (Lp.memLp _)

example : (volume : Measure (Pos N)) = Measure.pi fun _ : Fin N => (volume : Measure E3) := rfl

/-- `L²_a ≠ 0` for every `N`, spin included, so the spectrum is not empty for a trivial reason. -/
theorem nontrivial_antisymL2 (N : ℕ) : Nontrivial (AntisymL2 N) := by
  obtain ⟨Φ, hΦ⟩ := S1_holds N
  refine ⟨Φ.toL2, 0, fun h => ?_⟩
  have := Φ.norm_toL2_sq
  rw [hΦ, h, norm_zero] at this
  norm_num at this

/-- Expanded differential expression, AL (1). -/
theorem formalHamiltonian_AL (mol : Molecule) (φ : Pos N → ℂ) (x : Pos N) :
    formalHamiltonian 1 1 mol φ x =
      (∑ j : Fin N, -∑ a : Fin 3, partialDeriv (partialDeriv φ j a) j a x)
      + ((-(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - mol.pos m‖)
        + (∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖x j - x k‖)
        + ∑ l : Fin mol.M, ∑ m : Fin mol.M with l < m,
          ((mol.charge l : ℝ) * (mol.charge m : ℝ)) / ‖mol.pos l - mol.pos m‖ : ℝ) : ℂ) * φ x := by
  simp only [formalHamiltonian, coulomb, nuclearRepulsion, Complex.ofReal_one, one_mul,
    Finset.sum_neg_distrib]

end D69N
