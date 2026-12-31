/-
Few Slater determinants cannot describe a low-energy state of a large molecule: definitions and claim.
-/
module

public import D69N.Spectrum.PaperOperator
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The exponential wall for Slater determinants: definitions and the claim

Units are hartree atomic units: `H_N = Σ_j (−Δ_j / 2) + (all Coulomb terms, nuclear repulsion
included)`, on antisymmetric `N`-electron wavefunctions with two spin states.  `Molecule`,
`AntisymL2 N`, `H1State N`, `energy`, `groundEnergy`, `E_hartree` and the operator are those of the
project `D69N`.

`Target` is the claim.  The lemmas in this file are only those that the definitions need;
`Statement.lean` proves checks of the definitions.

Mathlib has no spectral projections of unbounded operators.  The range of `1_{[0,Λ]}(H − E)` is
written down as `lowEnergySpace`; see there for why this is the same space.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory D69N

namespace Results.Wall

/-! ## The class of molecules -/

/-- Molecules with `N` electrons in the class with parameters `zmax`, `Q`, `δ`, `L`. -/
structure InClass (zmax : ℕ) (Q δ L : ℝ) (N : ℕ) (mol : Molecule) : Prop where
  /-- The charges are positive integers. -/
  one_le_charge : ∀ m, 1 ≤ mol.charge m
  /-- The charges are at most `zmax`. -/
  charge_le : ∀ m, mol.charge m ≤ zmax
  /-- Two different nuclei have distance at least `δ`. -/
  separated : ∀ l m, l ≠ m → δ ≤ ‖mol.pos l - mol.pos m‖
  /-- The net charge is at most `Q` in absolute value. -/
  net_charge : |(mol.totalCharge : ℝ) - N| ≤ Q
  /-- The nuclei are joined by a connected graph of total length at most `L * N`; equivalently, by
  a spanning tree of at most that length.  The sum over ordered pairs counts every edge twice. -/
  connected : ∃ G : SimpleGraph (Fin mol.M), G.Connected ∧
    (∑ l, ∑ m, Set.indicator {m | G.Adj l m} (fun m => ‖mol.pos l - mol.pos m‖) m) / 2 ≤ L * N

/-! ## The Hamiltonian and its low-energy space -/

/-- The clamped-nuclei Hamiltonian on `L²_a((ℝ³ × {±1/2})^N)`: the only self-adjoint operator with
domain in `H¹` that acts as `Σ_j (−Δ_j / 2) + Coulomb` on antisymmetric `C_c^∞` functions
(`hamiltonian_spec`, `eq_hamiltonian`). -/
def hamiltonian (N : ℕ) (mol : Molecule) : AntisymL2 N →ₗ.[ℂ] AntisymL2 N :=
  (exists_paperHamiltonian (κ := 1 / 2) (g := 1) one_half_pos zero_le_one N mol).choose

theorem hamiltonian_spec (N : ℕ) (mol : Molecule) :
    IsPaperHamiltonian (1 / 2) 1 N mol (hamiltonian N mol) :=
  (exists_paperHamiltonian (κ := 1 / 2) (g := 1) one_half_pos zero_le_one N mol).choose_spec

theorem eq_hamiltonian {N : ℕ} {mol : Molecule} {H : AntisymL2 N →ₗ.[ℂ] AntisymL2 N}
    (h : IsPaperHamiltonian (1 / 2) 1 N mol H) : H = hamiltonian N mol :=
  h.unique one_half_pos zero_le_one (hamiltonian_spec N mol)

section LowEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `v 0, v 1, v 2, …` are `f, (A − e) f, (A − e)² f, …`; in particular `f` is in the domain of
every power of `A`. -/
structure IsPowerSeq (A : E →ₗ.[ℂ] E) (e : ℝ) (f : E) (v : ℕ → E) : Prop where
  zero : v 0 = f
  succ : ∀ k, ∃ h : v k ∈ A.domain, v (k + 1) = A ⟨v k, h⟩ - (e : ℂ) • v k

/-- The range of the spectral projection `1_{[e − Λ, e + Λ]}(A)` of a self-adjoint operator `A`:
the vectors `f` in the domain of all powers of `A` with `‖(A − e)^k f‖ ≤ C Λ^k` for all `k`, with
some `C` depending on `f`.

If `μ` is the spectral measure of `A − e` at `f`, then `‖(A − e)^k f‖² = ∫ t^{2k} dμ(t)`.  This is
at most `Λ^{2k} ‖f‖²` for all `k` if `μ` lives on `[−Λ, Λ]`, and grows faster than every multiple of
`Λ^{2k}` if `μ` gives mass to `{|t| > Λ}`.  When `e` is the bottom of the spectrum this is the range
of `1_{[0, Λ]}(A − e)`. -/
def lowEnergySpace (A : E →ₗ.[ℂ] E) (e Λ : ℝ) : Submodule ℂ E where
  carrier := {f | ∃ v, IsPowerSeq A e f v ∧ ∃ C : ℝ, ∀ k, ‖v k‖ ≤ C * Λ ^ k}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨rfl, fun k => ⟨A.domain.zero_mem, ?_⟩⟩, 0, fun k => by simp⟩
    have h : A ⟨0, A.domain.zero_mem⟩ = 0 := A.map_zero
    rw [h]; simp
  add_mem' := by
    rintro f g ⟨v, hv, C, hC⟩ ⟨w, hw, D, hD⟩
    refine ⟨fun k => v k + w k, ⟨by simp only [hv.zero, hw.zero], fun k => ?_⟩, C + D, fun k => ?_⟩
    · obtain ⟨h1, e1⟩ := hv.succ k
      obtain ⟨h2, e2⟩ := hw.succ k
      refine ⟨A.domain.add_mem h1 h2, ?_⟩
      have h : A ⟨v k + w k, A.domain.add_mem h1 h2⟩ = A ⟨v k, h1⟩ + A ⟨w k, h2⟩ :=
        A.map_add ⟨v k, h1⟩ ⟨w k, h2⟩
      rw [h, e1, e2, smul_add]; abel
    · calc ‖v k + w k‖ ≤ ‖v k‖ + ‖w k‖ := norm_add_le _ _
        _ ≤ (C + D) * Λ ^ k := by rw [add_mul]; exact add_le_add (hC k) (hD k)
  smul_mem' := by
    rintro c f ⟨v, hv, C, hC⟩
    refine ⟨fun k => c • v k, ⟨by simp only [hv.zero], fun k => ?_⟩, ‖c‖ * C, fun k => ?_⟩
    · obtain ⟨h1, e1⟩ := hv.succ k
      refine ⟨A.domain.smul_mem c h1, ?_⟩
      have h : A ⟨c • v k, A.domain.smul_mem c h1⟩ = c • A ⟨v k, h1⟩ := A.map_smul c ⟨v k, h1⟩
      rw [h, e1, smul_sub, smul_comm c]
    · rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg c)

end LowEnergy

/-- The range of `1_{[0,Λ]}(H_N − inf H_N)`. -/
def lowBand (N : ℕ) (mol : Molecule) (Λ : ℝ) : Submodule ℂ (AntisymL2 N) :=
  (lowEnergySpace (hamiltonian N mol) (E_hartree N mol) Λ).topologicalClosure

instance (N : ℕ) (mol : Molecule) (Λ : ℝ) : (lowBand N mol Λ).HasOrthogonalProjection :=
  haveI : CompleteSpace (lowBand N mol Λ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-! ## Slater determinants and the spaces around them -/

/-- One-electron wavefunctions (spinors), `L²(ℝ³; ℂ²)`. -/
abbrev Orbital : Type := Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure E3)

/-- `(N!)^{-1/2} det [φ_i(x_j, s_j)]`. -/
def slaterFun {N : ℕ} (φ : Fin N → Orbital) : Wavefn N := fun s x =>
  ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) *
    (Matrix.of fun i j : Fin N => (φ i (x j)) (s j)).det

theorem slaterFun_antisymm {N : ℕ} (φ : Fin N → Orbital) (π : Equiv.Perm (Fin N)) (s : Spin N)
    (x : Pos N) :
    slaterFun φ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * slaterFun φ s x := by
  have h := Matrix.det_permute' π (Matrix.of fun i j : Fin N => (φ i (x j)) (s j))
  have e : (Matrix.of fun i j : Fin N => (φ i ((x ∘ π) j)) ((s ∘ π) j))
      = (Matrix.of fun i j : Fin N => (φ i (x j)) (s j)).submatrix id π := rfl
  simp only [slaterFun]
  rw [e, h]; ring

/-- One factor of the determinant is an `L²` function of one electron. -/
theorem memLp_component (φ : Orbital) (t : Fin 2) : MemLp (fun y : E3 => (φ y) t) 2 volume :=
  (EuclideanSpace.proj (𝕜 := ℂ) t).comp_memLp' (Lp.memLp φ)

/-- Products of `L²` functions of the separate electrons are in `L²`. -/
theorem memLp_prod {N : ℕ} {f : Fin N → E3 → ℂ} (hf : ∀ j, MemLp (f j) 2 volume) :
    MemLp (fun x : Pos N => ∏ j, f j (x j)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Pos N => ∏ j, f j (x j)) volume :=
    Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
      (hf j).aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ j)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h := Integrable.fintype_prod (μ := fun _ : Fin N => (volume : Measure E3))
    (f := fun j y => ‖f j y‖ ^ 2) fun j => 
      (memLp_two_iff_integrable_sq_norm (hf j).aestronglyMeasurable).1 (hf j)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_prod, Finset.prod_pow]

theorem memLp_slaterFun {N : ℕ} (φ : Fin N → Orbital) (s : Spin N) :
    MemLp (slaterFun φ s) 2 volume := by
  have e : slaterFun φ s = fun x : Pos N => (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ j, (φ (σ j) (x j)) (s j) := by
    funext x
    simp only [slaterFun, Matrix.det_apply', Matrix.of_apply]
  rw [e]
  have h1 : ∀ σ : Equiv.Perm (Fin N),
      MemLp (fun x : Pos N => ∏ j, (φ (σ j) (x j)) (s j)) 2 volume := fun σ =>
    memLp_prod (f := fun j y => (φ (σ j) y) (s j)) fun j => memLp_component (φ (σ j)) (s j)
  have h2 : MemLp (fun x : Pos N => ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ j, (φ (σ j) (x j)) (s j)) 2 volume :=
    memLp_finsetSum _ fun σ _ => (h1 σ).const_mul _
  exact h2.const_mul _

/-- The Slater determinant `φ_1 ∧ ⋯ ∧ φ_N` as an element of `L²_a`. -/
def slater {N : ℕ} (φ : Fin N → Orbital) : AntisymL2 N :=
  ⟨WithLp.toLp 2 fun s => (memLp_slaterFun φ s).toLp (slaterFun φ s), fun π s => by
    filter_upwards [(memLp_slaterFun φ s).coeFn_toLp,
      (measurePreserving_comp_perm π).quasiMeasurePreserving.ae
        (memLp_slaterFun φ (s ∘ π)).coeFn_toLp] with x h1 h2
    rw [h1, h2, slaterFun_antisymm]⟩

/-- States with at most `r` electrons outside the span of the orbitals `u_1, …, u_N`: the span of
the Slater determinants `φ_1 ∧ ⋯ ∧ φ_N` in which at most `r` of the factors `φ_i` lie outside
`span {u_1, …, u_N}`; those `r` factors are arbitrary in `L²(ℝ³; ℂ²)`.  The closure of this space is
the range of `1[dΓ(1 − P) ≤ r]`, with `P` the projection onto `span {u_1, …, u_N}`. -/
def excitedSpace {N : ℕ} (u : Fin N → Orbital) (r : ℕ) : Submodule ℂ (AntisymL2 N) :=
  Submodule.span ℂ {f | ∃ φ : Fin N → Orbital,
    {i | φ i ∉ Submodule.span ℂ (Set.range u)}.ncard ≤ r ∧ slater φ = f}

/-- The closed span of `K` such spaces, each with its own orbitals and its own `r`. -/
def listSpace {N K : ℕ} (u : Fin K → Fin N → Orbital) (r : Fin K → ℕ) :
    Submodule ℂ (AntisymL2 N) :=
  (⨆ i, excitedSpace (u i) (r i)).topologicalClosure

instance {N K : ℕ} (u : Fin K → Fin N → Orbital) (r : Fin K → ℕ) :
    (listSpace u r).HasOrthogonalProjection :=
  haveI : CompleteSpace (listSpace u r) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-! ## The target -/

/-- **The target.**  For every class of molecules there are `b, c, d > 0` such that for all large
`N`, every molecule of the class, and every list of at most `exp (c N)` spaces "at most `c N`
electrons outside `N` given orthonormal orbitals",

`‖1_{[0, b N]}(H_N − inf H_N) Z‖ ≤ exp (−d N)`,

where `Z` is the orthogonal projection onto the closed span of the list. -/
def Target : Prop :=
  ∀ (zmax : ℕ) (Q δ L : ℝ), 0 < δ →
    ∃ b c d : ℝ, 0 < b ∧ 0 < c ∧ 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (u : Fin K → Fin N → Orbital) (r : Fin K → ℕ),
          (K : ℝ) ≤ Real.exp (c * N) → (∀ i, Orthonormal ℂ (u i)) → (∀ i, (r i : ℝ) ≤ c * N) →
            ‖(lowBand N mol (b * N)).starProjection ∘L (listSpace u r).starProjection‖
              ≤ Real.exp (-(d * N))

end Results.Wall
