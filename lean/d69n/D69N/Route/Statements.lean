/-
D69N formalization, the route to `WitnessHartree`: statements of the nodes of layers 1 and 2 and of
the interfaces of the upper layers.  Statements only: nothing here is proved or assumed.
-/
module

public import D69N.Route.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Statements of the nodes of the route (layers 1 and 2, upper interfaces)

Every node of `BLUEPRINT.md` (§2) is a closed `Prop`, `def <NODE> : Prop`.  A file that proves a
node delivers `theorem <NODE>_holds : <NODE>`, or, while its inputs are open, a theorem with the
inputs as visible hypotheses.  **None of these propositions is proved in this file**, and none is
used as an assumption anywhere without being named.  The docstrings say what a node means, which
nodes use it and what it does not claim.

The statements of `H8`, `Q1`, `Q3` are in `D69N/Route/StatementsStage1.lean`, those of A13, M2a,
M8 and C1–C10 in `StatementsStage2.lean`, those of S1–S4b in `StatementsStage3.lean`.  All nodes are
proved; the list is `notes/accepted-nodes.txt`.  Some proofs use fewer inputs than the docstrings
below say.

## Repairs of 22 December 2026 (see `reviews/BLUEPRINT-REVIEW.md` and `notes/PROOF-DIPOLE.md`)

* `A4_Localisation`: the partition has one radial profile, the same at all sites.
* `A6_Transport`: new clause `A6_TransportEach`, with a separate isometry for every electron.
* `F7_Tensor`: new node (products and linear combinations of scalar `H¹` functions).
* `H6_Responses`: the case `ℓ = 0` is included.
* `K8_NewtonHydrogen`: new clause, the theorem for the density cut off at radius `b`.

All other statements are those of `BLUEPRINT.md` §3.3–3.5 of 22 December 2026, unchanged. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {n k r N : ℕ}

/-! # Layer 1: statements that depend only on what is proved today -/

/-! ## Plumbing -/

/-- **A1, core energies.**  For every finite proton set `Y` and electron number `k`:

1. the potential `coulomb` of `D69N/Statement.lean` for the molecule `ofFinset Y` is
   `coulOn Y univ`;
2. `E_Y(k) ‖f‖² ≤ form_Y(f)` for antisymmetric `f ∈ C_c^∞`;
3. for `ε > 0` there is an antisymmetric `f ∈ C_c^∞`, `‖f‖ = 1`, with `form_Y(f) ≤ E_Y(k) + ε`.

Used by A12, A13, M1, M2a, M7, C1, H8, S5.  Attainment of the infimum is not claimed. -/
def A1_CoreEnergy : Prop :=
  (∀ (k : ℕ) (Y : Finset E3) (x : Pos k), coulomb (ofFinset Y) k x = coulOn Y Finset.univ x) ∧
  (∀ (k : ℕ) (Y : Finset E3) (f : Wavefn k), Smooth f → Antisymm f →
    gsE k Y * nSq f ≤ formOn Y Finset.univ f) ∧
  ∀ (k : ℕ) (Y : Finset E3) (ε : ℝ), 0 < ε → ∃ f : Wavefn k, Smooth f ∧ Antisymm f ∧ nSq f = 1 ∧
    formOn Y Finset.univ f ≤ gsE k Y + ε

/-- **A2, gluing.**  For a group `S` of `k` among `n` electrons, the map (inside, outside) `↦`
configuration is a bijection on spins and a measure preserving measurable equivalence on positions,
and `∑_s ∫ F_s = ∑_{t'} ∫ dz ∑_t ∫ dy F_{glue t t'}(glue y z)` for integrable `F`.

Used by A3, A5, A9, F6, F7, H8, C2, S4a.  Integrability of the inner integrals is not stated
separately (it follows from the equivalence and Fubini's theorem). -/
def A2_Glue : Prop := ∀ (n k : ℕ) (S : Finset (Fin n)) (h : S.card = k),
  (Function.Bijective fun p : (Fin k → Fin 2) × ({j // j ∉ S} → Fin 2) => glue S h p.1 p.2) ∧
  (∃ e : (Pos k × ({j // j ∉ S} → E3)) ≃ᵐ Pos n, (∀ p, e p = glue S h p.1 p.2) ∧
    MeasurePreserving e volume volume) ∧
  ∀ F : Spin n → Pos n → ℂ, (∀ s, Integrable (F s)) →
    ∑ s, ∫ x, F s x = ∑ t', ∫ z, ∑ t, ∫ y, F (glue S h t t') (glue S h y z)

/-- **A4, localisation** (repair, 22 Dec: radial profile).

1. There are absolute `A₀ > 0` and `ζ : ℝ → ℝ` such that for all `b > 0` and centres at mutual
   distance `≥ 4b` a partition of unity `χ` exists, with `χ_i(x) = ζ(|x - y_i|/b)` for every site
   and `χ_o ≥ 0` for all `o`.  So the partition is invariant under all isometries that permute the
   centres, and `χ_none = (1 - ∑_i χ_i²)^{1/2}`.
2. For *every* partition and every `Ψ ∈ C_c^∞`: `‖Ψ‖² = ∑_lab ‖Ψ_lab‖²`,
   `form_Y(Ψ) = ∑_lab (form_Y(Ψ_lab) - ⟨∑_j debit χ (x_j)⟩_{Ψ_lab})`, `Ψ_lab ∈ C_c^∞`, and `Ψ_lab`
   is antisymmetric within each group if `Ψ` is antisymmetric.

Used by M6, M8, C1, C2, C4, S3, S4a; the radial profile by C5.  Part 2 is for smooth
functions; the version for `H¹` is M8. -/
def A4_Localisation : Prop :=
  (∃ (A₀ : ℝ) (ζ : ℝ → ℝ), 0 < A₀ ∧ ∀ (m : ℕ) (y : Fin m → E3) (b : ℝ), 0 < b →
    (∀ i l, i ≠ l → 4 * b ≤ ‖y i - y l‖) → ∃ χ, IsPartition A₀ b y χ ∧
      (∀ i x, χ (some i) x = ζ (‖x - y i‖ / b)) ∧ ∀ o x, 0 ≤ χ o x) ∧
  ∀ (m : ℕ) (A₀ b : ℝ) (y : Fin m → E3) (χ : Option (Fin m) → E3 → ℝ), IsPartition A₀ b y χ →
    ∀ (n : ℕ) (Ψ : Wavefn n), Smooth Ψ →
      nSq Ψ = ∑ lab, nSq (branch χ lab Ψ) ∧
      (∀ Y : Finset E3, formOn Y Finset.univ Ψ = ∑ lab, (formOn Y Finset.univ (branch χ lab Ψ)
        - mean (branch χ lab Ψ) fun x => ∑ j, debit χ (x j))) ∧
      ∀ lab, Smooth (branch χ lab Ψ) ∧
        ∀ o, Antisymm Ψ → AntisymmOn (grp lab o) (branch χ lab Ψ)

/-- The state `f` moved by the isometry `x ↦ v + O x`, the same for all electrons. -/
noncomputable def tp (O : Isom3) (v : E3) (f : Wavefn n) : Wavefn n :=
  fun s x => f s fun j => O.symm (x j - v)

/-- The configuration whose electron `j` is at `O_j⁻¹ (x_{π j} - v_j)`: each electron is moved back
by its own isometry, after a relabelling by `π`.  With `O = 1`, `v = 0` this is `x ∘ π`. -/
noncomputable def pull (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N))
    (x : Pos N) : Pos N := fun j => (O j).symm (x (π j) - v j)

/-- **A6, second part: a separate isometry for every electron** (repair, 22 Dec).  Let
`T x = pull O v π x`, that is `(T x)_j = O_j⁻¹ (x_{π j} - v_j)`.  Then `∫ F(T x) dx = ∫ F(x) dx`,
and for every scalar `f ∈ H¹` the function `g = f ∘ T` is in `H¹`, with gradient
`∂g/∂x_{π j, a} (x) = ∑_b (O_j e_b)_a (∂f/∂x_{j, b})(T x)`.  Hence the kinetic energy of electron
`π j` in `g` is that of electron `j` in `f`, `⟨F ∘ T⟩_g = ⟨F⟩_f`, and `(-½Δ + V) f = G` implies
`(-½Δ + V ∘ T) g = G ∘ T`.

Used by Q1 (reflection of one electron), C6a (shift of one electron, exchange `(X,Y) ↦ (Y,X)`) and
C9 (shift of the third electron).  Scalar functions only; spins do not occur. -/
def A6_TransportEach : Prop := ∀ (N : ℕ) (O : Fin N → Isom3) (v : Fin N → E3)
  (π : Equiv.Perm (Fin N)),
  (∀ F : Pos N → ℂ, ∫ x, F (pull O v π x) = ∫ x, F x) ∧
  ∀ f : H1Fun N, ∃ g : H1Fun N,
    (∀ x, g.ψ x = f.ψ (pull O v π x)) ∧
    (∀ j a x, g.grad (π j) a x =
      ∑ c, ((O j (EuclideanSpace.single c (1 : ℝ)) a : ℝ) : ℂ) * f.grad j c (pull O v π x)) ∧
    (∀ j, ∑ a, ∫ x, ‖g.grad (π j) a x‖ ^ 2 = ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2) ∧
    (∀ F : Pos N → ℝ, ∫ x, F (pull O v π x) * ‖g.ψ x‖ ^ 2 = ∫ x, F x * ‖f.ψ x‖ ^ 2) ∧
    ∀ (V : Pos N → ℝ) (G : Pos N → ℂ), WeakEq V f G →
      WeakEq (fun x => V (pull O v π x)) g fun x => G (pull O v π x)

/-- **A6, transport.**  First part: the map `T x = v + O x` (`O` a linear isometry), applied to all
electrons, preserves smoothness, the kinetic form of every group, antisymmetry on every group and
overlaps; it transports means, `⟨F⟩_{Tf} = ⟨F ∘ T⟩_f`, and Coulomb energies,
`coulOn (T Y) S (T x) = coulOn Y S x`; and it maps `H¹` to `H¹` with the same kinetic energy per
electron.  Second part (repair, 22 Dec): `A6_TransportEach`.

Used by A11, C5, S1; the second part by Q1, C6a, C9. -/
def A6_Transport : Prop :=
  (∀ (O : Isom3) (v : E3) (n : ℕ),
    (∀ f : Wavefn n, Smooth f → Smooth (tp O v f) ∧ ∀ S, kinOn S (tp O v f) = kinOn S f) ∧
    (∀ (f : Wavefn n) S, AntisymmOn S f → AntisymmOn S (tp O v f)) ∧
    (∀ (f : Wavefn n) (F : Pos n → ℝ),
      mean (tp O v f) F = mean f fun x => F fun j => v + O (x j)) ∧
    (∀ f g : Wavefn n, ovl (tp O v f) (tp O v g) = ovl f g) ∧
    (∀ (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n),
      coulOn (Y.image fun a => v + O a) S (fun j => v + O (x j)) = coulOn Y S x) ∧
    ∀ f : H1Fun n, ∃ g : H1Fun n, (∀ x, g.ψ x = f.ψ fun j => O.symm (x j - v)) ∧
      ∀ j, ∑ a, ∫ x, ‖g.grad j a x‖ ^ 2 = ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2) ∧
  A6_TransportEach

/-- **A7, commutator.** Let `V` be a labelled Coulomb potential, `(-½Δ + V) f = e f` weakly, and `G`
real, smooth, bounded with bounded first derivatives.  Then `g = G f ∈ H¹`,
`form_V(g) - e ‖g‖² = ½ ∑_{j,a} ∫ |∂_{ja}G|² |f|²`, and for test functions `φ` `⟨φ, (-½Δ + V - e) g⟩
= ½ ∑_{j,a} ∫ (conj(∂_{ja}φ) f - conj(φ) ∂_{ja}f) ∂_{ja}G`.

Used by T1, M2a, C4.  Only for eigenvalue equations; Q1 needs a similar identity for `T e = -ρ` and
proves it itself. -/
def A7_Commutator : Prop := ∀ (N : ℕ) (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N))
  (c e : ℝ) (f : H1Fun N), WeakEq (labPot C R c) f (fun x => (e : ℂ) * f.ψ x) →
  ∀ G : Pos N → ℝ, ContDiff ℝ ∞ G →
  (∃ M, ∀ x, |G x| ≤ M ∧ ∀ j a, ‖partialDeriv (fun x => (G x : ℂ)) j a x‖ ≤ M) →
  ∃ g : H1Fun N, (∀ x, g.ψ x = G x * f.ψ x) ∧
    sform (labPot C R c) g - e * g.nSq =
      1 / 2 * ∑ j, ∑ a, ∫ x, ‖partialDeriv (fun x => (G x : ℂ)) j a x‖ ^ 2 * ‖f.ψ x‖ ^ 2 ∧
    ∀ φ, IsTestFunction φ →
      1 / 2 * (∑ j, ∑ a, ∫ x, conj (partialDeriv φ j a x) * g.grad j a x)
        + ∫ x, ((labPot C R c x - e : ℝ) : ℂ) * (conj (φ x) * g.ψ x) =
      1 / 2 * ∑ j, ∑ a, ∫ x, (conj (partialDeriv φ j a x) * f.ψ x - conj (φ x) * f.grad j a x)
        * partialDeriv (fun x => (G x : ℂ)) j a x

/-- **A8, the equation of the components.** `coulOn Y` is a labelled Coulomb potential; and if a
state `Φ` attains `E_Y(N)`, then every spin component `Φ(·,s)` is a scalar `H¹` function with the
same gradient that satisfies `(-½Δ + coulOn Y) f = E_Y(N) f` weakly, against *all* test functions.

Used by T1, M2a, C4.  Existence of a minimiser is not claimed. -/
def A8_ComponentEquation : Prop := ∀ (N : ℕ) (Y : Finset E3),
  (∀ x : Pos N, coulOn Y Finset.univ x = labPot (fun _ => Y) (allPairs N) (nucRep Y) x) ∧
  ∀ Φ : H1State N, energy (1 / 2) 1 (ofFinset Y) Φ = gsE N Y * Φ.normSq → ∀ s, ∃ f : H1Fun N,
    f.ψ = Φ.ψ s ∧ (∀ j a, f.grad j a = Φ.grad j a s) ∧
    WeakEq (coulOn Y Finset.univ) f fun x => (gsE N Y : ℂ) * f.ψ x

/-- **A10, density of the core.** For `J_s ∈ H¹` (one for every spin configuration) there are
`J_m ∈ C_c^∞` with `J_m → J` and `∂J_m → ∂J` in `L²`, with every antisymmetry on a group that `J`
has, with supports in arbitrarily small neighbourhoods of the support of `J` (group by group), and
with `form_Y(S; J_m) → form_Y(S; J)` for all `Y`, `S`.

Used by A13, M2a.  The supports are enlarged; M8 therefore uses another approximation. -/
def A10_CoreDensity : Prop := ∀ (n : ℕ) (J : Spin n → H1Fun n), ∃ Jm : ℕ → Wavefn n,
  (∀ m, Smooth (Jm m)) ∧
  (∀ S, AntisymmOn S (fun s => (J s).ψ) → ∀ m, AntisymmOn S (Jm m)) ∧
  (∀ S U δ, 0 < δ → SuppIn U S (fun s => (J s).ψ) →
    ∀ᶠ m in Filter.atTop, SuppIn (Metric.cthickening δ U) S (Jm m)) ∧
  (∀ s, Filter.Tendsto (fun m => eLpNorm (Jm m s - (J s).ψ) 2 volume) Filter.atTop (nhds 0)) ∧
  (∀ s j a, Filter.Tendsto (fun m => eLpNorm (partialDeriv (Jm m s) j a - (J s).grad j a) 2
    volume) Filter.atTop (nhds 0)) ∧
  ∀ Y S, Filter.Tendsto (fun m => formOn Y S (Jm m)) Filter.atTop
    (nhds (1 / 2 * (∑ s, ∑ j ∈ S, ∑ a, ∫ x, ‖(J s).grad j a x‖ ^ 2)
      + ∑ s, ∫ x, coulOn Y S x * ‖(J s).ψ x‖ ^ 2))

/-- **M0, monotonicity.** A cell stays a cell when `Z₀` and `η` grow and `g`, `c`, `τ` and the
window shrink (the constants `c₀`, `A₀` are kept); a good unit stays good on a smaller window.

Used by M2, C1, C2, S1, to give finitely many units a common `Quality`. -/
def M0_Monotone : Prop :=
  (∀ (q q' : Quality) (b η η' e : ℝ) (y : E3) (Y : Finset E3) (Z r : ℕ)
    (u : Fin (r + 1) → Wavefn Z), IsCell q b η y Y Z u e → 0 < b → η ≤ η' → q.Z₀ ≤ q'.Z₀ →
    q'.g ≤ q.g → q'.c ≤ q.c → q'.τ ≤ q.τ → q'.c₀ = q.c₀ → q'.A₀ = q.A₀ → q.lo ≤ q'.lo →
    q'.hi ≤ q.hi → IsCell q' b η' y Y Z u e) ∧
  ∀ (Y : Finset E3) (Z r : ℕ) (u : Fin (r + 1) → H1State Z) (g c lo hi lo' hi' : ℝ),
    GoodUnit Y Z u g c lo hi → lo ≤ lo' → hi' ≤ hi → GoodUnit Y Z u g c lo' hi'

/-! ## Abstract tools -/

/-- **F1, ground space.** Let `ι : V → H` be an injective continuous map of Hilbert spaces and `a` a
continuous Hermitian form on `V` with a Gårding inequality (a closed form).  Suppose `a(u) ≥ E ‖u‖²`
with `E` the infimum, and `a(u) ≥ (E + γ) ‖u‖² - K ∑_{i<r} |⟨ξ_i, u⟩|²` with `γ > 0`. Then there are
between `1` and `r` orthonormal vectors `u_i` with `a(u_i, ·) = E ⟨u_i, ·⟩` and a number `g > 0`
with `a(f) ≥ E ‖f‖² + g (‖f‖² - ∑_i |⟨u_i, f⟩|²)`.

Used by C3, C8.  No lower bound for `g` is claimed. -/
def F1_GroundSpace : Prop := ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) (E γ K : ℝ) (r : ℕ) (ξ : Fin r → H),
  Function.Injective ι → (∀ u v, a u v = conj (a v u)) →
  (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2) → 0 < γ →
  (∀ u, E * ‖ι u‖ ^ 2 ≤ (a u u).re) →
  (∀ ε : ℝ, 0 < ε → ∃ u, ‖ι u‖ = 1 ∧ (a u u).re ≤ E + ε) →
  (∀ u, (E + γ) * ‖ι u‖ ^ 2 - K * ∑ i, ‖(inner ℂ (ξ i) (ι u) : ℂ)‖ ^ 2 ≤ (a u u).re) →
  ∃ q : ℕ, q + 1 ≤ r ∧ ∃ u : Fin (q + 1) → V, Orthonormal ℂ (fun i => ι (u i)) ∧
    (∀ i v, a (u i) v = (E : ℂ) * inner ℂ (ι (u i)) (ι v)) ∧
    ∃ g : ℝ, 0 < g ∧ ∀ f, E * ‖ι f‖ ^ 2
      + g * (‖ι f‖ ^ 2 - ∑ i, ‖(inner ℂ (ι (u i)) (ι f) : ℂ)‖ ^ 2) ≤ (a f f).re

/-- `‖h‖_T = (T(h,h) + ‖h‖²)^{1/2}`, the form norm of `T`. -/
noncomputable def tNorm {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : V →L[ℂ] H) (T : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (h : V) : ℝ := Real.sqrt ((T h h).re + ‖ι h‖ ^ 2)

/-- **F2, second-order formula.**  Let `T` be a Hermitian form with `T(·, u) = 0`, `‖u‖ = 1`,
`T(f) ≥ γ ‖f - ⟨u,f⟩u‖²`; let `B` be bounded and self-adjoint, `‖B‖ + |δ| ≤ γ/8`; and let
`ψ = κ u + χ`, `χ ⟂ u`, `κ ∈ ℂ` arbitrary (`κ = 0` allowed), satisfy
`|T(h,ψ) + ⟨h,(B - δ)ψ⟩| ≤ ε ‖h‖_T` for all `h`.  Then, with a constant `C` depending on `γ` only:

1. `‖χ‖_T ≤ C (‖Bu‖ |κ| + ε)`;
2. `|κ| |δ - ⟨u,Bu⟩| ≤ ‖Bu‖ ‖χ‖ + ε`;
3. if `w ⟂ u` and `T w = Bu - ⟨u,Bu⟩u`, then `‖χ + κ w‖_T ≤ C ((‖B‖ + |δ|) ‖χ‖ + ε)`;
4. if `k ⟂ u` and `T k = g`, then
   `|⟨g,χ⟩ + κ ⟨k,Bu⟩ + ⟨Bk,χ⟩ - δ ⟨k,χ⟩| ≤ ε ‖k‖_T`.

Used by C6a, C6b, C9.  `ψ` is not normalised and `|κ|` is not bounded below here: since
`‖ψ‖² = |κ|² + ‖χ‖²`, item 1 gives that bound in the applications.  Existence of `w`, `k` is a
hypothesis. -/
def F2_SecondOrder : Prop := ∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 < C ∧ ∀ (V H : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (ι : V →L[ℂ] H) (T : V →L⋆[ℂ] V →L[ℂ] ℂ)
  (B : H →L[ℂ] H) (u χ : V) (κ : ℂ) (δ ε : ℝ),
  (∀ f h, T f h = conj (T h f)) → IsSelfAdjoint B → ‖ι u‖ = 1 → (∀ h, T h u = 0) →
  (∀ f, γ * ‖ι f - (inner ℂ (ι u) (ι f) : ℂ) • ι u‖ ^ 2 ≤ (T f f).re) →
  inner ℂ (ι u) (ι χ) = 0 → ‖B‖ + |δ| ≤ γ / 8 → 0 ≤ ε →
  (∀ h, ‖T h (κ • u + χ) + inner ℂ (ι h) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))‖
      ≤ ε * tNorm ι T h) →
  tNorm ι T χ ≤ C * (‖B (ι u)‖ * ‖κ‖ + ε) ∧
  ‖κ‖ * ‖(δ : ℂ) - inner ℂ (ι u) (B (ι u))‖ ≤ ‖B (ι u)‖ * ‖ι χ‖ + ε ∧
  (∀ w, inner ℂ (ι u) (ι w) = 0 →
    (∀ h, T h w = inner ℂ (ι h) (B (ι u) - (inner ℂ (ι u) (B (ι u)) : ℂ) • ι u)) →
    tNorm ι T (χ + κ • w) ≤ C * ((‖B‖ + |δ|) * ‖ι χ‖ + ε)) ∧
  ∀ (k : V) (g : H), inner ℂ (ι u) (ι k) = 0 → (∀ h, T h k = inner ℂ (ι h) g) →
    ‖inner ℂ g (ι χ) + κ * inner ℂ (ι k) (B (ι u)) + inner ℂ (B (ι k)) (ι χ)
      - (δ : ℂ) * inner ℂ (ι k) (ι χ)‖ ≤ ε * tNorm ι T k

/-- **F3, scalar `H¹` as a Hilbert space.** `ScalarSpace N` is closed in the graph space (hence
complete), the inclusion in `L²` is injective, every element comes from an `H1Fun`, test functions
are dense, the inner product of `L²` is `ovl`, and for every labelled Coulomb potential `V` there is
a continuous Hermitian form `a` on `ScalarSpace N` with a Gårding inequality,
`a(f,g) = ½ ⟨∇f, ∇g⟩ + ∫ V conj(f) g`, equal to `sform V f` on the diagonal.

Used by F5, F6, H4, Q1, C4, C6a, C9. -/
def F3_ScalarSpace : Prop := ∀ N : ℕ,
  IsClosed (ScalarSpace N : Set (ScalarGraph N)) ∧ Function.Injective (scalarIncl N) ∧
  (∀ u : ScalarSpace N, ∃ f : H1Fun N, f.toS = u) ∧
  Dense {u : ScalarSpace N | ∃ f : H1Fun N, IsTestFunction f.ψ ∧
    (∀ j a, f.grad j a = partialDeriv f.ψ j a) ∧ f.toS = u} ∧
  (∀ f g : H1Fun N, inner ℂ (scalarIncl N f.toS) (scalarIncl N g.toS) = f.ovl g) ∧
  ∀ (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ),
    ∃ a : ScalarSpace N →L⋆[ℂ] ScalarSpace N →L[ℂ] ℂ,
      (∀ u v, a u v = conj (a v u)) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₁ : ℝ, ∀ u, c₁ * ‖u‖ ^ 2 ≤ (a u u).re
        + C₁ * ‖scalarIncl N u‖ ^ 2) ∧
      (∀ f g : H1Fun N, a f.toS g.toS =
        1 / 2 * (∑ j, ∑ b, ∫ x, conj (f.grad j b x) * g.grad j b x)
          + ∫ x, (labPot C R c x : ℂ) * (conj (f.ψ x) * g.ψ x)) ∧
      ∀ f : H1Fun N, a f.toS f.toS = (sform (labPot C R c) f : ℂ)

/-- Laplacian on `(ℝ³)^N` of a real function, by classical second derivatives. -/
noncomputable def lapR (β : Pos N → ℝ) (x : Pos N) : ℝ := ∑ j, ∑ a, iteratedFDeriv ℝ 2 β x
  fun _ => Pi.single j (EuclideanSpace.single a (1 : ℝ))

/-- **F4, strong positivity.** Let `U ⊂ (ℝ³)^N` be open and connected and `f ≥ 0` locally integrable
on `U`, and suppose that locally `Δf ≤ M f` in the weak sense: every `x ∈ U` has a ball and a number
`M` with `∫ f Δβ ≤ M ∫ f β` for all `β ≥ 0`, `β ∈ C²`, supported in the ball.  Then `f = 0` a.e. on
`U` or `f > 0` a.e. on `U`.

Used by F5.  `M` may depend on the ball; no Harnack constant is claimed. -/
def F4_StrongPositivity : Prop := ∀ (N : ℕ) (U : Set (Pos N)) (f : Pos N → ℝ),
  IsOpen U → IsConnected U → LocallyIntegrableOn f U volume → (∀ x, 0 ≤ f x) →
  (∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ β : Pos N → ℝ, ContDiff ℝ 2 β →
    tsupport β ⊆ Metric.ball x r → (∀ z, 0 ≤ β z) →
    ∫ z, f z * lapR β z ≤ M * ∫ z, f z * β z) →
  (∀ᵐ x ∂volume.restrict U, f x = 0) ∨ ∀ᵐ x ∂volume.restrict U, 0 < f x

/-! ## Classical electrostatics and lattice sums -/

/-- **K1, the kernel.**  There is an absolute `c₀` such that for every `s > 0` a kernel `w` with
`IsKernel c₀ s w` exists (`c₀ = 8/3` in the written proof; the value is not claimed).

Used by C1, C2, C4, S3. -/
def K1_KernelExists : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s : ℝ, 0 < s → ∃ w : E3 → ℝ, IsKernel c₀ s w

/-- **K2, field lemma.**  For a kernel `w`, `D_w` is a symmetric positive semidefinite bilinear form
on finite charges, with `D_w(σ,ρ)² ≤ D_w(σ,σ) D_w(ρ,ρ)` and `|D_w(σ,ρ)| ≤ (c₀/s) |σ| |ρ|`; and if
`|D_w(σ_i,σ_l)| ≤ A_{il}`, `A` symmetric with row sums at most `R`, then
`∑_i D_w(σ_i,ρ)² ≤ R D_w(ρ,ρ)`.

Used by K10. -/
def K2_FieldLemma : Prop := ∀ (c₀ s : ℝ) (w : E3 → ℝ), IsKernel c₀ s w →
  (∃ D : Charge →ₗ[ℝ] Charge →ₗ[ℝ] ℝ, ∀ σ ρ, D σ ρ = Dw w σ ρ) ∧
  (∀ σ ρ, Dw w σ ρ = Dw w ρ σ) ∧ (∀ ρ, 0 ≤ Dw w ρ ρ) ∧
  (∀ σ ρ, Dw w σ ρ ^ 2 ≤ Dw w σ σ * Dw w ρ ρ) ∧
  (∀ σ ρ, |Dw w σ ρ| ≤ c₀ / s * (absCharge σ * absCharge ρ)) ∧
  ∀ (ι : Type) (I : Finset ι) (σ : ι → Charge) (ρ : Charge) (A : ι → ι → ℝ) (R : ℝ),
    (∀ i ∈ I, ∀ l ∈ I, |Dw w (σ i) (σ l)| ≤ A i l) → (∀ i ∈ I, ∀ l ∈ I, A i l = A l i) →
    0 ≤ R → (∀ i ∈ I, ∑ l ∈ I, A i l ≤ R) →
    ∑ i ∈ I, Dw w (σ i) ρ ^ 2 ≤ R * Dw w ρ ρ

/-- **K3, neutral charges.** With an absolute `C`, for a kernel with smearing length `s` and neutral
charges in balls of radius `b`:

1. at distance `r = |z - y| ≥ max(s + b, 2b)` the potential is `≤ C |ρ| b/r²`, and the potential
   minus the dipole term `∑_a ρ(a) (a - y)·(z - y)/r³` is `≤ C |ρ| b²/r³`;
2. two neutral charges at distance `r ≥ max(s + 2b, 8b)` interact by at most `C |σ| |ρ| b²/r³`;
3. the potential changes by at most `C |ρ| b²/r³` over a distance `2b`, for `r ≥ max(s + 4b, 16b)`.

Used by K10, M3, C1, C4, C9, S2, S4a. -/
def K3_ChargeBounds : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (c₀ s b : ℝ) (w : E3 → ℝ), IsKernel c₀ s w →
  0 < s → 0 < b →
  (∀ (y z : E3) (ρ : Charge), NeutralIn y b ρ → s + b ≤ ‖z - y‖ → 2 * b ≤ ‖z - y‖ →
    |pot w ρ z| ≤ C * absCharge ρ * b / ‖z - y‖ ^ 2 ∧
    |pot w ρ z - (ρ.sum fun a q => q * inner ℝ (a - y) (z - y)) / ‖z - y‖ ^ 3|
      ≤ C * absCharge ρ * b ^ 2 / ‖z - y‖ ^ 3) ∧
  (∀ (y y' : E3) (σ ρ : Charge), NeutralIn y b σ → NeutralIn y' b ρ →
    s + 2 * b ≤ ‖y - y'‖ → 8 * b ≤ ‖y - y'‖ →
    |Dw w σ ρ| ≤ C * (absCharge σ * absCharge ρ) * b ^ 2 / ‖y - y'‖ ^ 3) ∧
  ∀ (y z z' : E3) (ρ : Charge), NeutralIn y b ρ → ‖z - z'‖ ≤ 2 * b → s + 4 * b ≤ ‖z - y‖ →
    16 * b ≤ ‖z - y‖ → |pot w ρ z - pot w ρ z'| ≤ C * absCharge ρ * b ^ 2 / ‖z - y‖ ^ 3

/-- The charged defects of a labelled configuration: the charges (protons minus electrons) of the
sites with a wrong electron number, and the exterior electrons. -/
noncomputable def defects {m : ℕ} (Y : Fin m → Finset E3) (Z : Fin m → ℕ)
    (lab : Fin n → Option (Fin m)) (x : Pos n) : Charge :=
  (∑ i with (grp lab (some i)).card ≠ Z i, chg (Y i) (grp lab (some i)) x)
    - ∑ j ∈ grp lab none, Finsupp.single (x j) 1

/-- **K4, pointwise electrostatic inequality.** Sites `y_i` at mutual distance `≥ d ≥ 16b`, protons
`Y_i` within `b/8` of `y_i`; a configuration `x` of distinct electrons, labelled so that electrons
of site `i` are within `b` of `y_i` and exterior electrons are at distance `≥ b/2` from all sites.
With `σ_i` the charge of site `i`, `ρ = defects`, `t` the number of exterior electrons and
`s = d/4`: `coul(x) ≥ ∑_i coul_i + ∑_{i<l neutral} D_w(σ_i,σ_l) + ∑_{i neutral} D_w(σ_i,ρ) + ½
D_w(ρ,ρ) - (2c₀/d) [∑_{i charged} (Z_i + k_i)² + t] - (3Z₀/b) t`.

Used by M5. -/
def K4_PointwiseElectro : Prop := ∀ (m n Z₀ : ℕ) (c₀ b d : ℝ) (w : E3 → ℝ) (y : Fin m → E3)
  (Y : Fin m → Finset E3) (Z : Fin m → ℕ) (lab : Fin n → Option (Fin m)) (x : Pos n),
  0 < b → 16 * b ≤ d → IsKernel c₀ (d / 4) w → (∀ i l, i ≠ l → d ≤ ‖y i - y l‖) →
  (∀ i, (Y i).card = Z i ∧ Z i ≤ Z₀ ∧ ∀ a ∈ Y i, ‖a - y i‖ ≤ b / 8) →
  (∀ j i, lab j = some i → ‖x j - y i‖ ≤ b) → (∀ j i, lab j = none → b / 2 ≤ ‖x j - y i‖) →
  Function.Injective x →
  ∑ i, coulOn (Y i) (grp lab (some i)) x
    + ∑ i with (grp lab (some i)).card = Z i, ∑ l with (grp lab (some l)).card = Z l ∧ i < l,
        Dw w (chg (Y i) (grp lab (some i)) x) (chg (Y l) (grp lab (some l)) x)
    + ∑ i with (grp lab (some i)).card = Z i,
        Dw w (chg (Y i) (grp lab (some i)) x) (defects Y Z lab x)
    + 1 / 2 * Dw w (defects Y Z lab x) (defects Y Z lab x)
    - 2 * c₀ / d * (∑ i with (grp lab (some i)).card ≠ Z i,
        ((Z i : ℝ) + (grp lab (some i)).card) ^ 2 + (grp lab none).card)
    - 3 * Z₀ / b * (grp lab none).card
  ≤ coulOn (Finset.univ.biUnion Y) Finset.univ x

/-- Quadrupole polynomial `𝒯(X) = X₃² - (X₁² + X₂²)/2`.  (In Lean the coordinates are `0, 1, 2`.) -/
noncomputable def quad (X : E3) : ℝ := X 2 ^ 2 - (X 0 ^ 2 + X 1 ^ 2) / 2

/-- Dipole–dipole polynomial along `e₃`: `X₁Y₁ + X₂Y₂ - 2 X₃Y₃`. -/
noncomputable def dd (X Y : E3) : ℝ := X 0 * Y 0 + X 1 * Y 1 - 2 * X 2 * Y 2

/-- Quadrupole–dipole polynomial along `e₃`: `-3 𝒯(X) Y₃ + 3 X₃ (X₁Y₁ + X₂Y₂)`. -/
noncomputable def qd (X Y : E3) : ℝ :=
  -3 * quad X * Y 2 + 3 * X 2 * (X 0 * Y 0 + X 1 * Y 1)

/-- The vector `L e₃`. -/
noncomputable def ax (L : ℝ) : E3 := EuclideanSpace.single 2 L

/-- **K5, multipole expansion.**  With an absolute `C`: the third-order Taylor polynomial of
`1/|e₃ + v|` has error `≤ C |v|⁴` for `|v| ≤ ½`, and for `|X|, |Y| ≤ L/8`
`1/L - 1/|Le₃ - X| - 1/|Le₃ + Y| + 1/|Le₃ + Y - X|
 = dd(X,Y)/L³ + (qd(X,Y) - qd(Y,X))/L⁴ + O((|X| + |Y|)⁴/L⁵)`.

Used by C6a, C6b, C10. -/
def K5_Multipole : Prop := ∃ C : ℝ, 0 < C ∧
  (∀ v : E3, ‖v‖ ≤ 1 / 2 → |1 / ‖ax 1 + v‖ - (1 - v 2 + (3 * v 2 ^ 2 - ‖v‖ ^ 2) / 2
    - (5 * v 2 ^ 3 - 3 * v 2 * ‖v‖ ^ 2) / 2)| ≤ C * ‖v‖ ^ 4) ∧
  ∀ (L : ℝ) (X Y : E3), 0 < L → ‖X‖ ≤ L / 8 → ‖Y‖ ≤ L / 8 →
    |1 / L - 1 / ‖ax L - X‖ - 1 / ‖ax L + Y‖ + 1 / ‖ax L + Y - X‖
      - dd X Y / L ^ 3 - (qd X Y - qd Y X) / L ^ 4| ≤ C * (‖X‖ + ‖Y‖) ^ 4 / L ^ 5

/-- **K6, lattice sums.** With an absolute `C`, for all `K ≥ 1` and all `ξ ∈ ℝ³`, the sums being
over the cells `n` of the box with `|ξ - c_n| ≥ ½`: `∑ |ξ-c_n|⁻³ ≤ C(1 + log K)`, `∑ |ξ-c_n|⁻⁴ ≤ C`,
and over the tie cells `∑ |ξ-c_n|⁻² ≤ C(1 + log K)`.  At most `C` centres are within distance `4` of
`ξ`; the box has `(4K)³` cells and the cavity at least `(K-1)³`.

Used by K9, S1, S2, S4a.  Cells with `|ξ - c_n| < ½` are excluded from the sums.  The sum of
`|ξ-c_n|⁻²` over all cells is not bounded here; where S2 needs it, multiplied by `e^{-b/C}`, the
trivial bound `4 (4K)³` is enough. -/
def K6_LatticeSums : Prop := ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
  (∀ ξ : E3, ∑ n ∈ box K with 1 / 2 ≤ ‖ξ - ctr n‖, 1 / ‖ξ - ctr n‖ ^ 3 ≤ C * (1 + Real.log K)) ∧
  (∀ ξ : E3, ∑ n ∈ box K with 1 / 2 ≤ ‖ξ - ctr n‖, 1 / ‖ξ - ctr n‖ ^ 4 ≤ C) ∧
  (∀ ξ : E3, ∑ n ∈ box K with 1 / 2 ≤ ‖ξ - ctr n‖ ∧ Tie n, 1 / ‖ξ - ctr n‖ ^ 2
    ≤ C * (1 + Real.log K)) ∧
  (∀ ξ : E3, (((box K).filter fun n => ‖ξ - ctr n‖ < 4).card : ℝ) ≤ C) ∧
  (box K).card = (4 * K) ^ 3 ∧ (K - 1) ^ 3 ≤ (cavity K).card

/-- **K7, gradient representation.** `ψ(x) = -(1/4π) ∫ ∇ψ(y)·(y - x) |y - x|⁻³ dy` for `ψ ∈ C¹`
tending to `0` at infinity with `∫ |∇ψ(y)| |y - x|⁻² dy < ∞`, and for Lipschitz `ψ` with compact
support (in the second case the integrand is integrable, and `fderiv` is the a.e. derivative).

Used by K8 (first part) and K9 (second part, for `profile`). -/
def K7_GradientRepresentation : Prop :=
  (∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → Filter.Tendsto ψ (Filter.cocompact E3) (nhds 0) → ∀ x,
    Integrable (fun y => ‖fderiv ℝ ψ y‖ / ‖y - x‖ ^ 2) →
    ψ x = -(1 / (4 * Real.pi)) * ∫ y, fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3) ∧
  ∀ (ψ : E3 → ℝ) (M : NNReal), LipschitzWith M ψ → HasCompactSupport ψ → ∀ x,
    Integrable (fun y => fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3) ∧
    ψ x = -(1 / (4 * Real.pi)) * ∫ y, fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3

/-! ## Hydrogen -/

/-- The Coulomb potential `-1/|x|` of a proton at `0` for one electron. -/
noncomputable def atomPot (x : Pos 1) : ℝ := -(1 / ‖x 0‖)

/-- `h u = -½Δu - u/|x|`, by classical derivatives; meant for smooth `u`. -/
noncomputable def hOp (u : Pos 1 → ℂ) (x : Pos 1) : ℂ :=
  -(1 / 2) * ∑ a, partialDeriv (partialDeriv u 0 a) 0 a x + (atomPot x : ℂ) * u x

/-- **H1.**  `½ ‖∇f‖² - ∫ |f|²/|x| ≥ -⅛ ‖f‖²` for `f ∈ H¹(ℝ³)` odd (a.e.) in one coordinate.

Used by H4.  (The constant is the energy of the `2p` level.) -/
def H1_OddCoulomb : Prop := ∀ (f : H1Fun 1) (a : Fin 3),
  (∀ᵐ x, f.ψ (refl a x) = -f.ψ x) → -(1 / 8) * f.nSq ≤ sform atomPot f

/-- **H2, a Bochner identity.** For `u ∈ C_c^∞(ℝ³)` the field `F = ∇u + x̂ u` (`x̂ = x/|x|`) is in
`H¹`, `½ ‖(2h + 1) u‖² = ½ ‖∇F‖² + ½ ‖F‖² - ∫ |x̂·F|²/|x|`, and `‖F‖² = 2 Re ⟨u, (h + ½) u⟩`.

Used by H4.  (`F` is not `C¹` at `0`; its weak gradient is meant.) -/
def H2_Bochner : Prop := ∀ u : Pos 1 → ℂ, IsTestFunction u → ∃ F : Fin 3 → H1Fun 1,
  (∀ a x, (F a).ψ x = partialDeriv u 0 a x + ((x 0 a / ‖x 0‖ : ℝ) : ℂ) * u x) ∧
  1 / 2 * ∫ x, ‖2 * hOp u x + u x‖ ^ 2 =
    1 / 2 * (∑ a, ∑ b, ∫ x, ‖(F a).grad 0 b x‖ ^ 2) + 1 / 2 * ∑ a, (F a).nSq
      - ∫ x, ‖∑ a, ((x 0 a / ‖x 0‖ : ℝ) : ℂ) * (F a).ψ x‖ ^ 2 / ‖x 0‖ ∧
  (∑ a, (F a).nSq : ℝ) = 2 * (∫ x, conj (u x) * (hOp u x + 1 / 2 * u x)).re

/-- **H3, operator core.** Hardy's inequality `∫ |u|²/|x|² ≤ 4 ‖∇u‖²` on `H¹(ℝ³)`; and if `u ∈ H¹`
and `h u = G ∈ L²` weakly, there are `u_m ∈ C_c^∞` with `u_m → u`, `∇u_m → ∇u`, `h u_m → G` in `L²`,
even in every coordinate in which `u` is even.

Used by H4. -/
def H3_OperatorCore : Prop :=
  (∀ u : H1Fun 1, Integrable (fun x => ‖u.ψ x‖ ^ 2 / ‖x 0‖ ^ 2) ∧
    ∫ x, ‖u.ψ x‖ ^ 2 / ‖x 0‖ ^ 2 ≤ 4 * ∑ a, ∫ x, ‖u.grad 0 a x‖ ^ 2) ∧
  ∀ (u : H1Fun 1) (G : Pos 1 → ℂ), MemLp G 2 volume → WeakEq atomPot u G →
    ∃ U : ℕ → Pos 1 → ℂ, (∀ m, IsTestFunction (U m)) ∧
      Filter.Tendsto (fun m => eLpNorm (U m - u.ψ) 2 volume) Filter.atTop (nhds 0) ∧
      (∀ a, Filter.Tendsto (fun m => eLpNorm (partialDeriv (U m) 0 a - u.grad 0 a) 2 volume)
        Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun m => eLpNorm (hOp (U m) - G) 2 volume) Filter.atTop (nhds 0) ∧
      ∀ a, (∀ᵐ x, u.ψ (refl a x) = u.ψ x) → ∀ m x, U m (refl a x) = U m x

/-- **H5, atomic projections.** On `L²((ℝ³)^k)` the operators `p_e = |φ⟩⟨φ|` in electron `e` are
commuting orthogonal projections; `⟨F, p_e p_{e'} F⟩ ≥ 0`;
`∑_e ‖p_e F‖² ≤ ‖F‖² + ∑_{e<e'} ‖p_e p_{e'} F‖²`; and
`∫ |f|²/|x_e - x_{e'}| ≥ 6^{-1/2} ‖p_e p_{e'} f‖²` for `f ∈ H¹`, `e ≠ e'`.

Used by H8.  No symmetry of the functions is assumed. -/
def H5_AtomProjections : Prop := ∀ k : ℕ,
  ∃ p : Fin k → (Lp ℂ 2 (volume : Measure (Pos k)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos k))),
    (∀ e, IsStarProjection (p e)) ∧ (∀ e e', Commute (p e) (p e')) ∧
    (∀ e F, ∀ᵐ x, p e F x = (hyd (x e) : ℂ) * ∫ z, (hyd z : ℂ) * F (Function.update x e z)) ∧
    (∀ e e' F, 0 ≤ (inner ℂ F (p e (p e' F)) : ℂ).re) ∧
    (∀ F, ∑ e, ‖p e F‖ ^ 2 ≤ ‖F‖ ^ 2 + ∑ e, ∑ e' with e < e', ‖p e (p e' F)‖ ^ 2) ∧
    ∀ (f : H1Fun k) (e e' : Fin k), e ≠ e' →
      ‖p e (p e' (f.ψ_memLp.toLp f.ψ))‖ ^ 2 / Real.sqrt 6 ≤ ∫ x, ‖f.ψ x‖ ^ 2 / ‖x e - x e'‖

/-- The function `(α + β |z|) H(z) φ(z)` of one electron. -/
noncomputable def resp (H : E3 → ℝ) (α β : ℝ) (x : Pos 1) : ℂ :=
  (((α + β * ‖x 0‖) * H (x 0) * hyd (x 0) : ℝ) : ℂ)

/-- **H6, explicit responses** (repair, 22 Dec: `ℓ = 0` included).  For `H` a harmonic homogeneous
polynomial of degree `ℓ ∈ {0, 1, 2}` (a constant, `p·z`, or `z·Mz` with `M` symmetric and traceless)
`(h + ½) [(α + β r) H φ] = [ℓ α/r + (ℓ + 1) β (1 - 1/r)] H φ` weakly on `ℝ³`, `r = |z|`, and the
function on the left is in `H¹`.  In particular (`ℓ = 0`, `β = 0`) `(h + ½) φ = 0`.

Used by Q1, C6b, C9, C10. -/
def H6_Responses : Prop := ∀ (α β : ℝ) (l : ℕ) (H : E3 → ℝ),
  ((l = 0 ∧ ∃ c : ℝ, ∀ z, H z = c) ∨ (l = 1 ∧ ∃ p : E3, ∀ z, H z = inner ℝ p z) ∨
    (l = 2 ∧ ∃ M : Fin 3 → Fin 3 → ℝ, (∀ i j, M i j = M j i) ∧ ∑ i, M i i = 0 ∧
      ∀ z, H z = ∑ i, ∑ j, M i j * z i * z j)) →
  ∃ f : H1Fun 1, f.ψ = resp H α β ∧
    WeakEq (fun x => atomPot x + 1 / 2) f fun x =>
      (((l * α / ‖x 0‖ + (l + 1) * β * (1 - 1 / ‖x 0‖)) * H (x 0) * hyd (x 0) : ℝ) : ℂ)

/-- **H7, moments.** `∫ |z|^m φ² = (m+2)!/2^{m+1}`, with integrability; and for a radial weight
`g(|z|)` and exponents with `a + b + c ≤ 3`, `∫ z₁^{2a} z₂^{2b} z₃^{2c} g = (2a-1)!! (2b-1)!!
(2c-1)!!/(2(a+b+c)+1)!! · ∫ |z|^{2(a+b+c)} g`.

Used by Q2, C10.  (`(2a-1)!! = 1` for `a = 0`, also with the truncated subtraction of `ℕ`.) -/
def H7_Moments : Prop :=
  (∀ m : ℕ, Integrable (fun z : E3 => ‖z‖ ^ m * hyd z ^ 2) ∧
    ∫ z : E3, ‖z‖ ^ m * hyd z ^ 2 = ((m + 2).factorial : ℝ) / 2 ^ (m + 1)) ∧
  ∀ (a b c : ℕ) (g : ℝ → ℝ), a + b + c ≤ 3 →
    Integrable (fun z : E3 => ‖z‖ ^ (2 * (a + b + c)) * g ‖z‖) →
    ∫ z : E3, z 0 ^ (2 * a) * z 1 ^ (2 * b) * z 2 ^ (2 * c) * g ‖z‖ =
      ((2 * a - 1).doubleFactorial * (2 * b - 1).doubleFactorial * (2 * c - 1).doubleFactorial
        : ℕ) / ((2 * (a + b + c) + 1).doubleFactorial : ℝ)
        * ∫ z : E3, ‖z‖ ^ (2 * (a + b + c)) * g ‖z‖

/-! # Layer 2: statements that depend only on what is proved today and on layer 1 -/

/-- **A3, transfer to slices** (input A2).  If
`e ‖f‖² + γ (‖f‖² - ‖P_u f‖²) ≤ form_Y(f) - ⟨∑_j D(x_j)⟩_f` for all `f ∈ C_c^∞` of `k` electrons in
`U` (antisymmetric, if `anti`), then `e ‖J‖² + γ excOn u S J ≤ form_Y(S; J) - ⟨∑_{j ∈ S} D(x_j)⟩_J`
for every `J ∈ C_c^∞` of `n` electrons whose electrons of the group `S`, `|S| = k`, are in `U`
(antisymmetric on `S`, if `anti`).

Used by A13, M5.  `D` is bounded; `γ` and `e` are arbitrary real numbers.  For smooth `J` only; the
version for `H¹` is A13. -/
def A3_SliceTransfer : Prop := ∀ (anti : Prop) (n k r : ℕ) (S : Finset (Fin n)) (h : S.card = k)
  (Y : Finset E3) (U : Set E3) (D : E3 → ℝ) (e γ : ℝ) (u : Fin r → Wavefn k),
  Measurable D → (∃ M, ∀ x, |D x| ≤ M) → (∀ i, L2 (u i)) →
  (∀ f : Wavefn k, Smooth f → (anti → Antisymm f) → SuppIn U Finset.univ f →
    e * nSq f + γ * defect u f ≤ formOn Y Finset.univ f - mean f fun x => ∑ j, D (x j)) →
  ∀ J : Wavefn n, Smooth J → (anti → AntisymmOn S J) → SuppIn U S J →
    e * nSq J + γ * excOn u S h J ≤ formOn Y S J - mean J fun x => ∑ j ∈ S, D (x j)

/-- Repulsion `∫∫ ρ₁(x) ρ₂(y)/|x - y|` of the one-electron densities of two states. -/
noncomputable def cross {n₁ n₂ : ℕ} (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) : ℝ :=
  mean f₁ fun x => mean f₂ fun y => ∑ j, ∑ l, 1 / ‖x j - y l‖

/-- **A5, wedge product** (input A2).  Two normalised antisymmetric `C_c^∞` states whose electrons
live in disjoint compact sets `K₁`, `K₂` have a normalised antisymmetric product `Ψ ∈ C_c^∞` with
electrons in `K₁ ∪ K₂`, `⟨∑_j F(x_j)⟩_Ψ = ⟨∑_j F(x_j)⟩_{f₁} + ⟨∑_j F(x_j)⟩_{f₂}` for bounded
measurable `F`, and `form_Y(Ψ) = form_Y(f₁) + form_Y(f₂) - nucRep(Y) + cross(f₁, f₂)` for every `Y`.

Used by M7, S7.  (`nucRep` is subtracted because both forms contain it.) -/
def A5_Wedge : Prop := ∀ (n₁ n₂ : ℕ) (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) (K₁ K₂ : Set E3),
  Smooth f₁ → Smooth f₂ → Antisymm f₁ → Antisymm f₂ → IsCompact K₁ → IsCompact K₂ →
  Disjoint K₁ K₂ → SuppIn K₁ Finset.univ f₁ → SuppIn K₂ Finset.univ f₂ →
  nSq f₁ = 1 → nSq f₂ = 1 → ∃ Ψ : Wavefn (n₁ + n₂), Smooth Ψ ∧ Antisymm Ψ ∧ nSq Ψ = 1 ∧
    SuppIn (K₁ ∪ K₂) Finset.univ Ψ ∧
    (∀ F : E3 → ℝ, Measurable F → (∃ M, ∀ x, |F x| ≤ M) →
      (mean Ψ fun x => ∑ j, F (x j)) =
        (mean f₁ fun x => ∑ j, F (x j)) + mean f₂ fun x => ∑ j, F (x j)) ∧
    ∀ Y : Finset E3, formOn Y Finset.univ Ψ =
      formOn Y Finset.univ f₁ + formOn Y Finset.univ f₂ - nucRep Y + cross f₁ f₂

/-- **A9, deviation lemma** (input A2).  Let `u` be an orthonormal frame of functions of the `k`
electrons of `S` with the scalar property, `X` bounded, measurable and symmetric in the electrons of
`S`, and `X̄`, `(X²)‾` the means of `X`, `X²` over `S` in the state `u_0`.  For `J ∈ L²` and `θ > 0`
`|⟨X⟩_J - ⟨X̄⟩_J| ≤ θ excOn u S J + (2/θ) (⟨X²⟩_J + ⟨(X²)‾⟩_J)`.

Used by M3, M4, S4a.  No antisymmetry of `J` is assumed. -/
def A9_Deviation : Prop := ∀ (n k r : ℕ) (S : Finset (Fin n)) (h : S.card = k)
  (u : Fin (r + 1) → Wavefn k), Frame u → ScalarOn u →
  ∀ X : Pos n → ℝ, Measurable X → (∃ M, ∀ x, |X x| ≤ M) →
  (∀ π : Equiv.Perm (Fin n), (∀ j ∉ S, π j = j) → ∀ x, X (x ∘ π) = X x) →
  ∀ J : Wavefn n, L2 J → ∀ θ : ℝ, 0 < θ →
    |mean J X - mean J (meanOver (u 0) S h X)| ≤ θ * excOn u S h J
      + 2 / θ * (mean J (fun x => X x ^ 2) + mean J (meanOver (u 0) S h fun x => X x ^ 2))

/-- **A11, transport of cells** (input A6).  The map `x ↦ v + O x` takes a cell at `0` to a cell at
`v` with the same constants and the same energy.

Used by C1, C2, S1.  The dipole of the moved cell follows from the clause on means of A6. -/
def A11_CellTransport : Prop := ∀ (q : Quality) (b η e : ℝ) (Y : Finset E3) (Z r : ℕ)
  (u : Fin (r + 1) → Wavefn Z), IsCell q b η 0 Y Z u e → ∀ (O : Isom3) (v : E3),
    IsCell q b η v (Y.image fun a => v + O a) Z (fun i => tp O v (u i)) e

/-- **F5, uniqueness for two electrons** (inputs F3, F4).  Let `V = coulOn Y` for two electrons,
spin and symmetry ignored, and suppose `form_V(f) ≥ e ‖f‖²` for all scalar `f ∈ H¹`.  If `f ≠ 0` and
`g` attain equality, then `g` is a multiple of `f`, and `f` is a constant phase times a function
that is `> 0` almost everywhere.

Used by C3.  Existence of a minimiser is not claimed. -/
def F5_TwoElectronUniqueness : Prop := ∀ (Y : Finset E3) (e : ℝ),
  (∀ f : H1Fun 2, e * f.nSq ≤ sform (coulOn Y Finset.univ) f) → ∀ f g : H1Fun 2,
  sform (coulOn Y Finset.univ) f = e * f.nSq → sform (coulOn Y Finset.univ) g = e * g.nSq →
  0 < f.nSq → (∃ c : ℂ, ∀ᵐ x, g.ψ x = c * f.ψ x) ∧
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ᵐ x, f.ψ x ≠ 0 ∧ f.ψ x = θ * (‖f.ψ x‖ : ℂ)

/-- **K8, Newton's theorem for hydrogen** (input K7).  For `x ≠ 0`
`∫ φ(z)²/|x - z| dz = 1/|x| - e^{-2|x|} (1 + 1/|x|)`, with integrability.  Second part (repair, 22
Dec): for the density cut off at radius `b ≥ 0` and `|z| ≥ max(1, b)`
`|∫_{|y| ≤ b} φ(y)² (1/|z| - 1/|z + y|) dy| ≤ C e^{-b}` with an absolute `C`.

Used by C6a, C6b, C10, where the interaction is cut off to balls: there the second part is the one
that applies.  (The integral of the second part is in fact `0` for `|z| > b`; this is not
claimed.) -/
def K8_NewtonHydrogen : Prop :=
  (∀ x : E3, x ≠ 0 → Integrable (fun z => hyd z ^ 2 / ‖x - z‖) ∧
    ∫ z, hyd z ^ 2 / ‖x - z‖ = 1 / ‖x‖ - Real.exp (-2 * ‖x‖) * (1 + 1 / ‖x‖)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (z : E3), 0 ≤ b → 1 ≤ ‖z‖ → b ≤ ‖z‖ →
    |∫ y in Metric.closedBall (0 : E3) b, hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖)| ≤ C * Real.exp (-b)

/-- **K9, dipole shell** (inputs K6, K7).  In lattice units, for all `K ≥ 1` and `ξ ∈ ℝ³`:
`|∑_{n ∈ shell K, |ξ - c_n| ≥ 2} ν_n·(ξ - c_n)/|ξ - c_n|³ + 4π K profile_K(ξ)| ≤ C (1 + log K)`,
`ν_n = nrm n` the outward normal.

Used by S2.  The cells with `|ξ - c_n| < 2` are omitted from the sum. -/
def K9_ShellSum : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ξ : E3), 1 ≤ K →
  |∑ n ∈ shell K with 2 ≤ ‖ξ - ctr n‖, inner ℝ (nrm n) (ξ - ctr n) / ‖ξ - ctr n‖ ^ 3
    + 4 * Real.pi * K * profile K ξ| ≤ C * (1 + Real.log K)

/-- **K10, mean field** (inputs K2, K3).  For an array of cells with `16b ≤ d`, kernel length `d/4`,
`κ' = 1/d + b² row`, and a constant `C` depending only on the `Quality`:

1. `|v_{il}| ≤ C b² |y_i - y_l|⁻³`, and `|refPot_i(z)| ≤ C b |y_i - y_l|⁻²` for `|z - y_l| ≤ b`,
   `l ≠ i`;
2. for a labelled configuration whose electrons with label `i` are within `b` of `y_i`, with
   `ρ = defects`: `∑_{i neutral} D_w(σ_i,ρ)² ≤ C κ' D_w(ρ,ρ)`, both for the actual charges `σ_i` and
   in the mean over the reference states;
3. `∑_{i neutral} ∫ refPot_i dρ ≥ ∑_{i charged} (Z_i - k_i) B_w(y_i) - ∑_{ext} B_w(x_j) - D_w(ρ,ρ)/8
   - C κ' ∑_{i charged} (1 + k_i)`.

Used by M3, M4, M5, C1, S5. -/
def K10_MeanField : Prop := ∀ q : Quality, q.Ok → ∃ C : ℝ, 0 < C ∧ ∀ (A : Arr) (b η d row : ℝ)
  (w : E3 → ℝ), A.Ok q b η d row → 0 < b → 16 * b ≤ d → IsKernel q.c₀ (d / 4) w →
  (∀ i l, i ≠ l → |A.v w i l| ≤ C * b ^ 2 / ‖A.y i - A.y l‖ ^ 3 ∧
    ∀ z, ‖z - A.y l‖ ≤ b → |A.refPot w i z| ≤ C * b / ‖A.y i - A.y l‖ ^ 2) ∧
  ∀ (n : ℕ) (lab : Fin n → Option (Fin A.m)) (x : Pos n),
    (∀ j i, lab j = some i → ‖x j - A.y i‖ ≤ b) →
    ∑ i with (grp lab (some i)).card = A.Z i, Dw w (chg (A.Y i) (grp lab (some i)) x)
        (defects A.Y A.Z lab x) ^ 2
      ≤ C * (1 / d + b ^ 2 * row) * Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x) ∧
    ∑ i with (grp lab (some i)).card = A.Z i, (mean (A.u i 0) fun y =>
        Dw w (chg (A.Y i) Finset.univ y) (defects A.Y A.Z lab x) ^ 2)
      ≤ C * (1 / d + b ^ 2 * row) * Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x) ∧
    ∑ i with (grp lab (some i)).card ≠ A.Z i,
        ((A.Z i : ℝ) - (grp lab (some i)).card) * A.B w (A.y i)
      - ∑ j ∈ grp lab none, A.B w (x j)
      - Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x) / 8
      - C * (1 / d + b ^ 2 * row) * ∑ i with (grp lab (some i)).card ≠ A.Z i,
          (1 + ((grp lab (some i)).card : ℝ))
    ≤ ∑ i with (grp lab (some i)).card = A.Z i,
        (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a

/-- **H4, gap of hydrogen** (inputs H1, H2, H3, F3).  `½ ‖∇f‖² - ∫ |f|²/|x| ≥ -⅛ ‖f‖² - ⅜ |⟨φ,f⟩|²`
for every `f ∈ H¹(ℝ³)`; equivalently `h + ½ ≥ ⅜ (1 - |φ⟩⟨φ|)`.

Used by H8, H9, Q1, C6a, C9.  (The constant is sharp: the next level is `-⅛`.) -/
def H4_HydrogenGap : Prop := ∀ f : H1Fun 1,
  -(1 / 8) * f.nSq - 3 / 8 * ‖∫ x : Pos 1, (hyd (x 0) : ℂ) * f.ψ x‖ ^ 2 ≤ sform atomPot f

/-- **M1, a charged cell** (input A1).  Charge margins `c > 0` of `Y` on the window `[lo, hi]`
imply: for some `τ > 0`, all large `b`, all `k ≠ Z` and antisymmetric `f ∈ C_c^∞` of `k` electrons
in the ball `B(0, b)`, `form_Y(f) + t (k-Z) ‖f‖² ≥ (E_Y(Z) + ½ c |k-Z| + τ [(1+k)²/b + (1+k)])
‖f‖²`.

Used by M2.  `τ`, `b₀` depend on `Y`, `c` and the window. -/
def M1_ChargedCell : Prop := ∀ (Y : Finset E3) (Z : ℕ) (c lo hi : ℝ), Y.card = Z → 0 < c →
  (∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc lo hi →
    c * |(k : ℝ) - Z| ≤ gsE k Y - gsE Z Y + t * ((k : ℝ) - Z)) →
  ∃ τ : ℝ, 0 < τ ∧ ∃ b₀ : ℝ, ∀ b, b₀ ≤ b → ∀ (k : ℕ), k ≠ Z → ∀ t ∈ Set.Icc lo hi,
    ∀ f : Wavefn k, Smooth f → Antisymm f → SuppIn (Metric.closedBall 0 b) Finset.univ f →
      (gsE Z Y + c / 2 * |(k : ℝ) - Z| + τ * ((1 + k) ^ 2 / b + (1 + k))) * nSq f
        ≤ formOn Y Finset.univ f + t * ((k : ℝ) - Z) * nSq f

/-- **A12, emptying a ball** (input A1).  With an absolute `C`: let `Ψ` be antisymmetric in `C_c^∞`,
`‖Ψ‖ = 1`, `form_Y(Ψ) ≤ E_Y(n) + ε`, and `t₀` the mean number of electrons in `B(z₀, 2ϱ)`.  There is
a smooth cut-off `0 ≤ G ≤ 1`, symmetric on `Ψ`, that depends only on the electrons in that ball and
vanishes if an electron is in the closed ball `B(z₀, ϱ)`, with `‖GΨ‖² ≥ 1 - t₀` and
`form_Y(GΨ) ≤ E_Y(n) ‖GΨ‖² + ε + C t₀/ϱ²`.

Used by S7.  For `t₀ ≥ 1` the bound on `‖GΨ‖²` is empty. -/
def A12_BallRemoval : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Y : Finset E3) (Ψ : Wavefn n) (z₀ : E3)
  (ϱ ε t₀ : ℝ), 0 < ϱ → Smooth Ψ → Antisymm Ψ → nSq Ψ = 1 →
  formOn Y Finset.univ Ψ ≤ gsE n Y + ε →
  t₀ = (mean Ψ fun x => ((Finset.univ.filter fun j => ‖x j - z₀‖ < 2 * ϱ).card : ℝ)) →
  ∃ G : Pos n → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∀ x x', (∀ j, x j = x' j ∨ 2 * ϱ ≤ ‖x j - z₀‖ ∧ 2 * ϱ ≤ ‖x' j - z₀‖) → G x = G x') ∧
    (∀ x j, ‖x j - z₀‖ ≤ ϱ → G x = 0) ∧
    Smooth (fun s x => (G x : ℂ) * Ψ s x) ∧ Antisymm (fun s x => (G x : ℂ) * Ψ s x) ∧
    1 - t₀ ≤ nSq (fun s x => (G x : ℂ) * Ψ s x) ∧
    formOn Y Finset.univ (fun s x => (G x : ℂ) * Ψ s x) ≤
      gsE n Y * nSq (fun s x => (G x : ℂ) * Ψ s x) + ε + C * t₀ / ϱ ^ 2

/-- **F6, gap of a tensor sum** (inputs A2, F3).  For labelled Coulomb potentials `V₁`, `V₂` and
unit vectors `u₁`, `u₂`: if `V₁ ≥ e₁ + g₁ (1 - |u₁⟩⟨u₁|)` and `V₂ ≥ e₂ + g₂ (1 - |u₂⟩⟨u₂|)` as forms
(kinetic energy included), then on `H¹` of all variables
`V₁ + V₂ ≥ e₁ + e₂ + g₁ (1 - P₁) + g₂ (1 - P₂)`, and
`V₁ + V₂ ≥ e₁ + e₂ + min(g₁, g₂) (1 - |u₁ ⊗ u₂⟩⟨u₁ ⊗ u₂|)`.

Used by Q1, C9.  That `u₁ ⊗ u₂` is itself in `H¹` is node F7. -/
def F6_TensorGap : Prop := ∀ (N₁ N₂ : ℕ) (V₁ : Pos N₁ → ℝ) (V₂ : Pos N₂ → ℝ)
  (u₁ : H1Fun N₁) (u₂ : H1Fun N₂) (e₁ e₂ g₁ g₂ : ℝ),
  (∃ C R c, V₁ = labPot C R c) → (∃ C R c, V₂ = labPot C R c) → 0 ≤ g₁ → 0 ≤ g₂ →
  u₁.nSq = 1 → u₂.nSq = 1 →
  (∀ f : H1Fun N₁, e₁ * f.nSq + g₁ * (f.nSq - ‖u₁.ovl f‖ ^ 2) ≤ sform V₁ f) →
  (∀ f : H1Fun N₂, e₂ * f.nSq + g₂ * (f.nSq - ‖u₂.ovl f‖ ^ 2) ≤ sform V₂ f) →
  ∀ f : H1Fun (N₁ + N₂),
    (e₁ + e₂) * f.nSq
      + g₁ * (f.nSq - ∫ y : Pos N₂, ‖∫ x : Pos N₁, conj (u₁.ψ x) * f.ψ (Fin.append x y)‖ ^ 2)
      + g₂ * (f.nSq - ∫ x : Pos N₁, ‖∫ y : Pos N₂, conj (u₂.ψ y) * f.ψ (Fin.append x y)‖ ^ 2)
      ≤ sform (fun x => V₁ (fun i => x (Fin.castAdd N₂ i)) + V₂ fun i => x (Fin.natAdd N₁ i)) f ∧
    (e₁ + e₂) * f.nSq + min g₁ g₂ * (f.nSq - ‖∫ x : Pos N₁, ∫ y : Pos N₂,
        conj (u₁.ψ x * u₂.ψ y) * f.ψ (Fin.append x y)‖ ^ 2)
      ≤ sform (fun x => V₁ (fun i => x (Fin.castAdd N₂ i)) + V₂ fun i => x (Fin.natAdd N₁ i)) f

/-- **F7, products and linear combinations** (input A2; new node, 22 Dec).

1. For scalar `f₁ ∈ H¹((ℝ³)^{N₁})`, `f₂ ∈ H¹((ℝ³)^{N₂})` the product `f = f₁ ⊗ f₂` is in `H¹`, with
   gradient `(∇f₁) ⊗ f₂` in the first `N₁` electrons and `f₁ ⊗ ∇f₂` in the last `N₂`,
   `‖f‖² = ‖f₁‖² ‖f₂‖²`; and if `(-½Δ + V_i) f_i = G_i` weakly, `V_i` labelled Coulomb potentials,
   `G_i ∈ L²`, then `(-½Δ + V₁ + V₂) f = G₁ ⊗ f₂ + f₁ ⊗ G₂` weakly.
2. For `f, g ∈ H¹` and `a, b ∈ ℂ` the function `a f + b g` is in `H¹` with gradient `a ∇f + b ∇g`,
   and for a labelled Coulomb potential the weak equations add, `(-½Δ + V)(a f + b g) = a G + b G'`.

Used by Q1 (the approximate responses are sums of products), C6a, C6b, C9.  `V_i` must be labelled
Coulomb potentials, so that all integrals converge. -/
def F7_Tensor : Prop :=
  (∀ (N₁ N₂ : ℕ) (f₁ : H1Fun N₁) (f₂ : H1Fun N₂), ∃ f : H1Fun (N₁ + N₂),
    (∀ x, f.ψ x = f₁.ψ (fun i => x (Fin.castAdd N₂ i)) * f₂.ψ fun i => x (Fin.natAdd N₁ i)) ∧
    (∀ j a x, f.grad (Fin.castAdd N₂ j) a x =
      f₁.grad j a (fun i => x (Fin.castAdd N₂ i)) * f₂.ψ fun i => x (Fin.natAdd N₁ i)) ∧
    (∀ j a x, f.grad (Fin.natAdd N₁ j) a x =
      f₁.ψ (fun i => x (Fin.castAdd N₂ i)) * f₂.grad j a fun i => x (Fin.natAdd N₁ i)) ∧
    f.nSq = f₁.nSq * f₂.nSq ∧
    ∀ (V₁ : Pos N₁ → ℝ) (V₂ : Pos N₂ → ℝ) (G₁ : Pos N₁ → ℂ) (G₂ : Pos N₂ → ℂ),
      (∃ C R c, V₁ = labPot C R c) → (∃ C R c, V₂ = labPot C R c) →
      MemLp G₁ 2 volume → MemLp G₂ 2 volume → WeakEq V₁ f₁ G₁ → WeakEq V₂ f₂ G₂ →
      WeakEq (fun x => V₁ (fun i => x (Fin.castAdd N₂ i)) + V₂ fun i => x (Fin.natAdd N₁ i)) f
        fun x => G₁ (fun i => x (Fin.castAdd N₂ i)) * f₂.ψ (fun i => x (Fin.natAdd N₁ i))
          + f₁.ψ (fun i => x (Fin.castAdd N₂ i)) * G₂ fun i => x (Fin.natAdd N₁ i)) ∧
  ∀ (N : ℕ) (f g : H1Fun N) (a b : ℂ), ∃ h : H1Fun N,
    (∀ x, h.ψ x = a * f.ψ x + b * g.ψ x) ∧
    (∀ j c x, h.grad j c x = a * f.grad j c x + b * g.grad j c x) ∧
    ∀ (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ) (G G' : Pos N → ℂ),
      MemLp G 2 volume → MemLp G' 2 volume → WeakEq (labPot C R c) f G →
      WeakEq (labPot C R c) g G' → WeakEq (labPot C R c) h fun x => a * G x + b * G' x

/-- Average `∫∫ F(X,Y) φ(X)² φ(Y)² dX dY`. -/
noncomputable def av2 (F : E3 → E3 → ℝ) : ℝ := ∫ X, ∫ Y, F X Y * (hyd X ^ 2 * hyd Y ^ 2)

/-- Radial factor `1/4 + (|X| + |Y|)/6` of the approximate response `certF·dd·p` to `dd`. -/
noncomputable def certF (X Y : E3) : ℝ := 1 / 4 + (‖X‖ + ‖Y‖) / 6

/-- Radial factor `1/6 + (|X| + |Y|)/8` of the approximate response `certG·qd·p` to `qd`. -/
noncomputable def certG (X Y : E3) : ℝ := 1 / 6 + (‖X‖ + ‖Y‖) / 8

/-- Residual polynomial of the approximate response to `dd`: `T(certF·dd·p) = (dd + resF) p`. -/
noncomputable def resF (X Y : E3) : ℝ :=
  ((1 / 4 + ‖Y‖ / 6) / ‖X‖ + 1 / 3 * (1 - 1 / ‖X‖)
    + ((1 / 4 + ‖X‖ / 6) / ‖Y‖ + 1 / 3 * (1 - 1 / ‖Y‖)) - 1) * dd X Y

/-- Residual polynomial of the approximate response to `qd`: `T(certG·qd·p) = (qd + resG) p`. -/
noncomputable def resG (X Y : E3) : ℝ :=
  (2 * (1 / 6 + ‖Y‖ / 8) / ‖X‖ + 3 / 8 * (1 - 1 / ‖X‖)
    + ((1 / 6 + ‖X‖ / 8) / ‖Y‖ + 1 / 4 * (1 - 1 / ‖Y‖)) - 1) * qd X Y

/-- **Q2, certificate table** (input H7).  Six exact averages against `φ(X)² φ(Y)²`: the value
`11095/32` of `S_z - S_T` at the approximate responses, `‖resF p‖² = 5/48`, `‖|X| resF p‖² = 13/12`,
`‖resG p‖² = 229/256`, and the squared norms `5649/4`, `538215/32` of the two vectors
`ℓ_U = 2 (f₁ + certF) X₃ dd p` and `ℓ_W = 2 [(f₁ + certG) X₃ qd - (f₂ + certF) 𝒯(X) dd] p`,
`f₁ = 1 + |X|/2`, `f₂ = ½ + |X|/3`, that multiply the errors in Q3.

Used by Q3. -/
def Q2_CertificateTable : Prop :=
  (av2 fun X Y => 2 * dd X Y * (1 + ‖X‖ / 2) * X 2 * certG X Y * qd X Y
      + 2 * qd X Y * (1 + ‖X‖ / 2) * X 2 * certF X Y * dd X Y
      + 2 * certF X Y * dd X Y * X 2 * certG X Y * qd X Y
      - 2 * dd X Y * (1 / 2 + ‖X‖ / 3) * quad X * certF X Y * dd X Y
      - (certF X Y * dd X Y) ^ 2 * quad X) = 11095 / 32 ∧
  (av2 fun X Y => resF X Y ^ 2) = 5 / 48 ∧
  (av2 fun X Y => (‖X‖ * resF X Y) ^ 2) = 13 / 12 ∧
  (av2 fun X Y => resG X Y ^ 2) = 229 / 256 ∧
  (av2 fun X Y => (2 * ((1 + ‖X‖ / 2) + certF X Y) * X 2 * dd X Y) ^ 2) = 5649 / 4 ∧
  (av2 fun X Y => (2 * (((1 + ‖X‖ / 2) + certG X Y) * X 2 * qd X Y
      - ((1 / 2 + ‖X‖ / 3) + certF X Y) * quad X * dd X Y)) ^ 2) = 538215 / 32

/-! # Interfaces of the upper layers -/

/-- **T1, tails** (inputs A7, A8, A13).  For `Z ≥ 1` and `c₂ > 0` there is `C = C(Z, c₂)` such that
for every set `Y` of `Z` protons with `E_Y(Z-1) - E_Y(Z) ≥ c₂` every normalised neutral ground state
`Φ` has mass `≤ C e^{-a/C}` on the configurations with some electron farther than `a` from all
protons.

Used by M2a, C4, C5, C9, C10.  `C` does not depend on the positions `Y`.  Tails of the gradient are
not claimed (C4 derives them from A7).  `Z - 1` is the subtraction of `ℕ`, harmless since
`Z ≥ 1`. -/
def T1_Tails : Prop := ∀ (Z : ℕ) (c₂ : ℝ), 0 < Z → 0 < c₂ → ∃ C : ℝ, 0 < C ∧ ∀ Y : Finset E3,
  Y.card = Z → c₂ ≤ gsE (Z - 1) Y - gsE Z Y → ∀ Φ : H1State Z, Φ.normSq = 1 →
  energy (1 / 2) 1 (ofFinset Y) Φ = gsE Z Y → ∀ a : ℝ, 0 ≤ a →
    ∑ s, ∫ x in {x : Pos Z | ∃ j, ∀ y ∈ Y, a < ‖x j - y‖}, ‖Φ.ψ s x‖ ^ 2 ≤ C * Real.exp (-a / C)

/-- **M2, cells from units** (inputs M0, M1, M2a).  A good unit on a window `[lo, hi]`, `lo > 0`,
gives for given `c₀`, `A₀` a `Quality` and a `C` such that for every `b ≥ C` there is a cell of
radius `b` at `0` with cut-off error `C e^{-b/C}` and energy `E_Y(Z)`; its reference state has the
dipole of `u 0` up to `C e^{-b/C}`.

Used by C1, C2, C4, S1.  All constants depend on the unit. -/
def M2_CellOfUnit : Prop := ∀ (Y : Finset E3) (Z r : ℕ) (u : Fin (r + 1) → H1State Z)
  (g c lo hi c₀ A₀ : ℝ), GoodUnit Y Z u g c lo hi → 0 < lo → lo ≤ hi → 0 < c₀ → 0 < A₀ →
  ∃ q : Quality, q.Ok ∧ q.c₀ = c₀ ∧ q.A₀ = A₀ ∧ q.lo = lo ∧ q.hi = hi ∧ ∃ C : ℝ, 0 < C ∧
    ∀ b, C ≤ b → ∃ û : Fin (r + 1) → Wavefn Z,
      IsCell q b (C * Real.exp (-b / C)) 0 Y Z û (gsE Z Y) ∧
      ∀ a, |dip Y (û 0) a - dip Y (u 0).ψ a| ≤ C * Real.exp (-b / C)

/-- Hypotheses common to the statements on arrays; `C` is the smallness constant: `b ≥ C`,
`d ≥ C b`, `C b² row ≤ 1`, and the tilts `μ - B_w(z)` stay in the window of the cells for all
`z`. -/
structure ArrayHyp (q : Quality) (C : ℝ) (A : Arr) (b η d row μ : ℝ) (w : E3 → ℝ)
    (χ : Option (Fin A.m) → E3 → ℝ) : Prop where
  /-- The array consists of cells. -/
  ok : A.Ok q b η d row
  /-- The kernel has smearing length `d/4`. -/
  kernel : IsKernel q.c₀ (d / 4) w
  /-- The partition of unity at radius `b`. -/
  part : IsPartition q.A₀ b A.y χ
  /-- The radius is large. -/
  b_ge : C ≤ b
  /-- The distances are large compared with the radius. -/
  d_ge : C * b ≤ d
  /-- The lattice sum is small. -/
  row_small : C * b ^ 2 * row ≤ 1
  /-- The cut-off error is nonnegative. -/
  η_nonneg : 0 ≤ η
  /-- The effective tilts are in the window. -/
  window : ∀ z, μ - A.B w z ∈ Set.Icc q.lo q.hi

/-- A branch function for the labelling `lab`: in `C_c^∞`, antisymmetric in the electrons of each
site, electrons with label `i` in the closed ball of radius `b` about `y_i`, exterior electrons at
distance `≥ b/2` from all centres. -/
structure IsBranch (A : Arr) (b : ℝ) (lab : Fin n → Option (Fin A.m)) (J : Wavefn n) :
    Prop where
  /-- The function is smooth with compact support. -/
  smooth : Smooth J
  /-- Antisymmetry within each site. -/
  anti : ∀ i, AntisymmOn (grp lab (some i)) J
  /-- The electrons of a site are near its centre. -/
  inside : ∀ i, SuppIn (Metric.closedBall (A.y i) b) (grp lab (some i)) J
  /-- The exterior electrons are away from all centres. -/
  outside : SuppIn {x | ∀ i, b / 2 ≤ ‖x - A.y i‖} (grp lab none) J

/-- Excited mass of a branch function, summed over its neutral sites. -/
noncomputable def Arr.excBr (A : Arr) (lab : Fin n → Option (Fin A.m)) (J : Wavefn n) : ℝ :=
  ∑ i, if h : (grp lab (some i)).card = A.Z i then excOn (A.u i) (grp lab (some i)) h J else 0

/-- **M3, neutral pairs** (inputs A9, K3, K10).  In a branch `J`, with `C` depending on the
`Quality`: `∑_{i<l neutral} ⟨D_w(σ_i,σ_l)⟩_J ≥ ∑_{i<l neutral} v_{il} ‖J‖² - (g/4) ∑ exc_i - C m b⁴
row² ‖J‖²`.

Used by M5. -/
def M3_NeutralPairs : Prop := ∀ q : Quality, q.Ok → ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Arr)
  (b η d row μ : ℝ) (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), ArrayHyp q C A b η d row μ w χ →
  ∀ (n : ℕ) (lab : Fin n → Option (Fin A.m)) (J : Wavefn n), IsBranch A b lab J →
    (∑ i with (grp lab (some i)).card = A.Z i, ∑ l with (grp lab (some l)).card = A.Z l ∧ i < l,
        A.v w i l) * nSq J - q.g / 4 * A.excBr lab J - C * A.m * (b ^ 4 * row ^ 2) * nSq J
    ≤ ∑ i with (grp lab (some i)).card = A.Z i, ∑ l with (grp lab (some l)).card = A.Z l ∧ i < l,
        mean J fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (chg (A.Y l) (grp lab (some l)) x)

/-- **M4, field terms** (inputs A9, K10).  In a branch `J`, with `ρ = defects`:
`∑_{i neutral} ⟨D_w(σ_i,ρ)⟩_J ≥ ⟨∑_{i neutral} ∫ refPot_i dρ⟩_J - (g/4) ∑ exc_i - ⅛ ⟨D_w(ρ,ρ)⟩_J`.

Used by M5. -/
def M4_FieldTerms : Prop := ∀ q : Quality, q.Ok → ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Arr)
  (b η d row μ : ℝ) (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), ArrayHyp q C A b η d row μ w χ →
  ∀ (n : ℕ) (lab : Fin n → Option (Fin A.m)) (J : Wavefn n), IsBranch A b lab J →
    (mean J fun x => ∑ i with (grp lab (some i)).card = A.Z i,
        (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a)
      - q.g / 4 * A.excBr lab J
      - 1 / 8 * mean J (fun x => Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x))
    ≤ ∑ i with (grp lab (some i)).card = A.Z i,
        mean J fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x)

/-- **M5, branch inequality** (inputs A3, K4, K10, M3, M4).  Under `ArrayHyp`, for every electron
number `n`, labelling and branch function `J`, with `C`, `c₁ > 0` depending on the `Quality` only:
`form_{tot}(J) - ⟨∑_j debit⟩_J + μ (n - Z) ‖J‖²
  ≥ (W - C m (b⁴ row² + η)) ‖J‖² + c₁ (∑ exc_i + M_lab ‖J‖²)`.

Used by M6, M8.  For smooth branch functions; the version for pieces of `H¹` states is M8. -/
def M5_BranchInequality : Prop := ∀ q : Quality, q.Ok → ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ ∀ (A : Arr)
  (b η d row μ : ℝ) (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), ArrayHyp q C A b η d row μ w χ →
  ∀ (n : ℕ) (lab : Fin n → Option (Fin A.m)) (J : Wavefn n), IsBranch A b lab J →
    (A.W w - C * A.m * (b ^ 4 * row ^ 2 + η)) * nSq J
      + c₁ * (A.excBr lab J + A.misplaced lab * nSq J)
    ≤ formOn A.tot Finset.univ J - mean J (fun x => ∑ j, debit χ (x j))
      + μ * ((n : ℝ) - A.Ztot) * nSq J

/-- **M6, lower bound for arrays** (inputs A4, M5).  Under `ArrayHyp`, for every `n` and
antisymmetric `Ψ ∈ C_c^∞` of `n` electrons: `form_{tot}(Ψ) + μ (n - Z) ‖Ψ‖² ≥ (W - C m (b⁴ row² +
η)) ‖Ψ‖² + c₁ (𝒩(Ψ) + 𝓜(Ψ))`.

Used by C1, C2, S3, S5.  The loss `C m b⁴ row²` need not be small. -/
def M6_ArrayLower : Prop := ∀ q : Quality, q.Ok → ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ ∀ (A : Arr)
  (b η d row μ : ℝ) (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), ArrayHyp q C A b η d row μ w χ →
  ∀ (n : ℕ) (Ψ : Wavefn n), Smooth Ψ → Antisymm Ψ →
    (A.W w - C * A.m * (b ^ 4 * row ^ 2 + η)) * nSq Ψ + c₁ * (A.exc χ Ψ + A.mis χ Ψ)
      ≤ formOn A.tot Finset.univ Ψ + μ * ((n : ℝ) - A.Ztot) * nSq Ψ

/-- **M7, upper bound for arrays** (inputs A1, A5).  The array has `Z` protons, `Z` the neutral
electron number, and `E_{tot}(Z) ≤ W + m η`.

Used by C1, C2, C4, S3, S5.  No condition on the potential `B_w` and no smallness of `row`. -/
def M7_ProductUpper : Prop := ∀ (q : Quality) (A : Arr) (b η d row : ℝ) (w : E3 → ℝ), q.Ok →
  A.Ok q b η d row → 0 < b → 16 * b ≤ d → IsKernel q.c₀ (d / 4) w →
    A.tot.card = A.Ztot ∧ gsE A.Ztot A.tot ≤ A.W w + A.m * η

/-- **H9, the hydrogen unit** (inputs H4, H8).  One proton at `0` is a good unit on the window
`[.13, .47]` with a frame of two states (`φ⊗↑`, `φ⊗↓`) and dipole `0`.

Used by C3, C8, S1.  (That its energy is `-1/2` is proved: `gsE_one_singleton` in
`D69N/Route/StatementsStage1.lean`.) -/
def H9_HydrogenUnit : Prop := ∃ (u : Fin 2 → H1State 1) (g c : ℝ),
  GoodUnit (r := 1) {0} 1 u g c (13 / 100) (47 / 100) ∧ ∀ a, dip {0} (u 0).ψ a = 0

/-- **C11, a polar unit** (inputs C8, C10).  There is a finite set of protons that is a good unit on
the window `[.14, .46]` and whose neutral ground state `u 0` has a nonzero dipole moment.

Used by S5, S7 as a hypothesis, and by the assembly S8. -/
def C11_PolarUnit : Prop := ∃ (Y : Finset E3) (Z r : ℕ) (u : Fin (r + 1) → H1State Z) (g c : ℝ),
  GoodUnit Y Z u g c (14 / 100) (46 / 100) ∧ ∃ a, dip Y (u 0).ψ a ≠ 0

/-- **S5, fragment A** (inputs A1, K10, M6, M7, S1–S4a): the outward shell with some hydrogen
atoms in the cavity.  If a polar unit exists, then for every `ε > 0` there is a nonempty finite
proton set `S` with `E_S(|S| - 1) - E_S(|S|) ≤ 1/2 - 3/10 + ε`.

Used by the assembly S8.  Conditional on `C11_PolarUnit`. -/
def S5_FragmentA : Prop := C11_PolarUnit → ∀ ε : ℝ, 0 < ε → ∃ S : Finset E3, S.Nonempty ∧
  ∃ N : ℕ, N + 1 = S.card ∧ gsE N S - gsE S.card S ≤ 1 / 2 - 3 / 10 + ε

/-- **S7, fragment B** (inputs A5, A12, S1–S3, S4b): the inward shell with an empty cavity.  If a
polar unit exists, then for every `ε > 0` there is a nonempty finite proton set `S` with
`E_S(|S| + 1) - E_S(|S|) ≤ -3/10 + ε`.

Used by the assembly S8.  Conditional on `C11_PolarUnit`. -/
def S7_FragmentB : Prop := C11_PolarUnit → ∀ ε : ℝ, 0 < ε → ∃ S : Finset E3, S.Nonempty ∧
  gsE (S.card + 1) S - gsE S.card S ≤ -(3 / 10) + ε

/-! # Sanity checks -/

/-- Moving by the identity does nothing. -/
theorem tp_refl (f : Wavefn n) : tp (LinearIsometryEquiv.refl ℝ E3) 0 f = f := by
  funext s x
  change f s (fun j => x j - 0) = f s x
  simp

/-- Without isometries and shifts `pull` is the permutation of the electrons. -/
theorem pull_refl (π : Equiv.Perm (Fin N)) (x : Pos N) :
    pull (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun _ => 0) π x = x ∘ π := by
  funext j
  change x (π j) - 0 = x (π j)
  simp

/-- If all sites are neutral and there is no exterior electron, there are no defects. -/
theorem defects_eq_zero {m : ℕ} (Y : Fin m → Finset E3) (Z : Fin m → ℕ)
    (lab : Fin n → Option (Fin m)) (x : Pos n) (h : ∀ i, (grp lab (some i)).card = Z i)
    (h0 : grp lab none = ∅) : defects Y Z lab x = 0 := by
  simp [defects, h, h0]

/-- The potential of `h + ½` is a labelled Coulomb potential, as F6 and F7 require. -/
theorem atomPot_add_eq_labPot :
    (fun x : Pos 1 => atomPot x + 1 / 2) = labPot (fun _ => {0}) ∅ (1 / 2) := by
  funext x
  simp [atomPot, labPot]

end D69N
