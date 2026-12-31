/-
D69N formalization, the route to `WitnessHartree`: Lean statements of the nodes S1, S2, S3, S4a, S4b
(cubical shells of polar clusters), with the definitions they need.  No node is proved here; the
only theorems are sanity checks of the definitions, facts about the arrays that hold by
construction, and one join (part (a) of S1 from other nodes, taken as hypotheses).
-/
module

public import D69N.Route.StatementsStage1
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Statements of the nodes S1, S2, S3, S4a, S4b

From a polar unit (`C11_PolarUnit`) these nodes build two large neutral arrays of clusters and
control the electrostatic potential of their near-minimisers in the cavity.  The two fragments of
`WitnessHartree` (`S5_FragmentA`, `S7_FragmentB`) are made from them.

## The arrays

* `b` is a **natural number**, the cut-off radius.  All other parameters are functions of `b` and of
  the length `|p|` of the dipole moment `p` of the cluster: the lattice constant `d = b⁸` (`shD`),
  the size `K = ⌊(3/10) d² / (4π|p|)⌋` (`shK`) and the voltage `V = 4π|p|K/d²` (`shV`), which is at
  most `3/10` and tends to `3/10`.
* The sites are the points `d (n + (½,½,½))`, `n ∈ ℤ³`.  The *shell* is `K < |n + ½|_∞ < 2K`, the
  *cavity* `|n + ½|_∞ < K/2`.
* `σ = 1` or `σ = -1` is the direction of the dipoles: the cluster at the shell site `n` is turned
  by an isometry that takes `p` to `σ |p| ν_n`, `ν_n = nrm n` the outward normal.  So the direction
  of `p` itself, its sign included, enters the choice of the isometry.
* `shellArr σ p b P H j`: the shell with direction `σ` and hydrogen atoms at the first `j` cavity
  sites, `0 ≤ j ≤ K' = |cavity K|`.  Fragment A is `σ = 1` with a suitable `j ≥ 1`, fragment B is
  `σ = -1`, `j = 0`.  The nodes are stated for both directions and all `j`.

## Order of the choices

1. the cluster, a good unit on the window `[.14, .46]` with dipole moment `p ≠ 0`; the constants
   `c₀` of the kernel and `A₀` of the partition of unity;
2. a `Quality` `q` with this window and a constant `C₀` of the cut-off errors (`S1a_ShellCells`,
   `ShellSetup`);
3. the constants of the nodes, and thresholds for `b`: they depend on `q`, `p`, `C₀`, never on `b`,
   `j`, on the cells or on a wavefunction;
4. `b`, which fixes `d = b⁸`, `K`, `V`, the shell; then the cells `P`, `H` of radius `b`, a kernel
   `w` of length `d/4` and a partition of unity;
5. the number `j` of cavity atoms; then wavefunctions and points.

## Where the potential is controlled

The *reference* potential `B_w` is controlled at every point of `ℝ³` (S2).  The potential `Θ` of a
wavefunction (`theta`) is controlled only at points with distance `≥ d/2` from all centres, for
kernels of length `d/4` and `16 b ≤ d` (S4a, S4b).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {n k r N : ℕ}

/-! # Definitions -/

/-! ## Potential at a point, dipole moment as a vector -/

/-- `Θ_Y(z; x) = ∑_{a ∈ Y} 1/|z - a| - ∑_j 1/|z - x_j|`: the electrostatic potential at `z` of the
protons `Y` and of electrons at the points `x_j`.  Adding a proton at `z ∉ Y` changes the Coulomb
energy by `Θ_Y(z; x)` (`coulOn_insert`), adding an electron at `z` by `-Θ_Y(z; x)`. -/
noncomputable def theta (Y : Finset E3) (z : E3) (x : Pos n) : ℝ :=
  ∑ a ∈ Y, 1 / ‖z - a‖ - ∑ j, 1 / ‖z - x j‖

/-- The dipole moment (protons minus electrons) of the state `v` as a vector; its components are
`dip Y v a`. -/
noncomputable def dipVec (Y : Finset E3) (v : Wavefn k) : E3 := WithLp.toLp 2 fun a => dip Y v a

/-! ## Arrays of moved copies of cells on the lattice -/

/-- The data of one cell with centre `0`, without conditions: protons, electron number, reference
states, energy. -/
structure CellData where
  /-- Protons. -/
  Y : Finset E3
  /-- Electron number of the neutral cell. -/
  Z : ℕ
  /-- The frame has `r + 1` elements. -/
  r : ℕ
  /-- Reference states. -/
  u : Fin (r + 1) → Wavefn Z
  /-- Energy. -/
  e : ℝ

/-- The array with sites `d (n_i + (½,½,½))`: at site `i` stands the cell `c i`, turned by the
isometry `O i` and moved to the site, as in `A11_CellTransport`. -/
noncomputable def latArr {m : ℕ} (d : ℝ) (nn : Fin m → Fin 3 → ℤ) (O : Fin m → Isom3)
    (c : Fin m → CellData) : Arr where
  m := m
  y := fun i => d • ctr (nn i)
  Y := fun i => (c i).Y.image fun a => d • ctr (nn i) + O i a
  Z := fun i => (c i).Z
  r := fun i => (c i).r
  u := fun i l => tp (O i) (d • ctr (nn i)) ((c i).u l)
  e := fun i => (c i).e

/-- The centres of the array are distinct points of the lattice `d (ℤ³ + (½,½,½))`. -/
def OnLattice (d : ℝ) (A : Arr) : Prop :=
  ∃ nn : Fin A.m → Fin 3 → ℤ, Function.Injective nn ∧ ∀ i, A.y i = d • ctr (nn i)

/-! ## Parameters -/

/-- The lattice constant `d = b⁸`. -/
noncomputable def shD (b : ℕ) : ℝ := (b : ℝ) ^ 8

/-- The size `K = ⌊(3/10) d² / (4π|p|)⌋` of the shell, in lattice units. -/
noncomputable def shK (p : E3) (b : ℕ) : ℕ := ⌊3 / 10 * shD b ^ 2 / (4 * Real.pi * ‖p‖)⌋₊

/-- The voltage `V = 4π|p|K/d²`; `V ≤ 3/10` (`shV_le`) and `V ≥ 3/10 - 4π|p|/d²` (`le_shV`). -/
noncomputable def shV (p : E3) (b : ℕ) : ℝ := 4 * Real.pi * ‖p‖ * shK p b / shD b ^ 2

/-- The tilt `μ` of the array: `.15` for outward dipoles (`σ = 1`), `.45` for inward dipoles
(`σ = -1`).  With it `μ - B_w` stays in `[.14, .46]`, since `B_w` lies between `-σV` and `0`, up to
a small error. -/
noncomputable def tilt (σ : ℤˣ) : ℝ := 3 / 10 - 3 / 20 * ((σ : ℤ) : ℝ)

/-! ## The shell and the two arrays -/

/-- An isometry that takes `p` to `|p| e`, for a unit vector `e` (`orient_apply`): the reflection in
the plane orthogonal to `p - |p| e` (the identity if `p = |p| e`). -/
noncomputable def orient (p e : E3) : Isom3 := (Submodule.span ℝ {p - ‖p‖ • e})ᗮ.reflection

/-- An enumeration of the shell sites. -/
noncomputable def shellPt (K : ℕ) (i : Fin (shell K).card) : Fin 3 → ℤ := (shell K).equivFin.symm i

/-- An enumeration of the cavity sites, numbered from `0`.  (For `l ≥ |cavity K|` the value is `0`;
it is not used.) -/
noncomputable def cavPt (K l : ℕ) : Fin 3 → ℤ :=
  if h : l < (cavity K).card then (cavity K).equivFin.symm ⟨l, h⟩ else 0

/-- The array `𝒜` with direction `σ` and `j` cavity atoms.  At every shell site `n` stands the cell
`P`, turned so that `p` becomes `σ |p| ν_n`; at the first `j` cavity sites stands the cell `H`, not
turned.  For `j = 0` the cell `H` does not occur.  Passing from `j` to `j + 1` adds the last site
and changes nothing else. -/
noncomputable def shellArr (σ : ℤˣ) (p : E3) (b : ℕ) (P H : CellData) (j : ℕ) : Arr :=
  latArr (shD b) (Fin.append (shellPt (shK p b)) fun l : Fin j => cavPt (shK p b) l)
    (Fin.append (fun i => orient p (((σ : ℤ) : ℝ) • nrm (shellPt (shK p b) i)))
      fun _ : Fin j => LinearIsometryEquiv.refl ℝ E3)
    (Fin.append (fun _ : Fin (shell (shK p b)).card => P) fun _ : Fin j => H)

/-! ## The data fixed before `b`, and the cells at radius `b` -/

/-- What is chosen before `b`: a quality `q` with the window `[.14, .46]`, the dipole moment `p ≠ 0`
of the cluster, a constant `C₀ > 0` for the cut-off errors `C₀ e^{-b/C₀}`. -/
structure ShellSetup (q : Quality) (p : E3) (C₀ : ℝ) : Prop where
  /-- The constants are admissible. -/
  ok : q.Ok
  /-- Lower end of the window. -/
  lo : q.lo = 14 / 100
  /-- Upper end of the window. -/
  hi : q.hi = 46 / 100
  /-- The cluster has a dipole moment. -/
  dip_ne : p ≠ 0
  /-- The constant of the cut-off errors is positive. -/
  pos : 0 < C₀

/-- The two cells of radius `b` with centre `0`, of quality `q` and cut-off error `C₀ e^{-b/C₀}`:
`P` has the dipole moment `p` up to the cut-off error, `H` is a hydrogen atom, with energy `-1/2`
and dipole moment `0` up to the cut-off error. -/
structure ShellCells (q : Quality) (p : E3) (C₀ b : ℝ) (P H : CellData) : Prop where
  /-- `P` is a cell. -/
  polar : IsCell q b (C₀ * Real.exp (-b / C₀)) 0 P.Y P.Z P.u P.e
  /-- The dipole moment of the reference state of `P`. -/
  polar_dip : ∀ a, |dip P.Y (P.u 0) a - p a| ≤ C₀ * Real.exp (-b / C₀)
  /-- `H` is a cell. -/
  atom : IsCell q b (C₀ * Real.exp (-b / C₀)) 0 H.Y H.Z H.u H.e
  /-- `H` has one proton, at the centre. -/
  atom_protons : H.Y = {0}
  /-- The energy of `H` is that of the hydrogen atom. -/
  atom_energy : H.e = -(1 / 2)
  /-- The dipole moment of the reference state of `H`. -/
  atom_dip : ∀ a, |dip H.Y (H.u 0) a| ≤ C₀ * Real.exp (-b / C₀)

/-- `X(z) = ∑_lab ⟨∑_{j exterior} 1/|z - x_j|⟩_{Ψ_lab} ≥ 0`: the repulsion at `z` by the electrons
that the labelling assigns to no site.  The kernel is `1/|·|`, not the smeared one: such electrons
may be close to `z`. -/
noncomputable def Arr.extPot (A : Arr) (χ : Option (Fin A.m) → E3 → ℝ) (Ψ : Wavefn n) (z : E3) :
    ℝ :=
  ∑ lab : Fin n → Option (Fin A.m),
    mean (branch χ lab Ψ) fun x => ∑ j ∈ grp lab none, 1 / ‖z - x j‖

/-! # S1: cells and arrays -/

/-- **S1, part (a): the two cells** (inputs H9, M0, M2).  Let `Y` be a good unit on `[.14, .46]`
whose ground state `u 0` has the dipole moment `p ≠ 0`, and `c₀, A₀ > 0`.  There are a quality `q`
with these constants and this window, and `C₀`, such that for all natural `b ≥ C₀` there are a cell
`P` of radius `b` with the protons `Y` and the dipole moment `p + O(C₀ e^{-b/C₀})`, and a hydrogen
cell `H` of the same quality.

Used by S5, S7.  `q` and `C₀` depend on the unit and on `c₀`, `A₀` only.  Proved from its inputs
below (`S1a_of`). -/
def S1a_ShellCells : Prop := ∀ (Y : Finset E3) (Z r : ℕ) (u : Fin (r + 1) → H1State Z)
  (g c c₀ A₀ : ℝ), GoodUnit Y Z u g c (14 / 100) (46 / 100) → dipVec Y (u 0).ψ ≠ 0 → 0 < c₀ →
  0 < A₀ → ∃ (q : Quality) (C₀ : ℝ), ShellSetup q (dipVec Y (u 0).ψ) C₀ ∧ q.c₀ = c₀ ∧ q.A₀ = A₀ ∧
    ∀ b : ℕ, C₀ ≤ b → ∃ P H : CellData, P.Y = Y ∧ ShellCells q (dipVec Y (u 0).ψ) C₀ b P H

/-- **S1, part (b): the arrays** (inputs A11, K6).  There is `C`, depending on `q`, `p`, `C₀`, such
that for all natural `b ≥ C`, with `d = b⁸`, `K = shK p b`, `K' = |cavity K|`:
`K ≥ 2`, `K ≤ C b¹⁶`, `b⁴⁸ ≤ C K'`; and for all cells `P`, `H` of radius `b`, both directions `σ`
and all `j ≤ K'` the array `shellArr σ p b P H j` has at most `C b⁴⁸` sites and is admissible
(`Arr.Ok`) with distance `d` and `row = C (1 + log K)/d³`.

Used by S2, S3, S5, S7.  That the centres are distinct points of the lattice is proved below
(`onLattice_shellArr`), and so is what changes from `j` to `j + 1` (`shellArr_tot_succ`,
`shellArr_Ztot_succ`). -/
def S1b_ShellArray : Prop := ∀ (q : Quality) (p : E3) (C₀ : ℝ), ShellSetup q p C₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
    2 ≤ shK p b ∧ (shK p b : ℝ) ≤ C * (b : ℝ) ^ 16 ∧
    (b : ℝ) ^ 48 ≤ C * (cavity (shK p b)).card ∧
    ∀ P H : CellData, ShellCells q p C₀ b P H →
      ∀ (σ : ℤˣ) (j : ℕ), j ≤ (cavity (shK p b)).card →
        ((shellArr σ p b P H j).m : ℝ) ≤ C * (b : ℝ) ^ 48 ∧
        (shellArr σ p b P H j).Ok q b (C₀ * Real.exp (-(b : ℝ) / C₀)) (shD b)
          (C * (1 + Real.log (shK p b)) / shD b ^ 3)

/-- **S1, the shell arrays**: part (a) cells, part (b) arrays.

Used by S2, S3, S5, S7. -/
def S1_ShellArray : Prop := S1a_ShellCells ∧ S1b_ShellArray

/-! # S2: the reference potential -/

/-- **S2, the potential of the shell** (inputs K3, K6, K9, S1b).  For every `ε > 0` there is `b₀`,
depending on `q`, `p`, `C₀`, `ε`, such that for all natural `b ≥ b₀`, all cells of radius `b`, every
kernel `w` of length `d/4`, both directions `σ` and all `j ≤ K'`, the mean potential `B_w` of the
array satisfies `|B_w(z) + σ V profile_K(z/d)| ≤ ε` for **all** `z ∈ ℝ³`.

Used by S3 (window of the tilts, which needs all `z`), S5, S7.  In the cavity, `|z|_∞ ≤ K d`, the
profile is `1`: there `B_w = -V` for outward dipoles and `+V` for inward dipoles, up to `ε`; for
`|z|_∞ ≥ 2 K d` the profile is `0`.  `B_w` is made with the smeared kernel, so it is finite also at
protons.  No rate is claimed (the proof gives `C/d`). -/
def S2_ShellPotential : Prop := ∀ (q : Quality) (p : E3) (C₀ : ℝ), ShellSetup q p C₀ →
  ∀ ε : ℝ, 0 < ε → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ P H : CellData, ShellCells q p C₀ b P H →
    ∀ w, IsKernel q.c₀ (shD b / 4) w → ∀ (σ : ℤˣ) (j : ℕ), j ≤ (cavity (shK p b)).card → ∀ z : E3,
      |(shellArr σ p b P H j).B w z
        + ((σ : ℤ) : ℝ) * shV p b * profile (shK p b) ((shD b)⁻¹ • z)| ≤ ε

/-! # S3: hypotheses of the array theorem, and its consequences for near-minimisers -/

/-- **S3, part (a): the arrays satisfy the hypotheses of M6** (inputs S1b, S2).  For every smallness
constant `C₁` there is `b₀`, depending on `q`, `p`, `C₀`, `C₁`, such that for all natural `b ≥ b₀`,
all cells of radius `b`, every kernel of length `d/4`, both directions and all `j ≤ K'` there is a
number `row` such that `ArrayHyp` holds with the constant `C₁`, the tilt `tilt σ` (`.15` outward,
`.45` inward) and every partition of unity, and `C₁ m (b⁴ row² + η) ≤ b⁵`, `η = C₀ e^{-b/C₀}`.

Used by part (b) and S5, with the constant of M6 (K10) for `C₁`.  The loss `C₁ m (b⁴ row² + η)` is
not small: its true size is `b⁴ log² b`.  It is small compared with `d = b⁸` and with `K' ~ b⁴⁸`. -/
def S3a_ShellHyp : Prop := ∀ (q : Quality) (p : E3) (C₀ : ℝ), ShellSetup q p C₀ →
  ∀ C₁ : ℝ, ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ P H : CellData, ShellCells q p C₀ b P H →
    ∀ w, IsKernel q.c₀ (shD b / 4) w → ∀ (σ : ℤˣ) (j : ℕ), j ≤ (cavity (shK p b)).card →
      ∃ row : ℝ, (∀ χ, IsPartition q.A₀ b (shellArr σ p b P H j).y χ →
        ArrayHyp q C₁ (shellArr σ p b P H j) b (C₀ * Real.exp (-(b : ℝ) / C₀)) (shD b) row (tilt σ)
          w χ) ∧
        C₁ * (shellArr σ p b P H j).m * ((b : ℝ) ^ 4 * row ^ 2 + C₀ * Real.exp (-(b : ℝ) / C₀))
          ≤ (b : ℝ) ^ 5

/-- **S3, part (b): energy and near-minimisers of the arrays** (inputs A1, A4, M6, M7, part (a)).
There are `C > 0` and `b₀`, depending on `q`, `p`, `C₀`, such that for all natural `b ≥ b₀`, all
cells of radius `b`, every kernel `w` of length `d/4`, both directions, all `j ≤ K'` and every
partition of unity, with `𝒮 = shellArr σ p b P H j`, `S = tot 𝒮` its protons and `Z` its neutral
electron number:

1. `|S| = Z` and `|E_S(Z) - W(𝒮)| ≤ b⁵`;
2. every antisymmetric `Ψ ∈ C_c^∞` of `Z` electrons with `‖Ψ‖ = 1` and energy at most `E_S(Z) + 1`
   satisfies `𝒩(Ψ) + 𝓜(Ψ) ≤ C b⁵`.

Used by S5, S7.  `C` is chosen before `Ψ`: in S7 item 2 is applied to a second, modified state.
Item 1 does not locate the energy to accuracy `o(1)`.  Nothing is claimed for other electron
numbers. -/
def S3b_NearMinimisers : Prop := ∀ (q : Quality) (p : E3) (C₀ : ℝ), ShellSetup q p C₀ →
  ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ P H : CellData, ShellCells q p C₀ b P H →
    ∀ w, IsKernel q.c₀ (shD b / 4) w → ∀ (σ : ℤˣ) (j : ℕ), j ≤ (cavity (shK p b)).card →
      ∀ χ, IsPartition q.A₀ b (shellArr σ p b P H j).y χ →
        (shellArr σ p b P H j).tot.card = (shellArr σ p b P H j).Ztot ∧
        |gsE (shellArr σ p b P H j).Ztot (shellArr σ p b P H j).tot - (shellArr σ p b P H j).W w|
          ≤ (b : ℝ) ^ 5 ∧
        ∀ Ψ : Wavefn (shellArr σ p b P H j).Ztot, Smooth Ψ → Antisymm Ψ → nSq Ψ = 1 →
          formOn (shellArr σ p b P H j).tot Finset.univ Ψ
            ≤ gsE (shellArr σ p b P H j).Ztot (shellArr σ p b P H j).tot + 1 →
          (shellArr σ p b P H j).exc χ Ψ + (shellArr σ p b P H j).mis χ Ψ ≤ C * (b : ℝ) ^ 5

/-- **S3, the array theorem for the shells**: part (a) hypotheses, part (b) energy and
near-minimisers.

Used by S5, S7. -/
def S3_ShellHyp : Prop := S3a_ShellHyp ∧ S3b_NearMinimisers

/-! # S4: reading the potential from a wavefunction -/

/-- **S4a, reading the potential at a point** (inputs A4, A9, K3, K6).  For every quality `q` there
is `C` such that for every array of cells of quality `q` and radius `b` with centres in the lattice
`d (ℤ³ + (½,½,½))`, `16 b ≤ d`, every kernel `w` of length `d/4`, every partition of unity `χ`,
every antisymmetric `Ψ ∈ C_c^∞` with `‖Ψ‖ = 1` and every point `z` with `|z - y_i| ≥ d/2` for all
sites: `|⟨Θ(z)⟩_Ψ + X(z) - B_w(z)| ≤ C [ (b/d²) (1 + 𝒩(Ψ)) + 𝓜(Ψ)/d ]`,
`Θ` the potential of the protons and electrons (`theta`), `X(z) ≥ 0` the part of the exterior
electrons (`Arr.extPot`).  In particular `⟨Θ(z)⟩_Ψ ≤ B_w(z) + C [...]`.

Used by S5 (at the next cavity site) and S4b.  `C` depends on neither the number of sites, nor `b`,
`d`, `Ψ`, `z`.  The electron number `n` is arbitrary (the written proof has `n = Z`, but uses only
that `𝓜` counts the misplaced charge); S5 and S7 need `n = Z`.  Nothing is claimed at points closer
than `d/2` to a site, and there is no lower bound for `⟨Θ(z)⟩_Ψ` at a single point, because exterior
electrons may be close to `z`. -/
def S4a_Reading : Prop := ∀ q : Quality, q.Ok → ∃ C : ℝ, 0 < C ∧ ∀ (A : Arr) (b η d row : ℝ)
  (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), A.Ok q b η d row → OnLattice d A → 0 < b →
  16 * b ≤ d → IsKernel q.c₀ (d / 4) w → IsPartition q.A₀ b A.y χ →
  ∀ (n : ℕ) (Ψ : Wavefn n), Smooth Ψ → Antisymm Ψ → nSq Ψ = 1 →
  ∀ z : E3, (∀ i, d / 2 ≤ ‖z - A.y i‖) →
    |mean Ψ (theta A.tot z) + A.extPot χ Ψ z - A.B w z|
      ≤ C * (b / d ^ 2 * (1 + A.exc χ Ψ) + A.mis χ Ψ / d)

/-- **S4b, reading the potential in the mean over a small ball** (inputs A4, S4a).  In the setting
of S4a let `v ≥ 0` be a weight with `∫ v = 1`, `v ≤ M ϱ⁻³`, that vanishes outside the ball
`B(z₀, ϱ)` and at all points closer than `d/2` to a site, and let `B_w ≥ β` where `v ≠ 0`.  Then
`∫ v(z) ⟨Θ(z)⟩_Ψ dz ≥ β - C [ (b/d²) (1 + 𝒩(Ψ)) + 𝓜(Ψ)/d + M 𝓜(Ψ)/ϱ ]`
with `C` depending on `q` only.

Used by S7, with `v = |η|²`, `η` the orbital of the added electron, `z₀` a cavity site and `ϱ` a
fraction of `d`; there `β = V - ε` by S2.  The last term pays for the exterior electrons, of which
only the mean number is known: `∫ v(z)/|z - x| dz ≤ 11 M/ϱ` for every `x`.  (The written proof has
`∫ v B_w` in place of `β`; with the lower bound `β` the measurability of `B_w` is not needed.) -/
def S4b_ReadingAverage : Prop := ∀ q : Quality, q.Ok → ∃ C : ℝ, 0 < C ∧ ∀ (A : Arr)
  (b η d row : ℝ) (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), A.Ok q b η d row → OnLattice d A →
  0 < b → 16 * b ≤ d → IsKernel q.c₀ (d / 4) w → IsPartition q.A₀ b A.y χ →
  ∀ (n : ℕ) (Ψ : Wavefn n), Smooth Ψ → Antisymm Ψ → nSq Ψ = 1 →
  ∀ (v : E3 → ℝ) (M ϱ β : ℝ) (z₀ : E3), 0 < ϱ → Measurable v →
    (∀ z, 0 ≤ v z ∧ v z ≤ M / ϱ ^ 3) → ∫ z, v z = 1 →
    (∀ z, v z ≠ 0 → ‖z - z₀‖ ≤ ϱ ∧ (∀ i, d / 2 ≤ ‖z - A.y i‖) ∧ β ≤ A.B w z) →
    β - C * (b / d ^ 2 * (1 + A.exc χ Ψ) + A.mis χ Ψ / d + M * A.mis χ Ψ / ϱ)
      ≤ ∫ z, v z * mean Ψ (theta A.tot z)

/-! # Sanity checks -/

/-- `nrm n` is a unit vector. -/
theorem norm_nrm (n : Fin 3 → ℤ) : ‖nrm n‖ = 1 := by
  unfold nrm
  split_ifs <;> simp

/-- `orient p e` takes `p` to `|p| e`. -/
theorem orient_apply (p : E3) {e : E3} (he : ‖e‖ = 1) : orient p e p = ‖p‖ • e :=
  Submodule.reflection_sub (by rw [norm_smul, he, mul_one, norm_norm])

/-- The cluster at the shell site `n` has the dipole direction `σ ν_n`. -/
theorem orient_nrm (p : E3) (σ : ℤˣ) (n : Fin 3 → ℤ) :
    orient p (((σ : ℤ) : ℝ) • nrm n) p = (((σ : ℤ) : ℝ) * ‖p‖) • nrm n := by
  rw [orient_apply, smul_smul, mul_comm]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [norm_nrm]

/-- The tilts of the two arrays. -/
theorem tilt_values : tilt 1 = 15 / 100 ∧ tilt (-1) = 45 / 100 := by
  constructor <;> norm_num [tilt]

/-- Adding a proton at `z` changes the Coulomb energy by `Θ_Y(z; x)`. -/
theorem coulOn_insert (Y : Finset E3) {z : E3} (hz : z ∉ Y) (x : Pos n) :
    coulOn (insert z Y) Finset.univ x = coulOn Y Finset.univ x + theta Y z x := by
  have h1 : nucRep (insert z Y) = nucRep Y + ∑ a ∈ Y, 1 / ‖z - a‖ := by
    have e : ∀ a, ∑ c ∈ insert z Y with a ≠ c, 1 / ‖a - c‖
        = (if a ≠ z then 1 / ‖a - z‖ else 0) + ∑ c ∈ Y with a ≠ c, 1 / ‖a - c‖ := fun a => by
      rw [Finset.sum_filter, Finset.sum_insert hz, ← Finset.sum_filter]
    have e2 : ∑ c ∈ Y with z ≠ c, 1 / ‖z - c‖ = ∑ a ∈ Y, 1 / ‖z - a‖ := by
      rw [(Finset.filter_eq_self (p := fun c => z ≠ c)).2 fun c hc h => hz (h ▸ hc)]
    have e3 : ∑ a ∈ Y, (if a ≠ z then 1 / ‖a - z‖ else 0) = ∑ a ∈ Y, 1 / ‖z - a‖ :=
      Finset.sum_congr rfl fun a ha => by
        rw [ite_eq_left fun h : a = z => hz (h ▸ ha), norm_sub_rev]
    rw [nucRep, Finset.sum_insert hz, nucRep]
    simp only [e, Finset.sum_add_distrib, e2, e3]
    simp only [ne_eq, not_true_eq_false, ite_false]
    ring
  have h2 : ∀ j, ∑ a ∈ insert z Y, 1 / ‖x j - a‖ = 1 / ‖z - x j‖ + ∑ a ∈ Y, 1 / ‖x j - a‖ :=
    fun j => by rw [Finset.sum_insert hz, norm_sub_rev]
  simp only [coulOn, theta, h1, h2, Finset.sum_add_distrib]
  ring

/-- `profile = 1` on the cube `|ξ|_∞ ≤ K`. -/
theorem profile_eq_one {K : ℕ} (hK : 1 ≤ K) {ξ : E3} (h : ∀ a, |ξ a| ≤ K) : profile K ξ = 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : max |ξ 0| (max |ξ 1| |ξ 2|) / K ≤ 1 := by
    rw [div_le_one hK']
    exact max_le (h 0) (max_le (h 1) (h 2))
  rw [profile, min_eq_left]
  exact le_max_of_le_right (by linarith)

/-- The voltage is at most `3/10`. -/
theorem shV_le {p : E3} (hp : p ≠ 0) {b : ℕ} (hb : 1 ≤ b) : shV p b ≤ 3 / 10 := by
  have h1 : 0 < 4 * Real.pi * ‖p‖ := by have := norm_pos_iff.2 hp; positivity
  have h2 : 0 < shD b := pow_pos (by exact_mod_cast hb) 8
  have h3 : (shK p b : ℝ) ≤ 3 / 10 * shD b ^ 2 / (4 * Real.pi * ‖p‖) :=
    Nat.floor_le (by positivity)
  rw [le_div_iff₀ h1] at h3
  rw [shV, div_le_iff₀ (by positivity)]
  linarith

/-- The voltage is at least `3/10 - 4π|p|/d²`. -/
theorem le_shV {p : E3} (hp : p ≠ 0) {b : ℕ} (hb : 1 ≤ b) :
    3 / 10 - 4 * Real.pi * ‖p‖ / shD b ^ 2 ≤ shV p b := by
  have h1 : 0 < 4 * Real.pi * ‖p‖ := by have := norm_pos_iff.2 hp; positivity
  have h2 : 0 < shD b := pow_pos (by exact_mod_cast hb) 8
  have h3 := (Nat.lt_floor_add_one (3 / 10 * shD b ^ 2 / (4 * Real.pi * ‖p‖))).le
  rw [div_le_iff₀ h1] at h3
  rw [shV, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
  change 3 / 10 * shD b ^ 2 ≤ ((shK p b : ℝ) + 1) * (4 * Real.pi * ‖p‖) at h3
  linarith

/-- The enumeration of the cavity takes values in the cavity. -/
theorem cavPt_mem {K l : ℕ} (h : l < (cavity K).card) : cavPt K l ∈ cavity K := by
  rw [cavPt, dite_eq_left h]
  exact Subtype.coe_prop _

/-- The centres of the arrays are distinct points of the lattice. -/
theorem onLattice_shellArr (σ : ℤˣ) (p : E3) (b : ℕ) (P H : CellData) {j : ℕ}
    (hj : j ≤ (cavity (shK p b)).card) : OnLattice (shD b) (shellArr σ p b P H j) := by
  refine ⟨_, Fin.append_injective_iff.2 ⟨fun i l h => ?_, fun i l h => ?_, fun i l h => ?_⟩,
    fun _ => rfl⟩
  · exact (shell _).equivFin.symm.injective (Subtype.ext h)
  · have hi := i.2.trans_le hj
    have hl := l.2.trans_le hj
    simp only [cavPt, hi, hl, dite_true] at h
    exact Fin.ext (Fin.mk.inj_iff.1 ((cavity _).equivFin.symm.injective (Subtype.ext h)))
  · have h1 : shellPt (shK p b) i ∈ shell (shK p b) := Subtype.coe_prop _
    have h2 := cavPt_mem (l.2.trans_le hj)
    rw [← h] at h2
    have h3 := (Finset.mem_filter.1 h1).2
    have h4 := (Finset.mem_filter.1 h2).2
    omega

/-- The data of the first sites do not change if one site is added at the end. -/
theorem append_castSucc {α : Type} {m j : ℕ} (u : Fin m → α) (f : ℕ → α) (i : Fin (m + j)) :
    Fin.append u (fun l : Fin (j + 1) => f l) (Fin.castSucc i)
      = Fin.append u (fun l : Fin j => f l) i := by
  induction i using Fin.addCases with
  | left i => exact (Fin.append_left u _ i).trans (Fin.append_left u _ i).symm
  | right l =>
    exact (Fin.append_right u (fun l : Fin (j + 1) => f l) (Fin.castSucc l)).trans
      (Fin.append_right u (fun l : Fin j => f l) l).symm

/-- The data of the site that is added at the end. -/
theorem append_last {α : Type} {m : ℕ} (u : Fin m → α) (f : ℕ → α) (j : ℕ) :
    Fin.append u (fun l : Fin (j + 1) => f l) (Fin.last (m + j)) = f j :=
  Fin.append_right u _ (Fin.last j)

/-- One more cavity atom adds one proton, at the next cavity site. -/
theorem shellArr_tot_succ (σ : ℤˣ) (p : E3) (b : ℕ) (P : CellData) {H : CellData} (hH : H.Y = {0})
    (j : ℕ) : (shellArr σ p b P H (j + 1)).tot
      = insert (shD b • ctr (cavPt (shK p b) j)) (shellArr σ p b P H j).tot := by
  ext a
  simp only [Arr.tot, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine (Fin.exists_fin_succ' (n := (shell (shK p b)).card + j)).trans ?_
  rw [or_comm]
  refine or_congr ?_ (exists_congr fun i => ?_)
  · simp only [shellArr, latArr]
    rw [append_last _ (cavPt _), append_last _ fun _ => H, append_last _ fun _ => _, hH]
    simp
  · simp only [shellArr, latArr]
    rw [append_castSucc _ (cavPt _), append_castSucc _ fun _ => H, append_castSucc _ fun _ => _]

/-- One more cavity atom adds one electron. -/
theorem shellArr_Ztot_succ (σ : ℤˣ) (p : E3) (b : ℕ) (P H : CellData) (j : ℕ) :
    (shellArr σ p b P H (j + 1)).Ztot = (shellArr σ p b P H j).Ztot + H.Z := by
  refine (Fin.sum_univ_castSucc (n := (shell (shK p b)).card + j) _).trans ?_
  simp only [shellArr, latArr, Arr.Ztot]
  rw [append_last _ fun _ => H]
  simp only [append_castSucc _ fun _ => H]
  rfl

/-! # A join: S1 (a) from H9, M0, M2 -/

/-- S1, part (a), from H9, M0 and M2: M2 for the cluster and for hydrogen, then a common quality. -/
theorem S1a_of (h9 : H9_HydrogenUnit) (h0 : M0_Monotone) (h2 : M2_CellOfUnit) : S1a_ShellCells := by
  intro Y Z r u g c c₀ A₀ hU hp hc₀ hA₀
  obtain ⟨u', g', c', hU', hdip⟩ := h9
  have hU'' := h0.2 _ _ _ _ _ _ _ _ (14 / 100) (46 / 100) hU' (by norm_num) (by norm_num)
  obtain ⟨q, hq, e1, e2, e3, e4, C, hC, h⟩ :=
    h2 _ _ _ _ _ _ _ _ c₀ A₀ hU (by norm_num) (by norm_num) hc₀ hA₀
  obtain ⟨q', hq', e1', e2', e3', e4', C', hC', h'⟩ :=
    h2 _ _ _ _ _ _ _ _ c₀ A₀ hU'' (by norm_num) (by norm_num) hc₀ hA₀
  have hmono : ∀ {D b : ℝ}, 0 < D → D ≤ max C C' → 0 ≤ b →
      D * Real.exp (-b / D) ≤ max C C' * Real.exp (-b / max C C') := fun {D b} hD hDC hb => by
    have : -b / D ≤ -b / max C C' := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      gcongr
    gcongr
  refine ⟨⟨max q.Z₀ q'.Z₀, min q.g q'.g, min q.c q'.c, min q.τ q'.τ, c₀, A₀, 14 / 100, 46 / 100⟩,
    max C C', ⟨⟨lt_min hq.g hq'.g, lt_min hq.c hq'.c, lt_min hq.τ hq'.τ, hc₀, hA₀, by norm_num,
      by norm_num⟩, rfl, rfl, hp, lt_max_of_lt_left hC⟩, rfl, rfl, fun b hb => ?_⟩
  have hb1 := (le_max_left _ _).trans hb
  have hb2 := (le_max_right _ _).trans hb
  have hb0 : (0 : ℝ) < b := hC.trans_le hb1
  obtain ⟨û, hû, hd⟩ := h b hb1
  obtain ⟨û', hû', hd'⟩ := h' b hb2
  have m1 := hmono hC (le_max_left _ _) hb0.le
  have m2 := hmono hC' (le_max_right _ _) hb0.le
  refine ⟨⟨Y, Z, r, û, gsE Z Y⟩, ⟨{0}, 1, 1, û', gsE 1 {0}⟩, rfl, ⟨?_, fun a => (hd a).trans m1,
    ?_, rfl, gsE_one_singleton 0, fun a => ?_⟩⟩
  · exact h0.1 q _ b _ _ _ _ _ _ _ _ hû hb0 m1 (le_max_left _ _) (min_le_left _ _)
      (min_le_left _ _) (min_le_left _ _) e1.symm e2.symm e3.le e4.ge
  · exact h0.1 q' _ b _ _ _ _ _ _ _ _ hû' hb0 m2 (le_max_right _ _) (min_le_right _ _)
      (min_le_right _ _) (min_le_right _ _) e1'.symm e2'.symm e3'.le e4'.ge
  · have := hd' a
    rw [hdip a, sub_zero] at this
    exact this.trans m2

end D69N
