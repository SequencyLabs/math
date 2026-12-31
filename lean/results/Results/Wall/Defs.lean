import Results.Wall.Imports
import Results.Wall.Statement

/-! Common definitions (package A0 of `notes/A/PLAN.md`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-! ### Spaces, orbitals, fields -/

/-- Antisymmetric `L²` functions of `n` electrons with spin. -/
abbrev Sec (n : ℕ) : Type := ↥(AntisymL2 n)

/- Shortcuts for the instance search, which is slow on these nested subtypes. -/
instance (n : ℕ) : NormedAddCommGroup (Sec n) := Submodule.normedAddCommGroup _
instance (n : ℕ) : InnerProductSpace ℂ (Sec n) := Submodule.innerProductSpace _
instance (n : ℕ) : NormedSpace ℂ (Sec n) := InnerProductSpace.toNormedSpace
instance (n : ℕ) : Module ℂ (Sec n) := NormedSpace.toModule
instance (n : ℕ) : NormedRing (Sec n →L[ℂ] Sec n) := ContinuousLinearMap.toNormedRing

instance (n : ℕ) : IsTopologicalRing (Sec n →L[ℂ] Sec n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (ContinuousLinearMap.toNormedRing.toSeminormedRing.toNonUnitalSeminormedRing)

/-- A number-preserving operator: one bounded operator for each number of electrons. -/
abbrev Op : Type := ∀ n : ℕ, Sec n →L[ℂ] Sec n

/-- `φ` vanishes almost everywhere outside `U`. -/
def SuppIn (U : Set E3) (φ : Orbital) : Prop := ∀ᵐ x, x ∉ U → φ x = 0

/-- `φ` is represented by a function in `C_c^∞(U; ℂ²)`. -/
def SmoothIn (U : Set E3) (φ : Orbital) : Prop :=
  ∃ φ' : E3 → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ φ' ∧ HasCompactSupport φ' ∧
    tsupport φ' ⊆ U ∧ φ =ᵐ[volume] φ'

/-- `A` is the annihilation operator `a(f)`: its adjoint maps `φ₁ ∧ ⋯ ∧ φ_n` to
`f ∧ φ₁ ∧ ⋯ ∧ φ_n`. -/
def IsAnn (f : Orbital) {n : ℕ} (A : Sec (n + 1) →L[ℂ] Sec n) : Prop :=
  ∀ φ : Fin n → Orbital, ContinuousLinearMap.adjoint A (slater φ) = slater (Fin.cons f φ)

open Classical in
/-- The annihilation operator `a(f) = ∫ conj f(x) a(x) dx`; it exists by `isAnn_ann`. -/
def ann (f : Orbital) {n : ℕ} : Sec (n + 1) →L[ℂ] Sec n :=
  if h : ∃ A : Sec (n + 1) →L[ℂ] Sec n, IsAnn f A then h.choose else 0

/-- The creation operator `a*(f)`. -/
def cre (f : Orbital) {n : ℕ} : Sec n →L[ℂ] Sec (n + 1) := ContinuousLinearMap.adjoint (ann f)

/-- `a(v) a(u)`. -/
def two (u v : Orbital) {n : ℕ} : Sec (n + 2) →L[ℂ] Sec n := ann v ∘L ann u

/-- `F` is the field `x ↦ a(x) Ψ`; `F x σ` is `√(n+1) Ψ((x,σ), ·)`. -/
structure IsFld {n : ℕ} (Ψ : Sec (n + 1)) (F : E3 → Fin 2 → Sec n) : Prop where
  memLp : ∀ σ, MemLp (fun x => F x σ) 2 volume
  ann_eq : ∀ f : Orbital, ann f Ψ = ∑ σ, ∫ x, (starRingEnd ℂ ((f x) σ)) • F x σ

open Classical in
/-- The field `a(x,σ) Ψ`, a function of `x` with values in the `n`-electron space. -/
def fld {n : ℕ} (Ψ : Sec (n + 1)) : E3 → Fin 2 → Sec n :=
  if h : ∃ F : E3 → Fin 2 → Sec n, IsFld Ψ F then h.choose else 0

/-- `A` is multiplication by the function `F` of the positions. -/
def IsMul {n : ℕ} (F : Pos n → ℂ) (A : Sec n →L[ℂ] Sec n) : Prop :=
  ∀ (a : Sec n) (s : Spin n), ((A a : L2Spin n) s : Pos n → ℂ) =ᵐ[volume]
    fun x => F x * ((a : L2Spin n) s : Pos n → ℂ) x

open Classical in
/-- Multiplication by a bounded, measurable, symmetric function. -/
def mulOp {n : ℕ} (F : Pos n → ℂ) : Sec n →L[ℂ] Sec n :=
  if h : ∃ A : Sec n →L[ℂ] Sec n, IsMul F A then h.choose else 0

/-- The number of electrons in `U`. -/
def cnt (U : Set E3) {n : ℕ} (x : Pos n) : ℝ := ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i)

/-- The projection onto "no electron in `U`". -/
def out (U : Set E3) : Op := fun _ => mulOp ({x | ∀ i, x i ∉ U}.indicator fun _ => (1 : ℂ))

/-- `M` acts on the electrons in `U` only: it commutes with `a(f)`, `a*(f)` for `f = 0` on `U`. -/
def LocalIn (U : Set E3) (M : Op) : Prop :=
  ∀ (n : ℕ) (f : Orbital), SuppIn Uᶜ f →
    ann f ∘L M (n + 1) = M n ∘L ann f ∧ M (n + 1) ∘L cre f = cre f ∘L M n

/-- `exp (t M)`. -/
def expOp (t : ℝ) (M : Op) : Op := fun n => NormedSpace.exp ((t : ℂ) • M n)

/-! ### Filters -/

/-- `a*(w) a(w)`. -/
def num (w : Orbital) : Op
  | 0 => 0
  | _ + 1 => cre w ∘L ann w

/-- The product of the operators `1 - a*(w) a(w)`: for orthonormal `ws` the projection onto
"none of the modes `ws` is occupied". -/
def empt (ws : List Orbital) : Op := fun n => (ws.map fun w => 1 - num w n).prod

/-- `S = Σ_{i,l} a*(f_i) a*(g_l) Γ a(g_l) a(f_i)`. -/
def filtS (f g : Fin 8 → Orbital) (Γ : Op) : Op
  | 0 => 0
  | 1 => 0
  | n + 2 => ∑ i, ∑ l, ContinuousLinearMap.adjoint (two (f i) (g l)) ∘L Γ n ∘L two (f i) (g l)

/-- `T = b* Γ b` with `b = 8^{-1/2} Σ_i a(g_i) a(f_i)`. -/
def filtT (f g : Fin 8 → Orbital) (Γ : Op) : Op
  | 0 => 0
  | 1 => 0
  | n + 2 => (1 / 8 : ℂ) • (ContinuousLinearMap.adjoint (∑ i, two (f i) (g i)) ∘L Γ n ∘L
      ∑ i, two (f i) (g i))

/-- The window of radius `4ρ` around `p`. -/
def win (ρ : ℝ) (p : E3) : Set E3 := Metric.ball p (4 * ρ)

/-- A test: 16 orthonormal functions `f_i`, `g_i` and an orthonormal basis `h` of `𝒢`. -/
structure Test (ρ : ℝ) where
  f : Fin 8 → Orbital
  g : Fin 8 → Orbital
  m : ℕ
  h : Fin m → Orbital
  orth : Orthonormal ℂ (Sum.elim (Sum.elim f g) h)
  smooth : ∀ i, SmoothIn (win ρ 0) (Sum.elim (Sum.elim f g) h i)

/-- The orbital `x ↦ φ(x - p)`. -/
def shiftOrb (p : E3) (φ : Orbital) : Orbital :=
  Lp.compMeasurePreserving (fun x => x - p) (measurePreserving_sub_right volume p) φ

/-- All modes of a test, moved to `p`. -/
def Test.modes {ρ : ℝ} (T : Test ρ) (p : E3) : List Orbital :=
  (List.ofFn T.f ++ List.ofFn T.g ++ List.ofFn T.h).map (shiftOrb p)

/-- The operator `𝖬 = (log 2) T - log (3/2) S` of a test, moved to `p`. -/
def Test.op {ρ : ℝ} (T : Test ρ) (p : E3) : Op := fun n =>
  ((Real.log 2 : ℝ) : ℂ) •
      filtT (fun i => shiftOrb p (T.f i)) (fun i => shiftOrb p (T.g i)) (empt (T.modes p)) n
    - ((Real.log (3 / 2) : ℝ) : ℂ) •
      filtS (fun i => shiftOrb p (T.f i)) (fun i => shiftOrb p (T.g i)) (empt (T.modes p)) n

/-- `M = Σ_j Σ_α w_{jα} 𝖬_{jα}`. -/
def siteOp {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3) (w : Fin m → Fin k → ℝ) : Op :=
  fun n => ∑ j, ∑ α, (w j α : ℂ) • (T α).op (p j) n

/-- Weights of an average; the missing mass belongs to the trivial test `𝖬 = 0`. -/
def IsWeight {k m : ℕ} (w : Fin m → Fin k → ℝ) : Prop :=
  (∀ j α, 0 ≤ w j α) ∧ ∀ j, ∑ α, w j α ≤ 1

/-- The countable family of tests is dense: it approximates every orthonormal system of 16
functions on the window, with a list of further modes that nearly spans any given finite list. -/
def DenseTests {ρ : ℝ} (T : ℕ → Test ρ) : Prop :=
  ∀ (F G : Fin 8 → Orbital), Orthonormal ℂ (Sum.elim F G) → (∀ i, SuppIn (win ρ 0) (F i)) →
    (∀ i, SuppIn (win ρ 0) (G i)) → ∀ (m : ℕ) (v : Fin m → Orbital),
      (∀ i, SuppIn (win ρ 0) (v i)) → ∀ ε > 0, ∃ α,
        (∀ i, ‖(T α).f i - F i‖ ≤ ε) ∧ (∀ i, ‖(T α).g i - G i‖ ≤ ε) ∧
        ∀ i, ∃ v' ∈ Submodule.span ℂ (Set.range (Sum.elim (Sum.elim (T α).f (T α).g) (T α).h)),
          ‖v i - v'‖ ≤ ε

/-! ### Expectations and Hamiltonians -/

/-- `Σ_s ∫ F |ψ(·,s)|²`. -/
def avg {n : ℕ} (F : Pos n → ℝ) (ψ : Wavefn n) : ℝ := ∑ s, ∫ x, F x * ‖ψ s x‖ ^ 2

/-- An element of `Sec n` as a function (some representative). -/
def wf {n : ℕ} (a : Sec n) : Wavefn n := fun s x => ((a : L2Spin n) s : Pos n → ℂ) x

/-- `Σ_j ∫_{x_j ∈ U} |∇_j Φ|²`. -/
def kinOn (U : Set E3) {n : ℕ} (Φ : H1State n) : ℝ :=
  ∑ s, ∑ j, ∑ a, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x j) * ‖Φ.grad j a s x‖ ^ 2

/-- A Hamiltonian `-½ Σ ∇_i · α(x_i) ∇_i + V + B` on `n` electrons. -/
structure Ham (n : ℕ) where
  α : E3 → ℝ
  V : Pos n → ℝ
  B : Sec n →L[ℂ] Sec n

/-- Its form, conjugate linear in the first argument. -/
def Ham.form {n : ℕ} (h : Ham n) (Φ Ψ : H1State n) : ℂ :=
  (∑ s, ∑ j, ∑ a, ∫ x, ((h.α (x j) / 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x))
    + (∑ s, ∫ x, (h.V x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x))
    + inner ℂ Φ.toL2 (h.B Ψ.toL2)

/-- The energy `⟨Φ, h Φ⟩`. -/
def Ham.en {n : ℕ} (h : Ham n) (Φ : H1State n) : ℝ := (h.form Φ Φ).re

/-- The infimum of the energy over unit vectors. -/
def Ham.inf {n : ℕ} (h : Ham n) : ℝ := sInf {e | ∃ Φ : H1State n, Φ.normSq = 1 ∧ h.en Φ = e}

/-- The hypotheses under which the form is closed and bounded below. -/
structure Ham.Nice {n : ℕ} (h : Ham n) : Prop where
  α_meas : Measurable h.α
  α_ge : ∀ x, 1 / 2 ≤ h.α x
  α_le : ∀ x, h.α x ≤ 1
  split : ∃ w₁ w₂ : Pos n → ℝ, IsFormWeight w₁ ∧ IsFormWeight w₂ ∧ ∀ᵐ x, h.V x = w₁ x - w₂ x
  garding : ∃ C : ℝ, ∀ Φ : H1State n, Φ.kinetic / 8 ≤ h.en Φ + C * Φ.normSq
  sa : IsSelfAdjoint h.B

/-- The Hamiltonian `H + B` of a molecule. -/
def molHam (mol : Molecule) (n : ℕ) (B : Sec n →L[ℂ] Sec n) : Ham n :=
  ⟨fun _ => 1, coulomb mol n, B⟩

/-! ### The class, smearing, geometry -/

/-- Parameters of a class of molecules. -/
structure Cls where
  z : ℕ
  Q : ℝ
  δ : ℝ
  L : ℝ
  Q0 : 0 ≤ Q
  δ0 : 0 < δ
  δ1 : δ ≤ 1
  L1 : 1 ≤ L

/-- `mol` is a molecule of the class for `N` electrons. -/
def Cls.Mem (c : Cls) (N : ℕ) (mol : Molecule) : Prop := InClass c.z c.Q c.δ c.L N mol

/-- The smearing function `ς` of Section 1. -/
structure Smear where
  η : ℝ
  ς : E3 → ℝ
  η0 : 0 < η
  η1 : η ≤ 1
  smooth : ContDiff ℝ ∞ ς
  radial : ∀ x y, ‖x‖ = ‖y‖ → ς x = ς y
  pos : ∀ x, ‖x‖ < η / 2 → 0 < ς x
  zero : ∀ x, η / 2 ≤ ‖x‖ → ς x = 0
  int : ∫ x, ς x = 1

/-- `s = ς * ς`. -/
def Smear.s (σ : Smear) (x : E3) : ℝ := ∫ y, σ.ς y * σ.ς (x - y)

/-- `g = |·|⁻¹ * s`. -/
def Smear.g (σ : Smear) (x : E3) : ℝ := ∫ y, σ.s y * (1 / ‖x - y‖)

/-- `G° = |·|⁻¹ - g`; at `0` the value is `-g 0`, a null set. -/
def Smear.g0 (σ : Smear) (x : E3) : ℝ := 1 / ‖x‖ - σ.g x

/-- `g * s`. -/
def Smear.gg (σ : Smear) (x : E3) : ℝ := ∫ y, σ.s y * σ.g (x - y)

/-- `Σ_m Z_m φ(z - R_m)`. -/
def npot (φ : E3 → ℝ) (mol : Molecule) (z : E3) : ℝ := ∑ m, (mol.charge m : ℝ) * φ (z - mol.pos m)

/-- The kernel `1/|x|`. -/
def cou (x : E3) : ℝ := 1 / ‖x‖

/-- The short part `𝕍° = Σ_{i<j} G°(x_i - x_j)` of the repulsion. -/
def vshort (σ : Smear) {n : ℕ} (x : Pos n) : ℝ := ∑ i, ∑ j with i < j, σ.g0 (x i - x j)

/-- `𝔻`: twice the Coulomb energy of the smeared total charge. -/
def dd (σ : Smear) (mol : Molecule) {n : ℕ} (x : Pos n) : ℝ :=
  (∑ i, ∑ j, σ.g (x i - x j)) - 2 * ∑ i, npot σ.g mol (x i)
    + ∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l)

/-- The open cube of side `s` with corner `q`. -/
def cell (s : ℝ) (q : E3) : Set E3 := {y | ∀ a, q a < y a ∧ y a < q a + s}

/-- All fixed data of Part B: class, window radius, cell, smearing. The window is at `0`. -/
structure Par where
  c : Cls
  ρ : ℝ
  s₀ : ℝ
  q : E3
  σ : Smear
  ρ0 : 0 < ρ
  ρ1 : ρ < 1 / 20
  s1 : 1 ≤ s₀
  ball : Metric.ball 0 (10 * ρ) ⊆ cell s₀ q
  ηρ : σ.η ≤ ρ / 16
  ηδ : σ.η ≤ c.δ / 16

/-- The cell of the window. -/
def Par.K (P : Par) : Set E3 := cell P.s₀ P.q

/-- The radius of the ball `D`, which contains `{dist(·,K) ≤ 2}`. -/
def Par.R (P : Par) : ℝ := 2 * P.s₀ + 3

/-- The ball `D`. -/
def Par.D (P : Par) : Set E3 := Metric.ball 0 P.R

/-- Windows `J_j` with bounded self-adjoint operators `M_j` on the electrons in them. -/
structure Wins (ρ : ℝ) where
  m : ℕ
  p : Fin m → E3
  M : Fin m → Op
  sep : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖
  loc : ∀ j, LocalIn (win ρ (p j)) (M j)
  sa : ∀ j n, IsSelfAdjoint (M j n)
  norm : ∀ j n, ‖M j n‖ ≤ 1

/-- `M = Σ_j M_j`. -/
def Wins.tot {ρ : ℝ} (W : Wins ρ) : Op := fun n => ∑ j, W.M j n

/-- The sum over the windows different from `j`. -/
def Wins.rem {ρ : ℝ} (W : Wins ρ) (j : Fin W.m) : Op := fun n => ∑ i with i ≠ j, W.M i n

/-- Admissible Hamiltonians (6.1). -/
structure Adm (P : Par) where
  mol : Molecule
  charge : ∀ m, mol.charge m ≤ P.c.z
  sepa : ∀ l m, l ≠ m → P.c.δ ≤ ‖mol.pos l - mol.pos m‖
  α : E3 → ℝ
  α_smooth : ContDiff ℝ ∞ α
  α_ge : ∀ x, 1 / 2 ≤ α x
  α_le : ∀ x, α x ≤ 1
  G : E3 → E3 → ℝ
  G_meas : Measurable (Function.uncurry G)
  G_symm : ∀ x y, G x y = G y x
  G_ge : ∀ x y, x ≠ y → P.σ.g (x - y) ≤ G x y
  G_le : ∀ x y, x ≠ y → G x y ≤ cou (x - y)
  γ : ℝ
  γ0 : 0 ≤ γ
  γ1 : γ ≤ 1
  W : Wins P.ρ
  extra : Option E3

/-- The Hamiltonian `Ĥ_n^μ`; `extra = some x` means `μ = s(· - x)`, `none` means `μ = 0`. -/
def Adm.ham {P : Par} (A : Adm P) (n : ℕ) : Ham n where
  α := A.α
  V x := -(∑ i, npot cou A.mol (x i)) + (∑ i, ∑ j with i < j, A.G (x i) (x j))
    + nuclearRepulsion A.mol + A.extra.elim 0 fun e => ∑ i, P.σ.g (x i - e)
  B := (A.γ : ℂ) • A.W.tot n

/-- The Hamiltonian `A_z = Ĥ_n^μ + Σ_i g(z - y_i) - g*(ν - μ)(z)` of (6.2). -/
def Adm.hamAt {P : Par} (A : Adm P) (z : E3) (n : ℕ) : Ham n where
  α := A.α
  V x := (A.ham n).V x + (∑ i, P.σ.g (z - x i)) - npot P.σ.g A.mol z
    + A.extra.elim 0 fun e => P.σ.gg (z - e)
  B := (A.γ : ℂ) • A.W.tot n

/-! ### The situation of Sections 5 to 13 -/

/-- An almost-ground state `ψ` of `H' = H + γM` for a molecule of the class with `n + 2` electrons,
with a finite memory `Fin r`, seen from one window `j` at `0`. `ζ = (H' - E') ψ`. -/
structure Sit (P : Par) where
  n : ℕ
  mol : Molecule
  mem : P.c.Mem (n + 2) mol
  free : ∀ m, 10 * P.ρ ≤ ‖mol.pos m‖
  γ : ℝ
  γ0 : 0 ≤ γ
  γ1 : γ ≤ 1 / 4
  W : Wins P.ρ
  j : Fin W.m
  pj : W.p j = 0
  far : ∀ i, i ≠ j → Disjoint (win P.ρ (W.p i)) P.K
  ξ : ℝ
  ξ0 : 0 ≤ ξ
  ξ1 : ξ ≤ 1
  r : ℕ
  ψ : Fin r → H1State (n + 2)
  ζ : Fin r → H1State (n + 2)
  unit : ∑ a, (ψ a).normSq = 1
  eq : ∀ (a : Fin r) (v : H1State (n + 2)),
    (molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).form v (ψ a)
      - ((molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).inf : ℂ) * inner ℂ v.toL2 (ψ a).toL2
      = inner ℂ v.toL2 (ζ a).toL2
  ζ1 : ∑ a, (ζ a).normSq ≤ ξ ^ 2
  ζ2 : ∑ a, ((molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).en (ζ a)
      - (molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).inf * (ζ a).normSq) ≤ ξ ^ 2

/-- `H'` on `m` electrons. -/
def Sit.ham {P : Par} (S : Sit P) (m : ℕ) : Ham m := molHam S.mol m ((S.γ : ℂ) • S.W.tot m)

/-- `H^♭ = H + γ Σ_{i≠j} M_i` on `m` electrons. -/
def Sit.flat {P : Par} (S : Sit P) (m : ℕ) : Ham m := molHam S.mol m ((S.γ : ℂ) • S.W.rem S.j m)

/-- `E' = inf H'`. -/
def Sit.E {P : Par} (S : Sit P) : ℝ := (S.ham (S.n + 2)).inf

/-- `⟨F⟩_ψ` with the sum over the memory. -/
def Sit.mean {P : Par} (S : Sit P) (F : Pos (S.n + 2) → ℝ) : ℝ := ∑ a, avg F (S.ψ a).ψ

/-- `⟨𝖬_T⟩_ψ` for a test in the window at `0`. -/
def Sit.test {P : Par} (S : Sit P) (T : Test P.ρ) : ℝ :=
  ∑ a, (inner ℂ (S.ψ a).toL2 (T.op 0 (S.n + 2) (S.ψ a).toL2)).re

/-- Points every neighbourhood of which contains a nucleus for almost all `k`. -/
def limNuc (𝒰 : Ultrafilter ℕ) (mol : ℕ → Molecule) : Set E3 :=
  {p | ∀ ε > 0, ∀ᶠ k in 𝒰, ∃ m, ‖(mol k).pos m - p‖ < ε}

/-! ### Motions -/

/-- `m` is a smooth motion of `ℝ³` that moves only points of `U`. -/
structure IsMotion (U : Set E3) (m : E3 → E3) : Prop where
  smooth : ContDiff ℝ ∞ m
  bij : Function.Bijective m
  det : ∀ x, (fderiv ℝ m x).det ≠ 0
  off : ∀ x, x ∉ U → m x = x

/-- `|det Dm(x)|^{1/2}`. -/
def jac (m : E3 → E3) (x : E3) : ℝ := Real.sqrt |(fderiv ℝ m x).det|

open Classical in
/-- The unitary pullback of all electrons by `m`: `a(m x_1, …) Π_i |det Dm(x_i)|^{1/2}`. -/
def moved (m : E3 → E3) {n : ℕ} (a : Sec n) : Sec n :=
  if h : ∃ b : Sec n, ∀ s, ((b : L2Spin n) s : Pos n → ℂ) =ᵐ[volume] fun x =>
      ((∏ i, jac m (x i) : ℝ) : ℂ) * ((a : L2Spin n) s : Pos n → ℂ) (fun i => m (x i))
    then h.choose else 0

/-- The motion `y ↦ y + t w(y) e`. -/
def push (w : E3 → ℝ) (e : E3) (t : ℝ) (y : E3) : E3 := y + (t * w y) • e

/-- The displacement functions of Section 8, for a set `U` and a molecule. -/
structure IsPush (U : Set E3) (mol : Molecule) (w : E3 → ℝ) (e : E3) : Prop where
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  supp : tsupport w ⊆ U
  small : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ 1
  nuc : ∀ m, w (mol.pos m) = 0
  unit : ‖e‖ = 1

/-! ### The pair and its spectators -/

/-- Labels: memory and all spins. -/
abbrev Lab (r n : ℕ) : Type := Fin r × Spin (n + 2)

/-- `z = (x, c, y)` to `(c + x/2, c - x/2, y)`. -/
def toPair {n : ℕ} (z : Pos (n + 2)) : Pos (n + 2) :=
  Fin.cons (z 1 + (1 / 2 : ℝ) • z 0) (Fin.cons (z 1 - (1 / 2 : ℝ) • z 0) fun a => z a.succ.succ)

/-- The spectators of `z`. -/
def spec {n : ℕ} (z : Pos (n + 2)) : Pos n := fun a => z a.succ.succ

/-- The pair amplitude `u(x,c,y) = √(N(N-1)) ψ(c + x/2, c - x/2, y)`. -/
def Sit.amp {P : Par} (S : Sit P) : Lab S.r S.n → Pos (S.n + 2) → ℂ := fun l z =>
  (Real.sqrt (((S.n : ℝ) + 2) * ((S.n : ℝ) + 1)) : ℂ) * (S.ψ l.1).ψ l.2 (toPair z)

/-- `Σ_l ∫_A |u_l|²`. -/
def mass {r n : ℕ} (u : Lab r n → Pos (n + 2) → ℂ) (A : Set (Pos (n + 2))) : ℝ :=
  ∑ l, ∫ z in A, ‖u l z‖ ^ 2

/-- `x₁, x₂ ∈ J`. -/
def pairJ (ρ : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {z | ‖z 1 + (1 / 2 : ℝ) • z 0‖ < 4 * ρ ∧ ‖z 1 - (1 / 2 : ℝ) • z 0‖ < 4 * ρ}

/-- The event `ℰ`: the pair is isolated at distance between `d/2` and `d`. -/
def isolated (ρ d : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {z | ‖z 1‖ < ρ ∧ d / 2 < ‖z 0‖ ∧ ‖z 0‖ < d ∧ ∀ a, 6 * ρ ≤ ‖spec z a‖}

/-- `χ₀`: 0 for `|c| ≤ ρ`, 1 for `|c| ≥ 2ρ`. -/
def chi0 (ρ : ℝ) (c : E3) : ℝ := Real.smoothTransition ((‖c‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2))

/-- `χ`: 1 for `|y| ≤ 5ρ`, 0 for `|y| ≥ 6ρ`. -/
def chi (ρ : ℝ) (y : E3) : ℝ := Real.smoothTransition ((36 * ρ ^ 2 - ‖y‖ ^ 2) / (11 * ρ ^ 2))

/-- The function `ℓ` of (11.4). -/
def ell (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ := 1 - chi0 ρ (z 1) - ∑ a, chi ρ (spec z a)

/-- `𝗇 = 1 + #{a : |y_a| < R}`. -/
def nn (R : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ := 1 + cnt (Metric.ball 0 R) (spec z)

/-- `∂F/∂z_{j,a}`. -/
def pd {m : ℕ} (F : Pos m → ℝ) (j : Fin m) (a : Fin 3) (z : Pos m) : ℝ :=
  fderiv ℝ F z (Pi.single j (EuclideanSpace.single a 1))

/-- The weights of the kinetic energy: 1 for `x`, ¼ for `c`, ½ for a spectator. -/
def wt {n : ℕ} (j : Fin (n + 2)) : ℝ :=
  Fin.cases 1 (fun j => Fin.cases (1 / 4) (fun _ => 1 / 2) j) j

/-- `|∇F|²` with these weights. -/
def gradSq {n : ℕ} (F : Pos (n + 2) → ℝ) (z : Pos (n + 2)) : ℝ :=
  ∑ j, wt j * ∑ a, pd F j a z ^ 2

/-- A permutation of the spectators as a map of all `n + 2` indices. -/
def liftP {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n + 2) → Fin (n + 2) :=
  Fin.cons 0 (Fin.cons 1 fun i => (π i).succ.succ)

/-- Antisymmetry in the spectators, almost everywhere. -/
def TailAnti {r n : ℕ} (u : Lab r n → Pos (n + 2) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (a : Fin r) (s : Spin (n + 2)),
    ∀ᵐ z, u (a, s ∘ liftP π) (z ∘ liftP π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * u (a, s) z

/-- `L²` functions of `(x, c, y)` with labels. -/
abbrev ZL (r n : ℕ) : Type := PiLp 2 fun _ : Lab r n => Lp ℂ 2 (volume : Measure (Pos (n + 2)))

/-- `H¹(ℝ^{3m})`, not antisymmetric. -/
structure H1Fun (m : ℕ) where
  u : Pos m → ℂ
  d : Fin m → Fin 3 → Pos m → ℂ
  u_memLp : MemLp u 2 volume
  d_memLp : ∀ j a, MemLp (d j a) 2 volume
  weak : ∀ j a, HasWeakPartial u (d j a) j a

/-- `H²(ℝ^{3m})`: all second derivatives, mixed ones included. -/
structure H2Fun (m : ℕ) extends H1Fun m where
  dd : Fin m → Fin 3 → Fin m → Fin 3 → Pos m → ℂ
  dd_memLp : ∀ j a k b, MemLp (dd j a k b) 2 volume
  weak2 : ∀ j a k b, HasWeakPartial (d j a) (dd j a k b) k b

/-- Functions of `(x, c, y)` with weak derivatives in `c` and `y` only; `g 0` is the derivative in
`c`, `g a.succ` that in `y_a`. -/
structure ZState (r n : ℕ) where
  w : Lab r n → Pos (n + 2) → ℂ
  g : Fin (n + 1) → Fin 3 → Lab r n → Pos (n + 2) → ℂ
  w_memLp : ∀ l, MemLp (w l) 2 volume
  g_memLp : ∀ j a l, MemLp (g j a l) 2 volume
  weak : ∀ j a l, HasWeakPartial (w l) (g j a l) j.succ a
  anti : TailAnti w

/-- `w` as an element of the Hilbert space. -/
def ZState.toZL {r n : ℕ} (w : ZState r n) : ZL r n :=
  WithLp.toLp 2 fun l => (w.w_memLp l).toLp (w.w l)

/-- The kinetic part `¼|∇_c w|² + ½ Σ_a |∇_{y_a} w|²`, integrated. -/
def ZState.kin {r n : ℕ} (w : ZState r n) : ℝ :=
  ∑ l, ∑ a, ((1 / 4) * (∫ z, ‖w.g 0 a l z‖ ^ 2)
    + ∑ j : Fin n, (1 / 2) * ∫ z, ‖w.g j.succ a l z‖ ^ 2)

/-- The form `∫ dx 𝓠_{x}(w(x,·))` with potential `V` and remote operators `𝔇`. -/
def ZState.q {r n : ℕ} (𝔇 : ZL r n →L[ℂ] ZL r n) (V : Pos (n + 2) → ℝ) (w : ZState r n) : ℝ :=
  w.kin + (∑ l, ∫ z, V z * ‖w.w l z‖ ^ 2) + (inner ℂ w.toZL (𝔇 w.toZL)).re

/-- `‖∇_c w‖² + 𝕋_D[w] + ‖𝗇 w‖²`, the lower bound in (7.3); `D` is the ball of radius `R`. -/
def ZState.nrm {r n : ℕ} (R : ℝ) (w : ZState r n) : ℝ :=
  ∑ l, ((∑ a, ((∫ z, ‖w.g 0 a l z‖ ^ 2) + ∑ j : Fin n,
      ∫ z, (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z j)
        * ‖w.g j.succ a l z‖ ^ 2))
    + ∫ z, nn R z ^ 2 * ‖w.w l z‖ ^ 2)

/-- The potential `W(x; c, y)` of (7.2). -/
def wpot (mol : Molecule) {n : ℕ} (x c : E3) (y : Pos n) : ℝ :=
  (∑ a, (cou (c + (1 / 2 : ℝ) • x - y a) + cou (c - (1 / 2 : ℝ) • x - y a)))
    - npot cou mol (c + (1 / 2 : ℝ) • x) - npot cou mol (c - (1 / 2 : ℝ) • x)

/-- The potential of `𝓑(x)`: `W(x;c,y) + (Coulomb energy of y) - E`. -/
def zpot (mol : Molecule) (E : ℝ) {n : ℕ} (x c : E3) (y : Pos n) : ℝ :=
  wpot mol x c y + coulomb mol n y - E

/-- Two configurations agree in `x`, `c` and in the spectators inside `B(0,6ρ)`. -/
def NearEq (ρ : ℝ) {n : ℕ} (z z' : Pos (n + 2)) : Prop :=
  z 0 = z' 0 ∧ z 1 = z' 1 ∧
    ∀ a, ‖spec z a‖ < 6 * ρ ∨ ‖spec z' a‖ < 6 * ρ → spec z a = spec z' a

/-- `F` depends on `x`, `c` and the spectators in `B(0,6ρ)` only, symmetrically. -/
def Blind (ρ : ℝ) {n : ℕ} {β : Type} (F : Pos (n + 2) → β) : Prop :=
  (∀ (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)), F (z ∘ liftP π) = F z) ∧
    ∀ z z', NearEq ρ z z' → F z = F z'

/-- `f` is smooth and bounded together with its derivatives of order at most three. -/
def SmoothBdd {m : ℕ} {β : Type} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : Pos m → β) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ 3, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C

/-- A vector field that moves only `x`, `c` and spectators in `B(0,6ρ)`.  The spectators move by a
fixed one-electron field `v` times a scalar `F` (`prod`); this is what makes `Remote.comm_drift`
provable by motions of single electrons, and `carX` times a cut-off has this form. -/
structure NearField (ρ : ℝ) {n : ℕ} (X : Pos (n + 2) → Pos (n + 2)) : Prop where
  smooth : SmoothBdd X
  near : ∀ z z', NearEq ρ z z' → X z = X z'
  equiv : ∀ (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)), X (z ∘ liftP π) = X z ∘ liftP π
  far : ∀ z a, 6 * ρ ≤ ‖spec z a‖ → spec (X z) a = 0
  prod : ∃ (F : Pos (n + 2) → ℝ) (v : E3 → E3), SmoothBdd F ∧ Blind ρ F ∧ ContDiff ℝ ∞ v ∧
    (∀ y, 6 * ρ ≤ ‖y‖ → v y = 0) ∧ ∀ z a, spec (X z) a = F z • v (spec z a)

/-- The divergence of a vector field. -/
def dvg {m : ℕ} (X : Pos m → Pos m) (z : Pos m) : ℝ :=
  ∑ j, ∑ a, (fderiv ℝ X z (Pi.single j (EuclideanSpace.single a 1)) j) a

/-- `X · ∇ w`. -/
def drift {m : ℕ} (X : Pos m → Pos m) (w : H1Fun m) (z : Pos m) : ℂ :=
  ∑ j, ∑ a, ((X z j a : ℝ) : ℂ) * w.d j a z

/-- `(x, c, y) ↦ (x, m₀ c, m y_1, …, m y_n)`. -/
def zmove {n : ℕ} (m₀ m : E3 → E3) (z : Pos (n + 2)) : Pos (n + 2) :=
  Fin.cons (z 0) (Fin.cons (m₀ (z 1)) fun a => m (spec z a))

/-- `𝔇` acts on the spectators far from the window only: it commutes with everything that concerns
`x`, `c` and the spectators in `B(0,6ρ)`. -/
structure Remote (ρ : ℝ) {r n : ℕ} (𝔇 : ZL r n →L[ℂ] ZL r n) : Prop where
  sa : IsSelfAdjoint 𝔇
  /-- `𝔇` commutes with multiplication by functions that do not see the remote electrons. -/
  comm_mul : ∀ F : Pos (n + 2) → ℂ, Measurable F → (∃ C : ℝ, ∀ z, ‖F z‖ ≤ C) → Blind ρ F →
    ∀ a b : ZL r n, TailAnti (fun l => (a l : Pos (n + 2) → ℂ)) →
      (∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => F z * a l z) →
        ∀ l, (𝔇 b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => F z * 𝔇 a l z
  /-- `𝔇` commutes with integral operators in `x`. -/
  comm_x : ∀ θ θ' : E3 → ℂ, MemLp θ 2 volume → MemLp θ' 2 volume →
    ∀ a b : ZL r n, TailAnti (fun l => (a l : Pos (n + 2) → ℂ)) →
      (∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume]
        fun z => θ (z 0) * ∫ x', θ' x' * a l (Function.update z 0 x')) →
        ∀ l, (𝔇 b l : Pos (n + 2) → ℂ) =ᵐ[volume]
          fun z => θ (z 0) * ∫ x', θ' x' * 𝔇 a l (Function.update z 0 x')
  /-- `𝔇` commutes with motions of `c` and of the spectators in `B(0,6ρ)`. -/
  comm_move : ∀ m₀ m : E3 → E3, IsMotion Set.univ m₀ → IsMotion (Metric.ball 0 (6 * ρ)) m →
    ∀ a b : ZL r n, TailAnti (fun l => (a l : Pos (n + 2) → ℂ)) →
      (∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => a l (zmove m₀ m z)) →
        ∀ l, (𝔇 b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => 𝔇 a l (zmove m₀ m z)
  /-- `𝔇` commutes with the skew operator `2X·∇ + div X`. -/
  comm_drift : ∀ X : Pos (n + 2) → Pos (n + 2), NearField ρ X →
    ∀ w : Lab r n → H1Fun (n + 2), TailAnti (fun l => (w l).u) → ∀ a b : ZL r n,
      (∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (w l).u) →
      (∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume]
        fun z => 2 * drift X (w l) z + (dvg X z : ℂ) * (w l).u z) → (inner ℂ (𝔇 a) b).re = 0

/-- `u l` is a function of `z` for `l : Lab`; the pair system collects everything that Sections 9,
11 and 13 use about the pair amplitude `u`: the equation (11.1), the bounds (11.2), the
positivity (7.3), and that the remote operators `𝔇 = γ Σ_{i≠j} M_i` do not see the window. -/
structure PairSys (ρ R C₁ K₀ ε : ℝ) {r n : ℕ} (u : Lab r n → Pos (n + 2) → ℂ) where
  mol : Molecule
  E : ℝ
  free : ∀ m, 10 * ρ ≤ ‖mol.pos m‖
  h2 : Lab r n → H2Fun (n + 2)
  h2u : ∀ l, (h2 l).u = u l
  anti : TailAnti u
  𝔇 : ZL r n →L[ℂ] ZL r n
  remote : Remote ρ 𝔇
  f : Lab r n → Pos (n + 2) → ℂ
  f_memLp : ∀ l, MemLp (f l) 2 volume
  /-- The equation (11.1) for `x₁, x₂ ∈ J`; `a` is `u` as an element of the Hilbert space. -/
  eq : ∀ a : ZL r n, (∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] u l) → ∀ l, ∀ᵐ z, z ∈ pairJ ρ n →
    -(∑ i, (h2 l).dd 0 i 0 i z) - (1 / 4 : ℂ) * (∑ i, (h2 l).dd 1 i 1 i z)
      - (1 / 2 : ℂ) * (∑ j : Fin n, ∑ i, (h2 l).dd j.succ.succ i j.succ.succ i z)
      + ((cou (z 0) + zpot mol E (z 0) (z 1) (spec z) : ℝ) : ℂ) * u l z + 𝔇 a l z = f l z
  mass_u : mass u (pairJ ρ n) ≤ K₀
  mass_f : mass f (pairJ ρ n) ≤ ε ^ 2
  /-- (7.3), for a form in which the parameter `x` may be any measurable function `T x`. -/
  pos : ∀ T : E3 → E3, Measurable T → ∀ w : ZState r n,
    (∀ l z, w.w l z ≠ 0 → ‖T (z 0)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ) →
      w.nrm R ≤ K₀ * w.q 𝔇 fun z => zpot mol E (T (z 0)) (z 1) (spec z) + C₁

/-- The form `∫ dx 𝓠_{T x}` of a pair system. -/
def PairSys.q {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}
    (A : PairSys ρ R C₁ K₀ ε u) (T : E3 → E3) (w : ZState r n) : ℝ :=
  w.q A.𝔇 fun z => zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁

/-- The left side of (11.1) for a family `W ∈ H²`; `a` is `W` as an element of
the Hilbert space. -/
def PairSys.op {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}
    (A : PairSys ρ R C₁ K₀ ε u) (W : Lab r n → H2Fun (n + 2)) (a : ZL r n) (l : Lab r n)
    (z : Pos (n + 2)) : ℂ :=
  -(∑ i, (W l).dd 0 i 0 i z) - (1 / 4 : ℂ) * (∑ i, (W l).dd 1 i 1 i z)
    - (1 / 2 : ℂ) * (∑ j : Fin n, ∑ i, (W l).dd j.succ.succ i j.succ.succ i z)
    + ((cou (z 0) + zpot A.mol A.E (z 0) (z 1) (spec z) : ℝ) : ℂ) * (W l).u z + A.𝔇 a l z

/-- `q = |x| / ℓ`. -/
def qq (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ := ‖z 0‖ / ell ρ z

/-- The Carleman weight `φ = -log q + q`. -/
def phi (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ := -Real.log (qq ρ z) + qq ρ z

/-! ### Limits of pair amplitudes -/

/-- `F` is a polynomial of degree less than `d` on `ℝ³`. -/
def IsPoly (d : ℕ) (F : E3 → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin 3) ℂ, p.totalDegree < d ∧ ∀ x, F x = p.eval fun i => (x i : ℂ)

/-- `|x| < h`, `|c| < 2.6ρ` and no spectator in `J`. -/
def quiet (ρ h : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {z | ‖z 0‖ < h ∧ ‖z 1‖ < 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖}

/-- On `quiet ρ h n` the amplitude is, up to `κ` in `L²`, a polynomial in `x` of degree `< 2m`. -/
def PolyApprox (ρ : ℝ) {r n : ℕ} (u : Lab r n → Pos (n + 2) → ℂ) (m : ℕ) (h κ : ℝ) : Prop :=
  ∃ p : Lab r n → Pos (n + 2) → ℂ, (∀ l, Measurable (p l)) ∧
    (∀ l z, IsPoly (2 * m) fun x => p l (Function.update z 0 x)) ∧
    (∀ l, MemLp (p l) 2 (volume.restrict (quiet ρ h n))) ∧
    mass (fun l z => u l z - p l z) (quiet ρ h n) ≤ κ ^ 2

/-- The limit amplitude `û`, as a map `(f, g) ↦ û(f, g)`, with the properties used in Section 12. -/
structure LimAmp (ρ C r₂ c₃ : ℝ) (𝒦 : Type) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] where
  U : Orbital →L⋆[ℂ] Orbital →L⋆[ℂ] 𝒦
  bound : ∀ f g, ‖U f g‖ ≤ C * ‖f‖ * ‖g‖
  anti : ∀ f g, U f g = -U g f
  /-- (12.1): no filter works in the limit. -/
  nofilter : ∀ f g : Fin 8 → Orbital, Orthonormal ℂ (Sum.elim f g) →
    (∀ i, SuppIn (win ρ 0) (f i)) → (∀ i, SuppIn (win ρ 0) (g i)) →
      Real.log 2 / 8 * ‖∑ i, U (f i) (g i)‖ ^ 2
        ≤ Real.log (3 / 2) * ∑ i, ∑ l, ‖U (f i) (g l)‖ ^ 2
  /-- (12.2a). -/
  both : ∀ (z e : E3) (f g : Orbital), ‖z‖ ≤ 3 * ρ → ‖e‖ = 1 → SuppIn (Metric.ball z (ρ / 4)) f →
    SuppIn (Metric.ball z (ρ / 4)) g → ∃ Φ : ℂ → 𝒦, DifferentiableOn ℂ Φ (Metric.ball 0 r₂) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r₂, ‖Φ t‖ ≤ C * ‖f‖ * ‖g‖) ∧
      ∀ t : ℝ, |t| < r₂ → Φ t = U (shiftOrb (t • e) f) (shiftOrb (t • e) g)
  /-- (12.2b). -/
  one : ∀ (z e : E3) (σ : ℝ) (f g : Orbital), ‖z‖ ≤ 3 * ρ → ‖e‖ = 1 → 0 < σ → σ ≤ ρ →
    SuppIn (Metric.ball z (σ / 4)) f → SuppIn (win ρ 0 \ Metric.ball z σ) g →
      ∃ Φ : ℂ → 𝒦, DifferentiableOn ℂ Φ (Metric.ball 0 (c₃ * σ ^ 2)) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) (c₃ * σ ^ 2), ‖Φ t‖ ≤ C * ‖f‖ * ‖g‖) ∧
        ∀ t : ℝ, |t| < c₃ * σ ^ 2 → Φ t = U (shiftOrb (t • e) f) g

end Results.Wall
