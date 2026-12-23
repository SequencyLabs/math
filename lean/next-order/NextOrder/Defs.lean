module

public import NextOrder.Statement
public import Kinetic.TwoSided
public import Kinetic.Core.Patch
public import Kinetic.Upper.Facts

/-!
# Shared definitions of the proof

Everything here is auxiliary: no result of the paper mentions these definitions.  The definitions of
`NextOrder/Statement.lean` (`flow`, `liouvilleOn`, `liouville`, `closedPts`, `period`, `frequency`,
`action`, `orbitMean`, `signExp`, `phase`, `functionalJ`, `mh`, `bern2`, ...) are used and not
repeated.  The dictionary to the names in the plans is `notes/plan/INTERFACE.md`.

## Conventions

* `h > 0` is the Planck constant, `D = -i∇`.  `F(x)` is `opX F`, `G(hD)` is `opP h G`.  Mathlib's
  Fourier variable is `ζ`, and `p = 2πhζ`; this factor `2π` occurs in `opP` and `ptS` only.
* `prop A s = e^{isA}`.  So `Ug h m U t = e^{itH/h}` with `H = ham h m U = m(hD) - U(x)`, and the
  propagator of the paper `e^{-itH/h}` is `Ug h m U (-t)`.
* On the line the Fourier transform is the paper's `hatR f t = ∫ f(ε) e^{-itε} dε`.
* The scalar product is linear in the second argument.
* The namespace `NextOrder.Loc` (folder `Locality`) has its own copies of the definitions of
  Section 9; they are equal by `rfl`, see `Locality/Link.lean`.
* `NextOrder.shift` (statement file, on `OneBody d 1`) hides `Kinetic.shift` (on `L2 d`), so the
  latter is always written with its full name.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv Matrix

namespace NextOrder

variable {d : ℕ}

/-! ## 1. General -/

/-- `L²(ℝ^d; ℂ)`. -/
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Pos d))

/-- The unit sphere of `ℝ^d`. -/
abbrev Sph (d : ℕ) := Metric.sphere (0 : Pos d) 1

/-- The surface measure `dζ` of the unit sphere. -/
abbrev sphMeas (d : ℕ) : Measure (Sph d) := (volume : Measure (Pos d)).toSphere

/-- The unit vector `e_j`. -/
abbrev eb (j : Fin d) : Pos d := EuclideanSpace.single j 1

/-- `∂_j F(x)`. -/
def pd (j : Fin d) (F : Pos d → ℝ) (x : Pos d) : ℝ := fderiv ℝ F x (eb j)

/-- `ΔU(x)`. -/
def lapl (U : Pos d → ℝ) (x : Pos d) : ℝ := ∑ j, pd j (pd j U) x

open Classical in
/-- The Schwartz function with the values `f`; the value is `0` if `f` is not a Schwartz function.
Used for packets and Gaussians, which are given by formulas. -/
def asSchwartz (f : Pos d → ℂ) : 𝓢(Pos d, ℂ) :=
  if h : ∃ g : 𝓢(Pos d, ℂ), (g : Pos d → ℂ) = f then h.choose else 0

theorem asSchwartz_coe {f : Pos d → ℂ} (h : ∃ g : 𝓢(Pos d, ℂ), (g : Pos d → ℂ) = f) :
    (asSchwartz f : Pos d → ℂ) = f := by
  rw [asSchwartz, dite_eq_left h]; exact h.choose_spec

/-! ## 2. Operators on `L²(ℝ^d)` -/

/-- `e^{isA}` for a bounded operator `A`. -/
def prop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (s : ℝ) :
    E →L[ℂ] E := evol A (-(s / (2 * Real.pi)))

/-- Multiplication by the real function `F(x)`. -/
def opX (F : Pos d → ℝ) : L2 d →L[ℂ] L2 d := mulFn fun x => (F x : ℂ)

/-- `G(hD)`. -/
def opP (h : ℝ) (G : Pos d → ℝ) : L2 d →L[ℂ] L2 d :=
  fourierMul fun ζ => (G ((2 * Real.pi * h) • ζ) : ℂ)

/-- The bounded Hamiltonian `H = m(hD) - U(x)`. -/
def ham (h : ℝ) (m U : Pos d → ℝ) : L2 d →L[ℂ] L2 d := opP h m - opX U

/-- `H/h`. -/
def hamh (h : ℝ) (m U : Pos d → ℝ) : L2 d →L[ℂ] L2 d := ((h⁻¹ : ℝ) : ℂ) • ham h m U

/-- `e^{itH/h}`. -/
def Ug (h : ℝ) (m U : Pos d → ℝ) (t : ℝ) : L2 d →L[ℂ] L2 d := prop (hamh h m U) t

/-- The continuous functional calculus `f(A)`.  It is stated for a general Hilbert space, because
Lean does not find the instance on `L2 d` directly. -/
def fcal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : ℝ → ℝ) (A : E →L[ℂ] E) : E →L[ℂ] E := cfc f A

/-! ## 3. Point vectors and densities -/

/-- The symbol `ζ ↦ f(2πhζ)` (and `0` for `h = 0`). -/
def ptS (h : ℝ) (f : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  if hh : h ≠ 0 then SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi * h) (by positivity)) :
      Pos d ≃L[ℝ] Pos d) f else 0

/-- The vector `f(hD) δ_x`: its Fourier transform is `ζ ↦ e^{-2πi x·ζ} f(2πhζ)`. -/
def pt (h : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) : L2 d := Kinetic.shift x (checkLp (ptS h f))

/-- The Schwartz function `p ↦ p_j f(p)`. -/
def mulp (j : Fin d) (f : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p : Pos d => ((p j : ℝ) : ℂ)) f

/-- The density `⟨e_x, f(H/h) e_x⟩`, `e_x = χ(hD)δ_x`, of the operator `χ(hD) f(H/h) χ(hD)`.  The
argument of `f` is the energy divided by `h`. -/
def dens (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (f : ℝ → ℝ) (x : Pos d) : ℝ :=
  (⟪pt h x χ, fcal f (hamh h m U) (pt h x χ)⟫_ℂ).re

/-! ## 4. Classes of symbols and potentials, cut-offs -/

/-- A bounded set of `C_b^∞` at the scale `a`: `a^n ‖D^n f‖ ≤ B_n` for all `n`. -/
structure CbB (a : ℝ) (B : ℕ → ℝ) (f : Pos d → ℝ) : Prop where
  /-- `f ∈ C^∞`. -/
  smooth : ContDiff ℝ ∞ f
  /-- The bounds. -/
  bound : ∀ n x, a ^ n * ‖iteratedFDeriv ℝ n f x‖ ≤ B n

/-- Symbols `m(p)`: `|p|²` in the ball of radius `K`, at least `K²` outside. -/
structure IsSymbol (B : ℕ → ℝ) (K : ℝ) (m : Pos d → ℝ) : Prop where
  /-- `m` is in the bounded set `B`. -/
  cb : CbB 1 B m
  /-- `m = |p|²` for `|p| ≤ K`. -/
  eq_sq : ∀ p, ‖p‖ ≤ K → m p = ‖p‖ ^ 2
  /-- `m ≥ K²` for `|p| ≥ K`. -/
  ge : ∀ p, K ≤ ‖p‖ → K ^ 2 ≤ m p

/-- Potentials: a bounded set of `C_b^∞` with `v₀ ≤ U ≤ K² - 1`. -/
structure IsPot (B : ℕ → ℝ) (K v₀ : ℝ) (U : Pos d → ℝ) : Prop where
  /-- `U` is in the bounded set `B`. -/
  cb : CbB 1 B U
  /-- Lower bound. -/
  lower : ∀ x, v₀ ≤ U x
  /-- Upper bound. -/
  upper : ∀ x, U x ≤ K ^ 2 - 1

/-- Cut-off functions `χ(p)`: real, `1` in the ball of radius `K`. -/
structure IsCut (K : ℝ) (χ : 𝓢(Pos d, ℂ)) : Prop where
  /-- `χ` is real. -/
  real : ∀ p, conj (χ p) = χ p
  /-- `χ = 1` for `|p| ≤ K`. -/
  one : ∀ p, ‖p‖ ≤ K → χ p = 1

/-- The pair `(m,χ)` of cut-offs in momentum for potentials `W ≤ B`.  `χ` goes from `1` to `0` outside
the ball where `m = |p|²`; there `|p|² - m` absorbs `(1-χ)²`. -/
structure Cut (d : ℕ) (B : ℝ) where
  /-- The cut-off kinetic energy. -/
  m : Pos d → ℝ
  /-- The cut-off function. -/
  χ : Pos d → ℝ
  /-- The radius. -/
  K : ℝ
  /-- The constant of `absorb`. -/
  c₀ : ℝ
  c₀_pos : 0 < c₀
  K_pos : 0 < K
  gap : B + 4 ≤ K ^ 2
  m_smooth : ContDiff ℝ ∞ m
  m_bounded : ∀ n : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ n m p‖ ≤ C
  m_eq : ∀ p, ‖p‖ ≤ K → m p = ‖p‖ ^ 2
  m_ge : ∀ p, K ≤ ‖p‖ → K ^ 2 ≤ m p
  χ_smooth : ContDiff ℝ ∞ χ
  χ_compact : HasCompactSupport χ
  χ_mem : ∀ p, χ p ∈ Icc (0 : ℝ) 1
  χ_eq : ∀ p, ‖p‖ ≤ K → χ p = 1
  absorb : ∀ p, m p + c₀ * (1 - χ p) ^ 2 ≤ ‖p‖ ^ 2

/-- `χ` as a complex Schwartz function. -/
def Cut.χS {B : ℝ} (C : Cut d B) : 𝓢(Pos d, ℂ) := toTest C.χ

/-- Pairs of potentials for the density theorem: `v₀ ≤ W ≤ B`, and `W`, `V` have bounded derivatives
of every order.  The Hamiltonian is `m(hD) - W - hV`. -/
structure Pots (W V : Pos d → ℝ) (v₀ B : ℝ) : Prop where
  W_smooth : ContDiff ℝ ∞ W
  W_bdd : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n W x‖ ≤ C
  V_smooth : ContDiff ℝ ∞ V
  V_bdd : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n V x‖ ≤ C
  v₀_pos : 0 < v₀
  lower : ∀ x, v₀ ≤ W x
  upper : ∀ x, W x ≤ B

/-! ## 5. Centres, weighted classes, packets -/

/-- A centre in phase space: position `q`, momentum `ξ`, and their scales `a`, `b`.  The Planck
constant is `ab`. -/
structure Cen (d : ℕ) where
  /-- Position. -/
  q : Pos d
  /-- Momentum. -/
  ξ : Pos d
  /-- Scale in position. -/
  a : ℝ
  /-- Scale in momentum. -/
  b : ℝ

/-- The centred operators on Schwartz functions: `(x_j - q_j)/a` for `inl j`, and
`(hD_j - ξ_j)/b = -ia∂_j - ξ_j/b` for `inr j`. -/
def Cen.op (c : Cen d) : Fin d ⊕ Fin d → 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)
  | .inl j => SchwartzMap.smulLeftCLM ℂ fun x : Pos d => (((x j - c.q j) / c.a : ℝ) : ℂ)
  | .inr j => (-(I * c.a)) • LineDeriv.lineDerivOpCLM ℂ 𝓢(Pos d, ℂ) (eb j)
      - ((c.ξ j / c.b : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _

/-- `v = A_i u` in the weak sense, `A_i = c.op i`. -/
def Cen.Rel (c : Cen d) (i : Fin d ⊕ Fin d) (u v : L2 d) : Prop :=
  ∀ φ : 𝓢(Pos d, ℂ), ⟪(c.op i φ).toLp 2, u⟫_ℂ = ⟪φ.toLp 2, v⟫_ℂ

/-- Products of the operators `c.op i`. -/
def Cen.word (c : Cen d) : List (Fin d ⊕ Fin d) → 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | i :: l => (c.op i).comp (c.word l)

/-- The ball `‖u‖_(k) ≤ C`: every product of at most `k` operators `c.op i`, applied to `u` in the
weak sense, has norm at most `C`. -/
def Cen.InW (c : Cen d) (k : ℕ) (C : ℝ) (u : L2 d) : Prop :=
  ∀ l : List (Fin d ⊕ Fin d), l.length ≤ k → ∀ φ : 𝓢(Pos d, ℂ),
    ‖⟪(c.word l φ).toLp 2, u⟫_ℂ‖ ≤ C * ‖φ.toLp 2 (volume : Measure (Pos d))‖

/-- The dual centre: the Fourier transform maps the balls of `c` onto the balls of `c.dual`. -/
def Cen.dual (c : Cen d) : Cen d where
  q := (2 * Real.pi * (c.a * c.b))⁻¹ • c.ξ
  ξ := -(c.a⁻¹ • c.q)
  a := (2 * Real.pi * c.a)⁻¹
  b := 1

/-- The centre `z = (q,ξ)` with both scales `√h`. -/
def cen (h : ℝ) (z : Phase d) : Cen d := ⟨z.1, z.2, √h, √h⟩

/-- The packet `a^{-d/2} e^{iξ·(x-q)/(ab)} v((x-q)/a)`, a function. -/
def pktFn (c : Cen d) (v : Pos d → ℂ) (x : Pos d) : ℂ :=
  ((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) * cexp (I * ((⟪c.ξ, x - c.q⟫_ℝ / (c.a * c.b) : ℝ) : ℂ)) *
    v (c.a⁻¹ • (x - c.q))

/-- The packet as a Schwartz function. -/
def pkt (c : Cen d) (v : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) := asSchwartz (pktFn c v)

/-- The packet `U_z v = h^{-d/4} e^{iξ·(x-q)/h} v((x-q)/√h)`, `z = (q,ξ)`, in `L²`. -/
def pk (h : ℝ) (z : Phase d) (v : 𝓢(Pos d, ℂ)) : L2 d := (pkt (cen h z) v).toLp 2

/-- The vector `f(hD) U_z v`. -/
def pkf (h : ℝ) (z : Phase d) (f v : 𝓢(Pos d, ℂ)) : L2 d :=
  fourierMul (fun ζ => f ((2 * Real.pi * h) • ζ)) (pk h z v)

/-! ## 6. Linear symplectic maps, Gaussians -/

/-- The symplectic form `ω((y,η),(y',η')) = y·η' - η·y'`.  `pair (dH W z) v = ω(X,v)` for the field
`X = hamField W z`. -/
def omega (u v : Phase d) : ℝ := ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ

/-- `M` is symplectic. -/
def IsSympl (M : Phase d →L[ℝ] Phase d) : Prop := ∀ u v, omega (M u) (M v) = omega u v

/-- Complex `d × d` matrices. -/
abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- A real vector as a complex one. -/
def cv (y : Pos d) : Fin d → ℂ := fun j => (y j : ℂ)

/-- `A + iB` for `M = (A B; C D)`. -/
def cornerP (M : Phase d →L[ℝ] Phase d) : CMat d :=
  Matrix.of fun j k => ((M (eb k, 0)).1 j : ℂ) + I * ((M (0, eb k)).1 j : ℂ)

/-- `C + iD` for `M = (A B; C D)`. -/
def cornerR (M : Phase d →L[ℝ] Phase d) : CMat d :=
  Matrix.of fun j k => ((M (eb k, 0)).2 j : ℂ) + I * ((M (0, eb k)).2 j : ℂ)

theorem gaussDet_eq (M : Phase d →L[ℝ] Phase d) : gaussDet M = (cornerP M).det := rfl

/-- The imaginary part of a matrix. -/
def imPart (P : CMat d) : CMat d := P.map fun z => ((z.im : ℝ) : ℂ)

/-- Lagrangian pairs: `PᵀR = RᵀP` and `PᴴR - RᴴP = 2i`. -/
structure IsLagr (P R : CMat d) : Prop where
  /-- `PᵀR` is symmetric. -/
  symm : Pᵀ * R = Rᵀ * P
  /-- Positivity. -/
  pos : Pᴴ * R - Rᴴ * P = (2 * I) • (1 : CMat d)

/-- `r` is the continuous square root of `det(A+iB)` along the path `M(t)`, `t ∈ ℝ`, with `r(0) = 1`.
(`IsSqrtEnd` of the statement file is the version on an interval, for the end value only.) -/
structure IsRootAlong (M : ℝ → Phase d →L[ℝ] Phase d) (r : ℝ → ℂ) : Prop where
  /-- Continuity. -/
  continuous : Continuous r
  /-- `r(0) = 1`. -/
  start : r 0 = 1
  /-- `r² = det(A+iB)`. -/
  sq : ∀ t, r t ^ 2 = gaussDet (M t)

/-- The explicit Gaussian
`r⁻¹ exp( (i/2) y·RP⁻¹y + i η·P⁻¹y - (i/2) η·P⁻¹(Im P)η )`. -/
def gau (r : ℂ) (P R : CMat d) (η y : Pos d) : ℂ :=
  r⁻¹ * cexp (I / 2 * (cv y ⬝ᵥ (R * P⁻¹) *ᵥ cv y) + I * (cv η ⬝ᵥ P⁻¹ *ᵥ cv y)
    - I / 2 * (cv η ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv η))

/-- The Gaussian as a Schwartz function (it is one if `(P,R)` is a Lagrangian pair). -/
def gauS (r : ℂ) (P R : CMat d) (η : Pos d) : 𝓢(Pos d, ℂ) := asSchwartz (gau r P R η)

/-- The initial Gaussian `e^{iη·y - |y|²/2}`. -/
def gau0 (η : Pos d) : 𝓢(Pos d, ℂ) := gauS 1 1 (I • 1) η

/-- `∫ e^{-it² p·f} G(-2tp) dt`, the integral over the time near a return; `f = ∇W(x)`. -/
def amp (p f : Pos d) (G : Pos d → ℂ) : ℂ :=
  ∫ t : ℝ, cexp (-(I * ((t ^ 2 * ⟪p, f⟫_ℝ : ℝ) : ℂ))) * G (-(2 * t) • p)

/-! ## 7. Flows -/

/-- `H(x,p) = |p|² - W(x)`.  `shell W` is `{H = 0}`. -/
def energyH (W : Pos d → ℝ) (z : Phase d) : ℝ := ‖z.2‖ ^ 2 - W z.1

/-- The field `(2p, ∇W(x))`. -/
def hamField (W : Pos d → ℝ) (z : Phase d) : Phase d := ((2 : ℝ) • z.2, gradient W z.1)

/-- The field `(∇m(p), ∇U(x))` of the Hamiltonian `m(p) - U(x)`. -/
def fieldM (m U : Pos d → ℝ) (z : Phase d) : Phase d := (gradient m z.2, gradient U z.1)

/-- `Φ` is a global flow of the field `v`. -/
structure IsGlobalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → E)
    (Φ : ℝ → E → E) : Prop where
  /-- `Φ^0 = 1`. -/
  zero : ∀ z, Φ 0 z = z
  /-- `∂_t Φ = v(Φ)`. -/
  hasDerivAt : ∀ t z, HasDerivAt (fun s => Φ s z) (v (Φ t z)) t
  /-- The group law. -/
  add : ∀ s t z, Φ (s + t) z = Φ s (Φ t z)
  /-- Joint continuity. -/
  cont : Continuous fun q : ℝ × E => Φ q.1 q.2

open Classical in
/-- The flow `Ψ^t` of `m(p) - U(x)`, chosen in the same way as `flow`.  On the energy surface it
agrees with `flow U`. -/
def flowM (m U : Pos d → ℝ) (t : ℝ) (z : Phase d) : Phase d :=
  if h : ∃ γ : ℝ → Phase d, (∀ t, HasDerivAt γ (fieldM m U (γ t)) t) ∧ γ 0 = z then h.choose t else z

/-- Trajectories of `m(p) - W(x)`, as pairs of curves. -/
structure Traj (m W : Pos d → ℝ) (q p : ℝ → Pos d) : Prop where
  /-- `q' = ∇m(p)`. -/
  hq : ∀ t, HasDerivAt q (gradient m (p t)) t
  /-- `p' = ∇W(q)`. -/
  hp : ∀ t, HasDerivAt p (gradient W (q t)) t

/-- The linearised flow `dΦ^t(z)`. -/
def linFlow (W : Pos d → ℝ) (t : ℝ) (z : Phase d) : Phase d →L[ℝ] Phase d := fderiv ℝ (flow W t) z

/-- `∫_0^t V(position at time s) ds` along the orbit of `z`. -/
def orbInt (W V : Pos d → ℝ) (z : Phase d) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, V (flow W s z).1

/-- `∫_0^t 2|p(s)|² ds` along the orbit of `z`; on the shell and for `t = τ` this is the action. -/
def act (W : Pos d → ℝ) (t : ℝ) (z : Phase d) : ℝ := ∫ s in (0 : ℝ)..t, 2 * ‖(flow W s z).2‖ ^ 2

/-- A parametrisation of the shell by `(x,v)`, `v ≠ 0`: `(x, √W(x) v/|v|)`. -/
def shellMap (W : Pos d → ℝ) (y : Phase d) : Phase d := (y.1, (√(W y.1) / ‖y.2‖) • y.2)

/-- The parametrisation `(x,ζ) ↦ (x, √W(x) ζ)` of the shell by the unit sphere. -/
def shellPoint (W : Pos d → ℝ) (y : Pos d × Sph d) : Phase d := (y.1, √(W y.1) • (y.2 : Pos d))

/-- `z` is a closed point where the linearised return map has the normal form of Lemma 4.2:
`dΦ^τ(z)a = a + ω(Y,a)X + ω(X,a)Y` with `ω(X,Y) = 0`, `X = hamField W z`. -/
structure GoodReturn (W : Pos d → ℝ) (z : Phase d) : Prop where
  /-- The orbit of `z` is closed. -/
  closed : z ∈ closedPts W
  /-- The normal form. -/
  form : ∃ Y : Phase d, omega (hamField W z) Y = 0 ∧ ∀ a, linFlow W (period W z) z a =
    a + omega Y a • hamField W z + omega (hamField W z) a • Y

/-! ## 8. Functions of the energy: kernels, band limited functions -/

/-- `f^(t) = ∫ f(ε) e^{-itε} dε`, the convention of the paper. -/
def hatR (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ ε, (f ε : ℂ) * cexp (-(I * t * ε))

/-- `f` is continuous, has all moments, and `f^` has compact support. -/
structure Band (f : ℝ → ℝ) : Prop where
  /-- Continuity. -/
  cont : Continuous f
  /-- All moments are finite. -/
  moments : ∀ n : ℕ, Integrable fun ε => |ε| ^ n * |f ε|
  /-- `f^` has compact support. -/
  compact : HasCompactSupport (hatR f)

/-- Smoothing kernels: a probability density `κ`, even, band limited, `κ^(t) = 0` for `|t| ≥ T`. -/
structure IsKernel (κ : ℝ → ℝ) (T : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ κ s
  even : ∀ s, κ (-s) = κ s
  band : Band κ
  mass : ∫ s, κ s = 1
  support : ∀ t, T ≤ |t| → hatR κ t = 0

/-- `κ^η(ε) = η⁻¹ κ(ε/η)`.  If `κ` is a kernel for `T`, then `κ^η` is one for `T/η`. -/
def kscale (κ : ℝ → ℝ) (η ε : ℝ) : ℝ := η⁻¹ * κ (ε / η)

/-- `g(ε) = ∫_ε^∞ κ`: the smoothed step function `1(ε < 0)`. -/
def gOf (κ : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ s in Ioi ε, κ s

/-- `K(ε) = ∫_ε^∞ s κ(s) ds`. -/
def kOf (κ : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ s in Ioi ε, s * κ s

/-- `F(ε) = ∫_ε^∞ (s-ε) κ(s) ds = K(ε) - ε g(ε)`: the smoothed function `max(-ε, 0)`. -/
def fOf (κ : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ s in Ioi ε, (s - ε) * κ s

/-- The variance `∫ s² κ(s) ds`. -/
def varK (κ : ℝ → ℝ) : ℝ := ∫ s, s ^ 2 * κ s

/-- What the functional with smoothed Bernoulli functions needs of a kernel. -/
structure Mollifier (κ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 κ
  nonneg : ∀ x, 0 ≤ κ x
  mass : ∫ x, κ x = 1
  moment : Integrable fun x => |x| * κ x
  deriv_int : Integrable (deriv κ)

/-- The Fourier side of a kernel, `k = κ^`: smooth, even, `k(0) = 1`, `k = 0` for `|t| ≥ t₀`. -/
structure IsSmoother (t₀ : ℝ) (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  even : ∀ t, k (-t) = k t
  supp : ∀ t, t₀ ≤ |t| → k t = 0
  zero : k 0 = 1

/-- `g` in terms of `k = κ^`: `g(e) = 1/2 - (1/π) ∫_0^∞ k(t) sin(te)/t dt`. -/
def gSm (k : ℝ → ℝ) (e : ℝ) : ℝ :=
  1 / 2 - Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), k t * (e * Real.sinc (t * e))

/-- The variance in terms of `k = κ^`. -/
def vSm (k : ℝ → ℝ) : ℝ := -iteratedDeriv 2 k 0

/-- The functional `𝓛[w] = w(0)/2 - (2πi)⁻¹ ∫_0^∞ (k(hs)/s)(w(s) - w(-s)) ds`, which gives
`⟨u, g(H/h) v⟩` from `w(s) = ⟨u, e^{isH} v⟩`. -/
def Lam (k : ℝ → ℝ) (h : ℝ) (w : ℝ → ℂ) : ℂ :=
  w 0 / 2 - (2 * Real.pi * I)⁻¹ *
    ∫ s in Ioi (0 : ℝ), ((k (h * s) / s : ℝ) : ℂ) * (w s - w (-s))

/-- `𝖡₁(x) = x - 1/2` for `0 ≤ x < 1`, with period `1`. -/
def bern1 (x : ℝ) : ℝ := Int.fract x - 1 / 2

/-- `∫ B(x - ε/w) κ(ε) dε`: the periodic function `B` smoothed with the kernel `κ` at the
frequency `w`, (4.14). -/
def bernS (B κ : ℝ → ℝ) (w x : ℝ) : ℝ := ∫ ε, B (x - ε / w) * κ ε

/-! ## 9. Lattices, tilings, periodic families of orbitals -/

/-- `Q` is a measurable fundamental domain for the translations by the vectors `v a`. -/
structure IsTiling {A : Type} [AddCommGroup A] (v : A →+ Pos d) (Q : Set (Pos d)) : Prop where
  measurableSet : MeasurableSet Q
  existsUnique : ∀ x, ∃! a, x + v a ∈ Q
  finite : ∀ r : ℝ, {a | ‖v a‖ ≤ r}.Finite

/-- The lattice `Λℤ^d`: `latt Λ k = latticeVec Λ k`. -/
def latt (Λ : ℝ) : (Fin d → ℤ) →+ Pos d where
  toFun := latticeVec Λ
  map_zero' := by ext i; simp [latticeVec]
  map_add' a b := by ext i; simp [latticeVec, mul_add]

/-- The centred cell `[-Λ/2, Λ/2)^d`.  The statement file uses `[0,Λ)^d`; integrals of periodic
functions over the two cells are equal.  The centred cell contains large balls around `0`, which is
needed to compare a periodic density with one on the whole space. -/
def centredCell (d : ℕ) (Λ : ℝ) : Set (Pos d) := {x | ∀ i, x i ∈ Ico (-Λ / 2) (Λ / 2)}

/-- The family `T_a g_n`, `a` in the lattice. -/
def orbit {A ι : Type} [AddCommGroup A] (v : A →+ Pos d) (g : ι → L2 d) (p : A × ι) : L2 d :=
  Kinetic.shift (v p.1) (g p.2)

/-- `T(ρ)` per cell, for periodic operators written as `γ = ∑_{a,n} |T_a g_n⟩⟨T_a g_n|`: the infimum of
`∑_n ∫_{ℝ^d} |∇g_n|²` over all `(g_n)` such that the family `T_a g_n` satisfies Bessel's inequality
(`γ ≤ 1`) and has the density `ρ`. -/
def latInf {A : Type} [AddCommGroup A] (v : A →+ Pos d) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℕ → L2 d) (_ : IsBessel (orbit v g))
    (_ : ∀ᵐ x, ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)), ∑' n, dirichlet (g n : Pos d → ℂ)

/-- `1_Q` as an operator. -/
def cut (Q : Set (Pos d)) : L2 d →L[ℂ] L2 d := mulFn (Q.indicator fun _ => 1)

/-- Smooth and invariant under the lattice. -/
structure SmoothPer {A : Type} [AddCommGroup A] (v : A →+ Pos d) (V : Pos d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  per : ∀ a x, V (x + v a) = V x

/-- `B` over the set `Q`, as a real integral, for positive continuous `ρ`. -/
def bulkR (Q : Set (Pos d)) (ρ : Pos d → ℝ) : ℝ := tfConst d * ∫ x in Q, ρ x ^ (1 + 2 / d : ℝ)

/-- `P` over the set `Q` for positive `C¹` densities: `∫_Q |∇ρ|²/(4ρ)`. -/
def gradR (Q : Set (Pos d)) (ρ : Pos d → ℝ) : ℝ := ∫ x in Q, ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x)

/-- The Thomas–Fermi energy density `(2/(d+2)) L₀ max(w,0)^{1+d/2}`. -/
def eTF (d : ℕ) (w : ℝ) : ℝ := 2 / (d + 2) * L0 d * (max w 0) ^ (1 + d / 2 : ℝ)

/-! ## 10. Closed orbits: integrals over fibres and sums over returns -/

/-- The condition on the side of the cell. -/
def Geom.Proper : Geom → Prop
  | .whole => True
  | .periodic Λ => 0 < Λ

/-- The assumptions on `W` that are enough for the flow: smooth, strictly positive, bounded.  Nothing
is assumed about the derivatives of `W`. -/
structure IsPotential (W : Pos d → ℝ) : Prop where
  /-- `W ∈ C^∞`. -/
  smooth : ContDiff ℝ ∞ W
  /-- `W > 0`. -/
  pos : ∀ x, 0 < W x
  /-- `W` is bounded. -/
  bdd : ∃ B, ∀ x, W x ≤ B

/-- Admissible potentials: what the classical part uses of `W = potential ρ` in the geometry `g`.  The
last condition says that `P(ρ)` is finite. -/
structure Adm (g : Geom) (W : Pos d → ℝ) : Prop extends IsPotential W where
  /-- `Λ > 0` in the periodic case. -/
  proper : g.Proper
  /-- `W` is periodic in the periodic case. -/
  invariant : g.Invariant W
  /-- `P(ρ) < ∞`. -/
  fin : ∫⁻ x in g.cell d, ENNReal.ofReal (‖gradient W x‖ ^ 2 * W x ^ ((d : ℝ) / 2 - 2)) ≠ ⊤

/-- The density with the potential `W`: `ρ = L₀ W^{d/2}`. -/
def densityOf (W : Pos d → ℝ) : Pos d → ℝ := fun x => L0 d * W x ^ (d / 2 : ℝ)

/-- `(2π)^{-d} ∫ c(x,p) δ(H(x,p)) dp = (2π)^{-d} ½W(x)^{d/2-1} ∫_{S^{d-1}} c(x, √W(x) ζ) dζ`. -/
def fibre (W : Pos d → ℝ) (c : Phase d → ℝ) (x : Pos d) : ℝ :=
  cPi d * (W x ^ ((d : ℝ) / 2 - 1) / 2) *
    ∫ ζ : Sph d, c (shellPoint W (x, ζ)) ∂sphMeas d

/-- The sum over the returns `k ≠ 0` in (5.2):
`Re ∑_{k≠0} f^(kτ) e^{2πik(α_h - V̄/ω)}`.  The sum is finite. -/
def ksum (W : Pos d → ℝ) (f : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) (z : Phase d) : ℝ :=
  (∑' k : ℤ, if k = 0 then 0 else hatR f (k * period W z) *
    cexp (2 * Real.pi * I * k * (phase W h z - orbitMean W V z / frequency W z : ℝ))).re

/-- The contribution of the closed orbits to the density, (5.2). -/
def D0 (W : Pos d → ℝ) (f : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) : Pos d → ℝ :=
  fibre W ((closedPts W).indicator (ksum W f h V))

open Classical in
/-- The sum over all returns, with `w = f^`:
`w(0) + 1_𝒵 ∑_{k≠0} w(kτ) (-1)^{kμ} e^{-ik(S/h + ∫_0^τ V)}`. -/
def orbSum (W V : Pos d → ℝ) (w : ℝ → ℂ) (h : ℝ) (z : Phase d) : ℂ :=
  w 0 + if z ∈ closedPts W then ∑' k : ℤ, if k = 0 then 0 else
    w (k * period W z) * (-1 : ℂ) ^ (k * signExp W z) *
      cexp (-(I * k * ((action W z / h + orbInt W V z (period W z) : ℝ) : ℂ))) else 0

/-- `h^{d-1} ⟨f₁(hD)δ_x, (2π)⁻¹ ∫ w(t) e^{itH/h} dt f₂(hD)δ_x⟩`, `H = m(hD) - W - hV`. -/
def Dh (m W V : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) (w : ℝ → ℂ) (h : ℝ) (x : Pos d) : ℂ :=
  (h : ℂ) ^ (d - 1) * ((2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, w t * ⟪pt h x f₁, Ug h m (fun x => W x + h * V x) t (pt h x f₂)⟫_ℂ)

/-- The part of `Dh` that belongs to the momentum `ξ`. -/
def Fh (m W V : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) (w : ℝ → ℂ) (h : ℝ) (x ξ : Pos d) : ℂ :=
  ((h ^ (-(1 / 2 : ℝ) + d / 4) : ℝ) : ℂ) *
    ∫ t : ℝ, w t * ⟪pt h x f₁, Ug h m (fun x => W x + h * V x) t (pkf h (x, ξ) f₂ (gau0 0))⟫_ℂ

/-- The limit of `Dh`:
`(2π)^{-d} ½W^{d/2-1} ∫ conj(f₁(p)) f₂(p) orbSum(h,(x,p)) dζ`, `p = √W(x) ζ`. -/
def Dlim (W V : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) (w : ℝ → ℂ) (h : ℝ) (x : Pos d) : ℂ :=
  (cPi d : ℂ) * ((W x ^ ((d : ℝ) / 2 - 1) / 2 : ℝ) : ℂ) *
    ∫ ζ : Sph d, conj (f₁ (√(W x) • (ζ : Pos d))) * f₂ (√(W x) • (ζ : Pos d)) *
      orbSum W V w h (shellPoint W (x, ζ)) ∂sphMeas d

/-- The functional `J_h` with the smoothed Bernoulli function, (4.14).  Used with `κ = kscale κ₁ η`. -/
def functionalJS (g : Geom) (W : Pos d → ℝ) (κ : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) : ℝ :=
  (1 / 2) * (-quadTerm g W V + cPi d * ∫ z in closedPts W, frequency W z ^ 2 *
    bernS bern2 κ (frequency W z) (phase W h z - orbitMean W V z / frequency W z) ∂liouville g W)

/-- Minus the derivative of `functionalJS` at `V`:
`n₀V + (2π)^{-d} ∫ 1_𝒵 ω 𝖡₁^κ(α_h - V̄/ω) δ(H) dp`.  It is the limit of the density of the trial
operator at the order `h`. -/
def resid (W : Pos d → ℝ) (κ : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) (x : Pos d) : ℝ :=
  levelDensity W x * V x + fibre W ((closedPts W).indicator fun z => frequency W z *
    bernS bern1 κ (frequency W z) (phase W h z - orbitMean W V z / frequency W z)) x

/-- `∫_{𝒵} ω² e^{iξS} dσ → 0` as `ξ → ∞`: the Rajchman property without normalisation. -/
def ActRaj (g : Geom) (W : Pos d → ℝ) : Prop :=
  Tendsto (fun ξ : ℝ => ∫ z in closedPts W, (frequency W z ^ 2 : ℂ) *
    cexp (I * ξ * action W z) ∂liouville g W) atTop (𝓝 0)

/-! ## 11. Hand-over structures between the operator part and the variational part -/

/-- What the density theorem gives for one potential `V` and one function `f` (Proposition 5.2).  The
statement (`l2`) is meant in `L²` of the cell and uses `eLpNorm`, not a Bochner integral. -/
structure DensityInput {B : ℝ} (g : Geom) (W : Pos d → ℝ) (C : Cut d B) (V : Pos d → ℝ)
    (f : ℝ → ℝ) : Prop where
  /-- A uniform bound. -/
  bdd : ∃ A h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x,
    h ^ (d - 1) * |dens h C.m (fun x => W x + h * V x) C.χS f x| ≤ A
  /-- Measurability of the limit. -/
  meas : ∀ h, 0 < h → AEStronglyMeasurable (D0 W f h V) (volume.restrict (g.cell d))
  /-- Convergence. -/
  l2 : Tendsto (fun h : ℝ => eLpNorm (fun x => h ^ (d - 1) *
    dens h C.m (fun x => W x + h * V x) C.χS f x - (hatR f 0).re * levelDensity W x -
      D0 W f h V x) 2 (volume.restrict (g.cell d))) (𝓝[>] 0) (𝓝 0)
  /-- The gradient is small. -/
  grad : Tendsto (fun h : ℝ => eLpNorm (fun x =>
    h ^ d • fderiv ℝ (dens h C.m (fun x => W x + h * V x) C.χS f) x) 2
      (volume.restrict (g.cell d))) (𝓝[>] 0) (𝓝 0)

/-- What the expansion for short times gives for one `V`, (F1) and (F2).  `κs` is the kernel `κ_*`;
its transform vanishes for `|t| ≥ t₀`. -/
structure ShortInput {B : ℝ} (g : Geom) (ρ : Pos d → ℝ) (C : Cut d B) (κs : ℝ → ℝ)
    (V : Pos d → ℝ) : Prop where
  /-- The density up to `O(h)`. -/
  bdd : ∃ A h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x,
    |h ^ d * dens h C.m (fun x => potential ρ x + h * V x) C.χS (gOf κs) x - ρ x| ≤ A * h
  /-- The density up to `o(h)`. -/
  l2 : Tendsto (fun h : ℝ => eLpNorm (fun x => h⁻¹ *
    (h ^ d * dens h C.m (fun x => potential ρ x + h * V x) C.χS (gOf κs) x - ρ x) -
      levelDensity (potential ρ) x * V x) 2 (volume.restrict (g.cell d))) (𝓝[>] 0) (𝓝 0)
  /-- The gradient of the density. -/
  grad : Tendsto (fun h : ℝ => eLpNorm (fun x => h ^ d •
    fderiv ℝ (dens h C.m (fun x => potential ρ x + h * V x) C.χS (gOf κs)) x - fderiv ℝ ρ x) 2
      (volume.restrict (g.cell d))) (𝓝[>] 0) (𝓝 0)
  /-- The energy up to `o(h²)`. -/
  energy : Tendsto (fun h : ℝ => (h⁻¹) ^ 2 *
      (h ^ (d + 1) * (∫ x in g.cell d, dens h C.m (fun x => potential ρ x + h * V x) C.χS
          (fun ε => ε * gOf κs ε) x) +
        ∫ x in g.cell d, eTF d (potential ρ x + h * V x))) (𝓝[>] 0)
    (𝓝 (expectedCoeff d * gradR (g.cell d) ρ +
      varK κs / 2 * ∫ x in g.cell d, levelDensity (potential ρ) x))

/-- The setting of the expansion for short times: bounds, cut-offs, and a time `t₀` so small that no
orbit near the shell returns before `4t₀`. -/
structure IsFrame (B : ℕ → ℝ) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (k : ℝ → ℝ) :
    Prop where
  hv : 0 < v₀
  hK : 0 < K
  ht₀ : 0 < t₀
  ht₀' : 4 * t₀ ≤ 1
  small : B 1 * (4 * t₀) ≤ min (3 / (8 * K)) (√v₀ / 2)
  hm : IsSymbol B K m
  hχ : IsCut K χ
  hk : IsSmoother t₀ k

/-- Periodic approximations of a density on the whole space (Section 7, Step 1): `σ R` has the period
`8R`, is equal to `ρ` for `|x| ≤ 2R`, and has small tails.  (7.1) is stated over the centred cell. -/
structure PeriodicApprox (ρ : Pos d → ℝ) (σ : ℝ → Pos d → ℝ) : Prop where
  /-- `σ R` is in the periodic class, and `σ R = ρ` in the ball of radius `2R`. -/
  inClass : ∀ R ≥ 1, InClass (.periodic (8 * R)) (σ R) ∧ ∀ x, ‖x‖ ≤ 2 * R → σ R x = ρ x
  /-- A common upper bound. -/
  bdd : ∃ M : ℝ, ∀ R ≥ 1, ∀ x, σ R x ≤ M
  /-- (7.1): the gradient term outside a ball, uniformly in `R`. -/
  tail : ∃ E : ℝ, ∀ R ≥ 1, ∀ r : ℝ,
    dirichletOn (centredCell d (8 * R) ∩ {x | r < ‖x‖}) (fun x => √(σ R x)) ≤
      2 * dirichletOn {x : Pos d | r < ‖x‖} (fun x => √(ρ x)) + ENNReal.ofReal (E / R ^ 2)
  /-- The gradient terms converge. -/
  grad : Tendsto (fun R => energyP (.periodic (8 * R)) (σ R)) atTop (𝓝 (energyP .whole ρ))
  /-- (7.2): the energies converge, uniformly in `N`. -/
  excess : ∀ ε > 0, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ N : ℝ, 0 < N →
    1 / N * |excess (.periodic (8 * R)) (mult N (σ R)) - excess .whole (mult N ρ)| ≤ ε

/-- A compact set of parameters `(x,v)` of the shell, modulo the lattice and modulo dilations of
`v`. -/
def paramBox (d : ℕ) (Λ : ℝ) : Set (Phase d) :=
  {y | (∀ j, y.1 j ∈ Icc 0 Λ) ∧ 1 ≤ ‖y.2‖ ∧ ‖y.2‖ ≤ 2}

/-- The parameters whose orbit has a period `≤ M`. -/
def shortSet (Λ M : ℝ) (W : Pos d → ℝ) : Set (Phase d) :=
  {y | y ∈ paramBox d Λ ∧ ∃ t ∈ Ioc 0 M, flow W t (shellMap W y) = shellMap W y}

/-! ## 12. Radial potentials -/

/-- The angular momentum `L(z) = (|x|²|p|² - (x·p)²)^{1/2}`. -/
def angMom (z : Phase d) : ℝ := √(‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 - ⟪z.1, z.2⟫_ℝ ^ 2)

/-- `|x|² W(x) = Lm² - ζ²`, where `log|x| = U(ζ)`, `-Lm < ζ < Lm`, `u = U' > 0`, `Z = U⁻¹`. -/
structure RadialProfile (W : Pos d → ℝ) (Lm : ℝ) (U u Z : ℝ → ℝ) : Prop where
  Lm_pos : 0 < Lm
  hasDeriv : ∀ ζ ∈ Ioo (-Lm) Lm, HasDerivAt U (u ζ) ζ
  u_cont : ContinuousOn u (Ioo (-Lm) Lm)
  u_pos : ∀ ζ ∈ Ioo (-Lm) Lm, 0 < u ζ
  Z_mem : ∀ t, Z t ∈ Ioo (-Lm) Lm
  U_Z : ∀ t, U (Z t) = t
  eq : ∀ x : Pos d, x ≠ 0 → ‖x‖ ^ 2 * W x = Lm ^ 2 - Z (Real.log ‖x‖) ^ 2

/-- `R = (Lm² - L²)^{1/2}`. -/
def rad (Lm L : ℝ) : ℝ := √(Lm ^ 2 - L ^ 2)

/-- The angle `2Θ(L)` of one radial oscillation. -/
def turn (Lm : ℝ) (u : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..2 * Real.pi, L * u (rad Lm L * Real.sin a)

/-- The time `τ_r(L)` of one radial oscillation. -/
def radPeriod (Lm : ℝ) (U u : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..2 * Real.pi,
    1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin a)) * u (rad Lm L * Real.sin a)

/-- The action of one radial oscillation. -/
def radAction (Lm : ℝ) (u : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..2 * Real.pi, (Lm ^ 2 - (rad Lm L * Real.sin a) ^ 2) * u (rad Lm L * Real.sin a)

/-- `|S^{d-1}| |S^{d-2}|`. -/
def sphC (d : ℕ) : ℝ := d * volume.real (Metric.ball (0 : Pos d) 1) *
  ((d - 1 : ℕ) * volume.real (Metric.ball (0 : Pos (d - 1)) 1))

/-- The potential `4/(1+|x|²)²` of the fish-eye density. -/
def fishW (d : ℕ) (x : Pos d) : ℝ := 4 / (1 + ‖x‖ ^ 2) ^ 2

/-- The potential of the density `cutFishEye d R`. -/
def fishWR (d : ℕ) (R : ℝ) (x : Pos d) : ℝ :=
  fishW d x * Real.exp (-(2 / d * cutExponent (‖x‖ ^ 2 / R ^ 2)))

end NextOrder
