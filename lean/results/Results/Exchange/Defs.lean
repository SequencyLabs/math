import Results.Exchange.Statement
import D69N.Foundations.BoundedBelow
import D69N.Foundations.Slater
import D69N.Route.Tensor
import D69N.Route.TensorGap
import D69N.Route.HydrogenGap
import D69N.Route.StrongPositivity
import D69N.Route.Localisation
import D69N.Route.GroundSpace
import D69N.Route.ResponsePropsAux
import D69N.Route.StatementsStage2
import Results.Exchange.Imports

/-! Common definitions (package B0 of `notes/B/PLAN.md`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

/-- The nuclei `C 0, …, C (n-1)` have mutual distance `a`. -/
def Equi {n : ℕ} (a : ℝ) (C : Fin n → E3) : Prop := ∀ i j, i ≠ j → ‖C i - C j‖ = a

/-! ### Parameters -/

/-- `Λ = a^(1/100)`. -/
def Lam (a : ℝ) : ℝ := a ^ (1 / 100 : ℝ)
/-- `m = a^(1/25)`. -/
def mm (a : ℝ) : ℝ := a ^ (1 / 25 : ℝ)
/-- `R_s = (log a)/60`. -/
def Rs (a : ℝ) : ℝ := Real.log a / 60
/-- `R_0 = 3 log a`. -/
def R0 (a : ℝ) : ℝ := 3 * Real.log a
/-- `A_0 = a^(-7/6)`. -/
def A0 (a : ℝ) : ℝ := a ^ (-(7 / 6) : ℝ)
/-- `c_0 = 1/40000`. -/
def c0 : ℝ := 1 / 40000

/-! ### The operators `H` and `H₁` -/

variable {n : ℕ}

open Classical in
/-- The potential of `H`: attractions, repulsions and the constant `n(n-1)/(2a)`. -/
def pot (C : Fin n → E3) (a : ℝ) : Pos n → ℝ :=
  labPot (fun _ => Finset.univ.image C) (allPairs n) (n * (n - 1) / (2 * a))

/-- `x ∈ N_q`: electron `i` is within `a/8` of nucleus `q i`, for all `i`. -/
def InN (C : Fin n → E3) (a : ℝ) (q : Equiv.Perm (Fin n)) (x : Pos n) : Prop :=
  ∀ i, ‖x i - C (q i)‖ < a / 8

open Classical in
/-- The penalty `¼ 1_{∪ N_q, q ≠ 1}`. -/
def pen (C : Fin n → E3) (a : ℝ) (x : Pos n) : ℝ :=
  if ∃ q : Equiv.Perm (Fin n), q ≠ 1 ∧ InN C a q x then 1 / 4 else 0

/-- The potential of `H₁`. -/
def pot1 (C : Fin n → E3) (a : ℝ) (x : Pos n) : ℝ := pot C a x + pen C a x

/-- The lowest energy of `-½Δ + V` among the normalised functions with the property `P`. -/
def level (P : (Pos n → ℂ) → Prop) (V : Pos n → ℝ) : ℝ :=
  sInf {e | ∃ f : H1Fun n, P f.ψ ∧ f.nSq = 1 ∧ sform V f = e}

/-- `E = inf` of the form of `H₁`. -/
def E1 (C : Fin n → E3) (a : ℝ) : ℝ := level (fun _ => True) (pot1 C a)

/-- Symmetric in the positions. -/
def IsTriv (f : Pos n → ℂ) : Prop := ∀ (π : Equiv.Perm (Fin n)) x, f (x ∘ π) = f x
/-- Antisymmetric in the positions. -/
def IsSgn (f : Pos n → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) x, f (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f x
/-- No symmetric and no antisymmetric part; for `n = 3` this is the standard type. -/
def IsStd (f : Pos n → ℂ) : Prop :=
  (∀ x, ∑ π : Equiv.Perm (Fin n), f (x ∘ π) = 0) ∧
  ∀ x, ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * f (x ∘ π) = 0

/-- The configurations in which two particles coincide. -/
def sing (C : Fin n → E3) : Set (Pos n) :=
  {x | (∃ i j, x i = C j) ∨ ∃ i j, i ≠ j ∧ x i = x j}

/-- `K_s`. -/
def Ks (C : Fin n → E3) (a : ℝ) : Set (Pos n) := {x | ∀ i, ‖x i - C i‖ ≤ 2 * Rs a}

/-- `U`, the product of the hydrogen functions. -/
def Uprod (C : Fin n → E3) (x : Pos n) : ℝ := ∏ i, hyd (x i - C i)

/-- `(-½Δ + V) S` with classical derivatives. -/
def Hcl (V S : Pos n → ℝ) (x : Pos n) : ℝ := -(1 / 2) * lapR S x + V x * S x

/-- A positive ground state of `H₁`, with a real weak gradient. -/
structure Ground (C : Fin n → E3) (a : ℝ) where
  /-- The function. -/
  φ : Pos n → ℝ
  /-- Its weak gradient. -/
  dφ : Fin n → Fin 3 → Pos n → ℝ
  /-- The same as an element of `H¹`. -/
  u : H1Fun n
  u_eq : ∀ x, u.ψ x = φ x
  grad_eq : ∀ j b x, u.grad j b x = dφ j b x
  nonneg : ∀ x, 0 ≤ φ x
  unit : u.nSq = 1
  eq : ∀ v : H1Fun n, bform (pot1 C a) v u = E1 C a * v.ovl u

/-- `t_(pq) = ¼ ∫_{N_1} φ(x) φ(x with p, q exchanged) dx`. -/
def tex (C : Fin n → E3) (a : ℝ) (φ : Pos n → ℝ) (p q : Fin n) : ℝ :=
  1 / 4 * ∫ x in {x | InN C a 1 x}, φ x * φ (x ∘ Equiv.swap p q)

/-! ### Calculus -/

/-- The gradient in the variable of electron `i`. -/
def gradi (i : Fin n) (G : Pos n → ℝ) (x : Pos n) : E3 :=
  gradient (fun y => G (Function.update x i y)) (x i)
/-- The Laplacian in the variable of electron `i`. -/
def lapi (i : Fin n) (G : Pos n → ℝ) (x : Pos n) : ℝ :=
  Laplacian.laplacian (fun y => G (Function.update x i y)) (x i)
/-- One electron: `n·∇g - ½Δg - ½|∇g|²` with `n` the direction from the nucleus `c`. -/
def L3 (c : E3) (g : E3 → ℝ) (y : E3) : ℝ :=
  inner ℝ (‖y - c‖⁻¹ • (y - c)) (gradient g y) - 1 / 2 * Laplacian.laplacian g y
    - 1 / 2 * ‖gradient g y‖ ^ 2
/-- `𝓛_C G = ∑_i (n_i·∇_i G - ½Δ_i G - ½|∇_i G|²)`. -/
def Lc (C : Fin n → E3) (G : Pos n → ℝ) (x : Pos n) : ℝ :=
  ∑ i, (inner ℝ (‖x i - C i‖⁻¹ • (x i - C i)) (gradi i G x) - 1 / 2 * lapi i G x
    - 1 / 2 * ‖gradi i G x‖ ^ 2)
/-- `W`: the potential without the attraction of every electron by its own nucleus. -/
def Wpot (C : Fin n → E3) (a : ℝ) (x : Pos n) : ℝ := pot C a x + ∑ i, 1 / ‖x i - C i‖
/-- The residual of `exp g` for one electron, `g = log G`. -/
def rho (C : Fin n → E3) (g : E3 → ℝ) (y : E3) : ℝ :=
  1 / 2 - 1 / 2 * Laplacian.laplacian g y - 1 / 2 * ‖gradient g y‖ ^ 2 - ∑ l, 1 / ‖y - C l‖

/-! ### Functions of one variable -/

/-- The `C²` step `σ`. -/
def sig (t : ℝ) : ℝ := if t ≤ 0 then 0 else if 1 ≤ t then 1 else t ^ 3 * (10 - 15 * t + 6 * t ^ 2)
/-- The cusp function `ϑ`. -/
def cusp (t : ℝ) : ℝ := if t ≤ 1 then t - t ^ 3 + t ^ 4 / 2 else 1 / 2
/-- `w_R(r) = min(1, e^(r-R))`. -/
def wR (R r : ℝ) : ℝ := min 1 (Real.exp (r - R))
/-- `c_R`. -/
def cR (R : ℝ) : ℝ := 4 * ∫ r in Set.Ioi (0 : ℝ), wR R r * r ^ 2 * Real.exp (-2 * r)
/-- `τ_R'`. -/
def tau1 (R r : ℝ) : ℝ := 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) *
  ∫ q in Set.Ioi r, q ^ 2 * Real.exp (-2 * q) * (wR R q - cR R)
/-- The residence function `τ_R`. -/
def tau (R r : ℝ) : ℝ := ∫ q in (0 : ℝ)..r, tau1 R q
/-- `f'` for the repulsion function `f`. -/
def frep1 (ξ : ℝ) : ℝ := 1 / Real.pi *
  ∫ t in (0 : ℝ)..Real.pi, Real.exp (-ξ * Real.sin (t / 2) ^ 2) * Real.cos (t / 2) ^ 2
/-- The repulsion function `f = ₁F₁(-1/2; 1; -ξ)`. -/
def frep (ξ : ℝ) : ℝ := 1 + ∫ t in (0 : ℝ)..ξ, frep1 t

/-! ### The main function, moving electrons `p` and `q` -/

/-- `ξ = |y-c_j| - |y-c_i| + a`. -/
def xij (ci cj : E3) (a : ℝ) (y : E3) : ℝ := ‖y - cj‖ - ‖y - ci‖ + a
/-- The excess `E = |y-c_i| + |y-c_j| - a`. -/
def exc (ci cj : E3) (a : ℝ) (y : E3) : ℝ := ‖y - ci‖ + ‖y - cj‖ - a
/-- The smoothed position `c + b(r/R_0)(y-c)`, `b(t) = σ(t-1)`. -/
def star (a : ℝ) (c y : E3) : E3 := c + sig (‖y - c‖ / R0 a - 1) • (y - c)
/-- The unit vector from nucleus `p` to nucleus `q`. -/
def ax (C : Fin n → E3) (a : ℝ) (p q : Fin n) : E3 := a⁻¹ • (C q - C p)
/-- `s = (x_q - x_p)·e`. -/
def slab (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ := inner ℝ (x q - x p) (ax C a p q)
/-- The smoothed configuration. -/
def stars (C : Fin n → E3) (a : ℝ) (x : Pos n) : Pos n := fun i => star a (C i) (x i)
/-- `ξ* = |x_q*-x_p*| + (x_q*-x_p*)·e`. -/
def xiS (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  ‖stars C a x q - stars C a x p‖ + slab C a p q (stars C a x)
/-- `τ_i = τ_{R_0}(r_i)`. -/
def ti (C : Fin n → E3) (a : ℝ) (i : Fin n) (x : Pos n) : ℝ := tau (R0 a) ‖x i - C i‖
/-- The function `F`. -/
def Fpq (a t₁ t₂ : ℝ) : ℝ :=
  -(t₁ + t₂) / (2 * a) + |t₁ - t₂| / (2 * a) + 1 / 2 * Real.log (1 - |t₁ - t₂| / a)
/-- `h`, the logarithm of the main function divided by `U`. -/
def hfun (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Real.log (frep (xiS C a p q x) / frep (2 * a))
    - Real.log ((1 + xij (C p) (C q) a (stars C a x p)) / (1 + 2 * a))
    - Real.log ((1 + xij (C q) (C p) a (stars C a x q)) / (1 + 2 * a))
    + Fpq a (ti C a p x) (ti C a q x)
/-- `Φ = U e^h`. -/
def Phi (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (hfun C a p q x)

/-- `D(r) = √(m² + (a-r)²)`. -/
def Dm (a r : ℝ) : ℝ := √(mm a ^ 2 + (a - r) ^ 2)
/-- `k'(τ)` of the corrector, `r = τ + R_0`. -/
def kc1 (C5 a τ : ℝ) : ℝ := C5 * (Lam a / ((Lam a + (τ + R0 a)) * Dm a (τ + R0 a))
  + Lam a / Dm a (τ + R0 a) ^ 2 + 1 / mm a / (1 + ((τ + R0 a) / (8 * Lam a)) ^ 4)
  + Lam a ^ (-(1 / 2) : ℝ) * (1 + (τ + R0 a)) ^ (-(5 / 4) : ℝ))
/-- `k(τ)`. -/
def kc (C5 a τ : ℝ) : ℝ := ∫ t in (0 : ℝ)..τ, kc1 C5 a t
/-- A smooth function between `s₊` and `s₊ + 1/2`. -/
def spl (s : ℝ) : ℝ := (s + √(1 + s ^ 2)) / 2
/-- `k_s'(s)`. -/
def ks1 (C5 a s : ℝ) : ℝ := C5 * ((Lam a ^ (-(3 / 2) : ℝ) + 1 / mm a)
    * (√10 / (√(10 + √(1 + s ^ 2)) * √(10 + spl s)))
  + Lam a ^ (-(1 / 2) : ℝ) * (mm a + spl s) ^ (-(5 / 4) : ℝ))
/-- The corrector `𝒦`. -/
def Kcor (C5 : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  kc C5 a (ti C a p x) + kc C5 a (ti C a q x)
    + (∫ s in (slab C a p q (stars C a x))..a, ks1 C5 a s)
    + A0 a * ∑ i, tau (Rs a) ‖x i - C i‖

/-- `D_f` (without the removal of `K_s`). -/
def Df (C : Fin n → E3) (a K : ℝ) (p q : Fin n) : Set (Pos n) :=
  {x | ‖x p - C p‖ + ‖x q - C q‖ ≤ a + 10 * K * Real.log a ∧
    exc (C p) (C q) a (x p) ≤ Lam a ∧ exc (C q) (C p) a (x q) ≤ Lam a ∧
    mm a / 2 ≤ ‖x p - C q‖ ∧ mm a / 2 ≤ ‖x q - C p‖ ∧
    ∀ i, i ≠ p → i ≠ q → ‖x i - C i‖ ≤ 10 * K * Real.log a}

/-! ### Channels -/

/-- The three versions of the supersolution; `lat j` has the partner nucleus `j`. -/
inductive Ver (n : ℕ)
  | plain
  | front
  | lat (j : Fin n)

/-- The constants `C_1`, `C_3`, `C_8` of the channels. -/
structure Ch where
  /-- `C_1`. -/
  C1 : ℝ
  /-- `C_3`. -/
  C3 : ℝ
  /-- `C_8`. -/
  C8 : ℝ

/-- `P(t) = 1 + T_a(t)/R_1'`, `T_a(t) = t/(1+t/a²)`, `R_1' = 20000 n`. -/
def Pch (n : ℕ) (a t : ℝ) : ℝ := 1 + t / (1 + t / a ^ 2) / (20000 * n)
/-- `ℓ = log(1 + 8m/(1+ξ))`. -/
def ell (a ξ : ℝ) : ℝ := Real.log (1 + 8 * mm a / (1 + ξ))
/-- `b_e(r)`. -/
def be (a r : ℝ) : ℝ := sig ((r - a + 2 * mm a) / mm a)
/-- `k_e'(τ)`, with `(a - r)²` in the second term (the repair of READ-4), `r = τ + R_0`. -/
def ke1 (c : Ch) (a τ : ℝ) : ℝ := c.C1 / a + c.C3 / (mm a ^ 2 + (a - (τ + R0 a)) ^ 2)
  + c.C3 * sig ((τ + R0 a - a + 3 * mm a) / mm a) / √(mm a ^ 2 + max (τ + R0 a - a) 0 ^ 2)
/-- `k_e(τ)`. -/
def ke (c : Ch) (a τ : ℝ) : ℝ := ∫ t in (0 : ℝ)..τ, ke1 c a t
/-- `κ_l'(τ)`, `M_l = 500`. -/
def kl1 (a τ : ℝ) : ℝ :=
  500 * c0 * (1 / (τ + R0 a) + 1 / √(mm a ^ 2 + (τ + R0 a - a) ^ 2))

/-- The exponent `β` of an own electron. -/
def betaO (C : Fin n → E3) (a : ℝ) (i : Fin n) : Ver n → E3 → ℝ
  | .plain, _ => 0
  | .front, y => c0 * tau (R0 a) ‖y - C i‖
  | .lat j, y => c0 * exc (C i) (C j) a y * sig (‖y - C i‖ / R0 a - 1)
      + ∫ t in (0 : ℝ)..tau (R0 a) ‖y - C i‖, kl1 a t
/-- The exponent `β'` of an electron at the wrong nucleus `j`. -/
def betaW (C : Fin n → E3) (a : ℝ) (j : Fin n) : Ver n → E3 → ℝ
  | .plain, _ => 0
  | .front, y => c0 * (tau (R0 a) ‖y - C j‖ + a + R0 a + 2 * Real.log a)
  | .lat l, y => c0 * ((if j = l then 0 else a) + 2 * tau (R0 a) ‖y - C j‖ + 2 * R0 a)
      + 2000 * c0 * Real.log a

/-- `log O_i^p`: electron `i` at its own nucleus. -/
def logO (c : Ch) (C : Fin n → E3) (a : ℝ) (k : ℕ) (i : Fin n) (v : Ver n) (y : E3) : ℝ :=
  -‖y - C i‖ + (∑ j ∈ Finset.univ.erase i,
      (-Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
        + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y) - cusp ‖y - C j‖))
    + ke c a (tau (R0 a) ‖y - C i‖) + A0 a * tau (Rs a) ‖y - C i‖ + betaO C a i v y
    + k * Real.log (Pch n a (tau (R0 a) ‖y - C i‖))
/-- `log Q_ij^p`: an electron at the wrong nucleus `j`. -/
def logQ (c : Ch) (C : Fin n → E3) (a : ℝ) (k : ℕ) (j : Fin n) (v : Ver n) (y : E3) : ℝ :=
  -a - ‖y - C j‖ - (∑ l ∈ Finset.univ.erase j, cusp ‖y - C l‖)
    + c.C1 * tau (R0 a) ‖y - C j‖ / a + betaW C a j v y
    + k * Real.log (Pch n a (tau (R0 a) ‖y - C j‖))

/-- The number of wrong electrons. -/
def nw (α : Fin n → Fin n) : ℕ := (Finset.univ.filter fun i => α i ≠ i).card
/-- The channel `Y_α`. -/
def Ychan (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n)
    (x : Pos n) : ℝ :=
  (c.C8 * a * mm a * Real.log a) ^ nw α * a ^ (nw α * (nw α - 1) / 2) *
    ∏ i, Real.exp (if α i = i then logO c C a (nw α) i (v i) (x i)
      else logQ c C a (nw α) (α i) (v i) (x i))
/-- The supersolution `Y`. -/
def Yfun (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (x : Pos n) : ℝ :=
  ∑ α : Fin n → Fin n, Ychan c C a v α x
/-- The versions fit: the partner of electron `i` is not its own nucleus. -/
def Vok (v : Fin n → Ver n) : Prop := ∀ i, v i ≠ .lat i
/-- An own electron is good. -/
def goodO (C : Fin n → E3) (a : ℝ) (i : Fin n) (y : E3) : Prop :=
  ∀ j, j ≠ i → ‖y - C j‖ ≤ mm a → 1000 < xij (C i) (C j) a y

/-! ### The comparison functions -/

/-- The cut-off `η` (for `n = 3` with the factor `b_3`). -/
def eta (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  sig ((‖x p - C q‖ - mm a / 2) / (mm a / 2)) * sig ((‖x q - C p‖ - mm a / 2) / (mm a / 2)) *
  sig ((Lam a - exc (C p) (C q) a (x p)) / (Lam a / 2)) *
  sig ((Lam a - exc (C q) (C p) a (x q)) / (Lam a / 2)) *
  sig ((a + 8 * K * Real.log a - ti C a p x - ti C a q x) / (4 * K * Real.log a)) *
  ∏ i ∈ (Finset.univ.erase p).erase q,
    sig ((8 * K * Real.log a - ti C a i x) / (4 * K * Real.log a))

/-- Front version for the electrons `p`, `q`. -/
def vfr (p q : Fin n) : Fin n → Ver n := fun i => if i = p ∨ i = q then .front else .plain
/-- Front version for one electron. -/
def vone (j : Fin n) : Fin n → Ver n := fun i => if i = j then .front else .plain
/-- Lateral version for the electron `p` with partner nucleus `q`. -/
def vlat (p q : Fin n) : Fin n → Ver n := fun i => if i = p then .lat q else .plain

/-- The barriers used from both sides: `S_front`, `S_lat`, `S_3`. -/
def barr (c : Ch) (K : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  a ^ (-c0 * K) * Real.exp (-c0 * a) * Yfun c C a (vfr p q) x
    + Real.exp (-c0 * Lam a / 4) * (Yfun c C a (vlat p q) x + Yfun c C a (vlat q p) x)
    + ∑ i ∈ (Finset.univ.erase p).erase q, a ^ (-c0 * K) * Yfun c C a (vone i) x
/-- The upper function `S`. -/
def supF (c : Ch) (C4 C5 K : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (hfun C a p q x + Kcor C5 C a p q x) * eta C a K p q x
    + C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x + barr c K C a p q x
/-- The lower function `z`. -/
def lowF (c : Ch) (C5 K : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (hfun C a p q x - Kcor C5 C a p q x) - barr c K C a p q x
    - Uprod C x * (Real.exp (-(‖x p - C q‖ - 2 * mm a) / 50)
      + Real.exp (-(‖x q - C p‖ - 2 * mm a) / 50))
/-- `Ω`. -/
def Om (C : Fin n → E3) (a K : ℝ) (p q : Fin n) : Set (Pos n) :=
  {x | mm a ≤ ‖x p - C q‖ ∧ mm a ≤ ‖x q - C p‖ ∧
    exc (C p) (C q) a (x p) ≤ Lam a ∧ exc (C q) (C p) a (x q) ≤ Lam a ∧
    ti C a p x + ti C a q x ≤ a + 8 * K * Real.log a ∧
    ∀ i, i ≠ p → i ≠ q → ti C a i x ≤ 8 * K * Real.log a}

/-! ### The slab -/

/-- `ω = exp(r_p + r_q - R_p - R_q)`. -/
def omg (C : Fin n → E3) (p q : Fin n) (x : Pos n) : ℝ :=
  Real.exp (‖x p - C p‖ + ‖x q - C q‖ - ‖x p - C q‖ - ‖x q - C p‖)
/-- `N[g; T] = ∫_{T, |s| ≤ 2} g² ω`, with values in `[0, ∞]`. -/
def Nsl (C : Fin n → E3) (a : ℝ) (p q : Fin n) (g : Pos n → ℝ) (T : Set (Pos n)) : ENNReal :=
  ∫⁻ x in T ∩ {x | |slab C a p q x| ≤ 2}, ENNReal.ofReal (g x ^ 2 * omg C p q x)
/-- The part of `y - c` orthogonal to `e`. -/
def perp (c e y : E3) : E3 := (y - c) - inner ℝ (y - c) e • e
/-- `(l_p + l_q)/2`. -/
def mid (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  (inner ℝ (x p - C p) (ax C a p q) + inner ℝ (x q - C p) (ax C a p q)) / 2
/-- `M_δ`. -/
def Mdel (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) : Set (Pos n) :=
  {x | |slab C a p q x| ≤ 2 ∧ d * a ≤ mid C a p q x ∧ mid C a p q x ≤ (1 - d) * a ∧
    ‖perp (C p) (ax C a p q) (x p)‖ ≤ √a / d ∧ ‖perp (C p) (ax C a p q) (x q)‖ ≤ √a / d ∧
    d * √a ≤ ‖perp (C p) (ax C a p q) (x p) - perp (C p) (ax C a p q) (x q)‖ ∧
    ∀ i, i ≠ p → i ≠ q → ‖x i - C i‖ ≤ 1 / d}
/-- A smooth step from `0` to `1` between `-1` and `1`. -/
def IsStep (ζ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ ζ ∧ (∀ s, s ≤ -1 → ζ s = 0) ∧ ∀ s, 1 ≤ s → ζ s = 1

end Results.Exchange
