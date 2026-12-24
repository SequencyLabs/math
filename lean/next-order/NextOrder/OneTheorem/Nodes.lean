module

public import NextOrder.OneTheorem.Defs

/-!
# The main nodes of the proof of `MainUpperBound`, as propositions

Each `def N… : Prop` is one lemma of `notes/onetheorem/PROOF.md`.  Nothing is proved in this file.
**All nodes are proved**, each as a theorem without hypothesis (`n5_6 : N5_6`, and so on), in the
folders `Cell`, `Local`, `Fermi`, `Saddle`, `Map` and `Moser`.  The folder `Results` deduces `N16`,
`N10out` and `MainUpperBound` from them.

The work was divided into packages, A1 to F6.  The folder `NextOrder/OneTheorem/Stub/` has one
module for each package.  **These modules contain no theorem and nothing open**: they only import
the finished modules of the package, and their comments say what is where.

| Node | `PROOF.md` | Package |
|---|---|---|
| `N3` | an eigenbasis of `-k²Δ - u` on the torus | A2 |
| `N5_6` | Lemma 1 | E3 (with E2, E6) |
| `N7` | Lemma 2 | E4 |
| `N8` | Lemma 3 and the variational principle | E5 |
| `N10` | Lemma 5.1 to 5.3 | B6 (with B8) |
| `N10w`, `N10g` | Lemma 5.4, the formula before (8.4) | B7 |
| `N11`, `N13` | Lemma 7, Lemma 6 | C7 |
| `N14` | Lemma 10 | D2 |
| `N17_18` | Lemma 14 | F3 (with F1, F2) |
| `N19` | Lemma 15 | E1 |
| `N20` | Lemma 16 | F4 |
| `N21` | Lemma 17 | F6 (with F5) |
| `N16`, `N10out`; part (b) | Lemmas 11 to 13; Section 11 | proved in `Results/` |

## Numbers of lemmas and formulas

The comments in the folder `OneTheorem` use the numbers of `notes/onetheorem/PROOF.md`.  The numbers
in the printed text, `writeup/one-theorem/main.pdf`, are different, and the same number often means
something else.

| `PROOF.md` and comments | Printed | Lean | Difference to the printed statement |
|---|---|---|---|
| Lemma 1 | Lemma 5.1 | `n5_6`, `TorusD.scales`, `SV.exists_ball` | less about the outer part |
| Lemma 2 | Lemma 5.2 | `n7` | |
| Lemma 3 | Lemma 5.3 | `n8` | together with the variational principle |
| Lemma 4 | Lemma 6.1 | `ker_near`, `ker_near_gSm`, `ker_far`, `wker_far` | no derivatives |
| Lemma 5.1 to 5.3; 5.4 | Lemma 6.2(i)-(iii); (iv) | `n10`; `n10w` | |
| Lemma 6 | Lemma 7.1 | `n13` | |
| Lemma 7 | Lemma 7.2 | `n11` | |
| Lemma 8 | Lemma 7.3 | `Dk_limit`, `Dk_bound` | a limit, no uniform error `O(h)` |
| Lemma 9 | Lemma 7.4 | `kernel_limit` | |
| Lemma 10 | Lemma 8.1 | `n14` | only what is used |
| Lemmas 11, 12, 13 | Lemmas 8.2, 8.3, 8.4 | `smallness`, `n16_of_nodes`, `exists_rounding` | |
| Lemma 14 | Lemma 9.1 | `n17_18` | `h^{-7/8}` in place of `h^{-19/20}` |
| Lemma 15 | Lemma 9.2 | `n19` | |
| Lemma 16 | Lemma 9.3 | `n20` | general lengths and weights |
| Lemma 17 | Lemma 10.1 | `n21` | |
| Section 11 | Section 11 | `partB_of_nodes` | |

Formulas, `PROOF.md` → printed: (1.1) → (1.4); (4.1) → (4.2), (4.2) → (4.4), (4.3) → (4.5);
(5.1) → (5.1), (5.2) → (5.3), (5.3) → (5.5), (5.4) → (5.6), (5.5) → (5.7), (5.6) → (5.8),
(5.7) → (5.9); (6.4) → (6.3), (6.5) → (6.6), (6.6) → (6.8); (7.1) → (7.1), (7.2) → (7.3),
(7.3) → (7.4), (7.4) → (7.5), (7.5) → (7.6); (8.1) → (8.2), (8.2) → (8.4), (8.3) → (8.5),
the formula before (8.4) → (8.6), (8.4) → (8.7), (8.5) → (8.8); (9.1) to (9.3) → the same,
(9.3a) → (9.4), (9.3b) → (9.5), (9.3c) → (9.6), (9.4) → (9.7); (10.1), (10.2) → the same,
(10.3) → (10.4), (10.4) → (10.5), (10.5) → (10.6).

The Lean proof has the plan of the printed one, but it proves Lemmas 6.1, 6.2, 7.3, 7.4, 8.1 and 9.1
of the printed text with other methods; the list is in Section 4 of `reviews/ONE-PROOF.md`.

## The order of the constants

`del`, `A`, `A'` (independent of `R`, the test space, `A₁`); `R`; `A₁`, `lam_*`, `KK`, `A_R`; `η`;
the test space `ψ`; `h`.  It is checked by the proofs in `Results/`.  In every node `δ₀` depends on
`d` (and `ρ`) only, and the statement holds for every `0 < δ ≤ δ₀`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

/-- **N3**: `-k²Δ - u` has an eigenbasis on every torus. -/
def N3 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ ℓ k : ℝ, 0 < ℓ → 0 < k → ∀ u : Pos d → ℝ, ContDiff ℝ ∞ u →
  Geom.Invariant u (.periodic ℓ) → ∃ e φ, Eig ℓ k u e φ

/-- **N5, N6 (Lemma 1).** -/
def N5_6 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ → ∃ ε r₀ : ℝ, 0 < ε ∧ 1 ≤ r₀ ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → ∃ A : ℕ → ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ ℓ f j F,
    Torus ρ ε r₀ δ A h ℓ f j F

/-- **N7 (Lemma 2, pull-back).** -/
def N7 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (A : ℕ → ℝ) (A₁ : ℝ), ∃ c : ℝ, 0 < c ∧
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ (n : ℕ) (v : Fin n → Pos d → ℂ),
    Orb h ℓ f A₁ n v → semiTDet .whole h ρ ≤ ETT h ℓ n v + h ^ (2 + c)

/-- **N8 (Lemma 3 and the variational principle for `P`).** -/
def N8 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ c : ℝ, 0 < c ∧
  ∀ (R : ℝ) (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ →
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c' V' e φ S,
    Ground h ℓ f ψ A₁ c' V' e φ S →
    h ^ d * ∑ i ∈ S, e i + ∫ x in tcell d ℓ, pot d f h V' x * f x ≤ semiT .whole h ρ + h ^ (2 + c)

/-- **N10 (Lemma 5.1 to 5.3)**, for mixed ground states and on the whole torus.  `A'` comes before
`R`, `ψ`, `A₁`. -/
def N10 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ A' : ℝ,
  ∀ (R : ℝ) (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ →
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
    Mix h ℓ f ψ A₁ c V' e φ θ → ∀ x ∈ centredCell d ℓ,
      |rT h f φ θ x - h * nz d f x * V' x| ≤
        A' * (h * Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹) ∧
      ‖fderiv ℝ (rT h f φ θ) x‖ ≤ A' * f x * (j x * Mt f j x ^ δ)⁻¹ ∧
      |h ^ 2 * lapl (rT h f φ θ) x| ≤
        A' * f x * (f x / L0 d) ^ (2 / d : ℝ) * (h * Mt f j x ^ (-(1 / d) - δ : ℝ)) ∧
      h ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ i) x (eb a)‖ ^ 2 ≤
        A' * f x * (f x / L0 d) ^ (2 / d : ℝ)

/-- **N10w (Lemma 5.4, windows)**: `AR` comes before the window, `ψ` and `A₁`. -/
def N10w : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (A : ℕ → ℝ) (R : ℝ), 0 < R → ∃ AR : ℝ,
  ∀ (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ) (lam : ℝ → ℝ) (a : ℤ → ℝ), Test R ψ →
  (∀ s, 0 ≤ lam s) → Rapid lam → Summable a → (∀ n : ℤ, ∀ s ∈ Icc (n : ℝ) (n + 1), lam s ≤ a n) →
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
    Mix h ℓ f ψ A₁ c V' e φ θ → ∀ x ∈ BR d R,
      h ^ (d - 1) * ∑' i, lam (e i / h) * ‖φ i x‖ ^ 2 ≤ AR * ∑' n, a n

/-- **N10g, the smoothed ground state on `B_R`**, the input of (8.4): `g = g_*`, `lam = lam_*`. -/
def N10g : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (A : ℕ → ℝ) (R : ℝ), 0 < R → ∃ g lam : ℝ → ℝ,
  Rapid lam ∧ (∀ s < 0, |1 - g s| ≤ lam s) ∧ (∀ s > 0, |g s| ≤ lam s) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, |t - g 0| ≤ lam 0) ∧
  ∀ (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ → ∃ C : ℝ,
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
    Mix h ℓ f ψ A₁ c V' e φ θ → (∀ x, Summable fun i => g (e i / h) * ‖φ i x‖ ^ 2) ∧
      Continuous (fun x => ∑' i, g (e i / h) * ‖φ i x‖ ^ 2) ∧ ∀ x ∈ BR d R,
        |h ^ d * ∑' i, g (e i / h) * ‖φ i x‖ ^ 2 - f x - h * nz d f x * V' x| ≤ C * h ^ 2

/-- **N11 (Lemma 7)**: reduction to the kernel of `q(H_V/h)`, `q = Q²`.  The time `t₁` and `AR` come
before `ψ`, `A₁`. -/
def N11 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (A : ℕ → ℝ) (R : ℝ), 0 < R → ∃ t₁ : ℝ, 0 < t₁ ∧
  ∀ Q : ℝ → ℝ, (∀ s, 0 ≤ Q s) → (∀ s, Q (-s) = Q s) → Band Q → Rapid Q →
  (∀ t, t₁ ≤ |t| → hatR Q t = 0) → ∃ AR : ℝ, 0 ≤ AR ∧
  ∀ (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ) (n : ℕ), Test R ψ → ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ, Mix h ℓ f ψ A₁ c V' e φ θ →
    ∀ y : ℕ → ℝ, (∀ i, |y i| ≤ Q (e i / h) ^ 4) → ∀ g : LR d R,
    (∫ x in BR d R, g x * (h ^ (d - 1) * ∑' i, y i * ‖φ i x‖ ^ 2)) ^ 2 ≤
      AR * (∫ x in BR d R, ∫ y in BR d R, g x * g y *
        (h ^ (d - 1) * ‖tker h e φ (fun s => Q s ^ 2) x y‖ ^ 2)) + C * h ^ n * ‖g‖ ^ 2

/-- **N13 (Lemma 6, compactness).**  `KK` and `AR` come before the test space. -/
def N13 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (A : ℕ → ℝ) (R : ℝ) (lam : ℝ → ℝ), 0 < R →
  Rapid lam → ∃ (KK : LR d R →L[ℝ] LR d R) (AR : ℝ), IsCompactOperator KK ∧
  ∀ (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ e' : ℝ), Test R ψ → 0 < e' → ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ, Mix h ℓ f ψ A₁ c V' e φ θ →
    ∀ y : ℕ → ℝ, (∀ i, |y i| ≤ lam (e i / h)) → ∀ g : LR d R,
    (∫ x in BR d R, g x * (h ^ (d - 1) * ∑' i, y i * ‖φ i x‖ ^ 2)) ^ 2 ≤
      AR * ⟪g, KK g⟫_ℝ + e' * ‖g‖ ^ 2

/-- **N14 (Lemma 10)**, in three parts: existence of solutions of (8.3); if two solutions for the
same `μ` have `t₁` and `t₂` particles, then every number between them occurs; the sets of `μ` with
a solution of at least, or of at most, `t` particles are closed. -/
def N14 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (h ℓ R A₁ A₂ : ℝ) (f χ₀ : Pos d → ℝ) (m : ℕ)
  (ψ : Fin m → Pos d → ℝ), 0 < h → 0 < ℓ → 0 < R → BR d R ⊆ centredCell d ℓ →
  ContDiff ℝ ∞ f → (∀ x, 0 < f x) → Geom.Invariant f (.periodic ℓ) → Test R ψ →
  (∀ i j, ∫ x in BR d R, ψ i x * ψ j x = if i = j then 1 else 0) →
  ContDiff ℝ ∞ χ₀ → tsupport χ₀ ⊆ BR d R →
  -- the a priori bound of Lemma 5.1, for all potentials of the ball `BB`
  (∀ (c : Fin m → ℝ) V' e φ θ, Gd h ℓ f ψ c V' e φ θ → ∫ x in BR d R, V' x ^ 2 ≤ A₁ ^ 2 →
    ∀ x ∈ BR d R, |rT h f φ θ x / h - nz d f x * V' x| ≤ A₂) →
  (∀ x ∈ BR d R, A₂ * √(volume.real (BR d R)) + √(∫ x in BR d R, χ₀ x ^ 2) < A₁ * nz d f x) →
  (∀ μ : ℝ, |μ| ≤ 1 → ∃ c V' e φ θ, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ) ∧
  (∀ μ : ℝ, |μ| ≤ 1 → ∀ c V' e φ θ c₂ V₂ e₂ φ₂ θ₂, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ →
    Sol h ℓ R A₁ f χ₀ ψ μ c₂ V₂ e₂ φ₂ θ₂ → ∀ t ∈ Icc (∑' i, θ i) (∑' i, θ₂ i),
    ∃ c V' e φ θ, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ ∧ ∑' i, θ i = t) ∧
  ∀ t : ℝ, IsClosed {μ : ℝ | |μ| ≤ 1 ∧ ∃ c V' e φ θ, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ ∧
      t ≤ ∑' i, θ i} ∧
    IsClosed {μ : ℝ | |μ| ≤ 1 ∧ ∃ c V' e φ θ, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ ∧ ∑' i, θ i ≤ t}

/-- **N17, N18 (Lemma 14)**: a vector field `Z` with `div(fZ) = r`, its weighted norm, and the
pointwise bound (9.3).  The constant `c₀` of the local length can be chosen as small as one likes;
`A'` depends on it, not on `h`. -/
def N17_18 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε →
  1 ≤ r₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ c₁ : ℝ, 0 < c₁ ∧
  ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∃ A' : ℝ,
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ r : Pos d → ℝ, ContDiff ℝ ∞ r →
    Geom.Invariant r (.periodic ℓ) → ∫ x in tcell d ℓ, r x = 0 → ∃ Z : Pos d → Pos d,
    ContDiff ℝ ∞ Z ∧ Geom.Invariant Z (.periodic ℓ) ∧
    (∀ x, ∑ i, pd i (fun y => f y * Z y i) x = r x) ∧
    Z2 c₀ δ ℓ f j Z ≤ ENNReal.ofReal A' * NN2 r₀ δ ℓ f j r ∧
    ∀ (x : Pos d) (G₀ : ℝ) (G₁ : ℝ≥0) (N : ℝ), 0 ≤ N →
      (∀ y ∈ Metric.ball x (len c₀ δ f j x), |r y| ≤ G₀ * f y) →
      HolderOnWith G₁ (1 / 2) (fun y => r y / f y) (Metric.ball x (len c₀ δ f j x)) →
      NN2 r₀ δ ℓ f j r ≤ ENNReal.ofReal (N ^ 2) →
      ‖Z x‖ / len c₀ δ f j x + ‖fderiv ℝ Z x‖ ≤
        A' * (G₀ + len c₀ δ f j x ^ (1 / 2 : ℝ) * G₁ + h ^ (-(7 / 8) : ℝ) * N)

/-- **N19 (Lemma 15 and the triangle inequality for `NN`, as used in Section 11).** -/
def N19 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (A : ℕ → ℝ) (A' : ℝ) (χ₀ : Pos d → ℝ),
  ContDiff ℝ ∞ χ₀ → tsupport χ₀ ⊆ Metric.ball 0 1 →
  ∃ (A₂ : ℝ) (b : ℝ → ℝ), Tendsto b atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop, ∃ A₃ : ℝ,
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ (r : Pos d → ℝ) (μ η : ℝ),
    ContDiff ℝ ∞ r → 0 ≤ η →
    (∀ x ∈ centredCell d ℓ, R ≤ ‖x‖ →
      |r x| ≤ A' * (h * Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹)) →
    ∫ x in Metric.ball (0 : Pos d) R, (r x / h - μ * χ₀ x) ^ 2 ≤ η ^ 2 →
    NN2 r₀ δ ℓ f j r ≤ ENNReal.ofReal ((h * (A₂ * |μ| + b R + A₃ * η)) ^ 2)

/-- **N20 (Lemma 16, Moser)**: a map `y ↦ y - w(y)` with `f(y - w(y)) det(1 - Dw(y)) = f(y) +
r(y)`, and its inverse `φ'`.  `l` is a slowly varying length and `om` a slowly varying weight. -/
def N20 : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ A₀ : ℝ, ∃ A q₀ : ℝ, 0 < q₀ ∧
  ∀ (ℓ q : ℝ) (f r l om : Pos d → ℝ) (Z : Pos d → Pos d), 0 < ℓ → 0 ≤ q → q ≤ q₀ →
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ r → ContDiff ℝ ∞ Z → Continuous l → Continuous om →
    (∀ x, 0 < f x ∧ 0 < l x ∧ 0 < om x ∧ |r x| ≤ f x / 2 ∧ ‖gradient f x‖ ≤ A₀ * f x / l x ∧
      ‖gradient r x‖ ≤ A₀ * f x / l x ∧ ‖Z x‖ / l x + ‖fderiv ℝ Z x‖ ≤ q ∧
      ∑ j, pd j (fun y => f y * Z y j) x = r x) →
    (∀ x y, ‖x - y‖ ≤ l x → l y ≤ 2 * l x ∧ l x ≤ 2 * l y ∧ om y ≤ A₀ * om x) →
    Geom.Invariant f (.periodic ℓ) → Geom.Invariant r (.periodic ℓ) →
    Geom.Invariant Z (.periodic ℓ) → Geom.Invariant l (.periodic ℓ) →
    Geom.Invariant om (.periodic ℓ) →
    ∃ w φ' : Pos d → Pos d, ContDiff ℝ ∞ w ∧ Geom.Invariant w (.periodic ℓ) ∧
      ContDiff ℝ ∞ φ' ∧ (∀ y, φ' (y - w y) = y) ∧ (∀ x, φ' x - w (φ' x) = x) ∧
      (∀ y, f (y - w y) * (1 - fderiv ℝ w y).det = f y + r y) ∧
      (∀ y, ‖w y‖ / l y + ‖fderiv ℝ w y‖ ≤ A * q) ∧
      ∫ x in tcell d ℓ, om x * (‖fderiv ℝ w x‖ ^ 2 + (l x)⁻¹ ^ 2 * ‖w x‖ ^ 2) ≤
        A * ∫ x in tcell d ℓ, om x * (‖fderiv ℝ Z x‖ ^ 2 + (l x)⁻¹ ^ 2 * ‖Z x‖ ^ 2)

/-- **N21 (Lemma 17 with Lemmas 14 and 16)**: the constant `A'` does not depend on `R`, `ψ`, `A₁`.
-/
def N21 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ A' c : ℝ, 0 < c ∧
  ∀ (R : ℝ) (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ →
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c' V' e φ S,
    Ground h ℓ f ψ A₁ c' V' e φ S → (S.card : ℝ) = (h ^ d)⁻¹ * ∫ x, ρ x → ∀ N : ℝ, 0 ≤ N → N ≤ h →
    NN2 r₀ δ ℓ f j (rP h f φ S) ≤ ENNReal.ofReal (N ^ 2) →
    ∃ v : Fin S.card → Pos d → ℂ, Orb h ℓ f A' S.card v ∧
      ETT h ℓ S.card v ≤ h ^ d * ∑ i ∈ S, e i + (∫ x in tcell d ℓ, pot d f h V' x * f x) +
        A' * (N ^ 2 + h * N) + h ^ (2 + c)

/-! ## Statements that are proved in `Results/` -/

/-- N10 outside `B_R` (Lemma 5.1 where `V = 0`), for projections. -/
def N10out : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ A' : ℝ,
  ∀ (R : ℝ) (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ →
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c' V' e φ S,
    Ground h ℓ f ψ A₁ c' V' e φ S → ∀ x ∈ centredCell d ℓ, R ≤ ‖x‖ →
      |rP h f φ S x| ≤ A' * (h * Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹)

/-- N16 (Lemmas 11 to 13): the projection. -/
def N16 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Pos d → ℝ), ClassD ρ → ∀ ε r₀ : ℝ, 0 < ε → 1 ≤ r₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (A : ℕ → ℝ) (χ₀ : Pos d → ℝ),
  ContDiff ℝ ∞ χ₀ → tsupport χ₀ ⊆ Metric.ball 0 1 → (∀ x, 0 ≤ χ₀ x) → ∫ x, χ₀ x = 1 →
  ∃ a : ℝ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop, ∀ η : ℝ, 0 < η →
  ∃ (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ ∧
  ∀ᶠ h : ℝ in detNhdsZero .whole ρ, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F →
  ∃ (c' : Fin m → ℝ) (μ : ℝ) (V' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (S : Finset ℕ),
    Ground h ℓ f ψ A₁ c' V' e φ S ∧ |μ| ≤ a R ∧ (S.card : ℝ) = (h ^ d)⁻¹ * ∫ x, ρ x ∧
    ∫ x in Metric.ball (0 : Pos d) R, (rP h f φ S x / h - μ * χ₀ x) ^ 2 ≤ η ^ 2

end NextOrder.OneTheorem.Upper
