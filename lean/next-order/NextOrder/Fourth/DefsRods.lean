module

public import NextOrder.Results.Main
public import NextOrder.Fourth.Checks.Targets

/-!
# Definitions for Theorem R (the crystal of rods)

Plan: `notes/plan4/PERIODIC.md`; repairs: `notes/plan4/REPAIRS.md` and `reviews/PLAN4-rods.md`.

`W = 1 + 5 e^{-1/(1-r)}`, `r` the square of the distance of `(x₁,x₂)` to `6ℤ²`.  For real `s` with
`|s| ≤ h^{-1/2}` the potential `(1+2hs) W` is used; `K_s = H/h - 2sW`.  With `S` = action of the
circles of radius `√r₀`, `T = π r₀/√F(r₀)` their period and `F(r) = r W`, `S = 2π √F(r₀)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

/-! ### The potential -/

/-- `(ε)₋ = max(-ε,0)`. -/
def negP (ε : ℝ) : ℝ := max (-ε) 0

/-- The distance of `t` to the nearest point of `6ℤ`, with sign. -/
def near (t : ℝ) : ℝ := t - 6 * round (t / 6)

/-- The square of the distance of `(x₁,x₂)` to the nearest point of `6ℤ²`. -/
def planR (d : ℕ) (x : Pos d) : ℝ := ∑ i : Fin d, if (i : ℕ) < 2 then near (x i) ^ 2 else 0

/-- `W(x) = 1 + 5 e^{-1/(1-r)}`, `r = planR d x`, if `r < 1`, and `W(x) = 1` otherwise. -/
def bumpW (d : ℕ) (x : Pos d) : ℝ := 1 + 5 * expNegInvGlue (1 - planR d x)

/-- One rod on the whole space. -/
def soloW (d : ℕ) (x : Pos d) : ℝ :=
  1 + 5 * expNegInvGlue (1 - ∑ i : Fin d, if (i : ℕ) < 2 then x i ^ 2 else 0)

/-- `F(r) = r W`. -/
def FB (r : ℝ) : ℝ := r * (1 + 5 * expNegInvGlue (1 - r))

/-- The data of the circles: `F` increases on `(0,r₁)`, decreases on `(r₁,r₀)`, increases on
`(r₀,1)`,
and `r₀` is a non-degenerate minimum. -/
structure IsShape (r₁ r₀ : ℝ) : Prop where
  pos : 0 < r₁
  lt : r₁ < r₀
  lt_one : r₀ < 1
  up : ∀ r ∈ Ioo 0 r₁, 0 < deriv FB r
  down : ∀ r ∈ Ioo r₁ r₀, deriv FB r < 0
  up' : ∀ r ∈ Ioo r₀ 1, 0 < deriv FB r
  crit : deriv FB r₀ = 0
  conv : 0 < deriv (deriv FB) r₀

/-- The action `S` of the circles of radius `√r₀`. -/
def circS (r₀ : ℝ) : ℝ := 2 * Real.pi * √(FB r₀)

/-- The period `T` of the circles of radius `√r₀`. -/
def circT (r₀ : ℝ) : ℝ := Real.pi * r₀ / √(FB r₀)

/-- `W_s = (1+2hs) W`, the potential of `K_s = H/h - 2sW`. -/
def potS (W : Pos d → ℝ) (h s : ℝ) (x : Pos d) : ℝ := (1 + 2 * h * s) * W x

/-- The window `|s| ≤ h^{-1/2}`. -/
def win (h : ℝ) : Set ℝ := {s | |s| ≤ h ^ (-(1 / 2) : ℝ)}

/-- `m` and `χ` are functions of `|p|`. -/
def IsRad {B : ℝ} (C : Cut d B) : Prop := ∀ p q : Pos d, ‖p‖ = ‖q‖ → C.m p = C.m q ∧ C.χ p = C.χ q

/-- The part of the dual energy that oscillates: for `W_s = (1+2hs) W` the energy
`h^{d+1} ∫_Q ⟨e_x, (H_s/h)₋ e_x⟩` minus the Thomas-Fermi term plus the gradient term. -/
def oscE {B : ℝ} (Λ : ℝ) (C : Cut d B) (ρ : Pos d → ℝ) (h s : ℝ) : ℝ :=
  h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ),
    dens h C.m (fun x => (1 + 2 * h * s) * potential ρ x) C.χS (fun ε => max (-ε) 0) x) -
  (1 + 2 * h * s) ^ (1 + d / 2 : ℝ) *
    (∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x)) +
  h ^ 2 * (1 + 2 * h * s) ^ (d / 2 : ℝ) * (expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ)

/-! ### Matrix elements of packets near a closed orbit -/

/-- `∫_0^t (|p|² + W) ds`, the action of a trajectory of any energy. -/
def actG (W : Pos d → ℝ) (t : ℝ) (z : Phase d) : ℝ := act W t z - t * energyH W z

/-- The phase of `⟨U_z g, e^{-itH/h} U_z g⟩`.  At a closed point of the shell its derivative is
`0`. -/
def phaseF (W : Pos d → ℝ) (y : Phase d × ℝ) : ℝ :=
  actG W y.2 y.1 + ⟪(flow W y.2 y.1).2, y.1.1 - (flow W y.2 y.1).1⟫_ℝ

/-- The limit of the matrix element: a Gaussian integral over `y` with the parameters `(ζ,u)`. -/
def matLim (W : Pos d → ℝ) (z : Phase d) (T : ℝ) (r : ℂ) (y : Phase d × ℝ) : ℂ :=
  let w := linFlow W T z y.1 - y.1 + y.2 • hamField W z
  cexp (I * ((fderiv ℝ (fderiv ℝ (phaseF W)) (z, T) y y / 2 : ℝ) : ℂ)) *
    ∫ x : Pos d, cexp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ) + I * ((⟪w.2, x⟫_ℝ : ℝ) : ℂ)) *
      gau r (cornerP (linFlow W T z)) (cornerR (linFlow W T z)) 0 (x - w.1)

/-! ### The circles -/

/-- The point `(√r₀, 0, ...)` with the momentum `(0, √W, 0, ...)`. -/
def circPt (d : ℕ) (r₀ : ℝ) : Phase d :=
  (WithLp.toLp 2 fun i => if (i : ℕ) = 0 then √r₀ else 0,
    WithLp.toLp 2 fun i => if (i : ℕ) = 1 then √(FB r₀ / r₀) else 0)

/-- The section `σ ↦ ((σ₀,0,...), (σ₁,...,σ_d))` at the base point; `d + 1` parameters. -/
def secL (d : ℕ) (σ : Fin (d + 1) → ℝ) : Phase d :=
  (WithLp.toLp 2 fun i => if (i : ℕ) = 0 then σ 0 else 0, WithLp.toLp 2 fun i => σ i.succ)

/-- The displacement and the energy control the distance from the family of circles. -/
def SectionBound (W : Pos d → ℝ) (z : Phase d) (T : ℝ) : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ σ : Fin (d + 1) → ℝ, ‖σ‖ ≤ ε → ∀ t, |t - T| ≤ ε →
    c * (‖σ‖ + |t - T|) ≤ ‖flow W t (z + secL d σ) - (z + secL d σ)‖ + |energyH W (z + secL d σ)|

/-- `x'·p'`, relative to the nearest rod. -/
def planX (z : Phase d) : ℝ := ∑ i : Fin d, if (i : ℕ) < 2 then near (z.1 i) * z.2 i else 0

/-- `|p'|²`. -/
def planP (z : Phase d) : ℝ := ∑ i : Fin d, if (i : ℕ) < 2 then z.2 i ^ 2 else 0

/-- The tube: the images of `circPt + secL σ`, `‖σ‖ < ε`, under the rotations and reflections of the
plane, the translations in `x_i`, `i ≥ 2`, and the lattice. -/
def circTube (d : ℕ) (r₀ ε : ℝ) : Set (Phase d) :=
  {z | |√(planR d z.1) - √r₀| < ε ∧ |planX z / √(planR d z.1)| < ε ∧
    |√(planP z - planX z ^ 2 / planR d z.1) - √(FB r₀ / r₀)| < ε ∧
      ∀ i : Fin d, 2 ≤ (i : ℕ) → |z.2 i| < ε}

/-- `∫ κ(s) e^{-iSs} ∫ w(t) ⟨χU_zv, e^{-itK_s} χU_zv⟩ dt ds` over the window, `v = gau0 0`, for the
potentials `(1+2hs) W`. -/
def avgR {B : ℝ} (C : Cut d B) (W : Pos d → ℝ) (κ : ℝ → ℝ) (S : ℝ) (w : ℝ → ℂ) (h : ℝ)
    (z : Phase d) : ℂ :=
  ∫ s in win h, (κ s : ℂ) * cexp (-(I * S * s)) * ∫ t, w t *
    ⟪pkf h z C.χS (gau0 0), Ug h C.m (potS W h s) (-t) (pkf h z C.χS (gau0 0))⟫_ℂ

/-! ### Elementary facts -/

theorem crystal_eq (d : ℕ) (α : ℝ) (x : Pos d) :
    Checks.crystal d α x = α * bumpW d x ^ (d / 2 : ℝ) := rfl

theorem one_le_bumpW (d : ℕ) (x : Pos d) : 1 ≤ bumpW d x := by
  have := expNegInvGlue.nonneg (1 - planR d x)
  rw [bumpW]; linarith

theorem bumpW_pos (d : ℕ) (x : Pos d) : 0 < bumpW d x := one_pos.trans_le (one_le_bumpW d x)

theorem glue_le_one (y : ℝ) : expNegInvGlue y ≤ 1 := by
  rcases le_or_gt y 0 with hy | hy
  · rw [expNegInvGlue.zero_of_nonpos hy]; norm_num
  · rw [expNegInvGlue, ite_eq_right hy.not_ge]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 hy.le))

theorem bumpW_le (d : ℕ) (x : Pos d) : bumpW d x + 1 ≤ 7 := by
  have := glue_le_one (1 - planR d x)
  rw [bumpW]; linarith

theorem potential_bump (hd : 2 ≤ d) : potential (densityOf (bumpW d)) = bumpW d := by
  funext x
  have h1 := (Dyn.L0_pos d).ne'
  have h2 := (bumpW_pos d x).le
  have h3 : (d : ℝ) ≠ 0 := by
    have : 0 < d := by omega
    positivity
  rw [potential, densityOf, mul_div_cancel_left₀ _ h1, ← Real.rpow_mul h2,
    show (d / 2 * (2 / d) : ℝ) = 1 by field_simp, Real.rpow_one]

theorem crystal_L0 (d : ℕ) : Checks.crystal d (L0 d) = densityOf (bumpW d) := rfl

end NextOrder.Fourth.Rods
