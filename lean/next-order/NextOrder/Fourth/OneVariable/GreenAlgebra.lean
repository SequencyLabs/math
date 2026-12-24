module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

/-!
# The truncated solution of the equation for the diagonal of the Green function

The diagonal of the Green function of `-h²∂² - V - z` is `γ/(2h)`, where
`γ = g + h²b₀ + h⁴c₀ + O(h⁶)` and `g = (-V-z)^{-1/2}`.  The polynomial identity `defect` says that
the truncated `γ` solves the equation up to `h⁶`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex

namespace NextOrder.Fourth.OV

/-! ## Polynomials.  `v i` stands for `V^{(i)}(x)`, `g` for `(-V(x)-z)^{-1/2}`. -/

/-- The coefficient of `h²` of the diagonal. -/
def b0 (v : ℕ → ℂ) (g : ℂ) : ℂ := g^5*v 2/8 + 5*g^7*v 1^2/32

/-- The first derivative of `b0` in `x`. -/
def b1 (v : ℕ → ℂ) (g : ℂ) : ℂ := 35*g^9*v 1^3/64 + 5*g^7*v 1*v 2/8 + g^5*v 3/8

/-- The second derivative of `b0` in `x`. -/
def b2 (v : ℕ → ℂ) (g : ℂ) : ℂ :=
  315*g^11*v 1^4/128 + 245*g^9*v 1^2*v 2/64 + 15*g^7*v 1*v 3/16 + 5*g^7*v 2^2/8 + g^5*v 4/8

/-- The coefficient of `h⁴` of the diagonal. -/
def c0 (v : ℕ → ℂ) (g : ℂ) : ℂ := g^7*v 4/32 + 7*g^9*v 1*v 3/32 + 21*g^9*v 2^2/128
  + 231*g^11*v 1^2*v 2/256 + 1155*g^13*v 1^4/2048

/-- The first derivative of `c0` in `x`. -/
def c1 (v : ℕ → ℂ) (g : ℂ) : ℂ := 15015*g^15*v 1^5/4096 + 231*g^13*v 1^3*v 2/32
  + 483*g^11*v 1^2*v 3/256 + 651*g^11*v 1*v 2^2/256 + 21*g^9*v 1*v 4/64 + 35*g^9*v 2*v 3/64
  + g^7*v 5/32

/-- The second derivative of `c0` in `x`. -/
def c2 (v : ℕ → ℂ) (g : ℂ) : ℂ := 225225*g^17*v 1^6/8192 + 267267*g^15*v 1^4*v 2/4096
  + 9009*g^13*v 1^3*v 3/512 + 18249*g^13*v 1^2*v 2^2/512 + 861*g^11*v 1^2*v 4/256
  + 1449*g^11*v 1*v 2*v 3/128 + 651*g^11*v 2^3/256 + 7*g^9*v 1*v 5/16 + 7*g^9*v 2*v 4/8
  + 35*g^9*v 3^2/64 + g^7*v 6/32

/-- The truncated diagonal `γ = g + h²b₀ + h⁴c₀`. -/
def G0 (h : ℝ) (v : ℕ → ℂ) (g : ℂ) : ℂ := g + h^2 * b0 v g + h^4 * c0 v g

/-- The first derivative of `G0` in `x`. -/
def G1 (h : ℝ) (v : ℕ → ℂ) (g : ℂ) : ℂ := g^3*v 1/2 + h^2 * b1 v g + h^4 * c1 v g

/-- The second derivative of `G0` in `x`. -/
def G2 (h : ℝ) (v : ℕ → ℂ) (g : ℂ) : ℂ :=
  (3*g^5*v 1^2/4 + g^3*v 2/2) + h^2 * b2 v g + h^4 * c2 v g

/-- The remainder. -/
def Rem (h : ℝ) (Q : ℂ) (v : ℕ → ℂ) (g : ℂ) : ℂ :=
  let a1 := g^3*v 1/2
  let a2 := 3*g^5*v 1^2/4 + g^3*v 2/2
  ((g * c2 v g + b0 v g * b2 v g + c0 v g * a2)/2 - (b1 v g^2 + 2*a1*c1 v g)/4
      - 2*Q*b0 v g*c0 v g)
    + h^2 * ((b0 v g * c2 v g + c0 v g * b2 v g)/2 - b1 v g * c1 v g/2 - Q * c0 v g^2)
    + h^4 * (c0 v g * c2 v g/2 - c1 v g^2/4)

/-- **The defect** of the truncated solution is `O(h⁶)`. -/
theorem defect (h : ℝ) (Q : ℂ) (v : ℕ → ℂ) (g : ℂ) (hQ : Q * g^2 = 1) :
    1 + h^2/2 * G0 h v g * G2 h v g - h^2/4 * G1 h v g^2 - Q * G0 h v g^2 =
      (h:ℂ)^6 * Rem h Q v g := by
  have e1 : (g*(3*g^5*v 1^2/4 + g^3*v 2/2))/2 - (g^3*v 1/2)^2/4 - 2*Q*g*b0 v g = 0 := by
    have : 2*Q*g*b0 v g = (Q*g^2) * (2*(g^4*v 2/8 + 5*g^6*v 1^2/32)) := by rw [b0]; ring
    rw [this, hQ]; ring
  have e2 : (g*b2 v g + b0 v g*(3*g^5*v 1^2/4 + g^3*v 2/2))/2 - (g^3*v 1/2)*b1 v g/2
      - Q*(b0 v g^2 + 2*g*c0 v g) = 0 := by
    have : Q*(b0 v g^2 + 2*g*c0 v g) = (Q*g^2) * ((g^4*v 2/8 + 5*g^6*v 1^2/32)^2 +
        2*(g^6*v 4/32 + 7*g^8*v 1*v 3/32 + 21*g^8*v 2^2/128
          + 231*g^10*v 1^2*v 2/256 + 1155*g^12*v 1^4/2048)) := by rw [b0, c0]; ring
    rw [this, hQ, b0, b1, b2]; ring
  simp only [Rem, G0, G1, G2]
  linear_combination (-1:ℂ) * hQ + (h:ℂ)^2 * e1 + (h:ℂ)^4 * e2

/-! ## Derivatives in `x` -/

/-- `V^{(i)}(x)` as a complex number. -/
def jet (V : ℝ → ℝ) (x : ℝ) (i : ℕ) : ℂ := ((iteratedDeriv i V x : ℝ) : ℂ)

/-- `g(x) = (-V(x)-z)^{-1/2}`. -/
def g0 (z : ℂ) (w : ℝ) : ℂ := (-(w:ℂ) - z) ^ (-(1/2) : ℂ)

theorem g0_sq {z : ℂ} {w : ℝ} (h : -(w:ℂ) - z ≠ 0) : (-(w:ℂ) - z) * g0 z w ^ 2 = 1 := by
  rw [g0, ← cpow_nat_mul]
  norm_num
  rw [cpow_neg_one, mul_inv_cancel₀ h]

theorem hasDerivAt_g0 {z : ℂ} {w : ℝ} (h : -(w:ℂ) - z ∈ slitPlane) :
    HasDerivAt (g0 z) (g0 z w ^ 3 / 2) w := by
  have h0 := slitPlane_ne_zero h
  have h1 : HasDerivAt (fun u : ℂ => -u - z) (-1) (w:ℂ) := (hasDerivAt_id' _).neg.sub_const z
  have h2 := (h1.cpow_const (c := (-(1/2) : ℂ)) h).comp_ofReal
  refine h2.congr_deriv ?_
  have h3 : (-(w:ℂ) - z) ^ (-(1/2) - 1 : ℂ) = g0 z w ^ 3 := by
    rw [g0, ← cpow_nat_mul]; norm_num
  rw [h3]; ring

variable {V : ℝ → ℝ} {z : ℂ} {x : ℝ}

theorem hasDerivAt_jet {n : ℕ∞} (hV : ContDiff ℝ n V) {i : ℕ} (hi : (i:ℕ∞) < n) (x : ℝ) :
    HasDerivAt (fun x => jet V x i) (jet V x (i+1)) x := by
  have h1 : DifferentiableAt ℝ (iteratedDeriv i V) x :=
    (hV.differentiable_iteratedDeriv i (by exact_mod_cast hi)) x
  have h2 := h1.hasDerivAt.ofReal_comp
  rw [← iteratedDeriv_succ] at h2
  exact h2

theorem hasDerivAt_gx (hV : ContDiff ℝ 6 V) (h : -(V x:ℂ) - z ∈ slitPlane) :
    HasDerivAt (fun x => g0 z (V x)) (g0 z (V x) ^ 3 * jet V x 1 / 2) x := by
  have h1 : HasDerivAt V (deriv V x) x :=
    ((hV.differentiable (by norm_num)) x).hasDerivAt
  have h2 := (hasDerivAt_g0 h).scomp x h1
  refine h2.congr_deriv ?_
  rw [jet, iteratedDeriv_one, real_smul]; ring

theorem hasDerivAt_G0 (h : ℝ) (hV : ContDiff ℝ 6 V) (hz : -(V x:ℂ) - z ∈ slitPlane) :
    HasDerivAt (fun x => G0 h (jet V x) (g0 z (V x))) (G1 h (jet V x) (g0 z (V x))) x := by
  have hg := hasDerivAt_gx hV hz
  have hv (i : ℕ) (hi : i < 6) := hasDerivAt_jet (n := 6) hV (i := i) (by exact_mod_cast hi) x
  have h1 := hv 1 (by norm_num)
  have h2 := hv 2 (by norm_num)
  have h3 := hv 3 (by norm_num)
  have h4 := hv 4 (by norm_num)
  have hb : HasDerivAt (fun x => b0 (jet V x) (g0 z (V x))) (b1 (jet V x) (g0 z (V x))) x := by
    unfold b0
    refine (((hg.pow 5).mul h2).div_const 8 |>.add
      ((((hg.pow 7).const_mul 5).mul (h1.pow 2)).div_const 32)).congr_deriv ?_
    rw [b1]; simp only [Pi.pow_apply]; push_cast; ring
  have hc : HasDerivAt (fun x => c0 (jet V x) (g0 z (V x))) (c1 (jet V x) (g0 z (V x))) x := by
    unfold c0
    refine ((((((hg.pow 7).mul h4).div_const 32).add
      ((((hg.pow 9).const_mul 7).mul h1).mul h3 |>.div_const 32)).add
      ((((hg.pow 9).const_mul 21).mul (h2.pow 2)).div_const 128)).add
      ((((hg.pow 11).const_mul 231).mul (h1.pow 2)).mul h2 |>.div_const 256)).add
      ((((hg.pow 13).const_mul 1155).mul (h1.pow 4)).div_const 2048) |>.congr_deriv ?_
    rw [c1]; simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring
  exact (hg.add (hb.const_mul _)).add (hc.const_mul _)

theorem hasDerivAt_G1 (h : ℝ) (hV : ContDiff ℝ 6 V) (hz : -(V x:ℂ) - z ∈ slitPlane) :
    HasDerivAt (fun x => G1 h (jet V x) (g0 z (V x))) (G2 h (jet V x) (g0 z (V x))) x := by
  have hg := hasDerivAt_gx hV hz
  have hv (i : ℕ) (hi : i < 6) := hasDerivAt_jet (n := 6) hV (i := i) (by exact_mod_cast hi) x
  have h1 := hv 1 (by norm_num)
  have h2 := hv 2 (by norm_num)
  have h3 := hv 3 (by norm_num)
  have h4 := hv 4 (by norm_num)
  have h5 := hv 5 (by norm_num)
  have ha : HasDerivAt (fun x => g0 z (V x)^3*jet V x 1/2)
      (3*g0 z (V x)^5*jet V x 1^2/4 + g0 z (V x)^3*jet V x 2/2) x := by
    refine (((hg.pow 3).mul h1).div_const 2).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; ring
  have hb : HasDerivAt (fun x => b1 (jet V x) (g0 z (V x))) (b2 (jet V x) (g0 z (V x))) x := by
    unfold b1
    refine ((((hg.pow 9).const_mul 35).mul (h1.pow 3)).div_const 64 |>.add
      ((((hg.pow 7).const_mul 5).mul h1).mul h2 |>.div_const 8) |>.add
      (((hg.pow 5).mul h3).div_const 8)).congr_deriv ?_
    rw [b2]; simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring
  have hc : HasDerivAt (fun x => c1 (jet V x) (g0 z (V x))) (c2 (jet V x) (g0 z (V x))) x := by
    unfold c1
    refine ((((hg.pow 15).const_mul 15015).mul (h1.pow 5)).div_const 4096 |>.add
      ((((hg.pow 13).const_mul 231).mul (h1.pow 3)).mul h2 |>.div_const 32) |>.add
      ((((hg.pow 11).const_mul 483).mul (h1.pow 2)).mul h3 |>.div_const 256) |>.add
      ((((hg.pow 11).const_mul 651).mul h1).mul (h2.pow 2) |>.div_const 256) |>.add
      ((((hg.pow 9).const_mul 21).mul h1).mul h4 |>.div_const 64) |>.add
      ((((hg.pow 9).const_mul 35).mul h2).mul h3 |>.div_const 64) |>.add
      (((hg.pow 7).mul h5).div_const 32)).congr_deriv ?_
    rw [c2]; simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring
  exact (ha.add (hb.const_mul _)).add (hc.const_mul _)

end NextOrder.Fourth.OV
