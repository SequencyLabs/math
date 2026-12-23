module

public import NextOrder.Returns.Gaussian
public import NextOrder.Dynamics.Symplectic

/-!
# The integral over the time near a return

Node AMP of `notes/plan/RETURNS.md`.  Let `z = (x,p)` be a closed point on the shell, `f = ∇W(x)`,
and `amp p f G = ∫ e^{-it² p·f} G(-2tp) dt`.  The Gaussian that comes back after `k` periods belongs
to the matrices `P_s`, `R_s` of `1 + s(dΦ^τ(z) - 1)`, `s = k`.

* `amp_return`: `amp` has the same value for all `s`, if the prefactor is the continuous root of
  `det P_s`.
* `amp_total`: for the initial Gaussians `e^{iuζ·y - |y|²/2}`, `ζ = p/|p|`, the integral of `amp`
  over `u` is `π/|p|`.

## The proof

Let `λ = 2ip - f`, `v = P⁻¹p`, and `D = -iλ·v`, `D₀ = 2|p|² + ip·f = -iλ·p`.  For a Lagrangian pair
with `2p·Rv = λ·v + f·p` the integral is a Gaussian integral with the quadratic coefficient `D`, and
`Re D = 2|v|² > 0` (`amp_gau`).  In the normal form of the return map
`dΦ^τ(z)a = a + ω(Y,a)X + ω(X,a)Y`, `X = (2p,f)`, `Y = (m,n)`, `ω(X,Y) = 0`, one has
`P_s = 1 + s(2p⊗μ + m⊗λ)`, `μ = im - n`, and the algebra (`amp_algebra`) gives `D det P_s = D₀` and
the invariance of the exponent.  So the value depends on `s` only through the sign of the root, and
this is constant by continuity.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Matrix
open Kinetic (Pos)
open scoped ComplexConjugate InnerProductSpace

namespace NextOrder

variable {d : ℕ} {W : Pos d → ℝ}

namespace Ret

/-! ## 1. Algebra -/

section algebra

variable (p m lam mu : Fin d → ℂ) (s : ℂ)

theorem vecMulVec_mulVec_eq (a b v : Fin d → ℂ) : vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

/-- `P_s = 1 + s (2p ⊗ μ + m ⊗ λ)`. -/
def segP : CMat d := 1 + s • (vecMulVec ((2 : ℂ) • p) mu + vecMulVec m lam)

/-- `Im P_s` for real data: `s (2p ⊗ m + m ⊗ 2p)`. -/
def segB : CMat d := s • (vecMulVec ((2 : ℂ) • p) m + vecMulVec m ((2 : ℂ) • p))

/-- The determinant of `P_s`, if `λ·m = 2 μ·p`. -/
theorem det_segP (h : lam ⬝ᵥ m = 2 * (mu ⬝ᵥ p)) :
    (segP p m lam mu s).det =
      (1 + s * (lam ⬝ᵥ m)) ^ 2 - 2 * (lam ⬝ᵥ p) * (mu ⬝ᵥ m) * s ^ 2 := by
  have h1 : segP p m lam mu s =
      1 + (Matrix.of fun i (j : Fin 2) => s * ![((2 : ℂ) • p) i, m i] j) *
        (Matrix.of fun (j : Fin 2) i => ![mu i, lam i] j) := by
    ext i j
    simp [segP, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
    ring
  rw [h1, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  have e : ∀ (a b : Fin d → ℂ) (k : ℂ), ∑ i, a i * (s * (k * b i)) = s * k * (a ⬝ᵥ b) := by
    intro a b k; rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e' : ∀ (a : Fin d → ℂ), ∑ i, a i * (s * m i) = s * (a ⬝ᵥ m) := by
    intro a; rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp [Matrix.mul_apply, e, e']
  rw [show mu ⬝ᵥ p = (lam ⬝ᵥ m) / 2 by rw [h]; ring]
  ring

theorem mulVec_segP (v : Fin d → ℂ) : segP p m lam mu s *ᵥ v =
    v + (2 * s * (mu ⬝ᵥ v)) • p + (s * (lam ⬝ᵥ v)) • m := by
  rw [segP, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    vecMulVec_mulVec_eq, vecMulVec_mulVec_eq]
  ext i; simp; ring

/-- The two identities behind AMP: `det P_s (λ·v) = λ·p`, and the invariance of the exponent;
`v = P_s⁻¹ p`. -/
theorem amp_algebra (h : lam ⬝ᵥ m = 2 * (mu ⬝ᵥ p)) (hα : lam ⬝ᵥ p ≠ 0)
    (hu : IsUnit (segP p m lam mu s).det) :
    (segP p m lam mu s).det * (lam ⬝ᵥ ((segP p m lam mu s)⁻¹ *ᵥ p)) = lam ⬝ᵥ p ∧
    (p ⬝ᵥ ((segP p m lam mu s)⁻¹ *ᵥ p)) ^ 2 * (lam ⬝ᵥ p) +
      (lam ⬝ᵥ ((segP p m lam mu s)⁻¹ *ᵥ p)) * (lam ⬝ᵥ p) / 2 *
        (p ⬝ᵥ (((segP p m lam mu s)⁻¹ * segB p m s) *ᵥ p)) =
      (p ⬝ᵥ p) ^ 2 * (lam ⬝ᵥ ((segP p m lam mu s)⁻¹ *ᵥ p)) := by
  have hd := det_segP p m lam mu s h
  set P := segP p m lam mu s with hPdef
  set w := P⁻¹ *ᵥ p with hw
  set v := P⁻¹ *ᵥ m with hv
  have hPw : P *ᵥ w = p := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hPv : P *ᵥ v = m := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [hPdef, mulVec_segP] at hPw hPv
  have d1 := fun a : Fin d → ℂ => congrArg (fun q => a ⬝ᵥ q) hPw
  have d2 := fun a : Fin d → ℂ => congrArg (fun q => a ⬝ᵥ q) hPv
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at d1 d2
  have hB : p ⬝ᵥ ((P⁻¹ * segB p m s) *ᵥ p) =
      s * (2 * (p ⬝ᵥ w) * (m ⬝ᵥ p) + 2 * (p ⬝ᵥ v) * (p ⬝ᵥ p)) := by
    have : segB p m s *ᵥ p = (s * 2 * (m ⬝ᵥ p)) • p + (s * 2 * (p ⬝ᵥ p)) • m := by
      rw [segB, Matrix.smul_mulVec, Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq]
      ext i; simp [smul_dotProduct]; ring
    rw [← Matrix.mulVec_mulVec, this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← hw, ← hv]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [hB, hd]
  have l1 := d1 lam; have l2 := d1 mu; have l3 := d2 lam; have l4 := d2 mu
  have l5 := d1 p; have l6 := d2 p
  rw [show m ⬝ᵥ p = p ⬝ᵥ m from dotProduct_comm _ _]
  have hmu : mu ⬝ᵥ p = (lam ⬝ᵥ m) / 2 := by rw [h]; ring
  rw [hmu] at l2 l4
  generalize lam ⬝ᵥ p = α at *
  generalize lam ⬝ᵥ m = β at *
  generalize mu ⬝ᵥ m = κ at *
  generalize lam ⬝ᵥ w = x at *
  generalize lam ⬝ᵥ v = y at *
  generalize mu ⬝ᵥ w = z at *
  generalize mu ⬝ᵥ v = q at *
  generalize p ⬝ᵥ w = a at *
  generalize p ⬝ᵥ v = b at *
  generalize p ⬝ᵥ m = θ at *
  generalize p ⬝ᵥ p = P2 at *
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + s * β) ^ 2 - 2 * α * κ * s ^ 2 := ⟨_, rfl⟩
  rw [← hD]
  have hx : D * x = α := by
    rw [hD]; linear_combination (1 + s * β) * l1 - 2 * s * α * l2
  have hΔ : D ≠ 0 := fun h0 => hα (by rw [← hx, h0, zero_mul])
  refine ⟨hx, ?_⟩
  have hz : D * z = (1 + s * β) * β / 2 - s * κ * α := by
    rw [hD]; linear_combination (1 + s * β) * l2 - s * κ * l1
  have hy : D * y = β * (1 + s * β) - 2 * s * α * κ := by
    rw [hD]; linear_combination (1 + s * β) * l3 - 2 * s * α * l4
  have hq : D * q = κ * (1 + s * β) - s * β * κ := by
    rw [hD]; linear_combination (1 + s * β) * l4 - s * κ * l3
  have ha : D * a = P2 * (1 + s * β) - s * α * θ := by
    have : D * a = D * P2 - 2 * s * (D * z) * P2 - s * (D * x) * θ := by
      linear_combination D * l5
    rw [this, hx, hz, hD]; ring
  have hb : D * b = θ * (1 + s * β) - 2 * s * P2 * κ := by
    have : D * b = D * θ - 2 * s * (D * q) * P2 - s * (D * y) * θ := by
      linear_combination D * l6
    rw [this, hq, hy, hD]; ring
  have key : (D * a) ^ 2 + α * s * ((D * a) * θ + (D * b) * P2) = P2 ^ 2 * D := by
    rw [ha, hb, hD]; ring
  refine mul_left_cancel₀ (pow_ne_zero 2 hΔ) ?_
  linear_combination α * key + (α * s * (D * a * θ + D * b * P2) - P2 ^ 2 * D) * hx

end algebra

/-! ## 2. The integral over the time for one Gaussian -/

theorem re_div_pos {a : ℝ} (ha : 0 < a) {D : ℂ} (hD : 0 < D.re) : 0 < ((a : ℂ) / D).re := by
  have h0 : D ≠ 0 := fun h => by simp [h] at hD
  have h1 := Complex.normSq_pos.2 h0
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  positivity

/-- The integral of node AMP for a Lagrangian pair: with `v = P⁻¹p`, `D = ip·f - 2ip·Rv`,
`amp p f (gau r P R (ap)) = r⁻¹ (π/D)^{1/2} exp(-a²((p·v)²/D + (i/2) p·P⁻¹(Im P)p))`, `Re D > 0`. -/
theorem amp_gau {P R : CMat d} (hL : IsLagr P R) {p : Pos d} (hp : p ≠ 0) (f : Pos d) {D : ℂ}
    (hD : D = I * (cv p ⬝ᵥ cv f) - 2 * I * (cv p ⬝ᵥ R *ᵥ P⁻¹ *ᵥ cv p)) (r : ℂ) (a : ℝ) :
    0 < D.re ∧ amp p f (gau r P R (a • p)) = r⁻¹ * ((Real.pi / D) ^ (1 / 2 : ℂ) *
      cexp (-(a : ℂ) ^ 2 * ((cv p ⬝ᵥ P⁻¹ *ᵥ cv p) ^ 2 / D +
        I / 2 * (cv p ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv p)))) := by
  have hv : P⁻¹ *ᵥ cv p ≠ 0 := fun h => by
    have h1 : P *ᵥ P⁻¹ *ᵥ cv p = cv p := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL.isUnit, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_zero] at h1
    refine hp (PiLp.ext fun j => ?_)
    have := congrFun h1 j
    simpa using this.symm
  have hre : 0 < D.re := by
    have h1 := hL.im_quad p
    rw [← Matrix.mulVec_mulVec] at h1
    have h2 : D.re = 2 * (cv p ⬝ᵥ R *ᵥ P⁻¹ *ᵥ cv p).im := by
      rw [hD, cv_dotProduct_cv]
      simp
    rw [h2, h1]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    refine mul_pos two_pos (Finset.sum_pos' (fun _ _ => by positivity) ⟨j, Finset.mem_univ j, ?_⟩)
    exact pow_pos (norm_pos_iff.2 hj) 2
  refine ⟨hre, ?_⟩
  have hD0 : D ≠ 0 := fun h => by simp [h] at hre
  have hint : ∀ t : ℝ, cexp (-(I * ((t ^ 2 * ⟪p, f⟫_ℝ : ℝ) : ℂ))) *
      gau r P R (a • p) (-(2 * t) • p) =
      r⁻¹ * cexp (-D * (t : ℂ) ^ 2 + (-2 * I * a * (cv p ⬝ᵥ P⁻¹ *ᵥ cv p)) * t +
        -(I / 2 * (a : ℂ) ^ 2 * (cv p ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv p))) := fun t => by
    rw [gau, mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [cv_smul, cv_smul, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hD, cv_dotProduct_cv]
    push_cast
    ring
  rw [amp, integral_congr_ae (Eventually.of_forall hint), integral_const_mul,
    integral_cexp_quadratic (by simpa using hre), neg_neg]
  congr 3
  field_simp
  ring_nf
  rw [I_sq]; ring

/-! ## 3. The return map -/

/-- `λ = 2ip - f`. -/
def lamV (p f : Pos d) : Fin d → ℂ := (2 * I) • cv p - cv f

/-- `μ = im - n`. -/
def muV (m n : Pos d) : Fin d → ℂ := I • cv m - cv n

/-- `D₀ = 2|p|² + ip·f`. -/
def ampD (p f : Pos d) : ℂ := 2 * (cv p ⬝ᵥ cv p) + I * (cv p ⬝ᵥ cv f)

theorem lamV_dotProduct_self (p f : Pos d) : lamV p f ⬝ᵥ cv p = I * ampD p f := by
  rw [lamV, ampD, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (cv f)]
  linear_combination -(cv p ⬝ᵥ cv f) * I_sq

theorem ampD_re (p f : Pos d) : (ampD p f).re = 2 * ‖p‖ ^ 2 := by
  rw [ampD, cv_dotProduct_self, cv_dotProduct_cv, Complex.add_re, Complex.re_mul_ofReal]
  simp

theorem ampD_re_pos {p : Pos d} (hp : p ≠ 0) (f : Pos d) : 0 < (ampD p f).re := by
  have := norm_pos_iff.2 hp
  rw [ampD_re]; positivity

theorem ampD_ne_zero {p : Pos d} (hp : p ≠ 0) (f : Pos d) : ampD p f ≠ 0 := fun h => by
  simpa [h] using ampD_re_pos hp f

section shear

variable {M : Phase d →L[ℝ] Phase d} {p f m n : Pos d} {s : ℝ}

/-- `1 + s X`, `Xa = ω(Y,a)X + ω(X,a)Y`, is symplectic. -/
theorem isSympl_shear {X Y : Phase d} (hXY : omega X Y = 0)
    (hM : ∀ a, M a = a + s • (omega Y a • X + omega X a • Y)) : IsSympl M := fun u v => by
  have h1 : omega Y X = 0 := by rw [Dyn.omega_antisymm, hXY, neg_zero]
  rw [hM, hM]
  simp only [Dyn.omega_add_left, Dyn.omega_add_right, Dyn.omega_smul_left, Dyn.omega_smul_right,
    Dyn.omega_self, hXY, h1]
  rw [Dyn.omega_antisymm u X, Dyn.omega_antisymm u Y]
  ring

theorem cornerP_shear
    (hM : ∀ a, M a = a + s • (omega (m, n) a • ((2 : ℝ) • p, f) +
      omega ((2 : ℝ) • p, f) a • (m, n))) :
    cornerP M = segP (cv p) (cv m) (lamV p f) (muV m n) s := by
  ext j k
  simp only [cornerP, hM, segP, lamV, muV, omega, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply]
  by_cases h : j = k
  · subst h
    simp [EuclideanSpace.inner_single_right]
    ring
  · simp [EuclideanSpace.inner_single_right, h]
    ring

theorem imPart_cornerP_shear
    (hM : ∀ a, M a = a + s • (omega (m, n) a • ((2 : ℝ) • p, f) +
      omega ((2 : ℝ) • p, f) a • (m, n))) :
    imPart (cornerP M) = segB (cv p) (cv m) s := by
  ext j k
  have h1 : (cornerP M j k).im = (M (0, eb k)).1 j := by simp [cornerP]
  rw [imPart_apply, h1]
  simp [hM, segB, omega, vecMulVec_apply, EuclideanSpace.inner_single_right]
  ring

theorem cornerR_shear
    (hM : ∀ a, M a = a + s • (omega (m, n) a • ((2 : ℝ) • p, f) +
      omega ((2 : ℝ) • p, f) a • (m, n))) :
    cornerR M = I • 1 + (s : ℂ) • (vecMulVec (cv f) (muV m n) + vecMulVec (cv n) (lamV p f)) := by
  ext j k
  simp only [cornerR, hM, lamV, muV, omega, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply]
  by_cases h : j = k
  · subst h
    simp [EuclideanSpace.inner_single_right]
    ring
  · simp [EuclideanSpace.inner_single_right, h]
    ring

/-- The integral for `P_s`, `R_s`: it depends on `s` only through `r⁻¹ (π/D)^{1/2}`,
`D = D₀/det P_s`. -/
theorem amp_shear (hp : p ≠ 0) (hXY : omega ((2 : ℝ) • p, f) (m, n) = 0)
    (hM : ∀ a, M a = a + s • (omega (m, n) a • ((2 : ℝ) • p, f) +
      omega ((2 : ℝ) • p, f) a • (m, n))) (r : ℂ) (a : ℝ) :
    0 < (ampD p f / (cornerP M).det).re ∧
    amp p f (gau r (cornerP M) (cornerR M) (a • p)) =
      r⁻¹ * ((Real.pi / (ampD p f / (cornerP M).det)) ^ (1 / 2 : ℂ) *
        cexp (-(a : ℂ) ^ 2 * ((cv p ⬝ᵥ cv p) ^ 2 / ampD p f))) := by
  have hL := (isSympl_shear hXY hM).isLagr
  have hu := hL.isUnit
  have hXY' : 2 * (cv p ⬝ᵥ cv n) = cv f ⬝ᵥ cv m := by
    rw [cv_dotProduct_cv, cv_dotProduct_cv]
    simp only [omega, real_inner_smul_left] at hXY
    exact_mod_cast sub_eq_zero.1 hXY
  have h : lamV p f ⬝ᵥ cv m = 2 * (muV m n ⬝ᵥ cv p) := by
    simp only [lamV, muV, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (cv n), dotProduct_comm (cv m)]
    linear_combination hXY'
  have hα : lamV p f ⬝ᵥ cv p ≠ 0 := by
    rw [lamV_dotProduct_self]; exact mul_ne_zero I_ne_zero (ampD_ne_zero hp f)
  have hP := cornerP_shear hM
  obtain ⟨a1, a2⟩ := amp_algebra (cv p) (cv m) (lamV p f) (muV m n) s h hα (hP ▸ hu)
  rw [← hP] at a1 a2
  rw [← imPart_cornerP_shear hM] at a2
  set P := cornerP M with hPdef
  set v := P⁻¹ *ᵥ cv p with hv
  have hPv : P *ᵥ v = cv p := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hD0 := ampD_ne_zero hp f
  have hdet := hu.ne_zero
  rw [lamV_dotProduct_self] at a1 a2
  have hD : ampD p f / P.det = I * (cv p ⬝ᵥ cv f) - 2 * I * (cv p ⬝ᵥ cornerR M *ᵥ P⁻¹ *ᵥ cv p) := by
    have h1 : cv p ⬝ᵥ cornerR M *ᵥ v = I * (cv p ⬝ᵥ v) +
        s * ((muV m n ⬝ᵥ v) * (cv p ⬝ᵥ cv f) + (lamV p f ⬝ᵥ v) * (cv p ⬝ᵥ cv n)) := by
      rw [cornerR_shear hM]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_eq,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h2 : cv f ⬝ᵥ cv p = cv f ⬝ᵥ v + 2 * s * (muV m n ⬝ᵥ v) * (cv f ⬝ᵥ cv p) +
        s * (lamV p f ⬝ᵥ v) * (cv f ⬝ᵥ cv m) := by
      conv_lhs => rw [← hPv, hP, mulVec_segP]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h3 : lamV p f ⬝ᵥ v = 2 * I * (cv p ⬝ᵥ v) - cv f ⬝ᵥ v := by
      simp only [lamV, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have h4 : ampD p f / P.det = -I * (lamV p f ⬝ᵥ v) := by
      rw [div_eq_iff hdet]
      linear_combination I * a1 + ampD p f * I_sq
    rw [h4, h1, dotProduct_comm (cv p) (cv f)]
    linear_combination -I * h3 - I * h2 + I * s * (lamV p f ⬝ᵥ v) * hXY'
  obtain ⟨b1, b2⟩ := amp_gau hL hp f hD r a
  refine ⟨b1, b2.trans ?_⟩
  rw [← hv] at b2 ⊢
  congr 4
  have hx : lamV p f ⬝ᵥ v = I * ampD p f / P.det := by rw [eq_div_iff hdet, ← a1, mul_comm]
  rw [hx] at a2
  field_simp at a2 ⊢
  linear_combination a2

end shear

/-- `returnPath` in the normal form of the return map. -/
theorem returnPath_apply {z Y : Phase d} (h : ∀ a, linFlow W (period W z) z a =
    a + omega Y a • hamField W z + omega (hamField W z) a • Y) (s : ℝ) (a : Phase d) :
    returnPath W z s a = a + s • (omega Y a • hamField W z + omega (hamField W z) a • Y) := by
  have h1 : returnPath W z s a = a + s • (linFlow W (period W z) z a - a) := rfl
  rw [h1, h, add_assoc, add_sub_cancel_left]

/-- AMP.  The integral over the time does not see the return map, except for the root: if `r` is the
continuous root of `det P_s` along `1 + s(dΦ^τ(z) - 1)`, `r(0) = 1`, then the integral for the
Gaussian with the data `r(s), P_s, R_s` is the one for `s = 0`. -/
theorem amp_return (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) {r : ℝ → ℂ}
    (hr : IsRootAlong (returnPath W z) r) (s u : ℝ) :
    amp z.2 (gradient W z.1) (gau (r s) (cornerP (returnPath W z s)) (cornerR (returnPath W z s))
      ((u / ‖z.2‖) • z.2)) =
    amp z.2 (gradient W z.1) (gau 1 1 (I • 1) ((u / ‖z.2‖) • z.2)) := by
  have hp : z.2 ≠ 0 := fun h => by
    have h1 : ‖z.2‖ ^ 2 = W z.1 := hz.closed.1
    have h2 := hW.pos z.1
    rw [← h1, h] at h2
    simp at h2
  obtain ⟨⟨m, n⟩, hXY, hY⟩ := hz.form
  have key := fun s r => amp_shear (s := s) hp hXY (returnPath_apply hY s) r (u / ‖z.2‖)
  have h0 : returnPath W z 0 = 1 := ContinuousLinearMap.ext fun a => by
    rw [returnPath_apply hY, zero_smul, add_zero]; rfl
  have hD0 := ampD_ne_zero hp (gradient W z.1)
  have hdet : ∀ s, (cornerP (returnPath W z s)).det = r s ^ 2 := fun s => (hr.sq s).symm
  have hr0 : ∀ s, r s ≠ 0 := fun s h => by simpa [hdet, h] using (key s 1).1
  have hroot : (fun s => (r s)⁻¹ *
      (Real.pi / (ampD z.2 (gradient W z.1) / r s ^ 2)) ^ (1 / 2 : ℂ)) =
        fun _ => (Real.pi / ampD z.2 (gradient W z.1)) ^ (1 / 2 : ℂ) := by
    have hsq : ∀ x : ℂ, (x ^ (1 / 2 : ℂ)) ^ 2 = x := fun x => by
      rw [one_div]; exact Complex.cpow_ofNat_inv_pow x 2
    refine root_unique (D := fun _ => Real.pi / ampD z.2 (gradient W z.1))
      (fun _ => div_ne_zero (by simp) hD0) ?_ continuous_const (fun s => ?_)
      (fun _ => hsq _) (t₀ := 0) (by simp [hr.start])
    · refine (hr.continuous.inv₀ hr0).mul (Continuous.cpow ?_ continuous_const fun s => ?_)
      · exact continuous_const.div (continuous_const.div (hr.continuous.pow 2)
          fun s => pow_ne_zero 2 (hr0 s)) fun s => div_ne_zero hD0 (pow_ne_zero 2 (hr0 s))
      · exact Or.inl (re_div_pos Real.pi_pos (hdet s ▸ (key s 1).1))
    · rw [mul_pow, hsq]
      have := hr0 s
      field_simp
  have k1 := (key s (r s)).2
  have k0 := (key 0 1).2
  rw [h0, cornerP_one, cornerR_one, Matrix.det_one, div_one] at k0
  rw [k1, k0, hdet, ← mul_assoc, congrFun hroot s, inv_one, one_mul]

/-- AMP.  The integral over `u` of the integrals over the time for the Gaussians
`e^{iu p·y/|p| - |y|²/2}` is `π/|p|`; it converges absolutely. -/
theorem amp_total {p f : Pos d} (hp : p ≠ 0) :
    Integrable (fun u : ℝ => amp p f (gau 1 1 (I • 1) ((u / ‖p‖) • p))) ∧
    ∫ u : ℝ, amp p f (gau 1 1 (I • 1) ((u / ‖p‖) • p)) = (Real.pi / ‖p‖ : ℝ) := by
  have hn := norm_pos_iff.2 hp
  have hD0 := ampD_ne_zero hp f
  have hre := ampD_re_pos hp f
  set c : ℂ := (‖p‖ : ℂ) ^ 2 / ampD p f with hc
  have hcre : 0 < c.re := by
    rw [hc, ← Complex.ofReal_pow]
    exact re_div_pos (pow_pos hn 2) hre
  have h1 : ∀ u : ℝ, amp p f (gau 1 1 (I • 1) ((u / ‖p‖) • p)) =
      (Real.pi / ampD p f) ^ (1 / 2 : ℂ) * cexp (-c * (u : ℂ) ^ 2) := fun u => by
    have h := (amp_shear (M := 1) (s := 0) (m := 0) (n := 0) hp (by simp [omega])
      (fun a => by simp) 1 (u / ‖p‖) (f := f)).2
    rw [cornerP_one, cornerR_one, Matrix.det_one, div_one, inv_one, one_mul] at h
    rw [h, cv_dotProduct_self, hc]
    congr 2
    have : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  simp only [h1]
  refine ⟨(integrable_cexp_neg_mul_sq hcre).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gaussian_complex hcre]
  have h2 : (Real.pi : ℂ) / c = ((Real.pi / ‖p‖) ^ 2 : ℝ) * (Real.pi / ampD p f)⁻¹ := by
    rw [hc]
    push_cast
    have : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (Real.pi : ℂ) ≠ 0 := by simp
    field_simp
  have h3 : (Real.pi / ampD p f).arg ≠ Real.pi := fun h => by
    have h4 := re_div_pos Real.pi_pos hre
    linarith [(Complex.arg_eq_pi_iff.1 h).1]
  have h5 : (Real.pi / ampD p f) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => div_ne_zero (by simp) hD0 h.1
  rw [h2, Complex.ofReal_mul_cpow (by positivity), Complex.inv_cpow _ _ h3, mul_left_comm,
    mul_inv_cancel₀ h5, mul_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

end Ret

end NextOrder
