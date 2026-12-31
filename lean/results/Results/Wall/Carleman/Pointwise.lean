import Results.Wall.Carleman.Weight
import Results.Wall.PairDeriv

/-! Pointwise identities and inequalities (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Carl

variable {n : ℕ} {ρ r₀ δ : ℝ}

/-! ### The conjugation -/

/-- `e^{τφ} P̃ e^{-τφ} = 𝔖 + 𝔄` at one point: `F` is `e^{τφ}/|x|`, `p = ∂φ`, `dp = ∂²φ`. -/
theorem conj_id (F r2 τ : ℝ) (x : Fin 3 → ℝ) (hr : r2 ≠ 0) (hx : ∑ a, x a ^ 2 = r2)
    (p dp : Fin (n + 2) → Fin 3 → ℝ) (u : ℂ) (d dd : Fin (n + 2) → Fin 3 → ℂ)
    (gg : Fin (n + 2) → Fin 3 → ℝ) (hg : ∀ j a, gg j a = τ * p j a - d0 j * x a * r2⁻¹)
    (wd wdd : Fin (n + 2) → Fin 3 → ℂ)
    (hwd : ∀ j a, wd j a = F * d j a + (F * gg j a : ℝ) * u)
    (hwdd : ∀ j a, wdd j a = F * dd j a + (F * gg j a : ℝ) * d j a + (F * gg j a : ℝ) * d j a
      + (F * (gg j a ^ 2 + (τ * dp j a - d0 j * (r2⁻¹ - 2 * x a ^ 2 / r2 ^ 2))) : ℝ) * u) :
    -(∑ j, ∑ a, ((d0 j * (2 * x a) : ℝ) * wd j a + (wt j * r2 : ℝ) * wdd j a))
      - (τ ^ 2 * (∑ j, wt j * r2 * ∑ a, p j a ^ 2) : ℝ) * (F * u)
      + τ * (2 * (∑ j, ∑ a, (wt j * r2 * p j a : ℝ) * wd j a)
        + (2 * (∑ a, x a * p 0 a) + ∑ j, wt j * r2 * ∑ a, dp j a : ℝ) * (F * u))
      - 2 * (F * u)
      = (F * r2 : ℝ) * -(∑ j, ∑ a, (wt j : ℂ) * dd j a) := by
  have key : ∀ j a,
      -((d0 j * (2 * x a) : ℝ) * wd j a + (wt j * r2 : ℝ) * wdd j a)
      - (τ ^ 2 * (wt j * r2 * p j a ^ 2) : ℝ) * (F * u)
      + τ * (2 * ((wt j * r2 * p j a : ℝ) * wd j a)
        + (2 * (d0 j * x a * p j a) + wt j * r2 * dp j a : ℝ) * (F * u))
      - (d0 j * (2 * x a ^ 2 / r2) : ℝ) * (F * u)
      = (F * r2 : ℝ) * -((wt j : ℂ) * dd j a)
        + (d0 j * (1 - 3 * x a ^ 2 / r2) : ℝ) * (F * u) := by
    intro j a
    have hr' : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    rw [hwd, hwdd, hg]
    by_cases hj : j = 0
    · subst hj
      have h1 : wt (0 : Fin (n + 2)) = 1 := rfl
      have h2 : d0 (0 : Fin (n + 2)) = 1 := by simp [d0]
      rw [h1, h2]
      push_cast
      field_simp
      ring
    · have h2 : d0 j = 0 := by simp [d0, hj]
      rw [h2]
      push_cast
      ring
  have h3 : ∑ j : Fin (n + 2), ∑ a, (d0 j * (1 - 3 * x a ^ 2 / r2) : ℝ) * (F * u) = 0 := by
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [d0, hj]) (by simp), ← Finset.sum_mul,
      ← Complex.ofReal_sum]
    have : ∑ a, d0 (0 : Fin (n + 2)) * (1 - 3 * x a ^ 2 / r2) = 0 := by
      have h2 : d0 (0 : Fin (n + 2)) = 1 := by simp [d0]
      simp only [h2, one_mul, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hx]
      rw [mul_div_cancel_right₀ _ hr]
      simp
    rw [this]
    simp
  have h4 : ∑ j : Fin (n + 2), ∑ a, (d0 j * (2 * x a ^ 2 / r2) : ℝ) * (F * u) = 2 * (F * u) := by
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [d0, hj]) (by simp), ← Finset.sum_mul,
      ← Complex.ofReal_sum]
    have : ∑ a, d0 (0 : Fin (n + 2)) * (2 * x a ^ 2 / r2) = 2 := by
      have h2 : d0 (0 : Fin (n + 2)) = 1 := by simp [d0]
      simp only [h2, one_mul, ← Finset.sum_div, ← Finset.mul_sum, hx]
      rw [mul_div_cancel_right₀ _ hr]
    rw [this]
    simp
  have h5 : ∑ j : Fin (n + 2), ∑ a, ((d0 j * x a * p j a : ℝ) : ℂ)
      = ∑ a, ((x a * p 0 a : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [d0, hj]) (by simp)]
    simp [d0]
  have key2 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => key j a
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at key2
  rw [h3, add_zero, h4] at key2
  have e1 : ((τ ^ 2 * (∑ j : Fin (n + 2), wt j * r2 * ∑ a, p j a ^ 2) : ℝ) : ℂ) * (F * u)
      = ∑ j : Fin (n + 2), ∑ a, (τ ^ 2 * (wt j * r2 * p j a ^ 2) : ℝ) * (F * u) := by
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
  have e2 : (τ : ℂ) * (2 * (∑ j, ∑ a, (wt j * r2 * p j a : ℝ) * wd j a)
        + (2 * (∑ a, x a * p 0 a) + ∑ j, wt j * r2 * ∑ a, dp j a : ℝ) * (F * u))
      = ∑ j, ∑ a, τ * (2 * ((wt j * r2 * p j a : ℝ) * wd j a)
        + (2 * (d0 j * x a * p j a) + wt j * r2 * dp j a : ℝ) * (F * u)) := by
    have e3 : ((2 * (∑ a, x a * p 0 a) + ∑ j, wt j * r2 * ∑ a, dp j a : ℝ) : ℂ)
        = ∑ j : Fin (n + 2), ∑ a, ((2 * (d0 j * x a * p j a) + wt j * r2 * dp j a : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, ← h5]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [e3]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [e1, e2]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum] at key2 ⊢
  exact key2

/-! ### The factor `h` -/

/-- Upper bound for the square of a product derivative. -/
theorem le_h (h η q : ℝ) (ξ w : ℂ) (hq : 0 < q) (h1 : h ^ 2 ≤ 1) :
    ‖(h : ℂ) * ξ + (η : ℂ) * w‖ ^ 2
      ≤ h ^ 2 * ‖ξ‖ ^ 2 + q * ‖ξ‖ ^ 2 + (1 + 1 / q) * η ^ 2 * ‖w‖ ^ 2 := by
  have t := norm_add_le ((h : ℂ) * ξ) ((η : ℂ) * w)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real] at t
  have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  refine t2.trans ?_
  have a1 : ‖h‖ ^ 2 = h ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have a2 : ‖η‖ ^ 2 = η ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have key : 2 * (‖h‖ * ‖ξ‖) * (‖η‖ * ‖w‖) ≤ q * ‖ξ‖ ^ 2 + η ^ 2 * ‖w‖ ^ 2 / q := by
    have s := sq_nonneg (q * ‖ξ‖ - ‖h‖ * ‖η‖ * ‖w‖)
    have hb : (‖h‖ * ‖η‖ * ‖w‖) ^ 2 ≤ η ^ 2 * ‖w‖ ^ 2 := by
      rw [mul_pow, mul_pow, a1, a2, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) h1
    have e : q * ‖ξ‖ ^ 2 + η ^ 2 * ‖w‖ ^ 2 / q
        = (q ^ 2 * ‖ξ‖ ^ 2 + η ^ 2 * ‖w‖ ^ 2) / q := by field_simp
    rw [e, le_div_iff₀ hq]
    nlinarith
  have e : (‖h‖ * ‖ξ‖ + ‖η‖ * ‖w‖) ^ 2
      = h ^ 2 * ‖ξ‖ ^ 2 + 2 * (‖h‖ * ‖ξ‖) * (‖η‖ * ‖w‖) + η ^ 2 * ‖w‖ ^ 2 := by
    rw [← a1, ← a2]; ring
  have e2 : (1 + 1 / q) * η ^ 2 * ‖w‖ ^ 2 = η ^ 2 * ‖w‖ ^ 2 + η ^ 2 * ‖w‖ ^ 2 / q := by ring
  rw [e, e2]
  linarith

/-- Lower bound for the square of a product derivative. -/
theorem ge_h (h η : ℝ) (ξ w : ℂ) (h1 : 3 / 4 ≤ h ^ 2) :
    ‖ξ‖ ^ 2 ≤ 3 * ‖(h : ℂ) * ξ + (η : ℂ) * w‖ ^ 2 + 3 * (η ^ 2 * ‖w‖ ^ 2) := by
  have t := norm_sub_le ((h : ℂ) * ξ + (η : ℂ) * w) ((η : ℂ) * w)
  rw [add_sub_cancel_right, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real] at t
  have t2 := pow_le_pow_left₀ (by positivity) t 2
  have a1 : ‖h‖ ^ 2 = h ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have a2 : ‖η‖ ^ 2 = η ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [mul_pow, a1] at t2
  have t3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ξ‖)
  have s := sq_nonneg (‖(h : ℂ) * ξ + (η : ℂ) * w‖ - ‖η‖ * ‖w‖)
  have e : (‖η‖ * ‖w‖) ^ 2 = η ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, a2]
  nlinarith

/-! ### Derivatives of cut functions in `(c, y)` -/

/-- `(c, spectator)`-derivatives of a cut-off function of `(x, ℓ)`. -/
theorem pd_cutF_succ (G : 0 < ρ) {f : E3 × ℝ → ℝ} (hf : Differentiable ℝ f)
    (j : Fin (n + 1)) (a : Fin 3) (z : Pos (n + 2)) :
    pd (cutF ρ f) j.succ a z
      = (bump : E3 → ℝ) (z 0) * fderiv ℝ f (sx (z 0), ell ρ z) (0, 1)
        * pd (ell ρ) j.succ a z := by
  set V : Pos (n + 2) := Pi.single j.succ (EuclideanSpace.single a 1) with hV
  have hV0 : V 0 = 0 := Pi.single_eq_of_ne (M := fun _ : Fin (n + 2) => E3)
    (Fin.succ_ne_zero j).symm _
  have hz : HasFDerivAt (fun y : Pos (n + 2) => y 0) (p0 n) z := (p0 n).hasFDerivAt
  have hbd : Differentiable ℝ (bump : E3 → ℝ) :=
    (bump.contDiff (n := 1)).differentiable (by simp)
  have hk : HasFDerivAt (fun y : Pos (n + 2) => (bump : E3 → ℝ) (y 0))
      ((fderiv ℝ (bump : E3 → ℝ) (z 0)).comp (p0 n)) z := by
    have := HasFDerivAt.comp (g := (bump : E3 → ℝ)) (f := fun y : Pos (n + 2) => y 0) z
      (hbd (z 0)).hasFDerivAt hz
    exact this
  have hsx : Differentiable ℝ sx := hbd.smul differentiable_id
  have hs : HasFDerivAt (fun y : Pos (n + 2) => sx (y 0))
      ((fderiv ℝ sx (z 0)).comp (p0 n)) z := by
    have := HasFDerivAt.comp (g := sx) (f := fun y : Pos (n + 2) => y 0) z
      (hsx (z 0)).hasFDerivAt hz
    exact this
  have hl : HasFDerivAt (ell ρ : Pos (n + 2) → ℝ) (fderiv ℝ (ell ρ) z) z :=
    (((sb_ell G).1.differentiable (by simp)) z).hasFDerivAt
  have hm := (hf _).hasFDerivAt.comp z (hs.prodMk hl)
  have h := hk.fun_mul hm
  have e : (cutF ρ f : Pos (n + 2) → ℝ) = fun y => (bump : E3 → ℝ) (y 0)
      * (f ∘ fun y => (sx (y 0), ell ρ y)) y := rfl
  have hp : p0 n V = 0 := hV0
  unfold pd
  rw [← hV, e, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, hp, map_zero, smul_eq_mul, mul_zero, add_zero]
  have e2 : ((0 : E3), fderiv ℝ (ell ρ) z V) = (fderiv ℝ (ell ρ) z V) • ((0 : E3), (1 : ℝ)) := by
    ext <;> simp
  rw [e2, map_smul, smul_eq_mul]
  ring

/-- Far spectators do not enter `ℓ`. -/
theorem pd_ell_far (hρ : 0 < ρ) {z : Pos (n + 2)} {b : Fin n} (hb : 6 * ρ ≤ ‖spec z b‖)
    (a : Fin 3) : pd (ell ρ) b.succ.succ a z = 0 := by
  have h := pd_ell (ρ := ρ) b.succ a z
  rw [gl_succ, grad3_chi_zero hρ hb] at h
  simp only [neg_zero, smul_zero, PiLp.zero_apply, mul_eq_zero] at h
  exact h.resolve_left (wt_pos _).ne'

end Results.Wall.Carl
