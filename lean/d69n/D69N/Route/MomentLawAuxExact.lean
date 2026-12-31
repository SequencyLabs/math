/-
D69N formalization, the route to `WitnessHartree`: exact identities for the moments of the localised
piece of the stretched dimer, used in node C6b.  Everything in this file is proved.
-/
module

public import D69N.Route.MomentLawAuxNewton

/-!
# Exact identities for the moments of the localised piece

* `C6b.rW`, `C6b.rU`, `C6b.rD`: the real functions `w_W`, `w_U` and `w_U(X,Y) - w_U(Y,X)`, with
  their parities and weighted integrability (from Q1).
* `C6b.Loc C₀ b ψ ξ ρ κ δ`: what C6a says about the piece `ψ = κ p + ξ`.
* `C6b.first_moment`: the local equation tested with the solution `k` of `T k = O p`:
  `⟨O p, e⟩ + |κ|² ⟨𝒱 k, p⟩ + ⟨𝒱 k, e⟩ - δ ⟨k, e⟩` is exponentially small, `e = Re(κ̄ ξ)`.
* `C6b.moment_eq`: the identity for `∫ O |ψ|²`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C6b

open ResponseProps

/-! ## The responses as real functions -/

/-- The real part of `w_W`. -/
noncomputable def rW (x : Pos 2) : ℝ := (w_W.ψ x).re

/-- The real part of `w_U`. -/
noncomputable def rU (x : Pos 2) : ℝ := (w_U.ψ x).re

/-- `w_U(X,Y) - w_U(Y,X)`. -/
noncomputable def rD (x : Pos 2) : ℝ := rU x - rU (x ∘ Equiv.swap 0 1)

theorem ae_swap {p : Pos 2 → Prop} (h : ∀ᵐ x, p x) : ∀ᵐ x : Pos 2, p (x ∘ Equiv.swap 0 1) :=
  (measurePreserving_comp_perm (Equiv.swap (0 : Fin 2) 1)).quasiMeasurePreserving.ae h

theorem responses : Q1c_DimerResponses := Q1_Response_holds.2.2.1

theorem w_W_eq : ∀ᵐ x, w_W.ψ x = (rW x : ℂ) :=
  responses.2.2.1.mono fun _ hx => Complex.ext rfl hx.1

theorem w_U_eq : ∀ᵐ x, w_U.ψ x = (rU x : ℂ) :=
  responses.2.2.1.mono fun _ hx => Complex.ext rfl hx.2

theorem rW_odd (i : Fin 2) : ∀ᵐ x, rW (negAt i x) = -rW x :=
  (responses.2.2.2.1 i).mono fun x hx => by rw [rW, hx, Complex.neg_re, rW]

theorem rU_odd : ∀ᵐ x, rU (negAt 1 x) = -rU x :=
  responses.2.2.2.2.2.1.mono fun x hx => by rw [rU, hx, Complex.neg_re, rU]

/-- `w_U(Y,X)` is even in `Y`. -/
theorem rU_swap_even : ∀ᵐ x : Pos 2, rU (negAt 1 x ∘ Equiv.swap 0 1) = rU (x ∘ Equiv.swap 0 1) := by
  filter_upwards [ae_swap responses.2.2.2.2.1] with x hx
  have e : negAt 1 x ∘ Equiv.swap 0 1 = negAt 0 (x ∘ Equiv.swap 0 1) := by
    funext j
    fin_cases j <;> simp [negAt]
  rw [e, rU, hx, rU]

theorem memLp_swap {f : Pos 2 → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x => f (x ∘ Equiv.swap 0 1)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_comp_perm (Equiv.swap (0 : Fin 2) 1))

theorem memLp_rW : MemLp rW 2 volume := w_W.ψ_memLp.re

theorem memLp_rU : MemLp rU 2 volume := w_U.ψ_memLp.re

theorem memLp_rD : MemLp rD 2 volume := memLp_rU.sub (memLp_swap memLp_rU)

theorem memLp_sq_rW : MemLp (fun x : Pos 2 => ‖x 0‖ ^ 2 * rW x) 2 volume :=
  CertPos.memLp_re_weight (responses.2.2.2.2.2.2 0 2 le_rfl).1

theorem memLp_sq_rU (i : Fin 2) : MemLp (fun x : Pos 2 => ‖x i‖ ^ 2 * rU x) 2 volume := by
  refine (responses.2.2.2.2.2.2 i 2 le_rfl).2.re.ae_eq (.of_forall fun x => ?_)
  exact Complex.re_ofReal_mul _ _

theorem memLp_sq_rD : MemLp (fun x : Pos 2 => ‖x 0‖ ^ 2 * rD x) 2 volume := by
  refine ((memLp_sq_rU 0).sub (memLp_swap (memLp_sq_rU 1))).ae_eq (.of_forall fun x => ?_)
  simp only [Pi.sub_apply, rD, Function.comp_apply, Equiv.swap_apply_right]
  ring

/-- `O f ∈ L²` if `f`, `|X|² f ∈ L²`. -/
theorem Obs.memLp_mul {O K : E3 → ℝ} {k : H1Fun 2} (h : Obs O K k) {f : Pos 2 → ℝ}
    (h0 : MemLp f 2 volume) (h2 : MemLp (fun x : Pos 2 => ‖x 0‖ ^ 2 * f x) 2 volume) :
    MemLp (fun x : Pos 2 => O (x 0) * f x) 2 volume := by
  refine (h0.abs.add h2.abs).mono' ((h.measO.comp measurable_X).aestronglyMeasurable.mul
    h0.aestronglyMeasurable) (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.abs_apply]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x 0‖)]
  have := mul_le_mul_of_nonneg_right (h.leO (x 0)) (abs_nonneg (f x))
  linarith

/-- The second-order response `L⁻³ w_W + L⁻⁴ (w_U(X,Y) - w_U(Y,X))`. -/
noncomputable def wr (L : ℝ) (x : Pos 2) : ℝ := rW x / L ^ 3 + rD x / L ^ 4

theorem memLp_wr (L : ℝ) : MemLp (wr L) 2 volume :=
  ((memLp_rW.const_mul (1 / L ^ 3)).add (memLp_rD.const_mul (1 / L ^ 4))).ae_eq
    (.of_forall fun x => by
      simp only [Pi.add_apply, wr]
      ring)

theorem memLp_sq_wr (L : ℝ) : MemLp (fun x : Pos 2 => ‖x 0‖ ^ 2 * wr L x) 2 volume :=
  ((memLp_sq_rW.const_mul (1 / L ^ 3)).add (memLp_sq_rD.const_mul (1 / L ^ 4))).ae_eq
    (.of_forall fun x => by
      simp only [Pi.add_apply, wr]
      ring)

/-! ## The localised piece -/

/-- The information about the localised piece `ψ = κ p + ξ` of the stretched dimer at distance
`L = b⁸` that C6a provides, with `ρ = ξ + κ (L⁻³ w_W + L⁻⁴ (w_U(X,Y) - w_U(Y,X)))` and `δ` the
energy shift. -/
structure Loc (C₀ : ℝ) (b : ℕ) (ψ ξ ρ : H1Fun 2) (κ : ℂ) (δ : ℝ) : Prop where
  /-- `ψ` lives in the balls. -/
  supp : ∀ x : Pos 2, ¬(‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b) → ψ.ψ x = 0
  /-- `ψ = κ p + ξ`. -/
  dec : ∀ x, ψ.ψ x = κ * (pairGs x : ℂ) + ξ.ψ x
  /-- The local equation. -/
  eqn : ∀ h : H1Fun 2, ‖bform (fun x => pairPot x + dimInt b ((b : ℝ) ^ 8) x - δ) h ψ‖
    ≤ C₀ * Real.exp (-(b : ℝ) / C₀) * h.h1N
  /-- `|κ|² = 1 + O(L⁻⁶)`. -/
  kap : |‖κ‖ ^ 2 - 1| ≤ C₀ / ((b : ℝ) ^ 8) ^ 6
  /-- `δ = O(L⁻⁶)`. -/
  del : |δ| ≤ C₀ / ((b : ℝ) ^ 8) ^ 6
  /-- `ξ = O(L⁻³)`. -/
  xi : ξ.h1N ≤ C₀ / ((b : ℝ) ^ 8) ^ 3
  /-- The definition of `ρ`. -/
  rhoe : ∀ x, ρ.ψ x = ξ.ψ x + κ * (((1 / ((b : ℝ) ^ 8) ^ 3 : ℝ) : ℂ) * w_W.ψ x
      + ((1 / ((b : ℝ) ^ 8) ^ 4 : ℝ) : ℂ) * (w_U.ψ x - w_U.ψ (x ∘ Equiv.swap 0 1)))
  /-- `ρ = O(L⁻⁵)`. -/
  rho : ρ.h1N ≤ C₀ / ((b : ℝ) ^ 8) ^ 5

/-- `Re(κ̄ f)`. -/
noncomputable def reK (κ : ℂ) (f : H1Fun 2) (x : Pos 2) : ℝ := (conj κ * f.ψ x).re

theorem memLp_reK (κ : ℂ) (f : H1Fun 2) : MemLp (reK κ f) 2 volume :=
  (f.ψ_memLp.const_mul (conj κ)).re

theorem abs_reK_le (κ : ℂ) (f : H1Fun 2) (x : Pos 2) : |reK κ f x| ≤ ‖κ‖ * ‖f.ψ x‖ := by
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_conj]

theorem nrm_reK_le (κ : ℂ) (f : H1Fun 2) : nrm (reK κ f) ≤ ‖κ‖ * f.h1N := by
  have h1 : MemLp (fun x => ‖κ‖ * ‖f.ψ x‖) 2 volume := f.ψ_memLp.norm.const_mul _
  refine (nrm_mono h1 (abs_reK_le κ f)).trans ?_
  rw [nrm_const_mul, abs_of_nonneg (norm_nonneg κ), nrm_norm f.ψ_memLp]
  exact mul_le_mul_of_nonneg_left (nrm_le_h1N f) (norm_nonneg κ)

variable {C₀ : ℝ} {b : ℕ} {ψ ξ ρ : H1Fun 2} {κ : ℂ} {δ : ℝ}

theorem conj_mul_kap (κ : ℂ) : conj κ * κ = ((‖κ‖ ^ 2 : ℝ) : ℂ) := conj_mul_self_eq κ

theorem Loc.re_psi (h : Loc C₀ b ψ ξ ρ κ δ) (x : Pos 2) :
    reK κ ψ x = ‖κ‖ ^ 2 * pairGs x + reK κ ξ x := by
  rw [reK, reK, h.dec, mul_add, ← mul_assoc, conj_mul_kap, ← Complex.ofReal_mul, Complex.add_re,
    Complex.ofReal_re]

/-- `Re(κ̄ ρ) = Re(κ̄ ξ) + |κ|² w`. -/
theorem Loc.re_xi (h : Loc C₀ b ψ ξ ρ κ δ) (x : Pos 2) :
    reK κ ξ x = reK κ ρ x - ‖κ‖ ^ 2 * wr ((b : ℝ) ^ 8) x := by
  have e : (((1 / ((b : ℝ) ^ 8) ^ 3 : ℝ) : ℂ) * w_W.ψ x
      + ((1 / ((b : ℝ) ^ 8) ^ 4 : ℝ) : ℂ) * (w_U.ψ x - w_U.ψ (x ∘ Equiv.swap 0 1))).re
      = wr ((b : ℝ) ^ 8) x := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, wr, rD, rW,
      rU, rU]
    ring
  rw [reK, reK, h.rhoe, mul_add, ← mul_assoc, conj_mul_kap, Complex.add_re, Complex.re_ofReal_mul,
    e]
  ring

theorem memLp_kr {O K : E3 → ℝ} {k : H1Fun 2} (hO : Obs O K k) :
    MemLp (fun x : Pos 2 => K (x 0) * pairGs x) 2 volume := memLp_poly hO.polyK

theorem memLp_dimInt_mul {f : Pos 2 → ℝ} (hf : MemLp f 2 volume) {b L : ℝ} (hb : 1 ≤ b)
    (hL : 3 * b ≤ L) : MemLp (fun x => dimInt b L x * f x) 2 volume := by
  refine (hf.const_mul 4).of_le ((measurable_dimInt b L).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact abs_dimInt_le hb hL x

/-- The local equation tested with `k`: `T(k,ψ) + ⟨k, (𝒱 - δ) ψ⟩ = ∫ (O p + (𝒱 - δ) k) ψ`. -/
theorem bform_response {O K : E3 → ℝ} {k : H1Fun 2} (hO : Obs O K k) (ψ : H1Fun 2) (δ : ℝ)
    {b L : ℝ} (hb : 1 ≤ b) (hL : 3 * b ≤ L) :
    bform (fun x => pairPot x + dimInt b L x - δ) k ψ
      = ∫ x, ((O (x 0) * pairGs x + dimInt b L x * (K (x 0) * pairGs x)
          - δ * (K (x 0) * pairGs x) : ℝ) : ℂ) * ψ.ψ x := by
  have mO : MemLp (fun x : Pos 2 => ((O (x 0) * pairGs x : ℝ) : ℂ)) 2 volume :=
    hO.polyO.memLp
  have h1 := (PairGap.weakEq_pairPot_iff k mO).1 hO.eqn ψ.toS
  rw [ScalarSpace.incl_toS, inner_toLp, PairGap.pairForm, ScalarSpace.labForm_toS] at h1
  have i1 := integrable_labPot_comp (fun _ : Fin 2 => ({0} : Finset E3)) ∅ 1 id k ψ
  simp only [id] at i1
  rw [← pairPot_eq_labPot] at h1 i1
  have m2 : MemLp (fun x : Pos 2 => ((dimInt b L x * (K (x 0) * pairGs x)
      - δ * (K (x 0) * pairGs x) : ℝ) : ℂ)) 2 volume :=
    ((memLp_dimInt_mul (memLp_kr hO) hb hL).sub ((memLp_kr hO).const_mul δ)).ofReal
  have i2 := m2.integrable_mul ψ.ψ_memLp
  have i3 := mO.integrable_mul ψ.ψ_memLp
  have e : ∀ x, ((pairPot x + dimInt b L x - δ : ℝ) : ℂ) * (conj (k.ψ x) * ψ.ψ x)
      = (pairPot x : ℂ) * (conj (k.ψ x) * ψ.ψ x)
        + ((dimInt b L x * (K (x 0) * pairGs x) - δ * (K (x 0) * pairGs x) : ℝ) : ℂ) * ψ.ψ x :=
    fun x => by
      rw [hO.eqK, Complex.conj_ofReal]
      push_cast
      ring
  have i2' : Integrable fun x : Pos 2 => ((dimInt b L x * (K (x 0) * pairGs x)
      - δ * (K (x 0) * pairGs x) : ℝ) : ℂ) * ψ.ψ x := i2
  have i3' : Integrable fun x : Pos 2 => ((O (x 0) * pairGs x : ℝ) : ℂ) * ψ.ψ x := i3
  simp only [bform, e]
  rw [integral_add i1 i2', ← add_assoc, h1]
  simp only [Complex.conj_ofReal]
  rw [← integral_add i3' i2']
  refine integral_congr_ae (.of_forall fun x => ?_)
  push_cast
  ring

/-- **The first moment.**  With `e = Re(κ̄ ξ)`, `k = K(X) p`, `T k = O p`:
`|⟨O p, e⟩ + |κ|² ⟨𝒱 k, p⟩ + ⟨𝒱 k, e⟩ - δ ⟨k, e⟩| ≤ |κ| ε ‖k‖_{H¹}`, `ε = C₀ e^{-b/C₀}`. -/
theorem first_moment {O K : E3 → ℝ} {k : H1Fun 2} (hO : Obs O K k) (h : Loc C₀ b ψ ξ ρ κ δ)
    (hb : 1 ≤ (b : ℝ)) (hL : 3 * (b : ℝ) ≤ (b : ℝ) ^ 8) :
    |(∫ x : Pos 2, O (x 0) * pairGs x * reK κ ξ x)
      + ‖κ‖ ^ 2 * (∫ x : Pos 2, dimInt b ((b : ℝ) ^ 8) x * (K (x 0) * pairGs x) * pairGs x)
      + (∫ x : Pos 2, dimInt b ((b : ℝ) ^ 8) x * (K (x 0) * pairGs x) * reK κ ξ x)
      - δ * ∫ x : Pos 2, K (x 0) * pairGs x * reK κ ξ x|
      ≤ ‖κ‖ * (C₀ * Real.exp (-(b : ℝ) / C₀) * k.h1N) := by
  set L : ℝ := (b : ℝ) ^ 8
  have h1 := h.eqn k
  rw [bform_response hO ψ δ hb hL] at h1
  have mP : MemLp pairGs 2 volume := by simpa using memLp_poly polyBdd_one
  have mO : MemLp (fun x : Pos 2 => O (x 0) * pairGs x) 2 volume := memLp_poly hO.polyO
  have mk := memLp_kr hO
  have mV := memLp_dimInt_mul mk hb hL
  have me := memLp_reK κ ξ
  -- the real part of `κ̄` times the integral
  have h2 : ∫ x : Pos 2, (O (x 0) * pairGs x + dimInt b L x * (K (x 0) * pairGs x)
        - δ * (K (x 0) * pairGs x)) * reK κ ψ x
      = (conj κ * ∫ x, ((O (x 0) * pairGs x + dimInt b L x * (K (x 0) * pairGs x)
          - δ * (K (x 0) * pairGs x) : ℝ) : ℂ) * ψ.ψ x).re := by
    have i : Integrable fun x : Pos 2 => ((O (x 0) * pairGs x + dimInt b L x * (K (x 0) * pairGs x)
          - δ * (K (x 0) * pairGs x) : ℝ) : ℂ) * ψ.ψ x :=
      ((mO.add mV).sub (mk.const_mul δ)).ofReal.integrable_mul ψ.ψ_memLp
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (i.const_mul (conj κ))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Complex.reCLM_apply, reK]
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  have h3 : |∫ x : Pos 2, (O (x 0) * pairGs x + dimInt b L x * (K (x 0) * pairGs x)
        - δ * (K (x 0) * pairGs x)) * reK κ ψ x|
      ≤ ‖κ‖ * (C₀ * Real.exp (-(b : ℝ) / C₀) * k.h1N) := by
    rw [h2]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg κ)
  refine le_of_eq_of_le (congrArg _ ?_) h3
  -- expansion of the integral
  have z1 : Int (fun x : Pos 2 => O (x 0) * pairGs x ^ 2) 0 :=
    ⟨integrable_poly hO.polyO, hO.zeroO⟩
  have z2 : Int (fun x : Pos 2 => K (x 0) * pairGs x ^ 2) 0 :=
    ⟨integrable_poly hO.polyK, hO.zeroK⟩
  have j1 := Int.of (mO.integrable_mul me)
  have j2 := Int.of (mV.integrable_mul mP)
  have j3 := Int.of (mV.integrable_mul me)
  have j4 := Int.of (mk.integrable_mul me)
  have j := ((((j1.add (j2.mul (‖κ‖ ^ 2))).add j3).sub (j4.mul δ)).add (z1.mul (‖κ‖ ^ 2))).sub
    (z2.mul (δ * ‖κ‖ ^ 2))
  refine ((j.congr (.of_forall fun x => ?_) ?_).2).symm
  · simp only [Pi.mul_apply, h.re_psi]
    ring
  · simp only [Pi.mul_apply, mul_zero, add_zero, sub_zero]

/-- **The moment** `∫ O |ψ|²` in terms of `e = Re(κ̄ ξ)`, `r = Re(κ̄ ρ)` and `w`:
`∫ O |ψ|² = 2 ⟨O p, e⟩ + |κ|² ∫_b O w² - 2 ∫_b O w r + ∫_b O |ρ|²`. -/
theorem moment_eq {O K : E3 → ℝ} {k : H1Fun 2} (hO : Obs O K k) (h : Loc C₀ b ψ ξ ρ κ δ) :
    ∫ x : Pos 2, O (x 0) * ‖ψ.ψ x‖ ^ 2 =
      2 * (∫ x : Pos 2, O (x 0) * pairGs x * reK κ ξ x)
      + ‖κ‖ ^ 2 * (∫ x : Pos 2, ind b x * (O (x 0) * wr ((b : ℝ) ^ 8) x * wr ((b : ℝ) ^ 8) x))
      - 2 * (∫ x : Pos 2, ind b x * (O (x 0) * wr ((b : ℝ) ^ 8) x * reK κ ρ x))
      + ∫ x : Pos 2, ind b x * O (x 0) * ‖ρ.ψ x‖ ^ 2 := by
  set L : ℝ := (b : ℝ) ^ 8 with hL
  have mO : MemLp (fun x : Pos 2 => O (x 0) * pairGs x) 2 volume := memLp_poly hO.polyO
  have mw := hO.memLp_mul (memLp_wr L) (memLp_sq_wr L)
  have z1 : Int (fun x : Pos 2 => O (x 0) * pairGs x ^ 2) 0 :=
    ⟨integrable_poly hO.polyO, hO.zeroO⟩
  have z2 : Int (fun x : Pos 2 => ind b x * (O (x 0) * pairGs x ^ 2)) 0 :=
    ⟨integrable_ind (integrable_poly hO.polyO) b, hO.zeroB b⟩
  have j1 := Int.of (mO.integrable_mul (memLp_reK κ ξ))
  have j2 := Int.of (integrable_ind (mw.integrable_mul (memLp_wr L)) b)
  have j3 := Int.of (integrable_ind (mw.integrable_mul (memLp_reK κ ρ)) b)
  have iρ : Integrable fun x : Pos 2 => ind b x * O (x 0) * ‖ρ.ψ x‖ ^ 2 := by
    refine ((memLp_two_iff_integrable_sq_norm ρ.ψ_memLp.aestronglyMeasurable).1
      ρ.ψ_memLp).bdd_mul (c := 1 + (b : ℝ) ^ 2)
      ((measurable_ind b).mul (hO.measO.comp measurable_X)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ind_nonneg b x)]
    rcases ind_cases b x with h1 | h1 <;> rw [h1.1]
    · rw [one_mul]
      exact (hO.leO _).trans (by have := h1.2.1; gcongr)
    · rw [zero_mul]
      positivity
  have j4 := Int.of iρ
  have j := (((((j1.mul 2).add (j2.mul (‖κ‖ ^ 2))).sub (j3.mul 2)).add j4).add
    (z1.mul (2 * ‖κ‖ ^ 2))).sub (z2.mul (‖κ‖ ^ 2))
  refine (j.congr ?_ ?_).2
  · filter_upwards [w_W_eq, w_U_eq, ae_swap w_U_eq] with x h1 h2 h3
    have e1 := h.re_xi x
    rw [← hL] at e1
    -- `ξ = ρ - κ w`
    have e2 : ξ.ψ x = ρ.ψ x - κ * (wr L x : ℂ) := by
      rw [h.rhoe, h1, h2, h3, wr, rD, ← hL]
      push_cast
      ring
    simp only [Pi.mul_apply]
    rcases ind_cases b x with h4 | h4
    · have e3 : ‖ψ.ψ x‖ ^ 2 = ‖κ‖ ^ 2 * pairGs x ^ 2 + 2 * (pairGs x * reK κ ξ x)
          + (‖ρ.ψ x‖ ^ 2 - 2 * (wr L x * reK κ ρ x) + ‖κ‖ ^ 2 * wr L x ^ 2) := by
        have e4 : ‖ξ.ψ x‖ ^ 2 = ‖ρ.ψ x‖ ^ 2 - 2 * (wr L x * reK κ ρ x)
            + ‖κ‖ ^ 2 * wr L x ^ 2 := by
          rw [e2, reK, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
          ring
        rw [← e4, h.dec, reK, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [e3, h4.1]
      ring
    · have e5 := h.re_psi x
      rw [reK, h.supp x h4.2, mul_zero, Complex.zero_re] at e5
      have e6 : reK κ ξ x = -(‖κ‖ ^ 2 * pairGs x) := by linarith
      rw [h.supp x h4.2, h4.1, e6]
      simp only [norm_zero]
      ring
  · simp only [Pi.mul_apply, mul_zero, add_zero, sub_zero]

end C6b

end D69N
