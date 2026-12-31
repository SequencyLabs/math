/-
D69N formalization, route node H6 (`H6_Responses`), auxiliary file: the radial building blocks,
the weak gradient of `(α + β r) H φ`, and its membership in `H¹`.
-/
module

public import D69N.Route.Statements
public import D69N.Foundations.HydrogenTrial
public import D69N.Foundations.Cutoff

/-!
# H6: explicit responses

For `H` a harmonic homogeneous polynomial of degree `ℓ ∈ {0, 1, 2}` (a constant, `p·z`, or
`z·Mz` with `M` symmetric and traceless), the function `(α + β r) H φ` (with `φ(z) = π^{-1/2}
e^{-r}`, `r = |z|`) is in `H¹(ℝ³)` and satisfies, weakly,

  `(h + ½)[(α + β r) H φ] = [ℓα/r + (ℓ+1)β(1 - 1/r)] H φ`,    `h = -½Δ - 1/r`.

The classical computation (`notes/PROOF-DIPOLE.md`, Lemma 2.3): with `U(r) = (α + β r) e^{-r}`
and `ψ = H · U(r)/√π`, harmonicity `ΔH = 0` and Euler's relation `x·∇H = ℓ H` give
`Δψ = H (U'' + (2ℓ+2) U'/r)/√π`, and `-½U'' - (ℓ+1)U'/r - U/r + ½U = [ℓα/r + (ℓ+1)β(1-1/r)] e^{-r}`.

## Building blocks

The weak gradient of `φ` reuses `D69N/Foundations/HydrogenTrial.lean` (`hydrogenTrial 1 0`, the
function `e^{-r}`).  The new radial piece is `r e^{-r}` (`rExp`), Lipschitz with weak gradient
`(1 - r) e^{-r} x_b/r` (`rExp_hasWeakPartial`), proved by the same Rademacher integration by parts.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-! ## The radial building block `r e^{-r}` -/

/-- The function `x ↦ |x₀| exp(−|x₀|)` on `Pos 1`. -/
noncomputable def rExp (x : Pos 1) : ℂ := ((‖x 0‖ * Real.exp (-‖x 0‖) : ℝ) : ℂ)

/-- Its weak partial derivative in direction `b`: `(1 − |x₀|) exp(−|x₀|) · (x₀)_b/|x₀|`. -/
noncomputable def rExpGrad (b : Fin 3) (x : Pos 1) : ℂ :=
  (((1 - ‖x 0‖) * Real.exp (-‖x 0‖) * (x 0 b / ‖x 0‖) : ℝ) : ℂ)

/-- `t ↦ t e^{-t}` has derivative `(1 - t) e^{-t}`. -/
theorem hasDerivAt_mul_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
    HasDerivAt.exp ((hasDerivAt_id t).neg)
  have h := (hasDerivAt_id t).mul h1
  rw [show (1 - t) * Real.exp (-t) = 1 * Real.exp (-t) + t * (Real.exp (-t) * -1) by ring]
  exact h

/-- `(e^{-r})² = e^{-2r}`. -/
theorem exp_neg_sq (r : ℝ) : Real.exp (-r) ^ 2 = Real.exp (-(2 * r)) := by
  rw [pow_two, ← Real.exp_add]; congr 1; ring

/-- `|(1 - t) e^{-t}| ≤ 1` for `t ≥ 0`. -/
theorem abs_one_sub_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) : |(1 - t) * Real.exp (-t)| ≤ 1 := by
  rw [abs_le]
  have hp := Real.exp_pos (-t)
  have h1 : Real.exp (-t) ≤ 1 := by simpa using Real.exp_le_exp.2 (neg_nonpos.2 ht)
  have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  refine ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h2 hp.le, hp]
  · nlinarith [mul_nonneg ht hp.le]

/-! ## Polynomial-times-exponential `L²` integrability -/

/-- `∫₀^∞ r^n e^{-c r} dr` converges for `c > 0`. -/
theorem integrableOn_pow_mul_exp_neg (c : ℝ) (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(c * r))) (Set.Ioi 0) := by
  have hs : (-1 : ℝ) < (n : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := c) hs one_pos hc
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : (0 : ℝ) ≤ r := (Set.mem_Ioi.1 hr).le
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-- `r^n e^{-c r}` is integrable over the configurations of one electron, for `c > 0`. -/
theorem integrable_norm_pow_exp (c : ℝ) (hc : 0 < c) (n : ℕ) :
    Integrable (fun x : Pos 1 => ‖x 0‖ ^ n * Real.exp (-(c * ‖x 0‖))) := by
  rw [integrable_pos_one_iff (fun u : E3 => ‖u‖ ^ n * Real.exp (-(c * ‖u‖))),
    integrable_comp_norm_E3_iff (fun r => r ^ n * Real.exp (-(c * r)))]
  refine (integrableOn_pow_mul_exp_neg c hc (n + 2)).congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [show n + 2 = 2 + n by ring, pow_add]
  ring

/-- `r^k e^{-r}` is square integrable over the configurations of one electron. -/
theorem memLp_norm_pow_exp (k : ℕ) :
    MemLp (fun x : Pos 1 => ((‖x 0‖ ^ k * Real.exp (-‖x 0‖) : ℝ) : ℂ)) 2 volume := by
  refine (memLp_two_iff _).2 ⟨by fun_prop, ?_⟩
  refine (integrable_norm_pow_exp 2 two_pos (2 * k)).congr (.of_forall fun x => ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, mul_comm k 2, exp_neg_sq]

/-! ## The weak gradient of `r e^{-r}` -/

/-- `r e^{-r}` is square integrable. -/
theorem rExp_memLp : MemLp rExp 2 volume := by
  refine (memLp_two_iff _).2 ⟨by unfold rExp; fun_prop, ?_⟩
  refine (integrable_norm_pow_exp 2 two_pos 2).congr (.of_forall fun x => ?_)
  simp only [rExp]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, exp_neg_sq]

/-- The gradient `(1 - r) e^{-r} x_b/r` of `r e^{-r}` is square integrable. -/
theorem rExpGrad_memLp (b : Fin 3) : MemLp (rExpGrad b) 2 volume := by
  refine (memLp_two_iff _).2 ⟨by unfold rExpGrad; fun_prop, ?_⟩
  have hI : Integrable (fun x : Pos 1 =>
      Real.exp (-(2 * ‖x 0‖)) + 2 * (‖x 0‖ * Real.exp (-(2 * ‖x 0‖)))
        + ‖x 0‖ ^ 2 * Real.exp (-(2 * ‖x 0‖))) := by
    have h0 := integrable_norm_pow_exp 2 two_pos 0
    have h1 := integrable_norm_pow_exp 2 two_pos 1
    have h2 := integrable_norm_pow_exp 2 two_pos 2
    simp only [pow_zero, one_mul, pow_one] at h0 h1
    exact (h0.add (h1.const_mul 2)).add h2
  refine hI.mono' (by unfold rExpGrad; fun_prop) (.of_forall fun x => ?_)
  have hx := norm_nonneg (x 0)
  have hE : (0 : ℝ) < Real.exp (-(2 * ‖x 0‖)) := Real.exp_pos _
  have hq : (x 0 b / ‖x 0‖) ^ 2 ≤ 1 := by
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · simp [h0]
    · rw [div_pow, div_le_one (by positivity)]
      have hb := PiLp.norm_apply_le (x 0) b
      rw [Real.norm_eq_abs] at hb
      nlinarith [mul_self_le_mul_self (abs_nonneg (x 0 b)) hb, sq_abs (x 0 b)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [rExpGrad]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, exp_neg_sq]
  have step1 : (1 - ‖x 0‖) ^ 2 * Real.exp (-(2 * ‖x 0‖)) * (x 0 b / ‖x 0‖) ^ 2
      ≤ (1 - ‖x 0‖) ^ 2 * Real.exp (-(2 * ‖x 0‖)) := by
    nlinarith [mul_nonneg (sq_nonneg (1 - ‖x 0‖)) hE.le, hq]
  calc (1 - ‖x 0‖) ^ 2 * Real.exp (-(2 * ‖x 0‖)) * (x 0 b / ‖x 0‖) ^ 2
      ≤ (1 - ‖x 0‖) ^ 2 * Real.exp (-(2 * ‖x 0‖)) := step1
    _ ≤ _ := by nlinarith [mul_nonneg hx hE.le]

/-- `x ↦ |x₀| exp(−|x₀|)` is `1`-Lipschitz on `Pos 1`. -/
theorem lipschitzWith_rExp :
    LipschitzWith 1 (fun x : Pos 1 => ‖x 0‖ * Real.exp (-‖x 0‖)) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      |s * Real.exp (-s) - t * Real.exp (-t)| ≤ |s - t| := by
    intro s t hs ht
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => u * Real.exp (-u))
      (f' := fun u => (1 - u) * Real.exp (-u)) (s := Set.Ici (0 : ℝ)) (C := 1)
      (fun u _ => (hasDerivAt_mul_exp_neg u).hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact abs_one_sub_mul_exp_neg_le hu)
      (convex_Ici 0) ht hs
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hb
  calc |‖x 0‖ * Real.exp (-‖x 0‖) - ‖x' 0‖ * Real.exp (-‖x' 0‖)|
      ≤ |‖x 0‖ - ‖x' 0‖| := key _ _ (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖x 0 - x' 0‖ := abs_norm_sub_norm_le _ _
    _ ≤ dist x x' := by rw [← dist_eq_norm]; exact dist_le_pi_dist x x' 0

/-- Away from the origin, `x ↦ |x₀| exp(−|x₀|)` is differentiable. -/
theorem hasFDerivAt_rExpReal {x : Pos 1} (hx : x 0 ≠ 0) :
    HasFDerivAt (fun x : Pos 1 => ‖x 0‖ * Real.exp (-‖x 0‖))
      (((1 - ‖x 0‖) * Real.exp (-‖x 0‖)) •
        ((‖x 0‖⁻¹ • innerSL ℝ (x 0)).comp (ContinuousLinearMap.proj (0 : Fin 1)))) x := by
  have hN : HasFDerivAt (fun x : Pos 1 => ‖x 0‖)
      ((‖x 0‖⁻¹ • innerSL ℝ (x 0)).comp (ContinuousLinearMap.proj 0)) x :=
    (hasFDerivAt_norm_E3 hx).comp x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
  exact (hasDerivAt_mul_exp_neg ‖x 0‖).comp_hasFDerivAt x hN

/-- The classical partial derivative of `|x₀| exp(−|x₀|)` in the `b`-th coordinate, off the
origin, is `(1 − |x₀|) exp(−|x₀|) · (x₀)_b/|x₀|`. -/
theorem fderiv_rExpReal (b : Fin 3) {x : Pos 1} (hx : x 0 ≠ 0) :
    fderiv ℝ (fun x : Pos 1 => ‖x 0‖ * Real.exp (-‖x 0‖)) x
        (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))
      = (1 - ‖x 0‖) * Real.exp (-‖x 0‖) * (x 0 b / ‖x 0‖) := by
  rw [(hasFDerivAt_rExpReal hx).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same, coe_innerSL_apply, EuclideanSpace.inner_single_right, conj_trivial,
    smul_eq_mul]
  ring

/-- **Weak gradient of `r e^{-r}`.**  `rExpGrad b` is the weak partial derivative of `rExp` in the
`b`-th coordinate. -/
theorem rExp_hasWeakPartial (b : Fin 3) : HasWeakPartial rExp (rExpGrad b) 0 b := by
  refine HasWeakPartialReal.complex (rExp_memLp.locallyIntegrable one_le_two)
    ((rExpGrad_memLp b).locallyIntegrable one_le_two) ?_
  intro φ hφ hφc
  have h := integral_mul_fderiv_eq_neg_lineDeriv_mul lipschitzWith_rExp
    (hφ.of_le (by norm_cast)) hφc (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))
  have e : ∫ x : Pos 1, lineDeriv ℝ (fun x : Pos 1 => ‖x 0‖ * Real.exp (-‖x 0‖)) x
        (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) * φ x
      = ∫ x : Pos 1, ((1 - ‖x 0‖) * Real.exp (-‖x 0‖) * (x 0 b / ‖x 0‖)) * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (volume_electron_at 1 0 0)] with x hx
    rw [(hasFDerivAt_rExpReal (by simpa using hx)).differentiableAt.lineDeriv_eq_fderiv,
      fderiv_rExpReal b (by simpa using hx)]
  rw [e] at h
  simp only [rExp, rExpGrad, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, h, Complex.ofReal_neg]

/-! ## `H¹` membership of the response functions -/

/-- `(1 + r)^k ≤ 2^k (1 + r^k)` for `r ≥ 0`. -/
theorem one_add_pow_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ k ≤ 2 ^ k * (1 + r ^ k) := by
  have hab : 1 + r ≤ 2 * max 1 r := by
    rcases le_total r 1 with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith
  have hmax : (max 1 r) ^ k ≤ 1 + r ^ k := by
    rcases le_total r 1 with h | h
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hr k]
    · rw [max_eq_right h]; linarith [pow_nonneg (zero_le_one.trans h) k]
  calc (1 + r) ^ k ≤ (2 * max 1 r) ^ k := pow_le_pow_left₀ (by linarith) hab k
    _ = 2 ^ k * (max 1 r) ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (1 + r ^ k) := by apply mul_le_mul_of_nonneg_left hmax (by positivity)

/-- `C (1 + r)^k e^{-r}` is square integrable over the configurations of one electron. -/
theorem memLp_radial_poly_exp (C : ℝ) (k : ℕ) :
    MemLp (fun x : Pos 1 => C * (1 + ‖x 0‖) ^ k * Real.exp (-‖x 0‖)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have hdom : Integrable (fun x : Pos 1 => C ^ 2 * 2 ^ (2 * k) *
      (Real.exp (-(2 * ‖x 0‖)) + ‖x 0‖ ^ (2 * k) * Real.exp (-(2 * ‖x 0‖)))) := by
    have h0 := integrable_norm_pow_exp 2 two_pos 0
    have h2 := integrable_norm_pow_exp 2 two_pos (2 * k)
    simp only [pow_zero, one_mul] at h0
    exact (h0.add h2).const_mul _
  refine hdom.mono' (by fun_prop) (.of_forall fun x => ?_)
  have hle : (1 + ‖x 0‖) ^ (2 * k) ≤ 2 ^ (2 * k) * (1 + ‖x 0‖ ^ (2 * k)) :=
    one_add_pow_le (2 * k) (norm_nonneg _)
  have hsq : ‖C * (1 + ‖x 0‖) ^ k * Real.exp (-‖x 0‖)‖ ^ 2
      = C ^ 2 * (1 + ‖x 0‖) ^ (2 * k) * Real.exp (-(2 * ‖x 0‖)) := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, ← pow_mul, mul_comm k 2, exp_neg_sq]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hsq]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C) (Real.exp_pos (-(2 * ‖x 0‖))).le)
    (by linarith [hle] : (0:ℝ) ≤ 2 ^ (2 * k) * (1 + ‖x 0‖ ^ (2 * k)) - (1 + ‖x 0‖) ^ (2 * k)),
    Real.exp_pos (-(2 * ‖x 0‖))]

/-! ## The radial factor `(α + β r) e^{-r}/√π` and its weak gradient -/

/-- The radial factor `(α + β r) e^{-r}/√π`, written as `(1/√π)(α e^{-r} + β · r e^{-r})`. -/
noncomputable def baseF (α β : ℝ) (x : Pos 1) : ℂ :=
  (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((α : ℂ) * hydrogenTrial 1 0 x + (β : ℂ) * rExp x)

/-- Its weak gradient in coordinate `b`. -/
noncomputable def baseG (α β : ℝ) (b : Fin 3) (x : Pos 1) : ℂ :=
  (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
    ((α : ℂ) * hydrogenTrialGrad 1 0 b x + (β : ℂ) * rExpGrad b x)

/-- `baseG α β b` is the weak partial derivative of `baseF α β` in the `b`-th coordinate. -/
theorem baseF_hasWeakPartial (α β : ℝ) (b : Fin 3) :
    HasWeakPartial (baseF α β) (baseG α β b) 0 b := by
  have hA := (hydrogenTrial_hasWeakPartial one_pos 0 b).const_mul (α : ℂ)
  have hB := (rExp_hasWeakPartial b).const_mul (β : ℂ)
  have li_ah := ((hydrogenTrial_memLp one_pos 0).const_mul (α : ℂ)).locallyIntegrable one_le_two
  have li_ahg :=
    ((hydrogenTrialGrad_memLp one_pos 0 b).const_mul (α : ℂ)).locallyIntegrable one_le_two
  have li_br := (rExp_memLp.const_mul (β : ℂ)).locallyIntegrable one_le_two
  have li_brg := ((rExpGrad_memLp b).const_mul (β : ℂ)).locallyIntegrable one_le_two
  exact (HasWeakPartial.add li_ah li_ahg li_br li_brg hA hB).const_mul _

/-! ## Uniform bounds on the base factor and its gradient -/

/-- `‖exp(−r)‖ = e^{-r} ≤ (1 + r) e^{-r}`. -/
theorem norm_hyd_le (x : Pos 1) :
    ‖hydrogenTrial 1 0 x‖ ≤ (1 + ‖x 0‖) * Real.exp (-‖x 0‖) := by
  rw [hydrogenTrial, Complex.norm_real, Real.norm_eq_abs, sub_zero, one_mul,
    abs_of_pos (Real.exp_pos _)]
  nlinarith [Real.exp_pos (-‖x 0‖), norm_nonneg (x 0)]

/-- `‖∂_b exp(−r)‖ ≤ (1 + r) e^{-r}`. -/
theorem norm_hydGrad_le (b : Fin 3) (x : Pos 1) :
    ‖hydrogenTrialGrad 1 0 b x‖ ≤ (1 + ‖x 0‖) * Real.exp (-‖x 0‖) := by
  rw [hydrogenTrialGrad, Complex.norm_real, Real.norm_eq_abs, sub_zero, one_mul, one_mul,
    abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hq : |x 0 b / ‖x 0‖| ≤ 1 := by
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · simp [h0]
    · rw [abs_div, abs_norm]
      exact div_le_one_of_le₀ (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x 0) b)
        (norm_nonneg _)
  nlinarith [Real.exp_pos (-‖x 0‖), norm_nonneg (x 0), abs_nonneg (x 0 b / ‖x 0‖)]

/-- `‖r e^{-r}‖ = r e^{-r} ≤ (1 + r) e^{-r}`. -/
theorem norm_rExp_le (x : Pos 1) :
    ‖rExp x‖ ≤ (1 + ‖x 0‖) * Real.exp (-‖x 0‖) := by
  rw [rExp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [Real.exp_pos (-‖x 0‖), norm_nonneg (x 0)]

/-- `‖∂_b (r e^{-r})‖ ≤ (1 + r) e^{-r}`. -/
theorem norm_rExpGrad_le (b : Fin 3) (x : Pos 1) :
    ‖rExpGrad b x‖ ≤ (1 + ‖x 0‖) * Real.exp (-‖x 0‖) := by
  rw [rExpGrad, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hq : |x 0 b / ‖x 0‖| ≤ 1 := by
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · simp [h0]
    · rw [abs_div, abs_norm]
      exact div_le_one_of_le₀ (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x 0) b)
        (norm_nonneg _)
  have h1r : |1 - ‖x 0‖| ≤ 1 + ‖x 0‖ := by
    rw [abs_sub_le_iff]; constructor <;> nlinarith [norm_nonneg (x 0)]
  have he : (0 : ℝ) < Real.exp (-‖x 0‖) := Real.exp_pos _
  calc |1 - ‖x 0‖| * Real.exp (-‖x 0‖) * |x 0 b / ‖x 0‖|
      ≤ |1 - ‖x 0‖| * Real.exp (-‖x 0‖) * 1 :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = |1 - ‖x 0‖| * Real.exp (-‖x 0‖) := by ring
    _ ≤ (1 + ‖x 0‖) * Real.exp (-‖x 0‖) := by nlinarith [h1r, he]

/-- `‖baseF‖ ≤ (1/√π)(|α| + |β|) (1 + r) e^{-r}`. -/
theorem norm_baseF_le (α β : ℝ) (x : Pos 1) :
    ‖baseF α β x‖ ≤ (Real.sqrt Real.pi)⁻¹ * (|α| + |β|) * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) := by
  rw [baseF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖(α : ℂ) * hydrogenTrial 1 0 x + (β : ℂ) * rExp x‖
      ≤ ‖(α : ℂ) * hydrogenTrial 1 0 x‖ + ‖(β : ℂ) * rExp x‖ := norm_add_le _ _
    _ = |α| * ‖hydrogenTrial 1 0 x‖ + |β| * ‖rExp x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ |α| * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) + |β| * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_hyd_le x) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_rExp_le x) (abs_nonneg _))
    _ = (|α| + |β|) * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) := by ring

/-- `‖baseG b‖ ≤ (1/√π)(|α| + |β|) (1 + r) e^{-r}`. -/
theorem norm_baseG_le (α β : ℝ) (b : Fin 3) (x : Pos 1) :
    ‖baseG α β b x‖ ≤ (Real.sqrt Real.pi)⁻¹ * (|α| + |β|) * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) := by
  rw [baseG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖(α : ℂ) * hydrogenTrialGrad 1 0 b x + (β : ℂ) * rExpGrad b x‖
      ≤ ‖(α : ℂ) * hydrogenTrialGrad 1 0 b x‖ + ‖(β : ℂ) * rExpGrad b x‖ := norm_add_le _ _
    _ = |α| * ‖hydrogenTrialGrad 1 0 b x‖ + |β| * ‖rExpGrad b x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ |α| * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) + |β| * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_hydGrad_le b x) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_rExpGrad_le b x) (abs_nonneg _))
    _ = (|α| + |β|) * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)) := by ring

/-! ## The response function as `H · baseF` -/

/-- `resp H α β = H(x₀) · baseF α β`. -/
theorem resp_eq_Hp_mul_baseF (H : E3 → ℝ) (α β : ℝ) (x : Pos 1) :
    resp H α β x = (H (x 0) : ℂ) * baseF α β x := by
  simp only [resp, baseF, hyd, hydrogenTrial, rExp, sub_zero, one_mul]
  push_cast
  ring

/-- `r e^{-r}` is continuous. -/
theorem continuous_rExp : Continuous rExp := by unfold rExp; fun_prop

/-- The gradient `rExpGrad b` is measurable. -/
theorem measurable_rExpGrad (b : Fin 3) : Measurable (rExpGrad b) := by
  unfold rExpGrad; fun_prop

/-- `baseF` is continuous. -/
theorem continuous_baseF (α β : ℝ) : Continuous (baseF α β) := by
  unfold baseF
  exact continuous_const.mul ((continuous_const.mul (continuous_hydrogenTrial 1 0)).add
    (continuous_const.mul continuous_rExp))

/-- `baseG b` is measurable. -/
theorem measurable_baseG (α β : ℝ) (b : Fin 3) : Measurable (baseG α β b) := by
  unfold baseG
  exact measurable_const.mul ((measurable_const.mul (measurable_hydrogenTrialGrad 1 0 b)).add
    (measurable_const.mul (measurable_rExpGrad b)))

/-- `baseF` is square integrable. -/
theorem baseF_memLp (α β : ℝ) : MemLp (baseF α β) 2 volume := by
  refine (memLp_radial_poly_exp ((Real.sqrt Real.pi)⁻¹ * (|α| + |β|)) 1).mono'
    (continuous_baseF α β).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [pow_one]
  exact (norm_baseF_le α β x).trans_eq (by ring)

/-- `baseG b` is square integrable. -/
theorem baseG_memLp (α β : ℝ) (b : Fin 3) : MemLp (baseG α β b) 2 volume := by
  refine (memLp_radial_poly_exp ((Real.sqrt Real.pi)⁻¹ * (|α| + |β|)) 1).mono'
    (measurable_baseG α β b).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [pow_one]
  exact (norm_baseG_le α β b x).trans_eq (by ring)

/-- The weak gradient of `resp H α β` in coordinate `b`. -/
noncomputable def respGrad (H : E3 → ℝ) (α β : ℝ) (b : Fin 3) (x : Pos 1) : ℂ :=
  (H (x 0) : ℂ) * baseG α β b x
    + partialDeriv (fun x : Pos 1 => (H (x 0) : ℂ)) 0 b x * baseF α β x

/-- **Weak gradient of the response function.**  For `H` with `x ↦ H(x₀)` smooth, `respGrad H α β b`
is the weak partial derivative of `resp H α β` in the `b`-th coordinate. -/
theorem resp_hasWeakPartial {H : E3 → ℝ}
    (hHs : ContDiff ℝ ∞ (fun x : Pos 1 => (H (x 0) : ℂ))) (α β : ℝ) (b : Fin 3) :
    HasWeakPartial (resp H α β) (respGrad H α β b) 0 b := by
  have key := HasWeakPartial.smooth_mul (fun x : Pos 1 => (H (x 0) : ℂ)) hHs
    ((baseF_memLp α β).locallyIntegrable one_le_two)
    ((baseG_memLp α β b).locallyIntegrable one_le_two) (baseF_hasWeakPartial α β b)
  exact key.congr_ae (.of_forall fun x => (resp_eq_Hp_mul_baseF H α β x).symm)
    (.of_forall fun _ => rfl)

/-! ## `H¹` membership of the response functions -/

/-- **The response function is in `H¹`.**  If `x ↦ H(x₀)` is smooth with polynomial growth
`C (1 + r)^d` (together with its first partials), then `resp H α β ∈ H¹(ℝ³)`, with weak gradient
`respGrad H α β`. -/
theorem exists_h1Fun_resp {H : E3 → ℝ} (α β : ℝ)
    (hHs : ContDiff ℝ ∞ (fun x : Pos 1 => (H (x 0) : ℂ)))
    {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hHb : ∀ x : Pos 1, ‖(H (x 0) : ℂ)‖ ≤ C * (1 + ‖x 0‖) ^ d)
    (hHb' : ∀ (b : Fin 3) (x : Pos 1),
      ‖partialDeriv (fun x : Pos 1 => (H (x 0) : ℂ)) 0 b x‖ ≤ C * (1 + ‖x 0‖) ^ d) :
    ∃ f : H1Fun 1, f.ψ = resp H α β ∧ ∀ b, f.grad 0 b = respGrad H α β b := by
  set B : ℝ := (Real.sqrt Real.pi)⁻¹ * (|α| + |β|) with hB
  have hcHp : Continuous (fun x : Pos 1 => (H (x 0) : ℂ)) := hHs.continuous
  have hcDHp : ∀ b, Continuous (partialDeriv (fun x : Pos 1 => (H (x 0) : ℂ)) 0 b) := fun b => by
    unfold partialDeriv
    exact (hHs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ : MemLp (resp H α β) 2 volume := by
    have haem : AEStronglyMeasurable (resp H α β) volume :=
      ((hcHp.mul (continuous_baseF α β)).congr
        (fun x => (resp_eq_Hp_mul_baseF H α β x).symm)).aestronglyMeasurable
    refine (memLp_radial_poly_exp (C * B) (d + 1)).mono' haem (.of_forall fun x => ?_)
    rw [resp_eq_Hp_mul_baseF, norm_mul]
    calc ‖(H (x 0) : ℂ)‖ * ‖baseF α β x‖
        ≤ (C * (1 + ‖x 0‖) ^ d) * (B * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖))) :=
          mul_le_mul (hHb x) (norm_baseF_le α β x) (norm_nonneg _)
            (mul_nonneg hC (by positivity))
      _ = C * B * (1 + ‖x 0‖) ^ (d + 1) * Real.exp (-‖x 0‖) := by rw [pow_succ]; ring
  have hg : ∀ b, MemLp (respGrad H α β b) 2 volume := fun b => by
    have hmeas : Measurable (respGrad H α β b) := by
      unfold respGrad
      exact (hcHp.measurable.mul (measurable_baseG α β b)).add
        ((hcDHp b).measurable.mul (continuous_baseF α β).measurable)
    refine (memLp_radial_poly_exp (2 * (C * B)) (d + 1)).mono' hmeas.aestronglyMeasurable
      (.of_forall fun x => ?_)
    unfold respGrad
    calc ‖(H (x 0) : ℂ) * baseG α β b x
            + partialDeriv (fun x : Pos 1 => (H (x 0) : ℂ)) 0 b x * baseF α β x‖
        ≤ ‖(H (x 0) : ℂ) * baseG α β b x‖
            + ‖partialDeriv (fun x : Pos 1 => (H (x 0) : ℂ)) 0 b x * baseF α β x‖ := norm_add_le _ _
      _ = ‖(H (x 0) : ℂ)‖ * ‖baseG α β b x‖
            + ‖partialDeriv (fun x : Pos 1 => (H (x 0) : ℂ)) 0 b x‖ * ‖baseF α β x‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (C * (1 + ‖x 0‖) ^ d) * (B * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖)))
            + (C * (1 + ‖x 0‖) ^ d) * (B * ((1 + ‖x 0‖) * Real.exp (-‖x 0‖))) :=
          add_le_add
            (mul_le_mul (hHb x) (norm_baseG_le α β b x) (norm_nonneg _)
              (mul_nonneg hC (by positivity)))
            (mul_le_mul (hHb' b x) (norm_baseF_le α β x) (norm_nonneg _)
              (mul_nonneg hC (by positivity)))
      _ = 2 * (C * B) * (1 + ‖x 0‖) ^ (d + 1) * Real.exp (-‖x 0‖) := by rw [pow_succ]; ring
  refine ⟨⟨resp H α β, fun _ b => respGrad H α β b, hψ, fun _ b => hg b, fun j b => ?_⟩,
    rfl, fun b => rfl⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact resp_hasWeakPartial hHs α β b

end D69N
