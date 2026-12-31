/-
D69N formalization, the route to `WitnessHartree`: the moments of the localised piece of the
stretched dimer to order `L⁻⁸`, used in node C6b.  The nodes K5 and K8 are hypotheses.
-/
module

public import D69N.Route.MomentLawAuxExact

/-!
# The moments of the localised piece, with an explicit error

For an observable `O(X)` with solution `k = K(X) p` of `T k = O p` (`C6b.Obs`) and a localised piece
`ψ` (`C6b.Loc`), `C6b.expansion` states
`∫ O |ψ|² = |κ|² (A_b L⁻⁶ + B_b L⁻⁷ + C_b L⁻⁸) + O(b² L⁻⁸)`, `L = b⁸`, with

* `A_b = ∫_b 2 dd k w_W + O w_W²` (`C6b.cA`),
* `B_b = ∫_b 2 dd k w' + 2 dq k w_W + 2 O w_W w'` (`C6b.cB`), `w' = w_U(X,Y) - w_U(Y,X)`,
* `C_b = ∫_b 2 dq k w' + O w'²` (`C6b.cC`);

`∫_b` is the integral over `|X|, |Y| ≤ b`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C6b

open ResponseProps

/-- `k = K(X) p`. -/
noncomputable def kr (K : E3 → ℝ) (x : Pos 2) : ℝ := K (x 0) * pairGs x

/-- `dd k`. -/
noncomputable def ddk (K : E3 → ℝ) (x : Pos 2) : ℝ := dd (x 0) (x 1) * kr K x

/-- `dq k`. -/
noncomputable def dqk (K : E3 → ℝ) (x : Pos 2) : ℝ := dq (x 0) (x 1) * kr K x

/-- The integrand of the coefficient of `L⁻⁶`. -/
noncomputable def fA (O K : E3 → ℝ) (x : Pos 2) : ℝ :=
  2 * (ddk K x * rW x) + O (x 0) * rW x * rW x

/-- The integrand of the coefficient of `L⁻⁷`. -/
noncomputable def fB (O K : E3 → ℝ) (x : Pos 2) : ℝ :=
  2 * (ddk K x * rD x) + 2 * (dqk K x * rW x) + 2 * (O (x 0) * rW x * rD x)

/-- The integrand of the coefficient of `L⁻⁸`. -/
noncomputable def fC (O K : E3 → ℝ) (x : Pos 2) : ℝ :=
  2 * (dqk K x * rD x) + O (x 0) * rD x * rD x

/-- The coefficient of `L⁻⁶` in the moment of `O`, for the cut-off `b`. -/
noncomputable def cA (O K : E3 → ℝ) (b : ℝ) : ℝ := ∫ x, ind b x * fA O K x

/-- The coefficient of `L⁻⁷`. -/
noncomputable def cB (O K : E3 → ℝ) (b : ℝ) : ℝ := ∫ x, ind b x * fB O K x

/-- The coefficient of `L⁻⁸`. -/
noncomputable def cC (O K : E3 → ℝ) (b : ℝ) : ℝ := ∫ x, ind b x * fC O K x

variable {O K : E3 → ℝ} {k : H1Fun 2}

theorem memLp_ddk (hO : Obs O K k) : MemLp (ddk K) 2 volume :=
  (memLp_poly (polyBdd_mul' polyBdd_dd hO.polyK)).ae_eq (.of_forall fun x => by
    simp only [ddk, kr]
    ring)

theorem memLp_dqk (hO : Obs O K k) : MemLp (dqk K) 2 volume :=
  (memLp_poly (polyBdd_mul' polyBdd_dq hO.polyK)).ae_eq (.of_forall fun x => by
    simp only [dqk, kr]
    ring)

theorem memLp_qk (hO : Obs O K k) :
    MemLp (fun x : Pos 2 => (‖x 0‖ + ‖x 1‖) ^ 4 * kr K x) 2 volume :=
  (memLp_poly (polyBdd_mul' polyBdd_quartic hO.polyK)).ae_eq (.of_forall fun x => by
    simp only [kr]
    ring)

theorem Obs.memLp_rW (hO : Obs O K k) : MemLp (fun x : Pos 2 => O (x 0) * rW x) 2 volume :=
  hO.memLp_mul C6b.memLp_rW memLp_sq_rW

theorem Obs.memLp_rD (hO : Obs O K k) : MemLp (fun x : Pos 2 => O (x 0) * rD x) 2 volume :=
  hO.memLp_mul C6b.memLp_rD memLp_sq_rD

theorem integrable_fA (hO : Obs O K k) : Integrable (fA O K) :=
  (((memLp_ddk hO).integrable_mul memLp_rW).const_mul 2).add (hO.memLp_rW.integrable_mul memLp_rW)

theorem integrable_fB (hO : Obs O K k) : Integrable (fB O K) :=
  ((((memLp_ddk hO).integrable_mul memLp_rD).const_mul 2).add
    (((memLp_dqk hO).integrable_mul memLp_rW).const_mul 2)).add
    ((hO.memLp_rW.integrable_mul memLp_rD).const_mul 2)

theorem integrable_fC (hO : Obs O K k) : Integrable (fC O K) :=
  (((memLp_dqk hO).integrable_mul memLp_rD).const_mul 2).add (hO.memLp_rD.integrable_mul memLp_rD)

theorem measurable_rem (b L : ℝ) : Measurable (rem b L) := by
  have m1 := measurable_dd.comp (measurable_X.prodMk measurable_Y)
  have m2 := polyBdd_dq.1.comp (measurable_X.prodMk measurable_Y)
  have m3 := (measurable_dimInt b L).sub
    ((measurable_ind b).mul ((m1.div_const (L ^ 3)).add (m2.div_const (L ^ 4))))
  have e : rem b L = fun x => dimInt b L x
      - ind b x * (dd (x 0) (x 1) / L ^ 3 + dq (x 0) (x 1) / L ^ 4) := funext fun x => by rw [rem]
  rw [e]
  simpa only [Function.comp_def, Pi.sub_def, Pi.mul_def, Pi.add_def] using m3

/-! ## Majorants -/

/-- `|dd k| + |dq k| + C (|X| + |Y|)⁴ |k|`, which bounds `L³ |𝒱 k|` and `L⁵ |rem k|`. -/
noncomputable def maj (C : ℝ) (K : E3 → ℝ) (x : Pos 2) : ℝ :=
  |ddk K x| + |dqk K x| + C * |(‖x 0‖ + ‖x 1‖) ^ 4 * kr K x|

theorem memLp_maj (hO : Obs O K k) (C : ℝ) : MemLp (maj C K) 2 volume :=
  ((memLp_ddk hO).abs.add (memLp_dqk hO).abs).add ((memLp_qk hO).abs.const_mul C)

variable {C b L : ℝ}

theorem abs_rem_kr_le (h : ∀ x, |rem b L x| ≤ C * (‖x 0‖ + ‖x 1‖) ^ 4 / L ^ 5)
    (hL : 0 < L) (x : Pos 2) : |rem b L x * kr K x| ≤ 1 / L ^ 5 * maj C K x := by
  have h1 := mul_le_mul_of_nonneg_right (h x) (abs_nonneg (kr K x))
  rw [abs_mul, maj, abs_mul ((‖x 0‖ + ‖x 1‖) ^ 4),
    abs_of_nonneg (by positivity : 0 ≤ (‖x 0‖ + ‖x 1‖) ^ 4)]
  refine h1.trans ?_
  have h2 : 0 ≤ 1 / L ^ 5 * (|ddk K x| + |dqk K x|) := by positivity
  calc _ = 1 / L ^ 5 * (C * ((‖x 0‖ + ‖x 1‖) ^ 4 * |kr K x|)) := by ring
    _ ≤ _ := by linarith

theorem abs_dimInt_kr_le (hC : 0 < C)
    (h : ∀ x, |rem b L x| ≤ C * (‖x 0‖ + ‖x 1‖) ^ 4 / L ^ 5)
    (hL : 1 ≤ L) (x : Pos 2) : |dimInt b L x * kr K x| ≤ 1 / L ^ 3 * maj C K x := by
  have hL0 : 0 < L := by linarith
  have h1 := mul_le_mul_of_nonneg_right (h x) (abs_nonneg (kr K x))
  rw [← abs_mul] at h1
  have e : dimInt b L x * kr K x = ind b x * (1 / L ^ 3 * ddk K x)
      + ind b x * (1 / L ^ 4 * dqk K x) + rem b L x * kr K x := by
    rw [rem, ddk, dqk]
    ring
  have h2 := abs_ind_mul_le b x (1 / L ^ 3 * ddk K x)
  have h3 := abs_ind_mul_le b x (1 / L ^ 4 * dqk K x)
  have p3 : 0 ≤ 1 / L ^ 3 := by positivity
  have p4 : 1 / L ^ 4 ≤ 1 / L ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL (by norm_num))
  have p5 : 1 / L ^ 5 ≤ 1 / L ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL (by norm_num))
  rw [abs_mul _ (ddk K x), abs_of_nonneg p3] at h2
  rw [abs_mul _ (dqk K x), abs_of_nonneg (by positivity : 0 ≤ 1 / L ^ 4)] at h3
  have h4 := mul_le_mul_of_nonneg_right p4 (abs_nonneg (dqk K x))
  have h5 := mul_le_mul_of_nonneg_right p5
    (by positivity : 0 ≤ C * ((‖x 0‖ + ‖x 1‖) ^ 4 * |kr K x|))
  rw [e, maj, abs_mul ((‖x 0‖ + ‖x 1‖) ^ 4),
    abs_of_nonneg (by positivity : 0 ≤ (‖x 0‖ + ‖x 1‖) ^ 4)]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have e2 : C * (‖x 0‖ + ‖x 1‖) ^ 4 / L ^ 5 * |kr K x|
      = 1 / L ^ 5 * (C * ((‖x 0‖ + ‖x 1‖) ^ 4 * |kr K x|)) := by ring
  rw [e2] at h1
  linarith

/-- `‖w‖ ≤ (‖w_W‖ + ‖w'‖) L⁻³`. -/
theorem nrm_wr_le (hL : 1 ≤ L) : nrm (wr L) ≤ (nrm rW + nrm rD) / L ^ 3 := by
  have e : wr L = fun x => 1 / L ^ 3 * rW x + 1 / L ^ 4 * rD x := funext fun x => by
    rw [wr]
    ring
  have p4 : 1 / L ^ 4 ≤ 1 / L ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL (by norm_num))
  rw [e]
  refine (nrm_add_le (memLp_rW.const_mul _)).trans ?_
  rw [nrm_const_mul, nrm_const_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right p4 (nrm_nonneg rD)
  calc _ ≤ 1 / L ^ 3 * nrm rW + 1 / L ^ 3 * nrm rD := by linarith
    _ = _ := by ring

/-- `‖O w‖ ≤ (‖O w_W‖ + ‖O w'‖) L⁻³`. -/
theorem nrm_Owr_le (hO : Obs O K k) (hL : 1 ≤ L) : nrm (fun x : Pos 2 => O (x 0) * wr L x)
    ≤ (nrm (fun x : Pos 2 => O (x 0) * rW x) + nrm fun x : Pos 2 => O (x 0) * rD x) / L ^ 3 := by
  have e : (fun x : Pos 2 => O (x 0) * wr L x)
      = fun x => 1 / L ^ 3 * (O (x 0) * rW x) + 1 / L ^ 4 * (O (x 0) * rD x) := funext fun x => by
    rw [wr]
    ring
  have p4 : 1 / L ^ 4 ≤ 1 / L ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL (by norm_num))
  rw [e]
  refine (nrm_add_le (hO.memLp_rW.const_mul _)).trans ?_
  rw [nrm_const_mul, nrm_const_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right p4 (nrm_nonneg fun x : Pos 2 => O (x 0) * rD x)
  calc _ ≤ 1 / L ^ 3 * nrm (fun x : Pos 2 => O (x 0) * rW x)
        + 1 / L ^ 3 * nrm (fun x : Pos 2 => O (x 0) * rD x) := by linarith
    _ = _ := by ring

/-! ## The second-order term -/

/-- `2 ∫ 𝒱 k w + ∫_b O w² = A_b L⁻⁶ + B_b L⁻⁷ + C_b L⁻⁸ + 2 ∫ rem k w`. -/
theorem second_order_eq (hO : Obs O K k) (hb : 1 ≤ b) (hbL : 3 * b ≤ L) :
    2 * (∫ x, dimInt b L x * kr K x * wr L x) + (∫ x, ind b x * (O (x 0) * wr L x * wr L x))
      = cA O K b / L ^ 6 + cB O K b / L ^ 7 + cC O K b / L ^ 8
        + 2 * ∫ x, rem b L x * kr K x * wr L x := by
  have hL : L ≠ 0 := by linarith
  have mV := memLp_dimInt_mul (memLp_kr hO) hb hbL
  have mdd : MemLp (fun x => ind b x * (1 / L ^ 3 * ddk K x + 1 / L ^ 4 * dqk K x)) 2 volume :=
    memLp_ind (((memLp_ddk hO).const_mul _).add ((memLp_dqk hO).const_mul _)) b
  have mR : MemLp (fun x => rem b L x * kr K x) 2 volume :=
    (mV.sub mdd).ae_eq (.of_forall fun x => by
      simp only [Pi.sub_apply, rem, ddk, dqk, kr]
      ring)
  have jA := Int.of (integrable_ind (integrable_fA hO) b)
  have jB := Int.of (integrable_ind (integrable_fB hO) b)
  have jC := Int.of (integrable_ind (integrable_fC hO) b)
  have jR := Int.of (mR.integrable_mul (memLp_wr L))
  have jO := Int.of (integrable_ind
    ((hO.memLp_mul (memLp_wr L) (memLp_sq_wr L)).integrable_mul (memLp_wr L)) b)
  have jV := Int.of (mV.integrable_mul (memLp_wr L))
  have l := (jV.mul 2).add jO
  have r := (((jA.mul (1 / L ^ 6)).add (jB.mul (1 / L ^ 7))).add (jC.mul (1 / L ^ 8))).add
    (jR.mul 2)
  have e := (l.congr (.of_forall fun x => ?_) rfl).2.symm.trans r.2
  · refine e.trans ?_
    simp only [Pi.mul_apply, cA, cB, cC]
    ring
  · simp only [Pi.mul_apply, rem, fA, fB, fC, ddk, dqk, kr, wr]
    field_simp
    ring

/-! ## The error -/

/-- `e^{-b/C} ≤ M b² (b⁸)⁻⁸`. -/
theorem exp_small {C : ℝ} (hC : 0 < C) : ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, 1 ≤ b →
    Real.exp (-b / C) ≤ M * (b ^ 2 / (b ^ 8) ^ 8) := by
  refine ⟨C ^ 62 * (Nat.factorial 62), by positivity, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have h := Real.pow_div_factorial_le_exp (b / C) (by positivity) 62
  have h1 : 0 < (b / C) ^ 62 / (Nat.factorial 62) := by positivity
  rw [neg_div, Real.exp_neg]
  refine (inv_anti₀ h1 h).trans (le_of_eq ?_)
  rw [div_pow]
  field_simp

/-- `a L⁻ᵐ c L⁻ⁿ ≤ a c E` if `m + n ≥ 8` and `L⁻⁸ ≤ E`. -/
theorem mul_pow_le {L E a c : ℝ} (hL : 1 ≤ L) (hE : 1 / L ^ 8 ≤ E) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {m n : ℕ} (hmn : 8 ≤ m + n) : a / L ^ m * (c / L ^ n) ≤ a * c * E := by
  have h1 : 1 / L ^ (m + n) ≤ 1 / L ^ 8 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL hmn)
  calc a / L ^ m * (c / L ^ n) = a * c * (1 / L ^ (m + n)) := by
        rw [pow_add]
        ring
    _ ≤ a * c * E := mul_le_mul_of_nonneg_left (h1.trans hE) (mul_nonneg ha hc)

/-- `|∫ f g| ≤ a c E` if `‖f‖ ≤ a L⁻ᵐ`, `‖g‖ ≤ c L⁻ⁿ`. -/
theorem abs_integral_le {L E a c : ℝ} (hL : 1 ≤ L) (hE : 1 / L ^ 8 ≤ E) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {f g : Pos 2 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {m n : ℕ}
    (hmn : 8 ≤ m + n) (h1 : nrm f ≤ a / L ^ m) (h2 : nrm g ≤ c / L ^ n) :
    |∫ x, f x * g x| ≤ a * c * E :=
  (abs_integral_mul_le hf hg).trans ((mul_le_mul h1 h2 (nrm_nonneg _) (by positivity)).trans
    (mul_pow_le hL hE ha hc hmn))

/-- `∫_b O |ρ|² ≤ 2 b² ‖ρ‖²`. -/
theorem abs_integral_rho_le (hO : Obs O K k) {b : ℝ} (hb : 1 ≤ b) (ρ : H1Fun 2) {t : ℝ}
    (h : ρ.h1N ≤ t) : |∫ x, ind b x * O (x 0) * ‖ρ.ψ x‖ ^ 2| ≤ 2 * b ^ 2 * t ^ 2 := by
  have iρ := (memLp_two_iff_integrable_sq_norm ρ.ψ_memLp.aestronglyMeasurable).1 ρ.ψ_memLp
  have b2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have h1 : ‖∫ x, ind b x * O (x 0) * ‖ρ.ψ x‖ ^ 2‖ ≤ ∫ x, 2 * b ^ 2 * ‖ρ.ψ x‖ ^ 2 := by
    refine norm_integral_le_of_norm_le (iρ.const_mul _) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ρ.ψ x‖)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases ind_cases b x with h1 | h1 <;> rw [h1.1]
    · rw [one_mul]
      refine (hO.leO _).trans ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1.2.1 2
      linarith
    · rw [zero_mul, abs_zero]
      positivity
  rw [integral_const_mul, ← nrm_sq ρ.ψ_memLp, Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left₀ (nrm_nonneg _) ((nrm_le_h1N ρ).trans h) 2

/-- Elementary facts on `L = b⁸`. -/
theorem scale_facts {b : ℝ} (hb : 2 ≤ b) : 1 ≤ b ^ 8 ∧ b ≤ b ^ 8 / 8 ∧ 3 * b ≤ b ^ 8 ∧
    1 / (b ^ 8) ^ 8 ≤ b ^ 2 / (b ^ 8) ^ 8 := by
  have h1 : (8 : ℝ) ≤ b ^ 7 :=
    (by norm_num : (8 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hb 7)
  have h2 : 8 * b ≤ b ^ 8 := by
    rw [pow_succ' b 7]
    nlinarith
  have h3 : 1 ≤ b ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  gcongr

/-- **The moment of `O` in the localised piece**: `∫ O |ψ|² = |κ|² (A_b L⁻⁶ + B_b L⁻⁷ + C_b L⁻⁸)` up
to `C b² L⁻⁸`, `L = b⁸`, with `C` depending on `O` and on the constant `C₀` of the piece only. -/
theorem expansion (h5 : K5_Multipole) (h8 : K8_NewtonHydrogen) (hO : Obs O K k) {C₀ : ℝ}
    (hC₀ : 0 < C₀) : ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b → ∀ (ψ ξ ρ : H1Fun 2) (κ : ℂ) (δ : ℝ),
      Loc C₀ b ψ ξ ρ κ δ →
      |(∫ x : Pos 2, O (x 0) * ‖ψ.ψ x‖ ^ 2) - ‖κ‖ ^ 2 * (cA O K b / ((b : ℝ) ^ 8) ^ 6
        + cB O K b / ((b : ℝ) ^ 8) ^ 7 + cC O K b / ((b : ℝ) ^ 8) ^ 8)|
      ≤ C * ((b : ℝ) ^ 2 / ((b : ℝ) ^ 8) ^ 8) := by
  obtain ⟨C₅, hC₅, -, h5⟩ := h5
  obtain ⟨C₈, hC₈, h8⟩ := newton h8 hO.polyK
  obtain ⟨M₁, hM₁, e1⟩ := exp_small one_pos
  obtain ⟨M₂, hM₂, e2⟩ := exp_small hC₀
  obtain ⟨gG, hgG⟩ : ∃ t, t = nrm (maj C₅ K) := ⟨_, rfl⟩
  obtain ⟨gw, hgw⟩ : ∃ t, t = nrm rW + nrm rD := ⟨_, rfl⟩
  obtain ⟨gO, hgO⟩ : ∃ t, t = nrm (fun x : Pos 2 => O (x 0) * rW x)
    + nrm (fun x : Pos 2 => O (x 0) * rD x) := ⟨_, rfl⟩
  obtain ⟨gk, hgk⟩ : ∃ t, t = nrm (kr K) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ t, t = k.h1N := ⟨_, rfl⟩
  have pG : 0 ≤ gG := hgG ▸ nrm_nonneg _
  have pw : 0 ≤ gw := hgw ▸ add_nonneg (nrm_nonneg _) (nrm_nonneg _)
  have pO : 0 ≤ gO := hgO ▸ add_nonneg (nrm_nonneg _) (nrm_nonneg _)
  have pk : 0 ≤ gk := hgk ▸ nrm_nonneg _
  have pN : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
  have hbig : 0 ≤ 4 * (C₈ * M₁) + 4 * (gG * C₀) + 4 * (C₀ * gk * C₀) + 4 * (C₀ * M₂ * N)
    + 4 * (gO * C₀) + 2 * C₀ ^ 2 + 4 * (gG * gw) := by positivity
  refine ⟨C₀ + 2 + (4 * (C₈ * M₁) + 4 * (gG * C₀) + 4 * (C₀ * gk * C₀) + 4 * (C₀ * M₂ * N)
    + 4 * (gO * C₀) + 2 * C₀ ^ 2 + 4 * (gG * gw)), by linarith, fun b hb ψ ξ ρ κ δ h => ?_⟩
  have hb2 : (2 : ℝ) ≤ b := by linarith
  have hbC : C₀ ≤ b := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have f1 := first_moment hO h hb1 (scale_facts hb2).2.2.1
  have f2 := moment_eq hO h
  have f3 := second_order_eq hO hb1 (scale_facts hb2).2.2.1
  obtain ⟨-, -, -, hkap, hdel, hxi, -, hrho⟩ := id h
  have hre := h.re_xi
  obtain ⟨hL1, hbL8, h3L, L8⟩ := scale_facts hb2
  have e1 := e1 b hb1
  have e2 := e2 b hb1
  generalize (b : ℝ) ^ 8 = L at *
  have hL0 : 0 < L := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = (b : ℝ) ^ 2 / L ^ 8 := ⟨_, rfl⟩
  rw [← hE] at L8 e1 e2 ⊢
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ 1 / L ^ 8).trans L8
  -- the size of `κ`
  have hκ2 : ‖κ‖ ^ 2 ≤ 2 := by
    have h1 := (abs_le.1 hkap).2
    have h2 : C₀ / L ^ 6 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : L ≤ L ^ 6 := le_self_pow₀ hL1 (by norm_num)
      linarith
    linarith
  have hκ0 := norm_nonneg κ
  have hκ : ‖κ‖ ≤ 2 := le_of_sq_le_sq (hκ2.trans (by norm_num)) (by norm_num)
  -- the ingredients
  have hrem : ∀ x, |rem b L x| ≤ C₅ * (‖x 0‖ + ‖x 1‖) ^ 4 / L ^ 5 :=
    abs_rem_le hC₅ h5 hL0 hbL8
  have mk : MemLp (kr K) 2 volume := memLp_kr hO
  have mV : MemLp (fun x => dimInt b L x * kr K x) 2 volume := memLp_dimInt_mul mk hb1 h3L
  have mG := memLp_maj hO C₅
  have nV : nrm (fun x => dimInt b L x * kr K x) ≤ gG / L ^ 3 := by
    refine (nrm_mono (mG.const_mul (1 / L ^ 3)) (abs_dimInt_kr_le hC₅ hrem hL1)).trans ?_
    rw [nrm_const_mul, abs_of_nonneg (by positivity), hgG]
    exact le_of_eq (by ring)
  have nR : nrm (fun x => rem b L x * kr K x) ≤ gG / L ^ 5 := by
    refine (nrm_mono (mG.const_mul (1 / L ^ 5)) (abs_rem_kr_le hrem hL0)).trans ?_
    rw [nrm_const_mul, abs_of_nonneg (by positivity), hgG]
    exact le_of_eq (by ring)
  have mR : MemLp (fun x => rem b L x * kr K x) 2 volume := by
    refine (mG.const_mul (1 / L ^ 5)).mono' ?_ (.of_forall (abs_rem_kr_le hrem hL0))
    exact (measurable_rem b L).aestronglyMeasurable.mul mk.aestronglyMeasurable
  have mw := memLp_wr L
  have nw := nrm_wr_le hL1
  have mOw := hO.memLp_mul mw (memLp_sq_wr L)
  have nOw := nrm_Owr_le hO hL1
  rw [← hgw] at nw
  rw [← hgO] at nOw
  have mr := memLp_reK κ ρ
  have me := memLp_reK κ ξ
  have nr : nrm (reK κ ρ) ≤ 2 * C₀ / L ^ 5 := by
    rw [mul_div_assoc]
    exact (nrm_reK_le κ ρ).trans (mul_le_mul hκ hrho (Real.sqrt_nonneg _) (by norm_num))
  have ne : nrm (reK κ ξ) ≤ 2 * C₀ / L ^ 3 := by
    rw [mul_div_assoc]
    exact (nrm_reK_le κ ξ).trans (mul_le_mul hκ hxi (Real.sqrt_nonneg _) (by norm_num))
  have p2 : 0 ≤ 2 * C₀ := by positivity
  -- the errors
  have q1 := (h8 b L hb1 h3L).trans (mul_le_mul_of_nonneg_left (by simpa using e1) hC₈.le)
  have q2 := abs_integral_le hL1 L8 pG p2 mV mr (by norm_num) nV nr
  have q3 : |δ * ∫ x, kr K x * reK κ ξ x| ≤ C₀ * (gk * (2 * C₀)) * E := by
    rw [abs_mul]
    refine (mul_le_mul hdel ((abs_integral_mul_le mk me).trans (mul_le_mul (le_of_eq hgk.symm) ne
      (nrm_nonneg _) pk)) (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact mul_pow_le hL1 L8 hC₀.le (by positivity) (by norm_num)
  have q4 := abs_integral_le hL1 L8 pO p2 (memLp_ind mOw b) mr (by norm_num)
    ((nrm_ind_le mOw b).trans nOw) nr
  have q5 : |∫ x, ind b x * O (x 0) * ‖ρ.ψ x‖ ^ 2| ≤ 2 * C₀ ^ 2 * E := by
    refine (abs_integral_rho_le hO hb1 ρ hrho).trans ?_
    have h3 : (b : ℝ) ^ 2 / L ^ 10 ≤ E := by
      rw [hE]
      have : L ^ 8 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
      gcongr
    calc _ = 2 * C₀ ^ 2 * ((b : ℝ) ^ 2 / L ^ 10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have q6 := abs_integral_le hL1 L8 pG pw mR mw (by norm_num) nR nw
  have q7 : ‖κ‖ * (C₀ * Real.exp (-(b : ℝ) / C₀) * k.h1N) ≤ 2 * (C₀ * (M₂ * E) * N) := by
    rw [← hN]
    exact mul_le_mul hκ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC₀.le) pN)
      (by positivity) (by norm_num)
  -- the identities
  have f4 : ∫ x : Pos 2, dimInt b L x * kr K x * reK κ ξ x
      = (∫ x, dimInt b L x * kr K x * reK κ ρ x)
        - ‖κ‖ ^ 2 * ∫ x, dimInt b L x * kr K x * wr L x := by
    have j := (Int.of (mV.integrable_mul mr)).sub
      ((Int.of (mV.integrable_mul mw)).mul (‖κ‖ ^ 2))
    refine (j.congr (.of_forall fun x => ?_) rfl).2
    simp only [Pi.mul_apply, hre]
    ring
  have ek : ∀ x : Pos 2, K (x 0) * pairGs x = kr K x := fun _ => rfl
  simp only [ek] at f1 q1
  have f5 : ∫ x, ind b x * (O (x 0) * wr L x * reK κ ρ x)
      = ∫ x, (ind b x * (O (x 0) * wr L x)) * reK κ ρ x :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [f4] at f1
  rw [f2, f5]
  have f1' := f1.trans q7
  clear f1 f2 f4 f5 q7 hre h nV nR nr ne nw nOw mr me mOw mw mR mG mV mk hrem
  generalize ∫ x : Pos 2, O (x 0) * pairGs x * reK κ ξ x = T at *
  generalize ∫ x, ind b x * (O (x 0) * wr L x * wr L x) = J at *
  generalize ∫ x, dimInt b L x * kr K x * pairGs x = I₁ at *
  generalize ∫ x, dimInt b L x * kr K x * reK κ ρ x = I₂ at *
  generalize ∫ x, kr K x * reK κ ξ x = I₃ at *
  generalize ∫ x, (ind b x * (O (x 0) * wr L x)) * reK κ ρ x = I₄ at *
  generalize ∫ x, ind b x * O (x 0) * ‖ρ.ψ x‖ ^ 2 = I₅ at *
  generalize ∫ x, rem b L x * kr K x * wr L x = I₆ at *
  generalize ∫ x, dimInt b L x * kr K x * wr L x = I₇ at *
  generalize cA O K b / L ^ 6 + cB O K b / L ^ 7 + cC O K b / L ^ 8 = S at *
  have key : 2 * T + ‖κ‖ ^ 2 * J - 2 * I₄ + I₅ - ‖κ‖ ^ 2 * S
      = 2 * (T + ‖κ‖ ^ 2 * I₁ + (I₂ - ‖κ‖ ^ 2 * I₇) - δ * I₃) - 2 * (‖κ‖ ^ 2 * I₁) - 2 * I₂
        + 2 * (δ * I₃) - 2 * I₄ + I₅ + 2 * (‖κ‖ ^ 2 * I₆) := by
    have : J = S + 2 * I₆ - 2 * I₇ := by linarith
    rw [this]
    ring
  have r1 : |‖κ‖ ^ 2 * I₁| ≤ 2 * (C₈ * (M₁ * E)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hκ2 q1 (abs_nonneg _) (by norm_num)
  have r6 : |‖κ‖ ^ 2 * I₆| ≤ 2 * (gG * gw * E) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hκ2 q6 (abs_nonneg _) (by norm_num)
  rw [key]
  have hpos : 0 ≤ (C₀ + 2) * E := by positivity
  rw [abs_le] at f1' q2 q3 q4 q5 r1 r6 ⊢
  constructor <;> linarith [f1'.1, f1'.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, r1.1,
    r1.2, r6.1, r6.2]

end C6b

end D69N
