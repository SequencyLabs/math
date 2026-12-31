/-
D69N formalization, route node H6 (`H6_Responses`), auxiliary file: the classical divergence of
the gradient of `(α + β r) H φ` away from the origin.
-/
module

public import D69N.Route.ResponsesAuxBase
public import D69N.Route.ResponsesAuxHarm

/-!
# The classical Laplacian of `(α + β r) H φ`

On `ℝ³ \ {0}` write `F(r) = (α + β r) e^{-r}/√π`, `w = F'`, `q = w/r`.  The gradient components of
`u = H F(r)` are `G_b(z) = H z · z_b q(r) + ∂_b H z · F(r)` (`respGrad_eq`), and, with Euler's
relation and `ΔH = 0`,

  `∑_b ∂_b G_b = H (w' + (2ℓ + 2) w / r)`   (`sum_pd3_gradComp`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-- `F(r) = (α + β r) e^{-r}/√π`. -/
noncomputable def Fr (α β r : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * (α * Real.exp (-r) + β * (r * Real.exp (-r)))

/-- `w(r) = F'(r)`. -/
noncomputable def wr (α β r : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * (-(α * Real.exp (-r)) + β * ((1 - r) * Real.exp (-r)))

/-- `w'(r)`. -/
noncomputable def w1r (α β r : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * (Real.exp (-r) * (α + β * (r - 2)))

/-- `q(r) = w(r)/r`. -/
noncomputable def qr (α β r : ℝ) : ℝ := wr α β r / r

theorem hasDerivAt_Fr (α β r : ℝ) : HasDerivAt (Fr α β) (wr α β r) r := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-r) * -1) r :=
    HasDerivAt.exp ((hasDerivAt_id r).neg)
  have h2 := (((h1.const_mul α).add ((hasDerivAt_mul_exp_neg r).const_mul β)).const_mul
    (Real.sqrt Real.pi)⁻¹)
  refine h2.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) 
  · simp only [wr]; ring
  · simp [Fr]

theorem hasDerivAt_wr (α β r : ℝ) : HasDerivAt (wr α β) (w1r α β r) r := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-r) * -1) r :=
    HasDerivAt.exp ((hasDerivAt_id r).neg)
  have h3 : HasDerivAt (fun s : ℝ => (1 - s) * Real.exp (-s))
      ((-1) * Real.exp (-r) + (1 - r) * (Real.exp (-r) * -1)) r :=
    ((hasDerivAt_id r).const_sub 1).mul h1
  have h2 := (((h1.const_mul α).neg).add (h3.const_mul β)).const_mul (Real.sqrt Real.pi)⁻¹
  refine h2.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · simp only [w1r]; ring
  · simp [wr]

theorem hasDerivAt_qr (α β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (qr α β) ((w1r α β r * r - wr α β r * 1) / r ^ 2) r :=
  (hasDerivAt_wr α β r).div (hasDerivAt_id r) hr

theorem contDiff_wr (α β : ℝ) : ContDiff ℝ ∞ (wr α β) := by
  unfold wr
  fun_prop

theorem contDiff_Fr (α β : ℝ) : ContDiff ℝ ∞ (Fr α β) := by
  unfold Fr
  fun_prop

theorem contDiffAt_qr (α β : ℝ) {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ (qr α β) r :=
  (contDiff_wr α β).contDiffAt.div contDiff_id.contDiffAt hr

/-- The chain rule for a function of the single electron: `∂_b (G ∘ x₀) = (∂_b G) ∘ x₀`, at a
point where `G` is differentiable. -/
theorem partialDeriv_comp_eval {G : E3 → ℝ} (b : Fin 3) (x : Pos 1)
    (hG : DifferentiableAt ℝ G (x 0)) :
    partialDeriv (fun x : Pos 1 => ((G (x 0) : ℝ) : ℂ)) 0 b x = ((pd3 G b (x 0) : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun x : Pos 1 => G (x 0))
      ((fderiv ℝ G (x 0)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0))
      x := hG.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h
  have e : (fun x : Pos 1 => ((G (x 0) : ℝ) : ℂ)) = Complex.ofRealCLM ∘ fun x : Pos 1 => G (x 0) :=
    rfl
  rw [partialDeriv, e, h2.fderiv]
  simp [pd3]

/-- The gradient component `G_b = H · z_b q(r) + ∂_b H · F(r)` of `H F(r)`, on `ℝ³`. -/
noncomputable def gradComp (H : E3 → ℝ) (α β : ℝ) (b : Fin 3) (z : E3) : ℝ :=
  H z * (z b * qr α β ‖z‖) + pd3 H b z * Fr α β ‖z‖

theorem respGrad_eq {H : E3 → ℝ} (hH : Differentiable ℝ H) (α β : ℝ) (b : Fin 3) (x : Pos 1) :
    respGrad H α β b x = ((gradComp H α β b (x 0) : ℝ) : ℂ) := by
  unfold respGrad
  rw [partialDeriv_comp_eval b x (hH (x 0))]
  simp only [baseG, baseF, hydrogenTrialGrad, rExpGrad, hydrogenTrial, rExp, gradComp, qr, wr, Fr,
    sub_zero, one_mul]
  push_cast
  ring

theorem resp_eq_real (H : E3 → ℝ) (α β : ℝ) (x : Pos 1) :
    resp H α β x = ((H (x 0) * Fr α β ‖x 0‖ : ℝ) : ℂ) := by
  simp only [resp, hyd, Fr]
  push_cast
  ring

theorem contDiff_pd3 {H : E3 → ℝ} (hH : ContDiff ℝ ∞ H) (b : Fin 3) : ContDiff ℝ ∞ (pd3 H b) :=
  (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pd3_gradComp {H : E3 → ℝ} (hH : ContDiff ℝ ∞ H) (α β : ℝ) (b : Fin 3) {z : E3}
    (hz : z ≠ 0) :
    pd3 (gradComp H α β b) b z
      = pd3 H b z * (z b * qr α β ‖z‖)
        + H z * (qr α β ‖z‖ + z b * (((w1r α β ‖z‖ * ‖z‖ - wr α β ‖z‖ * 1) / ‖z‖ ^ 2)
            * (z b / ‖z‖)))
        + pd3 (pd3 H b) b z * Fr α β ‖z‖ + pd3 H b z * (wr α β ‖z‖ * (z b / ‖z‖)) := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hH1 : HasFDerivAt H (fderiv ℝ H z) z :=
    (hH.differentiable (by simp) z).hasFDerivAt
  have hzb : HasFDerivAt (fun z : E3 => z b) (EuclideanSpace.proj b : E3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj b : E3 →L[ℝ] ℝ).hasFDerivAt
  have hn := hasFDerivAt_norm_E3 hz
  have hq := (hasDerivAt_qr α β hr).comp_hasFDerivAt z hn
  have hF := (hasDerivAt_Fr α β ‖z‖).comp_hasFDerivAt z hn
  have hPb : HasFDerivAt (pd3 H b) (fderiv ℝ (pd3 H b) z) z :=
    ((contDiff_pd3 hH b).differentiable (by simp) z).hasFDerivAt
  have total := (hH1.mul (hzb.mul hq)).add (hPb.mul hF)
  have htot : HasFDerivAt (gradComp H α β b) _ z := total
  have e : pd3 (gradComp H α β b) b z = fderiv ℝ (gradComp H α β b) z
      (EuclideanSpace.single b (1 : ℝ)) := rfl
  rw [e, htot.fderiv]
  have e2 : fderiv ℝ H z (EuclideanSpace.single b (1 : ℝ)) = pd3 H b z := rfl
  have e3 : fderiv ℝ (pd3 H b) z (EuclideanSpace.single b (1 : ℝ)) = pd3 (pd3 H b) b z := rfl
  simp [e2, e3, EuclideanSpace.inner_single_right]
  ring

theorem sum_sq_coord (z : E3) : ∑ b : Fin 3, z b ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun b _ => by rw [Real.norm_eq_abs, sq_abs]

/-- **The classical divergence of the gradient of `H F(r)`**: `H (w' + (2ℓ + 2) w / r)`. -/
theorem sum_pd3_gradComp {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) (α β : ℝ) {z : E3}
    (hz : z ≠ 0) :
    ∑ b : Fin 3, pd3 (gradComp H α β b) b z
      = H z * (w1r α β ‖z‖ + (2 * l + 2) * (wr α β ‖z‖ / ‖z‖)) := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hE := hD.euler z
  have hL := hD.lap z
  have hS := sum_sq_coord z
  simp only [Fin.sum_univ_three] at hE hL hS ⊢
  simp only [pd3_gradComp hD.smooth α β _ hz]
  have hq : qr α β ‖z‖ = wr α β ‖z‖ / ‖z‖ := rfl
  rw [hq]
  have key : ∀ (E S Lp : ℝ), E = l * H z → S = ‖z‖ ^ 2 → Lp = 0 →
      E * (wr α β ‖z‖ / ‖z‖ + wr α β ‖z‖ / ‖z‖) + 3 * (H z * (wr α β ‖z‖ / ‖z‖))
        + S * (H z * ((w1r α β ‖z‖ * ‖z‖ - wr α β ‖z‖ * 1) / ‖z‖ ^ 2) / ‖z‖)
        + Lp * Fr α β ‖z‖
      = H z * (w1r α β ‖z‖ + (2 * l + 2) * (wr α β ‖z‖ / ‖z‖)) := by
    intro E S Lp h1 h2 h3
    rw [h1, h2, h3]
    field_simp
    ring
  have := key _ _ _ hE hS hL
  rw [← this]
  ring

/-! ## Integrability of the singular terms -/

/-- `(1 + 1/r)(1 + r)^m e^{-r}` is integrable on `ℝ³`. -/
theorem integrable_dom (m : ℕ) :
    Integrable (fun x : Pos 1 =>
      (1 + 1 / ‖x 0‖) * ((1 + ‖x 0‖) ^ m * Real.exp (-‖x 0‖))) := by
  rw [integrable_pos_one_iff (fun z : E3 => (1 + 1 / ‖z‖) * ((1 + ‖z‖) ^ m * Real.exp (-‖z‖))),
    integrable_comp_norm_E3_iff (fun r : ℝ => (1 + 1 / r) * ((1 + r) ^ m * Real.exp (-r)))]
  have h0 := integrableOn_pow_mul_exp_neg 1 one_pos 0
  have h2 := integrableOn_pow_mul_exp_neg 1 one_pos (m + 2)
  refine ((h0.add h2).const_mul (2 ^ (m + 2))).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun r : ℝ =>
      r ^ 2 * ((1 + 1 / r) * ((1 + r) ^ m * Real.exp (-r)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr
    have hp : 0 ≤ (1 + r) ^ m * Real.exp (-r) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e1 : r ^ 2 * ((1 + 1 / r) * ((1 + r) ^ m * Real.exp (-r)))
        = (r ^ 2 + r) * ((1 + r) ^ m * Real.exp (-r)) := by field_simp
    rw [e1]
    have h3 : (r ^ 2 + r) * ((1 + r) ^ m * Real.exp (-r)) ≤ (1 + r) ^ (m + 2) * Real.exp (-r) := by
      have : r ^ 2 + r ≤ (1 + r) ^ 2 := by nlinarith
      calc (r ^ 2 + r) * ((1 + r) ^ m * Real.exp (-r))
          ≤ (1 + r) ^ 2 * ((1 + r) ^ m * Real.exp (-r)) :=
            mul_le_mul_of_nonneg_right this hp
        _ = (1 + r) ^ (m + 2) * Real.exp (-r) := by ring
    have h4 := one_add_pow_le (m + 2) hr0.le
    have he := Real.exp_pos (-r)
    calc (r ^ 2 + r) * ((1 + r) ^ m * Real.exp (-r)) ≤ (1 + r) ^ (m + 2) * Real.exp (-r) := h3
      _ ≤ 2 ^ (m + 2) * (1 + r ^ (m + 2)) * Real.exp (-r) :=
          mul_le_mul_of_nonneg_right h4 he.le
      _ = 2 ^ (m + 2) * ((r ^ 0 * Real.exp (-(1 * r))) + r ^ (m + 2) * Real.exp (-(1 * r))) := by
          simp only [pow_zero, one_mul]; ring

/-- The dominating function of the singular terms. -/
noncomputable def domF (m : ℕ) (x : Pos 1) : ℝ :=
  (1 + 1 / ‖x 0‖) * ((1 + ‖x 0‖) ^ m * Real.exp (-‖x 0‖))

theorem domF_nonneg (m : ℕ) (x : Pos 1) : 0 ≤ domF m x := by unfold domF; positivity

/-- A measurable function dominated by `K · domF m`, times a test function, is integrable. -/
theorem integrable_mul_of_dom {u : Pos 1 → ℂ} (hu : AEStronglyMeasurable u volume) {K : ℝ} {m : ℕ}
    (hb : ∀ x, ‖u x‖ ≤ K * domF m x) {ψ : Pos 1 → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Integrable (fun x => ψ x * u x) := by
  obtain ⟨Cψ, hCψ⟩ := hψ.bounded_above_of_compact_support hψc
  have hC0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  refine ((integrable_dom m).const_mul (Cψ * K)).mono' (hψ.aestronglyMeasurable.mul hu)
    (.of_forall fun x => ?_)
  rw [norm_mul]
  calc ‖ψ x‖ * ‖u x‖ ≤ Cψ * (K * domF m x) :=
        mul_le_mul (hCψ x) (hb x) (norm_nonneg _) hC0
    _ = Cψ * K * ((1 + 1 / ‖x 0‖) * ((1 + ‖x 0‖) ^ m * Real.exp (-‖x 0‖))) := by
        unfold domF; ring

/-- A function dominated by `K · domF m` and measurable is integrable. -/
theorem integrable_of_dom {u : Pos 1 → ℂ} (hu : AEStronglyMeasurable u volume) {K : ℝ} {m : ℕ}
    (hb : ∀ x, ‖u x‖ ≤ K * domF m x) : Integrable u :=
  ((integrable_dom m).const_mul K).mono' hu
    (.of_forall fun x => (hb x).trans_eq (by unfold domF; ring))

theorem abs_wr_le (α β : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |wr α β r| ≤ (Real.sqrt Real.pi)⁻¹ * (|α| + 2 * |β|) * ((1 + r) * Real.exp (-r)) := by
  have hc : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  have he := Real.exp_pos (-r)
  unfold wr
  rw [abs_mul, abs_of_nonneg hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 : |-(α * Real.exp (-r)) + β * ((1 - r) * Real.exp (-r))|
      ≤ |α| * Real.exp (-r) + |β| * ((1 + r) * Real.exp (-r)) := by
    calc _ ≤ |-(α * Real.exp (-r))| + |β * ((1 - r) * Real.exp (-r))| := abs_add_le _ _
      _ = |α| * Real.exp (-r) + |β| * (|1 - r| * Real.exp (-r)) := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos he]
      _ ≤ _ := by
          have : |1 - r| ≤ 1 + r := by rw [abs_sub_le_iff]; constructor <;> linarith
          gcongr
  refine h1.trans ?_
  nlinarith [abs_nonneg α, abs_nonneg β, mul_nonneg (abs_nonneg α) (mul_nonneg hr he.le),
    mul_nonneg (abs_nonneg β) (mul_nonneg hr he.le), mul_nonneg (abs_nonneg β) he.le]

theorem abs_w1r_le (α β : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |w1r α β r| ≤ (Real.sqrt Real.pi)⁻¹ * (|α| + 2 * |β|) * ((1 + r) * Real.exp (-r)) := by
  have hc : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  have he := Real.exp_pos (-r)
  unfold w1r
  rw [abs_mul, abs_of_nonneg hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [abs_mul, abs_of_pos he]
  have h1 : |α + β * (r - 2)| ≤ |α| + |β| * (r + 2) := by
    calc _ ≤ |α| + |β * (r - 2)| := abs_add_le _ _
      _ = |α| + |β| * |r - 2| := by rw [abs_mul]
      _ ≤ _ := by
          have : |r - 2| ≤ r + 2 := by rw [abs_sub_le_iff]; constructor <;> linarith
          gcongr
  calc Real.exp (-r) * |α + β * (r - 2)| ≤ Real.exp (-r) * (|α| + |β| * (r + 2)) :=
        mul_le_mul_of_nonneg_left h1 he.le
    _ ≤ _ := by
        nlinarith [abs_nonneg α, abs_nonneg β, mul_nonneg (abs_nonneg α) (mul_nonneg hr he.le),
          mul_nonneg (abs_nonneg β) (mul_nonneg hr he.le), mul_nonneg (abs_nonneg β) he.le]

/-- The classical Laplacian `H (w' + (2ℓ + 2) w/r)` of `H F(r)`. -/
noncomputable def Ldr (H : E3 → ℝ) (l : ℕ) (α β : ℝ) (z : E3) : ℝ :=
  H z * (w1r α β ‖z‖ + (2 * l + 2) * (wr α β ‖z‖ / ‖z‖))

/-- The right-hand side `[ℓα/r + (ℓ+1)β(1 - 1/r)] H φ`. -/
noncomputable def Gr (H : E3 → ℝ) (l : ℕ) (α β : ℝ) (z : E3) : ℝ :=
  (l * α / ‖z‖ + (l + 1) * β * (1 - 1 / ‖z‖)) * H z * hyd z

theorem norm_Ldr_le {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) (α β : ℝ) :
    ∃ (K : ℝ) (m : ℕ), ∀ x : Pos 1,
      ‖((Ldr H l α β (x 0) : ℝ) : ℂ)‖ ≤ K * domF m x := by
  obtain ⟨C, d, hC, hH, -⟩ := hD.bound
  set B : ℝ := (Real.sqrt Real.pi)⁻¹ * (|α| + 2 * |β|) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨C * B * (2 * l + 3), d + 1, fun x => ?_⟩
  set r := ‖x 0‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hi : 0 ≤ 1 / r := by positivity
  have he := Real.exp_pos (-r)
  set P : ℝ := B * ((1 + r) * Real.exp (-r)) with hP
  have hP0 : 0 ≤ P := by positivity
  have h1 : |w1r α β r| ≤ P := abs_w1r_le α β hr0
  have h2 : |wr α β r / r| ≤ P * (1 / r) := by
    rw [abs_div, abs_of_nonneg hr0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_wr_le α β hr0) hi
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h3 : |w1r α β r + (2 * l + 2) * (wr α β r / r)| ≤ (2 * l + 3) * P * (1 + 1 / r) := by
    calc _ ≤ |w1r α β r| + |(2 * (l : ℝ) + 2) * (wr α β r / r)| := abs_add_le _ _
      _ = |w1r α β r| + (2 * l + 2) * |wr α β r / r| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * l + 2 by positivity)]
      _ ≤ P + (2 * l + 2) * (P * (1 / r)) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ _ := by
          nlinarith [mul_nonneg hP0 hi, mul_nonneg hl hP0, mul_nonneg (mul_nonneg hl hP0) hi]
  rw [Complex.norm_real, Real.norm_eq_abs, Ldr, abs_mul]
  have h4 := hH (x 0)
  calc |H (x 0)| * |w1r α β ‖x 0‖ + (2 * l + 2) * (wr α β ‖x 0‖ / ‖x 0‖)|
      ≤ (C * (1 + r) ^ d) * ((2 * l + 3) * P * (1 + 1 / r)) :=
        mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
    _ = C * B * (2 * l + 3) * domF (d + 1) x := by
        unfold domF; rw [← hr, hP]; ring

theorem norm_Gr_le {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) (α β : ℝ) :
    ∃ (K : ℝ) (m : ℕ), ∀ x : Pos 1,
      ‖((Gr H l α β (x 0) : ℝ) : ℂ)‖ ≤ K * domF m x := by
  obtain ⟨C, d, hC, hH, -⟩ := hD.bound
  refine ⟨(l * |α| + (l + 1) * |β|) * C * (Real.sqrt Real.pi)⁻¹, d, fun x => ?_⟩
  set r := ‖x 0‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hi : 0 ≤ 1 / r := by positivity
  have he := Real.exp_pos (-r)
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h1 : |l * α / r + (l + 1) * β * (1 - 1 / r)| ≤ (l * |α| + (l + 1) * |β|) * (1 + 1 / r) := by
    calc _ ≤ |(l : ℝ) * α / r| + |((l : ℝ) + 1) * β * (1 - 1 / r)| := abs_add_le _ _
      _ ≤ l * |α| * (1 / r) + (l + 1) * |β| * (1 + 1 / r) := by
          refine add_le_add ?_ ?_
          · rw [abs_div, abs_of_nonneg hr0, abs_mul, abs_of_nonneg hl, div_eq_mul_one_div]
          · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |1 - 1 / r| ≤ |1| + |1 / r| := abs_sub _ _
              _ = 1 + 1 / r := by rw [abs_one, abs_of_nonneg hi]
      _ ≤ _ := by
          nlinarith [mul_nonneg hl (abs_nonneg α),
            mul_nonneg hl (mul_nonneg (abs_nonneg α) hi),
            mul_nonneg (abs_nonneg β) hi, mul_nonneg hl (abs_nonneg β),
            mul_nonneg (mul_nonneg hl (abs_nonneg β)) hi]
  have hyd' : |hyd (x 0)| ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-r) := by
    unfold hyd
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
  rw [Complex.norm_real, Real.norm_eq_abs, Gr, abs_mul, abs_mul]
  have h4 := hH (x 0)
  calc |l * α / ‖x 0‖ + (l + 1) * β * (1 - 1 / ‖x 0‖)| * |H (x 0)| * |hyd (x 0)|
      ≤ ((l * |α| + (l + 1) * |β|) * (1 + 1 / r)) * (C * (1 + r) ^ d)
        * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-r)) :=
        mul_le_mul (mul_le_mul h1 h4 (abs_nonneg _) (by positivity)) hyd' (abs_nonneg _)
          (by positivity)
    _ = (l * |α| + (l + 1) * |β|) * C * (Real.sqrt Real.pi)⁻¹ * domF d x := by
        unfold domF; rw [← hr]; ring

/-- **The pointwise equation** `-½ Δu + (-1/r + ½) u = [ℓα/r + (ℓ+1)β(1 - 1/r)] H φ` for
`u = H F(r)`, away from the origin. -/
theorem local_identity (H : E3 → ℝ) (l : ℕ) (α β : ℝ) {z : E3} (hz : z ≠ 0) :
    -(1 / 2) * Ldr H l α β z + (-(1 / ‖z‖) + 1 / 2) * (H z * Fr α β ‖z‖) = Gr H l α β z := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  unfold Ldr Gr hyd w1r wr Fr
  field_simp
  ring

theorem norm_respGrad_le {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) (α β : ℝ) :
    ∃ M : ℝ, ∀ (b : Fin 3) (x : Pos 1), ‖x 0‖ ≤ 2 → ‖respGrad H α β b x‖ ≤ M := by
  obtain ⟨C, d, hC, hH, hH'⟩ := hD.bound
  set B : ℝ := (Real.sqrt Real.pi)⁻¹ * (|α| + |β|) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨2 * (C * 3 ^ d * (B * 3)), fun b x hx => ?_⟩
  have hr0 : 0 ≤ ‖x 0‖ := norm_nonneg _
  have hpd : ‖partialDeriv (fun x : Pos 1 => ((H (x 0) : ℝ) : ℂ)) 0 b x‖ ≤ C * 3 ^ d := by
    rw [partialDeriv_comp_eval b x (hD.smooth.differentiable (by simp) _), Complex.norm_real,
      Real.norm_eq_abs]
    refine (hH' b (x 0)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hHn : ‖((H (x 0) : ℝ) : ℂ)‖ ≤ C * 3 ^ d := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (hH (x 0)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h3 : (1 + ‖x 0‖) * Real.exp (-‖x 0‖) ≤ 3 := by
    have : Real.exp (-‖x 0‖) ≤ 1 := by simp [hr0]
    nlinarith [Real.exp_pos (-‖x 0‖)]
  have hF := (norm_baseF_le α β x).trans (mul_le_mul_of_nonneg_left h3 hB0)
  have hG := (norm_baseG_le α β b x).trans (mul_le_mul_of_nonneg_left h3 hB0)
  unfold respGrad
  calc _ ≤ ‖((H (x 0) : ℝ) : ℂ) * baseG α β b x‖
        + ‖partialDeriv (fun x : Pos 1 => ((H (x 0) : ℝ) : ℂ)) 0 b x * baseF α β x‖ :=
        norm_add_le _ _
    _ ≤ (C * 3 ^ d) * (B * 3) + (C * 3 ^ d) * (B * 3) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hHn hG (norm_nonneg _) (by positivity))
          (mul_le_mul hpd hF (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem contDiffAt_gradComp {H : E3 → ℝ} (hH : ContDiff ℝ ∞ H) (α β : ℝ) (b : Fin 3) {z : E3}
    (hz : z ≠ 0) : ContDiffAt ℝ ∞ (gradComp H α β b) z := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hn : ContDiffAt ℝ ∞ (fun u : E3 => ‖u‖) z := contDiffAt_norm ℝ hz
  have hq : ContDiffAt ℝ ∞ (fun u : E3 => qr α β ‖u‖) z :=
    (contDiffAt_qr α β hr).comp z hn
  have hF : ContDiffAt ℝ ∞ (fun u : E3 => Fr α β ‖u‖) z :=
    (contDiff_Fr α β).contDiffAt.comp z hn
  have hzb : ContDiffAt ℝ ∞ (fun u : E3 => u b) z :=
    (EuclideanSpace.proj b : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  exact (hH.contDiffAt.mul (hzb.mul hq)).add (((contDiff_pd3 hH b).contDiffAt).mul hF)

theorem contDiffAt_respGrad {H : E3 → ℝ} (hH : ContDiff ℝ ∞ H) (α β : ℝ) (b : Fin 3)
    {x : Pos 1} (hx : x 0 ≠ 0) : ContDiffAt ℝ 1 (respGrad H α β b) x := by
  have hG := contDiffAt_gradComp hH α β b hx
  have hev : ContDiffAt ℝ ∞ (fun x : Pos 1 => x 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0).contDiff.contDiffAt
  have hG2 : ContDiffAt ℝ ∞ (fun x : Pos 1 => gradComp H α β b (x 0)) x :=
    ContDiffAt.comp (g := gradComp H α β b) (f := fun x : Pos 1 => x 0) x hG hev
  have h2 : ContDiffAt ℝ ∞ (fun x : Pos 1 => ((gradComp H α β b (x 0) : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt).comp x hG2
  have e : respGrad H α β b = fun x : Pos 1 => ((gradComp H α β b (x 0) : ℝ) : ℂ) :=
    funext fun x => respGrad_eq (hH.differentiable (by simp)) α β b x
  rw [e]
  exact h2.of_le (by simp)

end D69N
