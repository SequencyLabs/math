import Results.Wall.Weights.Div

/-! `carX = G ∇φ` and parts (d) to (g) of `weight_bounds`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {n : ℕ} {ρ : ℝ} {w : Pos (n + 2)}

/-- `q = |x| · (1/ℓ)`. -/
theorem qq_fun : (qq ρ : Pos (n + 2) → ℝ) = fun y => rx y * mm ρ y :=
  funext fun _ => div_eq_mul_inv _ _

/-- `q` is differentiable. -/
theorem qq_diff (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) : DifferentiableAt ℝ (qq ρ) w := by
  rw [qq_fun]; exact (rx_diff hw.2).mul (mm_diff hρ hw.1)

/-- `q > 0`. -/
theorem qq_pos (hw : w ∈ Vpos ρ n) : 0 < qq ρ w :=
  div_pos (norm_pos_iff.2 hw.2) hw.1

/-- `∂_x q`. -/
theorem pd_qq_zero (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (a : Fin 3) :
    pd (qq ρ) 0 a w = w 0 a / rx w * mm ρ w := by
  have m0 : pd (mm ρ) 0 a w = 0 := by
    rw [pd_mm hρ hw.1, pd_ell_zero hρ]
    ring
  rw [qq_fun, pd_mul (rx_diff hw.2) (mm_diff hρ hw.1), pd_rx_zero hw.2, m0, mul_zero, add_zero]
  rfl

/-- `∂_{(c,y)} q`. -/
theorem pd_qq_succ (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (k : Fin (n + 1)) (a : Fin 3) :
    pd (qq ρ) k.succ a w = -(rx w * mm ρ w ^ 2 * pd (ell ρ) k.succ a w) := by
  rw [qq_fun, pd_mul (rx_diff hw.2) (mm_diff hρ hw.1), pd_rx_succ hw.2, pd_mm hρ hw.1]
  ring

/-- `∂φ` through `∂q`. -/
theorem pd_phi (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (j : Fin (n + 2)) (a : Fin 3) :
    pd (phi ρ) j a w = -(pd (qq ρ) j a w / qq ρ w) + pd (qq ρ) j a w := by
  have d := qq_diff hρ hw
  have q0 := (qq_pos hw).ne'
  have e : (phi ρ : Pos (n + 2) → ℝ) = fun y => -Real.log (qq ρ y) + qq ρ y := rfl
  rw [e, pd_add (F := fun y => -Real.log (qq ρ y)) (d.log q0).fun_neg d, pd_neg, pd_log d q0]

/-- `G ∇φ = 𝖷`. -/
theorem carG_pd_phi (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (j : Fin (n + 2)) (a : Fin 3) :
    carX ρ w j a = carG j w * pd (phi ρ) j a w := by
  have hr : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.2 hw.2
  have hl : ell ρ w ≠ 0 := ne_of_gt hw.1
  have hq : qq ρ w = rx w * mm ρ w := div_eq_mul_inv _ _
  have q0 := (qq_pos hw).ne'
  have m0 : mm ρ w ≠ 0 := inv_ne_zero hl
  rw [pd_phi hρ hw]
  refine Fin.cases ?_ (fun k => ?_) j
  · have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
    rw [pd_qq_zero hρ hw, carX_zero, hq]
    unfold carG rx
    rw [w0]
    field_simp
  · have e : wt k.succ = om k := rfl
    rw [pd_qq_succ hρ hw, carX_succ, hq]
    unfold carG rx
    rw [e]
    field_simp
    ring

/-- `𝖾 = (1 - q)² (1 + q² |∇ℓ|²)`. -/
theorem carE_eq (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) :
    carE ρ w = (1 - qq ρ w) ^ 2 * (1 + qq ρ w ^ 2 * grw (ell ρ) (ell ρ) w) := by
  have hr : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.2 hw.2
  have hl : ell ρ w ≠ 0 := ne_of_gt hw.1
  have hq : qq ρ w = rx w * mm ρ w := div_eq_mul_inv _ _
  have q0 := (qq_pos hw).ne'
  have m0 : mm ρ w ≠ 0 := inv_ne_zero hl
  have r0 : rx w ≠ 0 := hr
  have p0 : ∀ a, pd (phi ρ) 0 a w = -(1 - qq ρ w) * w 0 a / rx w ^ 2 := by
    intro a
    rw [pd_phi hρ hw, pd_qq_zero hρ hw, hq]
    field_simp
    ring
  have pk : ∀ (k : Fin (n + 1)) a, pd (phi ρ) k.succ a w
      = (1 - qq ρ w) * mm ρ w * pd (ell ρ) k.succ a w := by
    intro k a
    rw [pd_phi hρ hw, pd_qq_succ hρ hw, hq]
    field_simp
    ring
  have sq : (∑ a, w 0 a ^ 2) = rx w ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
  have X : carG 0 w * (∑ a, pd (phi ρ) 0 a w ^ 2) = (1 - qq ρ w) ^ 2 := by
    have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
    have e : (∑ a, pd (phi ρ) 0 a w ^ 2)
        = (1 - qq ρ w) ^ 2 / rx w ^ 4 * ∑ a, w 0 a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [p0]
      field_simp
    have r0' : ‖w 0‖ ≠ 0 := hr
    rw [e, sq]
    unfold carG rx
    rw [w0]
    field_simp
  have Z : ∀ k : Fin (n + 1), carG k.succ w * (∑ a, pd (phi ρ) k.succ a w ^ 2)
      = (1 - qq ρ w) ^ 2 * qq ρ w ^ 2 * (om k * ∑ a, pd (ell ρ) k.succ a w ^ 2) := by
    intro k
    have e : wt k.succ = om k := rfl
    simp only [pk, Fin.sum_univ_three, carG, e]
    rw [hq]
    unfold rx
    ring
  have G : grw (ell ρ) (ell ρ) w = ∑ k : Fin (n + 1), om k * ∑ a, pd (ell ρ) k.succ a w ^ 2 := by
    unfold grw
    simp only [pow_two]
  unfold carE
  rw [Fin.sum_univ_succ, X]
  simp only [Z, ← Finset.mul_sum]
  rw [← G]
  ring

/-- The real inequality behind part (d). -/
theorem real_d {r q L M B : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq : 0 ≤ q) (hq8 : q ≤ 1 / 8)
    (hL0 : 0 ≤ L) (hL : L ≤ B) (hM : |M| ≤ B) (hqB : q * B ≤ 1 / 8) :
    q ≤ -2 * (1 - q) * (1 + q ^ 2 * L) * (-(q * (1 - q) * (1 + q ^ 2 * L)))
      + (1 - q) ^ 2 * (2 * q * L * (-(q * (1 - q) * (1 + q ^ 2 * L)))
        + q ^ 2 * (r * q * (1 - q) * M)) := by
  have hqL : q * L ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hL hq).trans hqB
  have e : -2 * (1 - q) * (1 + q ^ 2 * L) * (-(q * (1 - q) * (1 + q ^ 2 * L)))
      + (1 - q) ^ 2 * (2 * q * L * (-(q * (1 - q) * (1 + q ^ 2 * L)))
        + q ^ 2 * (r * q * (1 - q) * M))
      = q * (1 - q) ^ 2 * (2 * (1 + q ^ 2 * L) * (1 + q ^ 2 * L - q * L * (1 - q))
        + q ^ 2 * (r * (1 - q) * M)) := by ring
  rw [e]
  have h1 : 49 / 64 ≤ (1 - q) ^ 2 := by nlinarith
  have h2 : 0 ≤ q ^ 2 * L := mul_nonneg (sq_nonneg _) hL0
  have h3 : 7 / 8 ≤ 1 + q ^ 2 * L - q * L * (1 - q) := by
    have : q * L * (1 - q) ≤ q * L := mul_le_of_le_one_right (mul_nonneg hq hL0) (by linarith)
    linarith
  have h4 : 7 / 4 ≤ 2 * (1 + q ^ 2 * L) * (1 + q ^ 2 * L - q * L * (1 - q)) := by
    have := mul_le_mul (show (1 : ℝ) ≤ 1 + q ^ 2 * L by linarith) h3 (by norm_num)
      (by linarith)
    linarith
  have h5 : |q ^ 2 * (r * (1 - q) * M)| ≤ 1 / 64 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg q), abs_mul,
      abs_of_nonneg (mul_nonneg hr (by linarith : (0 : ℝ) ≤ 1 - q))]
    have a1 : r * (1 - q) ≤ 1 := by
      have := mul_le_mul hr1 (show 1 - q ≤ 1 by linarith) (by linarith) zero_le_one
      linarith
    have a2 : r * (1 - q) * |M| ≤ B := by
      refine (mul_le_mul a1 hM (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have a3 := mul_le_mul_of_nonneg_left a2 (sq_nonneg q)
    have a4 : q ^ 2 * B = q * (q * B) := by ring
    have a5 := mul_le_mul hq8 hqB (mul_nonneg hq (hL0.trans hL)) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith
  have h6 := (abs_le.1 h5).1
  have h7 : 3 / 2 ≤ 2 * (1 + q ^ 2 * L) * (1 + q ^ 2 * L - q * L * (1 - q))
      + q ^ 2 * (r * (1 - q) * M) := by linarith
  have h8 := mul_le_mul h1 h7 (by norm_num) (sq_nonneg (1 - q))
  have h9 := mul_le_mul_of_nonneg_left h8 hq
  nlinarith

/-- Part (d). -/
theorem part_d (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) {B : ℝ} (hr1 : ‖w 0‖ ≤ 1)
    (hq8 : qq ρ w ≤ 1 / 8) (hqB : qq ρ w * B ≤ 1 / 8) (hL0 : 0 ≤ grw (ell ρ) (ell ρ) w)
    (hL : grw (ell ρ) (ell ρ) w ≤ B) (hM : |grw (grw (ell ρ) (ell ρ)) (ell ρ) w| ≤ B) :
    qq ρ w ≤ fderiv ℝ (carE ρ) w (carX ρ w) := by
  set L := grw (ell ρ) (ell ρ) with hLdef
  have hr : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.2 hw.2
  have hq : qq ρ w = rx w * mm ρ w := div_eq_mul_inv _ _
  have e : carE ρ =ᶠ[𝓝 w] fun y => (1 - qq ρ y) ^ 2 * (1 + qq ρ y ^ 2 * L y) := by
    filter_upwards [(Vpos_open hρ).mem_nhds hw] with y hy
    exact carE_eq hρ hy
  have dq := (qq_diff hρ hw).hasFDerivAt
  have dL : DifferentiableAt ℝ L w := (grw_ell_cd hρ).differentiable (by simp) w
  have h1 := (dq.const_sub 1).pow 2
  have h2 := ((dq.pow 2).mul dL.hasFDerivAt).const_add 1
  have h3 := h1.mul h2
  have Dq : fderiv ℝ (qq ρ) w (carX ρ w)
      = -(qq ρ w * (1 - qq ρ w) * (1 + qq ρ w ^ 2 * L w)) := by
    rw [fderiv_eq_pd, Fin.sum_univ_succ]
    have X : (∑ a, carX ρ w 0 a * pd (qq ρ) 0 a w) = -(1 - rx w * mm ρ w) * (rx w * mm ρ w) := by
      have t : ∀ a, carX ρ w 0 a * pd (qq ρ) 0 a w
          = -(1 - rx w * mm ρ w) * (mm ρ w / rx w) * w 0 a ^ 2 := by
        intro a
        rw [carX_zero, pd_qq_zero hρ hw]
        ring
      have sq : (∑ a, w 0 a ^ 2) = rx w ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      have r0 : rx w ≠ 0 := hr
      simp only [t, ← Finset.mul_sum, sq]
      field_simp
    have Z : ∀ k : Fin (n + 1), (∑ a, carX ρ w k.succ a * pd (qq ρ) k.succ a w)
        = -((1 - rx w * mm ρ w) * (rx w * mm ρ w) ^ 3)
          * (om k * ∑ a, pd (ell ρ) k.succ a w ^ 2) := by
      intro k
      simp only [carX_succ, pd_qq_succ hρ hw, Fin.sum_univ_three]
      ring
    have G : L w = ∑ k : Fin (n + 1), om k * ∑ a, pd (ell ρ) k.succ a w ^ 2 := by
      rw [hLdef]
      unfold grw
      simp only [pow_two]
    rw [X]
    simp only [Z, ← Finset.mul_sum]
    rw [← G, hq]
    ring
  have DL : fderiv ℝ L w (carX ρ w)
      = rx w * qq ρ w * (1 - qq ρ w) * grw L (ell ρ) w := by
    rw [fderiv_eq_pd, Fin.sum_univ_succ]
    have X : (∑ a, carX ρ w 0 a * pd L 0 a w) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hLdef, pd_grw_ell_zero hρ, mul_zero]
    have Z : ∀ k : Fin (n + 1), (∑ a, carX ρ w k.succ a * pd L k.succ a w)
        = rx w * (rx w * mm ρ w) * (1 - rx w * mm ρ w)
          * (om k * ∑ a, pd L k.succ a w * pd (ell ρ) k.succ a w) := by
      intro k
      simp only [carX_succ, Fin.sum_univ_three]
      ring
    rw [X, zero_add]
    simp only [Z, ← Finset.mul_sum]
    rw [hq]
    rfl
  have val : fderiv ℝ (carE ρ) w (carX ρ w)
      = -2 * (1 - qq ρ w) * (1 + qq ρ w ^ 2 * L w) * fderiv ℝ (qq ρ) w (carX ρ w)
        + (1 - qq ρ w) ^ 2 * (2 * qq ρ w * L w * fderiv ℝ (qq ρ) w (carX ρ w)
          + qq ρ w ^ 2 * fderiv ℝ L w (carX ρ w)) := by
    rw [e.fderiv_eq]
    have h4 : HasFDerivAt (fun y => (1 - qq ρ y) ^ 2 * (1 + qq ρ y ^ 2 * L y)) _ w := h3
    rw [h4.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.mul_apply]
    push_cast
    ring
  rw [val, Dq, DL]
  exact real_d (norm_nonneg _) hr1 (qq_pos hw).le hq8 hL0 hL hM hqB

/-! ### The squares of the gradients -/

/-- `gradZ` of a function with `∂F = c · ∂ℓ` in the blocks. -/
theorem gradZ_of {F : Pos (n + 2) → ℝ} {c : ℝ}
    (h : ∀ (k : Fin (n + 1)) a, pd F k.succ a w = c * pd (ell ρ) k.succ a w) :
    gradZ F w = c ^ 2 * grw (ell ρ) (ell ρ) w := by
  unfold gradZ grw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : wt k.succ = om k := rfl
  simp only [h, e, Fin.sum_univ_three]
  ring

/-- Part (e). -/
theorem part_e (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) {B : ℝ} (hq : qq ρ w ≤ 1 / 2)
    (hL0 : 0 ≤ grw (ell ρ) (ell ρ) w) (hL : grw (ell ρ) (ell ρ) w ≤ B) :
    ‖w 0‖ ^ 2 * gradZ (fun z => Real.sqrt (1 - qq ρ z)) w ≤ B * qq ρ w ^ 4 := by
  have d := qq_diff hρ hw
  have hq' : qq ρ w = rx w * mm ρ w := div_eq_mul_inv _ _
  have h1 : 0 < 1 - qq ρ w := by linarith
  have e : ∀ (k : Fin (n + 1)) a, pd (fun z => Real.sqrt (1 - qq ρ z)) k.succ a w
      = (qq ρ w * mm ρ w / (2 * Real.sqrt (1 - qq ρ w))) * pd (ell ρ) k.succ a w := by
    intro k a
    rw [pd_sqrt (F := fun z => 1 - qq ρ z) (d.const_sub 1) h1.ne',
      pd_sub (F := fun _ => 1) (differentiableAt_const _) d, pd_const, pd_qq_succ hρ hw, hq']
    ring
  rw [gradZ_of e, div_pow, mul_pow 2, Real.sq_sqrt h1.le]
  have key : ‖w 0‖ ^ 2 * ((qq ρ w * mm ρ w) ^ 2 / (2 ^ 2 * (1 - qq ρ w))
      * grw (ell ρ) (ell ρ) w)
      = qq ρ w ^ 4 * grw (ell ρ) (ell ρ) w / (4 * (1 - qq ρ w)) := by
    have : ‖w 0‖ = rx w := rfl
    rw [this]
    have h2 : 1 - rx w * mm ρ w ≠ 0 := hq' ▸ h1.ne'
    rw [hq']
    field_simp
    ring
  rw [key, div_le_iff₀ (by positivity)]
  have q4 : 0 ≤ qq ρ w ^ 4 := pow_nonneg (qq_pos hw).le _
  have a := mul_le_mul_of_nonneg_left hL q4
  have b : 0 ≤ qq ρ w ^ 4 * B := mul_nonneg q4 (hL0.trans hL)
  have c := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * (1 - qq ρ w) by linarith) b
  linarith

/-- `∂(|x| q)`. -/
theorem pd_rq (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (k : Fin (n + 1)) (a : Fin 3) :
    pd (fun z => ‖z 0‖ * qq ρ z) k.succ a w
      = -(rx w ^ 2 * mm ρ w ^ 2) * pd (ell ρ) k.succ a w := by
  have d := qq_diff hρ hw
  change pd (fun z => rx z * qq ρ z) k.succ a w = _
  rw [pd_mul (rx_diff hw.2) d, pd_rx_succ hw.2, pd_qq_succ hρ hw]
  ring

/-- `|x| q` is differentiable. -/
theorem rq_diff (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) :
    DifferentiableAt ℝ (fun z => ‖z 0‖ * qq ρ z) w :=
  (rx_diff hw.2).mul (qq_diff hρ hw)

/-- Part (f). -/
theorem part_f (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) {B : ℝ}
    (hL0 : 0 ≤ grw (ell ρ) (ell ρ) w) (hL : grw (ell ρ) (ell ρ) w ≤ B) :
    ‖w 0‖ ^ 2 * gradZ (fun z => Real.sqrt (‖z 0‖ * qq ρ z)) w
      ≤ B * ‖w 0‖ * qq ρ w ^ 3 := by
  have d := rq_diff hρ hw
  have hr : 0 < ‖w 0‖ := norm_pos_iff.2 hw.2
  have q0 := qq_pos hw
  have hp : 0 < ‖w 0‖ * qq ρ w := mul_pos hr q0
  have hq' : qq ρ w = rx w * mm ρ w := div_eq_mul_inv _ _
  have e : ∀ (k : Fin (n + 1)) a, pd (fun z => Real.sqrt (‖z 0‖ * qq ρ z)) k.succ a w
      = (-(rx w ^ 2 * mm ρ w ^ 2) / (2 * Real.sqrt (‖w 0‖ * qq ρ w)))
        * pd (ell ρ) k.succ a w := by
    intro k a
    rw [pd_sqrt d hp.ne', pd_rq hρ hw]
    ring
  rw [gradZ_of e, div_pow, mul_pow 2, Real.sq_sqrt hp.le]
  have key : ‖w 0‖ ^ 2 * ((-(rx w ^ 2 * mm ρ w ^ 2)) ^ 2 / (2 ^ 2 * (‖w 0‖ * qq ρ w))
      * grw (ell ρ) (ell ρ) w)
      = grw (ell ρ) (ell ρ) w * (‖w 0‖ * qq ρ w ^ 3 / 4) := by
    have : rx w = ‖w 0‖ := rfl
    rw [this] at hq' ⊢
    have r0 := hr.ne'
    have m0 : mm ρ w ≠ 0 := inv_ne_zero (ne_of_gt hw.1)
    rw [hq']
    field_simp
    ring
  rw [key]
  have a : 0 ≤ ‖w 0‖ * qq ρ w ^ 3 := mul_nonneg hr.le (pow_nonneg q0.le _)
  have b := mul_le_mul hL (show ‖w 0‖ * qq ρ w ^ 3 / 4 ≤ ‖w 0‖ * qq ρ w ^ 3 by linarith)
    (by linarith) (hL0.trans hL)
  linarith

/-- Part (g). -/
theorem part_g (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) {B δ' : ℝ} (hr1 : ‖w 0‖ ≤ δ')
    (hq : qq ρ w ≤ δ') (hδ : 0 < δ')
    (hL0 : 0 ≤ grw (ell ρ) (ell ρ) w) (hL : grw (ell ρ) (ell ρ) w ≤ B) :
    ‖w 0‖ ^ 2 * gradZ (fun z => Real.sqrt (4 * δ' ^ 2 - ‖z 0‖ * qq ρ z)) w
      ≤ B * ‖w 0‖ * qq ρ w ^ 3 := by
  have d := rq_diff hρ hw
  have hr : 0 < ‖w 0‖ := norm_pos_iff.2 hw.2
  have q0 := qq_pos hw
  have hp : 0 < ‖w 0‖ * qq ρ w := mul_pos hr q0
  have hq' : qq ρ w = rx w * mm ρ w := div_eq_mul_inv _ _
  have hp1 : ‖w 0‖ * qq ρ w ≤ δ' ^ 2 := by
    rw [sq]; exact mul_le_mul hr1 hq q0.le hδ.le
  have hs : 0 < 4 * δ' ^ 2 - ‖w 0‖ * qq ρ w := by
    have := pow_pos hδ 2
    linarith
  have e : ∀ (k : Fin (n + 1)) a,
      pd (fun z => Real.sqrt (4 * δ' ^ 2 - ‖z 0‖ * qq ρ z)) k.succ a w
      = (rx w ^ 2 * mm ρ w ^ 2 / (2 * Real.sqrt (4 * δ' ^ 2 - ‖w 0‖ * qq ρ w)))
        * pd (ell ρ) k.succ a w := by
    intro k a
    rw [pd_sqrt (F := fun z => 4 * δ' ^ 2 - ‖z 0‖ * qq ρ z) (d.const_sub _) hs.ne',
      pd_sub (F := fun _ => 4 * δ' ^ 2) (differentiableAt_const _) d, pd_const, pd_rq hρ hw]
    ring
  rw [gradZ_of e, div_pow, mul_pow 2, Real.sq_sqrt hs.le]
  have e2 : ‖w 0‖ ^ 2 * (rx w ^ 2 * mm ρ w ^ 2) ^ 2 = ‖w 0‖ * qq ρ w ^ 3 * (‖w 0‖ * qq ρ w) := by
    rw [hq']
    unfold rx
    ring
  have key : ‖w 0‖ ^ 2 * ((rx w ^ 2 * mm ρ w ^ 2) ^ 2 / (2 ^ 2 * (4 * δ' ^ 2 - ‖w 0‖ * qq ρ w))
      * grw (ell ρ) (ell ρ) w)
      = grw (ell ρ) (ell ρ) w * (‖w 0‖ * qq ρ w ^ 3)
        * (‖w 0‖ * qq ρ w / (4 * (4 * δ' ^ 2 - ‖w 0‖ * qq ρ w))) := by
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    linear_combination (grw (ell ρ) (ell ρ) w / (4 * (4 * δ' ^ 2 - ‖w 0‖ * qq ρ w))) * e2
  rw [key]
  have f : ‖w 0‖ * qq ρ w / (4 * (4 * δ' ^ 2 - ‖w 0‖ * qq ρ w)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have a : 0 ≤ ‖w 0‖ * qq ρ w ^ 3 := mul_nonneg hr.le (pow_nonneg q0.le _)
  refine (mul_le_of_le_one_right (mul_nonneg hL0 a) f).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hL a

end Results.Wall.Wts
