import Results.Exchange.Calculus
import Results.Exchange.Repulsion.Asymptotic
import Results.Exchange.Imports

/-! Package B9: the repulsion function `f = ₁F₁(-1/2; 1; -ξ)`, (4.2) and (4.3). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Real
open scoped ContDiff

namespace Results.Exchange

open Repulsion

/-- `f' = A / π`. -/
private theorem frep1_eq : frep1 = fun ξ => 1 / π * mA ξ := rfl

/-- `f'' = -B / π`. -/
private theorem hasDerivAt_frep1 (ξ : ℝ) : HasDerivAt frep1 (1 / π * -mB ξ) ξ := by
  rw [frep1_eq]
  exact (hasDerivAt_mA ξ).const_mul _

/-- `f'` is smooth. -/
private theorem contDiff_frep1 : ContDiff ℝ ∞ frep1 := by
  rw [frep1_eq]
  exact contDiff_const.mul (contDiff_mom continuous_cq)

/-- `f' > 0`. -/
private theorem frep1_pos (ξ : ℝ) : 0 < frep1 ξ := by
  rw [frep1_eq]
  exact mul_pos (one_div_pos.2 pi_pos) (mA_pos ξ)

/-- The derivative of `f` is `f'`. -/
private theorem hasDerivAt_frep (ξ : ℝ) : HasDerivAt frep (frep1 ξ) ξ := by
  have hc : Continuous frep1 := contDiff_frep1.continuous
  exact ((hc.integral_hasStrictDerivAt 0 ξ).hasDerivAt).const_add 1

/-- `deriv f = f'`. -/
private theorem deriv_frep : deriv frep = frep1 := funext fun ξ => (hasDerivAt_frep ξ).deriv

/-- The repulsion function is smooth. -/
theorem contDiff_frep : ContDiff ℝ ∞ frep := by
  rw [contDiff_infty_iff_deriv, deriv_frep]
  exact ⟨fun ξ => (hasDerivAt_frep ξ).differentiableAt, contDiff_frep1⟩

/-- `f(0) = 1`. -/
private theorem frep_zero : frep 0 = 1 := by simp [frep]

/-- The equation `ξ f'' + (1 + ξ) f' - f/2 = 0`, in terms of `f'' = -B/π`. -/
private theorem frep_eq_zero (ξ : ℝ) :
    ξ * (1 / π * -mB ξ) + (1 + ξ) * frep1 ξ - frep ξ / 2 = 0 := by
  set L : ℝ → ℝ := fun x => x * (1 / π * -mB x) + (1 + x) * frep1 x - frep x / 2 with hL
  have hd : ∀ x, HasDerivAt L 0 x := by
    intro x
    have h := (((hasDerivAt_id x).mul ((hasDerivAt_mB x).neg.const_mul (1 / π))).add
      (((hasDerivAt_id x).const_add 1).mul (hasDerivAt_frep1 x))).sub
      ((hasDerivAt_frep x).div_const 2)
    refine h.congr_deriv ?_
    rw [frep1_eq]
    simp only [id, Pi.neg_apply]
    linear_combination (1 / π) * ibp_C x
  have h0 : L 0 = 0 := by
    simp only [hL, frep_zero, frep1_eq, mA_zero]
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) ξ 0
  rw [h0] at h
  exact h

/-- `f' = deriv f` and the confluent hypergeometric equation. -/
theorem frep_ode (ξ : ℝ) : deriv frep ξ = frep1 ξ ∧
    ξ * deriv frep1 ξ + (1 + ξ) * frep1 ξ - frep ξ / 2 = 0 := by
  refine ⟨(hasDerivAt_frep ξ).deriv, ?_⟩
  rw [(hasDerivAt_frep1 ξ).deriv]
  exact frep_eq_zero ξ

/-- The identity `π f = (1 + 2ξ) A + S`. -/
private theorem pi_mul_frep (ξ : ℝ) : π * frep ξ = (1 + 2 * ξ) * mA ξ + mS ξ := by
  have h := frep_eq_zero ξ
  rw [frep1_eq] at h
  have h2 : π * frep ξ = 2 * (1 + ξ) * mA ξ - 2 * (ξ * mB ξ) := by
    field_simp at h
    linear_combination (-1 : ℝ) * h
  rw [h2, ibp_B]
  ring

/-- `S ≤ A` for `ξ ≥ 0`. -/
private theorem mS_le_mA {ξ : ℝ} (h : 0 ≤ ξ) : mS ξ ≤ mA ξ := by
  have h1 := mul_nonneg h (mB_nonneg ξ)
  rw [ibp_B] at h1
  linarith

/-- `√(1+ξ) ≤ f ≤ √(1+2ξ)` for `ξ ≥ 0`. -/
private theorem sqrt_le_frep {ξ : ℝ} (h : 0 ≤ ξ) : √(1 + ξ) ≤ frep ξ ∧
    frep ξ ≤ √(1 + 2 * ξ) := by
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < frep x := by
    intro x hx
    have h1 : 0 < π * frep x := by
      rw [pi_mul_frep]
      have := mul_pos (show (0 : ℝ) < 1 + 2 * x by linarith) (mA_pos x)
      linarith [mS_nonneg x]
    exact pos_of_mul_pos_right h1 pi_pos.le
  have hmono : ∀ k : ℝ, 0 < k → ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun x => frep x ^ 2 / (1 + k * x))
        (frep x * (2 * frep1 x * (1 + k * x) - k * frep x) / (1 + k * x) ^ 2) x := by
    intro k hk x hx
    have hne : 1 + k * x ≠ 0 := by positivity
    have hden : HasDerivAt (fun x => 1 + k * x) k x := by
      simpa using ((hasDerivAt_id x).const_mul k).const_add 1
    refine (((hasDerivAt_frep x).pow 2).div hden hne).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hf1 : ∀ x, π * frep1 x = mA x := by
    intro x
    rw [frep1_eq]
    field_simp
  have key : ∀ x : ℝ, 0 ≤ x →
      frep x ≤ frep1 x * (2 + 2 * x) ∧ frep1 x * (1 + 2 * x) ≤ frep x := by
    intro x hx
    constructor
    · refine le_of_mul_le_mul_left ?_ pi_pos
      rw [← mul_assoc, hf1, pi_mul_frep]
      nlinarith [mS_le_mA hx]
    · refine le_of_mul_le_mul_left ?_ pi_pos
      rw [← mul_assoc, hf1, pi_mul_frep]
      nlinarith [mS_nonneg x]
  have hlow : MonotoneOn (fun x => frep x ^ 2 / (1 + 1 * x)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hmono 1 one_pos x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hmono 1 one_pos x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx0 : 0 ≤ x := interior_subset (s := Set.Ici (0 : ℝ)) hx
    refine div_nonneg (mul_nonneg (hpos x hx0).le ?_) (sq_nonneg _)
    nlinarith [(key x hx0).1]
  have hup : AntitoneOn (fun x => frep x ^ 2 / (1 + 2 * x)) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x hx => (hmono 2 two_pos x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hmono 2 two_pos x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx0 : 0 ≤ x := interior_subset (s := Set.Ici (0 : ℝ)) hx
    refine div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hpos x hx0).le ?_) (sq_nonneg _)
    nlinarith [(key x hx0).2]
  have h1 := hlow Set.self_mem_Ici (Set.mem_Ici.2 h) h
  have h2 := hup Set.self_mem_Ici (Set.mem_Ici.2 h) h
  simp only [frep_zero, mul_zero, add_zero, one_pow, div_one, one_mul] at h1 h2
  rw [le_div_iff₀ (by linarith), one_mul] at h1
  rw [div_le_iff₀ (by linarith), one_mul] at h2
  constructor
  · calc √(1 + ξ) ≤ √(frep ξ ^ 2) := sqrt_le_sqrt h1
      _ = frep ξ := sqrt_sq (hpos ξ h).le
  · calc frep ξ = √(frep ξ ^ 2) := (sqrt_sq (hpos ξ h).le).symm
      _ ≤ √(1 + 2 * ξ) := sqrt_le_sqrt h2

/-- `f ≥ 1` on the half line. -/
private theorem one_le_frep {ξ : ℝ} (h : 0 ≤ ξ) : 1 ≤ frep ξ :=
  (one_le_sqrt.2 (by linarith)).trans (sqrt_le_frep h).1

/-- `f' > 0`, `f'/f ≤ (5/8)/(1+ξ)` and `|ξ f''| ≤ f'`. -/
theorem frep_bounds {ξ : ℝ} (h : 0 ≤ ξ) : 0 < frep1 ξ ∧
    frep1 ξ / frep ξ ≤ 5 / 8 / (1 + ξ) ∧ |ξ * deriv frep1 ξ| ≤ frep1 ξ := by
  refine ⟨frep1_pos ξ, ?_, ?_⟩
  · have hf : 0 < frep ξ := lt_of_lt_of_le one_pos (one_le_frep h)
    have hexp : 3 ≤ 2 * ξ + 5 * exp (-ξ) := by
      rcases le_or_gt ξ 2 with h2 | h2
      · have h3 : exp (-ξ) = exp (-1) * exp (1 - ξ) := by rw [← exp_add]; ring_nf
        have h4 : 2 - ξ ≤ exp (1 - ξ) := by linarith [add_one_le_exp (1 - ξ)]
        have h5 : 0.36 ≤ exp (-1) := le_of_lt (lt_trans (by norm_num) exp_neg_one_gt_d9)
        have h6 : 0.36 * (2 - ξ) ≤ exp (-ξ) := by
          rw [h3]
          exact mul_le_mul h5 h4 (by linarith) (exp_pos _).le
        linarith
      · linarith [exp_pos (-ξ)]
    have h1 : (1 + ξ) * mA ξ * 8 ≤ 5 * (π * frep ξ) := by
      rw [pi_mul_frep]
      have h2 := exp_mA_le_mS h
      have h3 := mul_le_mul_of_nonneg_right hexp (mA_pos ξ).le
      nlinarith
    have h2 : frep1 ξ * (1 + ξ) * 8 ≤ 5 * frep ξ := by
      refine le_of_mul_le_mul_left ?_ pi_pos
      have h3 : π * (frep1 ξ * (1 + ξ) * 8) = (1 + ξ) * mA ξ * 8 := by
        rw [frep1_eq]
        field_simp
      rw [h3]
      linarith
    rw [div_le_div_iff₀ hf (by linarith)]
    linarith
  · rw [(hasDerivAt_frep1 ξ).deriv, frep1_eq]
    have hB := mul_nonneg h (mB_nonneg ξ)
    have hBA : ξ * mB ξ ≤ mA ξ := by
      rw [ibp_B]
      linarith [mS_nonneg ξ, mA_pos ξ]
    have h1 : |ξ * (1 / π * -mB ξ)| = 1 / π * (ξ * mB ξ) := by
      rw [show ξ * (1 / π * -mB ξ) = -(1 / π * (ξ * mB ξ)) by ring, abs_neg, abs_of_nonneg]
      exact mul_nonneg (one_div_pos.2 pi_pos).le hB
    rw [h1]
    exact mul_le_mul_of_nonneg_left hBA (one_div_pos.2 pi_pos).le

/-- `f'/f = 1/(1 + 2ξ + S/A)`. -/
private theorem frep_ratio {ξ : ℝ} (h : 0 ≤ ξ) :
    frep1 ξ / frep ξ = 1 / (1 + 2 * ξ + mS ξ / mA ξ) := by
  have hf : frep ξ ≠ 0 := (lt_of_lt_of_le one_pos (one_le_frep h)).ne'
  have hA := (mA_pos ξ).ne'
  have hden : 0 < 1 + 2 * ξ + mS ξ / mA ξ := by
    have := div_nonneg (mS_nonneg ξ) (mA_pos ξ).le
    linarith
  rw [div_eq_div_iff hf hden.ne', one_mul]
  have h1 : frep1 ξ * (1 + 2 * ξ + mS ξ / mA ξ) = ((1 + 2 * ξ) * mA ξ + mS ξ) / π := by
    rw [frep1_eq]
    field_simp
  rw [h1, ← pi_mul_frep, mul_div_cancel_left₀ _ pi_ne_zero]

/-- The size of `f` and of `f'/f`. -/
theorem frep_size : ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ, 0 ≤ ξ →
    A⁻¹ * √(1 + ξ) ≤ frep ξ ∧ frep ξ ≤ A * √(1 + ξ) ∧
    (1 ≤ ξ → |frep1 ξ / frep ξ - 1 / (2 * ξ)| ≤ A / ξ ^ 2) := by
  refine ⟨2, two_pos, fun ξ h => ⟨?_, ?_, fun h1 => ?_⟩⟩
  · have := (sqrt_le_frep h).1
    linarith [sqrt_nonneg (1 + ξ)]
  · refine (sqrt_le_frep h).2.trans ?_
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by linarith)]
    linarith
  · rw [frep_ratio h]
    set r := mS ξ / mA ξ with hr
    have hr0 : 0 ≤ r := div_nonneg (mS_nonneg ξ) (mA_pos ξ).le
    have hr1 : r ≤ 1 := (div_le_one (mA_pos ξ)).2 (mS_le_mA h)
    have hξ : 0 < ξ := by linarith
    have hd : 0 < 1 + 2 * ξ + r := by linarith
    have heq : 1 / (1 + 2 * ξ + r) - 1 / (2 * ξ)
        = -((1 + r) / (2 * ξ * (1 + 2 * ξ + r))) := by
      field_simp
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (1 + r) * ξ ^ 2 ≤ 2 * ξ ^ 2 := by nlinarith
    nlinarith

/-- `f(ξ)/√ξ → 2/√π`. -/
theorem tendsto_frep : Tendsto (fun ξ => frep ξ / √ξ) atTop (𝓝 (2 / √Real.pi)) := by
  have h0 : Tendsto (fun ξ : ℝ => ξ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hr : Tendsto (fun ξ : ℝ => mS ξ / mA ξ * ξ⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      exact mul_nonneg (div_nonneg (mS_nonneg ξ) (mA_pos ξ).le) (inv_nonneg.2 hξ)
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      exact mul_le_of_le_one_left (inv_nonneg.2 hξ) ((div_le_one (mA_pos ξ)).2 (mS_le_mA hξ))
  have h := (tendsto_sqrt_mul_mA.div_const π).mul ((h0.add_const 2).add hr)
  have hv : √π / π * (0 + 2 + 0) = 2 / √π := by
    have hs : 0 < √π := sqrt_pos.2 pi_pos
    rw [zero_add, add_zero, div_mul_eq_mul_div, div_eq_div_iff pi_ne_zero hs.ne']
    linear_combination (2 : ℝ) * sq_sqrt pi_pos.le
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  have hs : 0 < √ξ := sqrt_pos.2 hξ
  have hA := (mA_pos ξ).ne'
  have hf : frep ξ = ((1 + 2 * ξ) * mA ξ + mS ξ) / π := by
    rw [← pi_mul_frep, mul_div_cancel_left₀ _ pi_ne_zero]
  have hss : √ξ ^ 2 = ξ := sq_sqrt hξ.le
  rw [hf]
  field_simp
  rw [hss]

/-- The repulsion function solves its equation exactly, and (4.3). -/
theorem frep_E3 {e d : E3} (he : ‖e‖ = 1) (hd : d ≠ 0) :
    ContDiffAt ℝ 2 (fun d => Real.log (frep (‖d‖ + inner ℝ d e))) d ∧
    -Laplacian.laplacian (fun d => frep (‖d‖ + inner ℝ d e)) d
      - 2 * inner ℝ e (gradient (fun d => frep (‖d‖ + inner ℝ d e)) d)
      + frep (‖d‖ + inner ℝ d e) / ‖d‖ = 0 ∧
    ‖gradient (fun d => Real.log (frep (‖d‖ + inner ℝ d e))) d‖
      ≤ 2 * min 1 (√(‖d‖ * (1 + (‖d‖ + inner ℝ d e))))⁻¹ := by
  have hn : 0 < ‖d‖ := norm_pos_iff.2 hd
  set g : E3 → ℝ := fun z => ‖z‖ + inner ℝ z e with hg
  set ξ : ℝ := ‖d‖ + inner ℝ d e with hξ
  have hξ0 : 0 ≤ ξ := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm d e)
    rw [he, mul_one] at h
    linarith
  have hgd : g d = ξ := rfl
  have hnorm : ContDiffAt ℝ 2 (fun z : E3 => ‖z‖) d := contDiffAt_id.norm ℝ hd
  have hlin : ContDiffAt ℝ 2 (fun z : E3 => inner ℝ z e) d :=
    contDiffAt_id.inner ℝ contDiffAt_const
  have hgc : ContDiffAt ℝ 2 g d := hnorm.add hlin
  have hfc : ContDiffAt ℝ 2 frep (g d) :=
    contDiff_frep.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hfpos : 0 < frep ξ := lt_of_lt_of_le one_pos (one_le_frep hξ0)
  have hlog : ContDiffAt ℝ 2 (fun t => Real.log (frep t)) (g d) := hfc.log hfpos.ne'
  refine ⟨hlog.comp d hgc, ?_⟩
  -- gradient and Laplacian of `ξ = ‖d‖ + d·e`
  set v : E3 := ‖d‖⁻¹ • d + e with hv
  have hdist := Calculus.dist_E3 (c := (0 : E3)) hd
  simp only [sub_zero] at hdist
  have hfl : fderiv ℝ (fun z : E3 => inner ℝ z e) = fun _ => innerSL ℝ e := by
    funext z
    have h : (fun z : E3 => inner ℝ z e) = innerSL ℝ e := by
      funext y
      rw [innerSL_apply_apply, real_inner_comm]
    rw [h]
    exact (innerSL ℝ e).fderiv
  have hgradlin : gradient (fun z : E3 => inner ℝ z e) d = e := by
    refine ext_inner_right ℝ fun w => ?_
    rw [Calculus.inner_grad, hfl, innerSL_apply_apply]
  have hlaplin : Laplacian.laplacian (fun z : E3 => inner ℝ z e) d = 0 := by
    rw [Calculus.lap_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), hfl]
    simp
  have hgradg : gradient g d = v := by
    refine ext_inner_right ℝ fun w => ?_
    have h1 : DifferentiableAt ℝ (fun z : E3 => ‖z‖) d := hnorm.differentiableAt two_ne_zero
    have h2 : DifferentiableAt ℝ (fun z : E3 => inner ℝ z e) d :=
      hlin.differentiableAt two_ne_zero
    rw [Calculus.inner_grad, hg, fderiv_fun_add h1 h2, add_apply,
      ← Calculus.inner_grad, ← Calculus.inner_grad, hdist.1, hgradlin, hv, inner_add_left]
  have hlapg : Laplacian.laplacian g d = 2 / ‖d‖ := by
    have h := ContDiffAt.laplacian_add hnorm hlin
    rw [show g = (fun z : E3 => ‖z‖) + fun z => inner ℝ z e from rfl, h, hdist.2, hlaplin,
      add_zero]
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hev : inner ℝ e v = ξ / ‖d‖ := by
    rw [hv, inner_add_right, real_inner_smul_right, hee, real_inner_comm, hξ]
    field_simp
    ring
  have hvv : ‖v‖ ^ 2 = 2 * ξ / ‖d‖ := by
    rw [hv, norm_add_sq_real, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne',
      real_inner_smul_left, he, hξ]
    field_simp
    ring
  obtain ⟨c1, c2⟩ := comp_E3 (k := frep) (g := g) (y := d) hfc hgc
  constructor
  · have hode := (frep_ode ξ).2
    change -Laplacian.laplacian (fun z => frep (g z)) d
      - 2 * inner ℝ e (gradient (fun z => frep (g z)) d) + frep ξ / ‖d‖ = 0
    rw [c1, c2, hgradg, hlapg, hgd, deriv_frep, real_inner_smul_right, hev, hvv]
    linear_combination (-2 / ‖d‖) * hode
  · have c3 := (comp_E3 (k := fun t => Real.log (frep t)) (g := g) (y := d) hlog hgc).1
    have hdl : deriv (fun t => Real.log (frep t)) ξ = frep1 ξ / frep ξ :=
      ((hasDerivAt_frep ξ).log hfpos.ne').deriv
    change ‖gradient (fun z => Real.log (frep (g z))) d‖ ≤ 2 * min 1 (√(‖d‖ * (1 + ξ)))⁻¹
    rw [c3, hgradg, hgd, hdl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (frep1_pos ξ).le hfpos.le), mul_min_of_nonneg _ _ zero_le_two,
      mul_one]
    set q := frep1 ξ / frep ξ with hq
    have hq0 : 0 ≤ q := div_nonneg (frep1_pos ξ).le hfpos.le
    have h1ξ : 0 < 1 + ξ := by linarith
    have hq1 : q * (1 + ξ) ≤ 5 / 8 := (le_div_iff₀ h1ξ).1 (frep_bounds hξ0).2.1
    have hvn : ‖v‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', he]
      norm_num
    refine le_min ?_ ?_
    · have hq2 : q ≤ 5 / 8 := le_trans (le_mul_of_one_le_right hq0 (by linarith)) hq1
      nlinarith [norm_nonneg v]
    · have hs : 0 < √(‖d‖ * (1 + ξ)) := sqrt_pos.2 (mul_pos hn h1ξ)
      rw [← div_eq_mul_inv, le_div_iff₀ hs]
      refine (sq_le_sq₀ (by positivity) zero_le_two).1 ?_
      have h2 : (q * ‖v‖ * √(‖d‖ * (1 + ξ))) ^ 2
          = 2 * (q * (1 + ξ)) * (q * ξ) := by
        rw [mul_pow, mul_pow, sq_sqrt (mul_pos hn h1ξ).le, hvv]
        field_simp
      have h3 : q * ξ ≤ 5 / 8 := by
        refine le_trans ?_ hq1
        exact mul_le_mul_of_nonneg_left (by linarith) hq0
      rw [h2]
      have h4 := mul_le_mul hq1 h3 (mul_nonneg hq0 hξ0) (by norm_num)
      nlinarith

end Results.Exchange
