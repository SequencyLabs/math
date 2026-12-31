import Results.Wall.Weights.Div

/-! Part (b) of `weight_bounds`: the quadratic form in `ξ`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {n : ℕ} {ρ : ℝ} {w : Pos (n + 2)}

/-! ### The derivatives of `carX` -/

/-- `∂_x` of the `x`-block. -/
theorem d00 (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (a b : Fin 3) :
    pd (fun y => carX ρ y 0 b) 0 a w
      = -(1 - rx w * mm ρ w) * (if b = a then 1 else 0)
        + mm ρ w / rx w * (w 0 a * w 0 b) := by
  have m1 := mm_diff hρ hw.1
  have m0 : pd (mm ρ) 0 a w = 0 := by
    rw [pd_mm hρ hw.1, pd_ell_zero hρ]
    ring
  simp only [carX_zero]
  rw [pd_add (F := fun y => -y 0 b) (coord_diff b).fun_neg
      (((rx_diff hw.2).fun_pow 1).fun_mul (m1.fun_mul (coord_diff b))),
    pd_neg, pd_coord,
    pd_mul (F := fun y => rx y ^ 1) ((rx_diff hw.2).fun_pow 1) (m1.fun_mul (coord_diff b)),
    pd_pow 1 (rx_diff hw.2), pd_rx_zero hw.2, pd_mul m1 (coord_diff b), m0, pd_coord]
  unfold rx
  push_cast
  ring

/-- `∂_{(c,y)}` of the `x`-block. -/
theorem dk0 (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (i : Fin (n + 1)) (a b : Fin 3) :
    pd (fun y => carX ρ y 0 b) i.succ a w
      = -(rx w * mm ρ w ^ 2 * pd (ell ρ) i.succ a w * w 0 b) := by
  have m1 := mm_diff hρ hw.1
  have c0 : pd (fun y : Pos (n + 2) => y 0 b) i.succ a w = 0 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0)).hasFDerivAt (x := w)
    rw [pd_of (F := fun y : Pos (n + 2) => y 0 b) h]
    simp [ev, (Fin.succ_ne_zero i).symm]
  simp only [carX_zero]
  rw [pd_add (F := fun y => -y 0 b) (coord_diff b).fun_neg
      (((rx_diff hw.2).fun_pow 1).fun_mul (m1.fun_mul (coord_diff b))),
    pd_neg, c0,
    pd_mul (F := fun y => rx y ^ 1) ((rx_diff hw.2).fun_pow 1) (m1.fun_mul (coord_diff b)),
    pd_pow 1 (rx_diff hw.2), pd_rx_succ hw.2, pd_mul m1 (coord_diff b), pd_mm hρ hw.1, c0]
  push_cast
  ring

/-- `∂_x` of the other blocks. -/
theorem d0k (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (k : Fin (n + 1)) (a b : Fin 3) :
    pd (fun y => carX ρ y k.succ b) 0 a w
      = om k * pd (ell ρ) k.succ b w * w 0 a * (mm ρ w * (2 - 3 * (rx w * mm ρ w))) := by
  have m1 := mm_diff hρ hw.1
  have h := pd_ell_diff hρ k.succ b w
  have d1 : DifferentiableAt ℝ (fun y => mm ρ y ^ 1 * pd (ell ρ) k.succ b y) w :=
    (m1.fun_pow 1).fun_mul h
  have d2 : DifferentiableAt ℝ (fun y => mm ρ y ^ 2 * pd (ell ρ) k.succ b y) w :=
    (m1.fun_pow 2).fun_mul h
  have h0 : pd (pd (ell ρ) k.succ b) 0 a w = 0 := by
    rw [pd_ell hρ]
    have e : (fun y : Pos (n + 2) => -dd b (cutf ρ k) (y k.succ))
        = fun y => -pd (S (cutf ρ)) k.succ b y := by
      funext y
      rw [pd_S_succ (cutf_cd hρ)]
    have e2 : pd (S (cutf ρ)) k.succ b = fun y : Pos (n + 2) => dd b (cutf ρ k) (y k.succ) :=
      funext fun y => pd_S_succ (cutf_cd hρ) _ _
    have h1 : HasFDerivAt (dd b (cutf ρ k)) (fderiv ℝ (dd b (cutf ρ k)) (w k.succ)) (w k.succ) :=
      ((dd_smooth (cutf_cd hρ k) b).differentiable (by simp) (w k.succ)).hasFDerivAt
    have hd := h1.comp w (hasFDerivAt_apply (𝕜 := ℝ) k.succ w)
    change HasFDerivAt (fun y : Pos (n + 2) => dd b (cutf ρ k) (y k.succ)) _ w at hd
    rw [pd_neg, pd_of hd]
    simp [ev, (Fin.succ_ne_zero k)]
  have z : ∀ p : ℕ, pd (fun y => mm ρ y ^ p * pd (ell ρ) k.succ b y) 0 a w = 0 := by
    intro p
    rw [pd_mul (F := fun y => mm ρ y ^ p) (m1.fun_pow p) h, pd_pow p m1, pd_mm hρ hw.1,
      pd_ell_zero hρ, h0]
    ring
  have e1 := ((rx_diff hw.2).fun_pow 2).fun_mul d1
  have e2 := ((rx_diff hw.2).fun_pow 3).fun_mul d2
  simp only [carX_succ]
  rw [pd_const_mul (F := fun y => rx y ^ 2 * (mm ρ y ^ 1 * pd (ell ρ) k.succ b y)
      - rx y ^ 3 * (mm ρ y ^ 2 * pd (ell ρ) k.succ b y)) _ (e1.fun_sub e2), pd_sub e1 e2,
    pd_rpow_zero hw.2 d1 (z 1), pd_rpow_zero hw.2 d2 (z 2)]
  have hr : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.2 hw.2
  unfold rx
  push_cast
  field_simp

/-- `∂_{(c,y)}` of the other blocks. -/
theorem dkk (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (i k : Fin (n + 1)) (a b : Fin 3) :
    pd (fun y => carX ρ y k.succ b) i.succ a w
      = om k * rx w ^ 2 *
        (-(1 - 2 * (rx w * mm ρ w)) * mm ρ w ^ 2
            * (pd (ell ρ) i.succ a w * pd (ell ρ) k.succ b w)
          + (1 - rx w * mm ρ w) * mm ρ w * pd (pd (ell ρ) k.succ b) i.succ a w) := by
  have m1 := mm_diff hρ hw.1
  have h := pd_ell_diff hρ k.succ b w
  have d1 : DifferentiableAt ℝ (fun y => mm ρ y ^ 1 * pd (ell ρ) k.succ b y) w :=
    (m1.fun_pow 1).fun_mul h
  have d2 : DifferentiableAt ℝ (fun y => mm ρ y ^ 2 * pd (ell ρ) k.succ b y) w :=
    (m1.fun_pow 2).fun_mul h
  have e1 := ((rx_diff hw.2).fun_pow 2).fun_mul d1
  have e2 := ((rx_diff hw.2).fun_pow 3).fun_mul d2
  simp only [carX_succ]
  rw [pd_const_mul (F := fun y => rx y ^ 2 * (mm ρ y ^ 1 * pd (ell ρ) k.succ b y)
      - rx y ^ 3 * (mm ρ y ^ 2 * pd (ell ρ) k.succ b y)) _ (e1.fun_sub e2), pd_sub e1 e2,
    pd_rpow_succ hw.2 d1, pd_rpow_succ hw.2 d2, pd_mul (m1.fun_pow 1) h,
    pd_mul (m1.fun_pow 2) h, pd_mpow hρ hw.1 _ _ 0, pd_mpow hρ hw.1 _ _ 1]
  push_cast
  ring

/-! ### Bilinear sums -/

/-- A bilinear sum with real coefficients of the products `Re(ξ̄ η)`. -/
theorem bilin {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℝ) (v : κ → ℝ) (ξ : ι → ℂ)
    (η : κ → ℂ) :
    (∑ i, ∑ k, u i * v k * (conj (ξ i) * η k).re)
      = (conj (∑ i, (u i : ℂ) * ξ i) * ∑ k, (v k : ℂ) * η k).re := by
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  have : (u i : ℂ) * conj (ξ i) * ((v k : ℂ) * η k)
      = ((u i * v k : ℝ) : ℂ) * (conj (ξ i) * η k) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]

/-- The diagonal term. -/
theorem re_conj_self (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.conj_mul']
  norm_cast

/-! ### The estimate -/

/-- The real inequality behind part (b). -/
theorem real_b {r m P Q R H N BS Bh Z : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hm : 0 ≤ m)
    (hq : r * m ≤ 1 / 2) (hR : |R| ≤ P * Q) (hH : |H| ≤ 3 * Bh * N)
    (hQ : Q ^ 2 ≤ BS * N) :
    3 * (r * m) * P ^ 2 + 4 * (1 - r * m) * r ^ 2 * Z
        - (20 * BS + 12 * Bh) * (r * m) * r ^ 2 * N
      ≤ 4 * (r * m) * P ^ 2 + 4 * (1 - r * m) * r ^ 2 * Z + 8 * r ^ 2 * m * (1 - 2 * (r * m)) * R
        + 4 * r ^ 4 * ((1 - r * m) * m * H - (1 - 2 * (r * m)) * m ^ 2 * Q ^ 2) := by
  have hq0 : 0 ≤ r * m := mul_nonneg hr hm
  have hR' := (abs_le.1 hR).1
  have c2 : 0 ≤ 1 - 2 * (r * m) := by linarith
  have c3 : 1 - 2 * (r * m) ≤ 1 := by linarith
  have a1 : -((r * m) * P ^ 2 + 16 * (r * m) * r ^ 2 * Q ^ 2)
      ≤ 8 * r ^ 2 * m * (1 - 2 * (r * m)) * R := by
    have h1 : 8 * r ^ 2 * m * (1 - 2 * (r * m)) * (-(P * Q))
        ≤ 8 * r ^ 2 * m * (1 - 2 * (r * m)) * R :=
      mul_le_mul_of_nonneg_left hR' (mul_nonneg (by positivity) c2)
    have hPQ : 0 ≤ P * Q := (abs_nonneg R).trans hR
    have h2 : 8 * r ^ 2 * m * (1 - 2 * (r * m)) * (P * Q) ≤ 8 * r ^ 2 * m * 1 * (P * Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c3 (by positivity)) hPQ
    have h3 := mul_nonneg hq0 (sq_nonneg (P - 4 * r * Q))
    nlinarith
  have a2 : -(12 * Bh * (r * m) * r ^ 2 * N) ≤ 4 * r ^ 4 * ((1 - r * m) * m * H) := by
    have h1 : |(1 - r * m) * H| ≤ 3 * Bh * N := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - r * m)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hH
    have h2 := (abs_le.1 h1).1
    have h3 : 0 ≤ 3 * Bh * N := (abs_nonneg _).trans hH
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * r ^ 4 * m by positivity)
    have h5 : r ^ 4 * m ≤ (r * m) * r ^ 2 := by
      have : r ^ 4 * m = (r * m) * r ^ 2 * r := by ring
      rw [this]
      exact mul_le_of_le_one_right (mul_nonneg hq0 (sq_nonneg _)) hr1
    have h6 := mul_le_mul_of_nonneg_right h5 h3
    nlinarith
  have a3 : -(4 * (r * m) * r ^ 2 * Q ^ 2)
      ≤ -(4 * r ^ 4 * ((1 - 2 * (r * m)) * m ^ 2 * Q ^ 2)) := by
    have h1 : 4 * r ^ 4 * ((1 - 2 * (r * m)) * m ^ 2 * Q ^ 2)
        ≤ 4 * r ^ 4 * (1 * m ^ 2 * Q ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c3 (sq_nonneg _)) (sq_nonneg _)
    have h2 : 4 * r ^ 4 * (1 * m ^ 2 * Q ^ 2) = 4 * (r * m) * r ^ 2 * Q ^ 2 * (r * m) := by ring
    have h3 : 4 * (r * m) * r ^ 2 * Q ^ 2 * (r * m) ≤ 4 * (r * m) * r ^ 2 * Q ^ 2 :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (sq_nonneg _)) (by linarith)
    linarith
  have a4 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 20 * (r * m) * r ^ 2 by positivity)
  nlinarith

/-- `nearSq` in block form. -/
theorem nearSq_eq (ξ : Fin (n + 2) → Fin 3 → ℂ) :
    nearSq ρ w ξ = ∑ i : Fin (n + 1), ind ρ i w * ∑ a, ‖ξ i.succ a‖ ^ 2 := by
  rw [Fin.sum_univ_succ]
  unfold nearSq ind
  simp [Fin.succ_zero_eq_one]

/-- Part (b). -/
theorem part_b (hρ : 0 < ρ) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (w : Pos (n + 2)), 0 < ‖w 0‖ →
    0 < ell ρ w → ‖w 0‖ ≤ 1 → qq ρ w ≤ 1 / 2 → ∀ ξ : Fin (n + 2) → Fin 3 → ℂ,
    3 * qq ρ w * ‖∑ a, (w 0 a : ℂ) * ξ 0 a‖ ^ 2
        + 4 * (1 - qq ρ w) * ‖w 0‖ ^ 2 * (∑ j : Fin (n + 1), wt j.succ * ∑ a, ‖ξ j.succ a‖ ^ 2)
        - C * qq ρ w * ‖w 0‖ ^ 2 * nearSq ρ w ξ
      ≤ 4 * (∑ j, ∑ a, ∑ k, ∑ b, carG j w * pd (fun z => carX ρ z k b) j a w
          * (starRingEnd ℂ (ξ j a) * ξ k b).re)
        - 2 * ∑ j, ∑ a, fderiv ℝ (carG j) w (carX ρ w) * ‖ξ j a‖ ^ 2 := by
  obtain ⟨BS, hBS, bs⟩ := ell_bounds hρ
  obtain ⟨Bh, hBh, bh⟩ := ell_block_bounds hρ
  refine ⟨20 * BS + 12 * Bh, by positivity, fun n w h0 hl hr1 hq ξ => ?_⟩
  have h0' : w 0 ≠ 0 := norm_pos_iff.1 h0
  have hr : ‖w 0‖ ≠ 0 := h0.ne'
  have hV : w ∈ Vpos ρ n := ⟨hl, h0'⟩
  have hqe : qq ρ w = rx w * mm ρ w := div_eq_mul_inv _ _
  have hrx : ‖w 0‖ = rx w := rfl
  rw [hqe] at hq ⊢
  rw [hrx] at hr1 hr h0 ⊢
  set r : ℝ := rx w with hrdef
  set m : ℝ := mm ρ w with hmdef
  set pl : Fin (n + 1) → Fin 3 → ℝ := fun i a => pd (ell ρ) i.succ a w with hpl
  set h : Fin (n + 1) → Fin 3 → Fin 3 → ℝ :=
    fun i a b => -dd a (dd b (cutf ρ i)) (w i.succ) with hh
  set P : ℂ := ∑ a, (w 0 a : ℂ) * ξ 0 a with hP
  set Q : ℂ := ∑ p : Fin (n + 1) × Fin 3, ((om p.1 * pl p.1 p.2 : ℝ) : ℂ) * ξ p.1.succ p.2
    with hQ
  set R : ℝ := (conj P * Q).re with hR
  set H : ℝ := ∑ i, om i ^ 2 * ∑ a, ∑ b, h i a b * (conj (ξ i.succ a) * ξ i.succ b).re with hHdef
  set X : ℝ := ∑ a, ‖ξ 0 a‖ ^ 2 with hX
  set Z : ℝ := ∑ i : Fin (n + 1), om i * ∑ a, ‖ξ i.succ a‖ ^ 2 with hZ
  set N : ℝ := ∑ i : Fin (n + 1), ind ρ i w * ∑ a, ‖ξ i.succ a‖ ^ 2 with hN
  have hPP : (∑ a, ∑ b, w 0 a * w 0 b * (conj (ξ 0 a) * ξ 0 b).re) = ‖P‖ ^ 2 := by
    rw [bilin, re_conj_self]
  have hQQ : (∑ p : Fin (n + 1) × Fin 3, ∑ s : Fin (n + 1) × Fin 3,
      om p.1 * pl p.1 p.2 * (om s.1 * pl s.1 s.2) * (conj (ξ p.1.succ p.2) * ξ s.1.succ s.2).re)
        = ‖Q‖ ^ 2 := by
    rw [bilin, re_conj_self]
  have hPQ : (∑ a, ∑ s : Fin (n + 1) × Fin 3,
      w 0 a * (om s.1 * pl s.1 s.2) * (conj (ξ 0 a) * ξ s.1.succ s.2).re) = R := by
    rw [bilin]
  have hQP : (∑ p : Fin (n + 1) × Fin 3, ∑ b,
      om p.1 * pl p.1 p.2 * w 0 b * (conj (ξ p.1.succ p.2) * ξ 0 b).re) = R := by
    rw [bilin, hR, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  -- the four blocks
  have S00 : (∑ a, ∑ b, carG 0 w * pd (fun z => carX ρ z 0 b) 0 a w
      * (conj (ξ 0 a) * ξ 0 b).re) = r ^ 2 * (-(1 - r * m) * X + m / r * ‖P‖ ^ 2) := by
    have t : ∀ a b : Fin 3, carG 0 w * pd (fun z => carX ρ z 0 b) 0 a w
        * (conj (ξ 0 a) * ξ 0 b).re
        = r ^ 2 * (-(1 - r * m)) * (if b = a then (conj (ξ 0 a) * ξ 0 b).re else 0)
          + r ^ 2 * (m / r) * (w 0 a * w 0 b * (conj (ξ 0 a) * ξ 0 b).re) := by
      intro a b
      have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
      rw [d00 hρ hV]
      simp only [carG, w0, hrx, ← hrdef, ← hmdef]
      split_ifs <;> ring
    simp only [t, Finset.sum_add_distrib, ← Finset.mul_sum, hPP, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, re_conj_self, ← hX]
    ring
  have S0k : (∑ a, ∑ k : Fin (n + 1), ∑ b, carG 0 w * pd (fun z => carX ρ z k.succ b) 0 a w
      * (conj (ξ 0 a) * ξ k.succ b).re) = r ^ 2 * (m * (2 - 3 * (r * m)) * R) := by
    have t : ∀ (a : Fin 3) (k : Fin (n + 1)) (b : Fin 3),
        carG 0 w * pd (fun z => carX ρ z k.succ b) 0 a w * (conj (ξ 0 a) * ξ k.succ b).re
          = r ^ 2 * (m * (2 - 3 * (r * m)))
            * (w 0 a * (om k * pl k b) * (conj (ξ 0 a) * ξ k.succ b).re) := by
      intro a k b
      have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
      rw [d0k hρ hV]
      simp only [carG, w0, hrx, ← hrdef, ← hmdef, hpl]
      ring
    simp only [t, ← Finset.mul_sum]
    rw [← hPQ]
    simp only [Fintype.sum_prod_type]
    ring
  have Sk0 : (∑ i : Fin (n + 1), ∑ a, ∑ b, carG i.succ w * pd (fun z => carX ρ z 0 b) i.succ a w
      * (conj (ξ i.succ a) * ξ 0 b).re) = r ^ 2 * (-(r * m ^ 2) * R) := by
    have t : ∀ (i : Fin (n + 1)) (a b : Fin 3),
        carG i.succ w * pd (fun z => carX ρ z 0 b) i.succ a w * (conj (ξ i.succ a) * ξ 0 b).re
          = r ^ 2 * (-(r * m ^ 2))
            * (om i * pl i a * w 0 b * (conj (ξ i.succ a) * ξ 0 b).re) := by
      intro i a b
      rw [dk0 hρ hV]
      simp only [carG, om, hrx, ← hrdef, ← hmdef, hpl]
      ring
    simp only [t, ← Finset.mul_sum]
    rw [← hQP]
    simp only [Fintype.sum_prod_type]
    ring
  have Skk : (∑ i : Fin (n + 1), ∑ a, ∑ k : Fin (n + 1), ∑ b,
      carG i.succ w * pd (fun z => carX ρ z k.succ b) i.succ a w
        * (conj (ξ i.succ a) * ξ k.succ b).re)
      = r ^ 2 * (r ^ 2 * (-(1 - 2 * (r * m)) * m ^ 2 * ‖Q‖ ^ 2 + (1 - r * m) * m * H)) := by
    have t : ∀ (i : Fin (n + 1)) (a : Fin 3) (k : Fin (n + 1)) (b : Fin 3),
        carG i.succ w * pd (fun z => carX ρ z k.succ b) i.succ a w
          * (conj (ξ i.succ a) * ξ k.succ b).re
          = r ^ 4 * (-(1 - 2 * (r * m)) * m ^ 2)
              * (om i * pl i a * (om k * pl k b) * (conj (ξ i.succ a) * ξ k.succ b).re)
            + (if i = k then r ^ 4 * ((1 - r * m) * m)
              * (om i ^ 2 * (h i a b * (conj (ξ i.succ a) * ξ i.succ b).re)) else 0) := by
      intro i a k b
      rw [dkk hρ hV, pd2_ell hρ]
      simp only [carG, hrx, ← hrdef, ← hmdef, hpl, hh]
      have e : wt i.succ = om i := rfl
      rw [e]
      split_ifs with c
      · subst c; ring
      · ring
    have e1 : (∑ i : Fin (n + 1), ∑ a : Fin 3, ∑ k : Fin (n + 1), ∑ b : Fin 3,
        om i * pl i a * (om k * pl k b) * (conj (ξ i.succ a) * ξ k.succ b).re) = ‖Q‖ ^ 2 := by
      rw [← hQQ]
      simp only [Fintype.sum_prod_type]
    have e2 : (∑ i : Fin (n + 1), ∑ a : Fin 3, ∑ k : Fin (n + 1), ∑ b : Fin 3,
        (if i = k then r ^ 4 * ((1 - r * m) * m)
          * (om i ^ 2 * (h i a b * (conj (ξ i.succ a) * ξ i.succ b).re)) else 0))
        = r ^ 4 * ((1 - r * m) * m) * H := by
      rw [hHdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, ← Finset.mul_sum]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    simp only [t, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e1]
    rw [e2]
    ring
  -- the drift of the coefficients
  have D : (∑ j, ∑ a, fderiv ℝ (carG j) w (carX ρ w) * ‖ξ j a‖ ^ 2)
      = -(2 * (1 - r * m) * r ^ 2) * (X + Z) := by
    have dG : ∀ j : Fin (n + 2), fderiv ℝ (carG j) w (carX ρ w)
        = -(2 * (1 - r * m) * r ^ 2) * wt j := by
      intro j
      have e : (carG j : Pos (n + 2) → ℝ) = fun y => wt j * rx y ^ 2 := by
        funext y; unfold carG rx; ring
      have d2 : ∀ a, pd (carG j) 0 a w = wt j * (2 * w 0 a) := by
        intro a
        rw [e, pd_const_mul (F := fun y => rx y ^ 2) _ ((rx_diff h0').fun_pow 2),
          pd_pow 2 (rx_diff h0'), pd_rx_zero h0']
        unfold rx at *
        push_cast
        field_simp
      have dz : ∀ (i : Fin (n + 1)) a, pd (carG j) i.succ a w = 0 := by
        intro i a
        rw [e, pd_const_mul (F := fun y => rx y ^ 2) _ ((rx_diff h0').fun_pow 2),
          pd_pow 2 (rx_diff h0'), pd_rx_succ h0']
        ring
      have X0 : ∀ a, carX ρ w 0 a = -(1 - r * m) * w 0 a := by
        intro a
        rw [carX_zero, ← hrdef, ← hmdef]
        ring
      have sq : (∑ a, w 0 a ^ 2) = r ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      rw [fderiv_eq_pd, Fin.sum_univ_succ]
      simp only [dz, d2, X0, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← sq]
      simp only [Fin.sum_univ_three]
      ring
    simp only [dG]
    rw [Fin.sum_univ_succ, hX, hZ]
    have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
    have e : ∀ i : Fin (n + 1), (∑ a, -(2 * (1 - r * m) * r ^ 2) * wt i.succ * ‖ξ i.succ a‖ ^ 2)
        = -(2 * (1 - r * m) * r ^ 2) * (om i * ∑ a, ‖ξ i.succ a‖ ^ 2) := by
      intro i
      rw [← Finset.mul_sum, mul_assoc]
      rfl
    simp only [e, w0, mul_one, ← Finset.mul_sum]
    ring
  have T : (∑ j, ∑ a, ∑ k, ∑ b, carG j w * pd (fun z => carX ρ z k b) j a w
      * (conj (ξ j a) * ξ k b).re)
      = r ^ 2 * (-(1 - r * m) * X + m / r * ‖P‖ ^ 2) + r ^ 2 * (m * (2 - 3 * (r * m)) * R)
        + (r ^ 2 * (-(r * m ^ 2) * R)
          + r ^ 2 * (r ^ 2 * (-(1 - 2 * (r * m)) * m ^ 2 * ‖Q‖ ^ 2 + (1 - r * m) * m * H))) := by
    rw [← S00, ← S0k, ← Sk0, ← Skk]
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := n + 1), Finset.sum_add_distrib]
  -- the bounds
  have hr0 : 0 ≤ r := h0.le
  have hm0 : 0 ≤ m := inv_nonneg.2 hl.le
  have hind : ∀ (i : Fin (n + 1)) a, ind ρ i w = 0 → pl i a = 0 := by
    intro i a c
    have := (bh n w i).1 a
    rw [c, mul_zero] at this
    exact abs_nonpos_iff.1 this
  have h01 : ∀ i : Fin (n + 1), ind ρ i w = 0 ∨ ind ρ i w = 1 := by
    intro i
    unfold ind
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    · simp only [Fin.cases_succ]
      by_cases c : spec w a ∈ Metric.ball (0 : E3) (6 * ρ) <;> simp [c]
  have bQ : ‖Q‖ ^ 2 ≤ BS * N := by
    have h1 : ‖Q‖ ≤ ∑ p : Fin (n + 1) × Fin 3,
        |om p.1 * pl p.1 p.2| * (ind ρ p.1 w * ‖ξ p.1.succ p.2‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases h01 p.1 with c | c
      · rw [hind _ _ c]; simp
      · rw [c, one_mul]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin (n + 1) × Fin 3 => |om p.1 * pl p.1 p.2|)
      (fun p => ind ρ p.1 w * ‖ξ p.1.succ p.2‖)
    have h3 : (∑ p : Fin (n + 1) × Fin 3, |om p.1 * pl p.1 p.2| ^ 2) ≤ BS := by
      refine le_trans ?_ (bs n w hl).1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
      rw [sq_abs, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (om_pos i).le (om_le i))
    have h4 : (∑ p : Fin (n + 1) × Fin 3, (ind ρ p.1 w * ‖ξ p.1.succ p.2‖) ^ 2) = N := by
      rw [Fintype.sum_prod_type, hN]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases h01 i with c | c <;> simp [c]
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h5.trans (h2.trans ?_)
    rw [h4]
    refine mul_le_mul_of_nonneg_right h3 ?_
    rw [← h4]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bH : |H| ≤ 3 * Bh * N := by
    rw [hN, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine abs_om_mul (sq_nonneg _) (pow_le_one₀ (om_pos i).le (om_le i)) ?_
    have hi : 0 ≤ Bh * ind ρ i w := mul_nonneg hBh (ind_nonneg _ _)
    have t : ∀ a b : Fin 3, |h i a b * (conj (ξ i.succ a) * ξ i.succ b).re|
        ≤ Bh * ind ρ i w * ((‖ξ i.succ a‖ ^ 2 + ‖ξ i.succ b‖ ^ 2) / 2) := by
      intro a b
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) hi
      · rw [hh]
        simp only [abs_neg]
        exact (bh n w i).2 a b
      · refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖ξ i.succ a‖ - ‖ξ i.succ b‖)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => t a b)).trans ?_
    simp only [Fin.sum_univ_three]
    linarith
  have bR : |R| ≤ ‖P‖ * ‖Q‖ := by
    rw [hR]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have key := real_b (Z := Z) hr0 hr1 hm0 hq bR bH bQ
  have eZ : (∑ j : Fin (n + 1), wt j.succ * ∑ a, ‖ξ j.succ a‖ ^ 2) = Z := rfl
  rw [eZ, nearSq_eq, ← hN, T, D]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

end Results.Wall.Wts
