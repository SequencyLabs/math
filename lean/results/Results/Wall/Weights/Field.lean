import Results.Wall.Weights.Ell
import Results.Wall.Weights.Basic

/-! The divergence of `carX` and the fourth-order expression `Σ ∂(G ∂ div 𝖷)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {n : ℕ} {ρ : ℝ} {w : Pos (n + 2)} {u : Pos (n + 2) → ℝ} {a : Fin 3}
  {k : Fin (n + 1)}

/-- `|x|`. -/
def rx {n : ℕ} (y : Pos (n + 2)) : ℝ := ‖y 0‖

/-- `1/ℓ`. -/
def mm (ρ : ℝ) {n : ℕ} (y : Pos (n + 2)) : ℝ := (ell ρ y)⁻¹

/-- The set `ℓ > 0`, `x ≠ 0`. -/
def Vpos (ρ : ℝ) (n : ℕ) : Set (Pos (n + 2)) := {z | 0 < ell ρ z ∧ z 0 ≠ 0}

/-- It is open. -/
theorem Vpos_open (hρ : 0 < ρ) : IsOpen (Vpos ρ n) :=
  (Upos_open hρ).inter (isOpen_ne_fun (continuous_apply 0) continuous_const)

/-- The derivative of `|x|`. -/
theorem rx_hasFDerivAt (h : w 0 ≠ 0) :
    HasFDerivAt (rx : Pos (n + 2) → ℝ)
      ((1 / (2 * ‖w 0‖)) • (2 • innerSL ℝ (w 0)).comp (ContinuousLinearMap.proj 0)) w := by
  have h1 := (hasStrictFDerivAt_norm_sq (w 0)).hasFDerivAt
  have h2 := h1.comp w (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 2)) w)
  have h3 := h2.sqrt (by simpa using h)
  have e : (fun y : Pos (n + 2) => Real.sqrt (((fun x : E3 => ‖x‖ ^ 2) ∘ fun f : Pos (n +
      2) => f 0) y))
      = rx := funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [e] at h3
  simpa [Function.comp, Real.sqrt_sq (norm_nonneg (w 0))] using h3

/-- `|x|` is differentiable away from `0`. -/
theorem rx_diff (h : w 0 ≠ 0) : DifferentiableAt ℝ (rx : Pos (n + 2) → ℝ) w :=
  (rx_hasFDerivAt h).differentiableAt

/-- `∂|x|/∂x_a`. -/
theorem pd_rx_zero (h : w 0 ≠ 0) (a : Fin 3) : pd rx 0 a w = w 0 a / ‖w 0‖ := by
  rw [pd_of (rx_hasFDerivAt h)]
  have : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp [ev, EuclideanSpace.inner_single_right]
  field_simp

/-- `|x|` does not depend on `(c, y)`. -/
theorem pd_rx_succ (h : w 0 ≠ 0) (k : Fin (n + 1)) (a : Fin 3) : pd rx k.succ a w = 0 := by
  rw [pd_of (rx_hasFDerivAt h)]
  have : (ev k.succ a : Pos (n + 2)) 0 = 0 := by simp [ev, (Fin.succ_ne_zero k).symm]
  simp [this]

/-- `∂x_b/∂x_a`. -/
theorem pd_coord (a b : Fin 3) :
    pd (fun y : Pos (n + 2) => y 0 b) 0 a w = if b = a then 1 else 0 := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0)).hasFDerivAt (x := w)
  rw [pd_of (F := fun y : Pos (n + 2) => y 0 b) h]
  simp [ev]

/-- A coordinate is differentiable. -/
theorem coord_diff (b : Fin 3) : DifferentiableAt ℝ (fun y : Pos (n + 2) => y 0 b) w :=
  ((EuclideanSpace.proj (𝕜 := ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0)).differentiableAt

/-- `x`-derivative of `|x|^p u` for `u` independent of `x`. -/
theorem pd_rpow_zero (h : w 0 ≠ 0) (hu : DifferentiableAt ℝ u w) (h0 : pd u 0 a w = 0) (p : ℕ) :
    pd (fun y => rx y ^ p * u y) 0 a w = p * rx w ^ (p - 1) * (w 0 a / ‖w 0‖) * u w := by
  rw [pd_mul (F := fun y => rx y ^ p) ((rx_diff h).pow p) hu, pd_pow p (rx_diff h), h0,
    pd_rx_zero h]
  ring

/-- `(c, y)`-derivative of `|x|^p u`. -/
theorem pd_rpow_succ (h : w 0 ≠ 0) (hu : DifferentiableAt ℝ u w) (p : ℕ) :
    pd (fun y => rx y ^ p * u y) k.succ a w = rx w ^ p * pd u k.succ a w := by
  rw [pd_mul (F := fun y => rx y ^ p) ((rx_diff h).pow p) hu, pd_pow p (rx_diff h),
    pd_rx_succ h]
  ring

/-! ### Powers of `1/ℓ` -/

/-- `1/ℓ` is smooth where `ℓ > 0`. -/
theorem mm_cd (hρ : 0 < ρ) : ContDiffOn ℝ ∞ (mm ρ : Pos (n + 2) → ℝ) (Upos ρ n) :=
  (ell_cd hρ).contDiffOn.inv fun _ h => ne_of_gt h

/-- `1/ℓ` is differentiable where `ℓ > 0`. -/
theorem mm_diff (hρ : 0 < ρ) (hw : 0 < ell ρ w) : DifferentiableAt ℝ (mm ρ) w :=
  diffAt (Upos_open hρ) (mm_cd hρ) hw

/-- The derivative of `1/ℓ`. -/
theorem pd_mm (hρ : 0 < ρ) (hw : 0 < ell ρ w) (j : Fin (n + 2)) (a : Fin 3) :
    pd (mm ρ) j a w = -pd (ell ρ) j a w * mm ρ w ^ 2 :=
  pd_inv (ell_diff hρ w) hw.ne'

/-- The derivative of a positive power of `1/ℓ`. -/
theorem pd_mpow (hρ : 0 < ρ) (hw : 0 < ell ρ w) (j : Fin (n + 2)) (a : Fin 3) (p : ℕ) :
    pd (fun y => mm ρ y ^ (p + 1)) j a w
      = -(p + 1) * (mm ρ w ^ (p + 2) * pd (ell ρ) j a w) := by
  rw [pd_pow (p + 1) (mm_diff hρ hw), pd_mm hρ hw]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- `⟨∇u, ∇(1/ℓ)^p⟩`. -/
theorem grw_mpow (hρ : 0 < ρ) (hw : 0 < ell ρ w) (u : Pos (n + 2) → ℝ) (p : ℕ) :
    grw u (fun y => mm ρ y ^ (p + 1)) w
      = -(p + 1) * (mm ρ w ^ (p + 2) * grw u (ell ρ) w) := by
  unfold grw
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pd_mpow hρ hw, Fin.sum_univ_three]
  ring

/-- `Δ_ω (1/ℓ)^p`. -/
theorem lapw_mpow (hρ : 0 < ρ) (hw : 0 < ell ρ w) (p : ℕ) :
    lapw (fun y => mm ρ y ^ (p + 1)) w
      = (p + 1) * (p + 2) * (grw (ell ρ) (ell ρ) w * mm ρ w ^ (p + 3))
        - (p + 1) * (lapw (ell ρ) w * mm ρ w ^ (p + 2)) := by
  unfold lapw grw
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have t : ∀ a : Fin 3, pd (pd (fun y => mm ρ y ^ (p + 1)) k.succ a) k.succ a w
      = (p + 1) * (p + 2) * (pd (ell ρ) k.succ a w * pd (ell ρ) k.succ a w) * mm ρ w ^ (p + 3)
        - (p + 1) * pd (pd (ell ρ) k.succ a) k.succ a w * mm ρ w ^ (p + 2) := by
    intro a
    have e : pd (fun y => mm ρ y ^ (p + 1)) k.succ a
        =ᶠ[𝓝 w] fun y => -(p + 1) * (mm ρ y ^ (p + 1 + 1) * pd (ell ρ) k.succ a y) := by
      filter_upwards [(Upos_open hρ).mem_nhds hw] with y hy
      exact pd_mpow hρ hy _ _ p
    have d1 : DifferentiableAt ℝ (fun y => mm ρ y ^ (p + 1 + 1)) w := (mm_diff hρ hw).pow _
    have d2 : DifferentiableAt ℝ (pd (ell ρ) k.succ a) w :=
      diffAt (Upos_open hρ) (pd_smoothOn (Upos_open hρ) (ell_cd hρ).contDiffOn _ _) hw
    rw [pd_congr e, pd_const_mul (F := fun y => mm ρ y ^ (p + 1 + 1) * pd (ell ρ) k.succ a y)
      _ (d1.mul d2), pd_mul d1 d2, pd_mpow hρ hw _ _ (p + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  simp only [t, Fin.sum_univ_three]
  ring

/-! ### The radial expression -/

/-- `Σ ∂(G ∂F)` for `F = -3 + |x| H₁ + |x|² H₂ + |x|³ H₃` with `H_i` independent of `x`. -/
theorem radial (hρ : 0 < ρ) {H1 H2 H3 : Pos (n + 2) → ℝ}
    (s1 : ContDiffOn ℝ ∞ H1 (Upos ρ n)) (s2 : ContDiffOn ℝ ∞ H2 (Upos ρ n))
    (s3 : ContDiffOn ℝ ∞ H3 (Upos ρ n))
    (z1 : ∀ y ∈ Upos ρ n, ∀ a, pd H1 0 a y = 0) (z2 : ∀ y ∈ Upos ρ n, ∀ a, pd H2 0 a y = 0)
    (z3 : ∀ y ∈ Upos ρ n, ∀ a, pd H3 0 a y = 0) (hw : w ∈ Vpos ρ n)
    {F : Pos (n + 2) → ℝ}
    (hF : F = fun y => -3 + rx y ^ 1 * H1 y + rx y ^ 2 * H2 y + rx y ^ 3 * H3 y) :
    (∑ j, ∑ a, pd (fun y => carG j y * pd F j a y) j a w)
      = 4 * rx w * H1 w + 10 * rx w ^ 2 * H2 w + 18 * rx w ^ 3 * H3 w
        + rx w ^ 3 * lapw H1 w + rx w ^ 4 * lapw H2 w + rx w ^ 5 * lapw H3 w := by
  have hU : IsOpen (Upos ρ n) := Upos_open hρ
  have hV : IsOpen (Vpos ρ n) := Vpos_open hρ
  have d : ∀ {H : Pos (n + 2) → ℝ} (p : ℕ), ContDiffOn ℝ ∞ H (Upos ρ n) → ∀ y ∈ Vpos ρ n,
      DifferentiableAt ℝ (fun y => rx y ^ p * H y) y := fun p s y hy =>
    ((rx_diff hy.2).pow p).mul (diffAt hU s hy.1)
  have split : ∀ y ∈ Vpos ρ n, ∀ j a, pd F j a y
      = pd (fun y => rx y ^ 1 * H1 y) j a y + pd (fun y => rx y ^ 2 * H2 y) j a y
        + pd (fun y => rx y ^ 3 * H3 y) j a y := by
    intro y hy j a
    have d1 := d 1 s1 y hy
    have d2 := d 2 s2 y hy
    have d3 := d 3 s3 y hy
    have d01 := (differentiableAt_const (-3 : ℝ) (x := y)).add d1
    rw [hF, pd_add (F := fun y => -3 + rx y ^ 1 * H1 y + rx y ^ 2 * H2 y) (d01.add d2) d3,
      pd_add (F := fun y => -3 + rx y ^ 1 * H1 y) d01 d2,
      pd_add (F := fun _ => -3) (differentiableAt_const _) d1, pd_const, zero_add]
  have hr : 0 < ‖w 0‖ := norm_pos_iff.2 hw.2
  rw [Fin.sum_univ_succ]
  have X : (∑ a, pd (fun y => carG 0 y * pd F 0 a y) 0 a w)
      = 4 * rx w * H1 w + 10 * rx w ^ 2 * H2 w + 18 * rx w ^ 3 * H3 w := by
    set P : Pos (n + 2) → ℝ := fun y => rx y ^ 1 * H1 y + rx y ^ 2 * (2 * H2 y)
      + rx y ^ 3 * (3 * H3 y) with hP
    have dP1 := d 1 s1 w hw
    have dP2 := d 2 (contDiffOn_const.mul s2 : ContDiffOn ℝ ∞ (fun y => 2 * H2 y) _) w hw
    have dP3 := d 3 (contDiffOn_const.mul s3 : ContDiffOn ℝ ∞ (fun y => 3 * H3 y) _) w hw
    have dP : DifferentiableAt ℝ P w := (dP1.add dP2).add dP3
    have t : ∀ a, pd (fun y => carG 0 y * pd F 0 a y) 0 a w
        = P w + w 0 a ^ 2 / ‖w 0‖ * (H1 w + 4 * rx w * H2 w + 9 * rx w ^ 2 * H3 w) := by
      intro a
      have e : (fun y => carG 0 y * pd F 0 a y) =ᶠ[𝓝 w] fun y => y 0 a * P y := by
        filter_upwards [hV.mem_nhds hw] with y hy
        have hy0 : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 hy.2
        rw [split y hy, pd_rpow_zero hy.2 (diffAt hU s1 hy.1) (z1 y hy.1 a),
          pd_rpow_zero hy.2 (diffAt hU s2 hy.1) (z2 y hy.1 a),
          pd_rpow_zero hy.2 (diffAt hU s3 hy.1) (z3 y hy.1 a)]
        have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
        simp only [carG, w0, hP, rx]
        push_cast
        field_simp
      have q2 : pd (fun y => 2 * H2 y) 0 a w = 0 := by
        rw [pd_const_mul 2 (diffAt hU s2 hw.1), z2 w hw.1, mul_zero]
      have q3 : pd (fun y => 3 * H3 y) 0 a w = 0 := by
        rw [pd_const_mul 3 (diffAt hU s3 hw.1), z3 w hw.1, mul_zero]
      have h2 : DifferentiableAt ℝ (fun y => 2 * H2 y) w := (diffAt hU s2 hw.1).const_mul 2
      have h3 : DifferentiableAt ℝ (fun y => 3 * H3 y) w := (diffAt hU s3 hw.1).const_mul 3
      rw [pd_congr e, pd_mul (coord_diff a) dP, pd_coord, ite_eq_left rfl]
      have pP : pd P 0 a w
          = w 0 a / ‖w 0‖ * (H1 w + 4 * rx w * H2 w + 9 * rx w ^ 2 * H3 w) := by
        rw [hP, pd_add (F := fun y => rx y ^ 1 * H1 y + rx y ^ 2 * (2 * H2 y)) (dP1.add dP2) dP3,
          pd_add dP1 dP2, pd_rpow_zero hw.2 (diffAt hU s1 hw.1) (z1 w hw.1 a),
          pd_rpow_zero hw.2 h2 q2, pd_rpow_zero hw.2 h3 q3]
        push_cast
        ring
      rw [pP]
      ring
    have sq : (∑ a, w 0 a ^ 2) = ‖w 0‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
    rw [Fin.sum_univ_three] at sq
    have hn : ‖w 0‖ ≠ 0 := hr.ne'
    simp only [t, Fin.sum_univ_three]
    have key : w 0 0 ^ 2 / ‖w 0‖ + w 0 1 ^ 2 / ‖w 0‖ + w 0 2 ^ 2 / ‖w 0‖ = rx w := by
      rw [← add_div, ← add_div, sq, rx]
      field_simp
    have key' := congrArg (· * (H1 w + 4 * rx w * H2 w + 9 * rx w ^ 2 * H3 w)) key
    simp only [hP, add_mul] at key' ⊢
    linear_combination key'
  have Z : ∀ k : Fin (n + 1), (∑ a, pd (fun y => carG k.succ y * pd F k.succ a y) k.succ a w)
      = om k * ∑ a, (rx w ^ 3 * pd (pd H1 k.succ a) k.succ a w
          + rx w ^ 4 * pd (pd H2 k.succ a) k.succ a w
          + rx w ^ 5 * pd (pd H3 k.succ a) k.succ a w) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    set Q : Pos (n + 2) → ℝ := fun y => rx y ^ 3 * pd H1 k.succ a y
      + rx y ^ 4 * pd H2 k.succ a y + rx y ^ 5 * pd H3 k.succ a y with hQ
    have e : (fun y => carG k.succ y * pd F k.succ a y) =ᶠ[𝓝 w] fun y => om k * Q y := by
      filter_upwards [hV.mem_nhds hw] with y hy
      rw [split y hy, pd_rpow_succ hy.2 (diffAt hU s1 hy.1),
        pd_rpow_succ hy.2 (diffAt hU s2 hy.1), pd_rpow_succ hy.2 (diffAt hU s3 hy.1)]
      simp only [carG, om, hQ, rx]
      ring
    have p1 := pd_smoothOn hU s1 k.succ a
    have p2 := pd_smoothOn hU s2 k.succ a
    have p3 := pd_smoothOn hU s3 k.succ a
    have dQ1 := d 3 p1 w hw
    have dQ2 := d 4 p2 w hw
    have dQ3 := d 5 p3 w hw
    have dQ : DifferentiableAt ℝ Q w := (dQ1.add dQ2).add dQ3
    rw [pd_congr e, pd_const_mul _ dQ, hQ,
      pd_add (F := fun y => rx y ^ 3 * pd H1 k.succ a y + rx y ^ 4 * pd H2 k.succ a y)
        (dQ1.add dQ2) dQ3, pd_add dQ1 dQ2, pd_rpow_succ hw.2 (diffAt hU p1 hw.1),
      pd_rpow_succ hw.2 (diffAt hU p2 hw.1), pd_rpow_succ hw.2 (diffAt hU p3 hw.1)]
  rw [X]
  simp only [Z]
  have L : ∀ H : Pos (n + 2) → ℝ, lapw H w
      = ∑ k : Fin (n + 1), om k * ∑ a, pd (pd H k.succ a) k.succ a w := fun _ => rfl
  rw [L H1, L H2, L H3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [add_assoc]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.sum_univ_three]
  ring

end Results.Wall.Wts
