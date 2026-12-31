import Results.Wall.Weights.Div

/-! Part (c) of `weight_bounds`: `|Σ ∂(G ∂ div 𝖷)|`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {n : ℕ} {ρ : ℝ} {w : Pos (n + 2)}

/-- Smoothness of `Δ_ω ℓ · (1/ℓ)^p`. -/
theorem cdL (hρ : 0 < ρ) (p : ℕ) :
    ContDiffOn ℝ ∞ (fun y : Pos (n + 2) => lapw (ell ρ) y * mm ρ y ^ p) (Upos ρ n) :=
  (lapw_ell_cd hρ).contDiffOn.mul ((mm_cd hρ).pow p)

/-- Smoothness of `|∇ℓ|² · (1/ℓ)^p`. -/
theorem cdG (hρ : 0 < ρ) (p : ℕ) :
    ContDiffOn ℝ ∞ (fun y : Pos (n + 2) => grw (ell ρ) (ell ρ) y * mm ρ y ^ p) (Upos ρ n) :=
  (grw_ell_cd hρ).contDiffOn.mul ((mm_cd hρ).pow p)

/-- `H₁` is smooth. -/
theorem H1_cd (hρ : 0 < ρ) : ContDiffOn ℝ ∞ (H1 ρ : Pos (n + 2) → ℝ) (Upos ρ n) :=
  contDiffOn_const.mul ((mm_cd hρ).pow 1)

/-- `H₂` is smooth. -/
theorem H2_cd (hρ : 0 < ρ) : ContDiffOn ℝ ∞ (H2 ρ : Pos (n + 2) → ℝ) (Upos ρ n) :=
  (cdL hρ 1).add (contDiffOn_const.mul (cdG hρ 2))

/-- `H₃` is smooth. -/
theorem H3_cd (hρ : 0 < ρ) : ContDiffOn ℝ ∞ (H3 ρ : Pos (n + 2) → ℝ) (Upos ρ n) :=
  (contDiffOn_const.mul (cdL hρ 2)).add (contDiffOn_const.mul (cdG hρ 3))

/-- Powers of `1/ℓ` do not depend on `x`. -/
theorem pd_mpow_zero (hρ : 0 < ρ) (hw : 0 < ell ρ w) (p : ℕ) (a : Fin 3) :
    pd (fun y => mm ρ y ^ p) 0 a w = 0 := by
  rw [pd_pow p (mm_diff hρ hw), pd_mm hρ hw, pd_ell_zero hρ]
  ring

/-- `x`-derivative of `Δ_ω ℓ · (1/ℓ)^p`. -/
theorem pdL_zero (hρ : 0 < ρ) (hw : 0 < ell ρ w) (p : ℕ) (a : Fin 3) :
    pd (fun y => lapw (ell ρ) y * mm ρ y ^ p) 0 a w = 0 := by
  rw [pd_mul (F := lapw (ell ρ)) ((lapw_ell_cd hρ).differentiable (by simp) w)
    ((mm_diff hρ hw).fun_pow p), pd_lapw_ell_zero hρ, pd_mpow_zero hρ hw]
  ring

/-- `x`-derivative of `|∇ℓ|² · (1/ℓ)^p`. -/
theorem pdG_zero (hρ : 0 < ρ) (hw : 0 < ell ρ w) (p : ℕ) (a : Fin 3) :
    pd (fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ p) 0 a w = 0 := by
  rw [pd_mul (F := grw (ell ρ) (ell ρ)) ((grw_ell_cd hρ).differentiable (by simp) w)
    ((mm_diff hρ hw).fun_pow p), pd_grw_ell_zero hρ, pd_mpow_zero hρ hw]
  ring

/-- `H₁` does not depend on `x`. -/
theorem H1_zero (hρ : 0 < ρ) (hw : 0 < ell ρ w) (a : Fin 3) : pd (H1 ρ) 0 a w = 0 := by
  unfold H1
  rw [pd_const_mul (F := fun y => mm ρ y ^ 1) 4 ((mm_diff hρ hw).fun_pow 1),
    pd_mpow_zero hρ hw, mul_zero]

/-- `H₂` does not depend on `x`. -/
theorem H2_zero (hρ : 0 < ρ) (hw : 0 < ell ρ w) (a : Fin 3) : pd (H2 ρ) 0 a w = 0 := by
  have dL := diffAt (Upos_open hρ) (cdL (n := n) hρ 1) hw
  have dG := diffAt (Upos_open hρ) (cdG (n := n) hρ 2) hw
  unfold H2
  rw [pd_add (F := fun y => lapw (ell ρ) y * mm ρ y ^ 1) dL (dG.const_mul (-1)),
    pd_const_mul (F := fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ 2) (-1) dG,
    pdL_zero hρ hw, pdG_zero hρ hw]
  ring

/-- `H₃` does not depend on `x`. -/
theorem H3_zero (hρ : 0 < ρ) (hw : 0 < ell ρ w) (a : Fin 3) : pd (H3 ρ) 0 a w = 0 := by
  have dL := diffAt (Upos_open hρ) (cdL (n := n) hρ 2) hw
  have dG := diffAt (Upos_open hρ) (cdG (n := n) hρ 3) hw
  unfold H3
  rw [pd_add (F := fun y => (-1) * (lapw (ell ρ) y * mm ρ y ^ 2)) (dL.const_mul (-1))
      (dG.const_mul 2),
    pd_const_mul (F := fun y => lapw (ell ρ) y * mm ρ y ^ 2) (-1) dL,
    pd_const_mul (F := fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ 3) 2 dG,
    pdL_zero hρ hw, pdG_zero hρ hw]
  ring

/-- `Δ_ω H₁`. -/
theorem lapw_H1 (hρ : 0 < ρ) (hw : 0 < ell ρ w) :
    lapw (H1 ρ) w = 4 * (2 * (grw (ell ρ) (ell ρ) w * mm ρ w ^ 3)
      - lapw (ell ρ) w * mm ρ w ^ 2) := by
  unfold H1
  rw [lapw_const_mul (u := fun y => mm ρ y ^ 1) (Upos_open hρ) ((mm_cd hρ).pow 1) hw,
    lapw_mpow hρ hw 0]
  push_cast
  ring

/-- `Δ_ω (Δ_ω ℓ · (1/ℓ)^(p+1))`. -/
theorem lapw_L (hρ : 0 < ρ) (hw : 0 < ell ρ w) (p : ℕ) :
    lapw (fun y => lapw (ell ρ) y * mm ρ y ^ (p + 1)) w
      = lapw (lapw (ell ρ)) w * mm ρ w ^ (p + 1)
        + 2 * (-(p + 1) * (mm ρ w ^ (p + 2) * grw (lapw (ell ρ)) (ell ρ) w))
        + lapw (ell ρ) w * ((p + 1) * (p + 2) * (grw (ell ρ) (ell ρ) w * mm ρ w ^ (p + 3))
          - (p + 1) * (lapw (ell ρ) w * mm ρ w ^ (p + 2))) := by
  rw [lapw_mul (u := lapw (ell ρ)) (v := fun y => mm ρ y ^ (p + 1)) (Upos_open hρ)
    (lapw_ell_cd hρ).contDiffOn ((mm_cd hρ).pow _) hw, grw_mpow hρ hw, lapw_mpow hρ hw]

/-- `Δ_ω (|∇ℓ|² · (1/ℓ)^(p+1))`. -/
theorem lapw_G (hρ : 0 < ρ) (hw : 0 < ell ρ w) (p : ℕ) :
    lapw (fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ (p + 1)) w
      = lapw (grw (ell ρ) (ell ρ)) w * mm ρ w ^ (p + 1)
        + 2 * (-(p + 1) * (mm ρ w ^ (p + 2) * grw (grw (ell ρ) (ell ρ)) (ell ρ) w))
        + grw (ell ρ) (ell ρ) w * ((p + 1) * (p + 2) * (grw (ell ρ) (ell ρ) w * mm ρ w ^ (p + 3))
          - (p + 1) * (lapw (ell ρ) w * mm ρ w ^ (p + 2))) := by
  rw [lapw_mul (u := grw (ell ρ) (ell ρ)) (v := fun y => mm ρ y ^ (p + 1)) (Upos_open hρ)
    (grw_ell_cd hρ).contDiffOn ((mm_cd hρ).pow _) hw, grw_mpow hρ hw, lapw_mpow hρ hw]

/-- `Δ_ω H₂`. -/
theorem lapw_H2 (hρ : 0 < ρ) (hw : 0 < ell ρ w) :
    lapw (H2 ρ) w = lapw (fun y => lapw (ell ρ) y * mm ρ y ^ 1) w
      + (-1) * lapw (fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ 2) w := by
  unfold H2
  rw [lapw_add (u := fun y => lapw (ell ρ) y * mm ρ y ^ 1) (Upos_open hρ) (cdL hρ 1)
      (contDiffOn_const.mul (cdG hρ 2)) hw,
    lapw_const_mul (u := fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ 2) (Upos_open hρ)
      (cdG hρ 2) hw]

/-- `Δ_ω H₃`. -/
theorem lapw_H3 (hρ : 0 < ρ) (hw : 0 < ell ρ w) :
    lapw (H3 ρ) w = (-1) * lapw (fun y => lapw (ell ρ) y * mm ρ y ^ 2) w
      + 2 * lapw (fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ 3) w := by
  unfold H3
  rw [lapw_add (u := fun y => (-1) * (lapw (ell ρ) y * mm ρ y ^ 2)) (Upos_open hρ)
      (contDiffOn_const.mul (cdL hρ 2)) (contDiffOn_const.mul (cdG hρ 3)) hw,
    lapw_const_mul (u := fun y => lapw (ell ρ) y * mm ρ y ^ 2) (Upos_open hρ) (cdL hρ 2) hw,
    lapw_const_mul (u := fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ 3) (Upos_open hρ)
      (cdG hρ 3) hw]

/-- Part (c). -/
theorem part_c (hρ : 0 < ρ) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (w : Pos (n + 2)), 0 < ‖w 0‖ →
    0 < ell ρ w → ‖w 0‖ ≤ 1 → qq ρ w ≤ 1 →
    |∑ j, ∑ a, pd (fun z => carG j z * pd (dvg (carX ρ)) j a z) j a w|
      ≤ C * (qq ρ w + qq ρ w * ‖w 0‖ * nn (6 * ρ) w
        + qq ρ w ^ 2 * ‖w 0‖ ^ 2 * nn (6 * ρ) w ^ 2) := by
  obtain ⟨B, hB, b⟩ := ell_bounds hρ
  refine ⟨16 + 200 * B + 200 * B ^ 2, by positivity, fun n w h0 hl hr1 hq1 => ?_⟩
  have h0' : w 0 ≠ 0 := norm_pos_iff.1 h0
  have hV : w ∈ Vpos ρ n := ⟨hl, h0'⟩
  obtain ⟨-, hL0, hL, hΛ, hΛ₂, hL₂, hK, hM⟩ := b n w hl
  have eF : ∀ j a, (fun z => carG j z * pd (dvg (carX ρ)) j a z)
      =ᶠ[𝓝 w] fun z => carG j z * pd (fun y => -3 + rx y ^ 1 * H1 ρ y + rx y ^ 2 * H2 ρ y
        + rx y ^ 3 * H3 ρ y) j a z := by
    intro j a
    filter_upwards [(Vpos_open hρ).mem_nhds hV] with z hz
    refine congrArg _ (pd_congr ?_)
    filter_upwards [(Vpos_open hρ).mem_nhds hz] with y hy
    exact dvg_carX hρ hy
  simp only [pd_congr (eF _ _)]
  rw [radial hρ (H1_cd hρ) (H2_cd hρ) (H3_cd hρ) (fun y hy a => H1_zero hρ hy a)
    (fun y hy a => H2_zero hρ hy a) (fun y hy a => H3_zero hρ hy a) hV rfl]
  have e2 : lapw (H2 ρ) w = lapw (fun y => lapw (ell ρ) y * mm ρ y ^ (0 + 1)) w
      + (-1) * lapw (fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ (1 + 1)) w := lapw_H2 hρ hl
  have e3 : lapw (H3 ρ) w = (-1) * lapw (fun y => lapw (ell ρ) y * mm ρ y ^ (1 + 1)) w
      + 2 * lapw (fun y => grw (ell ρ) (ell ρ) y * mm ρ y ^ (2 + 1)) w := lapw_H3 hρ hl
  rw [lapw_H1 hρ hl, e2, e3, lapw_L hρ hl, lapw_L hρ hl, lapw_G hρ hl, lapw_G hρ hl]
  have hq : qq ρ w = ‖w 0‖ * mm ρ w := div_eq_mul_inv _ _
  rw [hq] at hq1 ⊢
  have := real_c (r := ‖w 0‖) (m := mm ρ w) (N := nn (6 * ρ) w) (B := B)
    (Λ := lapw (ell ρ) w) (Λ₂ := lapw (lapw (ell ρ)) w) (K := grw (lapw (ell ρ)) (ell ρ) w)
    (L₂ := lapw (grw (ell ρ) (ell ρ)) w) (M := grw (grw (ell ρ) (ell ρ)) (ell ρ) w)
    (L := grw (ell ρ) (ell ρ) w) h0.le hr1 (inv_nonneg.2 hl.le) hq1 hB (one_le_nn w)
    hΛ hΛ₂ hK hL₂ hM hL0 hL
  refine le_trans (le_of_eq (congrArg abs ?_)) this
  unfold H1 H2 H3 rx
  push_cast
  ring

end Results.Wall.Wts
