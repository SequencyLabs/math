import Results.Wall.Carleman.Region

/-! The weight `e^{τφ}/|x|`, its derivatives, and `𝖾` (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Carl

variable {n : ℕ} {ρ r₀ δ τ : ℝ} {z : Pos (n + 2)}

/-- `e^{τφ}/|x|`, smooth and cut off. -/
def F0 (ρ r₀ δ τ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ :=
  cutF ρ fun p => Real.exp (τ * pf r₀ δ p) / rr r₀ p

/-- The weight `F0` is smooth and bounded. -/
theorem F0_sb (G : Good ρ r₀ δ) : SmoothBdd (F0 ρ r₀ δ τ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 (((contDiff_const.mul (pf_smooth G)).exp).div (rr_smooth G)
    fun p => (rr_pos G p).ne')

/-- `F0 = e^{τφ}/|x|` in the region. -/
theorem F0_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) :
    F0 ρ r₀ δ τ z = Real.exp (τ * phi ρ z) / ‖z 0‖ := by
  rw [F0, cutF_eq (h.le1 G), pf_eq G h, rr_eq G h]

/-- `∂ log (e^{τφ}/|x|)`. -/
def gg (ρ r₀ δ τ : ℝ) {n : ℕ} (j : Fin (n + 2)) (a : Fin 3) (z : Pos (n + 2)) : ℝ :=
  τ * pd (Phi ρ r₀ δ) j a z - d0 j * z 0 a * (‖z 0‖ ^ 2)⁻¹

/-- Partial derivatives of `F0`. -/
theorem pd_F0 (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) (a : Fin 3) :
    pd (F0 ρ r₀ δ τ) j a z = F0 ρ r₀ δ τ z * gg ρ r₀ δ τ j a z := by
  have hr := h.r G
  have hsq : ‖z 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hsqrt : √(‖z 0‖ ^ 2) = ‖z 0‖ := Real.sqrt_sq hr.le
  have e : (F0 ρ r₀ δ τ : Pos (n + 2) → ℝ) =ᶠ[𝓝 z]
      fun y => Real.exp (τ * Phi ρ r₀ δ y) * (√(‖y 0‖ ^ 2))⁻¹ := by
    filter_upwards [U_nhds G h] with y hy
    rw [F0_eq G (InU.of_mem hy), Phi_eq G (InU.of_mem hy), Real.sqrt_sq (norm_nonneg _),
      div_eq_mul_inv]
  have hΦ : DifferentiableAt ℝ (Phi ρ r₀ δ : Pos (n + 2) → ℝ) z :=
    ((Phi_smooth G).differentiable (by simp)) z
  have hτ : DifferentiableAt ℝ (fun y : Pos (n + 2) => τ * Phi ρ r₀ δ y) z := hΦ.const_mul τ
  have hs : DifferentiableAt ℝ (fun y : Pos (n + 2) => √(‖y 0‖ ^ 2)) z :=
    (differentiableAt_normSq z).sqrt hsq
  have hsne : √(‖z 0‖ ^ 2) ≠ 0 := by rw [hsqrt]; exact hr.ne'
  have hi : DifferentiableAt ℝ (fun y : Pos (n + 2) => (√(‖y 0‖ ^ 2))⁻¹) z := hs.inv hsne
  have hco : (if j = 0 then 2 * z 0 a else 0) = 2 * (d0 j * z 0 a) := by
    unfold d0; split_ifs <;> simp
  rw [pd_congr e, pd_mul hτ.exp hi, pd_exp hτ, pd_const_mul τ hΦ, pd_inv hs hsne,
    pd_sqrt (differentiableAt_normSq z) hsq, pd_normSq, e.eq_of_nhds, hsqrt, hco, gg]
  field_simp
  ring

/-- The logarithmic derivative of `F0` is differentiable. -/
theorem diff_gg (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) (a : Fin 3) :
    DifferentiableAt ℝ (gg ρ r₀ δ τ j a) z := by
  have hsq : ‖z 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (h.r G).ne'
  exact ((diff_pdPhi G j a z).const_mul τ).sub
    (((differentiableAt_coord z a).const_mul (d0 j)).mul ((differentiableAt_normSq z).inv hsq))

/-- Partial derivatives of the logarithmic derivative of `F0`. -/
theorem pd_gg (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) (a : Fin 3) :
    pd (gg ρ r₀ δ τ j a) j a z = τ * pd (pd (Phi ρ r₀ δ) j a) j a z
      - d0 j * ((‖z 0‖ ^ 2)⁻¹ - 2 * z 0 a ^ 2 / (‖z 0‖ ^ 2) ^ 2) := by
  have hr := h.r G
  have hsq : ‖z 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have h1 : DifferentiableAt ℝ (fun y : Pos (n + 2) => d0 j * y 0 a) z :=
    (differentiableAt_coord z a).const_mul (d0 j)
  have h2 : DifferentiableAt ℝ (fun y : Pos (n + 2) => (‖y 0‖ ^ 2)⁻¹) z :=
    (differentiableAt_normSq z).inv hsq
  have h3 : DifferentiableAt ℝ (fun y => τ * pd (Phi ρ r₀ δ) j a y) z :=
    (diff_pdPhi G j a z).const_mul τ
  have h4 : DifferentiableAt ℝ (fun y : Pos (n + 2) => d0 j * y 0 a * (‖y 0‖ ^ 2)⁻¹) z :=
    h1.mul h2
  have e : (gg ρ r₀ δ τ j a : Pos (n + 2) → ℝ) = fun y =>
      τ * pd (Phi ρ r₀ δ) j a y - d0 j * y 0 a * (‖y 0‖ ^ 2)⁻¹ := rfl
  have hco : (if j = 0 then 2 * z 0 a else 0) = 2 * (d0 j * z 0 a) := by
    unfold d0; split_ifs <;> simp
  have hd : d0 j * d0 j = d0 j := by unfold d0; split_ifs <;> simp
  have hdj : pd (fun y : Pos (n + 2) => y 0 a) j a z = d0 j := pd_coord z j a
  rw [e, pd_sub h3 h4, pd_const_mul τ (diff_pdPhi G j a z), pd_mul h1 h2,
    pd_const_mul _ (differentiableAt_coord z a), hdj, pd_inv (differentiableAt_normSq z) hsq,
    pd_normSq, hco, hd]
  have : d0 j * z 0 a * (-(2 * (d0 j * z 0 a)) / (‖z 0‖ ^ 2) ^ 2)
      = -(d0 j * (2 * z 0 a ^ 2 / (‖z 0‖ ^ 2) ^ 2)) := by
    linear_combination (-(2 * z 0 a ^ 2 / (‖z 0‖ ^ 2) ^ 2)) * hd
  rw [this]
  ring

/-- Second partial derivatives of `F0`. -/
theorem pd2_F0 (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) (a : Fin 3) :
    pd (pd (F0 ρ r₀ δ τ) j a) j a z = F0 ρ r₀ δ τ z * (gg ρ r₀ δ τ j a z ^ 2
      + (τ * pd (pd (Phi ρ r₀ δ) j a) j a z
        - d0 j * ((‖z 0‖ ^ 2)⁻¹ - 2 * z 0 a ^ 2 / (‖z 0‖ ^ 2) ^ 2))) := by
  have e : pd (F0 ρ r₀ δ τ) j a =ᶠ[𝓝 z]
      fun y => F0 ρ r₀ δ τ y * gg ρ r₀ δ τ j a y := by
    filter_upwards [U_nhds G h] with y hy
    exact pd_F0 G (InU.of_mem hy) j a
  rw [pd_congr e, pd_mul (((F0_sb G).1.differentiable (by simp)) z) (diff_gg G h j a),
    pd_F0 G h, pd_gg G h]
  ring

/-! ### `𝖾` -/

/-- The sum of the squared coordinates of `x`. -/
theorem sum_sq_x (x : E3) : ∑ a, x a ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm

/-- The energy weight in terms of `q` and `lsq`. -/
theorem carE_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) :
    carE ρ z = (1 - qq ρ z) ^ 2 * (1 + qq ρ z ^ 2 * lsq ρ z) := by
  have hr := h.r G
  have hl := h.l G
  have key : ∀ j : Fin (n + 2), carG j z * ∑ a, pd (phi ρ) j a z ^ 2
      = (∑ a, carX ρ z j a ^ 2) / carG j z := by
    intro j
    have hG : carG j z ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr.ne') (wt_pos j).ne'
    have : ∑ a, carX ρ z j a ^ 2 = carG j z ^ 2 * ∑ a, pd (phi ρ) j a z ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [carX_eq G.ρ0 (h.ne G) hl, mul_pow]
    rw [this]
    field_simp
  have h0 : (∑ a, carX ρ z 0 a ^ 2) / carG 0 z = (1 - qq ρ z) ^ 2 := by
    have e : ∀ a, carX ρ z 0 a = -(1 - qq ρ z) * z 0 a := fun a => rfl
    have hG : carG 0 z = ‖z 0‖ ^ 2 := by simp [carG, wt]
    simp_rw [e, mul_pow, neg_sq]
    rw [← Finset.mul_sum, sum_sq_x, hG]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')
  have hs : ∀ j : Fin (n + 1), (∑ a, carX ρ z j.succ a ^ 2) / carG j.succ z
      = (1 - qq ρ z) ^ 2 * qq ρ z ^ 2 * (wt j.succ * ∑ a, pd (ell ρ) j.succ a z ^ 2) := by
    intro j
    have e : ∀ a, carX ρ z j.succ a
        = ‖z 0‖ ^ 2 * ((1 - qq ρ z) / ell ρ z) * wt j.succ * pd (ell ρ) j.succ a z := by
      intro a
      change ‖z 0‖ ^ 2 * ((1 - qq ρ z) / ell ρ z) * (wt j.succ * pd (ell ρ) j.succ a z) = _
      ring
    have hw := (wt_pos j.succ).ne'
    have hq : qq ρ z = ‖z 0‖ / ell ρ z := rfl
    simp_rw [e, mul_pow]
    rw [← Finset.mul_sum, carG, hq]
    field_simp
  unfold carE
  rw [Finset.sum_congr rfl fun j _ => key j, Fin.sum_univ_succ, h0,
    Finset.sum_congr rfl fun j _ => hs j, ← Finset.mul_sum, lsq_eq]
  ring

/-! ### Cut functions -/

/-- `|x|`. -/
def Fr (ρ r₀ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ := cutF ρ (rr r₀)

/-- `h = √(1 - q)`. -/
def Fh (ρ r₀ δ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ :=
  cutF ρ fun p => √(fl (1 / 2) (1 - qf r₀ δ p))

/-- `√|x|`. -/
def Fs (ρ r₀ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ := cutF ρ fun p => √(rr r₀ p)

/-- `√(2δ - |x|)`. -/
def Fs' (ρ r₀ δ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ :=
  cutF ρ fun p => √(fl (δ / 2) (2 * δ - rr r₀ p))

/-- `√(|x| q)`. -/
def Fq (ρ r₀ δ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ := cutF ρ fun p => √(rr r₀ p * qf r₀ δ p)

/-- `√(16δ² - |x| q)`. -/
def Fq' (ρ r₀ δ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ :=
  cutF ρ fun p => √(fl (δ ^ 2) (16 * δ ^ 2 - rr r₀ p * qf r₀ δ p))

/-- `Fr` is smooth and bounded. -/
theorem Fr_sb (G : Good ρ r₀ δ) : SmoothBdd (Fr ρ r₀ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 (rr_smooth G)

/-- `Fh` is smooth and bounded. -/
theorem Fh_sb (G : Good ρ r₀ δ) : SmoothBdd (Fh ρ r₀ δ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 (((fl_contDiff _).comp (contDiff_const.sub (qf_smooth G))).sqrt
    fun _ => (fl_pos (by norm_num) _).ne')

/-- `Fs` is smooth and bounded. -/
theorem Fs_sb (G : Good ρ r₀ δ) : SmoothBdd (Fs ρ r₀ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 ((rr_smooth G).sqrt fun p => (rr_pos G p).ne')

/-- `Fs'` is smooth and bounded. -/
theorem Fs'_sb (G : Good ρ r₀ δ) : SmoothBdd (Fs' ρ r₀ δ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 (((fl_contDiff _).comp (contDiff_const.sub (rr_smooth G))).sqrt
    fun _ => (fl_pos (by have := G.δ0; positivity) _).ne')

/-- `Fq` is smooth and bounded. -/
theorem Fq_sb (G : Good ρ r₀ δ) : SmoothBdd (Fq ρ r₀ δ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 (((rr_smooth G).mul (qf_smooth G)).sqrt
    fun p => (mul_pos (rr_pos G p) (qf_pos G p)).ne')

/-- `Fq'` is smooth and bounded. -/
theorem Fq'_sb (G : Good ρ r₀ δ) : SmoothBdd (Fq' ρ r₀ δ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 (((fl_contDiff _).comp
    (contDiff_const.sub ((rr_smooth G).mul (qf_smooth G)))).sqrt
    fun _ => (fl_pos (by have := G.δ0; positivity) _).ne')

/-- `Fr = |x|` in the region. -/
theorem Fr_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Fr ρ r₀ z = ‖z 0‖ := by
  rw [Fr, cutF_eq (h.le1 G), rr_eq G h]

/-- `Fh = √(1 - q)` in the region. -/
theorem Fh_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Fh ρ r₀ δ z = √(1 - qq ρ z) := by
  rw [Fh, cutF_eq (h.le1 G), qf_eq G h, fl_eq (by norm_num)]
  have := h.qlt G
  have := G.δ1
  linarith

/-- `Fs = √|x|` in the region. -/
theorem Fs_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Fs ρ r₀ z = √‖z 0‖ := by
  rw [Fs, cutF_eq (h.le1 G), rr_eq G h]

/-- `Fs' = √(2δ - |x|)` in the region. -/
theorem Fs'_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Fs' ρ r₀ δ z = √(2 * δ - ‖z 0‖) := by
  rw [Fs', cutF_eq (h.le1 G), rr_eq G h, fl_eq (by have := G.δ0; positivity)]
  have := h.r1
  linarith

/-- `Fq = √(|x| q)` in the region. -/
theorem Fq_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Fq ρ r₀ δ z = √(‖z 0‖ * qq ρ z) := by
  rw [Fq, cutF_eq (h.le1 G), rr_eq G h, qf_eq G h]

/-- `Fq' = √(16δ² - |x| q)` in the region. -/
theorem Fq'_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) :
    Fq' ρ r₀ δ z = √(16 * δ ^ 2 - ‖z 0‖ * qq ρ z) := by
  rw [Fq', cutF_eq (h.le1 G), rr_eq G h, qf_eq G h, fl_eq (by have := G.δ0; positivity)]
  have h1 := h.r1
  have h2 := h.qlt G
  have h3 := h.q0 G
  have h4 := norm_nonneg (z 0)
  have := G.δ0
  nlinarith [mul_le_mul h1.le h2.le h3.le (by positivity : (0 : ℝ) ≤ 3 * δ / 2)]

end Results.Wall.Carl
