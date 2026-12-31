import Results.Wall.PairLower.Cut
import Results.Wall.Carleman.Pd

/-! First and second partial derivatives of the cut-off of package A45. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PL

variable {n m : ℕ} {ρ s Q B : ℝ} {φ₁ φ₂ : ℝ → ℝ} {z : Pos (n + 2)}

/-- Chain rule for `pd` with a function of one variable. -/
theorem pd_comp1 {g : ℝ → ℝ} {F : Pos m → ℝ} {z : Pos m} {j : Fin m} {a : Fin 3}
    (hg : DifferentiableAt ℝ g (F z)) (hF : DifferentiableAt ℝ F z) :
    pd (fun y => g (F y)) j a z = deriv g (F z) * pd F j a z := by
  have h := hg.hasDerivAt.comp_hasFDerivAt z hF.hasFDerivAt
  rw [Wts.pd_of (F := fun y => g (F y)) h]
  simp only [smul_apply, smul_eq_mul]
  rfl

/-- `|x|`. -/
def rad (z : Pos (n + 2)) : ℝ := ‖z 0‖

/-- `q = |x| · ℓ⁻¹`. -/
def qr (ρ : ℝ) (z : Pos (n + 2)) : ℝ := rad z * (ell ρ z)⁻¹

/-- `|x|` is differentiable away from `0`. -/
theorem diff_rad (h : z 0 ≠ 0) : DifferentiableAt ℝ (rad : Pos (n + 2) → ℝ) z := by
  have b : DifferentiableAt ℝ (fun y : Pos (n + 2) => y 0) z :=
    (Carl.p0 n).differentiableAt
  exact b.norm ℝ h

/-- Partial derivatives of `|x|`. -/
theorem pd_rad (h : z 0 ≠ 0) (j : Fin (n + 2)) (a : Fin 3) :
    pd (rad : Pos (n + 2) → ℝ) j a z = if j = 0 then z 0 a / rad z else 0 := by
  have e : (rad : Pos (n + 2) → ℝ) = fun y => Real.sqrt (‖y 0‖ ^ 2) := by
    funext y
    rw [Real.sqrt_sq (norm_nonneg _)]
    rfl
  have h0 : (0 : ℝ) < ‖z 0‖ := norm_pos_iff.2 h
  rw [e, Carl.pd_sqrt (Carl.differentiableAt_normSq z) (by positivity), Carl.pd_normSq]
  simp only [Real.sqrt_sq (norm_nonneg _)]
  split_ifs
  · field_simp
  · simp

/-- What holds at a point of the neighbourhood. -/
structure At (ρ s Q : ℝ) {n : ℕ} (z : Pos (n + 2)) : Prop where
  x0 : z 0 ≠ 0
  r0 : 0 < rad z
  l0 : 0 < ell ρ z

/-- The facts at a point of `Uset`. -/
theorem At.of_U (H : CutHyp φ₁ φ₂ B ρ s Q) (h : z ∈ Uset ρ s Q n) : At ρ s Q z := by
  have hs := H.s0
  have h1 : (0 : ℝ) < ‖z 0‖ := lt_trans (by positivity) h.1
  exact ⟨norm_pos_iff.1 h1, h1, lt_trans H.c0 h.2⟩

/-- `ℓ` is differentiable. -/
theorem diff_ell (ρ0 : 0 < ρ) (z : Pos (n + 2)) : DifferentiableAt ℝ (ell ρ) z :=
  Wts.ell_diff ρ0 z

/-- `q` is differentiable in the region. -/
theorem diff_qr (ρ0 : 0 < ρ) (A : At ρ s Q z) : DifferentiableAt ℝ (qr ρ : Pos (n + 2) → ℝ) z :=
  (diff_rad A.x0).mul ((diff_ell ρ0 z).inv A.l0.ne')

/-- Partial derivatives of `q` in `x`. -/
theorem pd_qr_zero (ρ0 : 0 < ρ) (A : At ρ s Q z) (a : Fin 3) :
    pd (qr ρ : Pos (n + 2) → ℝ) 0 a z = z 0 a / rad z * (ell ρ z)⁻¹ := by
  have d1 := diff_rad A.x0
  have d2 : DifferentiableAt ℝ (fun y => (ell ρ y)⁻¹) z := (diff_ell ρ0 z).inv A.l0.ne'
  change pd (fun y => rad y * (ell ρ y)⁻¹) 0 a z = _
  rw [Wts.pd_mul d1 d2, Wts.pd_inv (diff_ell ρ0 z) A.l0.ne', pd_rad A.x0,
    Wts.pd_ell_zero ρ0]
  simp

/-- Partial derivatives of `q` in `(c, y)`. -/
theorem pd_qr_succ (ρ0 : 0 < ρ) (A : At ρ s Q z) (k : Fin (n + 1)) (a : Fin 3) :
    pd (qr ρ : Pos (n + 2) → ℝ) k.succ a z
      = -(rad z * (ell ρ z)⁻¹ ^ 2) * pd (ell ρ) k.succ a z := by
  have d1 := diff_rad A.x0
  have d2 : DifferentiableAt ℝ (fun y => (ell ρ y)⁻¹) z := (diff_ell ρ0 z).inv A.l0.ne'
  change pd (fun y => rad y * (ell ρ y)⁻¹) k.succ a z = _
  rw [Wts.pd_mul d1 d2, Wts.pd_inv (diff_ell ρ0 z) A.l0.ne', pd_rad A.x0,
    ite_eq_right (Fin.succ_ne_zero k)]
  ring

/-- `h₁`: the radial derivative of the cut-off. -/
def h1 (φ₁ φ₂ : ℝ → ℝ) (ρ s : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  deriv φ₁ (rad z / s) / s * φ₂ (qr ρ z)
    + φ₁ (rad z / s) * deriv φ₂ (qr ρ z) * (ell ρ z)⁻¹

/-- `h₂`: the factor of `∂ℓ`. -/
def h2 (φ₁ φ₂ : ℝ → ℝ) (ρ s : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  -(φ₁ (rad z / s) * deriv φ₂ (qr ρ z) * qr ρ z * (ell ρ z)⁻¹)

/-- The radial derivative of `h₁`. -/
def dh1 (φ₁ φ₂ : ℝ → ℝ) (ρ s : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  deriv (deriv φ₁) (rad z / s) / s ^ 2 * φ₂ (qr ρ z)
    + 2 * (deriv φ₁ (rad z / s) / s) * (deriv φ₂ (qr ρ z) * (ell ρ z)⁻¹)
    + φ₁ (rad z / s) * deriv (deriv φ₂) (qr ρ z) * (ell ρ z)⁻¹ ^ 2

/-- The factor of `(∂ℓ)²`. -/
def a2 (φ₁ φ₂ : ℝ → ℝ) (ρ s : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  φ₁ (rad z / s) * (deriv (deriv φ₂) (qr ρ z) * qr ρ z ^ 2
    + 2 * deriv φ₂ (qr ρ z) * qr ρ z) * (ell ρ z)⁻¹ ^ 2

/-- The cut-off without the floor. -/
def cutF0 (φ₁ φ₂ : ℝ → ℝ) (ρ s : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  φ₁ (rad z / s) * φ₂ (qr ρ z)

/-- On `Uset` the floor does nothing. -/
theorem cut_eq_U (H : CutHyp φ₁ φ₂ B ρ s Q) (h : z ∈ Uset ρ s Q n) :
    cutC φ₁ φ₂ ρ s Q z = cutF0 φ₁ φ₂ ρ s z := by
  rw [cutC, cutF0, Carl.fl_eq H.c0 h.2.le, qr, ← div_eq_mul_inv]
  rfl

/-- Near a point of `Uset` the floor does nothing. -/
theorem cut_ev_U (H : CutHyp φ₁ φ₂ B ρ s Q) (h : z ∈ Uset ρ s Q n) :
    (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) =ᶠ[𝓝 z] cutF0 φ₁ φ₂ ρ s := by
  filter_upwards [(isOpen_U H).mem_nhds h] with y hy
  exact cut_eq_U H hy

section
variable (ρ0 : 0 < ρ) (A : At ρ s Q z) (st1 : ContDiff ℝ ∞ φ₁) (st2 : ContDiff ℝ ∞ φ₂)
include ρ0 A st1 st2

omit ρ0 st1 st2 in
/-- The factor in `|x|/s` and its derivative. -/
theorem f1_facts {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    DifferentiableAt ℝ (fun y : Pos (n + 2) => g (rad y / s)) z ∧
      (∀ a, pd (fun y : Pos (n + 2) => g (rad y / s)) 0 a z
        = deriv g (rad z / s) / s * (z 0 a / rad z)) ∧
      ∀ (k : Fin (n + 1)) a, pd (fun y : Pos (n + 2) => g (rad y / s)) k.succ a z = 0 := by
  have dr := diff_rad A.x0
  have dq : DifferentiableAt ℝ (fun y : Pos (n + 2) => rad y * s⁻¹) z := dr.mul_const _
  have dg : DifferentiableAt ℝ g (rad z * s⁻¹) := (hg.differentiable (by simp)) _
  have e : (fun y : Pos (n + 2) => g (rad y / s)) = fun y => g (rad y * s⁻¹) := by
    funext y; rw [div_eq_mul_inv]
  have key : ∀ (j : Fin (n + 2)) a, pd (fun y : Pos (n + 2) => g (rad y / s)) j a z
      = deriv g (rad z / s) / s * pd rad j a z := by
    intro j a
    rw [e, pd_comp1 dg dq]
    have : pd (fun y : Pos (n + 2) => rad y * s⁻¹) j a z = s⁻¹ * pd rad j a z := by
      have e2 : (fun y : Pos (n + 2) => rad y * s⁻¹) = fun y => s⁻¹ * rad y := by
        funext y; ring
      rw [e2, Wts.pd_const_mul _ dr]
    rw [this, ← div_eq_mul_inv]; ring
  refine ⟨?_, fun a => ?_, fun k a => ?_⟩
  · rw [e]; exact dg.comp z dq
  · rw [key, pd_rad A.x0, ite_eq_left rfl]
  · rw [key, pd_rad A.x0, ite_eq_right (Fin.succ_ne_zero k), mul_zero]

omit st1 st2 in
/-- The factor in `q` and its derivative. -/
theorem f2_facts {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    DifferentiableAt ℝ (fun y : Pos (n + 2) => g (qr ρ y)) z ∧
      (∀ a, pd (fun y : Pos (n + 2) => g (qr ρ y)) 0 a z
        = deriv g (qr ρ z) * (z 0 a / rad z * (ell ρ z)⁻¹)) ∧
      ∀ (k : Fin (n + 1)) a, pd (fun y : Pos (n + 2) => g (qr ρ y)) k.succ a z
        = deriv g (qr ρ z) * (-(rad z * (ell ρ z)⁻¹ ^ 2) * pd (ell ρ) k.succ a z) := by
  have dq := diff_qr ρ0 A
  have dg : DifferentiableAt ℝ g (qr ρ z) := (hg.differentiable (by simp)) _
  refine ⟨dg.comp z dq, fun a => ?_, fun k a => ?_⟩
  · rw [pd_comp1 dg dq, pd_qr_zero ρ0 A]
  · rw [pd_comp1 dg dq, pd_qr_succ ρ0 A]

/-- `∂ₓ` of the cut-off. -/
theorem pd_F0_zero (a : Fin 3) :
    pd (cutF0 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) 0 a z = z 0 a / rad z * h1 φ₁ φ₂ ρ s z := by
  obtain ⟨d1, p1, -⟩ := f1_facts A st1
  obtain ⟨d2, p2, -⟩ := f2_facts ρ0 A st2
  unfold cutF0
  rw [Wts.pd_mul d1 d2, p1, p2]
  unfold h1
  ring

/-- `∂_{c,y}` of the cut-off. -/
theorem pd_F0_succ (k : Fin (n + 1)) (a : Fin 3) :
    pd (cutF0 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) k.succ a z
      = h2 φ₁ φ₂ ρ s z * pd (ell ρ) k.succ a z := by
  obtain ⟨d1, -, p1⟩ := f1_facts A st1
  obtain ⟨d2, -, p2⟩ := f2_facts ρ0 A st2
  unfold cutF0
  rw [Wts.pd_mul d1 d2, p1, p2]
  unfold h2 qr
  ring

/-- `∂ₓ h₁`, and `h₁` is differentiable. -/
theorem pd_h1 (a : Fin 3) : DifferentiableAt ℝ (h1 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) z ∧
    pd (h1 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) 0 a z = z 0 a / rad z * dh1 φ₁ φ₂ ρ s z := by
  have s1 : ContDiff ℝ ∞ (deriv φ₁) := (contDiff_infty_iff_deriv.1 st1).2
  have s2 : ContDiff ℝ ∞ (deriv φ₂) := (contDiff_infty_iff_deriv.1 st2).2
  obtain ⟨d1, p1, -⟩ := f1_facts A st1
  obtain ⟨d1', p1', -⟩ := f1_facts A s1
  obtain ⟨d2, p2, -⟩ := f2_facts ρ0 A st2
  obtain ⟨d2', p2', -⟩ := f2_facts ρ0 A s2
  have dl : DifferentiableAt ℝ (fun y => (ell ρ y)⁻¹) z := (diff_ell ρ0 z).inv A.l0.ne'
  have pl : pd (fun y : Pos (n + 2) => (ell ρ y)⁻¹) 0 a z = 0 := by
    rw [Wts.pd_inv (diff_ell ρ0 z) A.l0.ne', Wts.pd_ell_zero ρ0]; simp
  have e : (h1 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) = fun y =>
      s⁻¹ * (deriv φ₁ (rad y / s) * φ₂ (qr ρ y))
        + φ₁ (rad y / s) * deriv φ₂ (qr ρ y) * (ell ρ y)⁻¹ := by
    funext y; unfold h1; ring
  have dA : DifferentiableAt ℝ
      (fun y : Pos (n + 2) => deriv φ₁ (rad y / s) * φ₂ (qr ρ y)) z := d1'.mul d2
  have dB : DifferentiableAt ℝ
      (fun y : Pos (n + 2) => φ₁ (rad y / s) * deriv φ₂ (qr ρ y)) z := d1.mul d2'
  have dA' : DifferentiableAt ℝ
      (fun y : Pos (n + 2) => s⁻¹ * (deriv φ₁ (rad y / s) * φ₂ (qr ρ y))) z := dA.const_mul _
  have dB' : DifferentiableAt ℝ
      (fun y : Pos (n + 2) => φ₁ (rad y / s) * deriv φ₂ (qr ρ y) * (ell ρ y)⁻¹) z := dB.mul dl
  rw [e]
  refine ⟨dA'.add dB', ?_⟩
  rw [Wts.pd_add dA' dB', Wts.pd_const_mul _ dA, Wts.pd_mul d1' d2, Wts.pd_mul dB dl,
    Wts.pd_mul d1 d2', p1, p1', p2, p2', pl]
  unfold dh1
  ring

/-- `∂_{c,y} h₂`, and `h₂` is differentiable. -/
theorem pd_h2 (k : Fin (n + 1)) (a : Fin 3) :
    DifferentiableAt ℝ (h2 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) z ∧
    pd (h2 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) k.succ a z
      = a2 φ₁ φ₂ ρ s z * pd (ell ρ) k.succ a z := by
  have s2 : ContDiff ℝ ∞ (deriv φ₂) := (contDiff_infty_iff_deriv.1 st2).2
  obtain ⟨d1, -, p1⟩ := f1_facts A st1
  obtain ⟨d2', -, p2'⟩ := f2_facts ρ0 A s2
  have dq := diff_qr ρ0 A
  have dl : DifferentiableAt ℝ (fun y => (ell ρ y)⁻¹) z := (diff_ell ρ0 z).inv A.l0.ne'
  have e : (h2 φ₁ φ₂ ρ s : Pos (n + 2) → ℝ) = fun y =>
      -(φ₁ (rad y / s) * deriv φ₂ (qr ρ y) * qr ρ y * (ell ρ y)⁻¹) := rfl
  have dB : DifferentiableAt ℝ
      (fun y : Pos (n + 2) => φ₁ (rad y / s) * deriv φ₂ (qr ρ y)) z := d1.mul d2'
  have dC : DifferentiableAt ℝ
      (fun y : Pos (n + 2) => φ₁ (rad y / s) * deriv φ₂ (qr ρ y) * qr ρ y) z := dB.mul dq
  have dD : DifferentiableAt ℝ (fun y : Pos (n + 2) =>
      φ₁ (rad y / s) * deriv φ₂ (qr ρ y) * qr ρ y * (ell ρ y)⁻¹) z := dC.mul dl
  rw [e]
  refine ⟨dD.neg, ?_⟩
  rw [Wts.pd_neg, Wts.pd_mul dC dl, Wts.pd_mul dB dq, Wts.pd_mul d1 d2', p1, p2',
    pd_qr_succ ρ0 A, Wts.pd_inv (diff_ell ρ0 z) A.l0.ne']
  unfold a2 qr
  ring

end

section
variable (H : CutHyp φ₁ φ₂ B ρ s Q) (h : z ∈ Uset ρ s Q n)
include H h

/-- `∂ₓ` of the cut-off on `Uset`. -/
theorem pd_cut_zero (a : Fin 3) :
    pd (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) 0 a z = z 0 a / rad z * h1 φ₁ φ₂ ρ s z := by
  rw [Wts.pd_congr (cut_ev_U H h), pd_F0_zero H.ρ0 (At.of_U H h) H.st1.smooth H.st2.smooth]

/-- `∂_{c,y}` of the cut-off on `Uset`. -/
theorem pd_cut_succ (k : Fin (n + 1)) (a : Fin 3) :
    pd (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) k.succ a z
      = h2 φ₁ φ₂ ρ s z * pd (ell ρ) k.succ a z := by
  rw [Wts.pd_congr (cut_ev_U H h),
    pd_F0_succ H.ρ0 (At.of_U H h) H.st1.smooth H.st2.smooth]

/-- The second derivative in `x`. -/
theorem pd2_cut_zero (a : Fin 3) :
    pd (pd (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) 0 a) 0 a z
      = (1 / rad z - (z 0 a) ^ 2 / rad z ^ 3) * h1 φ₁ φ₂ ρ s z
        + (z 0 a / rad z) ^ 2 * dh1 φ₁ φ₂ ρ s z := by
  have A := At.of_U H h
  have e : (pd (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) 0 a) =ᶠ[𝓝 z]
      fun y => y 0 a * (rad y)⁻¹ * h1 φ₁ φ₂ ρ s y := by
    filter_upwards [(isOpen_U H).mem_nhds h] with y hy
    rw [pd_cut_zero H hy, div_eq_mul_inv]
  have dc : DifferentiableAt ℝ (fun y : Pos (n + 2) => y 0 a) z := Carl.differentiableAt_coord z a
  have dr := diff_rad A.x0
  have di : DifferentiableAt ℝ (fun y : Pos (n + 2) => (rad y)⁻¹) z := dr.inv A.r0.ne'
  obtain ⟨dh, ph⟩ := pd_h1 H.ρ0 A H.st1.smooth H.st2.smooth a
  have dci : DifferentiableAt ℝ (fun y : Pos (n + 2) => y 0 a * (rad y)⁻¹) z := dc.mul di
  rw [Wts.pd_congr e, Wts.pd_mul dci dh, Wts.pd_mul dc di, Wts.pd_inv dr A.r0.ne',
    pd_rad A.x0, ite_eq_left rfl, ph, Carl.pd_coord, ite_eq_left rfl]
  have := A.r0.ne'
  field_simp
  ring

/-- The second derivative in `(c, y)`. -/
theorem pd2_cut_succ (k : Fin (n + 1)) (a : Fin 3) :
    pd (pd (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) k.succ a) k.succ a z
      = a2 φ₁ φ₂ ρ s z * pd (ell ρ) k.succ a z ^ 2
        + h2 φ₁ φ₂ ρ s z * pd (pd (ell ρ) k.succ a) k.succ a z := by
  have A := At.of_U H h
  have e : (pd (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) k.succ a) =ᶠ[𝓝 z]
      fun y => h2 φ₁ φ₂ ρ s y * pd (ell ρ) k.succ a y := by
    filter_upwards [(isOpen_U H).mem_nhds h] with y hy
    rw [pd_cut_succ H hy]
  obtain ⟨dh, ph⟩ := pd_h2 H.ρ0 A H.st1.smooth H.st2.smooth k a
  have dl : DifferentiableAt ℝ (pd (ell ρ) k.succ a : Pos (n + 2) → ℝ) z :=
    Wts.diffAt isOpen_univ
      (Wts.pd_smoothOn isOpen_univ (Wts.ell_cd H.ρ0).contDiffOn k.succ a) (Set.mem_univ z)
  rw [Wts.pd_congr e, Wts.pd_mul dh dl, ph]
  ring

end

end Results.Wall.PL
