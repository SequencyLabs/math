module

public import Kinetic.Consequences
public import Kinetic.Sanity.Existence
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

abbrev Poly (d : ℕ) := MvPolynomial (Fin (d + 1)) ℝ
noncomputable def om (x : Pos d) : ℝ := 2 / (1 + ‖x‖ ^ 2)
noncomputable def zeta (x : Pos d) : Fin (d + 1) → ℝ := Fin.cons (om x - 1) fun j => om x * x j
noncomputable def ev (p : Poly d) (x : Pos d) : ℝ := MvPolynomial.eval (zeta x) p
noncomputable def nu (d : ℕ) : ℝ := ((d : ℝ) - 2) / 2
noncomputable def br (p : Poly d) (x : Pos d) : ℝ := om x ^ nu d * ev p x
noncomputable def lap (p : Poly d) : Poly d := ∑ i, pderiv i (pderiv i p)
noncomputable def lam (d : ℕ) (r : ℝ) : ℝ := (r + nu d) * (r + nu d + 1)
noncomputable def mom (p : Poly d) : ℝ := ∫ x : Pos d, om x ^ d * ev p x
def Harm (k : ℕ) (p : Poly d) : Prop := p.IsHomogeneous k ∧ ∀ x : Pos d, ev (lap p) x = 0
/-- directional derivative -/
noncomputable def pd (f : Pos d → ℝ) (j : Fin d) (x : Pos d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

theorem om_pos (x : Pos d) : 0 < om x := by unfold om; positivity
theorem zeta_zero (x : Pos d) : zeta x 0 = om x - 1 := rfl
theorem zeta_succ (x : Pos d) (j : Fin d) : zeta x j.succ = om x * x j := by simp [zeta]

theorem sum_sq (x : Pos d) : ∑ j : Fin d, zeta x j.succ ^ 2 = 1 - zeta x 0 ^ 2 := by
  have h : ∑ j, x j ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  simp_rw [zeta_succ, mul_pow, ← Finset.mul_sum, h, zeta_zero]
  have h1 : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  unfold om; field_simp; ring

/-- the curve derivative of `zeta` in direction `e_j` -/
noncomputable def dz (x : Pos d) (j : Fin d) : Fin (d + 1) → ℝ :=
  Fin.cons (-(om x * zeta x j.succ)) fun i => (if i = j then om x else 0) - zeta x i.succ * zeta x j.succ

theorem contDiff_om : ContDiff ℝ ∞ (om : Pos d → ℝ) := by
  unfold om
  exact contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun x => by positivity

theorem pd_om (x : Pos d) (j : Fin d) : pd om j x = -(om x * zeta x j.succ) := by
  have h1 : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h0 : HasDerivAt (fun t : ℝ => 2 / (1 + t)) (-2 / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    have := (hasDerivAt_const (‖x‖ ^ 2) (2 : ℝ)).fun_div ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1) h1
    simpa using this
  have h := h0.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : fderiv ℝ (om : Pos d → ℝ) x = _ := h.fderiv
  rw [pd, h2, zeta_succ]
  simp [EuclideanSpace.inner_single_right, om]
  field_simp

theorem hasFDerivAt_om (x : Pos d) : HasFDerivAt (om : Pos d → ℝ) (fderiv ℝ om x) x :=
  (contDiff_om.differentiable (by simp) x).hasFDerivAt

theorem contDiff_zeta (i : Fin (d + 1)) : ContDiff ℝ ∞ (fun x : Pos d => zeta x i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [zeta] using contDiff_om.sub contDiff_const
  · simp only [zeta_succ]
    exact contDiff_om.mul (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).contDiff

theorem pd_zeta (x : Pos d) (j : Fin d) (i : Fin (d + 1)) : pd (fun x => zeta x i) j x = dz x j i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · have : (fun x : Pos d => zeta x 0) = fun x => om x - 1 := rfl
    rw [pd, this, fderiv_sub_const]
    exact pd_om x j
  · have h1 : HasFDerivAt (fun x : Pos d => x i) (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).hasFDerivAt
    have h2 := (hasFDerivAt_om x).fun_mul h1
    have h3 : (fun x : Pos d => zeta x i.succ) = fun x => om x * x i := by ext x; rw [zeta_succ]
    rw [pd, h3, h2.fderiv]
    have h4 := pd_om x j
    rw [pd] at h4
    simp only [add_apply, smul_apply, h4, smul_eq_mul]
    simp [dz, zeta_succ]
    ring

theorem contDiff_ev (p : Poly d) : ContDiff ℝ ∞ (ev p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_zeta i)

theorem pd_ev (p : Poly d) (x : Pos d) (j : Fin d) :
    pd (ev p) j x = ∑ i, ev (pderiv i p) x * dz x j i := by
  have hd (p : Poly d) : DifferentiableAt ℝ (ev p) x := (contDiff_ev p).differentiable (by simp) x
  induction p using MvPolynomial.induction_on with
  | C a => 
    have : ev (C a : Poly d) = fun _ => a := by ext; simp [ev]
    simp [pd, this, ev]
  | add p q hp hq =>
    have : ev (p + q) = fun x => ev p x + ev q x := by ext; simp [ev]
    simp only [pd] at hp hq ⊢
    rw [this, fderiv_fun_add (hd p) (hd q)]
    simp only [add_apply, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [ev, add_mul]
  | mul_X p i hp =>
    have h1 : ev (p * X i) = fun x => ev p x * zeta x i := by ext; simp [ev]
    have h2 := pd_zeta x j i
    simp only [pd] at hp h2 ⊢
    rw [h1, fderiv_fun_mul (hd p) ((contDiff_zeta i).differentiable (by simp) x)]
    simp only [add_apply, smul_apply, hp, h2, smul_eq_mul]
    have h3 (k : Fin (d + 1)) : ev (pderiv k (p * X i)) x * dz x j k =
        ev p x * (if k = i then dz x j k else 0) + zeta x i * (ev (pderiv k p) x * dz x j k) := by
      rw [pderiv_mul]
      by_cases hk : k = i
      · subst hk; simp only [ev, map_add, map_mul, eval_X, pderiv_X_self, map_one, ite_true]; ring
      · rw [pderiv_X_of_ne (Ne.symm hk)]
        simp only [ev, map_add, map_mul, eval_X, map_zero, ite_eq_right hk]; ring
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp

/-- Euler degree -/
def Euler (r : ℝ) (p : Poly d) : Prop := ∑ i, X i * pderiv i p = C r * p

theorem Euler.pderiv {r : ℝ} {p : Poly d} (h : Euler r p) (j : Fin (d + 1)) : Euler (r - 1) (pderiv j p) := by
  have h1 := congrArg (MvPolynomial.pderiv j) h
  simp only [map_sum, pderiv_mul, pderiv_X, pderiv_C, Finset.sum_add_distrib] at h1
  have h2 : ∑ i, (Pi.single j (1 : Poly d) : Fin (d + 1) → Poly d) i * MvPolynomial.pderiv i p = MvPolynomial.pderiv j p := by
    simp [Pi.single_apply]
  unfold Euler
  simp_rw [pderiv_comm _ j]
  rw [h2] at h1
  simp only [zero_mul, zero_add] at h1
  rw [map_sub, sub_mul, map_one, one_mul, ← h1]
  ring

theorem euler_of_homogeneous {k : ℕ} {p : Poly d} (h : p.IsHomogeneous k) : Euler (k : ℝ) p := by
  unfold Euler; rw [h.sum_X_mul_pderiv]; simp

theorem Euler.ev {r : ℝ} {p : Poly d} (h : Euler r p) (x : Pos d) :
    ∑ j : Fin d, zeta x j.succ * ev (MvPolynomial.pderiv j.succ p) x =
      r * ev p x - zeta x 0 * ev (MvPolynomial.pderiv 0 p) x := by
  have h1 := congrArg (MvPolynomial.eval (zeta x)) h
  simp only [map_mul, eval_C, Fin.sum_univ_succ, map_add, map_sum, eval_X] at h1
  simp only [Sphere.ev]
  linarith

/-- F3 -/
theorem pd_br {r : ℝ} {p : Poly d} (h : Euler r p) (x : Pos d) (j : Fin d) :
    pd (br p) j x = om x * br (pderiv j.succ p) x - zeta x j.succ * br (pderiv 0 p) x
      - (r + nu d) * (zeta x j.succ * br p x) := by
  have h1 : HasFDerivAt (fun x : Pos d => om x ^ nu d) _ x :=
    (hasFDerivAt_om x).rpow_const (.inl (om_pos x).ne')
  have h2 := h1.fun_mul ((contDiff_ev p).differentiable (by simp) x).hasFDerivAt
  have h3 : br p = fun x => om x ^ nu d * ev p x := rfl
  have h4 := pd_om x j
  have h5 := pd_ev p x j
  have h6 := h.ev x
  rw [pd] at h4 h5 ⊢
  rw [h3, h2.fderiv]
  simp only [add_apply, smul_apply, h4, h5, smul_eq_mul]
  have h7 : ∑ i, ev (pderiv i p) x * dz x j i = om x * ev (pderiv j.succ p) x - r * zeta x j.succ * ev p x - zeta x j.succ * ev (pderiv 0 p) x := by
    rw [Fin.sum_univ_succ]
    simp only [dz, Fin.cons_zero, Fin.cons_succ, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i : Fin d, ev (pderiv i.succ p) x * (zeta x i.succ * zeta x j.succ) = zeta x j.succ * ∑ i : Fin d, zeta x i.succ * ev (pderiv i.succ p) x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h6]
    have h8 : om x = zeta x 0 + 1 := by rw [zeta_zero]; ring
    simp
    rw [h8]; ring
  rw [h7]
  have h8 : om x ^ (nu d - 1) * om x = om x ^ nu d := by
    rw [← Real.rpow_add_one (om_pos x).ne']; congr 1; ring
  simp only [br]
  linear_combination (-(ev p x * nu d * zeta x j.succ)) * h8

theorem contDiff_br (p : Poly d) : ContDiff ℝ ∞ (br p) :=
  (contDiff_om.rpow_const_of_ne fun x => (om_pos x).ne').mul (contDiff_ev p)

theorem pd_mul {f g : Pos d → ℝ} {x : Pos d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    pd (fun x => f x * g x) j x = f x * pd g j x + g x * pd f j x := by
  rw [pd, fderiv_fun_mul hf hg]
  simp [pd]

theorem br_add (p q : Poly d) (x : Pos d) : br (p + q) x = br p x + br q x := by simp [br, ev, mul_add]
theorem br_sum {ι : Type*} (s : Finset ι) (p : ι → Poly d) (x : Pos d) : br (∑ i ∈ s, p i) x = ∑ i ∈ s, br (p i) x := by
  simp [br, ev, Finset.mul_sum]

theorem Euler.br {r : ℝ} {p : Poly d} (h : Euler r p) (x : Pos d) :
    ∑ j : Fin d, zeta x j.succ * br (MvPolynomial.pderiv j.succ p) x =
      r * br p x - zeta x 0 * br (MvPolynomial.pderiv 0 p) x := by
  have := congrArg (om x ^ nu d * ·) (h.ev x)
  simp only [Finset.mul_sum] at this
  simp only [Sphere.br]
  calc _ = _ := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := this
    _ = _ := by ring

/-- F4 -/
theorem laplace_br {r : ℝ} {p : Poly d} (h : Euler r p) (x : Pos d) :
    ∑ j, pd (pd (br p) j) j x = om x ^ 2 * (br (lap p) x - lam d r * br p x) := by
  have D (q : Poly d) : DifferentiableAt ℝ (br q) x := (contDiff_br q).differentiable (by simp) x
  have Z (i : Fin (d + 1)) : DifferentiableAt ℝ (fun x : Pos d => zeta x i) x :=
    (contDiff_zeta i).differentiable (by simp) x
  have O : DifferentiableAt ℝ (om : Pos d → ℝ) x := contDiff_om.differentiable (by simp) x
  have h1 (j : Fin d) : pd (br p) j = fun x => om x * br (pderiv j.succ p) x - zeta x j.succ * br (pderiv 0 p) x
      - (r + nu d) * (zeta x j.succ * br p x) := funext fun x => pd_br h x j
  have h2 (j : Fin d) : pd (pd (br p) j) j x =
      pd (fun x => om x * br (pderiv j.succ p) x) j x - pd (fun x => zeta x j.succ * br (pderiv 0 p) x) j x
        - (r + nu d) * pd (fun x => zeta x j.succ * br p x) j x := by
    rw [h1, pd, fderiv_fun_sub ((O.fun_mul (D _)).fun_sub ((Z _).fun_mul (D _))) (((Z _).fun_mul (D _)).const_mul _),
      fderiv_fun_sub (O.fun_mul (D _)) ((Z _).fun_mul (D _)), fderiv_const_mul ((Z _).fun_mul (D _))]
    simp [pd]
  have hz (j : Fin d) : pd (fun x => zeta x j.succ) j x = om x - zeta x j.succ ^ 2 := by
    rw [pd_zeta]; simp [dz]; ring
  simp only [h2, pd_mul O (D _), pd_mul (Z _) (D _), pd_om, hz, pd_br (h.pderiv _), pd_br h]
  have e1 := h.br x
  have e2 := (h.pderiv 0).br x
  have e3 := sum_sq x
  have e4 : br (lap p) x = br (pderiv 0 (pderiv 0 p)) x + ∑ j : Fin d, br (pderiv j.succ (pderiv j.succ p)) x := by
    rw [lap, br_sum, Fin.sum_univ_succ]
  have e5 (j : Fin d) : br (pderiv 0 (pderiv j.succ p)) x = br (pderiv j.succ (pderiv 0 p)) x := by
    rw [pderiv_comm]
  simp only [e5]
  rw [e4]
  have hd : (d : ℝ) = 2 * nu d + 2 := by unfold nu; ring
  have ho : om x = zeta x 0 + 1 := by rw [zeta_zero]; ring
  set A := ∑ j : Fin d, br (pderiv j.succ (pderiv j.succ p)) x with hA
  set a := br (pderiv 0 (pderiv 0 p)) x
  set b := br (pderiv 0 p) x
  set c := br p x
  set z := zeta x 0
  have key : ∀ j : Fin d, om x * (om x * br (pderiv j.succ (pderiv j.succ p)) x - zeta x j.succ * br (pderiv j.succ (pderiv 0 p)) x
          - (r - 1 + nu d) * (zeta x j.succ * br (pderiv j.succ p) x)) + br (pderiv j.succ p) x * -(om x * zeta x j.succ)
      - (zeta x j.succ * (om x * br (pderiv j.succ (pderiv 0 p)) x - zeta x j.succ * a - (r - 1 + nu d) * (zeta x j.succ * b))
          + b * (om x - zeta x j.succ ^ 2))
      - (r + nu d) * (zeta x j.succ * (om x * br (pderiv j.succ p) x - zeta x j.succ * b - (r + nu d) * (zeta x j.succ * c)) + c * (om x - zeta x j.succ ^ 2))
      = om x ^ 2 * br (pderiv j.succ (pderiv j.succ p)) x - 2 * om x * (zeta x j.succ * br (pderiv j.succ (pderiv 0 p)) x)
        - 2 * (r + nu d) * om x * (zeta x j.succ * br (pderiv j.succ p) x) 
        + zeta x j.succ ^ 2 * (a + 2 * (r + nu d) * b + (r + nu d) * (r + nu d + 1) * c) - om x * (b + (r + nu d) * c) := by
    intro j; ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1, e2, e3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hd, ho, lam, ← hA]
  ring

/-- weight `W = (1+ζ₀)²` -/
noncomputable def ww (d : ℕ) : Poly d := (1 + X 0) ^ 2

theorem lam_sub (d : ℕ) (r s : ℝ) : lam d r - lam d s = (r - s) * (r + s + d - 1) := by unfold lam nu; ring

end NextOrder.Sphere
