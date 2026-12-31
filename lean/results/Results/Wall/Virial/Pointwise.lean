import Results.Wall.Virial.Basic

/-! Package A42, helpers: the pointwise identity behind `virial_kin`, for real smooth functions. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Vir

/-- The algebra: `L - R` is a divergence. -/
theorem algebraic {ι : Type*} [Fintype ι] (G P X Dd DDd : ι → ℝ) (Gd Q Xd : ι → ι → ℝ) (p : ℝ)
    (hQ : ∀ i l, Q i l = Q l i) :
    (-2 * ∑ i, (Gd i i * P i + G i * Q i i))
          * (2 * (∑ l, X l * P l) + (∑ l, Xd l l) * p)
      - (4 * (∑ i, ∑ l, G i * Xd i l * (P i * P l))
          - 2 * (∑ i, (∑ l, X l * Gd i l) * P i ^ 2)
          - (∑ i, (Gd i i * Dd i + G i * DDd i)) * p ^ 2)
      = ∑ i, (-2 * ((Gd i i * P i + G i * Q i i) * (2 * (∑ l, X l * P l) + (∑ l, Xd l l) * p)
            + G i * P i * (2 * (∑ l, (Xd i l * P l + X l * Q i l)) + Dd i * p
              + (∑ l, Xd l l) * P i))
          + ((Gd i i * Dd i + G i * DDd i) * p ^ 2 + G i * Dd i * (2 * p * P i))
          + 2 * (Xd i i * (∑ k, G k * P k ^ 2)
            + X i * ∑ k, (Gd k i * P k ^ 2 + G k * (2 * P k * Q i k)))) := by
  set V := 2 * (∑ l, X l * P l) + (∑ l, Xd l l) * p with hV
  set D := ∑ l, Xd l l with hD
  have per : ∀ i, (-2 * ((Gd i i * P i + G i * Q i i) * V
            + G i * P i * (2 * (∑ l, (Xd i l * P l + X l * Q i l)) + Dd i * p + D * P i))
          + ((Gd i i * Dd i + G i * DDd i) * p ^ 2 + G i * Dd i * (2 * p * P i))
          + 2 * (Xd i i * (∑ k, G k * P k ^ 2)
            + X i * ∑ k, (Gd k i * P k ^ 2 + G k * (2 * P k * Q i k))))
      = (-2 * (Gd i i * P i + G i * Q i i)) * V
        - 4 * (∑ l, G i * Xd i l * (P i * P l))
        - 4 * (∑ l, G i * P i * X l * Q i l)
        + (Gd i i * Dd i + G i * DDd i) * p ^ 2
        - (2 * D) * (G i * P i ^ 2)
        + Xd i i * (2 * ∑ k, G k * P k ^ 2)
        + 2 * (∑ k, X i * Gd k i * P k ^ 2)
        + 4 * (∑ k, G k * P k * X i * Q i k) := by
    intro i
    have e1 : ∑ l, (Xd i l * P l + X l * Q i l) = (∑ l, Xd i l * P l) + ∑ l, X l * Q i l :=
      Finset.sum_add_distrib
    have e2 : ∑ l, G i * Xd i l * (P i * P l) = G i * P i * ∑ l, Xd i l * P l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e3 : ∑ l, G i * P i * X l * Q i l = G i * P i * ∑ l, X l * Q i l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e4 : ∑ k, (Gd k i * P k ^ 2 + G k * (2 * P k * Q i k))
        = (∑ k, Gd k i * P k ^ 2) + 2 * ∑ k, G k * P k * Q i k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e5 : ∑ k, X i * Gd k i * P k ^ 2 = X i * ∑ k, Gd k i * P k ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e6 : ∑ k, G k * P k * X i * Q i k = X i * ∑ k, G k * P k * Q i k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, e3, e4, e5, e6]
    ring
  have sw1 : ∑ i, ∑ k, G k * P k * X i * Q i k = ∑ i, ∑ l, G i * P i * X l * Q i l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hQ l i]
  have sw2 : ∑ i, ∑ k, X i * Gd k i * P k ^ 2 = ∑ i, (∑ l, X l * Gd i l) * P i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  rw [Finset.sum_congr rfl fun i _ => per i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← hD]
  linear_combination -4 * sw1 - 2 * sw2

/-! ### Calculus of directional derivatives -/

variable {m : ℕ}

/-- A directional derivative of a smooth function is smooth. -/
theorem contDiff_dv {f : Pos m → ℝ} (hf : ContDiff ℝ ∞ f) (v : Pos m) : ContDiff ℝ ∞ (Dv v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

variable {f g : Pos m → ℝ} {v w z : Pos m}

/-- Sum rule. -/
theorem dv_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    Dv v (fun y => f y + g y) z = Dv v f z + Dv v g z := by
  simp only [Dv]; rw [fderiv_fun_add hf hg]; rfl

/-- Product rule. -/
theorem dv_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    Dv v (fun y => f y * g y) z = f z * Dv v g z + g z * Dv v f z := by
  simp only [Dv]; rw [fderiv_fun_mul hf hg]; rfl

/-- Constant factors. -/
theorem dv_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    Dv v (fun y => c * f y) z = c * Dv v f z := by
  simp only [Dv]; rw [fderiv_const_mul hf]; rfl

/-- Finite sums. -/
theorem dv_sum {ι : Type*} [Fintype ι] {f : ι → Pos m → ℝ} (hf : ∀ i, DifferentiableAt ℝ (f i) z) :
    Dv v (fun y => ∑ i, f i y) z = ∑ i, Dv v (f i) z := by
  simp only [Dv]
  rw [fderiv_fun_sum fun i _ => hf i, sum_apply]

/-- Squares. -/
theorem dv_sq (hf : DifferentiableAt ℝ f z) :
    Dv v (fun y => f y ^ 2) z = 2 * f z * Dv v f z := by
  have e : (fun y => f y ^ 2) = fun y => f y * f y := by funext y; ring
  rw [e, dv_mul hf hf]; ring

/-- Second derivatives commute. -/
theorem dv_comm (hf : ContDiff ℝ ∞ f) : Dv v (Dv w f) z = Dv w (Dv v f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  have h : ∀ a b : Pos m, Dv a (Dv b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ f y b) z a = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq v w

/-- Differentiability of a product, stated pointwise. -/
theorem diff_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun y => f y * g y) z := hf.mul hg

/-- Differentiability of a square, stated pointwise. -/
theorem diff_sq (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun y => f y ^ 2) z := hf.pow 2

/-! ### The pointwise identity -/

variable (G X : Ix m → Pos m → ℝ)

/-- The divergence `D` of the field with components `X`. -/
def dvc (z : Pos m) : ℝ := ∑ l, Dv (ev l) (X l) z

/-- `V = 2 X·∇p + D p`. -/
def vfun (p : Pos m → ℝ) (z : Pos m) : ℝ := 2 * (∑ l, X l z * Dv (ev l) p z) + dvc X z * p z

/-- The field whose divergence is `L - R`. -/
def ffun (p : Pos m → ℝ) (i : Ix m) (z : Pos m) : ℝ :=
  -2 * (G i z * Dv (ev i) p z * vfun X p z) + G i z * Dv (ev i) (dvc X) z * p z ^ 2
    + 2 * (X i z * ∑ k, G k z * Dv (ev k) p z ^ 2)

/-- The left-hand side. -/
def lfun (p : Pos m → ℝ) (z : Pos m) : ℝ :=
  (-2 * ∑ i, (Dv (ev i) (G i) z * Dv (ev i) p z + G i z * Dv (ev i) (Dv (ev i) p) z))
    * vfun X p z

/-- The right-hand side. -/
def rfun (p : Pos m → ℝ) (z : Pos m) : ℝ :=
  4 * (∑ i, ∑ l, G i z * Dv (ev i) (X l) z * (Dv (ev i) p z * Dv (ev l) p z))
    - 2 * (∑ i, (∑ l, X l z * Dv (ev l) (G i) z) * Dv (ev i) p z ^ 2)
    - (∑ i, Dv (ev i) (fun y => G i y * Dv (ev i) (dvc X) y) z) * p z ^ 2

variable {G X}

/-- `D` is smooth. -/
theorem contDiff_dvc (hX : ∀ l, ContDiff ℝ ∞ (X l)) : ContDiff ℝ ∞ (dvc X) :=
  ContDiff.sum fun l _ => contDiff_dv (hX l) _

/-- `V` is smooth. -/
theorem contDiff_vfun (hX : ∀ l, ContDiff ℝ ∞ (X l)) {p : Pos m → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (vfun X p) :=
  (contDiff_const.mul (ContDiff.sum fun l _ => (hX l).mul (contDiff_dv hp _))).add
    ((contDiff_dvc hX).mul hp)

/-- The field is smooth. -/
theorem contDiff_ffun (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hX : ∀ l, ContDiff ℝ ∞ (X l))
    {p : Pos m → ℝ} (hp : ContDiff ℝ ∞ p) (i : Ix m) : ContDiff ℝ ∞ (ffun G X p i) := by
  have h1 : ContDiff ℝ ∞ fun z => -2 * (G i z * Dv (ev i) p z * vfun X p z) :=
    contDiff_const.mul (((hG i).mul (contDiff_dv hp _)).mul (contDiff_vfun hX hp))
  have h2 : ContDiff ℝ ∞ fun z => G i z * Dv (ev i) (dvc X) z * p z ^ 2 :=
    ((hG i).mul (contDiff_dv (contDiff_dvc hX) _)).mul (hp.pow 2)
  have h3 : ContDiff ℝ ∞ fun z => 2 * (X i z * ∑ k, G k z * Dv (ev k) p z ^ 2) :=
    contDiff_const.mul ((hX i).mul
      (ContDiff.sum fun k _ => (hG k).mul ((contDiff_dv hp _).pow 2)))
  exact (h1.add h2).add h3

/-- The field has compact support. -/
theorem hasCompactSupport_ffun {p : Pos m → ℝ} (hp : HasCompactSupport p) (i : Ix m) :
    HasCompactSupport (ffun G X p i) := by
  refine HasCompactSupport.intro hp fun z hz => ?_
  have h0 : p z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h1 : ∀ v : Pos m, Dv v p z = 0 := by
    intro v
    simp only [Dv]
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  simp [ffun, vfun, h0, h1]

/-- The pointwise identity. -/
theorem lfun_sub_rfun (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hX : ∀ l, ContDiff ℝ ∞ (X l))
    {p : Pos m → ℝ} (hp : ContDiff ℝ ∞ p) (z : Pos m) :
    lfun G X p z - rfun G X p z = ∑ i, Dv (ev i) (ffun G X p i) z := by
  have d : ∀ {h : Pos m → ℝ}, ContDiff ℝ ∞ h → DifferentiableAt ℝ h z :=
    fun hh => (hh.differentiable (by simp)) z
  have dG := fun i => d (hG i)
  have dX := fun i => d (hX i)
  have dp := d hp
  have dP := fun i : Ix m => d (contDiff_dv hp (ev i))
  have dD := d (contDiff_dvc hX)
  have dDd := fun i : Ix m => d (contDiff_dv (contDiff_dvc hX) (ev i))
  have dV := d (contDiff_vfun hX hp)
  have eD : dvc X z = ∑ l, Dv (ev l) (X l) z := rfl
  have eH : ∀ i, Dv (ev i) (fun y => G i y * Dv (ev i) (dvc X) y) z
      = Dv (ev i) (G i) z * Dv (ev i) (dvc X) z
        + G i z * Dv (ev i) (Dv (ev i) (dvc X)) z := by
    intro i
    rw [dv_mul (dG i) (dDd i)]; ring
  have eV : ∀ i, Dv (ev i) (vfun X p) z
      = 2 * (∑ l, (Dv (ev i) (X l) z * Dv (ev l) p z + X l z * Dv (ev i) (Dv (ev l) p) z))
        + Dv (ev i) (dvc X) z * p z + dvc X z * Dv (ev i) p z := by
    intro i
    have a1 : ∀ l, DifferentiableAt ℝ (fun y => X l y * Dv (ev l) p y) z :=
      fun l => diff_mul (dX l) (dP l)
    have a2 : DifferentiableAt ℝ (fun y => ∑ l, X l y * Dv (ev l) p y) z :=
      DifferentiableAt.fun_sum fun l _ => a1 l
    have e0 : vfun X p = fun y => 2 * (∑ l, X l y * Dv (ev l) p y) + dvc X y * p y := rfl
    rw [e0, dv_add (a2.const_mul 2) (diff_mul dD dp), dv_const_mul 2 a2, dv_sum a1, dv_mul dD dp]
    have e1 : ∀ l, Dv (ev i) (fun y => X l y * Dv (ev l) p y) z
        = Dv (ev i) (X l) z * Dv (ev l) p z + X l z * Dv (ev i) (Dv (ev l) p) z := by
      intro l
      rw [dv_mul (dX l) (dP l)]; ring
    simp only [e1]
    ring
  have eF : ∀ i, Dv (ev i) (ffun G X p i) z
      = -2 * ((Dv (ev i) (G i) z * Dv (ev i) p z + G i z * Dv (ev i) (Dv (ev i) p) z)
            * vfun X p z + G i z * Dv (ev i) p z * Dv (ev i) (vfun X p) z)
        + ((Dv (ev i) (G i) z * Dv (ev i) (dvc X) z
              + G i z * Dv (ev i) (Dv (ev i) (dvc X)) z) * p z ^ 2
            + G i z * Dv (ev i) (dvc X) z * (2 * p z * Dv (ev i) p z))
        + 2 * (Dv (ev i) (X i) z * (∑ k, G k z * Dv (ev k) p z ^ 2)
            + X i z * ∑ k, (Dv (ev i) (G k) z * Dv (ev k) p z ^ 2
              + G k z * (2 * Dv (ev k) p z * Dv (ev i) (Dv (ev k) p) z))) := by
    intro i
    have b1 : DifferentiableAt ℝ (fun y => G i y * Dv (ev i) p y) z := diff_mul (dG i) (dP i)
    have b2 : DifferentiableAt ℝ (fun y => G i y * Dv (ev i) (dvc X) y) z := diff_mul (dG i) (dDd i)
    have b3 : DifferentiableAt ℝ (fun y => p y ^ 2) z := diff_sq dp
    have b4 : ∀ k, DifferentiableAt ℝ (fun y => G k y * Dv (ev k) p y ^ 2) z :=
      fun k => diff_mul (dG k) (diff_sq (dP k))
    have b5 : DifferentiableAt ℝ (fun y => ∑ k, G k y * Dv (ev k) p y ^ 2) z :=
      DifferentiableAt.fun_sum fun k _ => b4 k
    have c1 : DifferentiableAt ℝ (fun y => -2 * (G i y * Dv (ev i) p y * vfun X p y)) z :=
      (diff_mul b1 dV).const_mul _
    have c2 : DifferentiableAt ℝ (fun y => G i y * Dv (ev i) (dvc X) y * p y ^ 2) z :=
      diff_mul b2 b3
    have c3 : DifferentiableAt ℝ
        (fun y => 2 * (X i y * ∑ k, G k y * Dv (ev k) p y ^ 2)) z :=
      (diff_mul (dX i) b5).const_mul _
    have c12 : DifferentiableAt ℝ (fun y => -2 * (G i y * Dv (ev i) p y * vfun X p y)
        + G i y * Dv (ev i) (dvc X) y * p y ^ 2) z := c1.add c2
    have e0 : ffun G X p i = fun y => -2 * (G i y * Dv (ev i) p y * vfun X p y)
        + G i y * Dv (ev i) (dvc X) y * p y ^ 2
        + 2 * (X i y * ∑ k, G k y * Dv (ev k) p y ^ 2) := rfl
    have e1 : ∀ k, Dv (ev i) (fun y => G k y * Dv (ev k) p y ^ 2) z
        = Dv (ev i) (G k) z * Dv (ev k) p z ^ 2
          + G k z * (2 * Dv (ev k) p z * Dv (ev i) (Dv (ev k) p) z) := by
      intro k
      rw [dv_mul (dG k) (diff_sq (dP k)), dv_sq (dP k)]; ring
    rw [e0, dv_add c12 c3, dv_add c1 c2, dv_const_mul _ (diff_mul b1 dV),
      dv_const_mul _ (diff_mul (dX i) b5), dv_mul b1 dV, dv_mul (dG i) (dP i), dv_mul b2 b3,
      eH i, dv_sq dp, dv_mul (dX i) b5, dv_sum b4]
    simp only [e1]
    ring
  have h := algebraic (fun i => G i z) (fun i => Dv (ev i) p z) (fun i => X i z)
    (fun i => Dv (ev i) (dvc X) z) (fun i => Dv (ev i) (Dv (ev i) (dvc X)) z)
    (fun i l => Dv (ev l) (G i) z) (fun i l => Dv (ev i) (Dv (ev l) p) z)
    (fun i l => Dv (ev i) (X l) z) (p z) (fun i l => dv_comm hp)
  simp only [lfun, rfun, eH, eF, eV, vfun, eD]
  exact h

end Results.Wall.Vir
