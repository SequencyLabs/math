import Results.Wall.MovedKin.Form

/-! Package A34: the chain rule that turns the gradient of `T_t⁻¹ u` into the coefficients
`bK`: `√det · (∇u)∘m_t = M ∇(T_t u) + β T_t u`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BoundedContinuousFunction ENNReal
open D69N (E3 Pos Spin Molecule H1State FormSpace HasWeakPartial)
open Results.Wall.MovedAux (ev al ka dv be grd pm pj jac_inv weak_pull memLp_grd moved_ae qmp_pm
  motion_inv push_motion' left_of_right pj_pos)

noncomputable section

namespace Results.Wall.MovedKinAux

variable {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} {n : ℕ} {t : ℝ} {g : E3 → E3}

/-- A real time of modulus at most 1/4 as a complex number. -/
theorem norm_le_of_quarter {t : ℝ} (ht : |t| ≤ 1 / 4) : ‖(t : ℂ)‖ ≤ 1 / 4 := by
  rwa [Complex.norm_real, Real.norm_eq_abs]

/-- `push w e t` is a motion for `|t| ≤ 1/4`. -/
theorem motion (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) : IsMotion U (push w e t) :=
  push_motion' h (ht.trans (by norm_num))

/-- The determinant `1 + t ∂_e w` is positive. -/
theorem den_pos (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (y : E3) : 0 < 1 + t * de w e y := by
  have h1 : |t * de w e y| ≤ 1 / 4 * 1 := by
    rw [abs_mul]
    exact mul_le_mul ht (abs_de h y) (abs_nonneg _) (by norm_num)
  linarith [neg_abs_le (t * de w e y)]

/-- The derivative of the motion. -/
theorem hasFDerivAt_push (h : IsPush U mol w e) (t : ℝ) (y : E3) :
    HasFDerivAt (push w e t)
      (ContinuousLinearMap.id ℝ E3 + (t • fderiv ℝ w y).smulRight e) y :=
  (hasFDerivAt_id y).add
    (((h.smooth.differentiable (by simp) y).hasFDerivAt.const_mul t).smul_const e)

/-- `√|det|` of the motion. -/
theorem jac_push (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (y : E3) :
    jac (push w e t) y = Real.sqrt (1 + t * de w e y) := by
  have h1 : (ContinuousLinearMap.id ℝ E3 + (t • fderiv ℝ w y).smulRight e).det
      = 1 + t * de w e y :=
    LinearMap.transvection.det ((t • fderiv ℝ w y : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ) e
  rw [jac, (hasFDerivAt_push h t y).fderiv, h1, abs_of_pos (den_pos h ht y)]

/-- The derivative of the inverse motion. -/
theorem fderiv_inverse (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (hg : IsMotion U g)
    (hgm : ∀ x, g (push w e t x) = x) (hmg : ∀ x, push w e t (g x) = x) (y v : E3) :
    fderiv ℝ g (push w e t y) v
      = v - (t * fderiv ℝ w y v * (1 + t * de w e y)⁻¹) • e := by
  set z := push w e t y with hz
  have h1 : HasFDerivAt (fun x => push w e t (g x))
      ((ContinuousLinearMap.id ℝ E3 + (t • fderiv ℝ w y).smulRight e).comp (fderiv ℝ g z)) z := by
    have h0 : HasFDerivAt (push w e t)
        (ContinuousLinearMap.id ℝ E3 + (t • fderiv ℝ w y).smulRight e) (g z) := by
      rw [hz, hgm]; exact hasFDerivAt_push h t y
    exact h0.comp z (hg.smooth.differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (fun x => push w e t (g x)) (ContinuousLinearMap.id ℝ E3) z := by
    simp only [hmg]; exact hasFDerivAt_id z
  have h3 := congrArg (fun L : E3 →L[ℝ] E3 => L v) (h1.unique h2)
  set a := fderiv ℝ g z v with ha
  have h4 : a + (t * fderiv ℝ w y a) • e = v := h3
  have hD : 1 + t * de w e y ≠ 0 := (den_pos h ht y).ne'
  -- apply `∇w` to `h4`
  have h5 := congrArg (fderiv ℝ w y) h4
  rw [map_add, map_smul, smul_eq_mul] at h5
  change fderiv ℝ w y a + t * fderiv ℝ w y a * de w e y = fderiv ℝ w y v at h5
  have h6 : fderiv ℝ w y a = fderiv ℝ w y v * (1 + t * de w e y)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hD, ← h5]; ring
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [← h4, h6]
  rw [mul_assoc]

/-- The coordinates of the unit vectors. -/
theorem ev_apply (a b : Fin 3) : ev a b = if a = b then (1 : ℝ) else 0 := by
  rw [ev, PiLp.single_apply]
  exact ite_cond_congr (propext eq_comm)

/-- The derivative of the inverse motion in coordinates. -/
theorem al_inverse (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (hg : IsMotion U g)
    (hgm : ∀ x, g (push w e t x) = x) (hmg : ∀ x, push w e t (g x) = x) (a b : Fin 3) (y : E3) :
    al g a b (push w e t y)
      = (if a = b then (1 : ℝ) else 0) - t * e b * (dw w a y * (1 + t * de w e y)⁻¹) := by
  rw [al, fderiv_inverse h ht hg hgm hmg, PiLp.sub_apply, PiLp.smul_apply, ev_apply, smul_eq_mul]
  rw [dw]
  ring

/-- The second derivative is symmetric. -/
theorem fderiv_dw (h : IsPush U mol w e) (a : Fin 3) (y : E3) :
    fderiv ℝ (dw w a) y e = dae w e a y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ w) y :=
    ((h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  have h1 : ∀ v u : E3, fderiv ℝ (fun x => fderiv ℝ w x v) y u = fderiv ℝ (fderiv ℝ w) y u v := by
    intro v u
    have h4 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
    have h5 : fderiv ℝ (fun x => fderiv ℝ w x v) y = _ := h4.fderiv
    rw [h5, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  have h2 : IsSymmSndFDerivAt ℝ w y :=
    h.smooth.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; 
                                              exact WithTop.coe_le_coe.2 le_top)
  change fderiv ℝ (fun x => fderiv ℝ w x (ev a)) y e
    = fderiv ℝ (fun x => fderiv ℝ w x e) y (ev a)
  rw [h1, h1]
  exact h2.eq e (ev a)

/-- The divergence of the multiplier of the inverse motion. -/
theorem dv_inverse (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (hg : IsMotion U g)
    (hgm : ∀ x, g (push w e t x) = x) (hmg : ∀ x, push w e t (g x) = x) (a : Fin 3) (y : E3) :
    dv g (push w e t) a y = Real.sqrt (1 + t * de w e y) *
      (-(t / 2) * (dae w e a y * (1 + t * de w e y)⁻¹
        - t * (dw w a y * dee w e y
          * ((1 + t * de w e y)⁻¹ * (1 + t * de w e y)⁻¹)))) := by
  have hD : ∀ x, 0 < 1 + t * de w e x := den_pos h ht
  set S : E3 → ℝ := fun x => Real.sqrt (1 + t * de w e x) with hS
  have hS0 : ∀ x, S x ≠ 0 := fun x => (Real.sqrt_pos.2 (hD x)).ne'
  have hS2 : ∀ x, S x ^ 2 = 1 + t * de w e x := fun x => Real.sq_sqrt (hD x).le
  have hde : HasFDerivAt (fun x => 1 + t * de w e x) (t • fderiv ℝ (de w e) y) y :=
    (((contDiff_de h).differentiable (by simp) y).hasFDerivAt.const_mul t).const_add 1
  have hSd : HasFDerivAt S ((1 / (2 * S y)) • (t • fderiv ℝ (de w e) y)) y :=
    hde.sqrt (hD y).ne'
  have hdw : HasFDerivAt (dw w a) (fderiv ℝ (dw w a) y) y :=
    ((((h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
      (by simp)) y).hasFDerivAt
  have hSi : HasFDerivAt (fun x => (S x)⁻¹)
      ((-(S y ^ 2)⁻¹) • ((1 / (2 * S y)) • (t • fderiv ℝ (de w e) y))) y :=
    (hasDerivAt_inv (hS0 y)).comp_hasFDerivAt y hSd
  set Q : E3 → ℝ := fun x => dw w a x * (S x)⁻¹ with hQ
  have hQd : HasFDerivAt Q (dw w a y • ((-(S y ^ 2)⁻¹) •
      ((1 / (2 * S y)) • (t • fderiv ℝ (de w e) y))) + (S y)⁻¹ • fderiv ℝ (dw w a) y) y :=
    hdw.mul hSi
  have hka : ∀ b, ka g (push w e t) a b
      = fun x => (if a = b then (1 : ℝ) else 0) * S x - (t * e b) * Q x := by
    intro b
    funext x
    have hS' : S x = (1 + t * de w e x) * (S x)⁻¹ := by
      rw [← hS2, sq, mul_assoc, mul_inv_cancel₀ (hS0 x), mul_one]
    have h1 : (1 + t * de w e x)⁻¹ * S x = (S x)⁻¹ := by
      conv_lhs => rw [hS', inv_mul_cancel_left₀ (hD x).ne']
    rw [ka, al_inverse h ht hg hgm hmg, jac_push h ht]
    change (_ - t * e b * (dw w a x * (1 + t * de w e x)⁻¹)) * S x = _
    simp only [hQ]
    rw [sub_mul, mul_assoc (t * e b), mul_assoc (dw w a x), h1]
  have hkd : ∀ b, fderiv ℝ (ka g (push w e t) a b) y (ev b)
      = (if a = b then (1 : ℝ) else 0) * ((1 / (2 * S y)) • (t • fderiv ℝ (de w e) y)) (ev b)
        - t * (e b * fderiv ℝ Q y (ev b)) := by
    intro b
    have h1 := (hSd.const_mul (if a = b then (1 : ℝ) else 0)).sub (hQd.const_mul (t * e b))
    rw [hka b]
    have h2 : fderiv ℝ (fun x => (if a = b then (1 : ℝ) else 0) * S x - (t * e b) * Q x) y = _ :=
      h1.fderiv
    rw [h2, hQd.fderiv]
    generalize dw w a y • ((-(S y ^ 2)⁻¹) • ((1 / (2 * S y)) • (t • fderiv ℝ (de w e) y)))
      + (S y)⁻¹ • fderiv ℝ (dw w a) y = M
    generalize (1 / (2 * S y)) • (t • fderiv ℝ (de w e) y) = L
    change (if a = b then (1 : ℝ) else 0) * L (ev b) - (t * e b) * M (ev b) = _
    rw [mul_assoc]
  have he : ∑ b, e b • ev b = e := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e]
    simp [ev]
  have hsum : ∑ b, e b * fderiv ℝ Q y (ev b) = fderiv ℝ Q y e := by
    conv_rhs => rw [← he, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
  have hfirst : ∑ b, (if a = b then (1 : ℝ) else 0)
        * ((1 / (2 * S y)) • (t • fderiv ℝ (de w e) y)) (ev b)
      = (1 / (2 * S y)) * (t * dae w e a y) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hQe : fderiv ℝ Q y e = dw w a y * (-(S y ^ 2)⁻¹ * ((1 / (2 * S y)) * (t * dee w e y)))
      + (S y)⁻¹ * dae w e a y := by
    rw [hQd.fderiv, ← fderiv_dw h a y]
    rfl
  rw [dv]
  simp only [hkd]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hfirst, hQe]
  change _ = S y * _
  rw [← hS2 y]
  field_simp [hS0 y]
  ring

/-- The zeroth order coefficient of the inverse motion. -/
theorem be_inverse (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (hg : IsMotion U g)
    (hgm : ∀ x, g (push w e t x) = x) (hmg : ∀ x, push w e t (g x) = x) (a : Fin 3) (y : E3) :
    be g (push w e t) a (push w e t y)
      = -(t / 2) * (dae w e a y * (1 + t * de w e y)⁻¹
        - t * (dw w a y * dee w e y * ((1 + t * de w e y)⁻¹ * (1 + t * de w e y)⁻¹))) := by
  rw [be, jac_inv (motion h ht) hg hmg, hgm, dv_inverse h ht hg hgm hmg, jac_push h ht,
    inv_mul_cancel_left₀ (Real.sqrt_pos.2 (den_pos h ht y)).ne']

/-- The values of the moved state. -/
theorem moved_val (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (Φ Φ' : H1State n)
    (hΦ : Φ'.toL2 = moved (push w e t) Φ.toL2) (s : Spin n) :
    ∀ᵐ x, Φ'.ψ s x = ((pj (push w e t) x : ℝ) : ℂ) * Φ.ψ s (pm (push w e t) x) := by
  have hm := motion h ht
  have h1 : ∀ᵐ x : Pos n, wf Φ.toL2 s (pm (push w e t) x) = Φ.ψ s (pm (push w e t) x) :=
    (qmp_pm hm).ae (Φ.coeFn_toL2 s)
  filter_upwards [moved_ae hm Φ.toL2 s, h1, Φ'.coeFn_toL2 s] with x h2 h3 h4
  rw [← h4, hΦ, ← h3]
  exact h2

/-- The chain rule: the gradient of `Φ` at the moved point, from the gradient of `T_t Φ`. -/
theorem chain (h : IsPush U mol w e) (hU : Bornology.IsBounded U) (ht : |t| ≤ 1 / 4)
    (Φ Φ' : H1State n) (hΦ : Φ'.toL2 = moved (push w e t) Φ.toL2) (j : Fin n) (a : Fin 3)
    (s : Spin n) : ∀ᵐ x, ((pj (push w e t) x : ℝ) : ℂ) * Φ.grad j a s (pm (push w e t) x)
      = pg h (t : ℂ) Φ' j a s x := by
  have hm := motion h ht
  obtain ⟨g, hg, hgm, hmg⟩ := motion_inv hm
  have hinv : ∀ y : Pos n, pm (push w e t) (pm g y) = y := fun y => funext fun i => hmg (y i)
  have hinv' : ∀ x : Pos n, pm g (pm (push w e t) x) = x := fun x => funext fun i => hgm (x i)
  have hpj : ∀ x : Pos n, pj g (pm (push w e t) x) = (pj (push w e t) x)⁻¹ := by
    intro x
    rw [pj, pj, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => jac_inv hm hg hmg (x i)
  have hval : ∀ᵐ y : Pos n, ((pj g y : ℝ) : ℂ) * Φ'.ψ s (pm g y) = Φ.ψ s y := by
    filter_upwards [(qmp_pm (n := n) hg).ae (moved_val h ht Φ Φ' hΦ s)] with y hy
    rw [hy, hinv, ← mul_assoc, ← Complex.ofReal_mul]
    have h1 := hpj (pm g y)
    rw [hinv] at h1
    rw [h1, inv_mul_cancel₀ (pj_pos hm _).ne', Complex.ofReal_one, one_mul]
  have hw := weak_pull hg hm hgm j a (Φ'.ψ_memLp s) (fun b => Φ'.grad_memLp j b s)
    (fun b => Φ'.weak j b s)
  have hG := memLp_grd hU hg hm j a (Φ'.ψ_memLp s) (fun b => Φ'.grad_memLp j b s)
  have hw' : HasWeakPartial (Φ.ψ s)
      (grd g (push w e t) j a (Φ'.ψ s) fun b => Φ'.grad j b s) j a :=
    hw.congr_ae hval EventuallyEq.rfl
  have huniq := D69N.HasWeakPartial.ae_eq (Φ.weak j a s) hw'
    ((Φ.grad_memLp j a s).locallyIntegrable one_le_two) (hG.locallyIntegrable one_le_two)
  have ht' := norm_le_of_quarter ht
  filter_upwards [(qmp_pm (n := n) hm).ae huniq] with x hx
  rw [hx, grd, hinv', hpj]
  have hp : ((pj (push w e t) x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pj_pos hm x).ne'
  have hc : ∀ z : ℂ, ((pj (push w e t) x : ℝ) : ℂ)
      * ((((pj (push w e t) x)⁻¹ : ℝ) : ℂ) * z) = z := fun z => by
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ hp]
  rw [mul_add, Finset.mul_sum, pg, Fintype.sum_option, add_comm]
  congr 1
  · change _ * ((be g (push w e t) a (push w e t (x j)) : ℂ) * _) = _
    rw [mul_left_comm, hc, be_inverse h ht hg hgm hmg, bK_none h ht']
    simp only [qv]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    change _ * ((al g a b (push w e t (x j)) : ℂ) * _) = _
    rw [mul_left_comm, hc, al_inverse h ht hg hgm hmg, bK_some h ht']
    simp only [qv]
    split_ifs <;> push_cast <;> ring

end Results.Wall.MovedKinAux
