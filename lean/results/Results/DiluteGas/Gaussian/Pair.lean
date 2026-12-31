import Results.DiluteGas.Gaussian.Density
import Results.DiluteGas.Taylor
import D69N.Route.OperatorCoreAuxHardy

/-! The quadratic form and the pair remainders under a Gaussian density. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Gauss

variable {N : ℕ}

/-! ## The quadratic form in an eigenbasis -/

theorem quad_xOf {A : Matrix (Ix N) (Ix N) ℝ} (hA : A.IsHermitian) (y : Ix N → ℝ) :
    quad A (xOf hA.eigenvectorBasis y) = ∑ k, hA.eigenvalues k * y k ^ 2 := by
  set b := hA.eigenvectorBasis with hb
  have hAb : ∀ (k p : Ix N), ∑ r, A p r * b k r = hA.eigenvalues k * b k p := fun k p => by
    have h := congrFun (hA.mulVec_eigenvectorBasis k) p
    simpa [Matrix.mulVec, dotProduct] using h
  have h1 : ∀ p : Ix N, ∑ r, A p r * ∑ k, y k * b k r
      = ∑ k, hA.eigenvalues k * y k * b k p := fun p => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ r, A p r * (y k * b k r) = y k * ∑ r, A p r * b k r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this, hAb]
    ring
  have h2 : quad A (xOf b y)
      = ∑ p, (∑ k, y k * b k p) * ∑ k, hA.eigenvalues k * y k * b k p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [xOf_apply, Prod.mk.eta]
    ring
  rw [h2]
  calc ∑ p, (∑ k, y k * b k p) * ∑ k, hA.eigenvalues k * y k * b k p
      = ∑ p, ∑ k, ∑ l, y k * (hA.eigenvalues l * y l) * (b k p * b l p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l, y k * (hA.eigenvalues l * y l) * ∑ p, b k p * b l p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
    _ = ∑ k, hA.eigenvalues k * y k ^ 2 := by
        simp only [sum_basis_mul', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact Finset.sum_congr rfl fun k _ => by ring

theorem quad_phi {A : Matrix (Ix N) (Ix N) ℝ} (hA : A.IsHermitian) {v : Ix N → ℝ}
    (hv : ∀ k, 0 < v k) :
    Integrable (fun x => quad A x * phi hA.eigenvectorBasis v x ^ 2) ∧
      ∫ x, quad A x * phi hA.eigenvectorBasis v x ^ 2 = ∑ k, hA.eigenvalues k * v k := by
  refine ⟨(integrable_mul_phi_sq _ hv (quad A)).2 ?_, ?_⟩
  · simpa only [quad_xOf hA] using integrable_sum_eval_sq _
  · rw [integral_mul_phi_sq _ hv (quad A)]
    simp only [quad_xOf hA]
    exact integral_sum_eval_sq hv _

/-! ## One pair -/

variable (b : Basis N) {v : Ix N → ℝ}

/-- Constant of the near part. -/
def Cnear : ℝ := 78 * Cmom

/-- Constant of the far part. -/
def Cfar : ℝ := 128 * √Cmom

theorem measurable_pairRem (w : E3) (i j : Fin N) :
    Measurable fun x : Pos N => pairRem w (x i - x j) := by
  unfold pairRem
  fun_prop

/-- Hardy's inequality for the shifted Gaussian and one pair. -/
theorem hardy_pair (hv : ∀ k, 0 < v k) (X : Pos N) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun x => phi b v x ^ 2 / ‖X i - X j + (x i - x j)‖ ^ 2) ∧
      ∫ x, phi b v x ^ 2 / ‖X i - X j + (x i - x j)‖ ^ 2
        ≤ 4 * ∑ a : Fin 3, ∫ x, (fderiv ℝ (phi b v) x (unit (i, a))) ^ 2 := by
  set u : Pos N → ℂ := fun x => (phi b v (x - X) : ℂ) with hu
  set r : Pos N → E3 := fun x => x i - x j with hr
  have hus : ContDiff ℝ 1 u :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_phi b).comp
      (contDiff_id.sub contDiff_const))).of_le (by simp)
  have hnorm : ∀ x, ‖u x‖ ^ 2 = phi b v (x - X) ^ 2 := fun x => by
    rw [hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpd : ∀ (a : Fin 3) x, partialDeriv u i a x
      = partialDeriv (fun x => (phi b v x : ℂ)) i a (x - X) := fun a x => by
    rw [partialDeriv, partialDeriv, ← fderiv_comp_sub]
  have hu2 : MemLp u 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hus.continuous.aestronglyMeasurable]
    simp only [hnorm]
    exact (integrable_phi_sq b hv).comp_sub_right X
  have hdu : ∀ a, MemLp (partialDeriv u i a) 2 volume := fun a => by
    have := (memLp_partialDeriv_phi b hv i a).comp_measurePreserving
      (measurePreserving_sub_right volume X)
    rwa [show partialDeriv u i a = _ from funext (hpd a)]
  have hrd : Differentiable ℝ r := (differentiable_apply i).sub (differentiable_apply j)
  have hrv : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ r x (Pi.single i (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1 := by
    intro x a
    have h : HasFDerivAt r (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i
        - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j) x :=
      (hasFDerivAt_apply (𝕜 := ℝ) i x).sub (hasFDerivAt_apply (𝕜 := ℝ) j x)
    rw [h.fderiv]
    simp [Pi.single_eq_of_ne hij.symm]
  obtain ⟨h1, h2⟩ := D69N.integral_norm_sq_div_norm_sq_le hus i hu2 hdu hrd hrv
  have e : ∀ x, phi b v x ^ 2 / ‖X i - X j + (x i - x j)‖ ^ 2
      = ‖u (x + X)‖ ^ 2 / ‖r (x + X)‖ ^ 2 := fun x => by
    have : X i - X j + (x i - x j) = r (x + X) := by
      simp only [hr, Pi.add_apply]; abel
    rw [hnorm, add_sub_cancel_right, this]
  refine ⟨?_, ?_⟩
  · simp only [e]
    exact h1.comp_add_right X
  · simp only [e]
    rw [integral_add_right_eq_self (fun x => ‖u x‖ ^ 2 / ‖r x‖ ^ 2) X]
    refine h2.trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun a _ => ?_)))
    simp only [hpd]
    rw [integral_sub_right_eq_self
      (fun x => ‖partialDeriv (fun x => (phi b v x : ℂ)) i a x‖ ^ 2) X]
    simp only [partialDeriv_phi, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Pointwise bound of the pair remainder. -/
theorem abs_pairRem_le_all {w z : E3} (hw : w ≠ 0) :
    |pairRem w z| ≤ 78 * ‖z‖ ^ 3 / ‖w‖ ^ 4
      + (2 * ‖z‖ / ‖w‖) ^ 6 * (1 / ‖w + z‖) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set q := ‖z‖ ^ 3 / ‖w‖ ^ 4 with hq
  set p := (2 * ‖z‖ / ‖w‖) ^ 6 with hp
  have e64 : 64 * ‖z‖ ^ 3 / ‖w‖ ^ 4 = 64 * q := mul_div_assoc _ _ _
  have e14 : 14 * ‖z‖ ^ 3 / ‖w‖ ^ 4 = 14 * q := mul_div_assoc _ _ _
  have e78 : 78 * ‖z‖ ^ 3 / ‖w‖ ^ 4 = 78 * q := mul_div_assoc _ _ _
  rw [e78]
  have h3 : 0 ≤ q := by positivity
  have h4 : 0 ≤ p * (1 / ‖w + z‖) := by positivity
  rcases le_or_gt ‖z‖ (‖w‖ / 2) with h | h
  · have := abs_pairRem_le hw h
    rw [e64] at this
    linarith
  · have h1 := abs_pairRem_le' hw h
    rw [e14] at h1
    have h2 : (1 : ℝ) ≤ p := by
      refine one_le_pow₀ ?_
      rw [one_le_div hw0]
      linarith
    have h5 : 1 / ‖w + z‖ ≤ p * (1 / ‖w + z‖) := le_mul_of_one_le_left (by positivity) h2
    linarith

/-- The mean of one pair remainder. -/
theorem pair_bound (hv : ∀ k, 0 < v k) {τ : ℝ} (hτv : ∀ k, 2 * v k ≤ τ) {X : Pos N}
    {i j : Fin N} (hij : i ≠ j) (hX : X i ≠ X j) :
    Integrable (fun x => pairRem (X i - X j) (x i - x j) * phi b v x ^ 2) ∧
      ∫ x, pairRem (X i - X j) (x i - x j) * phi b v x ^ 2
        ≤ Cnear * (τ * √τ) / ‖X i - X j‖ ^ 4
          + Cfar * τ ^ 3 * √(∑ a : Fin 3, ∫ x, (fderiv ℝ (phi b v) x (unit (i, a))) ^ 2)
            / ‖X i - X j‖ ^ 6 := by
  set w := X i - X j with hwdef
  have hw : w ≠ 0 := sub_ne_zero.2 hX
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hτ : 0 < τ := lt_of_lt_of_le (by have := hv (i, 0); linarith) (hτv (i, 0))
  set s := √τ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hτ
  have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ.le
  set T := ∑ a : Fin 3, ∫ x, (fderiv ℝ (phi b v) x (unit (i, a))) ^ 2 with hT
  have hC := Cmom_pos
  obtain ⟨i2, b2⟩ := pair_moment b hv hτv hij (m := 1) (by norm_num)
  obtain ⟨i4, b4⟩ := pair_moment b hv hτv hij (m := 2) (by norm_num)
  obtain ⟨i12, b12⟩ := pair_moment b hv hτv hij (m := 6) (by norm_num)
  -- near part
  have hb3 : ∀ x : Pos N, ‖x i - x j‖ ^ 3 * phi b v x ^ 2
      ≤ s / 2 * (‖x i - x j‖ ^ (2 * 1) * phi b v x ^ 2)
        + 1 / (2 * s) * (‖x i - x j‖ ^ (2 * 2) * phi b v x ^ 2) := fun x => by
    set t := ‖x i - x j‖
    have ht : 0 ≤ t := norm_nonneg _
    have : t ^ 3 ≤ s / 2 * t ^ (2 * 1) + 1 / (2 * s) * t ^ (2 * 2) := by
      have e : s / 2 * t ^ (2 * 1) + 1 / (2 * s) * t ^ (2 * 2) - t ^ 3
          = t ^ 2 * (t - s) ^ 2 / (2 * s) := by
        field_simp
        ring
      have : 0 ≤ t ^ 2 * (t - s) ^ 2 / (2 * s) := by positivity
      linarith
    calc t ^ 3 * phi b v x ^ 2
        ≤ (s / 2 * t ^ (2 * 1) + 1 / (2 * s) * t ^ (2 * 2)) * phi b v x ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = _ := by ring
  have hcont : Continuous (phi b v) := (contDiff_phi b).continuous
  have i3' : Integrable (fun x : Pos N => s / 2 * (‖x i - x j‖ ^ (2 * 1) * phi b v x ^ 2)
      + 1 / (2 * s) * (‖x i - x j‖ ^ (2 * 2) * phi b v x ^ 2)) :=
    (i2.const_mul _).add (i4.const_mul _)
  have i3 : Integrable fun x : Pos N => ‖x i - x j‖ ^ 3 * phi b v x ^ 2 := by
    refine i3'.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb3 x
  have b3 : ∫ x : Pos N, ‖x i - x j‖ ^ 3 * phi b v x ^ 2 ≤ Cmom * (τ * s) := by
    refine (integral_mono i3 i3' hb3).trans ?_
    rw [integral_add (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ s / 2)
    have h2 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ 1 / (2 * s))
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [← hs2]
    field_simp
    ring
  -- far part
  obtain ⟨iH, bH⟩ := hardy_pair b hv X hij
  rw [← hwdef, ← hT] at bH
  rw [← hwdef] at iH
  set f : Pos N → ℝ := fun x => phi b v x / ‖w + (x i - x j)‖ with hf
  set g : Pos N → ℝ := fun x => (2 * ‖x i - x j‖ / ‖w‖) ^ 6 * phi b v x with hg
  have hf0 : ∀ x, 0 ≤ f x := fun x => div_nonneg (phi_pos b hv x).le (norm_nonneg _)
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (by positivity) (phi_pos b hv x).le
  have hfm : AEStronglyMeasurable f volume :=
    (hcont.measurable.div (by fun_prop)).aestronglyMeasurable
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hf2 : (fun x => f x ^ 2) = fun x => phi b v x ^ 2 / ‖w + (x i - x j)‖ ^ 2 :=
    funext fun x => div_pow _ _ _
  have hg2 : (fun x => g x ^ 2)
      = fun x => (2 / ‖w‖) ^ 12 * (‖x i - x j‖ ^ (2 * 6) * phi b v x ^ 2) := funext fun x => by
    simp only [hg]
    ring
  have mf : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq hfm, hf2]; exact iH
  have mg : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hgc.aestronglyMeasurable, hg2]; exact i12.const_mul _
  have ifg : Integrable fun x => f x * g x := mf.integrable_mul mg
  have bfg : ∫ x, f x * g x ≤ Cfar * τ ^ 3 * √T / ‖w‖ ^ 6 := by
    have h2 : ENNReal.ofReal 2 = 2 := by simp
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (ae_of_all _ hf0) (ae_of_all _ hg0) (by rw [h2]; exact mf) (by rw [h2]; exact mg)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    refine h.trans ?_
    rw [hf2, hg2, integral_const_mul]
    have h1 : √(∫ x, phi b v x ^ 2 / ‖w + (x i - x j)‖ ^ 2) ≤ 2 * √T := by
      refine (Real.sqrt_le_sqrt bH).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h3 : √((2 / ‖w‖) ^ 12 * ∫ x : Pos N, ‖x i - x j‖ ^ (2 * 6) * phi b v x ^ 2)
        ≤ (2 / ‖w‖) ^ 6 * (√Cmom * τ ^ 3) := by
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left b12 (by positivity))).trans_eq ?_
      have e : (2 / ‖w‖) ^ 12 * (Cmom * τ ^ 6)
          = ((2 / ‖w‖) ^ 6 * (√Cmom * τ ^ 3)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]
        ring
      rw [e, Real.sqrt_sq (by positivity)]
    refine (mul_le_mul h1 h3 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [Cfar]
    ring
  -- together
  have hbound : ∀ x : Pos N, ‖pairRem w (x i - x j) * phi b v x ^ 2‖
      ≤ 78 / ‖w‖ ^ 4 * (‖x i - x j‖ ^ 3 * phi b v x ^ 2) + f x * g x := fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (abs_pairRem_le_all (z := x i - x j) hw)
      (sq_nonneg _)).trans_eq ?_
    simp only [hf, hg]
    ring
  have hI : Integrable fun x : Pos N =>
      78 / ‖w‖ ^ 4 * (‖x i - x j‖ ^ 3 * phi b v x ^ 2) + f x * g x :=
    (i3.const_mul _).add ifg
  have hR : Integrable fun x : Pos N => pairRem w (x i - x j) * phi b v x ^ 2 :=
    hI.mono' ((measurable_pairRem w i j).mul (hcont.measurable.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ hbound)
  refine ⟨hR, ?_⟩
  refine (integral_mono hR hI fun x => (le_abs_self _).trans (hbound x)).trans ?_
  rw [integral_add (i3.const_mul _) ifg, integral_const_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left b3 (by positivity)).trans_eq ?_) bfg
  rw [Cnear]
  ring

end Results.DiluteGas.Gauss
