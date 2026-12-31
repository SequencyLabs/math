import Results.Wall.Weights.Many

/-! Rules for the partial derivatives `pd`, the weighted Laplacian and gradient in `(c, y)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {m n : ℕ} {F G : Pos m → ℝ} {z : Pos m} {j : Fin m} {a : Fin 3}

/-- The coordinate direction `(j, a)`. -/
def ev (j : Fin m) (a : Fin 3) : Pos m := Pi.single j (EuclideanSpace.single a 1)

/-- `pd` of a function with a known derivative. -/
theorem pd_of {L : Pos m →L[ℝ] ℝ} (h : HasFDerivAt F L z) : pd F j a z = L (ev j a) := by
  unfold pd ev
  rw [h.fderiv]

/-- The derivative in a direction through the partial derivatives. -/
theorem fderiv_eq_pd (F : Pos m → ℝ) (z v : Pos m) :
    fderiv ℝ F z v = ∑ j, ∑ a, v j a * pd F j a z := by
  have e : v = ∑ j, ∑ a, v j a • ev j a := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : v j = ∑ a, v j a • EuclideanSpace.single a (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v j)
      simpa using this.symm
    conv_lhs => rw [h]
    ext1 i
    rw [Finset.sum_apply]
    rcases eq_or_ne i j with rfl | hi
    · simp [ev]
    · simp [ev, hi]
  conv_lhs => rw [e]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- `pd` depends on the germ only. -/
theorem pd_congr (h : F =ᶠ[𝓝 z] G) : pd F j a z = pd G j a z := by
  unfold pd
  rw [h.fderiv_eq]

/-- `pd` of a sum. -/
theorem pd_add (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    pd (fun z => F z + G z) j a z = pd F j a z + pd G j a z := by
  unfold pd
  rw [fderiv_fun_add hF hG]; rfl

/-- `pd` of a difference. -/
theorem pd_sub (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    pd (fun z => F z - G z) j a z = pd F j a z - pd G j a z := by
  unfold pd
  rw [fderiv_fun_sub hF hG]; rfl

/-- `pd` of a product. -/
theorem pd_mul (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    pd (fun z => F z * G z) j a z = pd F j a z * G z + F z * pd G j a z := by
  unfold pd
  rw [fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `pd` of a constant. -/
theorem pd_const (c : ℝ) : pd (fun _ : Pos m => c) j a z = 0 := by
  unfold pd
  simp

/-- `pd` of a constant multiple. -/
theorem pd_const_mul (c : ℝ) (hF : DifferentiableAt ℝ F z) :
    pd (fun z => c * F z) j a z = c * pd F j a z := by
  rw [pd_mul (differentiableAt_const c) hF, pd_const]
  ring

/-- `pd` of a negative. -/
theorem pd_neg : pd (fun z => -F z) j a z = -pd F j a z := by
  unfold pd
  rw [fderiv_fun_neg]
  rfl

/-- `pd` of a power. -/
theorem pd_pow (k : ℕ) (hF : DifferentiableAt ℝ F z) :
    pd (fun z => F z ^ k) j a z = k * F z ^ (k - 1) * pd F j a z := by
  rw [pd_of (hF.hasFDerivAt.pow k)]
  unfold pd ev
  simp

/-- `pd` of an inverse. -/
theorem pd_inv (hF : DifferentiableAt ℝ F z) (h : F z ≠ 0) :
    pd (fun z => (F z)⁻¹) j a z = -pd F j a z * (F z)⁻¹ ^ 2 := by
  have h2 := (hasDerivAt_inv h).comp_hasFDerivAt z hF.hasFDerivAt
  rw [pd_of (F := fun z => (F z)⁻¹) h2]
  unfold pd ev
  simp only [smul_apply, smul_eq_mul, inv_pow]
  ring

/-- `pd` of a square root. -/
theorem pd_sqrt (hF : DifferentiableAt ℝ F z) (h : F z ≠ 0) :
    pd (fun z => Real.sqrt (F z)) j a z = pd F j a z / (2 * Real.sqrt (F z)) := by
  rw [pd_of (hF.hasFDerivAt.sqrt h)]
  unfold pd ev
  simp only [smul_apply, smul_eq_mul]
  ring

/-- `pd` of a logarithm. -/
theorem pd_log (hF : DifferentiableAt ℝ F z) (h : F z ≠ 0) :
    pd (fun z => Real.log (F z)) j a z = pd F j a z / F z := by
  rw [pd_of (hF.hasFDerivAt.log h)]
  unfold pd ev
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Partial derivatives of smooth functions on an open set are smooth. -/
theorem pd_smoothOn {U : Set (Pos m)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (j : Fin m)
    (a : Fin 3) : ContDiffOn ℝ ∞ (pd F j a) U :=
  (hF.fderiv_of_isOpen hU (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const

/-- Smooth on an open set gives differentiable at its points. -/
theorem diffAt {U : Set (Pos m)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hz : z ∈ U) :
    DifferentiableAt ℝ F z :=
  (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

/-! ### Sums of one-body functions of the blocks -/

variable {g h : Fin (n + 1) → E3 → ℝ} {w : Pos (n + 2)}

/-- Such a sum is smooth. -/
theorem S_smooth (hg : ∀ i, ContDiff ℝ ∞ (g i)) : ContDiff ℝ ∞ (S g) :=
  ContDiff.sum fun i _ => (hg i).comp (contDiff_pi.1 contDiff_id i.succ)

/-- The derivative of such a sum. -/
theorem S_hasFDerivAt (hg : ∀ i, ContDiff ℝ ∞ (g i)) (w : Pos (n + 2)) :
    HasFDerivAt (S g)
      (∑ i, (fderiv ℝ (g i) (w i.succ)).comp (ContinuousLinearMap.proj i.succ)) w := by
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact (((hg i).differentiable (by simp) (w i.succ)).hasFDerivAt).comp w
    (hasFDerivAt_apply (𝕜 := ℝ) i.succ w)

/-- No derivative in `x`. -/
theorem pd_S_zero (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a : Fin 3) : pd (S g) 0 a w = 0 := by
  rw [pd_of (S_hasFDerivAt hg w), sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [ev, (Fin.succ_ne_zero i)]

/-- The derivative in a block sees that block only. -/
theorem pd_S_succ (hg : ∀ i, ContDiff ℝ ∞ (g i)) (k : Fin (n + 1)) (a : Fin 3) :
    pd (S g) k.succ a w = dd a (g k) (w k.succ) := by
  rw [pd_of (S_hasFDerivAt hg w), sum_apply, Finset.sum_eq_single k]
  · simp [ev, dd]
  · intro i _ hi
    simp [ev, (Fin.succ_injective _).ne hi]
  · simp

/-- The second derivative in a block. -/
theorem pd2_S (hg : ∀ i, ContDiff ℝ ∞ (g i)) (k l : Fin (n + 1)) (a b : Fin 3) :
    pd (pd (S g) k.succ b) l.succ a w
      = if l = k then dd a (dd b (g k)) (w k.succ) else 0 := by
  have e : pd (S g) k.succ b = fun w : Pos (n + 2) => dd b (g k) (w k.succ) := by
    funext w; exact pd_S_succ hg k b
  have h1 : HasFDerivAt (dd b (g k)) (fderiv ℝ (dd b (g k)) (w k.succ)) (w k.succ) :=
    ((dd_smooth (hg k) b).differentiable (by simp) (w k.succ)).hasFDerivAt
  have hd := h1.comp w (hasFDerivAt_apply (𝕜 := ℝ) k.succ w)
  change HasFDerivAt (fun w : Pos (n + 2) => dd b (g k) (w k.succ)) _ w at hd
  rw [e, pd_of hd]
  split_ifs with hl
  · subst hl
    simp [ev, dd]
  · simp [ev, (Fin.succ_injective _).ne (Ne.symm hl)]

/-! ### The weighted Laplacian and gradient in `(c, y)` -/

/-- `Δ_ω u`. -/
def lapw (u : Pos (n + 2) → ℝ) (w : Pos (n + 2)) : ℝ :=
  ∑ k : Fin (n + 1), om k * ∑ a, pd (pd u k.succ a) k.succ a w

/-- `⟨∇u, ∇v⟩_ω`. -/
def grw (u v : Pos (n + 2) → ℝ) (w : Pos (n + 2)) : ℝ :=
  ∑ k : Fin (n + 1), om k * ∑ a, pd u k.succ a w * pd v k.succ a w

/-- `Δ_ω` of a sum of one-body functions. -/
theorem lapw_S (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    lapw (S g) w = ∑ k, om k * lapF (g k) (w k.succ) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  simp [pd2_S hg]

/-- The gradient product of two such sums. -/
theorem grw_S (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hh : ∀ i, ContDiff ℝ ∞ (h i)) :
    grw (S g) (S h) w
      = ∑ k, om k * ∑ a, dd a (g k) (w k.succ) * dd a (h k) (w k.succ) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [pd_S_succ hg, pd_S_succ hh]

variable {U : Set (Pos (n + 2))} {u v : Pos (n + 2) → ℝ}

/-- `Δ_ω` depends on the germ only. -/
theorem lapw_congr (h : u =ᶠ[𝓝 w] v) : lapw u w = lapw v w := by
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  refine pd_congr ?_
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact pd_congr hy

/-- `Δ_ω` of a sum. -/
theorem lapw_add (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hw : w ∈ U) : lapw (fun y => u y + v y) w = lapw u w + lapw v w := by
  unfold lapw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  have e : pd (fun y => u y + v y) k.succ a
      =ᶠ[𝓝 w] fun y => pd u k.succ a y + pd v k.succ a y := by
    filter_upwards [hU.mem_nhds hw] with y hy
    exact pd_add (diffAt hU hu hy) (diffAt hU hv hy)
  rw [pd_congr e, pd_add (diffAt hU (pd_smoothOn hU hu _ _) hw)
    (diffAt hU (pd_smoothOn hU hv _ _) hw)]

/-- `Δ_ω` of a product. -/
theorem lapw_mul (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hw : w ∈ U) :
    lapw (fun y => u y * v y) w = lapw u w * v w + 2 * grw u v w + u w * lapw v w := by
  unfold lapw grw
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have t : ∀ a : Fin 3, pd (pd (fun y => u y * v y) k.succ a) k.succ a w
      = pd (pd u k.succ a) k.succ a w * v w + 2 * (pd u k.succ a w * pd v k.succ a w)
        + u w * pd (pd v k.succ a) k.succ a w := by
    intro a
    have e : pd (fun y => u y * v y) k.succ a
        =ᶠ[𝓝 w] fun y => pd u k.succ a y * v y + u y * pd v k.succ a y := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact pd_mul (diffAt hU hu hy) (diffAt hU hv hy)
    have d1 := diffAt hU (pd_smoothOn hU hu k.succ a) hw
    have d2 := diffAt hU (pd_smoothOn hU hv k.succ a) hw
    have du := diffAt hU hu hw
    have dv := diffAt hU hv hw
    rw [pd_congr e, pd_add (F := fun y => pd u k.succ a y * v y)
      (G := fun y => u y * pd v k.succ a y) (d1.mul dv) (du.mul d2), pd_mul d1 dv, pd_mul du d2]
    ring
  simp only [t, Fin.sum_univ_three]
  ring

/-- `Δ_ω` of a constant multiple. -/
theorem lapw_const_mul (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hw : w ∈ U) (c : ℝ) :
    lapw (fun y => c * u y) w = c * lapw u w := by
  unfold lapw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have t : ∀ a : Fin 3, pd (pd (fun y => c * u y) k.succ a) k.succ a w
      = c * pd (pd u k.succ a) k.succ a w := by
    intro a
    have e : pd (fun y => c * u y) k.succ a =ᶠ[𝓝 w] fun y => c * pd u k.succ a y := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact pd_const_mul c (diffAt hU hu hy)
    rw [pd_congr e, pd_const_mul c (diffAt hU (pd_smoothOn hU hu _ _) hw)]
  simp only [t, Fin.sum_univ_three]
  ring

end Results.Wall.Wts
