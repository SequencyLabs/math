import Results.Wall.Defs

/-! Rules for the partial derivative `pd` (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Carl

variable {m : ℕ} {f g : Pos m → ℝ} {z : Pos m} {j : Fin m} {a : Fin 3}

/-- Partial derivatives depend only on the germ. -/
theorem pd_congr (h : f =ᶠ[𝓝 z] g) : pd f j a z = pd g j a z := by
  unfold pd
  rw [h.fderiv_eq]

/-- Product rule. -/
theorem pd_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pd (fun y => f y * g y) j a z = pd f j a z * g z + f z * pd g j a z := by
  unfold pd
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Difference rule. -/
theorem pd_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pd (fun y => f y - g y) j a z = pd f j a z - pd g j a z := by
  unfold pd
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

/-- Constant factor rule. -/
theorem pd_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    pd (fun y => c * f y) j a z = c * pd f j a z := by
  unfold pd
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  rfl

/-- Chain rule for the exponential. -/
theorem pd_exp (hf : DifferentiableAt ℝ f z) :
    pd (fun y => Real.exp (f y)) j a z = Real.exp (f z) * pd f j a z := by
  unfold pd
  rw [hf.hasFDerivAt.exp.fderiv]
  rfl

/-- Chain rule for the inverse. -/
theorem pd_inv (hf : DifferentiableAt ℝ f z) (h : f z ≠ 0) :
    pd (fun y => (f y)⁻¹) j a z = -pd f j a z / f z ^ 2 := by
  unfold pd
  have := (hasDerivAt_inv h).comp_hasFDerivAt z hf.hasFDerivAt
  rw [show (fun y => (f y)⁻¹) = Inv.inv ∘ f from rfl, this.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Chain rule for the square root. -/
theorem pd_sqrt (hf : DifferentiableAt ℝ f z) (h : f z ≠ 0) :
    pd (fun y => √(f y)) j a z = pd f j a z / (2 * √(f z)) := by
  unfold pd
  rw [(hf.hasFDerivAt.sqrt h).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- `x = z 0` as a linear map. -/
def p0 (n : ℕ) : Pos (n + 2) →L[ℝ] E3 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0

/-- Derivative of `|x|²`. -/
theorem hasFDerivAt_normSq {n : ℕ} (z : Pos (n + 2)) :
    HasFDerivAt (fun y : Pos (n + 2) => ‖y 0‖ ^ 2) ((2 • innerSL ℝ (z 0)).comp (p0 n)) z := by
  have b : HasFDerivAt (fun y : Pos (n + 2) => y 0) (p0 n) z := (p0 n).hasFDerivAt
  exact (hasStrictFDerivAt_norm_sq (z 0)).hasFDerivAt.comp z b

/-- `|x|²` is differentiable. -/
theorem differentiableAt_normSq {n : ℕ} (z : Pos (n + 2)) :
    DifferentiableAt ℝ (fun y : Pos (n + 2) => ‖y 0‖ ^ 2) z :=
  (hasFDerivAt_normSq z).differentiableAt

/-- The derivative of `|x|²` is `2⟪x, v⟫`. -/
theorem fderiv_normSq {n : ℕ} (z v : Pos (n + 2)) :
    fderiv ℝ (fun y : Pos (n + 2) => ‖y 0‖ ^ 2) z v = 2 * inner ℝ (z 0) (v 0) := by
  rw [(hasFDerivAt_normSq z).fderiv]
  simp [p0, two_smul, two_mul]

/-- Partial derivatives of `|x|²`. -/
theorem pd_normSq {n : ℕ} (z : Pos (n + 2)) (j : Fin (n + 2)) (a : Fin 3) :
    pd (fun y => ‖y 0‖ ^ 2) j a z = if j = 0 then 2 * z 0 a else 0 := by
  unfold pd
  rw [fderiv_normSq]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, EuclideanSpace.inner_single_right]
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    simp

/-- Partial derivatives of a coordinate of `x`. -/
theorem pd_coord {n : ℕ} (z : Pos (n + 2)) (j : Fin (n + 2)) (a : Fin 3) :
    pd (fun y => y 0 a) j a z = if j = 0 then 1 else 0 := by
  have h : HasFDerivAt (fun y : Pos (n + 2) => y 0 a)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (p0 n)) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (p0 n)).hasFDerivAt
  unfold pd
  rw [h.fderiv]
  split_ifs with h
  · subst h
    simp [p0]
  · simp [p0, Pi.single_eq_of_ne (Ne.symm h)]

/-- A coordinate of `x` is differentiable. -/
theorem differentiableAt_coord {n : ℕ} (z : Pos (n + 2)) (a : Fin 3) :
    DifferentiableAt ℝ (fun y : Pos (n + 2) => y 0 a) z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (p0 n)).differentiableAt

/-- The components of the derivative of a vector field. -/
theorem fderiv_vec_apply {X : Pos m → Pos m} (hX : DifferentiableAt ℝ X z) (v : Pos m)
    (k : Fin m) (b : Fin 3) :
    fderiv ℝ X z v k b = fderiv ℝ (fun y => X y k b) z v := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) k)).hasFDerivAt.comp z
    hX.hasFDerivAt
  have h2 : HasFDerivAt (fun y => X y k b) (((EuclideanSpace.proj (𝕜 := ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) k)).comp (fderiv ℝ X z)) z := h
  rw [h2.fderiv]
  rfl

/-- The particle projection is differentiable. -/
theorem differentiableAt_vec {X : Pos m → Pos m} (hX : DifferentiableAt ℝ X z)
    (k : Fin m) (b : Fin 3) : DifferentiableAt ℝ (fun y => X y k b) z :=
  (((EuclideanSpace.proj (𝕜 := ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) k)).hasFDerivAt.comp z
    hX.hasFDerivAt).differentiableAt

/-- The divergence as a sum of partial derivatives. -/
theorem dvg_eq {X : Pos m → Pos m} (hX : DifferentiableAt ℝ X z) :
    dvg X z = ∑ j, ∑ a, pd (fun y => X y j a) j a z := by
  unfold dvg pd
  simp only [fderiv_vec_apply hX]

end Results.Wall.Carl
