import Results.Exchange.Upper.Lip

/-! Product and chain rules for `lapR`, and bounds for first and second derivatives. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

/-- The coordinate direction `b` of electron `j`. -/
def dir (j : Fin n) (b : Fin 3) : Pos n := Pi.single j (EuclideanSpace.single b 1)

/-- The Laplacian as a sum of second directional derivatives. -/
theorem lapR_two (f : Pos n → ℝ) (x : Pos n) :
    lapR f x = ∑ j, ∑ b, fderiv ℝ (fderiv ℝ f) x (dir j b) (dir j b) := by
  unfold lapR dir
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ =>
    iteratedFDeriv_two_apply f x _

/-- Differentiability near the point. -/
theorem ev_diff {f : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [hf.eventually (by simp)] with y hy
  exact hy.differentiableAt two_ne_zero

/-- The derivative is differentiable. -/
theorem diff_fderiv {f : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- The Laplacian is local. -/
theorem lapR_congr {f g : Pos n → ℝ} {x : Pos n} (h : f =ᶠ[𝓝 x] g) : lapR f x = lapR g x := by
  rw [lapR_two, lapR_two, h.fderiv.fderiv_eq]

/-- Laplacian of a constant. -/
theorem lapR_const (c : ℝ) (x : Pos n) : lapR (fun _ => c) x = 0 := by
  have e : fderiv ℝ (fun _ : Pos n => c) = fun _ => 0 := by
    funext y; simp
  rw [lapR_two, e]
  simp

/-- Laplacian of a sum. -/
theorem lapR_add {f g : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : lapR (fun y => f y + g y) x = lapR f x + lapR g x := by
  have e : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [ev_diff hf, ev_diff hg] with y h1 h2
    exact fderiv_fun_add h1 h2
  rw [lapR_two, lapR_two, lapR_two, e.fderiv_eq,
    fderiv_fun_add (diff_fderiv hf) (diff_fderiv hg)]
  simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib]

/-- Laplacian of a product. -/
theorem lapR_mul {f g : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    lapR (fun y => f y * g y) x = f x * lapR g x + g x * lapR f x
      + 2 * ∑ j, ∑ b, fderiv ℝ f x (dir j b) * fderiv ℝ g x (dir j b) := by
  have e : fderiv ℝ (fun y => f y * g y)
      =ᶠ[𝓝 x] fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [ev_diff hf, ev_diff hg] with y h1 h2
    exact fderiv_fun_mul h1 h2
  have d := ((hf.differentiableAt two_ne_zero).hasFDerivAt.smul (diff_fderiv hg).hasFDerivAt).add
    ((hg.differentiableAt two_ne_zero).hasFDerivAt.smul (diff_fderiv hf).hasFDerivAt)
  have d' : HasFDerivAt (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) _ x := d
  rw [lapR_two, lapR_two, lapR_two, e.fderiv_eq, d'.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Laplacian of a constant multiple. -/
theorem lapR_const_mul {f : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    lapR (fun y => c * f y) x = c * lapR f x := by
  rw [lapR_mul contDiffAt_const hf, lapR_const]
  simp

/-- Laplacian of a composition. -/
theorem lapR_comp {s : ℝ → ℝ} {f : Pos n → ℝ} {x : Pos n} (hs : ContDiffAt ℝ 2 s (f x))
    (hf : ContDiffAt ℝ 2 f x) :
    lapR (fun y => s (f y)) x = deriv s (f x) * lapR f x
      + deriv (deriv s) (f x) * ∑ j, ∑ b, fderiv ℝ f x (dir j b) ^ 2 := by
  have hsd : ∀ᶠ t in 𝓝 (f x), DifferentiableAt ℝ s t := by
    filter_upwards [hs.eventually (by simp)] with t ht
    exact ht.differentiableAt two_ne_zero
  have e : fderiv ℝ (fun y => s (f y)) =ᶠ[𝓝 x] fun y => deriv s (f y) • fderiv ℝ f y := by
    filter_upwards [ev_diff hf, hf.continuousAt.eventually hsd] with y h1 h2
    exact (h2.hasDerivAt.comp_hasFDerivAt y h1.hasFDerivAt).fderiv
  have h2 : DifferentiableAt ℝ (deriv s) (f x) := by
    have h := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have e' : deriv s = fun t => (fderiv ℝ s t) 1 := by
      funext t; exact (fderiv_apply_one_eq_deriv).symm
    rw [e']
    exact h.clm_apply (differentiableAt_const _)
  have d := ((h2.hasDerivAt.comp_hasFDerivAt x (hf.differentiableAt two_ne_zero).hasFDerivAt).smul
    (diff_fderiv hf).hasFDerivAt)
  have d' : HasFDerivAt (fun y => deriv s (f y) • fderiv ℝ f y) _ x := d
  rw [lapR_two, lapR_two, e.fderiv_eq, d'.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum, Function.comp]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### Bounds -/

/-- The `ℓ¹` size of the gradient. -/
def N1 (f : Pos n → ℝ) (x : Pos n) : ℝ := ∑ j, ∑ b, |fderiv ℝ f x (dir j b)|

/-- The gradient norm is nonnegative. -/
theorem N1_nonneg (f : Pos n → ℝ) (x : Pos n) : 0 ≤ N1 f x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- One partial derivative is bounded by the gradient norm. -/
theorem abs_le_N1 (f : Pos n → ℝ) (x : Pos n) (j : Fin n) (b : Fin 3) :
    |fderiv ℝ f x (dir j b)| ≤ N1 f x :=
  le_trans (Finset.single_le_sum (f := fun c => |fderiv ℝ f x (dir j c)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
    (Finset.single_le_sum (f := fun i => ∑ c, |fderiv ℝ f x (dir i c)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))

/-- Pairing of two gradients. -/
theorem sum_mul_le_N1 {f : Pos n → ℝ} {x : Pos n} {h : Fin n → Fin 3 → ℝ} {M : ℝ}
    (hM : ∀ j b, |h j b| ≤ M) :
    |∑ j, ∑ b, h j b * fderiv ℝ f x (dir j b)| ≤ M * N1 f x := by
  unfold N1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hM j b) (abs_nonneg _)

/-- Sum of squares of partial derivatives. -/
theorem sum_sq_le_N1 (f : Pos n → ℝ) (x : Pos n) :
    ∑ j, ∑ b, fderiv ℝ f x (dir j b) ^ 2 ≤ N1 f x ^ 2 := by
  have h := sum_mul_le_N1 (f := f) (x := x) (h := fun j b => fderiv ℝ f x (dir j b))
    (M := N1 f x) (fun j b => abs_le_N1 f x j b)
  simp only [← pow_two] at h
  exact (le_abs_self _).trans h

/-- `f` is `C²` at `x` with `|∇f|₁ ≤ g` and `|Δf| ≤ l`. -/
structure Jt (f : Pos n → ℝ) (x : Pos n) (g l : ℝ) : Prop where
  cd : ContDiffAt ℝ 2 f x
  n1 : N1 f x ≤ g
  lp : |lapR f x| ≤ l

/-- The gradient bound is nonnegative. -/
theorem Jt.g_nonneg {f : Pos n → ℝ} {x : Pos n} {g l : ℝ} (h : Jt f x g l) : 0 ≤ g :=
  (N1_nonneg f x).trans h.n1

/-- The Laplacian bound is nonnegative. -/
theorem Jt.l_nonneg {f : Pos n → ℝ} {x : Pos n} {g l : ℝ} (h : Jt f x g l) : 0 ≤ l :=
  (abs_nonneg _).trans h.lp

/-- Weakening of the bounds. -/
theorem Jt.mono {f : Pos n → ℝ} {x : Pos n} {g l g' l' : ℝ} (h : Jt f x g l) (hg : g ≤ g')
    (hl : l ≤ l') : Jt f x g' l' :=
  ⟨h.cd, h.n1.trans hg, h.lp.trans hl⟩

/-- Bounds for a constant. -/
theorem jt_const (c : ℝ) (x : Pos n) : Jt (fun _ => c) x 0 0 := by
  refine ⟨contDiffAt_const, le_of_eq ?_, ?_⟩
  · simp [N1]
  · rw [lapR_const, abs_zero]

/-- Bounds for a sum. -/
theorem Jt.add {f f' : Pos n → ℝ} {x : Pos n} {g l g' l' : ℝ} (h : Jt f x g l)
    (h' : Jt f' x g' l') : Jt (fun y => f y + f' y) x (g + g') (l + l') := by
  refine ⟨h.cd.add h'.cd, ?_, ?_⟩
  · have e : fderiv ℝ (fun y => f y + f' y) x = fderiv ℝ f x + fderiv ℝ f' x :=
      fderiv_fun_add (h.cd.differentiableAt two_ne_zero) (h'.cd.differentiableAt two_ne_zero)
    refine le_trans ?_ (add_le_add h.n1 h'.n1)
    unfold N1
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => abs_add_le _ _
  · rw [lapR_add h.cd h'.cd]
    exact (abs_add_le _ _).trans (add_le_add h.lp h'.lp)

/-- Bounds for a constant multiple. -/
theorem Jt.const_mul {f : Pos n → ℝ} {x : Pos n} {g l : ℝ} (h : Jt f x g l) (c : ℝ) :
    Jt (fun y => c * f y) x (|c| * g) (|c| * l) := by
  refine ⟨contDiffAt_const.mul h.cd, ?_, ?_⟩
  · have e : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
      fderiv_const_mul (h.cd.differentiableAt two_ne_zero) c
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.n1 (abs_nonneg c))
    unfold N1
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [abs_mul]
  · rw [lapR_const_mul h.cd, abs_mul]
    exact mul_le_mul_of_nonneg_left h.lp (abs_nonneg _)

/-- A factor of the cut-off: values in `[0, 1]` and bounded derivatives. -/
structure Bp (f : Pos n → ℝ) (x : Pos n) (g l : ℝ) : Prop extends Jt f x g l where
  h0 : 0 ≤ f x
  h1 : f x ≤ 1

/-- Bounds for a product of factors. -/
theorem Bp.mul {f f' : Pos n → ℝ} {x : Pos n} {g l g' l' : ℝ} (h : Bp f x g l)
    (h' : Bp f' x g' l') : Bp (fun y => f y * f' y) x (g + g') (l + l' + 2 * g * g') := by
  have hf : |f x| ≤ 1 := by rw [abs_of_nonneg h.h0]; exact h.h1
  have hf' : |f' x| ≤ 1 := by rw [abs_of_nonneg h'.h0]; exact h'.h1
  have hg := h.toJt.g_nonneg
  have hl := h.toJt.l_nonneg
  have hl' := h'.toJt.l_nonneg
  refine ⟨⟨h.cd.mul h'.cd, ?_, ?_⟩, mul_nonneg h.h0 h'.h0, by nlinarith [h.h0, h.h1, h'.h0, h'.h1]⟩
  · have e : fderiv ℝ (fun y => f y * f' y) x = f x • fderiv ℝ f' x + f' x • fderiv ℝ f x :=
      fderiv_fun_mul (h.cd.differentiableAt two_ne_zero) (h'.cd.differentiableAt two_ne_zero)
    refine le_trans ?_ (add_le_add h.n1 h'.n1)
    unfold N1
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_comm (|fderiv ℝ f x (dir j b)|)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hf)
      (mul_le_of_le_one_left (abs_nonneg _) hf')
  · rw [lapR_mul h.cd h'.cd]
    have c : |∑ j, ∑ b, fderiv ℝ f x (dir j b) * fderiv ℝ f' x (dir j b)| ≤ g * g' :=
      (sum_mul_le_N1 (fun j b => (abs_le_N1 f x j b).trans h.n1)).trans
        (mul_le_mul_of_nonneg_left h'.n1 hg)
    have a1 : |f x * lapR f' x| ≤ l' := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans h'.lp
    have a2 : |f' x * lapR f x| ≤ l := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hf').trans h.lp
    have a3 : |2 * ∑ j, ∑ b, fderiv ℝ f x (dir j b) * fderiv ℝ f' x (dir j b)|
        ≤ 2 * g * g' := by
      rw [abs_mul, abs_two, mul_assoc]; exact mul_le_mul_of_nonneg_left c zero_le_two
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3).trans (le_of_eq (by ring))

/-- Bounds for a finite product of factors. -/
theorem bp_prod {ι : Type*} (s : Finset ι) {f : ι → Pos n → ℝ} {x : Pos n} {g l : ι → ℝ}
    (h : ∀ i ∈ s, Bp (f i) x (g i) (l i)) :
    Bp (fun y => ∏ i ∈ s, f i y) x (∑ i ∈ s, g i) (∑ i ∈ s, l i + (∑ i ∈ s, g i) ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨(jt_const 1 x).mono le_rfl (by simp), zero_le_one, le_rfl⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have a := h i (Finset.mem_insert_self _ _)
    have b := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have c := a.mul b
    refine ⟨c.toJt.mono le_rfl ?_, c.h0, c.h1⟩
    nlinarith [sq_nonneg (g i)]

end Results.Exchange.Up
