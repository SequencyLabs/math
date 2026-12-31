import Results.Exchange.OneElectron.Step
import Results.Exchange.Calculus

/-! Package B13, helpers: calculus of (value, gradient, Laplacian) at a point of `ℝ³`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

/-- `f` is `C²` at `y` with gradient `g` and Laplacian `l`. -/
structure Jet (f : E3 → ℝ) (y g : E3) (l : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f y
  grad : HasGradientAt f g y
  lap : Laplacian.laplacian f y = l

variable {f h : E3 → ℝ} {y g g' : E3} {l l' : ℝ}

/-- The gradient of a jet. -/
theorem Jet.gradient_eq (hf : Jet f y g l) : gradient f y = g := hf.grad.gradient

/-- Change of the values of `g` and `l`. -/
theorem Jet.of_eq (hf : Jet f y g l) (hg : g = g') (hl : l = l') : Jet f y g' l' := by
  subst hg; subst hl; exact hf

/-- Locally equal functions. -/
theorem Jet.congr (hf : Jet f y g l) (e : h =ᶠ[𝓝 y] f) : Jet h y g l := by
  refine ⟨hf.smooth.congr_of_eventuallyEq e, ?_, ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    exact hf.grad.hasFDerivAt.congr_of_eventuallyEq e
  · rw [← hf.lap]
    exact (InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds

/-- Sum. -/
theorem Jet.add (hf : Jet f y g l) (hh : Jet h y g' l') :
    Jet (fun z => f z + h z) y (g + g') (l + l') := by
  refine ⟨hf.smooth.add hh.smooth, ?_, ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hf.grad.hasFDerivAt.add hh.grad.hasFDerivAt
  · rw [← hf.lap, ← hh.lap]
    exact hf.smooth.laplacian_add hh.smooth

/-- Affine functions. -/
theorem jet_affine (u c : E3) (k : ℝ) (y : E3) : Jet (fun z => ⟪u, z - c⟫ + k) y u 0 := by
  have hd : ∀ z : E3, HasFDerivAt (fun z => ⟪u, z - c⟫ + k) (innerSL ℝ u) z := by
    intro z
    have := ((innerSL ℝ u).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)).add_const k
    exact this
  have hsm : ContDiffAt ℝ 2 (fun z => ⟪u, z - c⟫ + k) y :=
    ((innerSL ℝ u).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)).add
      contDiffAt_const
  refine ⟨hsm, ?_, ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    exact hd y
  · have e : fderiv ℝ (fun z => ⟪u, z - c⟫ + k) = fun _ => innerSL ℝ u :=
      funext fun z => (hd z).fderiv
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [iteratedFDeriv_two_apply, e, fderiv_const_apply]
    rfl

/-- Constants. -/
theorem jet_const (k : ℝ) (y : E3) : Jet (fun _ => k) y 0 0 :=
  (jet_affine 0 0 k y).congr (Eventually.of_forall fun z => by simp)

/-- Chain rule. -/
theorem Jet.comp {k : ℝ → ℝ} {k1 k2 : ℝ} (hf : Jet f y g l) (hk : D2 k (f y) k1 k2) :
    Jet (fun z => k (f z)) y (k1 • g) (k1 * l + k2 * ‖g‖ ^ 2) := by
  have hsm : ContDiffAt ℝ 2 (fun z => k (f z)) y := hk.smooth.comp y hf.smooth
  have h := comp_E3 (k := k) (g := f) (y := y) hk.smooth hf.smooth
  rw [hf.gradient_eq, hk.d1, hk.d2, hf.lap] at h
  refine ⟨hsm, ?_, h.2⟩
  rw [← h.1]
  exact (hsm.differentiableAt two_ne_zero).hasGradientAt

/-- `D2` of a multiple of the identity. -/
theorem d2_mul (c x : ℝ) : D2 (fun t => c * t) x c 0 :=
  D2.of_open (k := fun t => c * t) (k1 := fun _ => c) (k2 := fun _ => 0) isOpen_univ
    (fun t _ => ((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c))
    (fun t _ => hasDerivAt_const t c) continuousOn_const (mem_univ x)

/-- `D2` of the square. -/
theorem d2_sq (x : ℝ) : D2 (fun t => t ^ 2) x (2 * x) 2 :=
  D2.of_open (k := fun t => t ^ 2) (k1 := fun t => 2 * t) (k2 := fun _ => 2) isOpen_univ
    (fun t _ => (hasDerivAt_pow 2 t).congr_deriv (by push_cast; ring))
    (fun t _ => ((hasDerivAt_id t).const_mul 2).congr_deriv (mul_one 2))
    continuousOn_const (mem_univ x)

/-- Multiple by a constant. -/
theorem Jet.const_mul (hf : Jet f y g l) (c : ℝ) :
    Jet (fun z => c * f z) y (c • g) (c * l) :=
  (hf.comp (d2_mul c (f y))).of_eq rfl (by ring)

/-- Product rule. -/
theorem Jet.mul (hf : Jet f y g l) (hh : Jet h y g' l') :
    Jet (fun z => f z * h z) y (h y • g + f y • g') (h y * l + f y * l' + 2 * ⟪g, g'⟫) := by
  have h1 := (hf.add hh).comp (d2_sq (f y + h y))
  have h2 := (hf.comp (d2_sq (f y))).const_mul (-1)
  have h3 := (hh.comp (d2_sq (h y))).const_mul (-1)
  have H := ((h1.add h2).add h3).const_mul (1 / 2)
  refine (H.congr (Eventually.of_forall fun z => ?_)).of_eq ?_ ?_
  · ring
  · module
  · rw [norm_add_sq_real]; ring

/-- The unit vector from `c` to `y`. -/
def nv (c y : E3) : E3 := ‖y - c‖⁻¹ • (y - c)

/-- The unit vector has norm one. -/
theorem norm_nv {c y : E3} (hy : y ≠ c) : ‖nv c y‖ = 1 := by
  have : ‖y - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  rw [nv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]

/-- Radial functions. -/
theorem jet_radial {k : ℝ → ℝ} {c y : E3} {k1 k2 : ℝ} (hy : y ≠ c) (hk : D2 k ‖y - c‖ k1 k2) :
    Jet (fun z => k ‖z - c‖) y (k1 • nv c y) (k2 + 2 * k1 / ‖y - c‖) := by
  have h := radial (c := c) (y := y) (g := k) hy hk.smooth
  rw [hk.d1, hk.d2] at h
  have hsm : ContDiffAt ℝ 2 (fun z => k ‖z - c‖) y :=
    hk.smooth.comp y ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy))
  refine ⟨hsm, ?_, h.2⟩
  have e : k1 • nv c y = gradient (fun z => k ‖z - c‖) y := by
    rw [h.1, nv, smul_smul, div_eq_mul_inv]
  rw [e]
  exact (hsm.differentiableAt two_ne_zero).hasGradientAt

/-- The distance to a point. -/
theorem jet_dist {c y : E3} (hy : y ≠ c) :
    Jet (fun z => ‖z - c‖) y (nv c y) (2 / ‖y - c‖) := by
  have : D2 (fun t => 1 * t) ‖y - c‖ 1 0 := d2_mul 1 _
  refine ((jet_radial hy this).congr (Eventually.of_forall fun z => ?_)).of_eq (one_smul _ _)
    (by ring)
  ring

/-- Finite sums. -/
theorem jet_sum {ι : Type*} (J : Finset ι) {f : ι → E3 → ℝ} {y : E3} {g : ι → E3} {l : ι → ℝ}
    (h : ∀ j ∈ J, Jet (f j) y (g j) (l j)) :
    Jet (fun z => ∑ j ∈ J, f j z) y (∑ j ∈ J, g j) (∑ j ∈ J, l j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using jet_const 0 y
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### The expression `⟨n, g⟩ - l/2 - |g|²/2` -/

/-- `n·g - ½l - ½|g|²`. -/
def Lq (n g : E3) (l : ℝ) : ℝ := ⟪n, g⟫ - 1 / 2 * l - 1 / 2 * ‖g‖ ^ 2

/-- `Lq` of a sum of two. -/
theorem Lq_add (n g h : E3) (l m : ℝ) : Lq n (g + h) (l + m) = Lq n g l + Lq n h m - ⟪g, h⟫ := by
  unfold Lq
  rw [inner_add_right, norm_add_sq_real]; ring

/-- `Lq` of a finite sum. -/
theorem Lq_sum {ι : Type*} [DecidableEq ι] (J : Finset ι) (n : E3) (g : ι → E3) (l : ι → ℝ) :
    Lq n (∑ j ∈ J, g j) (∑ j ∈ J, l j)
      = ∑ j ∈ J, Lq n (g j) (l j) - 1 / 2 * ∑ j ∈ J, ∑ k ∈ J.erase j, ⟪g j, g k⟫ := by
  have e : ∀ j ∈ J, ∑ k ∈ J.erase j, ⟪g j, g k⟫ = ⟪g j, ∑ k ∈ J, g k⟫ - ‖g j‖ ^ 2 := by
    intro j hj
    rw [inner_sum, ← Finset.sum_erase_add J _ hj, real_inner_self_eq_norm_sq]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← sum_inner, real_inner_self_eq_norm_sq]
  unfold Lq
  rw [inner_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- Assembly of the bounds for a sum of at most two one-nucleus parts and a radial part. -/
theorem assemble {ι : Type*} [DecidableEq ι] (J : Finset ι) (hJ : J.card ≤ 2) (n h : E3)
    (g : ι → E3) (l M b S : ι → ℝ) (lh P0 : ℝ) (hP : 0 ≤ P0) (hb : ∀ j ∈ J, 0 ≤ b j)
    (hL : ∀ j ∈ J, -M j + b j / 2 ≤ Lq n (g j) (l j))
    (hpair : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ⟪g j, g k⟫ ≤ P0 + (b j + b k) / 8)
    (hS : ∀ j ∈ J, ⟪g j, h⟫ ≤ S j + b j / 4) :
    Lq n h lh - ∑ j ∈ J, (M j + S j) - P0
      ≤ Lq n (∑ j ∈ J, g j + h) (∑ j ∈ J, l j + lh) := by
  rw [Lq_add, Lq_sum, sum_inner]
  have h1 := Finset.sum_le_sum hL
  have h2 := Finset.sum_le_sum hS
  have h3 : ∑ j ∈ J, ∑ k ∈ J.erase j, ⟪g j, g k⟫ ≤ 2 * P0 + ∑ j ∈ J, b j / 4 := by
    have h4 : ∑ j ∈ J, ∑ k ∈ J.erase j, ⟪g j, g k⟫
        ≤ ∑ j ∈ J, ∑ k ∈ J.erase j, (P0 + (b j + b k) / 8) := by
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
      exact hpair j hj k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
    refine h4.trans ?_
    have hc : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 := by omega
    rcases hc with hc | hc | hc
    · rw [Finset.card_eq_zero] at hc; subst hc; simpa using hP
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
      have := hb a (by simp)
      simp; linarith
    · obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 hc
      have e1 : ({a, c} : Finset ι).erase a = {c} := by
        rw [Finset.erase_insert (by simpa using hac)]
      have e2 : ({a, c} : Finset ι).erase c = {a} := by
        rw [Finset.pair_comm, Finset.erase_insert (by simpa using hac.symm)]
      rw [Finset.sum_pair hac, Finset.sum_pair hac, e1, e2, Finset.sum_singleton,
        Finset.sum_singleton]
      linarith
  have h5 := Finset.sum_nonneg hb
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div] at h1 h2 h3 ⊢
  linarith

end Results.Exchange.OneE
