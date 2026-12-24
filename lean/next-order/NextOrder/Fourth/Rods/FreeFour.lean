module

public import NextOrder.Short.FreePosition

/-!
# Taylor's formula of order 4 for the potential

* `R2.taylor_four`: `F(x+z)` up to the terms with the third derivatives, remainder `B₄|z|⁴`, for `F`
  in a class `CbB 1 B`;
* `R2.free_four`: the same formula for `U(y) - U(x)` on the vectors `E_s pt f` of the free evolution
  (`Short/FreePosition`, where the orders 1, 2, 3 are).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder.Fourth.Rods.R2

open NextOrder.Op NextOrder.Op.Free

variable {d : ℕ} {B B' : ℕ → ℝ}

/-! ## The formula for functions -/

/-- The derivative in the direction `z`, as a sum of partial derivatives. -/
def dirD (F : Pos d → ℝ) (z : Pos d) (y : Pos d) : ℝ := ∑ k, pd k F y * z k

theorem cbB_dirD {F : Pos d → ℝ} (hF : CbB 1 B F) (z : Pos d) :
    CbB 1 (fun n => B (n + 1) * ‖z‖) (dirD F z) := by
  let L : (Pos d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.smooth.fderiv_right (by simp)
  have e : dirD F z = L ∘ fderiv ℝ F := funext fun y => (Op.fderiv_eq_sum F y z).symm
  have hL : ‖L‖ ≤ ‖z‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => by
    rw [mul_comm]; exact f.le_opNorm z
  refine ⟨by rw [e]; exact L.contDiff.comp h1, fun n x => ?_⟩
  have h2 := L.norm_iteratedFDeriv_comp_left (h1.contDiffAt (x := x)) (n := n) (N := ∞)
    (by exact_mod_cast le_top)
  rw [← e, norm_iteratedFDeriv_fderiv] at h2
  rw [one_pow, one_mul, mul_comm]
  exact h2.trans (mul_le_mul hL (hF.norm_iteratedFDeriv_le _ x) (norm_nonneg _) (norm_nonneg _))

theorem pd_sum_mul {G : Fin d → Pos d → ℝ} (hG : ∀ k, Differentiable ℝ (G k)) (z : Pos d)
    (l : Fin d) : pd l (fun y => ∑ k, G k y * z k) = fun y => ∑ k, pd l (G k) y * z k := by
  funext y
  have h1 : HasFDerivAt (fun y => ∑ k, G k y * z k) (∑ k, z k • fderiv ℝ (G k) y) y :=
    HasFDerivAt.fun_sum fun k _ => (hG k y).hasFDerivAt.mul_const _
  rw [pd, h1.fderiv, sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_apply, smul_eq_mul, mul_comm]; rfl

/-- **Taylor's formula of order 4** in a class of functions with bounded derivatives. -/
theorem taylor_four {F : Pos d → ℝ} (hF : CbB 1 B F) (x z : Pos d) :
    |F (x + z) - F x - ∑ j, pd j F x * z j - 1 / 2 * ∑ j, ∑ l, pd j (pd l F) x * z j * z l -
      1 / 6 * ∑ j, ∑ l, ∑ k, pd j (pd l (pd k F)) x * z j * z l * z k| ≤ B 4 * ‖z‖ ^ 4 := by
  set g := dirD F z with hg
  have g1 : ∀ l, pd l g = fun y => ∑ k, pd l (pd k F) y * z k :=
    pd_sum_mul (fun k => (hF.pd_one k).differentiable) z
  have g2 : ∀ j l, pd j (pd l g) = fun y => ∑ k, pd j (pd l (pd k F)) y * z k := fun j l => by
    rw [g1]; exact pd_sum_mul (fun k => (hF.pd_pd l k).differentiable) z j
  set L := ∑ j, pd j F x * z j
  set Q := ∑ j, ∑ l, pd j (pd l F) x * z j * z l with hQ
  set R := ∑ j, ∑ l, ∑ k, pd j (pd l (pd k F)) x * z j * z l * z k with hR
  have eL : g x = L := rfl
  have eQ : ∑ j, pd j g x * z j = Q := by
    simp only [g1, Finset.sum_mul, hQ]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have eR : ∑ j, ∑ l, pd j (pd l g) x * z j * z l = R := by
    simp only [g2, Finset.sum_mul, hR]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => F (x + t • z) - t * L - t ^ 2 / 2 * Q - t ^ 3 / 6 * R)
      (g (x + t • z) - L - t * Q - t ^ 2 / 2 * R) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    have h2 := (hF.differentiable (x + t • z)).hasFDerivAt.comp_hasDerivAt t h1
    rw [Op.fderiv_eq_sum] at h2
    have h3 := (hasDerivAt_id' t).mul_const L
    have h4 := (((hasDerivAt_id' t).fun_pow 2).div_const 2).mul_const Q
    have h5 := (((hasDerivAt_id' t).fun_pow 3).div_const 6).mul_const R
    refine (((h2.fun_sub h3).fun_sub h4).fun_sub h5).congr_deriv ?_
    rw [hg, dirD]
    push_cast
    ring
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖g (x + t • z) - L - t * Q - t ^ 2 / 2 * R‖ ≤
      B 4 * ‖z‖ ^ 4 := by
    intro t ht
    have h1 := (cbB_dirD hF z).taylor_three x (t • z)
    have e1 : ∑ j, pd j g x * (t • z) j = t * Q := by
      rw [← eQ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : ∑ j, ∑ l, pd j (pd l g) x * (t • z) j * (t • z) l = t ^ 2 * R := by
      rw [← eR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hg, e1, e2, eL] at h1
    have h2 : ‖t • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h3 := hF.nonneg zero_le_one 4
    rw [Real.norm_eq_abs, show t ^ 2 / 2 * R = 1 / 2 * (t ^ 2 * R) by ring]
    calc _ ≤ B 4 * ‖z‖ * ‖t • z‖ ^ 3 := h1
      _ ≤ B 4 * ‖z‖ * ‖z‖ ^ 3 := by gcongr
      _ = _ := by ring
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun t _ => (hd t).hasDerivWithinAt) hb (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [Real.norm_eq_abs]
  congr 1
  ring

/-! ## The formula along the free evolution -/

/-- `v` is the product of the real function `c` and `w`. -/
def Rep (w v : L2 d) (c : Pos d → ℝ) : Prop := ∀ᵐ y, v y = (c y : ℂ) * w y

namespace Rep

variable {w v v' : L2 d} {c c' : Pos d → ℝ}

theorem sub (h : Rep w v c) (h' : Rep w v' c') : Rep w (v - v') fun y => c y - c' y := by
  filter_upwards [h, h', Lp.coeFn_sub v v'] with y h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2]; push_cast; ring

theorem smul (h : Rep w v c) (z : ℂ) (a : ℝ) (hz : z = a) : Rep w (z • v) fun y => a * c y := by
  filter_upwards [h, Lp.coeFn_smul z v] with y h1 h2
  rw [h2, Pi.smul_apply, h1, smul_eq_mul, hz]; push_cast; ring

theorem sum {ι : Type*} [Fintype ι] {v : ι → L2 d} {c : ι → Pos d → ℝ}
    (h : ∀ i, Rep w (v i) (c i)) : Rep w (∑ i, v i) fun y => ∑ i, c i y := by
  filter_upwards [ae_all_iff.2 h, Lp.coeFn_finsetSum Finset.univ v] with y h1 h2
  rw [h2, Finset.sum_apply, ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h1 i

end Rep

/-- Taylor's formula of order 4 along the free evolution. -/
theorem free_four {m U : Pos d → ℝ} {h : ℝ} (hh : 0 < h) (hm : CbB 1 B m) (hU : CbB 1 B' U)
    (s : ℝ) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    ‖opX (fun y => U y - U x) (prop (ham h m fun _ => U x) s (pt h x f)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • prop (ham h m fun _ => U x) s (pt h x (Yj m s j f)) -
      (h ^ 2 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) •
        prop (ham h m fun _ => U x) s (pt h x (Yj m s j (Yj m s l f))) -
      (h ^ 3 / 6 : ℂ) • ∑ j, ∑ l, ∑ k, (pd j (pd l (pd k U)) x : ℂ) •
        prop (ham h m fun _ => U x) s (pt h x (Yj m s j (Yj m s l (Yj m s k f))))‖ ≤
      B' 4 * h ^ 4 * ∑ j, ∑ l, ‖pt h x (Yj m s j (Yj m s j (Yj m s l (Yj m s l f))))‖ := by
  have hE := norm_prop_apply (isSelfAdjoint_ham h m fun _ => U x) s
  simp only [← hE (pt h x (Yj _ _ _ (Yj _ _ _ (Yj _ _ _ (Yj _ _ _ _)))))]
  have h4 := hU.nonneg zero_le_one 4
  rw [← Fintype.sum_prod_type' (f := fun j l =>
    ‖prop (ham h m fun _ => U x) s (pt h x (Yj m s j (Yj m s j (Yj m s l (Yj m s l f)))))‖)]
  refine norm_le_sum_of_ae (by positivity) ?_
  set E := prop (ham h m fun _ => U x) s
  set w := E (pt h x f)
  let q : Fin d → Pos d → ℝ := fun j y => (y j - x j) / h
  have r1 : ∀ (f' : 𝓢(Pos d, ℂ)) (c : Pos d → ℝ) (j : Fin d), Rep w (E (pt h x f')) c →
      Rep w (E (pt h x (Yj m s j f'))) fun y => q j y * c y := fun f' c j hc => by
    filter_upwards [hc, rel_free_ae hh hm (U x) s x j f'] with y h1 h2
    rw [ofReal_mul, mul_assoc, ← h1]; exact h2
  have r0 : Rep w (E (pt h x f)) fun _ => 1 := .of_forall fun y => by
    rw [ofReal_one, one_mul]
  have rY : ∀ j, Rep w (E (pt h x (Yj m s j f))) _ := fun j => r1 _ _ j r0
  have rYY : ∀ j l, Rep w (E (pt h x (Yj m s j (Yj m s l f)))) _ := fun j l => r1 _ _ j (rY l)
  have rYYY : ∀ j l k, Rep w (E (pt h x (Yj m s j (Yj m s l (Yj m s k f))))) _ :=
    fun j l k => r1 _ _ j (rYY l k)
  have rA : Rep w (opX (fun y => U y - U x) w) fun y => U y - U x :=
    opX_ae (hU.sub_const zero_le_one (U x)) w
  have key := ((rA.sub ((Rep.sum fun j => (rY j).smul _ (pd j U x) rfl).smul (h : ℂ) h rfl)).sub
    ((Rep.sum fun j => Rep.sum fun l => (rYY j l).smul _ (pd j (pd l U) x) rfl).smul
      (h ^ 2 / 2 : ℂ) (h ^ 2 / 2) (by push_cast; rfl))).sub
    ((Rep.sum fun j => Rep.sum fun l => Rep.sum fun k =>
      (rYYY j l k).smul _ (pd j (pd l (pd k U)) x) rfl).smul
      (h ^ 3 / 6 : ℂ) (h ^ 3 / 6) (by push_cast; rfl))
  filter_upwards [key, ae_all_iff.2 fun p : Fin d × Fin d => r1 _ _ p.1 (rYYY p.1 p.2 p.2)]
    with y h1 h2
  simp only [mul_one] at h1 h2
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.sum_congr rfl fun p _ =>
    congrArg norm (h2 p)]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h5 := taylor_four hU x (y - x)
  rw [add_sub_cancel] at h5
  have hc : ∀ j, (y - x) j = h * q j y := sub_coord hh x y
  have e1 : ‖y - x‖ ^ 4 = h ^ 4 * ∑ p : Fin d × Fin d, |q p.1 y| ^ 2 * |q p.2 y| ^ 2 := by
    rw [Fintype.sum_prod_type' (f := fun j l => |q j y| ^ 2 * |q l y| ^ 2),
      ← Finset.sum_mul_sum, show ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 by ring, norm_sub_sq hh]
    ring
  rw [e1] at h5
  simp only [hc] at h5
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
  · congr 1
    simp only [Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun k _ => by ring
  · rw [← mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring

end NextOrder.Fourth.Rods.R2
