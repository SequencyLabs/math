import Results.Wall.Moved.Basic

/-! Package A33: the pullback of antisymmetric functions by a motion is unitary. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin AntisymL2 L2Spin measurePreserving_comp_perm)

noncomputable section

namespace Results.Wall.MovedAux

variable {U : Set E3} {m g : E3 → E3} {n : ℕ}

/-- The pulled back components. -/
def pullS (hm : IsMotion U m) (a : Sec n) : L2Spin n :=
  WithLp.toLp 2 fun s => (memLp_pull hm (Lp.memLp ((a : L2Spin n) s))).toLp _

/-- The pulled back components as functions. -/
theorem pullS_ae (hm : IsMotion U m) (a : Sec n) (s : Spin n) :
    ∀ᵐ x, (pullS hm a s : Pos n → ℂ) x = ((pj m x : ℝ) : ℂ) * wf a s (pm m x) :=
  (memLp_pull hm (Lp.memLp ((a : L2Spin n) s))).coeFn_toLp

/-- The factor `pj` is symmetric. -/
theorem pj_perm (π : Equiv.Perm (Fin n)) (x : Pos n) : pj m (x ∘ π) = pj m x :=
  Equiv.prod_comp π fun i => jac m (x i)

/-- The pullback is antisymmetric. -/
theorem pullS_mem (hm : IsMotion U m) (a : Sec n) : pullS hm a ∈ AntisymL2 n := fun π s => by
  have h1 : ∀ᵐ x : Pos n, wf a (s ∘ π) (pm m x ∘ π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * wf a s (pm m x) := (qmp_pm hm).ae (a.2 π s)
  filter_upwards [pullS_ae hm a s, h1,
    (measurePreserving_comp_perm π).quasiMeasurePreserving.ae (pullS_ae hm a (s ∘ π))]
    with x h2 h3 h4
  have h5 : pm m (x ∘ π) = pm m x ∘ π := rfl
  rw [h4, h2, h5, pj_perm, h3]
  ring

/-- The pullback as an element of `Sec n`. -/
def pull (hm : IsMotion U m) (a : Sec n) : Sec n := ⟨pullS hm a, pullS_mem hm a⟩

/-- The pullback as a function. -/
theorem pull_ae (hm : IsMotion U m) (a : Sec n) (s : Spin n) :
    ∀ᵐ x, wf (pull hm a) s x = ((pj m x : ℝ) : ℂ) * wf a s (pm m x) := pullS_ae hm a s

/-- `moved` is the pullback. -/
theorem moved_eq (hm : IsMotion U m) (a : Sec n) : moved m a = pull hm a := by
  have hex : ∃ b : Sec n, ∀ s, ((b : L2Spin n) s : Pos n → ℂ) =ᵐ[volume] fun x =>
      ((∏ i, jac m (x i) : ℝ) : ℂ) * ((a : L2Spin n) s : Pos n → ℂ) (fun i => m (x i)) :=
    ⟨pull hm a, pull_ae hm a⟩
  have e : moved m a = hex.choose := by
    unfold moved
    exact dite_eq_left hex
  rw [e]
  refine Loc.sec_ext fun s => ?_
  filter_upwards [hex.choose_spec s, pull_ae hm a s] with x h1 h2
  rw [h2]
  exact h1

/-- `moved` as a function. -/
theorem moved_ae (hm : IsMotion U m) (a : Sec n) (s : Spin n) :
    ∀ᵐ x, wf (moved m a) s x = ((pj m x : ℝ) : ℂ) * wf a s (pm m x) := by
  rw [moved_eq hm]; exact pull_ae hm a s

/-- The pullback is linear. -/
theorem moved_lin (hm : IsMotion U m) (c : ℂ) (a b : Sec n) :
    moved m (c • a + b) = c • moved m a + moved m b := by
  refine Loc.sec_ext fun s => ?_
  have add : ∀ u v : Sec n, ∀ᵐ x, wf (c • u + v) s x = c * wf u s x + wf v s x := fun u v => by
    filter_upwards [Lp.coeFn_add (c • (u : L2Spin n) s) ((v : L2Spin n) s),
      Lp.coeFn_smul c ((u : L2Spin n) s)] with x h1 h2
    change ((c • (u : L2Spin n) s + (v : L2Spin n) s : Lp ℂ 2 volume) : Pos n → ℂ) x = _
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    rfl
  have h0 : ∀ᵐ x, wf (c • a + b) s (pm m x) = c * wf a s (pm m x) + wf b s (pm m x) :=
    (qmp_pm hm).ae (add a b)
  filter_upwards [moved_ae hm (c • a + b) s, moved_ae hm a s, moved_ae hm b s,
    add (moved m a) (moved m b), h0] with x h1 h2 h3 h4 h5
  rw [h1, h4, h2, h3, h5]
  ring

/-- The pullback preserves inner products. -/
theorem moved_inner (hm : IsMotion U m) (a b : Sec n) :
    (inner ℂ (moved m a) (moved m b) : ℂ) = inner ℂ a b := by
  rw [Loc.inner_sec, Loc.inner_sec]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hK : AEStronglyMeasurable (fun x => (inner ℂ (wf a s x) (wf b s x) : ℂ)) volume :=
    (Lp.aestronglyMeasurable ((a : L2Spin n) s)).inner
      (Lp.aestronglyMeasurable ((b : L2Spin n) s))
  rw [← integral_pm hm _ hK]
  refine integral_congr_ae ?_
  filter_upwards [moved_ae hm a s, moved_ae hm b s] with x h1 h2
  rw [h1, h2, Complex.real_smul]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- The pullback as a linear isometry. -/
def movedL (hm : IsMotion U m) (n : ℕ) : Sec n →ₗᵢ[ℂ] Sec n :=
  LinearMap.isometryOfInner
    { toFun := fun a => moved m a
      map_add' := fun a b => by
        have h := moved_lin hm 1 a b
        rwa [one_smul, one_smul] at h
      map_smul' := fun c a => by
        have h := moved_lin hm c a 0
        have h0 := moved_lin hm 1 (0 : Sec n) 0
        rw [one_smul, one_smul, add_zero] at h0
        have h1 : moved m (0 : Sec n) = 0 := by
          have := sub_eq_zero.2 h0
          rwa [sub_add_cancel_left, neg_eq_zero] at this
        rw [add_zero, h1, add_zero] at h
        exact h }
    fun a b => moved_inner hm a b

/-- `movedL` is `moved`. -/
theorem movedL_apply (hm : IsMotion U m) (a : Sec n) : movedL hm n a = moved m a := rfl

/-- Pulling back by `m` and then by its inverse changes nothing. -/
theorem moved_inv' (hm : IsMotion U m) (hg : IsMotion U g) (h : ∀ x, m (g x) = x) (a : Sec n) :
    moved g (moved m a) = a := by
  refine Loc.sec_ext fun s => ?_
  have h2 : ∀ᵐ x : Pos n, wf (moved m a) s (pm g x)
      = ((pj m (pm g x) : ℝ) : ℂ) * wf a s (pm m (pm g x)) := (qmp_pm hg).ae (moved_ae hm a s)
  filter_upwards [moved_ae hg (moved m a) s, h2] with x h1 h3
  have h4 : pm m (pm g x) = x := funext fun i => h (x i)
  have h5 : pj g x * pj m (pm g x) = 1 := by
    rw [pj, pj, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => jac_mul_jac hm hg h _
  rw [h1, h3, h4, ← mul_assoc, ← Complex.ofReal_mul, h5, Complex.ofReal_one, one_mul]

/-- Expectations move with the state. -/
theorem avg_moved' (hm : IsMotion U m) (a : Sec n) {F : Pos n → ℝ} (hF : Measurable F) :
    avg (fun x => F (pm m x)) (wf (moved m a)) = avg F (wf a) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have hK : AEStronglyMeasurable (fun x => F x * ‖wf a s x‖ ^ 2) volume :=
    hF.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable ((a : L2Spin n) s)).norm.pow 2)
  rw [← integral_pm hm _ hK]
  refine integral_congr_ae ?_
  filter_upwards [moved_ae hm a s] with x h1
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pj_pos hm x).le, mul_pow,
    smul_eq_mul]
  ring

end Results.Wall.MovedAux
