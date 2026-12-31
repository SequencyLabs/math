import Results.Wall.SmoothStep.Grad
import Results.Wall.SmoothStep.Adjoint
import Results.Wall.Regularity
import Results.Wall.Resolvent

/-! Algebra of the form of a pair system. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The potential of the base form. -/
def V0 (mol : Molecule) (E C₁ : ℝ) (z : Pos (n + 2)) : ℝ := zpot mol E 0 (z 1) (spec z) + C₁

/-- The potential at `x = 0` does not depend on `x`. -/
theorem V0_xfree (mol : Molecule) (E C₁ : ℝ) :
    XFree (fun z : Pos (n + 2) => ((V0 mol E C₁ z : ℝ) : ℂ)) := by
  intro z x
  have h1 : Function.update z 0 x 1 = z 1 :=
    Function.update_of_ne (by simp) _ _
  have h2 : spec (Function.update z 0 x) = spec z := by
    funext a
    exact Function.update_of_ne (Fin.succ_ne_zero _) _ _
  simp only [V0, h1, h2]

/-- The potential `W` is measurable. -/
theorem measurable_wpot (mol : Molecule) {X : Type*} [MeasurableSpace X] {f g : X → E3}
    {y : X → Pos n} (hf : Measurable f) (hg : Measurable g) (hy : Measurable y) :
    Measurable fun z => wpot mol (f z) (g z) (y z) := by
  unfold wpot npot cou
  have hy' : ∀ a : Fin n, Measurable fun z => y z a := fun a => (measurable_pi_apply a).comp hy
  fun_prop

/-- The potential of `𝓑(T x)` is measurable. -/
theorem measurable_zpot (mol : Molecule) (E : ℝ) {T : E3 → E3} (hT : Measurable T) :
    Measurable fun z : Pos (n + 2) => zpot mol E (T (z 0)) (z 1) (spec z) := by
  have hs : Measurable fun z : Pos (n + 2) => spec z :=
    measurable_pi_iff.2 fun a => measurable_pi_apply _
  unfold zpot
  refine ((measurable_wpot mol (hT.comp (measurable_pi_apply 0)) (measurable_pi_apply 1)
    hs).add ?_).sub_const E
  have hc : Measurable fun y : Pos n => coulomb mol n y := by
    have hy' : ∀ a : Fin n, Measurable fun y : Pos n => y a := fun a => measurable_pi_apply a
    unfold D69N.coulomb
    fun_prop
  exact hc.comp hs

/-- The potential at `x = 0` is measurable. -/
theorem aesm_V0 (mol : Molecule) (E C₁ : ℝ) :
    AEStronglyMeasurable (fun z : Pos (n + 2) => ((V0 mol E C₁ z : ℝ) : ℂ)) volume :=
  (Complex.measurable_ofReal.comp ((measurable_zpot mol E (T := fun _ => 0)
    measurable_const).add_const C₁)).aestronglyMeasurable

/-- The potential energy at `x = 0` converges absolutely. -/
theorem V0_int (mol : Molecule) (E C₁ : ℝ) (w : ZState r n) (l : Lab r n) :
    Integrable fun z => ‖((V0 mol E C₁ z : ℝ) : ℂ)‖ * ‖w.w l z‖ ^ 2 := by
  have h1 := zpot_integrable mol E (T := fun _ => 0) measurable_const w l
  have h2 := (sq_int (w.w_memLp l)).const_mul |C₁|
  refine (h1.norm.add h2).mono' ((aesm_V0 mol E C₁).norm.mul
    ((w.w_memLp l).aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖w.w l z‖), V0, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)

/-- The inner product of `ZL` as a sum of integrals. -/
theorem inner_ZL (a b : ZL r n) :
    (inner ℂ a b : ℂ) = ∑ l, ∫ z, conj ((a l : Pos (n + 2) → ℂ) z) * (b l : Pos (n + 2) → ℂ) z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [RCLike.inner_apply, mul_comm])

/-- `toZL` agrees a.e. with `w`. -/
theorem toZL_ae (w : ZState r n) (l : Lab r n) :
    (w.toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] w.w l := (w.w_memLp l).coeFn_toLp

/-- The inner product with `toZL`. -/
theorem inner_toZL (w : ZState r n) (b : ZL r n) :
    (inner ℂ w.toZL b : ℂ) = ∑ l, ∫ z, conj (w.w l z) * (b l : Pos (n + 2) → ℂ) z := by
  rw [inner_ZL]
  refine Finset.sum_congr rfl fun l _ => integral_congr_ae ?_
  filter_upwards [toZL_ae w l] with z hz
  rw [hz]

/-- `toZL` is antisymmetric in the spectators. -/
theorem tailAnti_toZL (w : ZState r n) :
    TailAnti fun l => (w.toZL l : Pos (n + 2) → ℂ) := by
  intro π a s
  have hm : MeasurePreserving (fun z : Pos (n + 2) => z ∘ liftP π) volume volume := by
    have hi : Function.Injective (liftP π) := by
      refine Function.LeftInverse.injective (g := liftP π.symm) fun i => ?_
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        induction i using Fin.cases with
        | zero => rfl
        | succ i => simp [liftP]
    set σ : Equiv.Perm (Fin (n + 2)) :=
      Equiv.ofBijective (liftP π) (Finite.injective_iff_bijective.1 hi) with hσ
    exact D69N.measurePreserving_comp_perm σ
  have h1 := hm.quasiMeasurePreserving.ae_eq_comp (toZL_ae w (a, s ∘ liftP π))
  filter_upwards [w.anti π a s, h1, toZL_ae w (a, s)] with z h h2 h3
  simp only [Function.comp_apply] at h2
  rw [h2, h3, h]

/-- The polar form with the weights `wt`. -/
theorem qf_eq (A : PairSys ρ R C₁ K₀ ε u) (w w' : ZState r n) :
    A.qf w w' = (∑ l, ∑ a, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
        * ∫ z, conj (w.g j a l z) * w'.g j a l z)
      + (∑ l, ∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * w'.w l z))
      + inner ℂ w.toZL (A.𝔇 w'.toZL) := by
  unfold PairSys.qf V0
  congr 2
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succ]
  congr 1
  · have e : wt ((0 : Fin (n + 1)).succ) = 1 / 4 := rfl
    rw [e]
    push_cast
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    have e : wt (j.succ.succ : Fin (n + 2)) = 1 / 2 := rfl
    rw [e]
    push_cast
    rfl

/-- The kinetic energy with the weights `wt`. -/
theorem kin_eq (w : ZState r n) :
    w.kin = ∑ l, ∑ a, ∑ j : Fin (n + 1), wt j.succ * ∫ z, ‖w.g j a l z‖ ^ 2 := by
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succ]
  rfl

/-- The polar form is Hermitian. -/
theorem qf_conj (A : PairSys ρ R C₁ K₀ ε u) (w w' : ZState r n) :
    A.qf w w' = conj (A.qf w' w) := by
  have e : ∀ (f g : Pos (n + 2) → ℂ), conj (∫ z, conj (f z) * g z) = ∫ z, conj (g z) * f z := by
    intro f g
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [map_mul, Complex.conj_conj, mul_comm])
  rw [qf_eq, qf_eq]
  simp only [map_add, map_sum, map_mul, Complex.conj_ofReal, e]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring)
  · rw [inner_conj_symm]
    exact (A.remote.sa.isSymmetric w.toZL w'.toZL).symm

/-- `∫ conj f f = ‖f‖²`. -/
theorem int_conj_self (f : Pos (n + 2) → ℂ) :
    ∫ z, conj (f z) * f z = ((∫ z, ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Complex.conj_mul']
  push_cast
  rfl

/-- The polar form on the diagonal is the form. -/
theorem qf_self_re (A : PairSys ρ R C₁ K₀ ε u) (w : ZState r n) :
    (A.qf w w).re = A.q (fun _ => 0) w := by
  have h1 : ∀ (l : Lab r n), ∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * w.w l z)
      = ((∫ z, V0 A.mol A.E C₁ z * ‖w.w l z‖ ^ 2 : ℝ) : ℂ) := by
    intro l
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Complex.conj_mul']
    push_cast
    rfl
  rw [qf_eq]
  simp only [int_conj_self, h1, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.add_re,
    Complex.ofReal_re]
  unfold PairSys.q ZState.q
  rw [kin_eq]
  rfl

/-- The form and the operators `ten χ θ`: the adjoint of `ten χ θ` is `ten (conj θ) (conj χ)`. -/
theorem qf_adj (A : PairSys ρ R C₁ K₀ ε u) {χ θ : E3 → ℂ} (hχ : MemLp χ 2 volume)
    (hθ : MemLp θ 2 volume) {w₀ w₁ w₂ w' : ZState r n}
    (h1 : ∀ l, w₁.w l =ᵐ[volume] ten χ θ (w₀.w l))
    (g1 : ∀ j a l, w₁.g j a l =ᵐ[volume] ten χ θ (w₀.g j a l))
    (h2 : ∀ l, w₂.w l =ᵐ[volume] ten (fun x => conj (θ x)) (fun x => conj (χ x)) (w'.w l))
    (g2 : ∀ j a l, w₂.g j a l
      =ᵐ[volume] ten (fun x => conj (θ x)) (fun x => conj (χ x)) (w'.g j a l)) :
    A.qf w₁ w' = A.qf w₀ w₂ := by
  have hχ' := memLp_conj hχ
  have hθ' := memLp_conj hθ
  have key : ∀ (F G : Pos (n + 2) → ℂ), MemLp F 2 volume → MemLp G 2 volume →
      ∫ z, conj (ten χ θ F z) * G z
        = ∫ z, conj (F z) * ten (fun x => conj (θ x)) (fun x => conj (χ x)) G z := by
    intro F G hF hG
    rw [adj1 hθ' hχ' hF hG]
    simp only [Complex.conj_conj]
  rw [qf_eq, qf_eq]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun j _ => ?_
    congr 1
    calc ∫ z, conj (w₁.g j a l z) * w'.g j a l z
        = ∫ z, conj (ten χ θ (w₀.g j a l) z) * w'.g j a l z := by
          refine integral_congr_ae ?_
          filter_upwards [g1 j a l] with z hz
          rw [hz]
      _ = _ := key _ _ (w₀.g_memLp j a l) (w'.g_memLp j a l)
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [g2 j a l] with z hz
          rw [hz]
  · refine Finset.sum_congr rfl fun l _ => ?_
    set V : Pos (n + 2) → ℂ := fun z => ((V0 A.mol A.E C₁ z : ℝ) : ℂ) with hV
    have hx : XFree V := V0_xfree _ _ _
    have hVm : AEStronglyMeasurable V volume := aesm_V0 _ _ _
    have h := adj (V := V) (F := w₀.w l) (G := w'.w l) hθ' hχ' (w₀.w_memLp l).aestronglyMeasurable
      (w'.w_memLp l).aestronglyMeasurable hVm hx (V0_int _ _ _ w₀ l) (V0_int _ _ _ w' l)
    simp only [Complex.conj_conj] at h
    calc ∫ z, V z * (conj (w₁.w l z) * w'.w l z)
        = ∫ z, conj (ten χ θ (w₀.w l) z) * V z * w'.w l z := by
          refine integral_congr_ae ?_
          filter_upwards [h1 l] with z hz
          rw [hz]
          ring
      _ = ∫ z, conj (w₀.w l z) * V z
            * ten (fun x => conj (θ x)) (fun x => conj (χ x)) (w'.w l) z := h.symm
      _ = ∫ z, V z * (conj (w₀.w l z) * w₂.w l z) := by
          refine integral_congr_ae ?_
          filter_upwards [h2 l] with z hz
          rw [hz]
          ring
  · have hc : ∀ l, (w₂.toZL l : Pos (n + 2) → ℂ) =ᵐ[volume]
        fun z => conj (θ (z 0)) * ∫ x', conj (χ x')
          * (w'.toZL l : Pos (n + 2) → ℂ) (Function.update z 0 x') := by
      intro l
      filter_upwards [toZL_ae w₂ l, h2 l,
        xint_congr (θ := fun x => conj (χ x)) (toZL_ae w' l)] with z a b c
      rw [a, b]
      exact congrArg (conj (θ (z 0)) * ·) c.symm
    have hD := A.remote.comm_x _ _ hθ' hχ' w'.toZL w₂.toZL (tailAnti_toZL w') hc
    rw [inner_toZL, inner_toZL]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc ∫ z, conj (w₁.w l z) * (A.𝔇 w'.toZL l : Pos (n + 2) → ℂ) z
        = ∫ z, conj (ten χ θ (w₀.w l) z) * (A.𝔇 w'.toZL l : Pos (n + 2) → ℂ) z := by
          refine integral_congr_ae ?_
          filter_upwards [h1 l] with z hz
          rw [hz]
      _ = _ := key _ _ (w₀.w_memLp l) (Lp.memLp _)
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [hD l] with z hz
          rw [hz]
          rfl

end Results.Wall.SS
