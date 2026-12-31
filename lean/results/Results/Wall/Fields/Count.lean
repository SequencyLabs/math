import Results.Wall.Fields.Field

/-! Package A1: integrals of the field against a function of the position. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
open D69N (E3 Pos Spin Wavefn AntisymL2 L2Spin measurePreserving_comp_perm)

noncomputable section

namespace Results.Wall.FieldsAux

variable {n : ℕ}

/-- The square of the norm in `L²_a`. -/
theorem norm_sq_sec (a : Sec n) : ‖a‖ ^ 2 = ∑ s, ∫ x, ‖wf a s x‖ ^ 2 := by
  rw [show ‖a‖ = ‖(a : L2Spin n)‖ from rfl, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => norm_sq_eq_integral _

/-- `|Ψ|²` is integrable. -/
theorem integrable_wf (a : Sec n) (s : Spin n) : Integrable (fun x => ‖wf a s x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
    (Lp.memLp ((a : L2Spin n) s))

/-- `|Ψ|²` times a bounded function is integrable. -/
theorem integrable_weight (a : Sec n) (s : Spin n) {φ : Pos n → ℝ} (hm : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) : Integrable (fun x => φ x * ‖wf a s x‖ ^ 2) volume :=
  (integrable_wf a s).bdd_mul (c := C) hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- By antisymmetry every electron contributes the same. -/
theorem sum_weight_swap (Ψ : Sec n) (χ : E3 → ℝ) (i j : Fin n) :
    ∑ s, ∫ x, χ (x i) * ‖wf Ψ s x‖ ^ 2 = ∑ s, ∫ x, χ (x j) * ‖wf Ψ s x‖ ^ 2 := by
  set π : Equiv.Perm (Fin n) := Equiv.swap i j with hπ
  have hππ : ∀ k, π (π k) = k := fun k => Equiv.swap_apply_self i j k
  have h : ∀ s : Spin n, ∫ x, χ (x i) * ‖wf Ψ s x‖ ^ 2
      = ∫ x, χ (x j) * ‖wf Ψ (s ∘ π) x‖ ^ 2 := fun s => by
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) π).symm
        (volume : Measure (Pos n)) volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) π).symm _
    have e : ∫ x : Pos n, χ ((x ∘ π) i) * ‖wf Ψ s (x ∘ π)‖ ^ 2
        = ∫ x, χ (x i) * ‖wf Ψ s x‖ ^ 2 :=
      hmp.integral_comp' (fun x => χ (x i) * ‖wf Ψ s x‖ ^ 2)
    rw [← e]
    have ha : ∀ᵐ x : Pos n, wf Ψ s (x ∘ π)
        = ((Equiv.Perm.sign π : ℤ) : ℂ) * wf Ψ (s ∘ π) x := by
      have h := Ψ.2 π (s ∘ π)
      have es : (s ∘ π) ∘ π = s := funext fun k => by simp [hππ]
      rw [es] at h
      exact h
    refine integral_congr_ae ?_
    filter_upwards [ha] with x hx
    have e1 : (x ∘ π) i = x j := by simp [hπ]
    have e2 : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [e1, hx, norm_mul, e2, one_mul]
  rw [Finset.sum_congr rfl fun s _ => h s]
  refine Fintype.sum_equiv
    { toFun := fun s => s ∘ π
      invFun := fun s => s ∘ π
      left_inv := fun s => funext fun k => by simp [hππ]
      right_inv := fun s => funext fun k => by simp [hππ] } _ _ fun s => rfl

/-- The integral of the field against a bounded function of the position. -/
theorem sum_integral_fld_sq (Ψ : Sec (n + 1)) {χ : E3 → ℝ} (hm : Measurable χ) {C : ℝ}
    (hC : ∀ x, |χ x| ≤ C) :
    ∑ σ, ∫ x, χ x * ‖fld Ψ x σ‖ ^ 2 = avg (fun x => ∑ i, χ (x i)) (wf Ψ) := by
  have hw : ∀ (i : Fin (n + 1)) (s : Spin (n + 1)),
      Integrable (fun z => χ (z i) * ‖wf Ψ s z‖ ^ 2) volume := fun i s =>
    integrable_weight Ψ s (hm.comp (measurable_pi_apply i)) fun z => hC (z i)
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
      (volume : Measure (E3 × Pos n)) (volume : Measure (Pos (n + 1))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm _
  have hcons : ∀ p : E3 × Pos n,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm p
        = (Fin.cons p.1 p.2 : Pos (n + 1)) := fun p => Fin.insertNth_zero' p.1 p.2
  have hp : ∀ s : Spin (n + 1), Integrable
      (fun p : E3 × Pos n => χ p.1 * ‖wf Ψ s (Fin.cons p.1 p.2)‖ ^ 2)
      ((volume : Measure E3).prod (volume : Measure (Pos n))) := fun s => by
    have h := hmp.integrable_comp_of_integrable (hw 0 s)
    simpa only [Function.comp_def, hcons, Fin.cons_zero, Measure.volume_eq_prod] using h
  have hf : ∀ s : Spin (n + 1), ∫ x : E3, ∫ y : Pos n, χ x * ‖wf Ψ s (Fin.cons x y)‖ ^ 2
      = ∫ z, χ (z 0) * ‖wf Ψ s z‖ ^ 2 := fun s => by
    rw [integral_integral (hp s),
      ← hmp.integral_comp' (fun z => χ (z 0) * ‖wf Ψ s z‖ ^ 2)]
    simp only [hcons, Fin.cons_zero, Measure.volume_eq_prod]
  have h1 : ∀ σ : Fin 2, ∫ x, χ x * ‖fld Ψ x σ‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ z, χ (z 0) * ‖wf Ψ (Fin.cons σ s) z‖ ^ 2 := fun σ => by
    have e : ∀ᵐ x : E3, χ x * ‖fld Ψ x σ‖ ^ 2
        = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ y : Pos n,
          χ x * ‖wf Ψ (Fin.cons σ s) (Fin.cons x y)‖ ^ 2 := by
      filter_upwards [ae_all_iff.2 (fld_ae' Ψ σ)] with x hx
      rw [norm_sq_sec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul, mul_left_comm]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hx s] with y hy
      rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
    rw [integral_congr_ae e, integral_const_mul, integral_finsetSum]
    · exact congrArg _ (Finset.sum_congr rfl fun s _ => hf _)
    · intro s _
      exact (hp (Fin.cons σ s)).integral_prod_left
  have h2 : ∑ σ, ∫ x, χ x * ‖fld Ψ x σ‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin (n + 1), ∫ z, χ (z 0) * ‖wf Ψ s z‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2), Fintype.sum_prod_type]
    rfl
  have h3 : avg (fun x => ∑ i, χ (x i)) (wf Ψ)
      = ∑ i : Fin (n + 1), ∑ s, ∫ z, χ (z i) * ‖wf Ψ s z‖ ^ 2 := by
    unfold avg
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.sum_mul]
    exact integral_finsetSum _ fun i _ => hw i s
  rw [h2, h3, Finset.sum_congr rfl fun i _ => sum_weight_swap Ψ χ i 0, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- Bessel inequality for the annihilators. -/
theorem sum_norm_annB_sq_le {m : ℕ} {e : Fin m → Orbital} (he : Orthonormal ℂ e) {U : Set E3}
    (hU : MeasurableSet U) (hs : ∀ i, SuppIn U (e i)) (Ψ : Sec (n + 1)) :
    ∑ i, ‖annB (e i) n Ψ‖ ^ 2 ≤ avg (cnt U) (wf Ψ) := by
  set A := ffield (ofSec Ψ) with hA
  set V : Set X1 := Prod.fst ⁻¹' U with hV
  have hVm : MeasurableSet V := measurable_fst hU
  have hGm : MemLp (V.indicator A) 2 mu1 := (Lp.memLp A).indicator hVm.nullMeasurableSet
  set G := hGm.toLp _ with hG
  have horth : Orthonormal ℂ fun i => orb (e i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_orb]
    exact orthonormal_iff_ite.1 he i j
  have h1 : ∀ i, ‖annB (e i) n Ψ‖
      = ‖ContinuousLinearMap.adjoint (fket (H := Ferm mu1 n) (orb (e i))) G‖ := fun i => by
    rw [annB_apply, isoU_symm_eq, (isoU n).norm_map]
    change ‖ContinuousLinearMap.adjoint (fket (orb (e i))) A‖ = _
    rw [adjoint_fket_apply, adjoint_fket_apply]
    have h0 : ∀ᵐ z ∂mu1, z.1 ∉ U → (orb (e i) : X1 → ℂ) z = 0 := by
      refine ae_mu1_iff.2 fun t => ?_
      filter_upwards [hs i, orb_ae_pt (e i) t] with y h1 h2 hy
      rw [h2, h1 hy]
      rfl
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [hGm.coeFn_toLp, h0] with z hz h0z
    rw [hG, hz]
    by_cases h : z.1 ∈ U
    · rw [Set.indicator_of_mem (show z ∈ V from h)]
    · rw [h0z h, map_zero, zero_smul, zero_smul]
  have h2 : ‖G‖ ^ 2 = avg (cnt U) (wf Ψ) := by
    have hC : ∀ x, |U.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
      by_cases h : x ∈ U <;> simp [h]
    have h3 := sum_integral_fld_sq Ψ (χ := U.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hU) hC
    refine Eq.trans ?_ h3
    have hi : Integrable (fun z => ‖G z‖ ^ 2) mu1 :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    rw [norm_sq_eq_integral, integral_mu1 hi]
    refine Finset.sum_congr rfl fun t _ => integral_congr_ae ?_
    filter_upwards [(qmp_pt t).ae hGm.coeFn_toLp, fld_eq_fldB Ψ t] with y hy hf
    rw [hG, hy, hf]
    by_cases h : y ∈ U
    · rw [Set.indicator_of_mem (show (y, t) ∈ V from h), Set.indicator_of_mem h, one_mul]
      exact congrArg (· ^ 2) ((isoU n).norm_map _).symm
    · rw [Set.indicator_of_notMem (show (y, t) ∉ V from h), Set.indicator_of_notMem h, zero_mul,
        norm_zero, zero_pow two_ne_zero]
  rw [← h2, Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h1 i)]
  exact sum_norm_adjoint_fket_sq_le horth G

end Results.Wall.FieldsAux
