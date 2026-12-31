import Results.Wall.MovedPot.Terms

/-! Package A35, helper: multiplication by the continued potential as a holomorphic family of
bounded sesquilinear forms on `H¹_a`. -/

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate ENNReal
open D69N (E3 Pos Spin Molecule H1State FormSpace nuclearRepulsion)

set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Results.Wall.MovedPot

variable {N : ℕ} {mol : Molecule} {w : E3 → ℝ} {e : E3}

/-- `L²` of the positions. -/
abbrev G2 (N : ℕ) : Type := Lp ℂ 2 (volume : Measure (Pos N))

/-- Bounded functions of the positions. -/
abbrev Ginf (N : ℕ) : Type := Lp ℂ ∞ (volume : Measure (Pos N))

/-- Multiplication `L^∞ × L² → L²`. -/
def mulInf (N : ℕ) : Ginf N →L[ℂ] G2 N →L[ℂ] G2 N :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2

/-- The values of a product. -/
theorem coeFn_mulInf (g : Ginf N) (v : G2 N) :
    (mulInf N g v : Pos N → ℂ) =ᵐ[volume] fun x => g x * v x :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) g v

/-- A bounded weight times a continuous function of the parameters is bounded. -/
theorem memLp_top_comp {d : Pos N → ℝ} (hd : Measurable d) (hd1 : ∀ x, |d x| ≤ 1)
    {p : Pos N → Box} (hp : Measurable p) (f : C(Box, ℂ)) :
    MemLp (fun x => (d x : ℂ) * f (p x)) ∞ volume := by
  refine memLp_top_of_bound ?_ ‖f‖ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((Complex.measurable_ofReal.comp hd).mul
      (f.continuous.measurable.comp hp)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← one_mul ‖f‖]
    exact mul_le_mul (hd1 x) (f.norm_coe_le_norm _) (norm_nonneg _) zero_le_one

/-- `f ↦ d · f ∘ p` as a bounded operator into `L^∞`. -/
def compInf (d : Pos N → ℝ) (hd : Measurable d) (hd1 : ∀ x, |d x| ≤ 1)
    (p : Pos N → Box) (hp : Measurable p) : C(Box, ℂ) →L[ℂ] Ginf N :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_top_comp hd hd1 hp f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
        simp [mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
        simp [mul_left_comm] }
    1 fun f => by
      rw [one_mul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      rw [eLpNorm_exponent_top (memLp_top_comp hd hd1 hp f).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f)
        (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← one_mul ‖f‖]
      exact mul_le_mul (hd1 x) (f.norm_coe_le_norm _) (norm_nonneg _) zero_le_one

/-- The values of `compInf`. -/
theorem coeFn_compInf (d : Pos N → ℝ) (hd : Measurable d) (hd1 : ∀ x, |d x| ≤ 1)
    (p : Pos N → Box) (hp : Measurable p) (f : C(Box, ℂ)) :
    (compInf d hd hd1 p hp f : Pos N → ℂ) =ᵐ[volume] fun x => (d x : ℂ) * f (p x) :=
  (memLp_top_comp hd hd1 hp f).coeFn_toLp

/-- `√W u(·, s)`. -/
def sq (mol : Molecule) (N : ℕ) (s : Spin N) : FormSpace N →L[ℂ] G2 N :=
  (PiLp.proj 2 (fun _ : Spin N => G2 N) s).comp (D69N.weightMul (isFormWeight_Wt mol N))

/-- The values of `sq`. -/
theorem sq_apply (s : Spin N) (u : FormSpace N) :
    sq mol N s u = (isFormWeight_Wt mol N).mulₗ u s := rfl

section Generic

variable {ι V H : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The form `(u, v) ↦ Σ_s ⟪S_s u, T S_s v⟫`. -/
def sesqₗ (S : ι → V →L[ℂ] H) (T : H →L[ℂ] H) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  ∑ s, (innerSL ℂ).bilinearComp (S s) (T.comp (S s))

/-- The values of the form. -/
theorem sesqₗ_apply (S : ι → V →L[ℂ] H) (T : H →L[ℂ] H) (u v : V) :
    sesqₗ S T u v = ∑ s, inner ℂ (S s u) (T (S s v)) := by
  simp [sesqₗ]

/-- The form depends boundedly and linearly on the operator. -/
def sesq (S : ι → V →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (V →L⋆[ℂ] V →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := sesqₗ S
      map_add' := fun T T' => by
        ext u v
        simp [sesqₗ_apply, inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun c T => by
        ext u v
        simp [sesqₗ_apply, inner_smul_right, Finset.mul_sum] }
    (∑ s, ‖S s‖ ^ 2) fun T => by
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, sesqₗ_apply, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      calc ‖inner ℂ (S s u) (T (S s v))‖
          ≤ ‖S s u‖ * ‖T (S s v)‖ := norm_inner_le_norm _ _
        _ ≤ (‖S s‖ * ‖u‖) * (‖T‖ * (‖S s‖ * ‖v‖)) := by
            refine mul_le_mul ((S s).le_opNorm u) ((T.le_opNorm _).trans ?_)
              (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left ((S s).le_opNorm v) (norm_nonneg _)
        _ = ‖S s‖ ^ 2 * ‖T‖ * ‖u‖ * ‖v‖ := by ring

/-- The values of the bounded version. -/
theorem sesq_apply (S : ι → V →L[ℂ] H) (T : H →L[ℂ] H) (u v : V) :
    sesq S T u v = ∑ s, inner ℂ (S s u) (T (S s v)) :=
  sesqₗ_apply S T u v

/-- A holomorphic family of operators gives a holomorphic family of forms. -/
theorem differentiableOn_sesq (S : ι → V →L[ℂ] H) {T : ℂ → H →L[ℂ] H} {U : Set ℂ}
    (hT : DifferentiableOn ℂ T U) : DifferentiableOn ℂ (fun t => sesq S (T t)) U := by
  have hL : Differentiable ℂ fun X : H →L[ℂ] H => sesq S X := by fun_prop
  exact hL.comp_differentiableOn hT

end Generic

/-- The share of a term in the weight. -/
def shr (mol : Molecule) (i : Idx N mol.M) (x : Pos N) : ℝ :=
  coef mol i * cou (av mol i x) / Wt mol N x

/-- The share of the nuclear repulsion. -/
def shr0 (mol : Molecule) (N : ℕ) (x : Pos N) : ℝ := nuclearRepulsion mol / Wt mol N x

/-- The weight is measurable. -/
theorem measurable_Wt : Measurable (Wt mol N) := (isFormWeight_Wt mol N).measurable

/-- Shares are measurable. -/
theorem measurable_shr (i : Idx N mol.M) : Measurable (shr mol i) := by
  unfold shr cou
  exact (measurable_const.mul (measurable_const.div (measurable_av i).norm)).div measurable_Wt

/-- The nuclear share is measurable. -/
theorem measurable_shr0 : Measurable (shr0 mol N) := measurable_const.div measurable_Wt

/-- Shares are at most one. -/
theorem abs_shr_le (i : Idx N mol.M) (x : Pos N) : |shr mol i x| ≤ 1 := by
  rw [shr, abs_div, abs_of_nonneg (Wt_nonneg x), abs_mul, abs_of_nonneg (cou_nonneg _)]
  exact div_le_one_of_le₀ (term_le_Wt i x) (Wt_nonneg x)

/-- The nuclear share is at most one. -/
theorem abs_shr0_le (x : Pos N) : |shr0 mol N x| ≤ 1 := by
  rw [shr0, abs_div, abs_of_nonneg (Wt_nonneg x),
    abs_of_nonneg (D69N.nuclearRepulsion_nonneg mol)]
  exact div_le_one_of_le₀ (nuc_le_Wt x) (Wt_nonneg x)

/-- The nuclear part as an element of `L^∞`. -/
def nucInf (mol : Molecule) (N : ℕ) : Ginf N :=
  compInf (shr0 mol N) measurable_shr0 abs_shr0_le
    (fun _ => (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)) measurable_const 1

/-- `cpot / W` as an element of `L^∞`. -/
def gInf (h : Disp mol w e) (N : ℕ) (t : ℂ) : Ginf N :=
  nucInf mol N + ∑ i : Idx N mol.M,
    compInf (shr mol i) (measurable_shr i) (abs_shr_le i) (par h i) (measurable_par h i) (kf t)

/-- `gInf` is holomorphic. -/
theorem differentiableOn_gInf (h : Disp mol w e) :
    DifferentiableOn ℂ (gInf h N) (Metric.ball 0 (1 / 4)) := by
  unfold gInf
  refine (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i _ => ?_)
  exact (compInf _ _ _ _ _).differentiable.comp_differentiableOn differentiableOn_kf

/-- `gInf` times the weight is the continued potential. -/
theorem coeFn_gInf (h : Disp mol w e) (t : ℂ) :
    ∀ᵐ x : Pos N, gInf h N t x * (Wt mol N x : ℂ) = cpot h t x := by
  have h1 : ∀ᵐ x : Pos N, ∀ i : Idx N mol.M,
      (compInf (shr mol i) (measurable_shr i) (abs_shr_le i) (par h i) (measurable_par h i)
        (kf t) : Pos N → ℂ) x = (shr mol i x : ℂ) * kf t (par h i x) :=
    ae_all_iff.2 fun i => coeFn_compInf _ _ _ _ _ _
  have h2 : (nucInf mol N : Pos N → ℂ) =ᵐ[volume] fun x => (shr0 mol N x : ℂ) := by
    filter_upwards [coeFn_compInf (shr0 mol N) measurable_shr0 abs_shr0_le
      (fun _ => (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)) measurable_const 1] with x hx
    rw [nucInf, hx, show (1 : C(Box, ℂ)) (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) = 1 from rfl, mul_one]
  have h3 := Lp.coeFn_add (nucInf mol N) (∑ i : Idx N mol.M,
    compInf (shr mol i) (measurable_shr i) (abs_shr_le i) (par h i) (measurable_par h i) (kf t))
  have h4 := Lp.coeFn_finsetSum (μ := (volume : Measure (Pos N))) (p := ∞) Finset.univ
    fun i : Idx N mol.M =>
      compInf (shr mol i) (measurable_shr i) (abs_shr_le i) (par h i) (measurable_par h i) (kf t)
  filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
  have h5 : gInf h N t x = (shr0 mol N x : ℂ)
      + ∑ i : Idx N mol.M, (shr mol i x : ℂ) * kf t (par h i x) := by
    rw [gInf, h3, Pi.add_apply, h2, h4, Finset.sum_apply]
    simp only [h1]
  have hc : ∀ c : ℝ, |c| ≤ Wt mol N x → c / Wt mol N x * Wt mol N x = c := fun c hc => by
    by_cases h0 : Wt mol N x = 0
    · rw [h0] at hc ⊢
      rw [abs_nonpos_iff.1 hc]
      simp
    · exact div_mul_cancel₀ c h0
  rw [h5, cpot, add_mul, Finset.sum_mul]
  congr 1
  · rw [← Complex.ofReal_mul, shr0, hc]
    rw [abs_of_nonneg (D69N.nuclearRepulsion_nonneg mol)]
    exact nuc_le_Wt x
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← Complex.ofReal_mul, shr, hc]
    rw [abs_mul, abs_of_nonneg (cou_nonneg _)]
    exact term_le_Wt i x

/-- The holomorphic family of forms. -/
def Afam (h : Disp mol w e) (N : ℕ) (t : ℂ) : FormSpace N →L⋆[ℂ] FormSpace N →L[ℂ] ℂ :=
  sesq (sq mol N) (mulInf N (gInf h N t))

/-- The family is holomorphic. -/
theorem differentiableOn_Afam (h : Disp mol w e) :
    DifferentiableOn ℂ (Afam h N) (Metric.ball 0 (1 / 4)) :=
  differentiableOn_sesq (sq mol N)
    ((mulInf N).differentiable.comp_differentiableOn (differentiableOn_gInf h))

/-- The values of the family on states. -/
theorem Afam_toForm (h : Disp mol w e) (t : ℂ) (Φ Ψ : H1State N) :
    Afam h N t Φ.toForm Ψ.toForm
      = ∑ s, ∫ x, cpot h t x * (conj (Φ.ψ s x) * Ψ.ψ s x) := by
  refine (sesq_apply (sq mol N) (mulInf N (gInf h N t)) _ _).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsq : ∀ Φ : H1State N, (sq mol N s Φ.toForm : Pos N → ℂ)
      =ᵐ[volume] fun x => (Real.sqrt (Wt mol N x) : ℂ) * Φ.ψ s x := fun Φ => by
    rw [sq_apply, (isFormWeight_Wt mol N).mulₗ_toForm Φ s]
    exact MemLp.coeFn_toLp _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hsq Φ, hsq Ψ, coeFn_mulInf (gInf h N t) (sq mol N s Ψ.toForm),
    coeFn_gInf h t] with x h1 h2 h3 h4
  rw [h3, h1, h2, ← h4, RCLike.inner_apply]
  have e2 : (Wt mol N x : ℂ) = (Real.sqrt (Wt mol N x) : ℂ) * (Real.sqrt (Wt mol N x) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Wt_nonneg x)]
  rw [map_mul, Complex.conj_ofReal, e2]
  ring

end Results.Wall.MovedPot
