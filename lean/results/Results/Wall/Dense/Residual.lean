import Results.Wall.Filters
import Results.Wall.Dense.Abstract

/-! Package A49: the field with the modes of a finite orthonormal family removed. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.DenseAux

open ContinuousLinearMap (adjoint)

variable {ι : Type} [Fintype ι] (e : ι → Orbital)

/-- `a(x,σ) Ψ - Σ_w w(x)_σ a(w) Ψ`. -/
def res {n : ℕ} (Ψ : Sec (n + 1)) (x : E3) (σ : Fin 2) : Sec n :=
  fld Ψ x σ - ∑ a, (e a x) σ • (ann (e a) : Sec (n + 1) →L[ℂ] Sec n) Ψ

/-- The square of the residual field in `U`. -/
def dfc (U : Set E3) {n : ℕ} (Ψ : Sec (n + 1)) : ℝ := ∑ σ, ∫ x in U, ‖res e Ψ x σ‖ ^ 2

/-- The components of an orbital are square integrable. -/
theorem memLp_comp (f : Orbital) (σ : Fin 2) : MemLp (fun x => (f x) σ) 2 volume :=
  (EuclideanSpace.proj σ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).comp_memLp' (Lp.memLp f)

/-- The inner product of two orbitals, component by component. -/
theorem sum_integral_comp (f g : Orbital) :
    ∑ σ, ∫ x, conj ((f x) σ) * (g x) σ = (inner ℂ f g : ℂ) := by
  rw [L2.inner_def, ← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  · intro σ _
    have h1 : MemLp (fun x => conj ((f x) σ)) 2 volume := (memLp_comp f σ).star
    exact h1.integrable_mul (memLp_comp g σ)

/-- `⟨n_U⟩` in terms of the field. -/
theorem avg_cnt_eq {U : Set E3} (hU : MeasurableSet U) {n : ℕ} (Ψ : Sec (n + 1)) :
    avg (cnt U) (wf Ψ) = ∑ σ, ∫ x in U, ‖fld Ψ x σ‖ ^ 2 := by
  have hm : Measurable (U.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hU
  have hC : ∀ x, |U.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_notMem hx]; simp
  have h := integral_fld_sq Ψ hm hC
  have h' : (cnt U : Pos (n + 1) → ℝ)
      = fun x => ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i) := rfl
  rw [h', ← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_indicator hU]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- `⟨n_U⟩ - Σ_w ‖a(w)Ψ‖²` is the square of the residual field. -/
theorem dfc_eq (he : Orthonormal ℂ e) {U : Set E3} (hU : MeasurableSet U)
    (hs : ∀ a, SuppIn U (e a)) {n : ℕ} (Ψ : Sec (n + 1)) :
    avg (cnt U) (wf Ψ) - ∑ a, ‖(ann (e a) : Sec (n + 1) →L[ℂ] Sec n) Ψ‖ ^ 2 = dfc e U Ψ := by
  classical
  rw [avg_cnt_eq hU]
  refine (residual_identity (μ := volume) (fun σ x => fld Ψ x σ) (isFld_fld Ψ).memLp
    (fun a σ x => (e a x) σ) (fun a σ => memLp_comp (e a) σ) (fun a b => ?_) (U := U)
    (fun a σ => ?_) (fun a => (ann (e a) : Sec (n + 1) →L[ℂ] Sec n) Ψ)
    (fun a => (isFld_fld Ψ).ann_eq (e a))).symm
  · rw [sum_integral_comp]
    exact orthonormal_iff_ite.1 he a b
  · filter_upwards [hs a] with x hx hxU
    rw [hx hxU]
    rfl

/-- The residual is not negative. -/
theorem dfc_nonneg (U : Set E3) {n : ℕ} (Ψ : Sec (n + 1)) : 0 ≤ dfc e U Ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The residual field is square integrable. -/
theorem memLp_res {n : ℕ} (Ψ : Sec (n + 1)) (σ : Fin 2) :
    MemLp (fun x => res e Ψ x σ) 2 volume := by
  refine ((isFld_fld Ψ).memLp σ).sub (memLp_finsetSum _ fun a _ => ?_)
  exact (ContinuousLinearMap.toSpanSingleton ℂ
    ((ann (e a) : Sec (n + 1) →L[ℂ] Sec n) Ψ)).comp_memLp' (memLp_comp (e a) σ)

/-! ### Linearity of `a(f)` in `f` -/

/-- `a(0) = 0`. -/
theorem ann_zero (n : ℕ) : (ann (0 : Orbital) : Sec (n + 1) →L[ℂ] Sec n) = 0 := by
  have h := ann_add_smul 1 (0 : Orbital) 0 n
  rw [one_smul, add_zero, map_one, one_smul] at h
  exact left_eq_add.1 h

/-- `a(g - Σ k_a e_a) = a(g) - Σ conj k_a a(e_a)`. -/
theorem ann_sub_sum {κ : Type*} (s : Finset κ) (k : κ → ℂ) (u : κ → Orbital) (g : Orbital)
    (n : ℕ) : (ann (g - ∑ a ∈ s, k a • u a) : Sec (n + 1) →L[ℂ] Sec n)
      = ann g - ∑ a ∈ s, conj (k a) • (ann (u a) : Sec (n + 1) →L[ℂ] Sec n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    have h1 : g - ∑ a ∈ insert b s, k a • u a = (-(k b)) • u b + (g - ∑ a ∈ s, k a • u a) := by
      rw [Finset.sum_insert hb, neg_smul]
      abel
    rw [h1, ann_add_smul, ih, Finset.sum_insert hb, map_neg]
    module

/-! ### `a(h)` passes through `empt` -/

/-- `a(h)` passes through `a*(w) a(w)` if `h ⊥ w`. -/
theorem ann_num {h w : Orbital} (hw : (inner ℂ h w : ℂ) = 0) {n : ℕ} (Ψ : Sec (n + 1)) :
    (ann h : Sec (n + 1) →L[ℂ] Sec n) (num w (n + 1) Ψ)
      = num w n ((ann h : Sec (n + 1) →L[ℂ] Sec n) Ψ) := by
  rw [FiltersAux.num_succ]
  cases n with
  | zero =>
    rw [FiltersAux.ann_cre_zero, hw, zero_smul]
    rfl
  | succ k =>
    rw [FiltersAux.ann_cre, hw, zero_smul, zero_sub, FiltersAux.ann_ann w h Ψ, map_neg,
      neg_neg, FiltersAux.num_succ]

/-- `a(h)` passes through `empt l` if `h ⊥ l`. -/
theorem ann_empt {h : Orbital} {l : List Orbital} (hl : ∀ w ∈ l, (inner ℂ h w : ℂ) = 0)
    {n : ℕ} (Ψ : Sec (n + 1)) :
    (ann h : Sec (n + 1) →L[ℂ] Sec n) (empt l (n + 1) Ψ)
      = empt l n ((ann h : Sec (n + 1) →L[ℂ] Sec n) Ψ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [FiltersAux.empt_cons, FiltersAux.empt_cons]
    change (ann h : Sec (n + 1) →L[ℂ] Sec n) (empt l (n + 1) Ψ - num a (n + 1) (empt l (n + 1) Ψ))
      = empt l n ((ann h : Sec (n + 1) →L[ℂ] Sec n) Ψ)
        - num a n (empt l n ((ann h : Sec (n + 1) →L[ℂ] Sec n) Ψ))
    rw [map_sub, ann_num (hl a (by simp)), ih fun w hw => hl w (by simp [hw])]

/-! ### The residual after `Γ` and after `a(u)` -/

/-- If the modes are empty after `Γ`, then the field of `ΓΨ` is `Γ` of the residual field. -/
theorem isFld_empt (he : Orthonormal ℂ e) {l : List Orbital}
    (hl : ∀ w ∈ l, ∃ a, e a = w) {n : ℕ} (Ψ : Sec (n + 1))
    (hk : ∀ a, (ann (e a) : Sec (n + 1) →L[ℂ] Sec n) (empt l (n + 1) Ψ) = 0) :
    IsFld (empt l (n + 1) Ψ) (fun x σ => empt l n (res e Ψ x σ)) := by
  classical
  refine ⟨fun σ => (empt l n).comp_memLp' (memLp_res e Ψ σ), fun g => ?_⟩
  set h : Orbital := g - ∑ a, (inner ℂ (e a) g : ℂ) • e a with hh
  have horth : ∀ b, (inner ℂ (e b) h : ℂ) = 0 := by
    intro b
    rw [hh, inner_sub_right, he.inner_right_fintype, sub_self]
  have hF := isFld_fld Ψ
  have h1 : (ann h : Sec (n + 1) →L[ℂ] Sec n) (empt l (n + 1) Ψ)
      = (ann g : Sec (n + 1) →L[ℂ] Sec n) (empt l (n + 1) Ψ) := by
    rw [hh, ann_sub_sum]
    simp [hk]
  have h2 : ∀ w ∈ l, (inner ℂ h w : ℂ) = 0 := by
    intro w hw
    obtain ⟨a, rfl⟩ := hl w hw
    exact inner_eq_zero_symm.1 (horth a)
  rw [← h1, ann_empt h2]
  have hint : ∀ (σ : Fin 2) (G : E3 → Sec n), MemLp G 2 volume →
      Integrable (fun x => conj ((g x) σ) • G x) := by
    intro σ G hG
    have h3 : MemLp (fun x => conj ((g x) σ)) 2 volume := (memLp_comp g σ).star
    have h4 : MemLp ((fun x => conj ((g x) σ)) • G) 1 volume := h3.smul hG
    exact memLp_one_iff_integrable.1 h4
  have h5 : ∀ σ, ∫ x, conj ((g x) σ) • empt l n (res e Ψ x σ)
      = empt l n (∫ x, conj ((g x) σ) • res e Ψ x σ) := by
    intro σ
    rw [← ContinuousLinearMap.integral_comp_comm _ (hint σ _ (memLp_res e Ψ σ))]
    simp only [map_smul]
  simp only [h5]
  rw [← map_sum]
  congr 1
  have h6 : ∀ σ, ∫ x, conj ((g x) σ) • res e Ψ x σ
      = (∫ x, conj ((g x) σ) • fld Ψ x σ)
        - ∑ a, (∫ x, conj ((g x) σ) * (e a x) σ) • (ann (e a) : Sec (n + 1) →L[ℂ] Sec n) Ψ := by
    intro σ
    have hi : ∀ a, Integrable (fun x => (conj ((g x) σ) * (e a x) σ)
        • (ann (e a) : Sec (n + 1) →L[ℂ] Sec n) Ψ) := fun a => by
      have h3 : MemLp (fun x => conj ((g x) σ)) 2 volume := (memLp_comp g σ).star
      exact (h3.integrable_mul (memLp_comp (e a) σ)).smul_const _
    simp only [res, smul_sub, Finset.smul_sum, smul_smul]
    rw [integral_sub (hint σ _ (hF.memLp σ)) (integrable_finsetSum _ fun a _ => hi a),
      integral_finsetSum _ fun a _ => hi a]
    simp only [integral_smul_const]
  simp only [h6]
  rw [Finset.sum_sub_distrib, ← hF.ann_eq g, Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_integral_comp]
  rw [hh, ann_sub_sum]
  simp only [inner_conj_symm, sub_apply, sum_apply, smul_apply]

/-- `⟨n_U⟩` of `ΓΨ` is at most the residual of `Ψ`. -/
theorem avg_cnt_empt_le (he : Orthonormal ℂ e) {U : Set E3} (hU : MeasurableSet U)
    {l : List Orbital} (hl : ∀ w ∈ l, ∃ a, e a = w) {n : ℕ} (Ψ : Sec (n + 1))
    (hk : ∀ a, (ann (e a) : Sec (n + 1) →L[ℂ] Sec n) (empt l (n + 1) Ψ) = 0)
    (hΓ : ‖empt l n‖ ≤ 1) :
    avg (cnt U) (wf (empt l (n + 1) Ψ)) ≤ dfc e U Ψ := by
  rw [avg_cnt_eq hU]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h := isFld_empt e he hl Ψ hk
  refine integral_mono_ae ?_ ?_ ?_
  · exact (((isFld_fld (empt l (n + 1) Ψ)).memLp σ).restrict U).integrable_norm_pow two_ne_zero
  · exact ((memLp_res e Ψ σ).restrict U).integrable_norm_pow two_ne_zero
  · filter_upwards [ae_restrict_of_ae (h.ae_eq σ)] with x hx
    rw [← hx]
    have h1 := (empt l n).le_of_opNorm_le hΓ (res e Ψ x σ)
    rw [one_mul] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The field of `a(u) Ψ` is `-a(u)` of the field. -/
theorem isFld_ann (u : Orbital) {n : ℕ} (Ψ : Sec (n + 2)) :
    IsFld ((ann u : Sec (n + 2) →L[ℂ] Sec (n + 1)) Ψ)
      (fun x σ => -(ann u : Sec (n + 1) →L[ℂ] Sec n) (fld Ψ x σ)) := by
  have hF := isFld_fld Ψ
  refine ⟨fun σ => ((ann u : Sec (n + 1) →L[ℂ] Sec n).comp_memLp' (hF.memLp σ)).neg,
    fun g => ?_⟩
  have hint : ∀ σ : Fin 2, Integrable (fun x => conj ((g x) σ) • fld Ψ x σ) := by
    intro σ
    have h3 : MemLp (fun x => conj ((g x) σ)) 2 volume := (memLp_comp g σ).star
    have h4 : MemLp ((fun x => conj ((g x) σ)) • fun x => fld Ψ x σ) 1 volume :=
      h3.smul (hF.memLp σ)
    exact memLp_one_iff_integrable.1 h4
  have h5 : ∀ σ : Fin 2, ∫ x, conj ((g x) σ) • (-(ann u : Sec (n + 1) →L[ℂ] Sec n) (fld Ψ x σ))
      = -(ann u : Sec (n + 1) →L[ℂ] Sec n) (∫ x, conj ((g x) σ) • fld Ψ x σ) := by
    intro σ
    rw [← ContinuousLinearMap.integral_comp_comm _ (hint σ), ← integral_neg]
    simp only [smul_neg, map_smul]
  simp only [h5]
  rw [Finset.sum_neg_distrib, ← map_sum, ← hF.ann_eq g]
  exact FiltersAux.ann_ann u g Ψ

/-- Removing an electron does not increase the residual. -/
theorem dfc_ann_le (U : Set E3) {u : Orbital} (hu : ‖u‖ ≤ 1) {n : ℕ} (Ψ : Sec (n + 2)) :
    dfc e U ((ann u : Sec (n + 2) →L[ℂ] Sec (n + 1)) Ψ) ≤ dfc e U Ψ := by
  refine Finset.sum_le_sum fun σ _ => ?_
  refine integral_mono_ae ?_ ?_ ?_
  · exact ((memLp_res e _ σ).restrict U).integrable_norm_pow two_ne_zero
  · exact ((memLp_res e Ψ σ).restrict U).integrable_norm_pow two_ne_zero
  · filter_upwards [ae_restrict_of_ae ((isFld_ann u Ψ).ae_eq σ)] with x hx
    have h1 : res e ((ann u : Sec (n + 2) →L[ℂ] Sec (n + 1)) Ψ) x σ
        = -(ann u : Sec (n + 1) →L[ℂ] Sec n) (res e Ψ x σ) := by
      have h2 : ∀ a, (ann (e a) : Sec (n + 1) →L[ℂ] Sec n)
            ((ann u : Sec (n + 2) →L[ℂ] Sec (n + 1)) Ψ)
          = -(ann u : Sec (n + 1) →L[ℂ] Sec n)
            ((ann (e a) : Sec (n + 2) →L[ℂ] Sec (n + 1)) Ψ) :=
        fun a => FiltersAux.ann_ann u (e a) Ψ
      unfold res
      rw [← hx, map_sub, map_sum]
      simp only [h2, map_smul, smul_neg, Finset.sum_neg_distrib]
      abel
    rw [h1, norm_neg]
    have h3 := norm_ann_apply_le u (res e Ψ x σ)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (h3.trans (mul_le_of_le_one_left (norm_nonneg _) hu)) 2

end Results.Wall.DenseAux
