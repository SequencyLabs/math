import Results.Wall.Dense.Residual

/-! Package A49: what a filter sees. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.DenseAux

open ContinuousLinearMap (adjoint)

/-- Moving by `0` does nothing. -/
theorem shiftOrb_zero (φ : Orbital) : shiftOrb 0 φ = φ := by
  refine Lp.ext ?_
  have h : shiftOrb 0 φ =ᵐ[volume] φ ∘ fun x : E3 => x - 0 :=
    Lp.coeFn_compMeasurePreserving _ (measurePreserving_sub_right volume (0 : E3))
  filter_upwards [h] with x hx
  rw [hx, Function.comp_apply, sub_zero]

/-- `out U` is a contraction. -/
theorem norm_out_le {U : Set E3} (hU : MeasurableSet U) (n : ℕ) : ‖out U n‖ ≤ 1 := by
  have h := FiltersAux.sym_out hU n
  exact (isMul_mulOp h.meas h.bound h.symm).2.trans (by simp)

/-- A vector is the part with no electron in `U` and a part bounded by `⟨n_U⟩`. -/
theorem norm_sq_le_out {U : Set E3} (hU : MeasurableSet U) {n : ℕ} (χ : Sec n) :
    ‖χ‖ ^ 2 ≤ ‖out U n χ‖ ^ 2 + avg (cnt U) (wf χ) := by
  rw [← avg_one χ, ← avg_one (out U n χ)]
  unfold avg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hsq : ∀ a : Sec n, Integrable (fun x => ‖wf a s x‖ ^ 2) := fun a =>
    (Lp.memLp ((a : L2Spin n) s)).integrable_norm_pow two_ne_zero
  have hcm : Measurable (cnt U : Pos n → ℝ) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_const.indicator hU).comp (measurable_pi_apply i)
  have hind : ∀ y : E3, 0 ≤ U.indicator (fun _ => (1 : ℝ)) y ∧
      U.indicator (fun _ => (1 : ℝ)) y ≤ 1 := fun y => by
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]; simp
    · rw [Set.indicator_of_notMem hy]; simp
  have hcnt : Integrable (fun x => cnt U x * ‖wf χ s x‖ ^ 2) := by
    refine (hsq χ).bdd_mul (c := n) hcm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h0 : 0 ≤ cnt U x := Finset.sum_nonneg fun i _ => (hind _).1
    rw [Real.norm_of_nonneg h0]
    refine (Finset.sum_le_sum fun i _ => (hind (x i)).2).trans ?_
    simp
  have h1 : Integrable (fun x => 1 * ‖wf (out U n χ) s x‖ ^ 2) := by
    simpa only [one_mul] using hsq (out U n χ)
  have h2 : Integrable (fun x => 1 * ‖wf χ s x‖ ^ 2) := by simpa only [one_mul] using hsq χ
  rw [← integral_add h1 hcnt]
  refine integral_mono_ae h2 (h1.add hcnt) ?_
  filter_upwards [Loc.wf_mulOp (FiltersAux.sym_out hU n) χ s] with x hx
  have hx' : wf (out U n χ) s x
      = {x : Pos n | ∀ i, x i ∉ U}.indicator (fun _ => (1 : ℂ)) x * wf χ s x := hx
  simp only [one_mul, hx']
  by_cases h : x ∈ {x : Pos n | ∀ i, x i ∉ U}
  · rw [Set.indicator_of_mem h, one_mul]
    exact le_add_of_nonneg_right
      (mul_nonneg (Finset.sum_nonneg fun i _ => (hind _).1) (sq_nonneg _))
  · rw [Set.indicator_of_notMem h, zero_mul, norm_zero]
    have h3 : (1 : ℝ) ≤ cnt U x := by
      have h4 : ∃ i, x i ∈ U := by
        by_contra hc
        exact h fun i hi => hc ⟨i, hi⟩
      obtain ⟨i, hi⟩ := h4
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => (hind (x j)).1) (Finset.mem_univ i))
      rw [Set.indicator_of_mem hi]
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖wf χ s x‖)
    simpa using h5

section

variable {ρ : ℝ} (T : Test ρ)

/-- The modes of a test, indexed. -/
def modeFam (a : (Fin 8 ⊕ Fin 8) ⊕ Fin T.m) : Orbital := Sum.elim (Sum.elim T.f T.g) T.h a

theorem fam_zero : FiltersAux.fam T 0 = modeFam T := by
  funext a
  exact shiftOrb_zero _

theorem suppIn_modeFam (a : (Fin 8 ⊕ Fin 8) ⊕ Fin T.m) : SuppIn (win ρ 0) (modeFam T a) := by
  have h := FiltersAux.suppIn_fam T 0 a
  rwa [fam_zero] at h

/-- The window is measurable. -/
theorem measurableSet_win (ρ : ℝ) (p : E3) : MeasurableSet (win ρ p) :=
  Metric.isOpen_ball.measurableSet

/-- The defect `⟨n_J⟩ - Σ_w ‖a(w)φ‖²` as a sum over the indexed modes. -/
theorem sum_modes {n : ℕ} (φ : Sec (n + 1)) :
    ((T.modes 0).map fun w => ‖(ann w : Sec (n + 1) →L[ℂ] Sec n) φ‖ ^ 2).sum
      = ∑ a, ‖(ann (modeFam T a) : Sec (n + 1) →L[ℂ] Sec n) φ‖ ^ 2 := by
  rw [FiltersAux.modes_eq, fam_zero]
  simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Fintype.sum_sum_type,
    Function.comp_apply]

/-- The projection `Γ` of the test at `0`. -/
theorem isStarProjection_gamma (n : ℕ) : IsStarProjection (empt (T.modes 0) n) :=
  FiltersAux.isStarProjection_empt (FiltersAux.inner_modes T 0) (FiltersAux.pairwise_modes T 0) n

/-- `⟨n_J⟩` of `Γψ` is at most the residual of `ψ`. -/
theorem avg_cnt_gamma_le {n : ℕ} (ψ : Sec (n + 1)) :
    avg (cnt (win ρ 0)) (wf (empt (T.modes 0) (n + 1) ψ)) ≤ dfc (modeFam T) (win ρ 0) ψ := by
  have he : Orthonormal ℂ (modeFam T) := by
    have h := FiltersAux.orthonormal_fam T 0
    rwa [fam_zero] at h
  refine avg_cnt_empt_le (modeFam T) he (measurableSet_win ρ 0) (l := T.modes 0)
    (fun w hw => ?_) ψ (fun a => ?_) (isStarProjection_gamma T n).norm_le
  · have h := FiltersAux.exists_fam T 0 hw
    rwa [fam_zero] at h
  · have hmem : modeFam T a ∈ T.modes 0 := by
      rw [FiltersAux.modes_eq, fam_zero]
      rcases a with (i | i) | i
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      · exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    exact FiltersAux.killed_empt (FiltersAux.inner_modes T 0) (FiltersAux.pairwise_modes T 0)
      hmem ψ

/-- `‖out ψ‖ ≤ ‖Γψ‖`. -/
theorem norm_out_le_gamma {n : ℕ} (ψ : Sec n) :
    ‖out (win ρ 0) n ψ‖ ≤ ‖empt (T.modes 0) n ψ‖ := by
  have h : out (win ρ 0) n (empt (T.modes 0) n ψ) = out (win ρ 0) n ψ :=
    DFunLike.congr_fun (Test.empt_proj T 0 n).2.2 ψ
  have h1 := (out (win ρ 0) n).le_of_opNorm_le (norm_out_le (measurableSet_win ρ 0) n)
    (empt (T.modes 0) n ψ)
  rwa [one_mul, h] at h1

/-- `‖Γψ‖² ≤ ‖out ψ‖² + ⟨n_J⟩(Γψ)`. -/
theorem norm_gamma_sq_le {n : ℕ} (ψ : Sec n) :
    ‖empt (T.modes 0) n ψ‖ ^ 2 ≤ ‖out (win ρ 0) n ψ‖ ^ 2
      + avg (cnt (win ρ 0)) (wf (empt (T.modes 0) n ψ)) := by
  have h : out (win ρ 0) n (empt (T.modes 0) n ψ) = out (win ρ 0) n ψ :=
    DFunLike.congr_fun (Test.empt_proj T 0 n).2.2 ψ
  have h1 := norm_sq_le_out (measurableSet_win ρ 0) (empt (T.modes 0) n ψ)
  rwa [h] at h1

/-- One of the 64 pairs. -/
theorem norm_gamma_two_le {n : ℕ} (φ : Sec (n + 2)) {u v : Orbital} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) :
    ‖empt (T.modes 0) n (two u v φ)‖ ^ 2
      ≤ ‖out (win ρ 0) n (two u v φ)‖ ^ 2 + dfc (modeFam T) (win ρ 0) φ := by
  refine (norm_gamma_sq_le T (two u v φ)).trans (add_le_add_right ?_ _)
  cases n with
  | zero =>
    have h : avg (cnt (win ρ 0)) (wf (empt (T.modes 0) 0 (two u v φ))) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [cnt]
    rw [h]
    exact dfc_nonneg _ _ _
  | succ m =>
    refine (avg_cnt_gamma_le T (two u v φ)).trans ?_
    exact (dfc_ann_le (modeFam T) _ hv _).trans (dfc_ann_le (modeFam T) _ hu _)

/-- The form of `T`. -/
theorem re_filtT (f g : Fin 8 → Orbital) (Γ : Op) (n : ℕ) (hΓ : IsStarProjection (Γ n))
    (x : Sec (n + 2)) :
    (inner ℂ x (filtT f g Γ (n + 2) x) : ℂ).re
      = 1 / 8 * ‖Γ n (∑ i, two (f i) (g i) x)‖ ^ 2 := by
  have h : filtT f g Γ (n + 2) = ((1 / 8 : ℝ) : ℂ) •
      (adjoint (∑ i, (two (f i) (g i) : Sec (n + 2) →L[ℂ] Sec n)) ∘L Γ n
        ∘L ∑ i, (two (f i) (g i) : Sec (n + 2) →L[ℂ] Sec n)) := by
    have h8 : ((1 / 8 : ℝ) : ℂ) = (1 / 8 : ℂ) := by norm_num
    rw [h8]
    rfl
  rw [h]
  exact re_inner_smul_sandwich (H := Sec (n + 2)) (K := Sec n) (1 / 8)
    (fun i => (two (f i) (g i) : Sec (n + 2) →L[ℂ] Sec n)) hΓ x

/-- The form of `S`. -/
theorem re_filtS (f g : Fin 8 → Orbital) (Γ : Op) (n : ℕ) (hΓ : IsStarProjection (Γ n))
    (x : Sec (n + 2)) :
    (inner ℂ x (filtS f g Γ (n + 2) x) : ℂ).re
      = ∑ i, ∑ l, ‖Γ n (two (f i) (g l) x)‖ ^ 2 := by
  have h : filtS f g Γ (n + 2) = ∑ i, ∑ l, adjoint (two (f i) (g l) : Sec (n + 2) →L[ℂ] Sec n)
      ∘L Γ n ∘L two (f i) (g l) := rfl
  rw [h]
  exact re_inner_sum_sandwich (H := Sec (n + 2)) (K := Sec n)
    (fun i l => (two (f i) (g l) : Sec (n + 2) →L[ℂ] Sec n)) hΓ x

/-- The filter sees at least this much. -/
theorem filter_ge {n : ℕ} (φ : Sec (n + 2)) :
    Real.log 2 / 8 * ‖out (win ρ 0) n (∑ i, two (T.f i) (T.g i) φ)‖ ^ 2
        - Real.log (3 / 2) * ((∑ i, ∑ l, ‖out (win ρ 0) n (two (T.f i) (T.g l) φ)‖ ^ 2)
          + 64 * (avg (cnt (win ρ 0)) (wf φ) - ((T.modes 0).map fun w => ‖ann w φ‖ ^ 2).sum))
      ≤ (inner ℂ φ (T.op 0 (n + 2) φ) : ℂ).re := by
  have he : Orthonormal ℂ (modeFam T) := by
    have h := FiltersAux.orthonormal_fam T 0
    rwa [fam_zero] at h
  have hdfc : avg (cnt (win ρ 0)) (wf φ) - ((T.modes 0).map fun w => ‖ann w φ‖ ^ 2).sum
      = dfc (modeFam T) (win ρ 0) φ := by
    rw [sum_modes]
    exact dfc_eq (modeFam T) he (measurableSet_win ρ 0) (suppIn_modeFam T) φ
  rw [hdfc]
  have hΓ := isStarProjection_gamma T n
  have hf : ∀ i, ‖T.f i‖ ≤ 1 := fun i => (T.orth.1 (.inl (.inl i))).le
  have hg : ∀ i, ‖T.g i‖ ≤ 1 := fun i => (T.orth.1 (.inl (.inr i))).le
  have hTT := re_filtT T.f T.g (empt (T.modes 0)) n hΓ φ
  have hSS := re_filtS T.f T.g (empt (T.modes 0)) n hΓ φ
  have hop : (inner ℂ φ (T.op 0 (n + 2) φ) : ℂ).re
      = Real.log 2 * (inner ℂ φ (filtT T.f T.g (empt (T.modes 0)) (n + 2) φ) : ℂ).re
        - Real.log (3 / 2)
          * (inner ℂ φ (filtS T.f T.g (empt (T.modes 0)) (n + 2) φ) : ℂ).re := by
    have h : T.op 0 (n + 2)
        = ((Real.log 2 : ℝ) : ℂ) • filtT T.f T.g (empt (T.modes 0)) (n + 2)
          - ((Real.log (3 / 2) : ℝ) : ℂ) • filtS T.f T.g (empt (T.modes 0)) (n + 2) := by
      unfold Test.op
      simp only [shiftOrb_zero]
    rw [h]
    exact re_inner_sub_smul (H := Sec (n + 2)) (Real.log 2) (Real.log (3 / 2))
      (filtT T.f T.g (empt (T.modes 0)) (n + 2)) (filtS T.f T.g (empt (T.modes 0)) (n + 2)) φ
  rw [hTT, hSS] at hop
  rw [hop]
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : (0 : ℝ) ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have h4 := norm_out_le_gamma T (∑ i, two (T.f i) (T.g i) φ)
  have h5 : ∑ i, ∑ l, ‖empt (T.modes 0) n (two (T.f i) (T.g l) φ)‖ ^ 2
      ≤ (∑ i, ∑ l, ‖out (win ρ 0) n (two (T.f i) (T.g l) φ)‖ ^ 2)
        + 64 * dfc (modeFam T) (win ρ 0) φ := by
    have h6 : (∑ _i : Fin 8, ∑ _l : Fin 8, dfc (modeFam T) (win ρ 0) φ)
        = 64 * dfc (modeFam T) (win ρ 0) φ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← h6, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => norm_gamma_two_le T φ (hf i) (hg l)
  have h7 := mul_le_mul_of_nonneg_left h5 h3
  have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) h2
  linarith

end

end Results.Wall.DenseAux
