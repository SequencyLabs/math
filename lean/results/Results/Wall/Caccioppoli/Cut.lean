import Results.Wall.Regularity

/-! Package A40, helpers: the cut-off in `x` and `c` of (11.3), with bounds free of `n`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Cacc

/-- `z ↦ (z 0, z 1)`, that is `(x, c)`. -/
def xc (n : ℕ) : Pos (n + 2) →L[ℝ] E3 × E3 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 1)

/-- The projection to `(x, c)` has norm at most one. -/
theorem norm_xc_le (n : ℕ) : ‖xc n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, Prod.norm_def]
  exact max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)

/-- Uniform bounds for a compactly supported function composed with the projection. -/
theorem smoothBdd_comp {F : E3 × E3 → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (n : ℕ) :
    SmoothBdd fun z : Pos (n + 2) => F (xc n z) := by
  refine ⟨hF.comp (xc n).contDiff, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hF.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.2 le_top))
  refine ⟨C, fun z => ?_⟩
  have e : (fun z : Pos (n + 2) => F (xc n z)) = F ∘ xc n := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right (xc n) hF z
    (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hC _)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (norm_xc_le n)

/-- A cut-off `ϖ(x, c)` for (11.3): it is 1 for `|x| ≤ ρ`, `|c| ≤ 2.7ρ` and supported in
`|x| ≤ 2ρ`, `|c| ≤ 2.9ρ`; the bound of `|∇ϖ|²` does not depend on `n`. -/
theorem exists_cut {ρ : ℝ} (hρ : 0 < ρ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∃ ϖ : Pos (n + 2) → ℝ,
    SmoothBdd ϖ ∧ Blind ρ ϖ ∧
    (∀ z, ϖ z ≠ 0 → z ∈ pairJ ρ n ∧ ‖z 0‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ) ∧
    (∀ z, ϖ z ^ 2 ≤ 1) ∧ (∀ z, gradSq ϖ z ≤ B) ∧ (∀ z, z ∉ pairJ ρ n → gradSq ϖ z = 0) ∧
    ∀ z, ‖z 0‖ ≤ ρ → ‖z 1‖ ≤ 27 / 10 * ρ → ϖ z = 1 ∧ ∀ j a, pd ϖ j a z = 0 := by
  let η : ContDiffBump (0 : E3) := ⟨3 / 2 * ρ, 2 * ρ, by positivity, by linarith⟩
  let ζ : ContDiffBump (0 : E3) := ⟨14 / 5 * ρ, 29 / 10 * ρ, by positivity, by linarith⟩
  set F : E3 × E3 → ℝ := fun p => η p.1 * ζ p.2 with hF
  have sF : ContDiff ℝ ∞ F := (η.contDiff.comp contDiff_fst).mul (ζ.contDiff.comp contDiff_snd)
  have supp : ∀ p, F p ≠ 0 → ‖p.1‖ < 2 * ρ ∧ ‖p.2‖ < 29 / 10 * ρ := by
    intro p hp
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
    have m1 : p.1 ∈ Function.support η := h1
    have m2 : p.2 ∈ Function.support ζ := h2
    rw [η.support_eq, mem_ball_zero_iff] at m1
    rw [ζ.support_eq, mem_ball_zero_iff] at m2
    exact ⟨m1, m2⟩
  set K : Set (E3 × E3) := Metric.closedBall 0 (2 * ρ) ×ˢ Metric.closedBall 0 (29 / 10 * ρ)
    with hK
  have sub : Function.support F ⊆ K := fun p hp => by
    have h := supp p hp
    exact ⟨mem_closedBall_zero_iff.2 h.1.le, mem_closedBall_zero_iff.2 h.2.le⟩
  have cK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have cF : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact cK sub
  have tsub : tsupport F ⊆ K := closure_minimal sub cK.isClosed
  obtain ⟨B, hB⟩ := (cF.fderiv ℝ).exists_bound_of_continuous
    (sF.continuous_fderiv (by simp))
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨∑ _a : Fin 3, B ^ 2 + (1 / 4) * ∑ _a : Fin 3, B ^ 2, by positivity, fun n => ?_⟩
  set ϖ : Pos (n + 2) → ℝ := fun z => F (xc n z) with hϖ
  have inJ : ∀ z : Pos (n + 2), ‖z 0‖ ≤ 2 * ρ → ‖z 1‖ ≤ 29 / 10 * ρ → z ∈ pairJ ρ n := by
    intro z h0 h1
    have e : ‖(1 / 2 : ℝ) • z 0‖ = 1 / 2 * ‖z 0‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    constructor
    · have := norm_add_le (z 1) ((1 / 2 : ℝ) • z 0)
      linarith
    · have := norm_sub_le (z 1) ((1 / 2 : ℝ) • z 0)
      linarith
  have pdϖ : ∀ (z : Pos (n + 2)) j a, pd ϖ j a z
      = fderiv ℝ F (xc n z) (xc n (Pi.single j (EuclideanSpace.single a 1))) := by
    intro z j a
    have h := ((sF.differentiable (by simp)) (xc n z)).hasFDerivAt.comp z (xc n).hasFDerivAt
    have e : ϖ = F ∘ xc n := rfl
    unfold pd
    rw [e, h.fderiv]
    rfl
  have zero : ∀ (z : Pos (n + 2)) (j : Fin n) a, pd ϖ j.succ.succ a z = 0 := by
    intro z j a
    have e : xc n (Pi.single j.succ.succ (EuclideanSpace.single a (1 : ℝ))) = 0 := by
      have h0 : (0 : Fin (n + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
      have h1 : (1 : Fin (n + 2)) ≠ j.succ.succ := by
        rw [← Fin.succ_zero_eq_one]
        exact (Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm
      exact Prod.ext (by simp [xc])
        (by simp [xc, Pi.single_eq_of_ne h1])
    rw [pdϖ, e, map_zero]
  have pdle : ∀ (z : Pos (n + 2)) j a, pd ϖ j a z ^ 2 ≤ B ^ 2 := by
    intro z j a
    have h : ‖pd ϖ j a z‖ ≤ B := by
      rw [pdϖ]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hB _)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Reg.norm_basis, mul_one]
      exact norm_xc_le n
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have blind : Blind ρ ϖ := by
    refine ⟨fun π z => rfl, fun z z' h => ?_⟩
    have e : xc n z = xc n z' := Prod.ext h.1 h.2.1
    simp only [hϖ, e]
  refine ⟨ϖ, smoothBdd_comp sF cF n, blind, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h := supp (xc n z) hz
    have h0 : ‖z 0‖ < 2 * ρ := h.1
    have h1 : ‖z 1‖ < 29 / 10 * ρ := h.2
    exact ⟨inJ z h0.le h1.le, h0.le, by linarith⟩
  · intro z
    have h0 : 0 ≤ ϖ z := mul_nonneg η.nonneg ζ.nonneg
    have h1 : ϖ z ≤ 1 :=
      (mul_le_of_le_one_left ζ.nonneg η.le_one).trans ζ.le_one
    exact pow_le_one₀ h0 h1
  · intro z
    unfold gradSq
    rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
    have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
    have w1 : wt (Fin.succ (0 : Fin (n + 1))) = 1 / 4 := rfl
    have rest : ∑ j : Fin n, wt j.succ.succ * ∑ a, pd ϖ j.succ.succ a z ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [zero]
    rw [w0, w1, rest, one_mul, add_zero]
    refine add_le_add (Finset.sum_le_sum fun a _ => pdle z 0 a) ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => pdle z _ a) (by norm_num)
  · intro z hz
    have h : xc n z ∉ tsupport F := fun h => by
      have m := tsub h
      exact hz (inJ z (mem_closedBall_zero_iff.1 m.1) (mem_closedBall_zero_iff.1 m.2))
    have d : fderiv ℝ F (xc n z) = 0 := fderiv_of_notMem_tsupport ℝ h
    unfold gradSq
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [pdϖ, d]
  · intro z h0 h1
    have one : ∀ p : E3 × E3, ‖p.1‖ < 3 / 2 * ρ → ‖p.2‖ < 14 / 5 * ρ → F p = 1 := by
      intro p p0 p1
      have a1 : η p.1 = 1 := η.one_of_mem_closedBall (mem_closedBall_zero_iff.2 p0.le)
      have a2 : ζ p.2 = 1 := ζ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 p1.le)
      simp only [hF, a1, a2, mul_one]
    have l0 : ‖(xc n z).1‖ < 3 / 2 * ρ := lt_of_le_of_lt h0 (by linarith)
    have l1 : ‖(xc n z).2‖ < 14 / 5 * ρ := lt_of_le_of_lt h1 (by linarith)
    refine ⟨one _ l0 l1, fun j a => ?_⟩
    have ev : F =ᶠ[𝓝 (xc n z)] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds l0,
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds l1] with p p0 p1
      exact one p p0 p1
    rw [pdϖ, ev.fderiv_eq]
    simp

end Results.Wall.Cacc
