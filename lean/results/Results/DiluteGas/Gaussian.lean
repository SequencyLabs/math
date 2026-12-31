import Results.DiluteGas.Gaussian.Pair
import Results.DiluteGas.Gaussian.Cutoff
import Results.DiluteGas.Gaussian.Sum
import Mathlib.Algebra.Order.Chebyshev

/-! Gaussian trial states (package C10 of `notes/C/PLAN.md`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- A Gaussian state with prescribed variances in an eigenbasis of `A`. -/
theorem exists_gaussian : ∃ C : ℝ, ∀ {N : ℕ} {A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ}
    (hA : A.IsHermitian) (v : Fin N × Fin 3 → ℝ), (∀ k, 0 < v k) →
    ∃ φ : Pos N → ℝ, ContDiff ℝ ∞ φ ∧ MemLp φ 2 ∧ ∫ x, φ x ^ 2 = 1 ∧
      (∀ j a, MemLp (partialDeriv (fun x => (φ x : ℂ)) j a) 2) ∧
      kinS Finset.univ (fun x => (φ x : ℂ)) = ∑ k, 1 / (4 * v k) ∧
      (∀ j a, Integrable (fun x : Pos N => x j a * φ x ^ 2) ∧ ∫ x : Pos N, x j a * φ x ^ 2 = 0) ∧
      Integrable (fun x => quad A x * φ x ^ 2) ∧
      ∫ x, quad A x * φ x ^ 2 = ∑ k, hA.eigenvalues k * v k ∧
      ∀ τ, (∀ k, 2 * v k ≤ τ) → ∀ i j, i ≠ j → ∀ m ≤ 6,
        Integrable (fun x : Pos N => ‖x i - x j‖ ^ (2 * m) * φ x ^ 2) ∧
        ∫ x : Pos N, ‖x i - x j‖ ^ (2 * m) * φ x ^ 2 ≤ C * τ ^ m := by
  refine ⟨Gauss.Cmom, fun {N A} hA v hv => ?_⟩
  set b := hA.eigenvectorBasis with hb
  refine ⟨Gauss.phi b v, Gauss.contDiff_phi b, ?_, Gauss.integral_phi_sq b hv,
    Gauss.memLp_partialDeriv_phi b hv, Gauss.kinS_phi b hv, Gauss.integrable_coord_phi_sq b hv,
    (Gauss.quad_phi hA hv).1, (Gauss.quad_phi hA hv).2,
    fun τ hτ i j hij m hm => Gauss.pair_moment b hv hτ hij hm⟩
  rw [memLp_two_iff_integrable_sq (Gauss.contDiff_phi b).continuous.aestronglyMeasurable]
  exact Gauss.integrable_phi_sq b hv

/-- The energy of the best Gaussian at `X`, with any widths `v` in the eigenbasis of `D²W(X)`. -/
theorem exists_gaussian_state {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ {N : ℕ} {X : Pos N}
    (hX : Function.Injective X), (∀ i j, i ≠ j → a ≤ ‖X i - X j‖) →
    ∀ (v : Fin N × Fin 3 → ℝ) (τ h δ : ℝ), (∀ k, 0 < v k) → (∀ k, 2 * v k ≤ τ) → 0 ≤ h → 0 < δ →
    ∃ ψ : Pos N → ℂ, Unit1 ψ ∧ Integrable (fun x => ext N x * ‖ψ x‖ ^ 2) ∧
      en h (ext N) Finset.univ ψ ≤ ext N X
        + ∑ k, (h ^ 2 / (4 * v k) + (hessian_isHermitian hX).eigenvalues k * v k / 2)
        + C * (N * τ ^ (3 / 2 : ℝ) + τ ^ 3 * √(N * ∑ k, 1 / (4 * v k))) + δ := by
  set K4 : ℝ := 250 * (a ^ 4)⁻¹ with hK4
  set K6 : ℝ := 250 * (a ^ 6)⁻¹ with hK6
  have hK40 : 0 ≤ K4 := by positivity
  have hK60 : 0 ≤ K6 := by positivity
  have hCn : 0 ≤ Gauss.Cnear := mul_nonneg (by norm_num) Gauss.Cmom_pos.le
  have hCf : 0 ≤ Gauss.Cfar := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨max (Gauss.Cnear * K4) (Gauss.Cfar * K6), fun {N X} hX hsep v τ h δ hv hτv hh hδ => ?_⟩
  set hA := hessian_isHermitian hX with hAdef
  set b := hA.eigenvectorBasis with hb
  set φ := Gauss.phi b v with hφ
  have hφs : ContDiff ℝ ∞ φ := Gauss.contDiff_phi b
  have hφc : Continuous φ := hφs.continuous
  -- the pair remainders
  set T : Fin N → ℝ := fun i => ∑ c : Fin 3, ∫ x, (fderiv ℝ φ x (unit (i, c))) ^ 2 with hT
  have hT0 : ∀ i, 0 ≤ T i := fun i =>
    Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _
  have hpair : ∀ i j : Fin N, i < j →
      Integrable (fun u => pairRem (X i - X j) (u i - u j) * φ u ^ 2) ∧
        ∫ u, pairRem (X i - X j) (u i - u j) * φ u ^ 2
          ≤ Gauss.Cnear * (τ * √τ) / ‖X i - X j‖ ^ 4
            + Gauss.Cfar * τ ^ 3 * √(T i) / ‖X i - X j‖ ^ 6 := fun i j hij =>
    Gauss.pair_bound b hv hτv hij.ne (hX.ne hij.ne)
  set R : Pos N → ℝ :=
    fun u => ∑ i : Fin N, ∑ j : Fin N with i < j, pairRem (X i - X j) (u i - u j) with hR
  have hRsum : ∀ u, R u * φ u ^ 2
      = ∑ i : Fin N, ∑ j : Fin N with i < j, pairRem (X i - X j) (u i - u j) * φ u ^ 2 := by
    intro u
    simp only [hR, Finset.sum_mul]
  have hRint : ∀ i : Fin N, Integrable fun u =>
      ∑ j : Fin N with i < j, pairRem (X i - X j) (u i - u j) * φ u ^ 2 := fun i =>
    integrable_finsetSum _ fun j hj => (hpair i j (Finset.mem_filter.1 hj).2).1
  have hRi : Integrable fun u => R u * φ u ^ 2 := by
    simp only [hRsum]
    exact integrable_finsetSum _ fun i _ => hRint i
  have hRle : ∫ u, R u * φ u ^ 2 ≤ max (Gauss.Cnear * K4) (Gauss.Cfar * K6)
      * (N * τ ^ (3 / 2 : ℝ) + τ ^ 3 * √(N * ∑ k, 1 / (4 * v k))) := by
    have hsumT : ∑ i, T i = ∑ k, 1 / (4 * v k) := by
      rw [← Gauss.kinS_phi b hv, Gauss.kinS_real (hφs.differentiable (by simp))]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [hR]
    have hτ : 0 < τ :=
      lt_of_lt_of_le (by have := hv (⟨0, hN⟩, 0); linarith) (hτv (⟨0, hN⟩, 0))
    have h32 : τ ^ (3 / 2 : ℝ) = τ * √τ := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ,
        Real.rpow_one]
    have hi : ∀ i : Fin N, ∫ u, ∑ j : Fin N with i < j,
        pairRem (X i - X j) (u i - u j) * φ u ^ 2
        ≤ Gauss.Cnear * K4 * (τ * √τ) + Gauss.Cfar * K6 * (τ ^ 3 * √(T i)) := by
      intro i
      rw [integral_finsetSum _ fun j hj => (hpair i j (Finset.mem_filter.1 hj).2).1]
      set A4 := Gauss.Cnear * (τ * √τ) with hA4
      set A6 := Gauss.Cfar * τ ^ 3 * √(T i) with hA6
      have hA40 : 0 ≤ A4 := mul_nonneg hCn (by positivity)
      have hA60 : 0 ≤ A6 := mul_nonneg (mul_nonneg hCf (by positivity)) (Real.sqrt_nonneg _)
      have hsub : ({j | i < j} : Finset (Fin N)) ⊆ ({j | j ≠ i} : Finset (Fin N)) := fun j hj =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.ne'⟩
      have h4 : ∑ j with j ≠ i, (‖X i - X j‖ ^ 4)⁻¹ ≤ K4 := Gauss.sum_inv_four_le ha hsep i
      have h6 : ∑ j with j ≠ i, (‖X i - X j‖ ^ 6)⁻¹ ≤ K6 := Gauss.sum_inv_six_le ha hsep i
      calc ∑ j with i < j, ∫ u, pairRem (X i - X j) (u i - u j) * φ u ^ 2
          ≤ ∑ j with i < j, (A4 * (‖X i - X j‖ ^ 4)⁻¹ + A6 * (‖X i - X j‖ ^ 6)⁻¹) :=
            Finset.sum_le_sum fun j hj => by
              simpa only [div_eq_mul_inv] using (hpair i j (Finset.mem_filter.1 hj).2).2
        _ ≤ ∑ j with j ≠ i, (A4 * (‖X i - X j‖ ^ 4)⁻¹ + A6 * (‖X i - X j‖ ^ 6)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
        _ = A4 * ∑ j with j ≠ i, (‖X i - X j‖ ^ 4)⁻¹
              + A6 * ∑ j with j ≠ i, (‖X i - X j‖ ^ 6)⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ A4 * K4 + A6 * K6 := add_le_add (mul_le_mul_of_nonneg_left h4 hA40)
              (mul_le_mul_of_nonneg_left h6 hA60)
        _ = _ := by rw [hA4, hA6]; ring
    have hcs : ∑ i, √(T i) ≤ √(N * ∑ i, T i) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => √(T i))
      simpa only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (hT0 _)] using this
    simp only [hRsum]
    rw [integral_finsetSum _ fun i _ => hRint i]
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← hsumT, h32, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · refine mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left hcs (by positivity))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _))
        (le_trans (mul_nonneg hCf hK60) (le_max_right _ _))
  -- the potential of the Gaussian centred at `X`
  obtain ⟨L, hL⟩ := confined_taylor hX
  have hLu : ∀ u : Pos N, L u * φ u ^ 2
      = ∑ p : Fin N × Fin 3, L (unit p) * (u p.1 p.2 * φ u ^ 2) := fun u => by
    conv_lhs => rw [← sum_smul_unit u]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_eq_mul, sum_smul_unit]
    ring
  have hLi : Integrable fun u => L u * φ u ^ 2 := by
    simp only [hLu]
    exact integrable_finsetSum _ fun p _ =>
      (Gauss.integrable_coord_phi_sq b hv p.1 p.2).1.const_mul _
  have hL0 : ∫ u, L u * φ u ^ 2 = 0 := by
    simp only [hLu]
    rw [integral_finsetSum _ fun p _ =>
      (Gauss.integrable_coord_phi_sq b hv p.1 p.2).1.const_mul _]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_const_mul, (Gauss.integrable_coord_phi_sq b hv p.1 p.2).2, mul_zero]
  have hq := Gauss.quad_phi hA hv
  have hφ2 := Gauss.integrable_phi_sq b hv
  have hconf : ∀ u, confined N (X + u) * φ u ^ 2
      = confined N X * φ u ^ 2 + L u * φ u ^ 2
        + 2⁻¹ * (quad (hessian N X) u * φ u ^ 2) + R u * φ u ^ 2 := fun u => by
    rw [hL u]
    ring
  have i1 : Integrable fun u => confined N X * φ u ^ 2 + L u * φ u ^ 2 :=
    (hφ2.const_mul _).add hLi
  have i2 : Integrable fun u => confined N X * φ u ^ 2 + L u * φ u ^ 2
      + 2⁻¹ * (quad (hessian N X) u * φ u ^ 2) := i1.add (hq.1.const_mul _)
  have hci : Integrable fun u => confined N (X + u) * φ u ^ 2 := by
    simp only [hconf]
    exact i2.add hRi
  have hcv : ∫ u, confined N (X + u) * φ u ^ 2
      = confined N X + 2⁻¹ * (∑ k, hA.eigenvalues k * v k) + ∫ u, R u * φ u ^ 2 := by
    simp only [hconf]
    rw [integral_add i2 hRi, integral_add i1 (hq.1.const_mul _),
      integral_add (hφ2.const_mul _) hLi, integral_const_mul, integral_const_mul, hL0,
      Gauss.integral_phi_sq b hv, hq.2, mul_one, add_zero]
  -- the shifted Gaussian
  set g : Pos N → ℝ := fun x => φ (x - X) with hg
  have hgs : ContDiff ℝ ∞ g := hφs.comp (contDiff_id.sub contDiff_const)
  have hg2 : Integrable fun x => g x ^ 2 := hφ2.comp_sub_right X
  have hg1 : ∫ x, g x ^ 2 = 1 :=
    (integral_sub_right_eq_self (fun x => φ x ^ 2) X).trans (Gauss.integral_phi_sq b hv)
  have hgd : ∀ (x : Pos N) p, fderiv ℝ g x (unit p) = fderiv ℝ φ (x - X) (unit p) :=
    fun x p => by rw [hg, fderiv_comp_sub]
  have hgdi : ∀ j c, Integrable fun x => (fderiv ℝ g x (unit (j, c))) ^ 2 := fun j c => by
    simp only [hgd]
    exact (Gauss.integrable_sq_fderiv_phi b hv (j, c)).comp_sub_right X
  have hgk : kinS Finset.univ (fun x => (g x : ℂ)) = ∑ k, 1 / (4 * v k) := by
    rw [Gauss.kinS_real (hgs.differentiable (by simp)), ← Gauss.kinS_phi b hv,
      Gauss.kinS_real (hφs.differentiable (by simp))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [hgd]
    exact integral_sub_right_eq_self (fun x => (fderiv ℝ φ x (unit (j, c))) ^ 2) X
  set c₀ : ℝ := ext N X - confined N X with hc₀
  have hext : ∀ x, ext N x = confined N x + c₀ := fun x => by
    rw [hc₀]; simp only [ext]; ring
  have hcg : Integrable fun x => confined N x * g x ^ 2 := by
    refine (hci.comp_sub_right X).congr (ae_of_all _ fun x => ?_)
    simp only [hg, add_sub_cancel]
  have hcgv : ∫ x, confined N x * g x ^ 2 = ∫ u, confined N (X + u) * φ u ^ 2 := by
    rw [← integral_sub_right_eq_self (fun u => confined N (X + u) * φ u ^ 2) X]
    simp only [hg, add_sub_cancel]
  have hWe : ∀ x, ext N x * g x ^ 2 = confined N x * g x ^ 2 + c₀ * g x ^ 2 := fun x => by
    rw [hext]; ring
  have hW : Integrable fun x => ext N x * g x ^ 2 := by
    simp only [hWe]
    exact hcg.add (hg2.const_mul _)
  have hWv : ∫ x, ext N x * g x ^ 2 = ext N X + 2⁻¹ * (∑ k, hA.eigenvalues k * v k)
      + ∫ u, R u * φ u ^ 2 := by
    simp only [hWe]
    rw [integral_add hcg (hg2.const_mul _), integral_const_mul, hg1, hcgv, hcv, hc₀]
    ring
  obtain ⟨ψ, h1, h2, h3⟩ := Gauss.exists_compact_state hgs hg2 hg1 hgdi hW h hδ
  refine ⟨ψ, h1, h2, h3.trans (add_le_add ?_ le_rfl)⟩
  have hsum : ∑ k, (h ^ 2 / (4 * v k) + hA.eigenvalues k * v k / 2)
      = h ^ 2 * (∑ k, 1 / (4 * v k)) + 2⁻¹ * ∑ k, hA.eigenvalues k * v k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => by ring)
      (Finset.sum_congr rfl fun k _ => by ring)
  have hen : en h (ext N) Finset.univ (fun x => (g x : ℂ))
      = h ^ 2 * (∑ k, 1 / (4 * v k)) + ∫ x, ext N x * g x ^ 2 := by
    rw [en, hgk]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hen, hWv, hsum]
  linarith

end Results.DiluteGas
