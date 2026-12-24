/-
One matrix for a sequence of translation lengths.
-/
module

public import Determinant.RoundStep.OneT

/-!
# One matrix for many translation lengths

`exists_one_step` gives a matrix `R_t` for every `t ≠ 0`.  The matrices with `N` orthonormal rows
form a compact set, and the difference form is bounded by `t² C ‖M‖²` for every matrix `M`.  So one
of the matrices works for infinitely many `t = 1/(k+1)` (`exists_frequently_step`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Matrix Topology
open Kinetic.Textbook

namespace Determinant.RoundStep

variable {d n N : ℕ}

/-- `‖A - B‖² ≤ 2 ‖A - C‖² + 2 ‖B - C‖²`. -/
theorem fro_sub_le (A B C : Matrix (Fin n) (Fin n) ℝ) :
    fro (A - B) ≤ 2 * fro (A - C) + 2 * fro (B - C) := by
  unfold fro
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (A i j - C i j + (B i j - C i j))]

/-- The entries of a matrix with orthonormal rows are at most one. -/
theorem entry_mem_Icc {R : Matrix (Fin N) (Fin n) ℝ} (hR : R * Rᵀ = 1) (a : Fin N) (i : Fin n) :
    R a i ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : ∑ j, R a j * R a j = 1 := by
    have h2 := congrFun (congrFun hR a) a
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : R a i * R a i ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun j => R a j * R a j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 h3)

/-- **Compactness.**  In a sequence of matrices with orthonormal rows one matrix is close to
infinitely many others. -/
theorem exists_near (R : ℕ → Matrix (Fin N) (Fin n) ℝ) (hR : ∀ k, R k * (R k)ᵀ = 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ m, ∃ᶠ k in atTop, fro ((R m)ᵀ * R m - (R k)ᵀ * R k) ≤ δ := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin n =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨Q', -, φ, hφ, hQ'⟩ := hK.tendsto_subseq (x := (fun k a i => R k a i :
    ℕ → Fin N → Fin n → ℝ)) fun k => fun a _ i _ => entry_mem_Icc (hR k) a i
  set Q : Matrix (Fin N) (Fin n) ℝ := Matrix.of Q'
  have hQ : Tendsto (R ∘ φ) atTop (𝓝 Q) := hQ'
  have hc : Continuous fun S : Matrix (Fin N) (Fin n) ℝ => fro (Sᵀ * S - Qᵀ * Q) := by
    unfold fro
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((((continuous_id.matrix_transpose).matrix_mul continuous_id).sub
      continuous_const).matrix_elem i j).pow 2
  have h1 : Tendsto (fun k => fro ((R (φ k))ᵀ * R (φ k) - Qᵀ * Q)) atTop (𝓝 0) := by
    have h2 := (hc.tendsto Q).comp hQ
    simpa [fro, Function.comp_def] using h2
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h1.eventually_le_const (show 0 < δ / 4 by positivity))
  refine ⟨φ m, hφ.tendsto_atTop.frequently
    (p := fun k => fro ((R (φ m))ᵀ * R (φ m) - (R k)ᵀ * R k) ≤ δ) (Eventually.frequently ?_)⟩
  filter_upwards [eventually_ge_atTop m] with k hk
  have h3 := fro_sub_le ((R (φ m))ᵀ * R (φ m)) ((R (φ k))ᵀ * R (φ k)) (Qᵀ * Q)
  have h4 := hm m le_rfl
  have h5 := hm k hk
  linarith

/-- **Rounding for a sequence of translation lengths.** -/
theorem exists_frequently_step (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), PosState ρ W lam →
        energy W ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G) →
        kp lam * ((∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
          (energy (slack lam W)).toReal) ≤ A * errJ N ρ G →
        ∃ R : Matrix (Fin N) (Fin n) ℝ, R * Rᵀ = 1 ∧
          energy (mulF R (unc lam W)) ≤ ENNReal.ofReal (B 1 ρ + K * errJ N ρ G) ∧
          ∫ x, ρ x ^ ((2 : ℝ) / d) *
            (ρ x / rph N ρ lam W x * qf ρ lam W (dev R lam) x ^ 2) ≤ K * errJ N ρ G ∧
          ∫ x, ρ x * qf ρ lam W (dev R lam) x ^ 12 ≤ K * slackMoment ρ lam W ∧
          ∃ᶠ t : ℝ in 𝓝[≠] 0, ∑ j, dform N ρ lam W (dev R lam) (t • ev j) ≤
            ENNReal.ofReal (t ^ 2 * (K * errJ N ρ G)) := by
  obtain ⟨K, hK, hstep⟩ := exists_one_step hd A hA
  refine ⟨2 * K + 2, by positivity, fun N hN ρ G hD n W lam h hEW hS => ?_⟩
  have hρ := hD.admissible
  have hi := admissible_integrable hρ
  have hE : energy W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEW
  have hJ : 0 < errJ N ρ G := errJ_pos hd hN hD
  have hX := slackMoment_pos hi h
  obtain ⟨C, hC, hform⟩ := sum_dform_le hN hρ h hE
  have ht0 (k : ℕ) : (1 : ℝ) / (k + 1) ≠ 0 := by positivity
  choose R hR hR1 hR2 hR3 hR4 using fun k : ℕ => hstep N hN ρ G hD n W lam h hEW hS _ (ht0 k)
  set J := errJ N ρ G with hJdef
  obtain ⟨m, hm⟩ := exists_near R hR (show 0 < J / (C + 1) by positivity)
  have hKJ : 0 ≤ K * J := by positivity
  refine ⟨R m, hR m, (hR1 m).trans (ENNReal.ofReal_le_ofReal (by linarith)),
    (hR2 m).trans (by linarith), (hR3 m).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hX.le
  have ht : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ht0⟩
  refine ht.frequently (hm.mono fun k hk => ?_)
  set t : ℝ := 1 / (k + 1)
  have h1 : dev (R m) lam - dev (R k) lam = (R m)ᵀ * R m - (R k)ᵀ * R k :=
    sub_sub_sub_cancel_right _ _ _
  have h2 : (dev (R m) lam - dev (R k) lam)ᵀ = dev (R m) lam - dev (R k) lam := by
    rw [Matrix.transpose_sub, dev_transpose, dev_transpose]
  have h3 : fro (dev (R m) lam - dev (R k) lam) * C ≤ J := by
    rw [h1]
    calc _ ≤ J / (C + 1) * C := mul_le_mul_of_nonneg_right hk hC
      _ = J * (C / (C + 1)) := by ring
      _ ≤ J * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) hJ.le
      _ = J := mul_one J
  calc _ ≤ ∑ j, (2 * dform N ρ lam W (dev (R k) lam) (t • ev j) +
        2 * dform N ρ lam W (dev (R m) lam - dev (R k) lam) (t • ev j)) :=
        Finset.sum_le_sum fun j _ => dform_le_add h hN _ _ _
    _ = 2 * ∑ j, dform N ρ lam W (dev (R k) lam) (t • ev j) +
        2 * ∑ j, dform N ρ lam W (dev (R m) lam - dev (R k) lam) (t • ev j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * ENNReal.ofReal (t ^ 2 * (K * J)) + 2 * ENNReal.ofReal (t ^ 2 * J) := by
        gcongr
        · exact hR4 k
        · exact (hform _ h2 t).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)))
    _ = _ := by
        have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h4, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Determinant.RoundStep
