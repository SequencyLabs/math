import Results.Wall.Coercive
import Results.Wall.Insertion
import Results.Wall.Smear

/-! Package A30: (7.3) for fixed positions of the pair.  `H^♭_n` is above `H'_n` minus a constant,
`H'_n` is above the comparison Hamiltonian plus the local bounds, and Corollary 6.2 bounds the
comparison Hamiltonian from below with the pair inserted. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace PairPositive

/-- Removing the window of the situation costs at most `γ ‖Φ‖²`. -/
theorem ham_le_flat (P : Par) (S : Sit P) (m : ℕ) (Φ : H1State m) :
    (S.ham m).en Φ ≤ (S.flat m).en Φ + S.γ * Φ.normSq := by
  have hsplit : S.W.tot m = S.W.M S.j m + S.W.rem S.j m := by
    unfold Wins.tot Wins.rem
    rw [Finset.filter_ne', Finset.add_sum_erase _ (fun i => S.W.M i m) (Finset.mem_univ S.j)]
  have hB : (inner ℂ Φ.toL2 (((S.γ : ℂ) • S.W.tot m) Φ.toL2) : ℂ)
      = (S.γ : ℂ) * inner ℂ Φ.toL2 (S.W.M S.j m Φ.toL2)
        + inner ℂ Φ.toL2 (((S.γ : ℂ) • S.W.rem S.j m) Φ.toL2) := by
    rw [hsplit, smul_add, _root_.add_apply, inner_add_right, _root_.smul_apply, inner_smul_right]
  have hM : (inner ℂ Φ.toL2 (S.W.M S.j m Φ.toL2) : ℂ).re ≤ Φ.normSq := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h1 : ‖S.W.M S.j m Φ.toL2‖ ≤ ‖Φ.toL2‖ :=
      ((S.W.M S.j m).le_of_opNorm_le (S.W.norm S.j m) Φ.toL2).trans_eq (one_mul _)
    rw [← Φ.norm_toL2_sq, sq]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have e1 : (S.ham m).en Φ
      = (∑ s, ∑ j, ∑ a, ∫ x : Pos m, (1 : ℝ) / 2 * ‖Φ.grad j a s x‖ ^ 2)
        + avg (coulomb S.mol m) Φ.ψ
        + (inner ℂ Φ.toL2 (((S.γ : ℂ) • S.W.tot m) Φ.toL2) : ℂ).re :=
    Coercive.en_eq (S.ham m) Φ
  have e2 : (S.flat m).en Φ
      = (∑ s, ∑ j, ∑ a, ∫ x : Pos m, (1 : ℝ) / 2 * ‖Φ.grad j a s x‖ ^ 2)
        + avg (coulomb S.mol m) Φ.ψ
        + (inner ℂ Φ.toL2 (((S.γ : ℂ) • S.W.rem S.j m) Φ.toL2) : ℂ).re :=
    Coercive.en_eq (S.flat m) Φ
  rw [e1, e2, hB, Complex.add_re, Complex.re_ofReal_mul]
  have := mul_le_mul_of_nonneg_left hM S.γ0
  linarith

/-- A point of the window is far from the nuclei, so smearing does not change their potential. -/
theorem npot_eq (P : Par) (S : Sit P) {x : E3} (hx : ‖x‖ ≤ 4 * P.ρ) :
    npot P.σ.g S.mol x = npot cou S.mol x := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfar : P.σ.η ≤ ‖x - S.mol.pos m‖ := by
    have h1 := S.free m
    have h2 := norm_sub_norm_le (S.mol.pos m) x
    rw [norm_sub_rev] at h2
    have := P.ηρ
    have := P.ρ0
    linarith
  rw [P.σ.g_eq hfar]

/-- The smeared repulsion by the pair is below the Coulomb repulsion on average. -/
theorem avg_g_le (σ : Smear) {n : ℕ} (x₁ x₂ : E3) (Φ : H1State n) :
    avg (fun y => ∑ i, (σ.g (x₁ - y i) + σ.g (x₂ - y i))) Φ.ψ
      ≤ avg (fun y => ∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) Φ.ψ := by
  refine Finset.sum_le_sum fun s _ => ?_
  have icou : ∀ (x₀ : E3) (i : Fin n),
      Integrable fun y => cou (x₀ - y i) * ‖Φ.ψ s y‖ ^ 2 := by
    intro x₀ i
    refine ((Φ.coulomb_integrable s).1 i x₀).congr (Eventually.of_forall fun y => ?_)
    simp only [cou, norm_sub_rev (y i)]
    ring
  have icou' : Integrable fun y => (∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) * ‖Φ.ψ s y‖ ^ 2 := by
    simp only [Finset.sum_mul, add_mul]
    exact integrable_finsetSum _ fun i _ => (icou x₁ i).add (icou x₂ i)
  have hae : ∀ x₀ : E3, ∀ᵐ y : Pos n, ∀ i, σ.g (x₀ - y i) ≤ cou (x₀ - y i) := by
    intro x₀
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin n => (volume : Measure E3)) i x₀]
      with y hy
    exact σ.g_le (sub_ne_zero.2 (Ne.symm hy))
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) icou' ?_
  · exact mul_nonneg (Finset.sum_nonneg fun i _ =>
      add_nonneg (σ.g_bounds _).1 (σ.g_bounds _).1) (sq_nonneg _)
  · filter_upwards [hae x₁, hae x₂] with y h1 h2
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun i _ => add_le_add (h1 i) (h2 i)) (sq_nonneg _)

end PairPositive

open PairPositive

/-- (7.3) for fixed positions `x₁`, `x₂` of the pair, both within `4ρ` of the window. -/
theorem pair_positive (P : Par) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (S : Sit P) (x₁ x₂ : E3),
    ‖x₁‖ ≤ 4 * P.ρ → ‖x₂‖ ≤ 4 * P.ρ → ∀ Φ : H1State S.n,
      c * (kinOn P.D Φ + avg (fun y => cnt P.D y ^ 2) Φ.ψ + Φ.normSq)
        ≤ (S.flat S.n).en Φ + avg (fun y => ∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) Φ.ψ
          - (npot cou S.mol x₁ + npot cou S.mol x₂) * Φ.normSq - S.E * Φ.normSq
          + C * Φ.normSq := by
  obtain ⟨c, C₁, hc, hC₁, hadm⟩ := exists_adm P
  obtain ⟨C₂, hC₂, hins⟩ := insert_two P
  refine ⟨c, 2 * C₁ + C₂ + c + 1, hc, by linarith, ?_⟩
  intro S x₁ x₂ h₁ h₂ Φ
  obtain ⟨A, hex, hmol, hE, hle⟩ := hadm S
  have hN : 0 ≤ Φ.normSq := Coercive.normSq_nonneg Φ
  have hA := hle S.n Φ
  have hI := hins A hex S.n x₁ x₂ Φ
  rw [hmol, npot_eq P S h₁, npot_eq P S h₂] at hI
  have hflat := ham_le_flat P S S.n Φ
  have hav := avg_g_le P.σ x₁ x₂ Φ
  have hγ : S.γ * Φ.normSq ≤ 1 * Φ.normSq :=
    mul_le_mul_of_nonneg_right (S.γ1.trans (by norm_num)) hN
  have hinf : (S.E - C₁ - C₂) * Φ.normSq ≤ ((A.ham (S.n + 2)).inf - C₂) * Φ.normSq :=
    mul_le_mul_of_nonneg_right (by linarith) hN
  linarith

end Results.Wall
