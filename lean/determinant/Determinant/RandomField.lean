/-
The second random matrix: spread-out unit fields exist.
-/
module

public import Determinant.Gaussian.Concentration
public import Determinant.Gaussian.Quadratic
public import Determinant.Nets
public import Determinant.Spread
public import Determinant.RandomField.Good

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant

/-- The choice of the parameters: `t`, `κ`, `s`, `τ`, `η` and a lower bound for `N`, in this order,
depending on `α` only. -/
theorem Second.exists_parameters {α C₄ : ℝ} (hα : 0 < α) (hC₄ : 0 ≤ C₄) :
    ∃ (t κ s τ η : ℝ) (N₀ : ℕ), 0 ≤ t ∧ 0 < κ ∧ 4 * C₄ / κ ≤ (t / 2) ^ 2 ∧ 0 < s ∧ s ≤ 1 / 10 ∧
      6 * s ≤ α ∧ 4 * t ^ 2 + 3 * s + 3 * κ * s ≤ α ∧ 0 < τ ∧ τ ≤ 1 / 10 ∧ 20 * τ ≤ s ∧
      6 * τ ≤ t ∧ 0 < η ∧ η ≤ 1 ∧ 2 * Real.log (3 / τ) + 5 ≤ τ ^ 2 / (80 * η) ∧ 12 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → 10 / τ ≤ N ∧ 160 / τ ^ 2 ≤ N ∧
        ∫⁻ g, ENNReal.ofReal (|‖(√(N : ℝ))⁻¹ • g‖ ^ 2 - 1| - s) ∂stdGaussian (Vec N) ≤
          ENNReal.ofReal (s / 20 / N) := by
  set t := √(α / 8) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = α / 8 := Real.sq_sqrt (by positivity)
  set κ := 16 * C₄ / t ^ 2 + 1 with hκ
  have hκ1 : 1 ≤ κ := le_add_of_nonneg_left (by positivity)
  have hκ0 : 0 < κ := by linarith
  set s := min (1 / 10) (α / (6 * (1 + κ))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 10 := min_le_left _ _
  have hs2 : s * (6 * (1 + κ)) ≤ α := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  set τ := min (s / 20) (t / 6) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ ≤ s / 20 := min_le_left _ _
  have hτ2 : τ ≤ t / 6 := min_le_right _ _
  have hτ3 : τ ≤ 1 / 10 := by linarith
  have hlog : 0 ≤ Real.log (3 / τ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hτ0]; linarith)
  set K := 2 * Real.log (3 / τ) + 5 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨N₁, hN₁⟩ := lintegral_radius hs0 (by linarith) (by positivity : 0 < s / 20)
  refine ⟨t, κ, s, τ, min 1 (τ ^ 2 / (80 * K)),
    max (max 12 N₁) (max ⌈10 / τ⌉₊ ⌈160 / τ ^ 2⌉₊), ht0.le, hκ0, ?_, hs0, hs1, ?_, ?_, hτ0, hτ3,
    by linarith, by linarith, lt_min one_pos (by positivity), min_le_left _ _, ?_,
    (le_max_left _ _).trans (le_max_left _ _), fun N hN => ⟨?_, ?_, ?_⟩⟩
  · rw [div_le_iff₀ hκ0, hκ]
    have h1 : (t / 2) ^ 2 * (16 * C₄ / t ^ 2 + 1) = 4 * C₄ + t ^ 2 / 4 := by field_simp; ring
    rw [h1]
    linarith [sq_nonneg t]
  · nlinarith
  · rw [ht2]; nlinarith
  · have h1 : min 1 (τ ^ 2 / (80 * K)) ≤ τ ^ 2 / (80 * K) := min_le_right _ _
    have h2 : 0 < min 1 (τ ^ 2 / (80 * K)) := lt_min one_pos (by positivity)
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  · exact (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  · exact (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  · exact hN₁ N (((le_max_right _ _).trans (le_max_left _ _)).trans hN)

/-- **Spread-out unit fields.**  Let `w` be a unit field in `ℝ^J` whose Gram matrix is at most `η`.
For a suitable random `N × J` matrix `L` the field `renorm L ∘ w` is spread out, with probability at
least one half, and `renorm L` is Lipschitz in the mean with a universal constant. -/
theorem randomField : ∃ C : ℝ, ∀ α : ℝ, 0 < α → ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧ η ≤ 1 ∧
    ∀ (N J : ℕ), N₀ ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (w : Ω → Vec J) (v : Ω → Vec N), Measurable w → Measurable v → (∀ x, ‖w x‖ = 1) →
      (∀ x, ‖v x‖ ≤ 1) → μ.real Set.univ = N →
      (∀ b : Vec J, ∫ x, ⟪b, w x⟫_ℝ ^ 2 ∂μ ≤ η * ‖b‖ ^ 2) →
      (∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (_ : IsProbabilityMeasure P)
        (L : Ω' → Vec J →L[ℝ] Vec N) (good : Set Ω'), Measurable L ∧
        (∀ y y' : Vec J, ∫⁻ ω, ‖renorm (L ω) y - renorm (L ω) y'‖ₑ ^ 2 ∂P ≤
          ENNReal.ofReal (C * ‖y - y'‖ ^ 2)) ∧
        P goodᶜ ≤ ENNReal.ofReal (1 / 2) ∧
        ∀ ω ∈ good, (∀ᵐ x ∂μ, L ω (w x) ≠ 0) ∧
          Spread μ (fun x => renorm (L ω) (w x)) v α := by
  obtain ⟨C, hC⟩ := Second.mean_lipschitz
  obtain ⟨C₄, hC₄0, hC₄⟩ := Second.lintegral_large
  refine ⟨C, fun α hα => ?_⟩
  obtain ⟨t, κ, s, τ, η, N₀, ht, hκ, hκt, hs, hs1, hsα, hα', hτ0, hτ1, hτs, hτt, hη0, hη1, hE,
    hN12, hN₀⟩ := Second.exists_parameters hα hC₄0
  refine ⟨η, N₀, hη0, hη1, fun N J hN Ω _ μ _ w v hw hv hw1 hv1 hμ hη hv2 => ?_⟩
  obtain ⟨hN1, hN2, hN3⟩ := hN₀ N hN
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have D : Second.Data μ w v η τ :=
    ⟨hN0, hw, hv, hw1, hv1, hμ, hη, hv2, hη0, hη1, hτ0, hτ1, hE, hN1, hN2⟩
  have hm : 0 < √(κ / (4 * N)) := Real.sqrt_pos.2 (by positivity)
  have hm2 : √(κ / (4 * N)) ^ 2 = κ / (4 * N) := Real.sq_sqrt (by positivity)
  refine ⟨Second.Mat N J, inferInstance, stdGaussian (Second.Mat N J), inferInstance, Second.fieldL,
    {Z | (∀ᵐ x ∂μ, Second.fieldL Z (w x) ≠ 0) ∧
      Spread μ (fun x => renorm (Second.fieldL Z) (w x)) v α},
    Second.measurable_fieldL, hC N J (by omega), ?_, fun Z hZ => hZ⟩
  refine D.measure_bad_le hs hs1 ht hm hτs hτt (fun a ha => ?_) hN3 hsα ?_
  · refine (hC₄ Ω μ N J w _ a hN0 hm hw hw1 hμ ha).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hm2]
    refine le_trans (le_of_eq ?_) hκt
    field_simp
  · rw [hm2]
    refine le_trans (le_of_eq ?_) hα'
    field_simp

end Determinant
