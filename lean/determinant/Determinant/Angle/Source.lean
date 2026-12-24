/-
The auxiliary field of a round, and the root of the density times the cosine of the angle.
-/
module

public import Determinant.Angle.Gram
public import Determinant.Tolerance

/-!
# The auxiliary field and the field `√ρ cos t`

* `IsRound.dirichlet_cos_le`: `∫ |∇(√ρ cos t)|² ≤ ∫ |∇√ρ|² + A errJ`.
* `exists_source_eta`: a field `Y` of length `√ρ` with a Gram matrix of size `η` and energy at most
  `η^(-2/d) B 1 ρ + C errJ`, for `N ≥ N₀`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

variable {d N : ℕ}

/-- A real function as a field with one component. -/
def oneField (f : Rd d → ℝ) (x : Rd d) : Vec 1 := EuclideanSpace.single 0 (f x)

/-- The energy of a field with one component. -/
theorem energy_oneField (f : Rd d → ℝ) : energy (oneField f) = dirichlet f := by
  simp [energy, oneField]

/-- The length of a field with one component. -/
theorem norm_oneField (f : Rd d → ℝ) (x : Rd d) : ‖oneField f x‖ = |f x| := by
  simp [oneField]

/-- Differences of a field with one component. -/
theorem norm_oneField_sub (f : Rd d → ℝ) (x y : Rd d) :
    ‖oneField f x - oneField f y‖ = |f x - f y| := by
  rw [oneField, oneField, ← dist_eq_norm, PiLp.dist_single_same, Real.dist_eq]

/-- A multiple of a field with one component. -/
theorem smul_oneField (c f : Rd d → ℝ) :
    (fun x => c x • oneField f x) = oneField fun x => c x * f x := by
  funext x
  ext i
  simp [oneField, Subsingleton.elim i 0]

/-- A field with one component is in `L²` if the function is. -/
theorem memLp_oneField {f : Rd d → ℝ} (hf : MemLp f 2 volume) : MemLp (oneField f) 2 volume :=
  MemLp.of_eval_piLp fun i => by simpa [oneField, Subsingleton.elim i 0] using hf

section Round

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N} {e k : Rd d → ℝ}

/-- `√ρ cos t` is in `L²`. -/
theorem IsRound.memLp_cos_mul_sqrt (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    MemLp (fun x => Real.cos (mixAngle N e k x) * √(ρ x)) 2 volume :=
  hD.admissible.sqrt_memLp.mono
    (h.measurable_angle.cos.mul hD.measurable.sqrt).aestronglyMeasurable
    (.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))

/-- `∫ |∇(√ρ cos t)|² ≤ ∫ |∇√ρ|² + A errJ`. -/
theorem IsRound.dirichlet_cos_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (hA : 0 ≤ A) :
    dirichlet (fun x => Real.cos (mixAngle N e k x) * √(ρ x)) ≤
      ENNReal.ofReal ((∑ j, ∫ x, G j x ^ 2) + A * errJ N ρ G) := by
  have h1 := h.cost 1 (oneField fun x => √(ρ x)) (memLp_oneField hD.admissible.sqrt_memLp)
    fun x => by rw [norm_oneField, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [smul_oneField, energy_oneField, energy_oneField] at h1
  rw [ENNReal.ofReal_add hD.errJ_parts.1 (mul_nonneg hA hD.zero_le_errJ)]
  exact le_self_add.trans (h1.trans (by
    gcongr
    exact admissible_dirichlet_sqrt_le hD.admissible))

end Round

/-- `(η - x)^(-2/d) ≤ η^(-2/d) (1 + 2 x / η)` for `0 ≤ x ≤ η / 2`. -/
theorem sub_rpow_neg_two_div_le (hd : 2 ≤ d) {η x : ℝ} (hη : 0 < η) (hx : 0 ≤ x) (hx1 : x ≤ η / 2) :
    (η - x) ^ (-(2 : ℝ) / d) ≤ η ^ (-(2 : ℝ) / d) * (1 + 2 * x / η) := by
  set y : ℝ := x / η with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ hη]; linarith
  have h1 : η - x = η * (1 - y) := by rw [hy]; field_simp
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (1 - y) ^ (-(2 : ℝ) / d) ≤ (1 - y) ^ (-1 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) ?_
    rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]
    exact h2
  have h4 : (1 - y) ^ (-1 : ℝ) ≤ 1 + 2 * x / η := by
    rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ (by linarith), mul_div_assoc, ← hy]
    nlinarith
  rw [h1, Real.mul_rpow hη.le (by linarith)]
  exact mul_le_mul_of_nonneg_left (h3.trans h4) (Real.rpow_nonneg hη.le _)

/-- `N^(-2/3)` is small for large `N`. -/
theorem exists_forall_rpow_two_thirds_le {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ x := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 : ℝ) / 3)) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_div] using h2
  exact eventually_atTop.1 (h1.eventually_le_const hx)

/-- **The auxiliary field before it is cut off.**  It has length `√ρ`, a Gram matrix of size `η` and
the energy `η^(-2/d) B 1 ρ` up to the allowed error. -/
theorem exists_source_eta (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N →
      ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
        ∃ (n : ℕ) (Y : Rd d → Vec n), Measurable Y ∧ (∀ x, ‖Y x‖ = √(ρ x)) ∧
          MemLp Y 2 volume ∧ (∀ c : Vec n, ∫ x, ⟪c, Y x⟫_ℝ ^ 2 ≤ η * ‖c‖ ^ 2) ∧
          energy Y ≤ ENNReal.ofReal (η ^ (-(2 : ℝ) / d) * B 1 ρ + C * errJ N ρ G) := by
  obtain ⟨C, hC, hsource⟩ := source hd
  obtain ⟨N₀, hN₀⟩ := exists_forall_rpow_two_thirds_le (x := η / 2) (by positivity)
  set p : ℝ := η ^ (-(2 : ℝ) / d) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hη.le _
  refine ⟨C + p * (2 / η), N₀, by positivity, fun N hN hN1 ρ G hD => ?_⟩
  have ha := hN₀ N hN
  set a : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3) with had
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
  have hρ := hD.admissible
  obtain ⟨n, Y, lam, hY, hY1, hYg, hlam, hYE⟩ :=
    hsource (η - a) (by linarith) (by linarith) ρ G hD.measurable hρ a ha0
  have hYL : MemLp Y 2 volume := hρ.sqrt_memLp.mono hY.aestronglyMeasurable
    (.of_forall fun x => by rw [hY1]; exact le_abs_self _)
  refine ⟨n, Y, hY, hY1, hYL,
    quadratic_le_of_diagonal hYL hYg fun i => (hlam i).2.trans (by linarith),
    hYE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  obtain ⟨-, -, h1, h2⟩ := hD.errJ_parts
  have h3 := mul_le_mul_of_nonneg_right (sub_rpow_neg_two_div_le hd hη ha0.le ha)
    (B_nonneg 1 hρ.nonneg)
  have h4 := mul_le_mul_of_nonneg_left h1 hC
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p * (2 / η))
  have h6 : p * (1 + 2 * a / η) * B 1 ρ = p * B 1 ρ + p * (2 / η) * (a * B 1 ρ) := by ring
  rw [← hp, h6] at h3
  rw [← had] at h5
  linarith

end Determinant
