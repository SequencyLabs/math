/-
The slack density of a field, and rotation to a diagonal Gram matrix.
-/
module

public import Determinant.Slack.Energy
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The slack density

`slackDens W x = |W x|² - ∫ ⟪W x, W y⟫² dy` is the density of `γ - γ²` for the operator `γ` with
the kernel `⟪W x, W y⟫`.  It is invariant under rotations of `W` (`slackDens_isometry`), it is
`|slack|²` for a state (`IsState.norm_slack_sq`), and every field with Gram matrix at most one can
be rotated to a field with a diagonal Gram matrix (`exists_rotation`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n m : ℕ}

/-! ## The slack density -/

/-- `|W x|² - ∫ ⟪W x, W y⟫² dy`, the density of `γ - γ²`. -/
def slackDens (W : Rd d → Vec n) (x : Rd d) : ℝ := ‖W x‖ ^ 2 - ∫ y, ⟪W x, W y⟫_ℝ ^ 2

theorem integrable_inner_sq {W : Rd d → Vec n} (hW : MemLp W 2 volume) (v : Vec n) :
    Integrable fun y => ⟪v, W y⟫_ℝ ^ 2 :=
  (hW.const_inner (𝕜 := ℝ) v).integrable_sq

theorem slackDens_le (W : Rd d → Vec n) (x : Rd d) : slackDens W x ≤ ‖W x‖ ^ 2 :=
  sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

theorem slackDens_nonneg {W : Rd d → Vec n} (hG : ∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2)
    (x : Rd d) : 0 ≤ slackDens W x := by
  have h := hG (W x)
  simp_rw [real_inner_comm (W x)] at h
  exact sub_nonneg.2 h

/-- A rotation of `W` does not change the slack density. -/
theorem slackDens_isometry (O : Vec n →ₗᵢ[ℝ] Vec m) (W : Rd d → Vec n) (x : Rd d) :
    slackDens (fun y => O (W y)) x = slackDens W x := by
  simp only [slackDens, O.norm_map, O.inner_map_map]

theorem measurable_slackDens {W : Rd d → Vec n} (hW : Measurable W) :
    Measurable (slackDens W) := by
  have h1 : Measurable fun p : Rd d × Rd d => ⟪W p.1, W p.2⟫_ℝ ^ 2 :=
    (Measurable.inner (hW.comp measurable_fst) (hW.comp measurable_snd)).pow_const 2
  exact (hW.norm.pow_const 2).sub h1.stronglyMeasurable.integral_prod_right.measurable

/-! ## States -/

section State

variable {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- A measurable field with `|W|² ≤ c ρ` is in `L²`. -/
theorem memLp_of_norm_sq_le (hρ : Admissible ρ G) (hW : Measurable W) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖W x‖ ^ 2 ≤ c * ρ x) : MemLp W 2 volume := by
  refine hρ.sqrt_memLp.of_le_mul (c := √c) hW.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul hc]
  exact Real.le_sqrt_of_sq_le (h x)

theorem IsState.norm_sq (h : IsState ρ W lam) (hρ : Admissible ρ G) (x : Rd d) :
    ‖W x‖ ^ 2 = ρ x := by rw [h.norm_eq, Real.sq_sqrt (hρ.nonneg x)]

theorem IsState.memLp (h : IsState ρ W lam) (hρ : Admissible ρ G) : MemLp W 2 volume :=
  memLp_of_norm_sq_le hρ h.measurable zero_le_one fun x => by rw [h.norm_sq hρ, one_mul]

/-- Rescaled components of a field with a diagonal Gram matrix. -/
theorem gram_scale (hg : ∀ i j, ∫ x, W x i * W x j = if i = j then lam i else 0)
    (hW : MemLp W 2 volume) (a : Fin n → ℝ) (ha : ∀ i, a i ^ 2 * lam i ≤ 1) (u : Vec n) :
    ∫ x, ⟪scale a W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hS : MemLp (scale a W) 2 volume := by
    refine MemLp.of_eval_piLp fun i => ?_
    exact (memLp_component hW i).const_mul (a i)
  have h1 (i j : Fin n) : ∫ x, scale a W x i * scale a W x j =
      if i = j then a i ^ 2 * lam i else 0 := by
    have h2 : (fun x => scale a W x i * scale a W x j) =
        fun x => a i * a j * (W x i * W x j) := by
      funext x
      rw [scale_apply, scale_apply]
      ring
    rw [h2, integral_const_mul, hg]
    split_ifs with hij
    · rw [hij]; ring
    · ring
  have h3 := quadratic_le_of_diagonal hS (η := 1) h1 ha u
  simp_rw [real_inner_comm u]
  rwa [one_mul] at h3

/-- The Gram matrix of a state is at most one. -/
theorem IsState.gram_le (h : IsState ρ W lam) (hρ : Admissible ρ G) (u : Vec n) :
    ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h1 := gram_scale h.gram (h.memLp hρ) (fun _ => 1) (fun i => by simpa using h.le_one i) u
  have h2 : scale (fun _ => 1) W = W := by
    funext x
    ext i
    rw [scale_apply, one_mul]
  rwa [h2] at h1

/-- `∫ ⟪v, W y⟫² dy = ∑ lam_i v_i²` for a field with a diagonal Gram matrix. -/
theorem integral_inner_sq (hg : ∀ i j, ∫ x, W x i * W x j = if i = j then lam i else 0)
    (hW : MemLp W 2 volume) (v : Vec n) : ∫ y, ⟪v, W y⟫_ℝ ^ 2 = ∑ i, lam i * v i ^ 2 := by
  have h1 (i j : Fin n) : Integrable fun x => W x i * W x j :=
    (memLp_component hW i).integrable_mul (memLp_component hW j)
  have h2 (y : Rd d) : ⟪v, W y⟫_ℝ ^ 2 = ∑ i, ∑ j, v i * v j * (W y i * W y j) := by
    have h3 : ⟪v, W y⟫_ℝ = ∑ i, v i * W y i := by simp [PiLp.inner_apply, mul_comm]
    rw [h3, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h1 i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h1 i j).const_mul _]
  simp_rw [integral_const_mul, hg, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  ring

/-- The slack density of a field with a diagonal Gram matrix. -/
theorem slackDens_eq_sum (hg : ∀ i j, ∫ x, W x i * W x j = if i = j then lam i else 0)
    (hW : MemLp W 2 volume) (x : Rd d) : slackDens W x = ∑ i, (1 - lam i) * W x i ^ 2 := by
  rw [slackDens, integral_inner_sq hg hW, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For a state `|slack|²` is the slack density. -/
theorem IsState.norm_slack_sq (h : IsState ρ W lam) (hρ : Admissible ρ G) (x : Rd d) :
    ‖slack lam W x‖ ^ 2 = slackDens W x := by
  rw [slackDens_eq_sum h.gram (h.memLp hρ), slack_eq_scale, norm_scale_sq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (sub_nonneg.2 (h.le_one i))]

end State

/-! ## Rotation to a diagonal Gram matrix -/

/-- **Rotation.**  A field with Gram matrix at most one has, after a rotation, a diagonal Gram
matrix with entries in `[0, 1]`. -/
theorem exists_rotation {W : Rd d → Vec n} (hW : MemLp W 2 volume)
    (hG : ∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) :
    ∃ (O : Vec n ≃ₗᵢ[ℝ] Vec n) (lam : Fin n → ℝ),
      (∀ i j, ∫ x, O (W x) i * O (W x) j = if i = j then lam i else 0) ∧
      ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := by
  have hT := cov_isSymmetric hW
  have hn : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn
  set lam := hT.eigenvalues hn
  have hVi (x : Rd d) (i : Fin n) : b.repr (W x) i = ⟪W x, b i⟫_ℝ := by
    rw [real_inner_comm]; exact b.repr_apply_apply (W x) i
  have hgram (i j : Fin n) :
      ∫ x, b.repr (W x) i * b.repr (W x) j = if i = j then lam i else 0 := by
    simp_rw [hVi]
    rw [← inner_cov hW]
    have h1 : cov hW (b i) = lam i • b i := hT.apply_eigenvectorBasis hn i
    rw [h1, real_inner_smul_left, orthonormal_iff_ite.1 b.orthonormal i j]
    split_ifs <;> simp
  have hlam (i : Fin n) : lam i = ∫ x, ⟪W x, b i⟫_ℝ ^ 2 := by
    have h1 := hgram i i
    simp only [ite_true] at h1
    rw [← h1]
    exact integral_congr_ae (.of_forall fun x => by simp only [hVi, sq])
  refine ⟨b.repr, lam, hgram, fun i => ⟨?_, ?_⟩⟩
  · rw [hlam]
    exact integral_nonneg fun x => sq_nonneg _
  · rw [hlam]
    simpa [b.orthonormal.norm_eq_one i] using hG (b i)

/-- **Rotation to a state.**  A measurable field with `|W| = √ρ` and Gram matrix at most one is,
after a rotation, a state with the same energy and the same slack density. -/
theorem exists_isState {ρ : Rd d → ℝ} {W : Rd d → Vec n} (hWm : Measurable W)
    (hW : MemLp W 2 volume) (hn : ∀ x, ‖W x‖ = √(ρ x))
    (hG : ∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) :
    ∃ (Y : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ Y lam ∧ energy Y = energy W ∧
      ∀ x, slackDens Y x = slackDens W x := by
  obtain ⟨O, lam, h1, h2⟩ := exists_rotation hW hG
  exact ⟨fun x => O (W x), lam,
    ⟨O.continuous.measurable.comp hWm, fun x => (O.norm_map _).trans (hn x), h1,
      fun i => (h2 i).1, fun i => (h2 i).2⟩,
    energy_isometry hW O.toLinearIsometry, slackDens_isometry O.toLinearIsometry W⟩

/-! ## The weight `ρ^(2/d)` -/

section Weight

variable {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}

theorem rpow_mul_self (hd : 2 ≤ d) (hρ : Admissible ρ G) (x : Rd d) :
    ρ x ^ ((2 : ℝ) / d) * ρ x = ρ x ^ (1 + (2 : ℝ) / d) := by
  have h : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
  rw [add_comm, Real.rpow_add_one' (hρ.nonneg x) (by positivity)]

/-- A weight of the size of `ρ^(2/d)` times a function of the size of `ρ` is integrable. -/
theorem integrable_weight_mul (hd : 2 ≤ d) (hρ : Admissible ρ G) {w f : Rd d → ℝ}
    (hw : Measurable w) (hf : Measurable f) {c c' : ℝ}
    (h1 : ∀ x, |w x| ≤ c * ρ x ^ ((2 : ℝ) / d)) (h2 : ∀ x, |f x| ≤ c' * ρ x) :
    Integrable fun x => w x * f x := by
  refine (((mainTheorem d hd).1 ρ G hρ).const_mul (c * c')).mono'
    (hw.mul hf).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← rpow_mul_self hd hρ]
  refine (mul_le_mul (h1 x) (h2 x) (abs_nonneg _) ((abs_nonneg _).trans (h1 x))).trans
    (le_of_eq (by ring))

/-- The same for the weight `ρ^(2/d)` itself. -/
theorem integrable_rpow_mul (hd : 2 ≤ d) (hρm : Measurable ρ) (hρ : Admissible ρ G)
    {f : Rd d → ℝ} (hf : Measurable f) {c : ℝ} (h : ∀ x, |f x| ≤ c * ρ x) :
    Integrable fun x => ρ x ^ ((2 : ℝ) / d) * f x :=
  integrable_weight_mul hd hρ (hρm.pow_const _) hf (c := 1)
    (fun x => by rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (hρ.nonneg x) _)]) h

theorem tfConst_one_pos (hd : 2 ≤ d) : 0 < tfConst d 1 := by
  rw [tfConst_eq]
  simpa using Kinetic.tfConst_pos (by lia : 1 ≤ d)

end Weight

end Determinant
