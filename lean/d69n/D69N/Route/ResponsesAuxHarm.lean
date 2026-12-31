/-
D69N formalization, route node H6 (`H6_Responses`), auxiliary file: harmonic homogeneous
polynomials of degree `0`, `1`, `2` on `ℝ³`.
-/
module

public import D69N.Route.Statements

/-!
# Harmonic homogeneous polynomials of degree at most `2`

`HarmData l H` collects what the computation of `(h + ½)[(α + β r) H φ]` needs from `H`: smooth,
Euler's relation `z · ∇H = ℓ H`, harmonicity `ΔH = 0`, and polynomial growth of `H` and `∇H`.
It holds for a constant (`ℓ = 0`), `z ↦ ⟨p, z⟩` (`ℓ = 1`) and `z ↦ ∑ M_ij z_i z_j` with `M`
symmetric and traceless (`ℓ = 2`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-- The partial derivative `∂_b H` of a function on `ℝ³`. -/
noncomputable def pd3 (H : E3 → ℝ) (b : Fin 3) (z : E3) : ℝ :=
  fderiv ℝ H z (EuclideanSpace.single b (1 : ℝ))

/-- `H` is smooth, homogeneous of degree `l` (Euler), harmonic, and of polynomial growth. -/
structure HarmData (l : ℕ) (H : E3 → ℝ) : Prop where
  /-- `H` is smooth. -/
  smooth : ContDiff ℝ ∞ H
  /-- Euler's relation. -/
  euler : ∀ z : E3, ∑ b : Fin 3, z b * pd3 H b z = l * H z
  /-- `ΔH = 0`. -/
  lap : ∀ z : E3, ∑ b : Fin 3, pd3 (pd3 H b) b z = 0
  /-- Polynomial growth of `H` and `∇H`. -/
  bound : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ (∀ z : E3, |H z| ≤ C * (1 + ‖z‖) ^ d) ∧
    ∀ (b : Fin 3) (z : E3), |pd3 H b z| ≤ C * (1 + ‖z‖) ^ d

theorem harmData_const (c : ℝ) : HarmData 0 (fun _ => c) where
  smooth := contDiff_const
  euler := fun z => by simp [pd3]
  lap := fun z => by
    have : ∀ b, pd3 (fun _ : E3 => c) b = fun _ => 0 := fun b => funext fun z => by simp [pd3]
    simp [this, pd3]
  bound := ⟨|c|, 0, abs_nonneg _, fun z => by simp, fun b z => by simp [pd3]⟩

theorem pd3_inner (p : E3) (b : Fin 3) (z : E3) :
    pd3 (fun z => inner ℝ p z) b z = p b := by
  have h : HasFDerivAt (fun z : E3 => inner ℝ p z) (innerSL ℝ p) z := (innerSL ℝ p).hasFDerivAt
  simp [pd3, h.fderiv, EuclideanSpace.inner_single_right]

theorem harmData_linear (p : E3) : HarmData 1 (fun z => inner ℝ p z) where
  smooth := (innerSL ℝ p).contDiff
  euler := fun z => by
    simp only [pd3_inner, Nat.cast_one, one_mul]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  lap := fun z => by
    have : pd3 (fun z => inner ℝ p z) = fun b _ => p b := funext fun b => funext fun z =>
      pd3_inner p b z
    simp [this, pd3]
  bound := by
    refine ⟨‖p‖, 1, norm_nonneg _, fun z => ?_, fun b z => ?_⟩
    · rw [pow_one]
      calc |inner ℝ p z| ≤ ‖p‖ * ‖z‖ := by
            have := abs_real_inner_le_norm p z
            exact this
        _ ≤ ‖p‖ * (1 + ‖z‖) := by nlinarith [norm_nonneg p, norm_nonneg z]
    · rw [pd3_inner, pow_one]
      have h1 : |p b| ≤ ‖p‖ := by
        have := PiLp.norm_apply_le p b
        rwa [Real.norm_eq_abs] at this
      nlinarith [norm_nonneg p, norm_nonneg z]

theorem pd3_quad (M : Fin 3 → Fin 3 → ℝ) (b : Fin 3) (z : E3) :
    pd3 (fun z : E3 => ∑ i, ∑ j, M i j * z i * z j) b z
      = ∑ j, (M b j + M j b) * z j := by
  have hz : ∀ i, HasFDerivAt (fun z : E3 => z i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) z :=
    fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (((hz i).const_mul (M i j)).mul (hz j))))
  have h' : HasFDerivAt (fun z : E3 => ∑ i, ∑ j, M i j * z i * z j)
      (∑ i, ∑ j, ((M i j * z i) • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)
        + z j • M i j • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ))) z := h
  simp only [pd3, h'.fderiv]
  fin_cases b <;> simp [Fin.sum_univ_three] <;> ring

theorem pd3_linear (a : Fin 3 → ℝ) (c : Fin 3) (z : E3) :
    pd3 (fun z : E3 => ∑ j, a j * z j) c z = a c := by
  have hz : ∀ i, HasFDerivAt (fun z : E3 => z i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) z :=
    fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hz j).const_mul (a j))
  have h' : HasFDerivAt (fun z : E3 => ∑ j, a j * z j)
      (∑ j, a j • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)) z := h
  simp only [pd3, h'.fderiv]
  fin_cases c <;> simp [Fin.sum_univ_three]

theorem abs_coord_le (z : E3) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  rwa [Real.norm_eq_abs] at this

theorem harmData_quad (M : Fin 3 → Fin 3 → ℝ) (hs : ∀ i j, M i j = M j i)
    (ht : ∑ i, M i i = 0) : HarmData 2 (fun z : E3 => ∑ i, ∑ j, M i j * z i * z j) where
  smooth := by
    have hz : ∀ i, ContDiff ℝ ∞ (fun z : E3 => z i) := fun i =>
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_const.mul (hz i)).mul (hz j)
  euler := fun z => by
    simp only [pd3_quad]
    simp [Fin.sum_univ_three]
    ring
  lap := fun z => by
    have e : ∀ b, pd3 (fun z : E3 => ∑ i, ∑ j, M i j * z i * z j) b
        = fun z : E3 => ∑ j, (M b j + M j b) * z j := fun b => funext fun z => pd3_quad M b z
    simp only [e, pd3_linear]
    have : ∑ b : Fin 3, (M b b + M b b) = 2 * ∑ i, M i i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, ht, mul_zero]
  bound := by
    set S : ℝ := ∑ i, ∑ j, |M i j| with hS
    have hS0 : 0 ≤ S := by positivity
    refine ⟨2 * S, 2, by positivity, fun z => ?_, fun b z => ?_⟩
    · calc |∑ i, ∑ j, M i j * z i * z j|
          ≤ ∑ i, ∑ j, |M i j * z i * z j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, |M i j| * ‖z‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := abs_coord_le z i
            have h2 := abs_coord_le z j
            calc |M i j| * |z i| * |z j| ≤ |M i j| * ‖z‖ * ‖z‖ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
                    (mul_nonneg (abs_nonneg _) (norm_nonneg _))
              _ = |M i j| * ‖z‖ ^ 2 := by ring
        _ = S * ‖z‖ ^ 2 := by
            simp only [hS, ← Finset.sum_mul]
        _ ≤ 2 * S * (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z, mul_nonneg hS0 (norm_nonneg z)]
    · rw [pd3_quad]
      have hrow : ∑ j, |M b j| ≤ S :=
        Finset.single_le_sum (f := fun i => ∑ j, |M i j|) (fun i _ => by positivity)
          (Finset.mem_univ b)
      have hcol : ∑ j, |M j b| ≤ S := by
        have : ∑ j, |M j b| = ∑ j, |M b j| := Finset.sum_congr rfl fun j _ => by rw [hs j b]
        rw [this]; exact hrow
      calc |∑ j, (M b j + M j b) * z j|
          ≤ ∑ j, |(M b j + M j b) * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (|M b j| + |M j b|) * ‖z‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (abs_add_le _ _) (abs_coord_le z j) (abs_nonneg _)
              (by positivity)
        _ = (∑ j, |M b j| + ∑ j, |M j b|) * ‖z‖ := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib]
        _ ≤ 2 * S * (1 + ‖z‖) ^ 2 := by
            nlinarith [norm_nonneg z, mul_nonneg hS0 (norm_nonneg z),
              mul_nonneg hS0 (sq_nonneg ‖z‖)]

end D69N
