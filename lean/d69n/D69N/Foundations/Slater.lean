/-
D69N formalization, foundations: Slater determinants of bump functions and the existence of a
normalized state for every electron number (target `S1`).
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.SmoothState
public import D69N.StatementTargets
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Slater determinants, and a normalized state for every `N`

`groundEnergy κ g N mol` is the infimum of the energies of the normalized states; if there were no
normalized state it would silently be `sInf ∅ = 0`.  This file proves that there always is one
(`S1_holds`, the target `S1` of `D69N/StatementTargets.lean`).

* `slater φ x = det (φ_i(x_j))` is antisymmetric under permutations of the electrons
  (`slater_comp_perm`), smooth if the `φ_i` are (`slater_contDiff`), and compactly supported if
  the `φ_i` are (`slater_hasCompactSupport'`): where it does not vanish, no column of the matrix
  vanishes, so every `x_j` lies in the union of the supports of the `φ_i`.
* `latticeBump i` (`i : Fin N`) is a smooth bump with value `1` at the point `(i, 0, 0)` of `ℝ³`
  and support in the ball of radius `1/4` around it.  At the configuration `x_j = (j, 0, 0)` the
  Slater matrix of these bumps is the identity, so the determinant is `1` there
  (`slater_latticeBump_latticePoint`), and `∫ |slater|² > 0`.
* The normalized state is `ψ(x,s) = λ · slater(x)` for every spin configuration `s`, with
  `λ = (2^N ∫ |slater|²)^{-1/2}` (`exists_testFunction_state`).  All steps, including `N = 0`,
  where `Pos 0` is a point of volume `1` and the empty determinant is `1`, are covered by the same
  argument.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

variable {N : ℕ}

/-! ## The Slater determinant -/

/-- The Slater determinant `x ↦ det (φ i (x j))` of one-electron functions. -/
noncomputable def slater (φ : Fin N → E3 → ℝ) (x : Pos N) : ℝ :=
  Matrix.det (Matrix.of fun i j => φ i (x j))

/-- Antisymmetry of the Slater determinant:
`slater φ (x_{π(1)}, …, x_{π(N)}) = (−1)^π slater φ (x₁, …, x_N)`. -/
theorem slater_comp_perm (φ : Fin N → E3 → ℝ) (π : Equiv.Perm (Fin N)) (x : Pos N) :
    slater φ (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * slater φ x :=
  Matrix.det_permute' π (Matrix.of fun i j => φ i (x j))

/-- The Slater determinant of smooth one-electron functions is smooth on `(ℝ³)^N`. -/
theorem slater_contDiff (φ : Fin N → E3 → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ContDiff ℝ ∞ (slater φ) := by
  have h : slater φ = fun x : Pos N => ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, φ (σ i) (x i) := by
    funext x
    simp only [slater, Matrix.det_apply', Matrix.of_apply]
  rw [h]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => (hφ (σ i)).comp (contDiff_apply ℝ (fun _ => E3) i))

/-- Where the Slater determinant does not vanish, every electron lies in the support of one of the
one-electron functions. -/
theorem exists_ne_zero_of_slater_ne_zero {φ : Fin N → E3 → ℝ} {x : Pos N} (hx : slater φ x ≠ 0)
    (j : Fin N) : ∃ i, φ i (x j) ≠ 0 := by
  by_contra! h
  exact hx (Matrix.det_eq_zero_of_column_eq_zero j fun i => h i)

/-- The Slater determinant of compactly supported one-electron functions is compactly supported in
`(ℝ³)^N`, for every `N` (for `N = 0` the configuration space is a point). -/
theorem slater_hasCompactSupport' (φ : Fin N → E3 → ℝ) (hφ : ∀ i, HasCompactSupport (φ i)) :
    HasCompactSupport (slater φ) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => ⋃ i, tsupport (φ i)) :=
    isCompact_univ_pi fun _ => isCompact_iUnion fun i => hφ i
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx j _ => ?_
  obtain ⟨i, hi⟩ := exists_ne_zero_of_slater_ne_zero hx j
  exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩

/-- The Slater determinant of compactly supported one-electron functions is compactly supported in
`(ℝ³)^N`.  The hypothesis `0 < N` is not needed, see `slater_hasCompactSupport'`. -/
theorem slater_hasCompactSupport (hN : 0 < N) (φ : Fin N → E3 → ℝ)
    (hφ : ∀ i, HasCompactSupport (φ i)) : HasCompactSupport (slater φ) :=
  have _ := hN
  slater_hasCompactSupport' φ hφ

/-! ## Bump functions with disjoint supports -/

/-- The point `(i, 0, 0)` of `ℝ³`, for `i : Fin N`. -/
noncomputable def latticePoint (i : Fin N) : E3 := EuclideanSpace.single 0 ((i : ℕ) : ℝ)

/-- Distinct points `(i, 0, 0)` have distance at least `1`. -/
theorem one_le_dist_latticePoint {i j : Fin N} (hij : i ≠ j) :
    1 ≤ dist (latticePoint i) (latticePoint j) := by
  rw [latticePoint, latticePoint, PiLp.dist_single_same, Nat.dist_cast_real]
  exact Nat.pairwise_one_le_dist fun h => hij (Fin.ext h)

/-- A smooth bump on `ℝ³` with values in `[0,1]`, equal to `1` on the ball of radius `1/8` around
`(i, 0, 0)` and supported in the ball of radius `1/4` around that point. -/
noncomputable def latticeBump (i : Fin N) : ContDiffBump (latticePoint i) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- `latticeBump i` is `1` at its own centre `(i, 0, 0)` and `0` at the other centres. -/
theorem latticeBump_latticePoint (i j : Fin N) :
    latticeBump i (latticePoint j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    exact (latticeBump i).one_of_mem_closedBall
      (Metric.mem_closedBall_self (latticeBump i).rIn_pos.le)
  · refine (latticeBump i).zero_of_le_dist ?_
    have h := one_le_dist_latticePoint (Ne.symm hij)
    have h' : (latticeBump i).rOut = 1 / 4 := rfl
    linarith

/-- The Slater determinant of the bumps is `1` at the configuration `x_j = (j, 0, 0)`. -/
theorem slater_latticeBump_latticePoint (N : ℕ) :
    slater (fun i : Fin N => latticeBump i) latticePoint = 1 := by
  have h : (Matrix.of fun i j : Fin N => latticeBump i (latticePoint j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, latticeBump_latticePoint, Matrix.one_apply]
  rw [slater, h, Matrix.det_one]

/-- `∫ |slater φ|² > 0` if the `φ_i` are smooth and compactly supported and `slater φ` does not
vanish at some configuration. -/
theorem integral_slater_sq_pos {φ : Fin N → E3 → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) {x₀ : Pos N} (hx₀ : slater φ x₀ ≠ 0) :
    0 < ∫ x, slater φ x ^ 2 := by
  have hc : Continuous fun x => slater φ x ^ 2 := (slater_contDiff φ hφ).continuous.pow 2
  have hs : HasCompactSupport fun x => slater φ x ^ 2 :=
    (slater_hasCompactSupport' φ hφc).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact integral_pos_of_integrable_nonneg_ne_zero hc (hc.integrable_of_hasCompactSupport hs)
    (fun x => sq_nonneg _) (pow_ne_zero 2 hx₀)

/-! ## Normalized states -/

/-- For every `N` there is an antisymmetric test wavefunction with `normSq = 1`: a multiple of a
Slater determinant of `N` smooth bump functions with pairwise disjoint supports in `ℝ³`, the same
for every spin configuration. -/
theorem exists_testFunction_state (N : ℕ) :
    ∃ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
      (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x),
      (H1State.ofTestFunction ψ hψ hanti).normSq = 1 := by
  set φ : Fin N → E3 → ℝ := fun i => latticeBump i with hφdef
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => (latticeBump i).contDiff
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i => (latticeBump i).hasCompactSupport
  have hI : 0 < ∫ x, slater φ x ^ 2 :=
    integral_slater_sq_pos hφ hφc (x₀ := latticePoint)
      (by rw [hφdef, slater_latticeBump_latticePoint]; exact one_ne_zero)
  set I : ℝ := ∫ x, slater φ x ^ 2
  have hK : 0 < (Fintype.card (Spin N) : ℝ) := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card (Spin N) : ℝ)
  set c : ℝ := 1 / Real.sqrt (K * I)
  have hc : c ^ 2 = 1 / (K * I) := by
    rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hK hI).le]
  refine ⟨fun _ x => ((c * slater φ x : ℝ) : ℂ), fun _ => ?_, fun π _ x => ?_, ?_⟩
  · exact isTestFunction_ofReal (contDiff_const.mul (slater_contDiff φ hφ))
      (slater_hasCompactSupport' φ hφc).mul_left
  · simp only [slater_comp_perm]
    push_cast
    ring
  · have h : ∀ x : Pos N, ‖((c * slater φ x : ℝ) : ℂ)‖ ^ 2 = c ^ 2 * slater φ x ^ 2 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp only [H1State.normSq, H1State.ofTestFunction_ψ, h, integral_const_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change K * (c ^ 2 * I) = 1
    rw [hc]
    field_simp

/-- **Target `S1`.**  For every electron number `N` there is a normalized state `Φ : H1State N`,
`‖Φ‖² = 1`.  Hence the set of energies whose infimum defines `groundEnergy κ g N mol` is never
empty. -/
theorem S1_holds : S1 := fun N => by
  obtain ⟨ψ, hψ, hanti, h⟩ := exists_testFunction_state N
  exact ⟨H1State.ofTestFunction ψ hψ hanti, h⟩

end D69N
