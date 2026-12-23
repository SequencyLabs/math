module

public import NextOrder.Locality.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives that grow like powers of `1 + |x|`

`SymAt n w f` says `|D^n f(x)| ≤ C (1+|x|)^n w(x)`.  Three facts:

* products: `symAt_smul`;
* functions `F(|x|²)`, where all derivatives of `F` are bounded on `[0,∞)`: `symAt_radial`;
* if `ρ ≥ 0` and `Dρ = ρ Θ`, where `Θ` satisfies the bounds with the weight `1+|x|`, then
  `|D^n ρ| ≤ C (1+|x|)^n ρ`: `symAt_of_logDeriv`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Kinetic Set Filter Topology
open scoped ContDiff

namespace NextOrder.Loc

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `|D^n f(x)| ≤ C (1+|x|)^n w(x)` for all `x`, with a constant `C`. -/
def SymAt (n : ℕ) (w : Pos d → ℝ) (f : Pos d → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ n * w x

theorem symAt_smul {n : ℕ} {w₁ w₂ : Pos d → ℝ} {f : Pos d → ℝ} {g : Pos d → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ i ≤ n, SymAt i w₁ f)
    (h' : ∀ i ≤ n, SymAt i w₂ g) : SymAt n (fun x => w₁ x * w₂ x) fun x => f x • g x := by
  have hc : ∀ i, ∃ C, 0 ≤ C ∧ (i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C * (1 + ‖x‖) ^ i * w₁ x) :=
    fun i => by
      by_cases hi : i ≤ n
      · obtain ⟨C, h0, hC⟩ := h i hi; exact ⟨C, h0, fun _ => hC⟩
      · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  have hc' : ∀ i, ∃ C, 0 ≤ C ∧ (i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C * (1 + ‖x‖) ^ i * w₂ x) :=
    fun i => by
      by_cases hi : i ≤ n
      · obtain ⟨C, h0, hC⟩ := h' i hi; exact ⟨C, h0, fun _ => hC⟩
      · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  choose C C0 hC using hc
  choose C' C0' hC' using hc'
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * C' (n - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (C0 i)) (C0' _),
    fun x => ?_⟩
  refine (norm_iteratedFDeriv_smul_le hf hg x (n := n) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hx : 0 ≤ 1 + ‖x‖ := by positivity
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
      ≤ (n.choose i : ℝ) * (C i * (1 + ‖x‖) ^ i * w₁ x) *
          (C' (n - i) * (1 + ‖x‖) ^ (n - i) * w₂ x) := by
        have h2 := hC i hi' x
        have h3 := hC' (n - i) (Nat.sub_le _ _) x
        have h4 : 0 ≤ C i * (1 + ‖x‖) ^ i * w₁ x := (norm_nonneg _).trans h2
        gcongr
    _ = (n.choose i : ℝ) * C i * C' (n - i) * ((1 + ‖x‖) ^ i * (1 + ‖x‖) ^ (n - i)) *
          (w₁ x * w₂ x) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']

/-- The derivative of `|x|²`, as a linear function of `x`. -/
def dSq (d : ℕ) : Pos d →L[ℝ] Pos d →L[ℝ] ℝ :=
  (2 : ℝ) • (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Pos d)).toContinuousLinearMap

theorem dSq_apply (x y : Pos d) : dSq d x y = 2 * inner ℝ x y := rfl

theorem hasFDerivAt_sq (x : Pos d) : HasFDerivAt (fun y : Pos d => ‖y‖ ^ 2) (dSq d x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  convert h using 1
  ext y
  rw [dSq_apply]
  change _ = (2 • innerSL ℝ x) y
  rw [smul_apply, innerSL_apply_apply, two_smul, two_mul]

theorem dSq_single (x : Pos d) (j : Fin d) : dSq d x (EuclideanSpace.single j 1) = 2 * x j := by
  rw [dSq_apply, real_inner_comm, EuclideanSpace.inner_single_left]; simp

theorem symAt_dSq (n : ℕ) : SymAt n (fun x => 1 + ‖x‖) (dSq d : Pos d → Pos d →L[ℝ] ℝ) := by
  refine ⟨‖dSq d‖, norm_nonneg (dSq d), fun x => ?_⟩
  have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact ((dSq d).le_opNorm x).trans (by gcongr; linarith)
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv]
    have h1 : fderiv ℝ (dSq d : Pos d → Pos d →L[ℝ] ℝ) = fun _ => dSq d :=
      funext fun x => (dSq d).fderiv
    rw [h1]
    have h2 : ‖iteratedFDeriv ℝ n (fun _ : Pos d => dSq d) x‖ ≤ ‖dSq d‖ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [norm_iteratedFDeriv_zero]
      · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
        exact norm_nonneg (dSq d)
    refine h2.trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg (dSq d)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hx) hx)

/-- A sequence of functions on `[0,∞)`, each one the derivative of the one before, all bounded. -/
structure BoundedDerivs (F : ℕ → ℝ → ℝ) : Prop where
  deriv : ∀ k s, 0 ≤ s → HasDerivAt (F k) (F (k + 1) s) s
  bound : ∀ k, ∃ C : ℝ, ∀ s, 0 ≤ s → |F k s| ≤ C

theorem BoundedDerivs.fderiv {F : ℕ → ℝ → ℝ} (h : BoundedDerivs F) (k : ℕ) (x : Pos d) :
    HasFDerivAt (fun y : Pos d => F k (‖y‖ ^ 2)) (F (k + 1) (‖x‖ ^ 2) • dSq d x) x :=
  (h.deriv k _ (sq_nonneg _)).comp_hasFDerivAt x (hasFDerivAt_sq x)

theorem BoundedDerivs.contDiff {F : ℕ → ℝ → ℝ} (h : BoundedDerivs F) (k : ℕ) :
    ContDiff ℝ ∞ fun x : Pos d => F k (‖x‖ ^ 2) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing k with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (h.fderiv k x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_fderiv.2 ⟨fun x => (h.fderiv k x).differentiableAt, by simp, ?_⟩
    rw [show _root_.fderiv ℝ (fun x : Pos d => F k (‖x‖ ^ 2)) =
      fun x => F (k + 1) (‖x‖ ^ 2) • dSq d x from funext fun x => (h.fderiv k x).fderiv]
    exact (ih (k + 1)).smul (dSq d).contDiff

/-- The functions `F(|x|²)`. -/
theorem symAt_radial {F : ℕ → ℝ → ℝ} (h : BoundedDerivs F) (n k : ℕ) :
    SymAt n (fun _ => 1) fun x : Pos d => F k (‖x‖ ^ 2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    cases n with
    | zero =>
      obtain ⟨C, hC⟩ := h.bound k
      refine ⟨C, (abs_nonneg _).trans (hC 0 le_rfl), fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, mul_one]
      exact hC _ (sq_nonneg _)
    | succ n =>
      obtain ⟨C, C0, hC⟩ := symAt_smul (n := n) (w₁ := fun _ : Pos d => 1)
        (h.contDiff (k + 1)) (dSq d).contDiff (fun i hi => ih i (by omega) (k + 1))
        (fun i _ => symAt_dSq i)
      refine ⟨C, C0, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, show _root_.fderiv ℝ (fun x : Pos d => F k (‖x‖ ^ 2)) =
        fun x => F (k + 1) (‖x‖ ^ 2) • dSq d x from funext fun x => (h.fderiv k x).fderiv]
      refine (hC x).trans (le_of_eq ?_)
      ring

/-- If `Dρ = ρ Θ`, then all derivatives of `ρ` are bounded by `ρ` times powers of `1+|x|`. -/
theorem symAt_of_logDeriv {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 ≤ ρ x)
    {Θ : Pos d → Pos d →L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hs : ∀ n, SymAt n (fun x => 1 + ‖x‖) Θ)
    (h : ∀ x, fderiv ℝ ρ x = ρ x • Θ x) (n : ℕ) : SymAt n ρ ρ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, one_mul, Real.norm_of_nonneg (h0 x)]
    | succ n =>
      obtain ⟨C, C0, hC⟩ := symAt_smul (n := n) hρ hΘ (fun i hi => ih i (by omega))
        (fun i _ => hs i)
      refine ⟨C, C0, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ ρ = fun x => ρ x • Θ x from funext h]
      refine (hC x).trans (le_of_eq ?_)
      ring

end NextOrder.Loc
