module

public import NextOrder.OneTheorem.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Slowly varying functions

Package B5; `notes/onetheorem/PROOF.md`, Section 5.1 and Lemma 1.3.

`SV s C g`: `g > 0` is smooth and `|D^n g| ≤ C_n s^{-n} g`.  Products (`SV.mul`), real powers
(`SV.rpow`), multiples, a smaller scale (`SV.mono_scale`), and the factor `2` on balls of radius
`c₁ s(x)` (`SV.exists_ball`).

Powers: near `x` write `g^r = g(x)^r u^r` with `u = g/g(x)`, `u(x) = 1`.  Then
`|D^i u(x)| ≤ (K/s(x))^i` for `1 ≤ i ≤ n`, `K = 1 + ∑_{i ≤ n} |C_i|`, and the derivatives of `t^r`
at `t = 1` are numbers that depend on `r` only.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {s : Pos d → ℝ}

namespace B5

/-- `|D^n (cg)| = |c| |D^n g|`. -/
theorem norm_iteratedFDeriv_const_mul {g : Pos d → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (n : ℕ)
    (x : Pos d) : ‖iteratedFDeriv ℝ n (fun y => c * g y) x‖ = |c| * ‖iteratedFDeriv ℝ n g x‖ := by
  have h : iteratedFDeriv ℝ n (c • g) x = c • iteratedFDeriv ℝ n g x :=
    iteratedFDeriv_const_smul_apply (hg.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [← Real.norm_eq_abs, ← norm_smul, ← h]
  rfl

theorem abs_bound {C : ℕ → ℝ} {g : Pos d → ℝ} (h : SV s C g) (hs : ∀ x, 0 < s x) (n : ℕ)
    (x : Pos d) : ‖iteratedFDeriv ℝ n g x‖ ≤ |C n| * (s x)⁻¹ ^ n * g x := by
  have h1 := h.pos x
  have h2 := hs x
  exact (h.deriv n x).trans (by gcongr; exact le_abs_self _)

/-- Larger constants. -/
theorem mono_const {C C' : ℕ → ℝ} {g : Pos d → ℝ} (h : SV s C g) (hs : ∀ x, 0 < s x)
    (hC : ∀ n, C n ≤ C' n) : SV s C' g where
  smooth := h.smooth
  pos := h.pos
  deriv n x := by
    have h1 := h.pos x
    have h2 := hs x
    exact (h.deriv n x).trans (by gcongr; exact hC n)

/-- The first derivative: `|Dg| ≤ |C₁| g/s`. -/
theorem norm_fderiv_le {C : ℕ → ℝ} {g : Pos d → ℝ} (h : SV s C g) (hs : ∀ x, 0 < s x)
    (x : Pos d) : ‖fderiv ℝ g x‖ ≤ |C 1| * (s x)⁻¹ * g x := by
  have := abs_bound h hs 1 x
  rwa [norm_iteratedFDeriv_one, pow_one] at this

end B5

/-- Products of slowly varying functions. -/
theorem SV.mul (Cg Cg' : ℕ → ℝ) : ∃ C : ℕ → ℝ, ∀ (s g g' : Pos d → ℝ), (∀ x, 0 < s x) →
    SV s Cg g → SV s Cg' g' → SV s C fun x => g x * g' x := by
  refine ⟨fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |Cg i| * |Cg' (n - i)|,
    fun s g g' hs h h' => ⟨h.smooth.mul h'.smooth, fun x => mul_pos (h.pos x) (h'.pos x),
      fun n x => ?_⟩⟩
  refine (norm_iteratedFDeriv_mul_le (N := ∞) h.smooth h'.smooth x
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i + (n - i) = n := by have := Finset.mem_range.1 hi; omega
  have h1 := h.pos x
  have h2 := h'.pos x
  have h3 := hs x
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (n - i) g' x‖
      ≤ (n.choose i : ℝ) * (|Cg i| * (s x)⁻¹ ^ i * g x) *
          (|Cg' (n - i)| * (s x)⁻¹ ^ (n - i) * g' x) := by
        gcongr
        exacts [B5.abs_bound h hs i x, B5.abs_bound h' hs (n - i) x]
    _ = (n.choose i : ℝ) * |Cg i| * |Cg' (n - i)| * ((s x)⁻¹ ^ i * (s x)⁻¹ ^ (n - i)) *
          (g x * g' x) := by ring
    _ = _ := by rw [← pow_add, hi']

/-- Real powers of slowly varying functions. -/
theorem SV.rpow (Cg : ℕ → ℝ) (r : ℝ) : ∃ C : ℕ → ℝ, ∀ (s g : Pos d → ℝ), (∀ x, 0 < s x) →
    SV s Cg g → SV s C fun x => g x ^ r := by
  set P : ℝ → ℝ := fun t => t ^ r with hP
  set B : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ i P (Ioi 0) 1‖
    with hB
  set K : ℕ → ℝ := fun n => 1 + ∑ i ∈ Finset.range (n + 1), |Cg i| with hK
  have hPs : ContDiffOn ℝ ∞ P (Ioi 0) := fun t ht =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt
  refine ⟨fun n => n.factorial * B n * K n ^ n, fun s g hs h =>
    ⟨h.smooth.rpow_const_of_ne fun x => (h.pos x).ne', fun x => Real.rpow_pos_of_pos (h.pos x) r,
      fun n x => ?_⟩⟩
  have hx := h.pos x
  have hsx := hs x
  set u : Pos d → ℝ := fun y => (g x)⁻¹ * g y with hu
  have hu1 : u x = 1 := inv_mul_cancel₀ hx.ne'
  have hus : ContDiff ℝ ∞ u := contDiff_const.mul h.smooth
  have hup : ∀ y, 0 < u y := fun y => mul_pos (inv_pos.2 hx) (h.pos y)
  have hK1 : 1 ≤ K n := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have key : ‖iteratedFDeriv ℝ n (P ∘ u) x‖ ≤ n.factorial * B n * (K n * (s x)⁻¹) ^ n := by
    refine norm_iteratedFDeriv_comp_le' (N := ∞) (t := Ioi 0)
      (range_subset_iff.2 hup) (uniqueDiffOn_Ioi 0) hPs hus (by exact_mod_cast le_top) x ?_ ?_
    · intro i hi
      rw [hu1]
      exact Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i P (Ioi 0) 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    · intro i hi1 hi
      have h1 : |Cg i| ≤ K n := by
        have := Finset.single_le_sum (f := fun i => |Cg i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega : i < n + 1))
        simp only [hK]; linarith
      rw [hu, B5.norm_iteratedFDeriv_const_mul h.smooth, abs_of_pos (inv_pos.2 hx), mul_pow]
      calc (g x)⁻¹ * ‖iteratedFDeriv ℝ i g x‖
          ≤ (g x)⁻¹ * (|Cg i| * (s x)⁻¹ ^ i * g x) := by
            gcongr; exact B5.abs_bound h hs i x
        _ = |Cg i| * (s x)⁻¹ ^ i := by field_simp
        _ ≤ K n ^ i * (s x)⁻¹ ^ i := by
            gcongr; exact h1.trans (le_self_pow₀ hK1 (by omega))
  have he : (fun y => g y ^ r) = fun y => g x ^ r * (P ∘ u) y := by
    funext y
    simp only [hP, hu, Function.comp]
    rw [← Real.mul_rpow hx.le (hup y).le, mul_inv_cancel_left₀ hx.ne']
  have hPu : ContDiff ℝ ∞ (P ∘ u) := hus.rpow_const_of_ne fun y => (hup y).ne'
  have hr : 0 < g x ^ r := Real.rpow_pos_of_pos hx r
  rw [he, B5.norm_iteratedFDeriv_const_mul hPu, abs_of_pos hr]
  calc g x ^ r * ‖iteratedFDeriv ℝ n (P ∘ u) x‖
      ≤ g x ^ r * (n.factorial * B n * (K n * (s x)⁻¹) ^ n) := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem SV.const_mul {C : ℕ → ℝ} {g : Pos d → ℝ} (h : SV s C g) {c : ℝ} (hc : 0 < c) :
    SV s C fun x => c * g x where
  smooth := contDiff_const.mul h.smooth
  pos x := mul_pos hc (h.pos x)
  deriv n x := by
    rw [B5.norm_iteratedFDeriv_const_mul h.smooth, abs_of_pos hc]
    calc c * ‖iteratedFDeriv ℝ n g x‖ ≤ c * (C n * (s x)⁻¹ ^ n * g x) := by
          gcongr; exact h.deriv n x
      _ = _ := by ring

/-- A larger scale is replaced by a smaller one. -/
theorem SV.mono_scale {C : ℕ → ℝ} {s' g : Pos d → ℝ} (h : SV s C g) {b : ℝ} (hb : 0 < b)
    (hs' : ∀ x, 0 < s' x ∧ s' x ≤ b * s x) (hs : ∀ x, 0 < s x) :
    SV s' (fun n => b ^ n * |C n|) g where
  smooth := h.smooth
  pos := h.pos
  deriv n x := by
    have _ := hb
    have h1 := h.pos x
    have h2 := hs x
    obtain ⟨h3, h4⟩ := hs' x
    have h5 : (s x)⁻¹ ≤ b * (s' x)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h3, inv_mul_le_iff₀ h2]
      linarith
    calc ‖iteratedFDeriv ℝ n g x‖ ≤ |C n| * (s x)⁻¹ ^ n * g x := B5.abs_bound h hs n x
      _ ≤ |C n| * (b * (s' x)⁻¹) ^ n * g x := by gcongr
      _ = _ := by rw [mul_pow]; ring

/-- **On balls of radius `c₁ s(x)` slowly varying functions change at most by a factor `2`**, if the
scale `s` varies slowly too.  `c₁` depends on the constants of first order only. -/
theorem SV.exists_ball (Cs Cg : ℕ → ℝ) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ s g : Pos d → ℝ, SV s Cs s →
    SV s Cg g → ∀ x y, ‖y - x‖ ≤ c₁ * s x → g y ≤ 2 * g x ∧ g x ≤ 2 * g y := by
  set a : ℝ := 2 * |Cs 1| + 4 * |Cg 1| + 1 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨a⁻¹, inv_pos.2 ha0, fun s g hs h x y hy => ?_⟩
  have hsx := hs.pos x
  have hc1 : |Cs 1| * a⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha0]; nlinarith [abs_nonneg (Cg 1)]
  have hc2 : 2 * |Cg 1| * a⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha0]; nlinarith [abs_nonneg (Cs 1)]
  set S : Set (Pos d) := Metric.closedBall x (a⁻¹ * s x) with hS
  have hSc : Convex ℝ S := convex_closedBall _ _
  have hxS : x ∈ S := Metric.mem_closedBall_self (by positivity)
  have hmem : ∀ z ∈ S, ‖z - x‖ ≤ a⁻¹ * s x := fun z hz => by
    rwa [← dist_eq_norm]
  have hyS : y ∈ S := by rwa [hS, Metric.mem_closedBall, dist_eq_norm]
  -- the scale on the ball
  have hsl : ∀ z ∈ S, s x / 2 ≤ s z := by
    intro z hz
    have h1 : ‖s z - s x‖ ≤ |Cs 1| * ‖z - x‖ := by
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := s)
        (fun w _ => (hs.smooth.differentiable (by simp)).differentiableAt) (fun w _ => ?_)
        (mem_univ x) (mem_univ z)
      refine (B5.norm_fderiv_le hs hs.pos w).trans (le_of_eq ?_)
      rw [mul_assoc, inv_mul_cancel₀ (hs.pos w).ne', mul_one]
    have h2 : |Cs 1| * ‖z - x‖ ≤ |Cs 1| * a⁻¹ * s x := by
      rw [mul_assoc]; gcongr; exact hmem z hz
    have h3 : |Cs 1| * a⁻¹ * s x ≤ 1 / 2 * s x := by gcongr
    have h4 := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans h1)).1
    linarith
  -- the logarithm of `g`
  have hlog : ‖Real.log (g y) - Real.log (g x)‖ ≤ 2 * |Cg 1| * (s x)⁻¹ * ‖y - x‖ := by
    refine hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun z => Real.log (g z)) (f' := fun z => (g z)⁻¹ • fderiv ℝ g z)
      (fun z _ => ?_) (fun z hz => ?_) hxS hyS
    · exact (((h.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).log
        (h.pos z).ne').hasFDerivWithinAt
    · have hz1 := h.pos z
      have hz2 := hs.pos z
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hz1).le]
      calc (g z)⁻¹ * ‖fderiv ℝ g z‖ ≤ (g z)⁻¹ * (|Cg 1| * (s z)⁻¹ * g z) := by
            gcongr; exact B5.norm_fderiv_le h hs.pos z
        _ = |Cg 1| * (s z)⁻¹ := by field_simp
        _ ≤ |Cg 1| * (s x / 2)⁻¹ := by
            gcongr; exact hsl z hz
        _ = _ := by rw [inv_div]; ring
  have hle : 2 * |Cg 1| * (s x)⁻¹ * ‖y - x‖ ≤ Real.log 2 := by
    calc 2 * |Cg 1| * (s x)⁻¹ * ‖y - x‖ ≤ 2 * |Cg 1| * (s x)⁻¹ * (a⁻¹ * s x) := by gcongr
      _ = 2 * |Cg 1| * a⁻¹ := by field_simp
      _ ≤ 1 / 2 := hc2
      _ ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hab := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hlog.trans hle))
  have hgx := h.pos x
  have hgy := h.pos y
  constructor
  · rw [← Real.log_le_log_iff hgy (by positivity), Real.log_mul two_ne_zero hgx.ne']
    linarith [hab.2]
  · rw [← Real.log_le_log_iff hgx (by positivity), Real.log_mul two_ne_zero hgy.ne']
    linarith [hab.1]

end NextOrder.OneTheorem.Upper
