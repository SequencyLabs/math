module

public import NextOrder.OneTheorem.Fermi.ShortOrbits

/-!
# Time reversal of short orbits (package C1)

`IsLog.symm`: the orbit of energy `0` from `y` to `x`, reversed, is the orbit from `x` to `y`.  It
takes the same time and has the same action and the same integral of `V`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {W : Pos d → ℝ}

namespace C1

/-- The initial point of a short orbit has energy `0`. -/
theorem norm_dirz_snd (hW : IsPotential W) (y : Pos d) {w : Pos d} (hw : w ≠ 0) :
    ‖(dirz W y w).2‖ ^ 2 = W y := by
  have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [dirz, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hW.pos y).le]

/-- Every point of an orbit of energy `0` has energy `0`. -/
theorem norm_flow_snd (hW : IsPotential W) (y : Pos d) {w : Pos d} (hw : w ≠ 0) (t : ℝ) :
    ‖(flow W t (dirz W y w)).2‖ ^ 2 = W (flow W t (dirz W y w)).1 :=
  (Dyn.flow_mem_shell hW t (dirz W y w)).2 (norm_dirz_snd hW y hw)

/-- A point `(x,p)` of energy `0` is `dirz W x (r p)` for every `r > 0`. -/
theorem dirz_smul (hW : IsPotential W) {z : Phase d} (hz : ‖z.2‖ ^ 2 = W z.1) {r : ℝ}
    (hr : 0 < r) : dirz W z.1 (r • z.2) = z := by
  have hp : 0 < ‖z.2‖ := by
    by_contra h
    have h1 : ‖z.2‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h1] at hz
    have := hW.pos z.1
    norm_num at hz
    linarith
  have h2 : √(W z.1) = ‖z.2‖ := by rw [← hz, Real.sqrt_sq hp.le]
  refine Prod.ext rfl ?_
  simp only [dirz]
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul,
    show ‖z.2‖ / (r * ‖z.2‖) * r = 1 by field_simp, one_smul]

/-- `dirz W y w` depends only on the direction of `w`. -/
theorem dirz_smul' (y w : Pos d) {r : ℝ} (hr : 0 < r) : dirz W y (r • w) = dirz W y w := by
  refine Prod.ext rfl ?_
  simp only [dirz]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
  congr 1
  rcases eq_or_ne ‖w‖ 0 with h | h
  · simp [h]
  · field_simp

/-- The vector of length `t` in the direction `p`. -/
theorem norm_div_smul {p : Pos d} (hp : p ≠ 0) {t : ℝ} (ht : 0 ≤ t) : ‖(t / ‖p‖) • p‖ = t := by
  rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp),
    Real.norm_eq_abs, abs_of_nonneg ht]

theorem snd_ne_zero (hW : IsPotential W) {z : Phase d} (hz : ‖z.2‖ ^ 2 = W z.1) : z.2 ≠ 0 := by
  intro h
  rw [h, norm_zero] at hz
  have := hW.pos z.1
  norm_num at hz
  linarith

/-- **An orbit of energy `0` that arrives at a time `t < s` is the short orbit.**  If `(y,p)` has
energy `0` and `0 < t < s`, then `lg y` of the position at the time `t` is `t p/|p|`. -/
theorem lg_eq (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg)
    {z : Phase d} (hz : ‖z.2‖ ^ 2 = W z.1) (hR : ‖z.1‖ ≤ R) {t : ℝ} (ht : 0 < t) (hts : t < s) :
    lg z.1 (flow W t z).1 = (t / ‖z.2‖) • z.2 := by
  have hp := snd_ne_zero hW hz
  have hn := norm_div_smul hp ht.le
  have h1 : Dyn.expMap W z.1 ((t / ‖z.2‖) • z.2) = (flow W t z).1 := by
    rw [expMap_eq, hn, dirz_smul hW hz (div_pos ht (norm_pos_iff.2 hp))]
  rw [← h1]
  exact hL.inv z.1 hR _ (mem_ball_zero_iff.2 (hn.trans_lt hts))

/-- The reversed orbit: if `(x,p)` is the end of the short orbit from `y`, then `lg x y` is the
vector of length `|lg y x|` in the direction `-p`. -/
theorem lg_reverse (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x y : Pos d} (hx : ‖x‖ ≤ R) (h : lg y x ≠ 0) :
    ‖lg x y‖ = ‖lg y x‖ ∧
      dirz W x (lg x y) = Dyn.reversal (flow W ‖lg y x‖ (dirz W y (lg y x))) := by
  obtain ⟨hy, hs, he, -⟩ := hL.spec h
  have ht : 0 < ‖lg y x‖ := norm_pos_iff.2 h
  set t := ‖lg y x‖ with htd
  set z := dirz W y (lg y x) with hzd
  have hzx : (flow W t z).1 = x := by rw [← he]; rfl
  set z' := Dyn.reversal (flow W t z) with hz'
  have h1 : ‖z'.2‖ ^ 2 = W z'.1 := by
    simp only [hz', Dyn.reversal, norm_neg]
    exact norm_flow_snd hW y h t
  have h2 : z'.1 = x := hzx
  have h3 : flow W t z' = Dyn.reversal z := by
    have h4 := Dyn.flow_reversal hW (-t) (flow W t z)
    rwa [neg_neg, Dyn.flow_neg_flow hW] at h4
  have h5 : (flow W t z').1 = y := by rw [h3]; rfl
  have h6 := lg_eq hW hL h1 (by rw [h2]; exact hx) ht hs
  rw [h5, h2] at h6
  have hp := snd_ne_zero hW h1
  refine ⟨by rw [h6]; exact norm_div_smul hp ht.le, ?_⟩
  have h7 := dirz_smul hW h1 (div_pos ht (norm_pos_iff.2 hp))
  rwa [h2, ← h6] at h7

/-- The integral of `g ∘ (time reversal)` over the reversed orbit. -/
theorem integral_reverse (hW : IsPotential W) (g : Phase d → ℝ)
    (hg : ∀ z, g (Dyn.reversal z) = g z) (t : ℝ) (z : Phase d) :
    ∫ s in (0 : ℝ)..t, g (flow W s (Dyn.reversal (flow W t z))) =
      ∫ s in (0 : ℝ)..t, g (flow W s z) := by
  have h1 : ∀ s, g (flow W s (Dyn.reversal (flow W t z))) = g (flow W (t - s) z) := fun s => by
    have h2 := Dyn.flow_reversal hW (-s) (flow W t z)
    rw [neg_neg, ← (Dyn.IsPotential.isGlobalFlow hW).add] at h2
    rw [h2, hg, neg_add_eq_sub]
  simp only [h1]
  have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun s => g (flow W s z)) t
  rw [h3, sub_self, sub_zero]

end C1

open C1

/-- The orbit from `y` to `x`, reversed, is the orbit from `x` to `y`; it has the same action and
the same integral of `V`. -/
theorem IsLog.symm (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x y : Pos d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖lg x y‖ = ‖lg y x‖ ∧ Th W lg x y = Th W lg y x ∧
      ∀ V : Pos d → ℝ, Continuous V → Iv W V lg x y = Iv W V lg y x := by
  by_cases h : lg y x = 0
  · have h' : lg x y = 0 := by
      by_contra h1
      have h2 := (lg_reverse hW hL hy h1).1
      rw [h, norm_zero] at h2
      exact h1 (norm_eq_zero.1 h2.symm)
    simp [Th, Iv, act, orbInt, h, h']
  · obtain ⟨h1, h2⟩ := lg_reverse hW hL hx h
    refine ⟨h1, ?_, fun V _ => ?_⟩
    · rw [Th, Th, h1, h2]
      exact integral_reverse hW (fun z => 2 * ‖z.2‖ ^ 2) (fun z => by simp [Dyn.reversal]) _ _
    · rw [Iv, Iv, h1, h2]
      exact integral_reverse hW (fun z => V z.1) (fun z => rfl) _ _

end NextOrder.OneTheorem.Upper
