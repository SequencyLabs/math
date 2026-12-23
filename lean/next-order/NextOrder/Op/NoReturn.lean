module

public import NextOrder.Op.Classes
public import NextOrder.Stub.D1

/-!
# No return for short times

Trajectories of `m(p) - U(x)` near the energy surface `m(p) = U(x)` move away from their starting
point with a speed of at least `√v₀` for `|t| ≤ t₁` (`no_return`).  In this zone `m(p) = |p|²`,
`|p|² ≥ 3v₀/4`, and `p` changes slowly, because `∇U` is bounded.  `exists_traj` gives a trajectory
through every point of phase space.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder.Op

variable {d : ℕ}

/-- A trajectory of `m(p) - U(x)` through every point. -/
theorem exists_traj {B : ℕ → ℝ} {m U : Pos d → ℝ} (hm : CbB 1 B m) (hU : CbB 1 B U) (z : Phase d) :
    ∃ q p : ℝ → Pos d, Traj m U q p ∧ q 0 = z.1 ∧ p 0 = z.2 := by
  have h := Dyn.isGlobalFlow_flowM hm hU
  have h1 : ∀ t, HasDerivAt (fun s => flowM m U s z) (gradient m (flowM m U t z).2,
      gradient U (flowM m U t z).1) t := fun t => h.hasDerivAt t z
  exact ⟨fun t => (flowM m U t z).1, fun t => (flowM m U t z).2,
    ⟨fun t => (h1 t).fst, fun t => (h1 t).snd⟩, by simp [h.zero], by simp [h.zero]⟩

/-- `∇m(p) = 2p` in the ball where `m(p) = |p|²`. -/
theorem gradient_symbol {B : ℕ → ℝ} {K : ℝ} {m : Pos d → ℝ} (hm : IsSymbol B K m) {p : Pos d}
    (hp : ‖p‖ < K) : gradient m p = (2 : ℝ) • p := by
  have h1 : m =ᶠ[𝓝 p] fun y => ‖y‖ ^ 2 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with y hy
    exact hm.eq_sq y (le_of_lt hy)
  have h2 : HasGradientAt (fun y : Pos d => ‖y‖ ^ 2) ((2 : ℝ) • p) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasStrictFDerivAt_norm_sq p).hasFDerivAt using 1
    ext v
    simp
  exact (h2.congr_of_eventuallyEq h1).gradient

/-- If `|f'(s)| ≤ 2C|s|`, then `|f(t) - f(0)| ≤ C t²`. -/
theorem norm_sub_le_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {C : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) {t : ℝ} (h : ∀ s, |s| ≤ |t| → ‖f' s‖ ≤ C * (2 * |s|)) :
    ‖f t - f 0‖ ≤ C * t ^ 2 := by
  have key : ∀ (g g' : ℝ → E), (∀ s, HasDerivAt g (g' s) s) → ∀ r, 0 ≤ r →
      (∀ s, 0 ≤ s → s ≤ r → ‖g' s‖ ≤ C * (2 * s)) → ‖g r - g 0‖ ≤ C * r ^ 2 := by
    intro g g' hg r hr hb
    have h1 : ∀ s, HasDerivAt (fun s : ℝ => C * s ^ 2) (C * (2 * s)) s := fun s => by
      simpa using (hasDerivAt_pow 2 s).const_mul C
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => g s - g 0)
      (f' := g') (a := 0) (b := r) ?_ ?_ (by simp) h1 (fun s hs => hb s hs.1 hs.2.le)
      (right_mem_Icc.2 hr)
    · exact fun s _ => ((hg s).sub_const _).continuousAt.continuousWithinAt
    · exact fun s _ => ((hg s).sub_const _).hasDerivWithinAt
  rcases le_total 0 t with ht | ht
  · refine key f f' hf t ht fun s h0 h1 => ?_
    simpa [abs_of_nonneg h0] using h s (by rwa [abs_of_nonneg h0, abs_of_nonneg ht])
  · have hg : ∀ s, HasDerivAt (fun s => f (-s)) (-f' (-s)) s := fun s => by
      simpa [Function.comp_def] using (hf (-s)).scomp s (hasDerivAt_neg s)
    have := key _ _ hg (-t) (by linarith) fun s h0 h1 => by
      rw [norm_neg]
      simpa [abs_of_nonneg h0] using h (-s) (by rwa [abs_neg, abs_of_nonneg h0, abs_of_nonpos ht])
    simpa using this

set_option linter.unusedVariables false in
/-- P11.  No return for short times, near the shell. -/
theorem no_return {B : ℕ → ℝ} {K v₀ t₁ : ℝ} (hv : 0 < v₀) (hK : 0 < K) (ht₁ : t₁ ≤ 1)
    (h1 : B 1 * t₁ ≤ min (3 / (8 * K)) (√v₀ / 2)) {m U : Pos d → ℝ} (hm : IsSymbol B K m)
    (hU : IsPot B K v₀ U) {q p : ℝ → Pos d} (hT : Traj m U q p)
    (hE : |m (p 0) - U (q 0)| ≤ min (v₀ / 4) (1 / 4)) {t : ℝ} (ht : |t| ≤ t₁) :
    √v₀ * |t| ≤ ‖q t - q 0‖ := by
  have hB : 0 ≤ B 1 := hU.cb.nonneg zero_le_one 1
  obtain ⟨h2, h3⟩ := le_min_iff.1 h1
  obtain ⟨hE1, hE2⟩ := le_min_iff.1 hE
  have e1 := abs_le.1 hE1
  have e2 := abs_le.1 hE2
  have u1 := hU.lower (q 0)
  have u2 := hU.upper (q 0)
  -- the starting momentum
  have p1 : ‖p 0‖ < K := by
    by_contra hc
    have := hm.ge _ (not_lt.1 hc)
    linarith
  have p2 : m (p 0) = ‖p 0‖ ^ 2 := hm.eq_sq _ p1.le
  have p3 : ‖p 0‖ < K - 3 / (8 * K) := by
    have k1 : 3 / (8 * K) * K = 3 / 8 := by field_simp
    have k2 : 0 < 3 / (8 * K) := by positivity
    have k3 : 0 ≤ K - 3 / (8 * K) := by
      by_contra hc
      nlinarith [mul_lt_mul_of_pos_right (not_le.1 hc) hK]
    refine lt_of_pow_lt_pow_left₀ 2 k3 ?_
    nlinarith [mul_pos k2 k2]
  -- the momentum changes slowly
  have p4 : ∀ s, ‖p s - p 0‖ ≤ B 1 * |s| := fun s => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := p) (s := univ)
      (fun r _ => (hT.hp r).hasDerivWithinAt) (fun r _ => hU.cb.norm_gradient_le (q r)) convex_univ
      (mem_univ 0) (mem_univ s)
    simpa using this
  have p5 : ∀ s, |s| ≤ |t| → gradient m (p s) = (2 : ℝ) • p s := fun s hs => by
    refine gradient_symbol hm ?_
    have a1 : B 1 * |s| ≤ B 1 * t₁ := mul_le_mul_of_nonneg_left (hs.trans ht) hB
    have a2 : ‖p s‖ ≤ ‖p s - p 0‖ + ‖p 0‖ := by simpa using norm_add_le (p s - p 0) (p 0)
    linarith [p4 s]
  -- the position
  have q1 : ‖q t - (2 * t) • p 0 - q 0‖ ≤ B 1 * t ^ 2 := by
    have hd : ∀ s, HasDerivAt (fun s => q s - (2 * s) • p 0)
        (gradient m (p s) - (2 : ℝ) • p 0) s := fun s => by
      have := ((hasDerivAt_id s).const_mul (2 : ℝ)).smul_const (p 0)
      simp only [mul_one, id] at this
      exact (hT.hq s).sub this
    have := norm_sub_le_sq (C := B 1) hd (t := t) fun s hs => by
      rw [p5 s hs, ← smul_sub, norm_smul]
      simp only [Real.norm_ofNat]
      nlinarith [p4 s]
    simpa using this
  have q2 : ‖(2 * t) • p 0‖ ≤ ‖q t - q 0‖ + ‖q t - (2 * t) • p 0 - q 0‖ := by
    have : (2 * t) • p 0 = (q t - q 0) - (q t - (2 * t) • p 0 - q 0) := by abel
    conv_lhs => rw [this]
    exact norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two] at q2
  have s0 : 0 < √v₀ := Real.sqrt_pos.2 hv
  have s1 : √v₀ ^ 2 = v₀ := Real.sq_sqrt hv.le
  have p6 : 3 / 4 * √v₀ ≤ ‖p 0‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    nlinarith
  have q3 : B 1 * t ^ 2 ≤ √v₀ / 2 * |t| := by
    rw [← sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hB) (abs_nonneg t),
      mul_le_mul_of_nonneg_right h3 (abs_nonneg t)]
  nlinarith [mul_le_mul_of_nonneg_left p6 (abs_nonneg t)]

end NextOrder.Op
