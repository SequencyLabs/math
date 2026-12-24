module

public import NextOrder.Fourth.DefsRods

/-!
# Trajectories of nearby potentials

`traj_close`: two trajectories of `m(p) - W(q)` and `m(p) - U(q)` with the same initial point stay
within `A η` of each other for `|t| ≤ M`, if `|∇U - ∇W| ≤ η`.  Gronwall's lemma; the constant `A`
depends on `M` and on the bounds of the second derivatives only.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace NextOrder.Fourth.R5

variable {d : ℕ}

/-- The gradient of a function in a bounded set of `C_b^∞` is Lipschitz. -/
theorem norm_gradient_sub_le {B : ℕ → ℝ} {F : Pos d → ℝ} (hF : CbB 1 B F) (x y : Pos d) :
    ‖gradient F x - gradient F y‖ ≤ B 2 * ‖x - y‖ := by
  have h1 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.smooth.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)
  have h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B 2 := fun x => by
    have h := hF.norm_iteratedFDeriv_le 2 x
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun z _ => h1 z) (fun z _ => h2 z) convex_univ (mem_univ y) (mem_univ x)
  rwa [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The trajectory in the reverse direction of time. -/
theorem hasDerivAt_reverse {m W : Pos d → ℝ} {q p : ℝ → Pos d} (h : Traj m W q p) (t : ℝ) :
    HasDerivAt (fun t => q (-t)) (-gradient m (p (-t))) t ∧
      HasDerivAt (fun t => p (-t)) (-gradient W (q (-t))) t := by
  have h1 := (h.hq (-t)).scomp t (hasDerivAt_neg t)
  have h2 := (h.hp (-t)).scomp t (hasDerivAt_neg t)
  exact ⟨by simpa [Function.comp_def] using h1, by simpa [Function.comp_def] using h2⟩

/-- Gronwall's lemma for `f(0) = 0`, `|f'| ≤ K|f| + η` on `[0,t]`. -/
theorem gronwall_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    {K η : ℝ} (hK : 0 < K) (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hb : ∀ t, ‖f' t‖ ≤ K * ‖f t‖ + η) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ η / K * (Real.exp (K * t) - 1) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t) (δ := 0)
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => (hf s).hasDerivWithinAt)
    (by simp [h0]) (fun s _ => hb s) t ⟨ht, le_rfl⟩
  simpa [gronwallBound_of_K_ne_0 hK.ne'] using h

end NextOrder.Fourth.R5

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

open R5

/-- Trajectories of nearby potentials (Gronwall).  Used for `W` and `(1+2hs)W`, `|s| ≤ h^{-1/2}`,
with `η = 2 B₁ √h`. -/
theorem traj_close (B : ℕ → ℝ) (M : ℝ) : ∃ A, 0 ≤ A ∧ ∀ m W U : Pos d → ℝ, CbB 1 B m → CbB 1 B W →
    CbB 1 B U → ∀ η, 0 ≤ η → (∀ x, ‖gradient U x - gradient W x‖ ≤ η) →
    ∀ q p q' p' : ℝ → Pos d, Traj m W q p → Traj m U q' p' → q 0 = q' 0 → p 0 = p' 0 →
    ∀ t, |t| ≤ M → ‖q t - q' t‖ + ‖p t - p' t‖ ≤ A * η := by
  set K : ℝ := |B 2| + 1 with hKdef
  have hK : 0 < K := by positivity
  have hBK : B 2 ≤ K := (le_abs_self _).trans (by linarith)
  refine ⟨2 * (K⁻¹ * (Real.exp (K * |M|) - 1)), ?_, ?_⟩
  · have : 1 ≤ Real.exp (K * |M|) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ Real.exp (K * |M|) - 1 := by linarith
    positivity
  intro m W U hm hW hU η hη hUW q p q' p' h h' hq0 hp0 t ht
  -- the difference as a curve in phase space
  have key : ∀ (f f' : ℝ → Phase d), (∀ t, HasDerivAt f (f' t) t) → f 0 = 0 →
      (∀ t, ‖f' t‖ ≤ K * ‖f t‖ + η) → ∀ s, 0 ≤ s → s ≤ |M| →
      ‖(f s).1‖ + ‖(f s).2‖ ≤ 2 * (K⁻¹ * (Real.exp (K * |M|) - 1)) * η := by
    intro f f' hf h0 hb s hs hsM
    have h1 := gronwall_zero hK hf h0 hb hs
    have h2 : η / K * (Real.exp (K * s) - 1) ≤ K⁻¹ * (Real.exp (K * |M|) - 1) * η := by
      rw [div_eq_inv_mul, mul_assoc, mul_assoc, mul_comm η]
      gcongr
    have h3 := norm_fst_le (f s)
    have h4 := norm_snd_le (f s)
    linarith
  have est : ∀ x x' y y' : Pos d, ‖x - x'‖ ≤ ‖((x - x', y - y') : Phase d)‖ →
      ‖gradient m y - gradient m y'‖ ≤ K * ‖((x - x', y - y') : Phase d)‖ + η ∧
      ‖gradient W x - gradient U x'‖ ≤ K * ‖((x - x', y - y') : Phase d)‖ + η := by
    intro x x' y y' hx
    have hy : ‖y - y'‖ ≤ ‖((x - x', y - y') : Phase d)‖ := norm_snd_le (x - x', y - y')
    constructor
    · refine (norm_gradient_sub_le hm y y').trans ?_
      have : B 2 * ‖y - y'‖ ≤ K * ‖((x - x', y - y') : Phase d)‖ := by gcongr
      linarith
    · have h1 : gradient W x - gradient U x' =
        (gradient W x - gradient W x') - (gradient U x' - gradient W x') := by abel
      rw [h1]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_gradient_sub_le hW x x').trans ?_) (hUW x'))
      gcongr
  rcases le_total 0 t with h0 | h0
  · have h1 := key (fun t => (q t - q' t, p t - p' t))
      (fun t => (gradient m (p t) - gradient m (p' t), gradient W (q t) - gradient U (q' t)))
      (fun t => ((h.hq t).fun_sub (h'.hq t)).prodMk ((h.hp t).fun_sub (h'.hp t)))
      (by simp [hq0, hp0])
      (fun t => by
        obtain ⟨e1, e2⟩ := est (q t) (q' t) (p t) (p' t) (norm_fst_le (q t - q' t, p t - p' t))
        exact max_le e1 e2) t h0 ((le_abs_self t).trans (ht.trans (le_abs_self M)))
    exact h1
  · have h1 := key (fun t => (q (-t) - q' (-t), p (-t) - p' (-t)))
      (fun t => (-gradient m (p (-t)) - -gradient m (p' (-t)),
        -gradient W (q (-t)) - -gradient U (q' (-t))))
      (fun t => ((hasDerivAt_reverse h t).1.fun_sub (hasDerivAt_reverse h' t).1).prodMk
        ((hasDerivAt_reverse h t).2.fun_sub (hasDerivAt_reverse h' t).2))
      (by simp [hq0, hp0])
      (fun t => by
        obtain ⟨e1, e2⟩ := est (q (-t)) (q' (-t)) (p (-t)) (p' (-t))
          (norm_fst_le (q (-t) - q' (-t), p (-t) - p' (-t)))
        have e : ∀ a b : Pos d, ‖-a - -b‖ = ‖a - b‖ := fun a b => by
          rw [neg_sub_neg, norm_sub_rev]
        exact max_le ((e _ _).trans_le e1) ((e _ _).trans_le e2)) (-t) (by linarith)
      ((neg_abs_le t |> neg_le_neg).trans (by rw [neg_neg]; exact ht.trans (le_abs_self M)))
    simpa using h1

end NextOrder.Fourth.Rods
