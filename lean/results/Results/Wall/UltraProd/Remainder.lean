import Results.Wall.Defs

/-! A second order Taylor remainder bound for bounded holomorphic functions on a disc, with
constants that depend only on the bound, the disc and the point. -/

set_option autoImplicit false

open Metric

namespace Results.Wall.UltraProdAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Cauchy's estimate for a function bounded by `C` on a closed disc inside its domain. -/
lemma norm_deriv_le_of_closedBall {f : ℂ → E} {r R C : ℝ} {z : ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hsub : closedBall z R ⊆ ball 0 r)
    (hC : ∀ w ∈ sphere z R, ‖f w‖ ≤ C) : ‖deriv f z‖ ≤ C / R :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    ((hf.mono hsub).diffContOnCl_ball subset_rfl) hC

/-- Uniform second order remainder estimate at a point `t` of the disc, with `ρ` a third of the
distance of `t` to the boundary. -/
lemma norm_remainder_le {f : ℂ → E} {r C ρ : ℝ} {t h : ℂ} (hρ : 0 < ρ)
    (htr : ‖t‖ + 3 * ρ ≤ r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hC : ∀ w ∈ ball (0 : ℂ) r, ‖f w‖ ≤ C) (hh : ‖h‖ ≤ ρ) :
    ‖deriv f t‖ ≤ C / ρ ∧
      ‖f (t + h) - f t - h • deriv f t‖ ≤ 2 * C / ρ ^ 2 * ‖h‖ ^ 2 := by
  have hsub : ∀ (z : ℂ) (R : ℝ), dist z t + R < 3 * ρ → closedBall z R ⊆ ball 0 r := by
    intro z R hzR w hw
    rw [mem_closedBall] at hw
    rw [mem_ball]
    have h1 := dist_triangle4 w z t 0
    rw [dist_zero_right t] at h1
    linarith
  have hd1 : ∀ (z : ℂ) (R : ℝ), 0 < R → dist z t + R < 3 * ρ → ‖deriv f z‖ ≤ C / R := by
    intro z R hR hzR
    exact norm_deriv_le_of_closedBall hR hf (hsub z R hzR)
      fun w hw => hC w (hsub z R hzR (sphere_subset_closedBall hw))
  refine ⟨hd1 t ρ hρ (by rw [dist_self]; linarith), ?_⟩
  have hdf : DifferentiableOn ℂ (deriv f) (ball 0 r) := hf.deriv isOpen_ball
  have hmem : ∀ z ∈ closedBall t ρ, z ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall] at hz
    exact hsub z 0 (by linarith) (mem_closedBall_self le_rfl)
  have hd2 : ∀ z ∈ closedBall t ρ, ‖deriv (deriv f) z‖ ≤ 2 * C / ρ ^ 2 := by
    intro z hz
    rw [mem_closedBall] at hz
    have hb : ∀ w ∈ sphere z ρ, ‖deriv f w‖ ≤ C / (ρ / 2) := by
      intro w hw
      rw [mem_sphere] at hw
      have h1 := dist_triangle w z t
      exact hd1 w (ρ / 2) (by linarith) (by linarith)
    have h2 := norm_deriv_le_of_closedBall hρ hdf (hsub z ρ (by linarith)) hb
    have e : C / (ρ / 2) / ρ = 2 * C / ρ ^ 2 := by
      field_simp
    rwa [e] at h2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC t (hmem t (mem_closedBall_self hρ.le)))
  have hM : 0 ≤ 2 * C / ρ ^ 2 := by positivity
  have hlip : ∀ z ∈ closedBall t ρ, ‖deriv f z - deriv f t‖ ≤ 2 * C / ρ ^ 2 * ‖z - t‖ :=
    fun z hz => (convex_closedBall t ρ).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hdf.differentiableAt (isOpen_ball.mem_nhds (hmem w hw))) hd2
      (mem_closedBall_self hρ.le) hz
  have hsm : closedBall t ‖h‖ ⊆ closedBall t ρ := closedBall_subset_closedBall hh
  have hg : ∀ z ∈ closedBall t ‖h‖,
      HasDerivAt (fun w => f w - w • deriv f t) (deriv f z - deriv f t) z := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hmem z (hsm hz)))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => w • deriv f t) (deriv f t) z := by
      simpa using (hasDerivAt_id z).smul_const (deriv f t)
    exact h1.sub h2
  have h3 := (convex_closedBall t ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2 * C / ρ ^ 2 * ‖h‖)
    (fun z hz => (hg z hz).hasDerivWithinAt)
    (fun z hz => (hlip z (hsm hz)).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 hz) hM))
    (mem_closedBall_self (norm_nonneg h))
    (show t + h ∈ closedBall t ‖h‖ by rw [mem_closedBall_iff_norm, add_sub_cancel_left])
  rw [add_sub_cancel_left] at h3
  have e : f (t + h) - (t + h) • deriv f t - (f t - t • deriv f t)
      = f (t + h) - f t - h • deriv f t := by
    rw [add_smul]; abel
  rw [e] at h3
  rwa [pow_two ‖h‖, ← mul_assoc]

end Results.Wall.UltraProdAux
