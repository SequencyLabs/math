import Results.Wall.HoloODE
import Results.Wall.Motions.Forms

/-! Package A36, helper: Lemma 8.1 as a statement on forms in a Hilbert space. -/

set_option autoImplicit false

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Results.Wall.Motions

/-- A form close to the inner product of `S u` and `S v` gives an operator close to `1`. -/
theorem norm_sub_le_of_form {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : F →L[ℂ] F) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x y, ‖⟪x, A y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖) (y : F) :
    ‖A y‖ ≤ δ * ‖y‖ := by
  have h1 : ‖A y‖ ^ 2 ≤ δ * ‖y‖ * ‖A y‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine (RCLike.re_le_norm _).trans ((h _ _).trans (le_of_eq ?_))
    ring
  rcases (norm_nonneg (A y)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [sq] at h1
    exact le_of_mul_le_mul_right h1 h0

/-- An operator within `1/2` of the identity is invertible, with inverse of norm at most `2`. -/
theorem inverse_of_near_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : F →L[ℂ] F) (h : ∀ y, ‖A y - y‖ ≤ 1 / 2 * ‖y‖) :
    IsUnit A ∧ (∀ x, A (Ring.inverse A x) = x) ∧ ∀ x, ‖Ring.inverse A x‖ ≤ 2 * ‖x‖ := by
  have hn : ‖1 - A‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      fun y => ?_) (by norm_num)
    rw [sub_apply, one_apply_eq_self, norm_sub_rev]
    exact h y
  have hu : IsUnit A := by
    have := isUnit_one_sub_of_norm_lt_one hn
    rwa [sub_sub_cancel] at this
  have hinv : ∀ x, A (Ring.inverse A x) = x := fun x => by
    have := congrArg (fun T : F →L[ℂ] F => T x) (Ring.mul_inverse_cancel A hu)
    simpa using this
  refine ⟨hu, hinv, fun x => ?_⟩
  have h1 := h (Ring.inverse A x)
  rw [hinv] at h1
  have h2 := norm_le_norm_add_norm_sub' (Ring.inverse A x) x
  rw [norm_sub_rev] at h1
  linarith

/-- Lemma 8.1 for one state, in operator form: `Bm t` is the moved operator, `Gm t` the
generator, `x t` the moved state and `y t` the same state as a functional. -/
theorem core_motions (β C₂ r₁ : ℝ) (hβ : 0 ≤ β) (hC₂ : 0 ≤ C₂) (hr : 0 < r₁) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      (ι : F →L[ℂ] H) (J : H →L[ℂ] F), (∀ x, ‖ι x‖ ≤ ‖x‖) → (∀ f, ‖J f‖ ≤ ‖f‖) →
      ∀ (Bm Gm : ℂ → F →L[ℂ] F), DifferentiableOn ℂ Bm (Metric.ball 0 r₁) →
      DifferentiableOn ℂ Gm (Metric.ball 0 r₁) →
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ y, ‖Bm t y - y‖ ≤ 1 / 2 * ‖y‖) →
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ y, ‖Gm t y‖ ≤ β * ‖y‖) →
      ∀ (x y : ℝ → F) (e : ℝ → H) (ε : ℝ),
        (∀ t : ℝ, y t = J (ι (x t))) →
        (∀ t : ℝ, |t| < r₁ → Bm t (x t) = (C₂ : ℂ) • y t + J (e t)) →
        (∀ t : ℝ, |t| < r₁ → HasDerivAt y (Gm t (x t)) t) →
        (∀ t : ℝ, |t| < r₁ → ‖e t‖ ≤ ε) →
        ∃ Φ : ℂ → H, DifferentiableOn ℂ Φ (Metric.ball 0 r₁) ∧
          (∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖Φ t‖ ≤ C * ‖ι (x 0)‖) ∧
          ∀ t : ℝ, |t| < r₁ → ‖ι (x t) - Φ t‖ ≤ C * ε := by
  obtain ⟨Cg, hCg, hode⟩ := holo_ode (2 * C₂ * β) r₁ (by positivity) hr
  refine ⟨max (2 * C₂ * Cg) (4 * C₂ * Cg * β + 2), le_trans (by positivity) (le_max_left _ _),
    ?_⟩
  intro F _ _ _ H _ _ ι J hι hJ Bm Gm hBd hGd hnear hGn x y e ε hy heq hder he
  obtain ⟨Rm, hRm⟩ : ∃ Rm : ℂ → F →L[ℂ] F, Rm = fun t => Ring.inverse (Bm t) := ⟨_, rfl⟩
  have hR : ∀ t ∈ Metric.ball (0 : ℂ) r₁,
      IsUnit (Bm t) ∧ (∀ a, Bm t (Rm t a) = a) ∧ ∀ a, ‖Rm t a‖ ≤ 2 * ‖a‖ := fun t ht => by
    rw [hRm]
    exact inverse_of_near_one (Bm t) (hnear t ht)
  have hRdiff : DifferentiableOn ℂ Rm (Metric.ball 0 r₁) := fun t ht => by
    rw [hRm]
    exact (differentiableAt_inverse (𝕜 := ℂ) (hR t ht).1).comp_differentiableWithinAt t (hBd t ht)
  obtain ⟨M, hM⟩ : ∃ M : ℂ → F →L[ℂ] F, M = fun t => (C₂ : ℂ) • (Gm t ∘L Rm t) := ⟨_, rfl⟩
  have hMdiff : DifferentiableOn ℂ M (Metric.ball 0 r₁) := by
    rw [hM]
    exact (hGd.clm_comp hRdiff).fun_const_smul (C₂ : ℂ)
  have hC₂n : ‖(C₂ : ℂ)‖ = C₂ := by rw [Complex.norm_real, Real.norm_of_nonneg hC₂]
  have hGR : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ a, ‖Gm t (Rm t a)‖ ≤ 2 * β * ‖a‖ := by
    intro t ht a
    refine (hGn t ht _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hR t ht).2.2 a) hβ).trans (le_of_eq ?_)
    ring
  have hMa : ∀ t a, M t a = (C₂ : ℂ) • Gm t (Rm t a) := fun t a => by
    rw [hM]
    rfl
  have hMn : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖M t‖ ≤ 2 * C₂ * β := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    rw [hMa, norm_smul, hC₂n]
    exact (mul_le_mul_of_nonneg_left (hGR t ht a) hC₂).trans (le_of_eq (by ring))
  have hmem : ∀ t : ℝ, |t| < r₁ → (t : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := fun t ht => by
    rwa [mem_ball_zero_iff, Complex.norm_real]
  have hx : ∀ t : ℝ, |t| < r₁ → x t = Rm t ((C₂ : ℂ) • y t + J (e t)) := by
    intro t ht
    have h2 : Bm t (Rm t ((C₂ : ℂ) • y t + J (e t))) = Bm t (x t) := by
      rw [heq t ht]
      exact (hR t (hmem t ht)).2.1 _
    have h3 : Function.Injective (Bm t) := by
      intro a b hab
      have h4 := hnear t (hmem t ht) (a - b)
      rw [map_sub, hab, sub_self, zero_sub, norm_neg] at h4
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
    exact (h3 h2).symm
  obtain ⟨f, hf⟩ : ∃ f : ℝ → F, f = fun t : ℝ => Gm t (Rm t (J (e t))) := ⟨_, rfl⟩
  have hy' : ∀ t : ℝ, |t| < r₁ → HasDerivAt y (M t (y t) + f t) t := by
    intro t ht
    have h3 : Gm t (x t) = M t (y t) + f t := by
      rw [hx t ht, map_add, map_add, map_smul, map_smul, hMa, hf]
    exact h3 ▸ hder t ht
  have hfn : ∀ t : ℝ, |t| < r₁ → ‖f t‖ ≤ 2 * β * ε := fun t ht => by
    rw [hf]
    exact (hGR t (hmem t ht) _).trans
      (mul_le_mul_of_nonneg_left ((hJ _).trans (he t ht)) (by positivity))
  obtain ⟨Ψ, hΨd, hΨb, hΨe⟩ := hode F M y f (2 * β * ε) hMdiff hMn hy' hfn
  have hy0 : ‖y 0‖ ≤ ‖ι (x 0)‖ := by
    rw [hy]
    exact hJ _
  refine ⟨fun t => ι ((C₂ : ℂ) • Rm t (Ψ t)), ?_, ?_, ?_⟩
  · exact ι.differentiable.comp_differentiableOn
      ((hRdiff.clm_apply hΨd).fun_const_smul (C₂ : ℂ))
  · intro t ht
    refine (hι _).trans ?_
    rw [norm_smul, hC₂n]
    have h1 : ‖Rm t (Ψ t)‖ ≤ 2 * (Cg * ‖ι (x 0)‖) :=
      ((hR t ht).2.2 _).trans (mul_le_mul_of_nonneg_left
        ((hΨb t ht).trans (mul_le_mul_of_nonneg_left hy0 hCg)) zero_le_two)
    refine (mul_le_mul_of_nonneg_left h1 hC₂).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    ring
  · intro t ht
    have hε : 0 ≤ ε := (norm_nonneg _).trans (he t ht)
    have h1 : ι (x t) - ι ((C₂ : ℂ) • Rm t (Ψ t))
        = ι (Rm t ((C₂ : ℂ) • (y t - Ψ t) + J (e t))) := by
      rw [hx t ht, ← map_sub ι]
      refine congrArg ι ?_
      rw [← map_smul (Rm t), ← map_sub (Rm t), smul_sub, sub_add_eq_add_sub]
    rw [h1]
    refine (hι _).trans (((hR t (hmem t ht)).2.2 _).trans ?_)
    have h2 : ‖(C₂ : ℂ) • (y t - Ψ t) + J (e t)‖ ≤ C₂ * (Cg * (2 * β * ε)) + ε := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hJ _).trans (he t ht)))
      rw [norm_smul, hC₂n]
      exact mul_le_mul_of_nonneg_left (hΨe t ht) hC₂
    refine (mul_le_mul_of_nonneg_left h2 zero_le_two).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
    ring

end Results.Wall.Motions
