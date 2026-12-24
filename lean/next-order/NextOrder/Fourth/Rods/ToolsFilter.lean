module

public import NextOrder.Fourth.DefsRods

/-!
# The exact action filter

Finished proofs of the plan `notes/plan4/PERIODIC.md` (Appendix B) and of its referee: the filter,
continuity in `s` of functions of `K - 2sG`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace NextOrder.Fourth.Rods

section Filter

open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace

/-- **Shift of the contour to `-i∞`.** -/
theorem integral_eq_zero_of_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : ℂ → E} (hg : Differentiable ℂ g) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (h : ∀ x σ : ℝ, 0 ≤ σ → ‖g (x + (-σ : ℝ) * I)‖ ≤ C * Real.exp (-ε * σ) * (1 + x ^ 2)⁻¹) :
    ∫ x : ℝ, g x = 0 := by
  have hc := hg.continuous
  have hJ : Integrable fun x : ℝ => (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq
  have h0 : ∀ x : ℝ, ‖g x‖ ≤ C * (1 + x ^ 2)⁻¹ := fun x => by simpa using h x 0 le_rfl
  have hi : Integrable fun x : ℝ => g x :=
    (hJ.const_mul C).mono' (hc.comp continuous_ofReal).aestronglyMeasurable (.of_forall h0)
  -- a bound for every depth `σ`
  have key : ∀ σ : ℝ, 0 ≤ σ → ‖∫ x : ℝ, g x‖ ≤ C * Real.exp (-ε * σ) * Real.pi := fun σ hσ => by
    have h1 : ∀ T : ℝ, 0 ≤ T → ‖∫ x in (-T)..T, g x‖ ≤
        C * Real.exp (-ε * σ) * Real.pi + 2 * (C * (1 + T ^ 2)⁻¹ * σ) := fun T hT => by
      have hr := integral_boundary_rect_eq_zero_of_differentiableOn g ⟨-T, -σ⟩ ⟨T, 0⟩
        hg.differentiableOn
      simp only [ofReal_zero, zero_mul, add_zero] at hr
      have e : ∫ x in (-T)..T, g x = (∫ x in (-T)..T, g (x + (-σ : ℝ) * I)) +
          (I • (∫ y in (-σ)..0, g (T + y * I)) - I • ∫ y in (-σ)..0, g ((-T : ℝ) + y * I)) := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← hr]; abel
      have b1 : ‖∫ x in (-T)..T, g (x + (-σ : ℝ) * I)‖ ≤ C * Real.exp (-ε * σ) * Real.pi := by
        have hi1 := hJ.const_mul (C * Real.exp (-ε * σ))
        refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (.of_forall fun x _ => h x σ hσ) hi1.intervalIntegrable).trans ?_
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq,
          ← integral_const_mul]
        exact setIntegral_le_integral hi1 (.of_forall fun x => by positivity)
      have b2 : ∀ T' : ℝ, T' ^ 2 = T ^ 2 → ‖∫ y in (-σ)..0, g ((T' : ℝ) + y * I)‖ ≤
          C * (1 + T ^ 2)⁻¹ * σ := fun T' hT' => by
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := -σ) (b := 0) (f := fun y : ℝ => g ((T' : ℝ) + y * I)) (C := C * (1 + T ^ 2)⁻¹)
          fun y hy => by
            rw [uIoc_of_le (by linarith)] at hy
            have h3 := h T' (-y) (by linarith [hy.2])
            rw [neg_neg, hT'] at h3
            refine h3.trans ?_
            have : Real.exp (-ε * -y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hy.2])
            have h4 : C * Real.exp (-ε * -y) ≤ C := mul_le_of_le_one_right hC this
            gcongr
        simpa [abs_of_nonneg hσ] using h2
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add b1 ((norm_sub_le _ _).trans ?_))
      rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]
      have b3 := b2 T rfl
      have b4 := b2 (-T) (by ring)
      linarith
    have l1 := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).norm
    have l2 : Tendsto (fun T : ℝ => C * Real.exp (-ε * σ) * Real.pi +
        2 * (C * (1 + T ^ 2)⁻¹ * σ)) atTop (𝓝 (C * Real.exp (-ε * σ) * Real.pi)) := by
      have h3 : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
          (tendsto_pow_atTop two_ne_zero))
      simpa using tendsto_const_nhds.add (((h3.const_mul C).mul_const σ).const_mul 2)
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [eventually_ge_atTop 0] with T hT using h1 T hT
  have l3 : Tendsto (fun σ : ℝ => C * Real.exp (-ε * σ) * Real.pi) atTop (𝓝 0) := by
    have : Tendsto (fun σ : ℝ => Real.exp (-ε * σ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (this.const_mul C).mul_const Real.pi
  exact norm_le_zero_iff.1 (ge_of_tendsto l3
    (by filter_upwards [eventually_ge_atTop 0] with σ hσ using key σ hσ))

section Exp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `‖e^X v‖ ≤ e^b ‖v‖` if `Re ⟨u, X u⟩ ≤ b ‖u‖²` for all `u`. -/
theorem norm_exp_apply_le {X : H →L[ℂ] H} {b : ℝ}
    (hX : ∀ u, (⟪u, X u⟫_ℂ).re ≤ b * ‖u‖ ^ 2) (v : H) :
    ‖NormedSpace.exp X v‖ ≤ Real.exp b * ‖v‖ := by
  let y : ℝ → H := fun τ => NormedSpace.exp (τ • X) v
  have hy : ∀ τ, HasDerivAt y (X (y τ)) τ := fun τ => by
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X τ
    exact ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ h1
  let F : ℝ → ℝ := fun τ => Real.exp (-(2 * b) * τ) * ‖y τ‖ ^ 2
  have hF : ∀ τ, HasDerivAt F (Real.exp (-(2 * b) * τ) *
      (2 * (⟪y τ, X (y τ)⟫_ℂ).re - 2 * b * ‖y τ‖ ^ 2)) τ := fun τ => by
    let _ := InnerProductSpace.rclikeToReal ℂ H
    have h1 := (hy τ).norm_sq
    have h2 := ((hasDerivAt_id τ).const_mul (-(2 * b))).exp
    refine (h2.mul h1).congr_deriv ?_
    rw [real_inner_eq_re_inner ℂ]
    simp only [id, RCLike.re_to_complex]
    ring
  have hanti : Antitone F := antitone_of_deriv_nonpos (fun τ => (hF τ).differentiableAt) fun τ => by
    rw [(hF τ).deriv]
    have := hX (y τ)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have h1 := hanti (zero_le_one (α := ℝ))
  have e0 : F 0 = ‖v‖ ^ 2 := by simp [F, y]
  have e1 : F 1 = Real.exp (-(2 * b)) * ‖NormedSpace.exp X v‖ ^ 2 := by simp [F, y]
  rw [e0, e1] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.exp_natCast_mul]
  calc _ = Real.exp ((2 : ℕ) * b) * (Real.exp (-(2 * b)) * ‖NormedSpace.exp X v‖ ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]; push_cast; simp
    _ ≤ _ := by gcongr

/-- One step of the evolution, `(t, K, G, a)` with `t ≥ 0`, `K`, `G` self-adjoint and `G ≥ a`. -/
structure Step (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- the time -/
  t : ℝ
  /-- the Hamiltonian -/
  K : H →L[ℂ] H
  /-- the perturbation -/
  G : H →L[ℂ] H
  /-- the lower bound of `G` -/
  a : ℝ
  ht : 0 ≤ t
  hK : ∀ u, (⟪u, K u⟫_ℂ).im = 0
  hG : ∀ u, (⟪u, G u⟫_ℂ).im = 0
  hGa : ∀ u, a * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re

/-- `e^{it(K - zG)}` for complex `z`. -/
def Step.op (q : Step H) (z : ℂ) : H →L[ℂ] H := NormedSpace.exp ((I * q.t) • (q.K - z • q.G))

theorem Step.norm_le (q : Step H) (x σ : ℝ) (hσ : 0 ≤ σ) (v : H) :
    ‖q.op (x + (-σ : ℝ) * I) v‖ ≤ Real.exp (-(σ * (q.t * q.a))) * ‖v‖ := by
  refine norm_exp_apply_le (fun u => ?_) v
  have e : (⟪u, ((I * q.t) • (q.K - ((x : ℂ) + (-σ : ℝ) * I) • q.G)) u⟫_ℂ).re =
      -(σ * q.t) * (⟪u, q.G u⟫_ℂ).re := by
    simp only [_root_.smul_apply, _root_.sub_apply, inner_smul_right, inner_sub_right]
    simp [q.hK u, q.hG u]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (q.hGa u) (mul_nonneg hσ q.ht)
  linarith

theorem Step.differentiable (q : Step H) : Differentiable ℂ q.op := by
  have h1 : Differentiable ℂ (NormedSpace.exp : (H →L[ℂ] H) → H →L[ℂ] H) := fun X =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) X).differentiableAt
  exact h1.comp (by fun_prop)

/-- The product of the steps. -/
def steps (l : List (Step H)) (z : ℂ) : H →L[ℂ] H := (l.map fun q => q.op z).prod

/-- The sum of `t a`. -/
def weight (l : List (Step H)) : ℝ := (l.map fun q => q.t * q.a).sum

theorem steps_norm_le (l : List (Step H)) (x σ : ℝ) (hσ : 0 ≤ σ) (v : H) :
    ‖steps l (x + (-σ : ℝ) * I) v‖ ≤ Real.exp (-(σ * weight l)) * ‖v‖ := by
  induction l with
  | nil => simp [steps, weight]
  | cons q l ih =>
    have e : steps (q :: l) ((x : ℂ) + (-σ : ℝ) * I) v =
      q.op (x + (-σ : ℝ) * I) (steps l (x + (-σ : ℝ) * I) v) := by simp [steps]
    rw [e]
    refine (q.norm_le x σ hσ _).trans ((mul_le_mul_of_nonneg_left ih
        (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    simp [weight]; ring

theorem steps_differentiable (l : List (Step H)) : Differentiable ℂ (steps l) := by
  induction l with
  | nil =>
    have e : steps ([] : List (Step H)) = fun _ => 1 := by funext z; simp [steps]
    rw [e]
    exact differentiable_const _
  | cons q l ih =>
    have e : steps (q :: l) = fun z => q.op z * steps l z := by funext z; simp [steps]
    rw [e]
    exact q.differentiable.mul ih

/-- **The exact action filter**, one side.  Let `Ψ` be an entire function with
`|Ψ(x - iσ)| ≤ C e^{cσ}/(1+x²)` for `σ ≥ 0` (a function whose Fourier transform is supported in
`(-∞, c]`), and `c < ∑ t_j a_j`.  Then `∫ Ψ(x) ⟨u, ∏ e^{it_j(K_j - xG_j)} v⟩ dx = 0`. -/
theorem action_filter {Ψ : ℂ → ℂ} (hΨ : Differentiable ℂ Ψ) {C c : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x σ : ℝ, 0 ≤ σ → ‖Ψ (x + (-σ : ℝ) * I)‖ ≤ C * Real.exp (c * σ) * (1 + x ^ 2)⁻¹)
    (l : List (Step H)) (hc : c < weight l) (u v : H) :
    ∫ x : ℝ, Ψ x * ⟪u, steps l x v⟫_ℂ = 0 := by
  have hd : Differentiable ℂ fun z => Ψ z * ⟪u, steps l z v⟫_ℂ := by
    refine hΨ.mul ?_
    exact ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)).differentiable.comp
      (steps_differentiable l)
  refine integral_eq_zero_of_decay (g := fun z => Ψ z * ⟪u, steps l z v⟫_ℂ) hd
    (ε := weight l - c) (C := C * (‖u‖ * ‖v‖)) (by linarith) (by positivity) fun x σ hσ => ?_
  rw [norm_mul]
  have h1 := (norm_inner_le_norm (𝕜 := ℂ) u (steps l (x + (-σ : ℝ) * I) v)).trans
    (mul_le_mul_of_nonneg_left (steps_norm_le l x σ hσ v) (norm_nonneg u))
  refine (mul_le_mul (hb x σ hσ) h1 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show -(weight l - c) * σ = c * σ + -(σ * weight l) by ring, Real.exp_add]
  ring

end Exp

end Filter

section Pencil

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- continuity in `s` of a continuous function of `K - 2sG`, from Mathlib's `ContinuousOn.cfc` -/
theorem continuous_fcal_pencil {K G : H →L[ℂ] H} (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun s : ℝ => fcal f (K - ((2 * s : ℝ) : ℂ) • G) := by
  have hsa : ∀ s : ℝ, IsSelfAdjoint (K - ((2 * s : ℝ) : ℂ) • G) := fun s =>
    hK.sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) hG)
  have hc : Continuous fun s : ℝ => K - ((2 * s : ℝ) : ℂ) • G := by fun_prop
  rw [← continuousOn_univ]
  refine ContinuousOn.cfc (s := fun s => Metric.closedBall 0 (‖K - ((2 * s : ℝ) : ℂ) • G‖ + 1)) f
    (fun _ _ => isCompact_closedBall _ _) hc.continuousOn (fun s _ => ?_) (fun s _ => hsa s)
    (fun _ _ => hf.continuousOn)
  have h1 : ∀ᶠ t in 𝓝 s, ‖K - ((2 * t : ℝ) : ℂ) • G‖ < ‖K - ((2 * s : ℝ) : ℂ) • G‖ + 1 :=
    hc.norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with t ht e he
  rcases subsingleton_or_nontrivial H with h | h
  · simp [spectrum.of_subsingleton] at he
  · exact mem_closedBall_zero_iff.2 ((spectrum.norm_le_norm_of_mem he).trans ht.le)
end

end Pencil

end NextOrder.Fourth.Rods
