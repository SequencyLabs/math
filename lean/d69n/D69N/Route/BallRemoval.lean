/-
D69N formalization, the route to `WitnessHartree`: node A12, emptying a ball.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.CoreEnergy
public import D69N.Route.Localisation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Node A12: electrons are removed from a ball

Let `τ(x) = cutoffProfile ((x - z₀)/ϱ)` (`1` on the closed ball `B(z₀, ϱ)`, `0` outside the open
ball `B(z₀, 2ϱ)`), `T(x) = ∑_j τ(x_j)`, `ω = Real.smoothTransition` and `θ = ½π ω(T)`
(`A12.angle`).  The cut-off of the node is `G = cos θ`; its partner is `G' = sin θ`.

* `A12.formOn_eq_cos_add_sin`, the localisation formula for the pair `(cos θ, sin θ)`, for every
  smooth real `θ` of all positions and every group `S` of electrons:
  `form_Y(Ψ) = form_Y(cos θ Ψ) + form_Y(sin θ Ψ) - ½ ⟨∑_{j ∈ S} |∇_j θ|²⟩_Ψ`.
* `A12.gradSq_angle_le`: `∑_j |∇_j θ|² ≤ C ϱ⁻² #{j : |x_j - z₀| < 2ϱ}`, because `∇τ` vanishes
  outside the open ball.  The bound does not contain the number of all electrons.
* `form_Y(G'Ψ) ≥ E_Y(n) ‖G'Ψ‖²` by node A1, `‖GΨ‖² + ‖G'Ψ‖² = ‖Ψ‖²`, and
  `‖G'Ψ‖² ≤ t₀` because `G' = 0` if the ball is empty.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

variable {n : ℕ}

namespace A12

/-! ## The localisation formula for a pair `(cos θ, sin θ)` -/

/-- The product `G Ψ` of a real function of the positions and a wavefunction. -/
noncomputable def cut (G : Pos n → ℝ) (Ψ : Wavefn n) : Wavefn n := fun s x => (G x : ℂ) * Ψ s x

/-- `∑_{j ∈ S} |∇_j θ|²` at the point `x`. -/
noncomputable def gradSq (S : Finset (Fin n)) (θ : Pos n → ℝ) (x : Pos n) : ℝ :=
  ∑ j ∈ S, ∑ a, fderiv ℝ θ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) ^ 2

theorem smooth_cut {G : Pos n → ℝ} (hG : ContDiff ℝ ∞ G) {Ψ : Wavefn n} (hΨ : Smooth Ψ) :
    Smooth (cut G Ψ) := fun s =>
  ⟨(Complex.ofRealCLM.contDiff.comp hG).mul (hΨ s).1, (hΨ s).2.mul_left⟩

/-- A symmetric factor preserves the antisymmetry. -/
theorem antisymm_cut {G : Pos n → ℝ} (hG : ∀ (π : Equiv.Perm (Fin n)) x, G (x ∘ π) = G x)
    {Ψ : Wavefn n} (hΨ : Antisymm Ψ) : Antisymm (cut G Ψ) := by
  intro π hπ s x
  rw [cut, cut, hG, hΨ π hπ s x]
  ring

theorem norm_sq_cut (G : Pos n → ℝ) (Ψ : Wavefn n) (s : Spin n) (x : Pos n) :
    ‖cut G Ψ s x‖ ^ 2 = G x ^ 2 * ‖Ψ s x‖ ^ 2 := by
  rw [cut, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `|cos θ Ψ|² + |sin θ Ψ|² = |Ψ|²` at every point. -/
theorem norm_sq_cos_add_sin (θ : Pos n → ℝ) (Ψ : Wavefn n) (s : Spin n) (x : Pos n) :
    ‖cut (fun x => Real.cos (θ x)) Ψ s x‖ ^ 2 + ‖cut (fun x => Real.sin (θ x)) Ψ s x‖ ^ 2
      = ‖Ψ s x‖ ^ 2 := by
  rw [norm_sq_cut, norm_sq_cut, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]

/-- `F |G Ψ|²` is integrable if `F |Ψ|²` is and `|G| ≤ 1`. -/
theorem integrable_mul_cut {G : Pos n → ℝ} (hG : Continuous G) (h1 : ∀ x, |G x| ≤ 1)
    {Ψ : Wavefn n} {F : Pos n → ℝ} {s : Spin n} (hF : Integrable fun x => F x * ‖Ψ s x‖ ^ 2) :
    Integrable fun x => F x * ‖cut G Ψ s x‖ ^ 2 := by
  refine (hF.bdd_mul (c := 1) (f := fun x => G x ^ 2) (hG.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)).congr (Filter.Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h1 x)
  · simp only [norm_sq_cut]
    ring

/-- `⟨F⟩_Ψ = ⟨F⟩_{cos θ Ψ} + ⟨F⟩_{sin θ Ψ}`. -/
theorem mean_eq_cos_add_sin {θ : Pos n → ℝ} (hθ : Continuous θ) {Ψ : Wavefn n} {F : Pos n → ℝ}
    (hF : ∀ s, Integrable fun x => F x * ‖Ψ s x‖ ^ 2) :
    mean Ψ F = mean (cut (fun x => Real.cos (θ x)) Ψ) F
      + mean (cut (fun x => Real.sin (θ x)) Ψ) F := by
  simp only [mean]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : Continuous fun x => Real.cos (θ x) := Real.continuous_cos.comp hθ
  have h2 : Continuous fun x => Real.sin (θ x) := Real.continuous_sin.comp hθ
  rw [← integral_add (integrable_mul_cut h1 (fun _ => Real.abs_cos_le_one _) (hF s))
    (integrable_mul_cut h2 (fun _ => Real.abs_sin_le_one _) (hF s))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← mul_add, norm_sq_cos_add_sin]

/-- `‖Ψ‖² = ‖cos θ Ψ‖² + ‖sin θ Ψ‖²`. -/
theorem nSq_eq_cos_add_sin {θ : Pos n → ℝ} (hθ : Continuous θ) {Ψ : Wavefn n} (hΨ : Smooth Ψ) :
    nSq Ψ = nSq (cut (fun x => Real.cos (θ x)) Ψ) + nSq (cut (fun x => Real.sin (θ x)) Ψ) := by
  have h := mean_eq_cos_add_sin hθ (F := fun _ => 1) (Ψ := Ψ)
    (by simpa only [one_mul] using fun s => A4.integrable_norm_sq (hΨ s))
  simp only [mean, one_mul] at h
  exact h

/-- The product rule for `G Ψ`, `G` with derivative `G'`. -/
theorem partialDeriv_cut {G : Pos n → ℝ} {G' : Pos n →L[ℝ] ℝ} {x : Pos n}
    (hG : HasFDerivAt G G' x) {Ψ : Wavefn n} (hΨ : Smooth Ψ) (s : Spin n) (j : Fin n) (a : Fin 3) :
    partialDeriv (cut G Ψ s) j a x = (G x : ℂ) * partialDeriv (Ψ s) j a x
      + ((G' (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℝ) : ℂ) * Ψ s x := by
  have h1 : HasFDerivAt (fun x => (G x : ℂ)) (Complex.ofRealCLM.comp G') x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hG
  have h := partialDeriv_mul h1.differentiableAt ((hΨ s).1.differentiable (by simp) x) j a
  have h2 : partialDeriv (fun x => (G x : ℂ)) j a x
      = ((G' (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℝ) : ℂ) := by
    rw [partialDeriv, h1.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  rw [h2] at h
  exact h

/-- **The pointwise localisation identity**:
`|∂(cos θ Ψ)|² + |∂(sin θ Ψ)|² = |∂Ψ|² + (∂θ)² |Ψ|²`. -/
theorem norm_sq_partialDeriv_cos_add_sin {θ : Pos n → ℝ} (hθ : ContDiff ℝ ∞ θ) {Ψ : Wavefn n}
    (hΨ : Smooth Ψ) (s : Spin n) (j : Fin n) (a : Fin 3) (x : Pos n) :
    ‖partialDeriv (cut (fun x => Real.cos (θ x)) Ψ s) j a x‖ ^ 2
        + ‖partialDeriv (cut (fun x => Real.sin (θ x)) Ψ s) j a x‖ ^ 2
      = ‖partialDeriv (Ψ s) j a x‖ ^ 2
        + fderiv ℝ θ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) ^ 2 * ‖Ψ s x‖ ^ 2 := by
  have hd : HasFDerivAt θ (fderiv ℝ θ x) x := (hθ.differentiable (by simp) x).hasFDerivAt
  rw [partialDeriv_cut hd.cos hΨ, partialDeriv_cut hd.sin hΨ, A4.norm_sq_comb, A4.norm_sq_comb]
  simp only [smul_apply, smul_eq_mul]
  linear_combination (‖partialDeriv (Ψ s) j a x‖ ^ 2
    + fderiv ℝ θ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) ^ 2 * ‖Ψ s x‖ ^ 2)
      * Real.sin_sq_add_cos_sq (θ x)

theorem continuous_fderiv_apply {θ : Pos n → ℝ} (hθ : ContDiff ℝ ∞ θ) (v : Pos n) :
    Continuous fun x => fderiv ℝ θ x v :=
  (hθ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_gradSq (S : Finset (Fin n)) {θ : Pos n → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    Continuous (gradSq S θ) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_fderiv_apply hθ _).pow 2

/-- **The kinetic identity**:
`∑_{j∈S} ‖∇_j Ψ‖² + ⟨∑_{j∈S} |∇_j θ|²⟩_Ψ = ∑_{j∈S} (‖∇_j (cos θ Ψ)‖² + ‖∇_j (sin θ Ψ)‖²)`. -/
theorem kinOn_cos_add_sin (S : Finset (Fin n)) {θ : Pos n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {Ψ : Wavefn n} (hΨ : Smooth Ψ) :
    kinOn S (cut (fun x => Real.cos (θ x)) Ψ) + kinOn S (cut (fun x => Real.sin (θ x)) Ψ)
      = kinOn S Ψ + mean Ψ (gradSq S θ) := by
  have hc : Smooth (cut (fun x => Real.cos (θ x)) Ψ) :=
    smooth_cut (Real.contDiff_cos.comp hθ) hΨ
  have hs : Smooth (cut (fun x => Real.sin (θ x)) Ψ) :=
    smooth_cut (Real.contDiff_sin.comp hθ) hΨ
  have hi : ∀ s (j : Fin n) (a : Fin 3), Integrable fun x =>
      fderiv ℝ θ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) ^ 2 * ‖Ψ s x‖ ^ 2 :=
    fun s j a => A4.integrable_mul_norm_sq (hΨ s) ((continuous_fderiv_apply hθ _).pow 2)
  simp only [kinOn, mean, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h3 : ∫ x, gradSq S θ x * ‖Ψ s x‖ ^ 2 = ∑ j ∈ S, ∑ a, ∫ x,
      fderiv ℝ θ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) ^ 2 * ‖Ψ s x‖ ^ 2 := by
    simp only [gradSq, Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hi s j a]
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun a _ => hi s j a
  rw [h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_add (A4.integrable_norm_sq ((hc s).partialDeriv j a))
      (A4.integrable_norm_sq ((hs s).partialDeriv j a)),
    ← integral_add (A4.integrable_norm_sq ((hΨ s).partialDeriv j a)) (hi s j a)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    norm_sq_partialDeriv_cos_add_sin hθ hΨ s j a x)

/-- **The localisation formula for the pair `(cos θ, sin θ)`**, `θ` a smooth real function of the
positions of all electrons:
`form_Y(Ψ) = form_Y(cos θ Ψ) + form_Y(sin θ Ψ) - ½ ⟨∑_{j ∈ S} |∇_j θ|²⟩_Ψ`. -/
theorem formOn_eq_cos_add_sin (Y : Finset E3) (S : Finset (Fin n)) {θ : Pos n → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {Ψ : Wavefn n} (hΨ : Smooth Ψ) :
    formOn Y S Ψ = formOn Y S (cut (fun x => Real.cos (θ x)) Ψ)
      + formOn Y S (cut (fun x => Real.sin (θ x)) Ψ) - 1 / 2 * mean Ψ (gradSq S θ) := by
  simp only [formOn]
  rw [mean_eq_cos_add_sin hθ.continuous fun s => A4.integrable_coulOn Y S (hΨ s)]
  linear_combination -(1 / 2) * kinOn_cos_add_sin S hθ hΨ

/-! ## The angle -/

/-- `T(x) = ∑_j τ(x_j)` with `τ(x) = cutoffProfile ((x - z₀)/ϱ)`: a smooth count of the electrons in
the ball about `z₀`. -/
noncomputable def count (ϱ : ℝ) (z₀ : E3) (x : Pos n) : ℝ :=
  ∑ j, cutoffProfile (ϱ⁻¹ • (x j - z₀))

/-- `θ = ½π ω(T)`, `ω` the smooth step. -/
noncomputable def angle (ϱ : ℝ) (z₀ : E3) (x : Pos n) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (count ϱ z₀ x)

/-- The number of electrons in the open ball `B(z₀, 2ϱ)`. -/
noncomputable def num (ϱ : ℝ) (z₀ : E3) (x : Pos n) : ℝ :=
  ((Finset.univ.filter fun j => ‖x j - z₀‖ < 2 * ϱ).card : ℝ)

variable {ϱ : ℝ} {z₀ : E3}

theorem contDiff_scale (ϱ : ℝ) (z₀ : E3) :
    ContDiff ℝ ∞ fun x : E3 => cutoffProfile (ϱ⁻¹ • (x - z₀)) :=
  cutoffProfile_contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ϱ⁻¹)

theorem contDiff_count (ϱ : ℝ) (z₀ : E3) : ContDiff ℝ ∞ (count (n := n) ϱ z₀) :=
  ContDiff.sum fun j _ => (contDiff_scale ϱ z₀).comp (contDiff_apply ℝ (fun _ : Fin n => E3) j)

theorem contDiff_angle (ϱ : ℝ) (z₀ : E3) : ContDiff ℝ ∞ (angle (n := n) ϱ z₀) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_count ϱ z₀))

theorem angle_mem (ϱ : ℝ) (z₀ : E3) (x : Pos n) : angle ϱ z₀ x ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨mul_nonneg Real.pi_div_two_pos.le (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right Real.pi_div_two_pos.le (Real.smoothTransition.le_one _)⟩

theorem angle_comp_perm (ϱ : ℝ) (z₀ : E3) (π : Equiv.Perm (Fin n)) (x : Pos n) :
    angle ϱ z₀ (x ∘ π) = angle ϱ z₀ x := by
  rw [angle, angle, count, count]
  congr 2
  exact Equiv.sum_comp π fun j => cutoffProfile (ϱ⁻¹ • (x j - z₀))

theorem tau_eq_zero (hϱ : 0 < ϱ) {x : E3} (h : 2 * ϱ ≤ ‖x - z₀‖) :
    cutoffProfile (ϱ⁻¹ • (x - z₀)) = 0 := by
  apply cutoffProfile_eq_zero
  rwa [A4.norm_scale hϱ, le_div_iff₀ hϱ]

/-- The angle depends only on the electrons in the open ball `B(z₀, 2ϱ)`. -/
theorem angle_congr (hϱ : 0 < ϱ) {x x' : Pos n}
    (h : ∀ j, x j = x' j ∨ 2 * ϱ ≤ ‖x j - z₀‖ ∧ 2 * ϱ ≤ ‖x' j - z₀‖) :
    angle ϱ z₀ x = angle ϱ z₀ x' := by
  rw [angle, angle, count, count]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with h | ⟨h1, h2⟩
  · rw [h]
  · rw [tau_eq_zero hϱ h1, tau_eq_zero hϱ h2]

/-- If an electron is in the closed ball `B(z₀, ϱ)` then `θ = ½π`. -/
theorem angle_eq_pi_div_two (hϱ : 0 < ϱ) {x : Pos n} {j : Fin n} (h : ‖x j - z₀‖ ≤ ϱ) :
    angle ϱ z₀ x = Real.pi / 2 := by
  have h1 : (1 : ℝ) ≤ count ϱ z₀ x := by
    have h2 : cutoffProfile (ϱ⁻¹ • (x j - z₀)) = 1 := by
      apply cutoffProfile_eq_one
      rwa [A4.norm_scale hϱ, div_le_one hϱ]
    rw [← h2]
    exact Finset.single_le_sum (f := fun j => cutoffProfile (ϱ⁻¹ • (x j - z₀)))
      (fun _ _ => cutoffProfile_nonneg _) (Finset.mem_univ j)
  rw [angle, Real.smoothTransition.one_of_one_le h1, mul_one]

/-- `sin² θ` is at most the number of electrons in the ball: it vanishes if there is none. -/
theorem sin_angle_sq_le (hϱ : 0 < ϱ) (x : Pos n) : Real.sin (angle ϱ z₀ x) ^ 2 ≤ num ϱ z₀ x := by
  by_cases h : ∃ j, ‖x j - z₀‖ < 2 * ϱ
  · obtain ⟨j, hj⟩ := h
    refine (Real.sin_sq_le_one _).trans ?_
    rw [num, Nat.one_le_cast, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
  · have h0 : count ϱ z₀ x = 0 := Finset.sum_eq_zero fun j _ =>
      tau_eq_zero hϱ (not_lt.1 (not_exists.1 h j))
    rw [angle, h0, Real.smoothTransition.zero, mul_zero, Real.sin_zero, zero_pow two_ne_zero]
    exact Nat.cast_nonneg _

/-- The derivative of the smooth step is bounded. -/
theorem exists_deriv_step_bound : ∃ L : ℝ, ∀ t, |deriv Real.smoothTransition t| ≤ L := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine (hs.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_)
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · refine IsLocalMin.deriv_eq_zero (.of_forall fun u => ?_)
    rw [Real.smoothTransition.zero_of_nonpos ht.le]
    exact Real.smoothTransition.nonneg u
  · refine IsLocalMax.deriv_eq_zero (.of_forall fun u => ?_)
    rw [Real.smoothTransition.one_of_one_le ht.le]
    exact Real.smoothTransition.le_one u

/-- `∂_{j,a} θ = ½π ω'(T) ∂_a τ(x_j)`. -/
theorem fderiv_angle (ϱ : ℝ) (z₀ : E3) (x : Pos n) (j : Fin n) (v : E3) :
    fderiv ℝ (angle ϱ z₀) x (Pi.single j v) = Real.pi / 2 *
      (deriv Real.smoothTransition (count ϱ z₀ x)
        * fderiv ℝ (fun x : E3 => cutoffProfile (ϱ⁻¹ • (x - z₀))) (x j) v) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h0 : ∀ l : Fin n, HasFDerivAt (fun x : Pos n => cutoffProfile (ϱ⁻¹ • (x l - z₀)))
      ((fderiv ℝ (fun x : E3 => cutoffProfile (ϱ⁻¹ • (x - z₀))) (x l)).comp
        (ContinuousLinearMap.proj l)) x := fun l =>
    HasFDerivAt.comp x (g := fun x : E3 => cutoffProfile (ϱ⁻¹ • (x - z₀)))
      (((contDiff_scale ϱ z₀).differentiable (by simp) (x l)).hasFDerivAt) (hasFDerivAt_apply l x)
  have h1 : HasFDerivAt (count (n := n) ϱ z₀) _ x := HasFDerivAt.fun_sum fun l _ => h0 l
  have h2 : HasFDerivAt (angle (n := n) ϱ z₀) _ x :=
    (((hs.differentiable (by simp) (count ϱ z₀ x)).hasDerivAt).comp_hasFDerivAt x h1).const_mul
      (Real.pi / 2)
  rw [h2.fderiv]
  simp only [smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, map_zero])
    fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]

/-- `|∇τ(x)|² ≤ (M/ϱ)²` in the open ball `B(z₀, 2ϱ)`, and `∇τ(x) = 0` outside. -/
theorem norm_fderiv_tau_sq_le {M : ℝ} (hM : ∀ y : E3, ‖fderiv ℝ cutoffProfile y‖ ≤ M)
    (hϱ : 0 < ϱ) (x : E3) :
    ‖fderiv ℝ (fun x : E3 => cutoffProfile (ϱ⁻¹ • (x - z₀))) x‖ ^ 2
      ≤ if ‖x - z₀‖ < 2 * ϱ then (M / ϱ) ^ 2 else 0 := by
  split_ifs with h
  · exact pow_le_pow_left₀ (norm_nonneg _)
      (A4.norm_fderiv_scale_le cutoffProfile_contDiff hϱ hM z₀ x) 2
  · have h0 : fderiv ℝ (fun x : E3 => cutoffProfile (ϱ⁻¹ • (x - z₀))) x = 0 := by
      refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun x' => ?_)
      simp only [tau_eq_zero hϱ (not_lt.1 h)]
      exact cutoffProfile_nonneg _
    rw [h0, norm_zero, zero_pow two_ne_zero]

/-- `∑_j |∇_j θ|² ≤ (½π L M/ϱ)² #{j : |x_j - z₀| < 2ϱ}`. -/
theorem gradSq_angle_le {L M : ℝ} (hL : ∀ t, |deriv Real.smoothTransition t| ≤ L)
    (hM : ∀ y : E3, ‖fderiv ℝ cutoffProfile y‖ ≤ M) (hϱ : 0 < ϱ) (x : Pos n) :
    gradSq Finset.univ (angle ϱ z₀) x
      ≤ (Real.pi / 2 * L * M) ^ 2 / ϱ ^ 2 * num ϱ z₀ x := by
  have h1 : ∀ j : Fin n, ∑ a, fderiv ℝ (angle ϱ z₀) x
      (Pi.single j (EuclideanSpace.single a (1 : ℝ))) ^ 2
      ≤ if ‖x j - z₀‖ < 2 * ϱ then (Real.pi / 2 * L * M) ^ 2 / ϱ ^ 2 else 0 := by
    intro j
    have h2 : ∑ a, fderiv ℝ (angle ϱ z₀) x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) ^ 2
        = (Real.pi / 2) ^ 2 * |deriv Real.smoothTransition (count ϱ z₀ x)| ^ 2
          * ‖fderiv ℝ (fun x : E3 => cutoffProfile (ϱ⁻¹ • (x - z₀))) (x j)‖ ^ 2 := by
      rw [← A4.sum_apply_sq, Finset.mul_sum, sq_abs]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fderiv_angle]
      ring
    have h3 := norm_fderiv_tau_sq_le (z₀ := z₀) hM hϱ (x j)
    have h4 : |deriv Real.smoothTransition (count ϱ z₀ x)| ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
    rw [h2]
    split_ifs with h
    · rw [ite_eq_left h] at h3
      calc _ ≤ (Real.pi / 2) ^ 2 * L ^ 2 * (M / ϱ) ^ 2 := by gcongr
        _ = _ := by rw [div_pow]; ring
    · rw [ite_eq_right h] at h3
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
  calc gradSq Finset.univ (angle ϱ z₀) x
      ≤ ∑ j, if ‖x j - z₀‖ < 2 * ϱ then (Real.pi / 2 * L * M) ^ 2 / ϱ ^ 2 else 0 :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, num, mul_comm]

/-! ## Means of the number of electrons in the ball -/

theorem num_eq_sum (ϱ : ℝ) (z₀ : E3) (x : Pos n) :
    num ϱ z₀ x = ∑ j, if ‖x j - z₀‖ < 2 * ϱ then (1 : ℝ) else 0 := by
  rw [num, Finset.sum_boole]

theorem measurable_num (ϱ : ℝ) (z₀ : E3) : Measurable (num (n := n) ϱ z₀) := by
  have h : num (n := n) ϱ z₀ = fun x => ∑ j, if ‖x j - z₀‖ < 2 * ϱ then (1 : ℝ) else 0 :=
    funext (num_eq_sum ϱ z₀)
  rw [h]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact (isOpen_lt ((continuous_apply j).sub continuous_const).norm
    continuous_const).measurableSet

theorem integrable_num {Ψ : Wavefn n} (hΨ : Smooth Ψ) (ϱ : ℝ) (z₀ : E3) (s : Spin n) :
    Integrable fun x => num ϱ z₀ x * ‖Ψ s x‖ ^ 2 := by
  refine (A4.integrable_norm_sq (hΨ s)).bdd_mul (c := n)
    (measurable_num ϱ z₀).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [num, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- `⟨F⟩_Ψ ≤ c ⟨N⟩_Ψ` if `F ≤ c N`, `N` the number of electrons in the ball. -/
theorem mean_le_num {Ψ : Wavefn n} (hΨ : Smooth Ψ) {F : Pos n → ℝ} (hF : Continuous F) {c : ℝ}
    (h : ∀ x, F x ≤ c * num ϱ z₀ x) : mean Ψ F ≤ c * mean Ψ (num ϱ z₀) := by
  simp only [mean]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_mono (A4.integrable_mul_norm_sq (hΨ s) hF)
    ((integrable_num hΨ ϱ z₀ s).const_mul c) fun x => ?_
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (by positivity)

/-- `‖sin θ Ψ‖²` is at most the mean number of electrons in the ball. -/
theorem nSq_sin_le {Ψ : Wavefn n} (hΨ : Smooth Ψ) (hϱ : 0 < ϱ) :
    nSq (cut (fun x => Real.sin (angle ϱ z₀ x)) Ψ) ≤ mean Ψ (num ϱ z₀) := by
  have h1 : nSq (cut (fun x => Real.sin (angle ϱ z₀ x)) Ψ)
      = mean Ψ fun x => Real.sin (angle ϱ z₀ x) ^ 2 := by
    simp only [nSq, mean, norm_sq_cut]
  rw [h1, ← one_mul (mean Ψ (num ϱ z₀))]
  refine mean_le_num hΨ ((Real.continuous_sin.comp (contDiff_angle ϱ z₀).continuous).pow 2)
    fun x => ?_
  rw [one_mul]
  exact sin_angle_sq_le hϱ x

/-- `t₀ ≥ 0`. -/
theorem mean_num_nonneg (Ψ : Wavefn n) (ϱ : ℝ) (z₀ : E3) : 0 ≤ mean Ψ (num ϱ z₀) :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (by positivity)

end A12

/-! ## The node -/

/-- **Node A12, emptying a ball.**  With an absolute constant `C`: let `Ψ ∈ C_c^∞` be antisymmetric,
`‖Ψ‖ = 1`, `form_Y(Ψ) ≤ E_Y(n) + ε`, and `t₀` the mean number of electrons in `B(z₀, 2ϱ)`.  There is
a smooth cut-off `0 ≤ G ≤ 1` that depends only on the electrons in this ball, vanishes if an
electron is in the closed ball `B(z₀, ϱ)`, keeps `GΨ` an antisymmetric test function, and satisfies
`‖GΨ‖² ≥ 1 - t₀` and `form_Y(GΨ) ≤ E_Y(n) ‖GΨ‖² + ε + C t₀/ϱ²`. -/
theorem A12_BallRemoval_holds : A12_BallRemoval := by
  obtain ⟨L, hL⟩ := A12.exists_deriv_step_bound
  obtain ⟨M, -, hM⟩ := exists_fderiv_cutoffProfile_bound
  refine ⟨(Real.pi / 2 * L * M) ^ 2 + 1, by positivity, ?_⟩
  intro n Y Ψ z₀ ϱ ε t₀ hϱ hΨ ha h1 hE ht
  replace ht : t₀ = mean Ψ (A12.num ϱ z₀) := ht
  have hθ := A12.contDiff_angle (n := n) ϱ z₀
  have hcos : ContDiff ℝ ∞ fun x : Pos n => Real.cos (A12.angle ϱ z₀ x) :=
    Real.contDiff_cos.comp hθ
  have hsin : ContDiff ℝ ∞ fun x : Pos n => Real.sin (A12.angle ϱ z₀ x) :=
    Real.contDiff_sin.comp hθ
  have hn := A12.nSq_eq_cos_add_sin hθ.continuous hΨ
  have hs := A12.nSq_sin_le (z₀ := z₀) hΨ hϱ
  refine ⟨fun x => Real.cos (A12.angle ϱ z₀ x), hcos, fun x => ⟨?_, Real.cos_le_one _⟩,
    fun x x' h => congrArg Real.cos (A12.angle_congr hϱ h),
    fun x j h => (congrArg Real.cos (A12.angle_eq_pi_div_two hϱ h)).trans Real.cos_pi_div_two,
    A12.smooth_cut hcos hΨ, A12.antisymm_cut (fun π x => by rw [A12.angle_comp_perm]) ha, ?_, ?_⟩
  · have h := A12.angle_mem ϱ z₀ x
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.2 Real.pi_div_two_pos.le).trans h.1) h.2
  · change 1 - t₀ ≤ nSq (A12.cut (fun x => Real.cos (A12.angle ϱ z₀ x)) Ψ)
    linarith
  · change formOn Y Finset.univ (A12.cut (fun x => Real.cos (A12.angle ϱ z₀ x)) Ψ)
      ≤ gsE n Y * nSq (A12.cut (fun x => Real.cos (A12.angle ϱ z₀ x)) Ψ) + ε
        + ((Real.pi / 2 * L * M) ^ 2 + 1) * t₀ / ϱ ^ 2
    have hloc := A12.formOn_eq_cos_add_sin Y Finset.univ hθ hΨ
    have hlow := A1_CoreEnergy_holds.2.1 n Y _ (A12.smooth_cut hsin hΨ)
      (A12.antisymm_cut (fun π x => by rw [A12.angle_comp_perm]) ha)
    have hgrad := A12.mean_le_num hΨ (A12.continuous_gradSq Finset.univ hθ)
      (A12.gradSq_angle_le hL hM hϱ)
    rw [← ht] at hgrad
    have ht0 : 0 ≤ t₀ := ht ▸ A12.mean_num_nonneg Ψ ϱ z₀
    have hD : 1 / 2 * ((Real.pi / 2 * L * M) ^ 2 / ϱ ^ 2 * t₀)
        ≤ ((Real.pi / 2 * L * M) ^ 2 + 1) * t₀ / ϱ ^ 2 := by
      have h5 : 0 ≤ (Real.pi / 2 * L * M) ^ 2 / ϱ ^ 2 * t₀ := by positivity
      have h6 : 0 ≤ t₀ / ϱ ^ 2 := by positivity
      have h7 : ((Real.pi / 2 * L * M) ^ 2 + 1) * t₀ / ϱ ^ 2
          = (Real.pi / 2 * L * M) ^ 2 / ϱ ^ 2 * t₀ + t₀ / ϱ ^ 2 := by ring
      linarith
    have hEn : gsE n Y = gsE n Y * nSq (A12.cut (fun x => Real.cos (A12.angle ϱ z₀ x)) Ψ)
        + gsE n Y * nSq (A12.cut (fun x => Real.sin (A12.angle ϱ z₀ x)) Ψ) := by
      rw [← mul_add, ← hn, h1, mul_one]
    linarith

end D69N
