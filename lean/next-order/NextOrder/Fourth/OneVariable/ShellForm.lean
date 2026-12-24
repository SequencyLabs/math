module

public import NextOrder.Fourth.OneVariable.ShellVectors

/-!
# The energy of one orbital, for transversal momenta in a set

`H = -h²∂_i² - V(x_i)` and `A = (H+c)⁻¹` on `L²(ℝ^{n+1})`, `Π_S` the projection onto the momenta
with `ζ' ∈ S`.  The kinetic energy of `u = Π_S u` is `h²‖∂_iu‖²` plus `∫ |2πhζ'|²|û|²`, and the
second part is known up to the oscillation of `|2πhζ'|²` on `S`.

* `lower_shell`: if `|2πhζ'|² ≥ t` on `S`, then
  `∫ V|u|² ≤ h²∫|∇u|² + ‖lowF(A)Au‖²`, `lowF² = max(-E-t,0)(E+c)²`, `a = (E+c)⁻¹`.
* `upper_shell`: if `|2πhζ'|² ≤ t+τ` on `S`, then for the trial functions `g = AΠ_S upF(A)w`
  `h²∫|∇g|² + ‖AΠ_S enF(A)w‖² ≤ ∫ V|g|² + τ‖g‖²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform NextOrder.Asm
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped InnerProductSpace ComplexConjugate Real ENNReal

namespace NextOrder.Fourth.OV

/-! ## Functions of a self-adjoint operator -/

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →L[ℂ] E}

/-- `‖f(A)w‖² = ⟨w, f(A)²w⟩`. -/
theorem norm_fcal_sq {f : ℝ → ℝ} (hf : Continuous f) (A : E →L[ℂ] E) (w : E) :
    ‖fcal f A w‖^2 = (⟪w, fcal (fun a => f a * f a) A w⟫_ℂ).re := by
  rw [fcal_mul_apply hf hf, ← ContinuousLinearMap.adjoint_inner_left, adjoint_fcal,
    inner_self_eq_norm_sq_to_K]
  norm_cast

theorem inner_fcal_fcal {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : E →L[ℂ] E)
    (w : E) : ⟪fcal f A w, fcal g A w⟫_ℂ = ⟪w, fcal (fun a => f a * g a) A w⟫_ℂ := by
  rw [fcal_mul_apply hf hg, ← ContinuousLinearMap.adjoint_inner_left (fcal f A), adjoint_fcal]

theorem form_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a ∈ spectrum ℝ A, f a ≤ g a) (w : E) :
    (⟪w, fcal f A w⟫_ℂ).re ≤ (⟪w, fcal g A w⟫_ℂ).re := by
  have h1 := Kinetic.form_nonneg (sub_nonneg.2 (fcal_mono_on hf hg h)) w
  rw [sub_apply, inner_sub_right, sub_re] at h1
  exact sub_nonneg.1 h1

theorem mul_fcal_apply (hA : IsSelfAdjoint A) {f : ℝ → ℝ} (hf : Continuous f) (w : E) :
    A (fcal f A w) = fcal (fun a => a * f a) A w := by
  rw [fcal_mul_apply (f := fun a => a) continuous_id hf, fcal_id hA]

/-- The inequality between functions of `A` in the lower bound. -/
theorem lower_form (hA : IsSelfAdjoint A) {k f : ℝ → ℝ} (hk : Continuous k) (hf : Continuous f)
    {b : ℝ} (h : ∀ a ∈ spectrum ℝ A, b - k a ≤ (f a * a) * (f a * a)) (u : E) :
    b * ‖u‖^2 - (⟪u, fcal k A u⟫_ℂ).re ≤ ‖fcal f A (A u)‖^2 := by
  have e1 : fcal f A (A u) = fcal (fun a => f a * a) A u := by
    rw [fcal_mul_apply hf (g := fun a => a) continuous_id, fcal_id hA]
  have cf : Continuous fun a => f a * a := hf.mul continuous_id
  rw [e1, norm_fcal_sq cf]
  refine le_trans (le_of_eq ?_)
    (form_mono (f := fun a => b - k a) (continuous_const.sub hk) (cf.mul cf) h u)
  rw [fcal_sub_apply continuous_const hk, fcal_const b hA, inner_sub_right, sub_re]
  congr 1
  change _ = (⟪u, (b:ℂ) • u⟫_ℂ).re
  rw [inner_smul_right, re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The identity between functions of `A` for the trial functions. -/
theorem upper_form (hA : IsSelfAdjoint A) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {b : ℝ} (h : ∀ a ∈ spectrum ℝ A, b * ((a * f a) * (a * f a)) - (a * f a) * f a =
      (a * g a) * (a * g a)) (w : E) :
    b * ‖A (fcal f A w)‖^2 - (⟪A (fcal f A w), fcal f A w⟫_ℂ).re = ‖A (fcal g A w)‖^2 := by
  have cf : Continuous fun a => a * f a := continuous_id.mul hf
  have cg : Continuous fun a => a * g a := continuous_id.mul hg
  rw [mul_fcal_apply hA hf, mul_fcal_apply hA hg, norm_fcal_sq cf, norm_fcal_sq cg,
    inner_fcal_fcal cf hf, ← fcal_congr_on h,
    fcal_sub_apply (f := fun a => b * ((a * f a) * (a * f a))) (g := fun a => (a * f a) * f a)
      (continuous_const.mul (cf.mul cf)) (cf.mul hf), inner_sub_right, sub_re,
    fcal_const_mul_apply (f := fun a => (a * f a) * (a * f a)) (cf.mul cf) b hA, inner_smul_right,
    re_ofReal_mul]

end Hilbert

/-! ## The functions of `a = (E+c)⁻¹` -/

/-- `E + c` as a function of `a = (E+c)⁻¹`, cut off at `E = 0`. -/
def ev (c a : ℝ) : ℝ := (max a c⁻¹)⁻¹

/-- `max(-E-t,0)^{1/2}(E+c)`. -/
def lowF (c t a : ℝ) : ℝ := √(max (c - t - ev c a) 0) * ev c a

/-- A continuous version of the indicator function of `(0,∞)`. -/
def stepF (η s : ℝ) : ℝ := min 1 (max 0 (s / η))

/-- `θ(E+t)^{1/2}(E+c)`, with a continuous version `θ` of the indicator function of `(-∞,0)`. -/
def upF (c η t a : ℝ) : ℝ := √(stepF η (c - t - ev c a)) * ev c a

/-- `(-(E+t)θ(E+t))^{1/2}(E+c)`. -/
def enF (c η t a : ℝ) : ℝ := √(stepF η (c - t - ev c a) * (c - t - ev c a)) * ev c a

section Functions
variable {c η t : ℝ}

theorem ev_pos (hc : 0 < c) (a : ℝ) : 0 < ev c a :=
  inv_pos.2 (lt_max_of_lt_right (inv_pos.2 hc))

theorem ev_le (hc : 0 < c) (a : ℝ) : ev c a ≤ c := by
  have := inv_anti₀ (inv_pos.2 hc) (le_max_right a c⁻¹)
  rwa [inv_inv] at this

theorem mul_ev_le_one (hc : 0 < c) (a : ℝ) : a * ev c a ≤ 1 := by
  rw [ev, ← div_eq_mul_inv, div_le_one (lt_max_of_lt_right (inv_pos.2 hc))]
  exact le_max_left _ _

/-- Below `c⁻¹` the function is constant, above it is the inverse. -/
theorem ev_cases (hc : 0 < c) (a : ℝ) : ev c a = c ∨ a * ev c a = 1 := by
  rcases le_total a c⁻¹ with h | h
  · left; rw [ev, max_eq_right h, inv_inv]
  · right
    rw [ev, max_eq_left h, mul_inv_cancel₀ ((inv_pos.2 hc).trans_le h).ne']

theorem continuous_ev (hc : 0 < c) : Continuous (ev c) :=
  (continuous_id.max continuous_const).inv₀ fun _ =>
    (lt_max_of_lt_right (inv_pos.2 hc)).ne'

theorem continuous_stepF (η : ℝ) : Continuous (stepF η) := by unfold stepF; fun_prop

theorem stepF_nonneg (η s : ℝ) : 0 ≤ stepF η s := le_min zero_le_one (le_max_left _ _)

theorem stepF_le_one (η s : ℝ) : stepF η s ≤ 1 := min_le_left _ _

theorem stepF_eq_zero (hη : 0 < η) {s : ℝ} (hs : s ≤ 0) : stepF η s = 0 := by
  rw [stepF, max_eq_left (div_nonpos_of_nonpos_of_nonneg hs hη.le), min_eq_right zero_le_one]

theorem stepF_eq_one (hη : 0 < η) {s : ℝ} (hs : η ≤ s) : stepF η s = 1 := by
  have : 1 ≤ s / η := (one_le_div hη).2 hs
  rw [stepF, max_eq_right (zero_le_one.trans this), min_eq_left this]

theorem stepF_mul_nonneg (hη : 0 < η) (s : ℝ) : 0 ≤ stepF η s * s := by
  rcases le_total s 0 with hs | hs
  · rw [stepF_eq_zero hη hs, zero_mul]
  · exact mul_nonneg (stepF_nonneg _ _) hs

theorem monotone_stepF (hη : 0 < η) : Monotone (stepF η) := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right h hη.le))

theorem continuous_lowF (hc : 0 < c) (t : ℝ) : Continuous (lowF c t) :=
  (((continuous_const.sub (continuous_ev hc)).max continuous_const).sqrt).mul (continuous_ev hc)

theorem continuous_upF (hc : 0 < c) (η t : ℝ) : Continuous (upF c η t) :=
  (((continuous_stepF η).comp (continuous_const.sub (continuous_ev hc))).sqrt).mul
    (continuous_ev hc)

theorem continuous_enF (hc : 0 < c) (η t : ℝ) : Continuous (enF c η t) :=
  ((((continuous_stepF η).comp (continuous_const.sub (continuous_ev hc))).mul
    (continuous_const.sub (continuous_ev hc))).sqrt).mul (continuous_ev hc)

theorem lowF_sq (c t a : ℝ) : lowF c t a * lowF c t a = max (c - t - ev c a) 0 * ev c a^2 := by
  rw [lowF, mul_mul_mul_comm, Real.mul_self_sqrt (le_max_right _ _), sq]

theorem upF_sq (c η t a : ℝ) :
    upF c η t a * upF c η t a = stepF η (c - t - ev c a) * ev c a^2 := by
  rw [upF, mul_mul_mul_comm, Real.mul_self_sqrt (stepF_nonneg _ _), sq]

theorem enF_sq (hη : 0 < η) (c t a : ℝ) : enF c η t a * enF c η t a =
    stepF η (c - t - ev c a) * (c - t - ev c a) * ev c a^2 := by
  rw [enF, mul_mul_mul_comm, Real.mul_self_sqrt (stepF_mul_nonneg hη _), sq]

theorem lowF_eq_zero {a : ℝ} (h : c - t ≤ ev c a) : lowF c t a = 0 := by
  rw [lowF, max_eq_right (by linarith), Real.sqrt_zero, zero_mul]

theorem lowF_ineq (hc : 0 < c) (ht : 0 ≤ t) (a : ℝ) :
    c - t - ev c a ≤ (lowF c t a * a) * (lowF c t a * a) := by
  rw [mul_mul_mul_comm, lowF_sq, mul_assoc]
  rcases ev_cases hc a with h | h
  · rw [h]
    exact le_trans (by linarith) (mul_nonneg (le_max_right _ _)
      (mul_nonneg (sq_nonneg _) (mul_self_nonneg a)))
  · have : ev c a^2 * (a * a) = 1 := by
      calc _ = (a * ev c a)^2 := by ring
        _ = 1 := by rw [h, one_pow]
    rw [this, mul_one]; exact le_max_left _ _

theorem mul_upF_mem (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) : |a * upF c η t a| ≤ 1 := by
  have h1 : √(stepF η (c - t - ev c a)) ≤ 1 := Real.sqrt_le_one.2 (stepF_le_one _ _)
  have h2 := mul_ev_le_one hc a
  have h3 := (ev_pos hc a).le
  rw [upF, abs_of_nonneg (mul_nonneg ha (mul_nonneg (Real.sqrt_nonneg _) h3))]
  calc a * (√(stepF η (c - t - ev c a)) * ev c a) =
        √(stepF η (c - t - ev c a)) * (a * ev c a) := by ring
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (mul_nonneg ha h3) zero_le_one
    _ = 1 := one_mul 1

theorem upF_enF (hc : 0 < c) (hη : 0 < η) (ht : 0 ≤ t) (a : ℝ) :
    (c - t) * ((a * upF c η t a) * (a * upF c η t a)) - (a * upF c η t a) * upF c η t a =
      (a * enF c η t a) * (a * enF c η t a) := by
  have e1 : (a * upF c η t a) * (a * upF c η t a) = a^2 * (upF c η t a * upF c η t a) := by ring
  have e2 : (a * enF c η t a) * (a * enF c η t a) = a^2 * (enF c η t a * enF c η t a) := by ring
  rw [e1, e2, mul_assoc a, upF_sq, enF_sq hη]
  rcases ev_cases hc a with h | h
  · rw [h, stepF_eq_zero hη (by linarith)]; ring
  · set s := stepF η (c - t - ev c a)
    linear_combination (a * s * ev c a^2) * h

end Functions

/-! ## The energy on the Fourier side -/

section Fourier
variable {n : ℕ} {h c : ℝ}

/-- `h²(2π|ζ|)² = (2πhζ_i)² + |2πhζ'|²`. -/
theorem kin_split (i : Fin (n+1)) (h : ℝ) (ζ : Pos (n+1)) :
    h^2 * (2 * π * ‖ζ‖)^2 = (2*π*h*ζ i)^2 + ‖(2*π*h) • (spl i ζ).2‖^2 := by
  have : (spl i ζ).1 = ζ i := rfl
  rw [mul_pow, norm_sq_spl i ζ, norm_smul, mul_pow ‖_‖, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, this]
  ring

/-- If `u = Sy`, `S = (-h²∂_i²+c)^{-1/2}`, then `‖y‖² = ∫ ((2πhζ_i)²+c)|û|²`. -/
theorem enorm_sq_of_SP (hc : 0 < c) (i : Fin (n+1)) {y u : L2 (n+1)} (hy : SP i h c y = u) :
    ‖y‖ₑ^2 = ∫⁻ ζ, ENNReal.ofReal ((2*π*h*ζ i)^2 + c) * ‖(𝓕 u : L2 (n+1)) ζ‖ₑ^2 := by
  have hm : MemLp (fun ζ : Pos (n+1) => (symS h c (ζ i) : ℂ)) ∞ (volume : Measure (Pos (n+1))) :=
    Kinetic.memLp_top_ofReal ((continuous_symS h hc).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable fun _ => abs_symS_le h hc _
  have h1 : ‖y‖ₑ = ‖(𝓕 y : L2 (n+1))‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [h1, Kinetic.lp_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [Kinetic.fourier_fourierMul_ae hm y] with ζ hζ
  have h2 : (𝓕 u : L2 (n+1)) ζ = (symS h c (ζ i) : ℂ) • (𝓕 y : L2 (n+1)) ζ := by rw [← hy]; exact hζ
  have h3 : 0 < (2*π*h*ζ i)^2 + c := by positivity
  have h4 : ((2*π*h*ζ i)^2 + c) * symS h c (ζ i)^2 = 1 := by
    rw [sq (symS _ _ _), symS_mul h hc, a0, mul_inv_cancel₀ h3.ne']
  rw [h2, ← Kinetic.ofReal_norm_sq, ← Kinetic.ofReal_norm_sq, ← ENNReal.ofReal_mul h3.le, norm_smul,
    norm_real, mul_pow ‖_‖, Real.norm_eq_abs, sq_abs, ← mul_assoc, h4, one_mul]

/-- `h² ∫|∇u|²` on the Fourier side. -/
theorem ofReal_mul_dirichlet' (h : ℝ) (i : Fin (n+1)) (u : L2 (n+1)) :
    ENNReal.ofReal (h^2) * dirichlet (u : Pos (n+1) → ℂ) =
      ∫⁻ ζ, ENNReal.ofReal ((2*π*h*ζ i)^2 + ‖(2*π*h) • (spl i ζ).2‖^2) *
        ‖(𝓕 u : L2 (n+1)) ζ‖ₑ^2 := by
  rw [Kinetic.dirichlet_eq_fourier, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ζ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg h), kin_split i]

variable {S : Set (Pos n)}

/-- `û` vanishes outside of `S` for `u = Π_Su`. -/
theorem fourier_PiP_ae (i : Fin (n+1)) (hS : MeasurableSet S) (u : L2 (n+1)) :
    ∀ᵐ ζ, (𝓕 (PiP i S u) : L2 (n+1)) ζ = 0 ∨ (spl i ζ).2 ∈ S := by
  filter_upwards [Kinetic.fourier_fourierMul_ae (memLp_top_indP i hS) u] with ζ hζ
  by_cases h : (spl i ζ).2 ∈ S
  · exact .inr h
  · left
    rw [PiP, hζ, ind, indicator_of_notMem h, ofReal_zero, zero_smul]

theorem mul_enorm_sq (b : ℝ) (u : L2 (n+1)) :
    ENNReal.ofReal b * ‖u‖ₑ^2 = ∫⁻ ζ, ENNReal.ofReal b * ‖(𝓕 u : L2 (n+1)) ζ‖ₑ^2 := by
  have h1 : ‖u‖ₑ = ‖(𝓕 u : L2 (n+1))‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [h1, Kinetic.lp_enorm_sq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- If `|2πhζ'|² ≥ t` on `S`, then `‖y‖² + t‖u‖² ≤ h²∫|∇u|² + c‖u‖²` for `u = Π_Su = Sy`. -/
theorem energy_ge (hc : 0 < c) (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t)
    (htS : ∀ ζ ∈ S, t ≤ ‖(2*π*h) • ζ‖^2) (hS : MeasurableSet S) {y u : L2 (n+1)}
    (hy : SP i h c y = u) (hu : PiP i S u = u) : ‖y‖ₑ^2 + ENNReal.ofReal t * ‖u‖ₑ^2 ≤
      ENNReal.ofReal (h^2) * dirichlet (u : Pos (n+1) → ℂ) + ENNReal.ofReal c * ‖u‖ₑ^2 := by
  have hm : AEMeasurable (fun ζ => ‖(𝓕 u : L2 (n+1)) ζ‖ₑ^2) volume :=
    Kinetic.aemeasurable_enorm_sq _
  rw [enorm_sq_of_SP hc i hy, ofReal_mul_dirichlet' h i, mul_enorm_sq, mul_enorm_sq,
    ← lintegral_add_right' _ (hm.const_mul _), ← lintegral_add_right' _ (hm.const_mul _)]
  refine lintegral_mono_ae ?_
  have h1 := fourier_PiP_ae i hS u
  rw [hu] at h1
  filter_upwards [h1] with ζ hζ
  rcases hζ with h0 | h0
  · simp [h0]
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) ht,
    ← ENNReal.ofReal_add (by positivity) hc.le]
  gcongr ENNReal.ofReal ?_ * _
  linarith [htS _ h0]

/-- If `|2πhζ'|² ≤ t` on `S`, then `h²∫|∇u|² + c‖u‖² ≤ ‖y‖² + t‖u‖²` for `u = Π_Su = Sy`. -/
theorem energy_le (hc : 0 < c) (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t)
    (htS : ∀ ζ ∈ S, ‖(2*π*h) • ζ‖^2 ≤ t) (hS : MeasurableSet S) {y u : L2 (n+1)}
    (hy : SP i h c y = u) (hu : PiP i S u = u) :
    ENNReal.ofReal (h^2) * dirichlet (u : Pos (n+1) → ℂ) + ENNReal.ofReal c * ‖u‖ₑ^2 ≤
      ‖y‖ₑ^2 + ENNReal.ofReal t * ‖u‖ₑ^2 := by
  have hm : AEMeasurable (fun ζ => ‖(𝓕 u : L2 (n+1)) ζ‖ₑ^2) volume :=
    Kinetic.aemeasurable_enorm_sq _
  rw [enorm_sq_of_SP hc i hy, ofReal_mul_dirichlet' h i, mul_enorm_sq, mul_enorm_sq,
    ← lintegral_add_right' _ (hm.const_mul _), ← lintegral_add_right' _ (hm.const_mul _)]
  refine lintegral_mono_ae ?_
  have h1 := fourier_PiP_ae i hS u
  rw [hu] at h1
  filter_upwards [h1] with ζ hζ
  rcases hζ with h0 | h0
  · simp [h0]
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) ht,
    ← ENNReal.ofReal_add (by positivity) hc.le]
  gcongr ENNReal.ofReal ?_ * _
  linarith [htS _ h0]

/-- Functions with finite kinetic energy are in the range of `(-h²∂_i²+c)^{-1/2}`. -/
theorem exists_SP_eq (hc : 0 < c) (i : Fin (n+1)) {u : L2 (n+1)}
    (hu : dirichlet (u : Pos (n+1) → ℂ) ≠ ⊤) : ∃ y, SP i h c y = u := by
  set v : L2 (n+1) := 𝓕 u with hv
  set m : Pos (n+1) → ℝ := fun ζ => √((2*π*h*ζ i)^2 + c) with hm
  have cm : Continuous m := by
    have : Continuous fun ζ : Pos (n+1) => ζ i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    rw [hm]; fun_prop
  have hs : AEStronglyMeasurable (fun ζ => (m ζ : ℂ) * v ζ) volume :=
    (continuous_ofReal.comp cm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  have h1 : MemLp (fun ζ => (m ζ : ℂ) * v ζ) 2 (volume : Measure (Pos (n+1))) := by
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hs).2 ?_
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    calc ∫⁻ ζ, ‖(m ζ : ℂ) * v ζ‖ₑ^2 ≤ ENNReal.ofReal (h^2) * dirichlet (u : Pos (n+1) → ℂ) +
          ENNReal.ofReal c * ‖u‖ₑ^2 := by
          rw [ofReal_mul_dirichlet' h i, mul_enorm_sq,
            ← lintegral_add_right' _ ((Kinetic.aemeasurable_enorm_sq v).const_mul _)]
          refine lintegral_mono fun ζ => ?_
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hc.le, eNorm_mul, mul_pow,
            ← Kinetic.ofReal_norm_sq (m ζ : ℂ), norm_real, Real.norm_eq_abs, sq_abs, hm,
            Real.sq_sqrt (by positivity)]
          gcongr
          linarith [sq_nonneg ‖(2*π*h) • (spl i ζ).2‖]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩
  refine ⟨𝓕⁻ h1.toLp, ?_⟩
  have hsym : MemLp (fun ζ : Pos (n+1) => (symS h c (ζ i) : ℂ)) ∞ (volume : Measure (Pos (n+1))) :=
    Kinetic.memLp_top_ofReal ((continuous_symS h hc).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable fun _ => abs_symS_le h hc _
  refine Kinetic.fourier_injective (Lp.ext ((Kinetic.fourier_fourierMul_ae hsym _).trans ?_))
  rw [fourier_fourierInv_eq]
  filter_upwards [h1.coeFn_toLp] with ζ hζ
  have h3 : (symS h c (ζ i) : ℂ) * (m ζ : ℂ) = 1 := by
    rw [← ofReal_mul, symS, hm, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', ofReal_one]
  rw [hζ, smul_eq_mul, ← mul_assoc, h3, one_mul]

end Fourier

/-! ## The potential energy -/

section Orbital
variable {n : ℕ} {h c v1 : ℝ} {V : ℝ → ℝ} {S : Set (Pos n)} (P : PotR V v1 c)
include P

/-- `⟨u, V(x_i)u⟩ = ∫ V|u|²`. -/
theorem ofReal_form_WP (i : Fin (n+1)) (u : L2 (n+1)) :
    ENNReal.ofReal (⟪u, WP i V u⟫_ℂ).re = ∫⁻ x, ENNReal.ofReal (V (x i)) * ‖u x‖ₑ^2 := by
  obtain ⟨i1, e1⟩ := Kinetic.inner_mulFn_self (P.memLp_coord i) u
  rw [WP, e1, ofReal_re, ofReal_integral_eq_lintegral_ofReal i1
    (.of_forall fun x => mul_nonneg (P.nonneg _) (sq_nonneg _))]
  exact lintegral_congr fun x => by
    rw [ENNReal.ofReal_mul (P.nonneg _), Kinetic.ofReal_norm_sq]

theorem form_WP_nonneg (i : Fin (n+1)) (u : L2 (n+1)) : 0 ≤ (⟪u, WP i V u⟫_ℂ).re := by
  rw [WP, (Kinetic.inner_mulFn_self (P.memLp_coord i) u).2, ofReal_re]
  exact integral_nonneg fun x => mul_nonneg (P.nonneg _) (sq_nonneg _)

/-- `A ≥ 0` and `‖A‖ ≤ (c-v₁)⁻¹`. -/
theorem AP_bounds (i : Fin (n+1)) (h : ℝ) (hv : v1 < c) :
    (∀ w, 0 ≤ (⟪w, AP i h c V w⟫_ℂ).re) ∧ ‖AP i h c V‖ ≤ (c - v1)⁻¹ := by
  have hc := P.c_pos
  refine resA_bounds (S := SP i h c) (Kinetic.isSelfAdjoint_fourierMul _) (norm_KP_le P i h) hv
    (fun y => ?_) fun y => ?_
  · have h1 : ‖SP i h c‖ ≤ (√c)⁻¹ := Kinetic.norm_fourierMul_le (by positivity)
      (.of_forall fun t => by rw [norm_real]; exact abs_symS_le h hc _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ h1 y) 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hc.le] at h2
    calc _ ≤ c * (c⁻¹ * ‖y‖^2) := by gcongr
      _ = _ := by field_simp
  · have h2 : ‖WP i V‖ ≤ v1 := Kinetic.norm_mulFn_le ((P.nonneg 0).trans (P.upper 0))
      (.of_forall fun t => by
        rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]; exact P.upper _)
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := ContinuousLinearMap.le_of_opNorm_le _ h2 y
    nlinarith [norm_nonneg y]

theorem spectrum_AP (i : Fin (n+1)) (h : ℝ) (hv : v1 < c) :
    ∀ a ∈ spectrum ℝ (AP i h c V), 0 ≤ a ∧ a ≤ (c - v1)⁻¹ := by
  obtain ⟨h1, h2⟩ := AP_bounds P i h hv
  exact fun a ha => ⟨le_of_mem_spectrum (isSelfAdjoint_AP i h c V)
    (fun f => by rw [zero_mul]; exact h1 f) a ha,
    (le_abs_self a).trans ((spectrum.norm_le_norm_of_mem ha).trans h2)⟩

theorem ev_ge (i : Fin (n+1)) (h : ℝ) (hv : v1 < c) :
    ∀ a ∈ spectrum ℝ (AP i h c V), c - v1 ≤ ev c a := fun a ha => by
  have h1 : 0 < c - v1 := by linarith
  have h2 : max a c⁻¹ ≤ (c - v1)⁻¹ := max_le (spectrum_AP P i h hv a ha).2
    (inv_anti₀ h1 (by linarith [(P.nonneg 0).trans (P.upper 0)]))
  have := inv_anti₀ (lt_max_of_lt_right (inv_pos.2 P.c_pos)) h2
  rwa [inv_inv] at this

/-- **The lower bound for one orbital** with transversal momenta in `S`. -/
theorem lower_shell (hh : 0 < h) (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t)
    (htS : ∀ ζ ∈ S, t ≤ ‖(2*π*h) • ζ‖^2) (hS : MeasurableSet S) {u : L2 (n+1)}
    (hu : PiP i S u = u) : ∫⁻ x, ENNReal.ofReal (V (x i)) * ‖u x‖ₑ^2 ≤
      ENNReal.ofReal (h^2) * dirichlet (u : Pos (n+1) → ℂ) +
        ‖fcal (lowF c t) (AP i h c V) (AP i h c V u)‖ₑ^2 := by
  have hc := P.c_pos
  by_cases hD : dirichlet (u : Pos (n+1) → ℂ) = ⊤
  · rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add]; exact le_top
  obtain ⟨y, hy⟩ := exists_SP_eq (h := h) hc i hD
  have h1 := energy_ge hc i ht htS hS hy hu
  have h2 := form_ge_fcal (S := SP i h c) (W := WP i V) (Kinetic.isSelfAdjoint_fourierMul _)
    (Kinetic.isSelfAdjoint_mulFn _) (norm_KP_le P i h) (inv_pos.2 hc) y
  rw [hy] at h2
  have h3 := lower_form (isSelfAdjoint_AP i h c V) (continuous_ev hc) (continuous_lowF hc t)
    (fun a _ => lowF_ineq hc ht a) u
  have h4 : (⟪y, (1 - SP i h c * WP i V * SP i h c) y⟫_ℂ).re =
      ‖y‖^2 - (⟪u, WP i V u⟫_ℂ).re := by
    change (⟪y, y - SP i h c (WP i V (SP i h c y))⟫_ℂ).re = _
    have hs (a b : L2 (n+1)) : ⟪a, SP i h c b⟫_ℂ = ⟪SP i h c a, b⟫_ℂ := by
      have h0 : IsSelfAdjoint (SP i h c) := Kinetic.isSelfAdjoint_fourierMul _
      conv_rhs => rw [← h0.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
    rw [inner_sub_right, sub_re, inner_self_eq_norm_sq_to_K, hs, hy]
    norm_cast
  rw [h4] at h2
  have h2' : (⟪u, fcal (ev c) (AP i h c V) u⟫_ℂ).re ≤ ‖y‖^2 - (⟪u, WP i V u⟫_ℂ).re := h2
  set D := (dirichlet (u : Pos (n+1) → ℂ)).toReal with hDr
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hD, ← hDr] at h1 ⊢
  rw [← Kinetic.ofReal_norm_sq, ← Kinetic.ofReal_norm_sq, ← ENNReal.ofReal_mul ht,
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (sq_nonneg h),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [← ofReal_form_WP P i u, ← Kinetic.ofReal_norm_sq, ← ENNReal.ofReal_mul (sq_nonneg h),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- **The upper bound for one trial function** with transversal momenta in `S`. -/
theorem upper_shell (hh : 0 < h) (i : Fin (n+1)) {t τ η : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hη : 0 < η) (htS : ∀ ζ ∈ S, ‖(2*π*h) • ζ‖^2 ≤ t + τ) (hS : MeasurableSet S)
    {w g : L2 (n+1)} (hg : g = (AP i h c V * PiP i S) (fcal (upF c η t) (AP i h c V) w)) :
    ENNReal.ofReal (h^2) * dirichlet (g : Pos (n+1) → ℂ) +
        ‖(AP i h c V * PiP i S) (fcal (enF c η t) (AP i h c V) w)‖ₑ^2 ≤
      (∫⁻ x, ENNReal.ofReal (V (x i)) * ‖g x‖ₑ^2) + ENNReal.ofReal τ * ‖g‖ₑ^2 := by
  have hc := P.c_pos
  set A := AP i h c V with hA
  have hAs : IsSelfAdjoint A := isSelfAdjoint_AP i h c V
  have hcom : Commute A (PiP i S) := commute_AP_PiP P i h hS
  have hc1 (f : ℝ → ℝ) (v : L2 (n+1)) :
      (A * PiP i S) (fcal f A v) = A (fcal f A (PiP i S v)) := by
    have := (fcal_commute hcom f).eq
    exact congrArg A (congrArg (fun L : L2 (n+1) →L[ℂ] L2 (n+1) => L v) this).symm
  set w' := PiP i S w with hw'
  set u₀ := fcal (upF c η t) A w' with hu₀
  have hg' : g = A u₀ := by rw [hg, hc1]
  have hgS : PiP i S g = g := by
    have e1 := congrArg (fun L : L2 (n+1) →L[ℂ] L2 (n+1) => L (fcal (upF c η t) A w))
      (show PiP i S * (A * PiP i S) = A * PiP i S by
        rw [← mul_assoc, ← hcom.eq, mul_assoc, PiP_mul_self i hS])
    rw [hg]; exact e1
  -- the energy
  set y := Ring.inverse (1 - SP i h c * WP i V * SP i h c) (SP i h c u₀) with hy
  obtain ⟨h1, h2⟩ := form_eq_energy (S := SP i h c) (W := WP i V)
    (Kinetic.isSelfAdjoint_fourierMul _) (norm_KP_le P i h) u₀
  rw [← hy] at h1 h2
  have h1' : SP i h c y = g := h1.trans hg'.symm
  have h4 : (⟪y, (1 - SP i h c * WP i V * SP i h c) y⟫_ℂ).re =
      ‖y‖^2 - (⟪g, WP i V g⟫_ℂ).re := by
    change (⟪y, y - SP i h c (WP i V (SP i h c y))⟫_ℂ).re = _
    have hs (a b : L2 (n+1)) : ⟪a, SP i h c b⟫_ℂ = ⟪SP i h c a, b⟫_ℂ := by
      have h0 : IsSelfAdjoint (SP i h c) := Kinetic.isSelfAdjoint_fourierMul _
      conv_rhs => rw [← h0.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
    rw [inner_sub_right, sub_re, inner_self_eq_norm_sq_to_K, hs, h1']
    norm_cast
  have h5 : ‖y‖^2 - (⟪g, WP i V g⟫_ℂ).re = (⟪A u₀, u₀⟫_ℂ).re := by rw [← h4, h2]; rfl
  have h6 := upper_form hAs (continuous_upF hc η t) (continuous_enF hc η t)
    (fun a _ => upF_enF hc hη ht a) w'
  rw [← hu₀, ← hg'] at h6
  rw [← hg'] at h5
  have h7 := energy_le hc i (add_nonneg ht hτ) htS hS h1' hgS
  have hW := form_WP_nonneg P i g
  have hD : dirichlet (g : Pos (n+1) → ℂ) ≠ ⊤ := fun hD => by
    rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add] at h7
    exact (ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩).ne
      (top_le_iff.1 h7)
  set D := (dirichlet (g : Pos (n+1) → ℂ)).toReal with hDr
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hD, ← hDr] at h7 ⊢
  have htτ : 0 ≤ t + τ := add_nonneg ht hτ
  rw [← Kinetic.ofReal_norm_sq, ← Kinetic.ofReal_norm_sq, ← ENNReal.ofReal_mul htτ,
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (sq_nonneg h),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
  rw [hc1, ← ofReal_form_WP P i g, ← Kinetic.ofReal_norm_sq, ← Kinetic.ofReal_norm_sq,
    ← ENNReal.ofReal_mul (sq_nonneg h), ← ENNReal.ofReal_mul hτ,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add hW (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end Orbital

end NextOrder.Fourth.OV
