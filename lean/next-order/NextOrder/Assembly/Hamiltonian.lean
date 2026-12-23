module

public import NextOrder.Assembly.Cell

/-!
# The Hamiltonian and the densities `⟨e_x, f(H/h) e_x⟩` (node A03 of ASSEMBLY)

`C : Cut d B` is a pair of cut-offs in momentum, `H = m(hD) - U(x)`, `e_x = χ(hD)δ_x`, and
`dens h m U χ f x = ⟨e_x, f(H/h) e_x⟩`.

* `Asm.le_of_mem_spectrum_hamh`: if `0 ≤ U ≤ u`, then the spectrum of `H/h` is in `[-u/h, ∞)`.
* `Asm.norm_pt_sq`, `Asm.norm_pt_χS_sq`: `(2πh)^d ‖f(hD)δ_x‖² = ∫ |f|²`.
* `Asm.continuous_dens`, `Asm.dens_periodic`; `Asm.dens_add`, `Asm.dens_sub`, `Asm.dens_const_mul`;
  `Asm.dens_congr`, `Asm.dens_nonneg`, `Asm.dens_mono`: the function `x ↦ dens h m U χ f x` is
  continuous, periodic, linear and monotone in `f`, and only the values of `f` on `[-u/h, ∞)` count.
* `Asm.abs_dens_le`: `(2πh)^d |dens h m U χ f x| ≤ sup_{[-u/h,∞)} |f| ∫ χ²`, for every `x`.
* `Asm.dens_eq_norm_sq`, `Asm.ofReal_dens`: for `f ≥ 0` the density is `‖(√f)(H/h) e_x‖²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos form_nonneg)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Asm

/-! ## The symbols -/

section Symbol
variable {B : ℝ}

theorem _root_.NextOrder.Cut.m_nonneg (C : Cut d B) (p : Pos d) : 0 ≤ C.m p := by
  rcases le_total ‖p‖ C.K with h | h
  · rw [C.m_eq p h]; positivity
  · exact (sq_nonneg _).trans (C.m_ge p h)

theorem _root_.NextOrder.Cut.exists_m_le (C : Cut d B) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |C.m p| ≤ M := by
  obtain ⟨M, hM⟩ := C.m_bounded 0
  have h : ∀ p, |C.m p| ≤ M := fun p => by simpa using hM p
  exact ⟨M, (abs_nonneg _).trans (h 0), h⟩

/-- The symbol of `m(hD)` in Mathlib's variable is in `L^∞`. -/
theorem _root_.NextOrder.Cut.memLp_m (C : Cut d B) (h : ℝ) :
    MemLp (fun ζ => (C.m ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d)) := by
  obtain ⟨M, -, hM⟩ := C.exists_m_le
  exact Kinetic.memLp_top_ofReal
    (C.m_smooth.continuous.comp (continuous_const_smul _)).measurable fun ζ => hM _

theorem _root_.NextOrder.Cut.abs_χ_le (C : Cut d B) (p : Pos d) : |C.χ p| ≤ 1 :=
  abs_le.2 ⟨by linarith [(C.χ_mem p).1], (C.χ_mem p).2⟩

/-- `‖χ(hD)‖ ≤ 1`. -/
theorem norm_opP_χ_le (C : Cut d B) (h : ℝ) : ‖opP h C.χ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    Op.norm_opP_le zero_le_one C.abs_χ_le h u

/-- Continuous potentials with `0 ≤ U ≤ u` are in `L^∞`. -/
theorem memLp_potential {U : Pos d → ℝ} {u : ℝ} (hU : Continuous U) (hU0 : ∀ x, 0 ≤ U x)
    (hu : ∀ x, U x ≤ u) : MemLp (fun x => (U x : ℂ)) ∞ (volume : Measure (Pos d)) :=
  Kinetic.memLp_top_ofReal hU.measurable fun x => by rw [abs_of_nonneg (hU0 x)]; exact hu x

end Symbol

/-! ## The spectrum of the Hamiltonian -/

section Spectrum
variable {B : ℝ} (C : Cut d B) {U : Pos d → ℝ} {h u : ℝ}

theorem form_opP_m_nonneg (h : ℝ) (f : L2 d) : 0 ≤ (⟪f, opP h C.m f⟫_ℂ).re := by
  rw [opP, (Kinetic.inner_fourierMul_self (C.memLp_m h) f).2, ofReal_re]
  exact integral_nonneg fun ζ => mul_nonneg (C.m_nonneg _) (sq_nonneg _)

theorem form_opX_le (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (f : L2 d) :
    (⟪f, opX U f⟫_ℂ).re ≤ u * ‖f‖ ^ 2 := by
  have h1 := Op.norm_opX_le ((hU0 0).trans (hu 0))
    (fun x => by rw [abs_of_nonneg (hU0 x)]; exact hu x) f
  calc (⟪f, opX U f⟫_ℂ).re ≤ ‖f‖ * ‖opX U f‖ := (re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖f‖ * (u * ‖f‖) := by gcongr
    _ = _ := by ring

/-- `⟨f, Hf⟩ ≥ -u‖f‖²`, if `0 ≤ U ≤ u`. -/
theorem form_ham_ge (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (h : ℝ) (f : L2 d) :
    -u * ‖f‖ ^ 2 ≤ (⟪f, ham h C.m U f⟫_ℂ).re := by
  have h1 := form_opP_m_nonneg C h f
  have h2 := form_opX_le hU0 hu f
  change _ ≤ (⟪f, opP h C.m f - opX U f⟫_ℂ).re
  rw [inner_sub_right, sub_re]
  linarith

/-- The spectrum of `H/h` is in `[-u/h, ∞)`, if `0 ≤ U ≤ u`. -/
theorem le_of_mem_spectrum_hamh (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (hh : 0 < h) :
    ∀ e ∈ spectrum ℝ (hamh h C.m U), -(u / h) ≤ e := by
  refine le_of_mem_spectrum (Op.isSelfAdjoint_hamh h C.m U) fun f => ?_
  have h1 := form_ham_ge C hU0 hu h f
  change _ ≤ (⟪f, ((h⁻¹ : ℝ) : ℂ) • ham h C.m U f⟫_ℂ).re
  rw [inner_smul_right, re_ofReal_mul]
  calc -(u / h) * ‖f‖ ^ 2 = h⁻¹ * (-u * ‖f‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

end Spectrum

/-! ## The norm of the point vectors -/

/-- `(2πh)^d ‖f(hD)δ_x‖² = ∫ |f(p)|² dp`, for every `x`. -/
theorem norm_pt_sq {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    (2 * Real.pi * h) ^ d * ‖pt h x f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  have h1 : ‖pt h x f‖ ^ 2 = ∫ ζ, ‖f ((2 * Real.pi * h) • ζ)‖ ^ 2 := by
    rw [pt, LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq, Kinetic.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Kinetic.fourier_checkLp_ae (ptS h f)] with ζ hζ
    rw [hζ, ptS_coe hh.ne']
  have hc : 0 < 2 * Real.pi * h := by positivity
  rw [h1, Measure.integral_comp_smul volume (fun p => ‖f p‖ ^ 2), finrank_euclideanSpace,
    Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

theorem norm_pt_χS_sq {B : ℝ} (C : Cut d B) {h : ℝ} (hh : 0 < h) (x : Pos d) :
    (2 * Real.pi * h) ^ d * ‖pt h x C.χS‖ ^ 2 = ∫ p, C.χ p ^ 2 := by
  rw [norm_pt_sq hh]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [C.χS_apply, norm_real, Real.norm_eq_abs, sq_abs]

/-! ## The function `dens` -/

section DensGeneral
variable {m U : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {h : ℝ}

/-- The density is continuous, for every function `f`. -/
theorem continuous_dens_aux (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (f : ℝ → ℝ) :
    Continuous (dens h m U χ f) :=
  continuous_re.comp ((continuous_pt h χ).inner ((ContinuousLinearMap.continuous _).comp
    (continuous_pt h χ)))

theorem dens_add {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (x : Pos d) :
    dens h m U χ (fun ε => f₁ ε + f₂ ε) x = dens h m U χ f₁ x + dens h m U χ f₂ x := by
  rw [dens, fcal_add_apply h₁ h₂ (hamh h m U), inner_add_right, add_re]
  rfl

theorem dens_const_mul {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) (x : Pos d) :
    dens h m U χ (fun ε => c * f ε) x = c * dens h m U χ f x := by
  rw [dens, fcal_const_mul_apply hf c (Op.isSelfAdjoint_hamh h m U), inner_smul_right,
    re_ofReal_mul]
  rfl

/-- The density of `g(H/h)²` is `‖g(H/h) e_x‖²`. -/
theorem dens_eq_norm_sq {f g : ℝ → ℝ} (hg : Continuous g) (hfg : ∀ ε, f ε = g ε * g ε)
    (x : Pos d) : dens h m U χ f x = ‖fcal g (hamh h m U) (pt h x χ)‖ ^ 2 := by
  have h1 : f = fun ε => g ε * g ε := funext hfg
  rw [dens, h1, fcal_mul_apply hg hg (hamh h m U), ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_fcal, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- For `f ≥ 0` the density is `‖(√f)(H/h) e_x‖²`. -/
theorem ofReal_dens {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ ε, 0 ≤ f ε) (x : Pos d) :
    ENNReal.ofReal (dens h m U χ f x) =
      ‖fcal (fun ε => √(f ε)) (hamh h m U) (pt h x χ)‖ₑ ^ 2 := by
  rw [dens_eq_norm_sq (g := fun ε => √(f ε)) hf.sqrt fun ε => (Real.mul_self_sqrt (h0 ε)).symm,
    Kinetic.ofReal_norm_sq]

end DensGeneral

section Dens
variable {B : ℝ} (C : Cut d B) {U : Pos d → ℝ} {h u : ℝ}

theorem dens_periodic {A : Type} [AddCommGroup A] {v : A →+ Pos d}
    (hU : MemLp (fun x => (U x : ℂ)) ∞ (volume : Measure (Pos d))) (hp : ∀ a x, U (x + v a) = U x)
    (_hh : 0 < h) (f : ℝ → ℝ) (a : A) (x : Pos d) :
    dens h C.m U C.χS f (x + v a) = dens h C.m U C.χS f x := by
  rw [dens, pt_covariant, ((latComm_hamh hU hp h C.m).fcal f) a, LinearIsometryEquiv.inner_map_map]
  rfl

theorem continuous_dens (_hh : 0 < h) (f : ℝ → ℝ) : Continuous (dens h C.m U C.χS f) :=
  continuous_dens_aux h C.m U C.χS f

theorem dens_sub (_hh : 0 < h) {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (x : Pos d) : dens h C.m U C.χS (fun ε => f₁ ε - f₂ ε) x =
      dens h C.m U C.χS f₁ x - dens h C.m U C.χS f₂ x := by
  rw [dens, fcal_sub_apply h₁ h₂ (hamh h C.m U), inner_sub_right, sub_re]
  rfl

/-- Only the values of `f` on `[-u/h, ∞)` count. -/
theorem dens_congr (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (hh : 0 < h) {f₁ f₂ : ℝ → ℝ}
    (hf : ∀ ε, -(u / h) ≤ ε → f₁ ε = f₂ ε) (x : Pos d) :
    dens h C.m U C.χS f₁ x = dens h C.m U C.χS f₂ x := by
  rw [dens, dens, fcal_congr_on fun e he => hf e (le_of_mem_spectrum_hamh C hU0 hu hh e he)]

theorem dens_nonneg (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ∀ ε, -(u / h) ≤ ε → 0 ≤ f ε) (x : Pos d) : 0 ≤ dens h C.m U C.χS f x :=
  form_nonneg (fcal_nonneg_on fun e he => hf e (le_of_mem_spectrum_hamh C hU0 hu hh e he)) _

/-- The density is monotone in `f`; only the values on `[-u/h, ∞)` count. -/
theorem dens_mono (_hU : Continuous U) (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (hh : 0 < h)
    {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hf : ∀ ε, -(u / h) ≤ ε → f₁ ε ≤ f₂ ε)
    (x : Pos d) : dens h C.m U C.χS f₁ x ≤ dens h C.m U C.χS f₂ x := by
  have h1 := dens_nonneg C hU0 hu hh (f := fun ε => f₂ ε - f₁ ε)
    (fun ε hε => sub_nonneg.2 (hf ε hε)) x
  rw [dens_sub C hh h₂ h₁] at h1
  linarith

/-- The uniform bound, for every `x`. -/
theorem abs_dens_le (_hU : Continuous U) (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (hh : 0 < h)
    {f : ℝ → ℝ} (_hf : Continuous f) {c : ℝ} (hc : ∀ ε, -(u / h) ≤ ε → |f ε| ≤ c) (x : Pos d) :
    (2 * Real.pi * h) ^ d * |dens h C.m U C.χS f x| ≤ c * ∫ p, C.χ p ^ 2 := by
  have h0 : 0 ≤ u / h := div_nonneg ((hU0 0).trans (hu 0)) hh.le
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 (by linarith))
  have h1 : ‖fcal f (hamh h C.m U)‖ ≤ c :=
    norm_fcal_le_on hc0 fun e he => hc e (le_of_mem_spectrum_hamh C hU0 hu hh e he)
  have h2 : |dens h C.m U C.χS f x| ≤ c * ‖pt h x C.χS‖ ^ 2 := by
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ ‖pt h x C.χS‖ * (c * ‖pt h x C.χS‖) := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ h1 _
      _ = _ := by ring
  calc _ ≤ (2 * Real.pi * h) ^ d * (c * ‖pt h x C.χS‖ ^ 2) := by gcongr
    _ = c * ((2 * Real.pi * h) ^ d * ‖pt h x C.χS‖ ^ 2) := by ring
    _ = _ := by rw [norm_pt_χS_sq C hh]

end Dens

end Asm

end NextOrder
