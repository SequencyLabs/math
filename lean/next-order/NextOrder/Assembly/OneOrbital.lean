module

public import NextOrder.Assembly.Localisation
public import NextOrder.Stub.K1

/-!
# The lower bound for one orbital (node A11)

`C : Cut d B` is a pair of cut-offs in momentum, `U = W + hV` with `0 < v₀ ≤ W ≤ B`,
`H = m(hD) - U(x)`, `κ` is a smoothing kernel, `F = fOf κ` the smoothed function `max(-ε,0)`, and
`N = h F(H/h)`.

* `Asm.exists_fOf_bounds`: `F(ε) ≤ M₀ + |ε|`, and `ε³ F(ε) ≤ M₃` for `ε > 0`;
* `Asm.form_fcal_le_add`: `F ≤ aθ² + c` on the spectrum gives `⟨y,F(A)y⟩ ≤ a‖θ(A)y‖² + c‖y‖²`;
* `Asm.exists_outer_bound`: `⟨y, N y⟩ ≤ D h⁴ ‖y‖²` for `y = (1-χ)(hD) f`;
* `Asm.exists_one_orbital`: for small `h` and **every** `f ∈ L²(ℝ^d)`
  `∫ U|f|² ≤ h² ∫ |∇f|² + (1+h³) ⟨χ(hD)f, N χ(hD)f⟩` in `[0,∞]`.

**Proof.**  `-⟨f,Hf⟩ ≤ ⟨f,Nf⟩`, because `F(ε) ≥ -ε`, and
`h²|∇f|² ≥ ⟨f,m(hD)f⟩ + c₀ ‖(1-χ)(hD)f‖²` by the choice of `m`.  Write
`f = χ(hD)f + (1-χ)(hD)f` in `⟨f,Nf⟩` and use the Cauchy–Schwarz inequality with the weight `h³`.
The part with `1-χ` costs `(1+h^{-3}) D h⁴ ‖(1-χ)(hD)f‖²`, which is at most `c₀ ‖(1-χ)(hD)f‖²` for
small `h`.  The bound with `D h⁴`: `h F(E/h) ≤ C Θ(E)² + C h⁴` for `E ≥ -u`, and
`‖Θ(H) (1-χ)(hD)f‖ ≤ ℓ h² ‖(1-χ)(hD)f‖` by A10, since `ψ_0 = 1` where `χ ≠ 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos fourierMul mulFn dirichlet form_nonneg)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ}

namespace Asm

/-! ## The function `F` -/

/-- `F(ε) ≤ M₀ + |ε|`, and `ε³ F(ε) ≤ M₃` for `ε > 0`. -/
theorem exists_fOf_bounds {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) : ∃ M₀ M₃ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₃ ∧
    (∀ ε, fOf κ ε ≤ M₀ + |ε|) ∧ ∀ ε, 0 < ε → ε ^ 3 * fOf κ ε ≤ M₃ := by
  have hB := hκ.band.id_mul
  have key : ∀ n : ℕ, ∀ ε, |ε| ^ n * kOf κ ε ≤ ∫ s, |s| ^ n * |s * κ s| := fun n ε => by
    refine le_trans ?_ (abs_pow_mul_integral_Ioi_le hB.cont hB.moments hκ.integral_id_mul n ε)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  refine ⟨∫ s, |s| ^ 0 * |s * κ s|, ∫ s, |s| ^ 3 * |s * κ s|, by positivity, by positivity,
    fun ε => ?_, fun ε hε => ?_⟩
  · have h1 := key 0 ε
    rw [pow_zero, one_mul] at h1
    have h2 := hκ.gOf_nonneg ε
    have h3 := hκ.gOf_le_one ε
    have h4 : -(ε * gOf κ ε) ≤ |ε| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg h2]
      exact mul_le_of_le_one_right (abs_nonneg _) h3
    rw [Op.fOf_eq hκ]
    linarith
  · have h1 := key 3 ε
    rw [abs_of_pos hε] at h1
    refine le_trans ?_ h1
    have h2 : 0 ≤ ε * gOf κ ε := mul_nonneg hε.le (hκ.gOf_nonneg ε)
    rw [Op.fOf_eq hκ]
    gcongr
    linarith

theorem fOf_nonneg {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) (ε : ℝ) : 0 ≤ fOf κ ε :=
  (le_max_right _ _).trans (Op.neg_part_le_fOf hκ ε)

/-- `h F(E/h) ≤ a Θ(E)² + c h⁴` for `E ≥ -u`, `0 < h ≤ 1`. -/
theorem exists_fOf_le_thetaCut {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) {u : ℝ} (hu : 0 ≤ u) :
    ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ε, -(u / h) ≤ ε →
      h * fOf κ ε ≤ a * (thetaCut (h * ε) * thetaCut (h * ε)) + c * h ^ 4 := by
  obtain ⟨M₀, M₃, hM₀, hM₃, h1, h2⟩ := exists_fOf_bounds hκ
  refine ⟨M₀ + u + 1 / 8, 512 * M₃, by positivity, by positivity, fun h hh hh1 ε hε => ?_⟩
  rcases le_total (h * ε) (1 / 8) with h3 | h3
  · have h4 : -u ≤ h * ε := by
      rw [← neg_div, div_le_iff₀ hh] at hε
      linarith
    have h5 : |h * ε| ≤ u + 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hh] at h5
    have h6 : h * fOf κ ε ≤ h * (M₀ + |ε|) := mul_le_mul_of_nonneg_left (h1 ε) hh.le
    have h7 : h * M₀ ≤ M₀ := mul_le_of_le_one_left hM₀ hh1
    have h8 : 0 ≤ 512 * M₃ * h ^ 4 := by positivity
    rw [thetaCut_eq_one h3]
    linarith
  · have h4 : 0 < ε := pos_of_mul_pos_right (by linarith : 0 < h * ε) hh.le
    have h5 : (1 / 8 : ℝ) ^ 3 ≤ (h * ε) ^ 3 := by gcongr
    have h6 := fOf_nonneg hκ ε
    have h7 : (1 / 8 : ℝ) ^ 3 * fOf κ ε ≤ h ^ 3 * M₃ := by
      calc _ ≤ (h * ε) ^ 3 * fOf κ ε := mul_le_mul_of_nonneg_right h5 h6
        _ = h ^ 3 * (ε ^ 3 * fOf κ ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h2 ε h4) (by positivity)
    have h8 : fOf κ ε ≤ 512 * M₃ * h ^ 3 := by linarith
    have h9 : h * fOf κ ε ≤ h * (512 * M₃ * h ^ 3) := mul_le_mul_of_nonneg_left h8 hh.le
    have h10 : 0 ≤ (M₀ + u + 1 / 8) * (thetaCut (h * ε) * thetaCut (h * ε)) :=
      mul_nonneg (by positivity) (mul_self_nonneg _)
    linarith

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `F ≤ aθ² + c` on the spectrum gives `⟨y,F(A)y⟩ ≤ a‖θ(A)y‖² + c‖y‖²`. -/
theorem form_fcal_le_add {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {F θ : ℝ → ℝ} (hF : Continuous F)
    (hθ : Continuous θ) {a c : ℝ} (h : ∀ e ∈ spectrum ℝ A, F e ≤ a * (θ e * θ e) + c) (y : E) :
    (⟪y, fcal F A y⟫_ℂ).re ≤ a * ‖fcal θ A y‖ ^ 2 + c * ‖y‖ ^ 2 := by
  have h1 : 0 ≤ fcal (fun e => a * (θ e * θ e) + c) A - fcal F A :=
    sub_nonneg.2 (fcal_mono_on hF (by fun_prop) h)
  have h2 := form_nonneg h1 y
  change 0 ≤ (⟪y, fcal (fun e => a * (θ e * θ e) + c) A y - fcal F A y⟫_ℂ).re at h2
  rw [fcal_add_apply (by fun_prop) continuous_const,
    fcal_const_mul_apply (f := fun e => θ e * θ e) (by fun_prop) a hA,
    fcal_mul_apply hθ hθ, fcal_const c hA, inner_sub_right, inner_add_right, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_fcal, sub_re, add_re, re_ofReal_mul] at h2
  change 0 ≤ a * (⟪fcal θ A y, fcal θ A y⟫_ℂ).re + (⟪y, (c : ℂ) • y⟫_ℂ).re - _ at h2
  rw [inner_smul_right, re_ofReal_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  norm_cast at h2
  change 0 ≤ a * ‖fcal θ A y‖ ^ 2 + c * ‖y‖ ^ 2 - _ at h2
  linarith

end Abstract

/-! ## The operators `χ(hD)` and `(1-χ)(hD)` -/

section Chi
variable {B : ℝ} (C : Cut d B)

theorem memLp_top_chi (h : ℝ) :
    MemLp (fun ζ : Pos d => (C.χ ((2 * Real.pi * h) • ζ) : ℂ)) ∞ volume :=
  Kinetic.memLp_top_ofReal (C.χ_smooth.continuous.comp (continuous_const_smul _)).measurable
    fun _ => C.abs_χ_le _

theorem abs_one_sub_chi_le (p : Pos d) : |1 - C.χ p| ≤ 1 :=
  abs_le.2 ⟨by linarith [(C.χ_mem p).2], by linarith [(C.χ_mem p).1]⟩

theorem memLp_top_one_sub_chi (h : ℝ) :
    MemLp (fun ζ : Pos d => ((1 - C.χ ((2 * Real.pi * h) • ζ) : ℝ) : ℂ)) ∞ volume :=
  Kinetic.memLp_top_ofReal
    (continuous_const.sub (C.χ_smooth.continuous.comp (continuous_const_smul _))).measurable
    fun _ => abs_one_sub_chi_le C _

/-- `χ(hD) + (1-χ)(hD) = 1`. -/
theorem opP_chi_add (h : ℝ) : opP h C.χ + (opP h fun p => 1 - C.χ p) = 1 := by
  rw [opP, opP]
  simp only [ofReal_sub, ofReal_one]
  rw [Kinetic.fourierMul_sub (memLp_top_const 1) (memLp_top_chi C h), Kinetic.fourierMul_one]
  abel

/-- `ψ_0(hD) (1-χ)(hD) = (1-χ)(hD)`. -/
theorem opP_psiCut_mul_one_sub_chi (h : ℝ) (j : ℕ) :
    opP h (psiCut C.K j) * (opP h fun p => 1 - C.χ p) = opP h fun p => 1 - C.χ p := by
  rw [opP, opP, ← Kinetic.fourierMul_mul (memLp_top_psiCut h C.K j) (memLp_top_one_sub_chi C h)]
  simp_rw [← ofReal_mul, mul_comm (psiCut _ _ _), one_sub_chi_mul_psiCut]

/-- `⟨f, m(hD)f⟩ + c₀ ‖(1-χ)(hD)f‖² ≤ h² ∫ |∇f|²`. -/
theorem form_m_add_le_dirichlet {h : ℝ} (hh : 0 < h) (f : L2 d)
    (hf : dirichlet (f : Pos d → ℂ) ≠ ⊤) :
    (⟪f, opP h C.m f⟫_ℂ).re + C.c₀ * ‖(opP h fun p => 1 - C.χ p) f‖ ^ 2 ≤
      h ^ 2 * (dirichlet (f : Pos d → ℂ)).toReal := by
  obtain ⟨h1, h2⟩ := Kinetic.inner_fourierMul_self (C.memLp_m h) f
  -- `‖(1-χ)(hD)f‖² = ∫ (1-χ)² |f^|²`
  have hsq : MemLp (fun ζ : Pos d => (((1 - C.χ ((2 * Real.pi * h) • ζ)) ^ 2 : ℝ) : ℂ)) ∞
      volume := by
    refine Kinetic.memLp_top_ofReal ((continuous_const.sub
      (C.χ_smooth.continuous.comp (continuous_const_smul _))).pow 2).measurable (C := 1) fun ζ => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_one_sub_chi_le C _)
  obtain ⟨h3, -⟩ := Kinetic.inner_fourierMul_self hsq f
  have h4 : ‖(opP h fun p => 1 - C.χ p) f‖ ^ 2 =
      ∫ ζ, (1 - C.χ ((2 * Real.pi * h) • ζ)) ^ 2 * ‖(𝓕 f : L2 d) ζ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, Kinetic.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Kinetic.fourier_fourierMul_ae (memLp_top_one_sub_chi C h) f] with ζ hζ
    beta_reduce
    rw [opP, hζ, norm_smul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  -- the kinetic energy
  have hm : AEStronglyMeasurable
      (fun ζ : Pos d => (2 * Real.pi * ‖ζ‖) ^ 2 * ‖(𝓕 f : L2 d) ζ‖ ^ 2) volume :=
    (by fun_prop : Continuous fun ζ : Pos d => (2 * Real.pi * ‖ζ‖) ^ 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have h5 : dirichlet (f : Pos d → ℂ) =
      ∫⁻ ζ, ENNReal.ofReal ((2 * Real.pi * ‖ζ‖) ^ 2 * ‖(𝓕 f : L2 d) ζ‖ ^ 2) := by
    rw [Kinetic.dirichlet_eq_fourier]
    refine lintegral_congr fun ζ => ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), Kinetic.ofReal_norm_sq]
  have h6 : Integrable fun ζ : Pos d => (2 * Real.pi * ‖ζ‖) ^ 2 * ‖(𝓕 f : L2 d) ζ‖ ^ 2 := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ζ => by positivity), ← h5]
    exact hf.lt_top
  have h7 : (dirichlet (f : Pos d → ℂ)).toReal =
      ∫ ζ, (2 * Real.pi * ‖ζ‖) ^ 2 * ‖(𝓕 f : L2 d) ζ‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ζ => by positivity) hm, h5]
  rw [show opP h C.m f = fourierMul (fun ζ => (C.m ((2 * Real.pi * h) • ζ) : ℂ)) f from rfl, h2,
    ofReal_re, h4, h7, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 (h3.const_mul _)]
  refine integral_mono (h1.add (h3.const_mul _)) (h6.const_mul _) fun ζ => ?_
  have h8 := C.absorb ((2 * Real.pi * h) • ζ)
  have h9 : ‖(2 * Real.pi * h) • ζ‖ ^ 2 = h ^ 2 * (2 * Real.pi * ‖ζ‖) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [h9] at h8
  have h10 := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖(𝓕 f : L2 d) ζ‖)
  beta_reduce
  linarith

end Chi

/-! ## The part of the orbital with large momentum -/

/-- `⟨y, h F(H/h) y⟩ ≤ D h⁴ ‖y‖²` for `y = (1-χ)(hD) f`. -/
theorem exists_outer_bound {W V : Pos d → ℝ} {v₀ B : ℝ} (hP : Pots W V v₀ B) (C : Cut d B)
    {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) : ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ f : L2 d,
      (⟪(opP h fun p => 1 - C.χ p) f, fcal (fun ε => h * fOf κ ε)
        (hamh h C.m fun x => W x + h * V x) ((opP h fun p => 1 - C.χ p) f)⟫_ℂ).re ≤
          D * h ^ 4 * ‖(opP h fun p => 1 - C.χ p) f‖ ^ 2 := by
  obtain ⟨h₁, hh₁, hh₁', hU⟩ := exists_potential_bounds hP
  obtain ⟨ℓ, h₂, hℓ, hh₂, hloc⟩ := localisation_of_pots hP C
  have hB : 0 ≤ B := hP.v₀_pos.le.trans ((hP.lower 0).trans (hP.upper 0))
  obtain ⟨a, c, ha, hc, hac⟩ := exists_fOf_le_thetaCut hκ (by linarith : 0 ≤ B + 1 / 2)
  refine ⟨a * ℓ ^ 2 + c, min h₁ h₂, by positivity, lt_min hh₁ hh₂, fun h hh hle f => ?_⟩
  have hle1 := hle.trans (min_le_left _ _)
  set U : Pos d → ℝ := fun x => W x + h * V x with hUdef
  set y := (opP h fun p => 1 - C.χ p) f with hy
  have hA := Op.isSelfAdjoint_hamh h C.m U
  have hθ : Continuous fun ε : ℝ => thetaCut (h * ε) :=
    continuous_thetaCut.comp (continuous_const.mul continuous_id)
  have h1 := form_fcal_le_add hA (continuous_const.mul hκ.continuous_fOf) hθ
    (F := fun ε => h * fOf κ ε) (a := a) (c := c * h ^ 4) (fun e he =>
      hac h hh (hle1.trans hh₁') e (le_of_mem_spectrum_hamh C (fun x => (hU h hh hle1 x).1)
        (fun x => (hU h hh hle1 x).2) hh e he)) y
  -- `Θ(H) y = Θ(H) ψ_0(hD) y`
  have h2 : opP h (psiCut C.K 0) y = y := by
    rw [hy]
    exact congrArg (fun S : L2 d →L[ℂ] L2 d => S f) (opP_psiCut_mul_one_sub_chi C h 0)
  have h3 : ‖fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U) y‖ ≤ ℓ * h ^ 2 * ‖y‖ := by
    have h4 : ‖fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U) * opP h (psiCut C.K 0)‖ ≤
        ℓ * h ^ 2 := by
      rw [← norm_star, star_mul, (isSelfAdjoint_fcal _ _).star_eq,
        (Op.isSelfAdjoint_opP _ _).star_eq]
      exact hloc h hh (hle.trans (min_le_right _ _)) 0 (by norm_num)
    have h5 := (fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U) *
      opP h (psiCut C.K 0)).le_of_opNorm_le h4 y
    change ‖fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U) (opP h (psiCut C.K 0) y)‖ ≤ _ at h5
    rwa [h2] at h5
  have h4 : ‖fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U) y‖ ^ 2 ≤
      (ℓ * h ^ 2 * ‖y‖) ^ 2 := by gcongr
  calc _ ≤ a * ‖fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U) y‖ ^ 2 +
        c * h ^ 4 * ‖y‖ ^ 2 := h1
    _ ≤ a * (ℓ * h ^ 2 * ‖y‖) ^ 2 + c * h ^ 4 * ‖y‖ ^ 2 := by gcongr
    _ = _ := by ring

/-! ## One orbital -/

/-- **A11.**  For small `h` and every `f ∈ L²(ℝ^d)`
`∫ U|f|² ≤ h² ∫ |∇f|² + (1+h³) ⟨χ(hD)f, N χ(hD)f⟩` in `[0,∞]`, `U = W + hV`, `N = h F(H/h)`. -/
theorem exists_one_orbital {W V : Pos d → ℝ} {v₀ B : ℝ} (hP : Pots W V v₀ B) (C : Cut d B)
    {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
    ∀ f : L2 d, ∫⁻ x, ENNReal.ofReal (W x + h * V x) * ‖f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (h ^ 2) * dirichlet (f : Pos d → ℂ) + ENNReal.ofReal (1 + h ^ 3) *
        ENNReal.ofReal (⟪opP h C.χ f, fcal (fun ε => h * fOf κ ε)
          (hamh h C.m fun x => W x + h * V x) (opP h C.χ f)⟫_ℂ).re := by
  obtain ⟨h₁, hh₁, hh₁', hU⟩ := exists_potential_bounds hP
  obtain ⟨D, h₂, hD, hh₂, hout⟩ := exists_outer_bound hP C hκ
  have hc₀ := C.c₀_pos
  refine ⟨min (min h₁ h₂) (C.c₀ / (2 * D + 1)), lt_min (lt_min hh₁ hh₂) (by positivity),
    fun h hh hle f => ?_⟩
  have hle1 := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle2 := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle3 := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  have hh1 := hle1.trans hh₁'
  set U : Pos d → ℝ := fun x => W x + h * V x with hUdef
  have hUc : Continuous U :=
    hP.W_smooth.continuous.add (continuous_const.mul hP.V_smooth.continuous)
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hU h hh hle1 x).1
  have hu : ∀ x, U x ≤ B + 1 / 2 := fun x => (hU h hh hle1 x).2
  by_cases hf : dirichlet (f : Pos d → ℂ) = ⊤
  · rw [hf, ENNReal.mul_top (by simpa using hh.ne'), top_add]
    exact le_top
  have hA := Op.isSelfAdjoint_hamh h C.m U
  have hF : Continuous fun ε => h * fOf κ ε := continuous_const.mul hκ.continuous_fOf
  have hN : 0 ≤ fcal (fun ε => h * fOf κ ε) (hamh h C.m U) :=
    fcal_nonneg (fun ε => mul_nonneg hh.le (fOf_nonneg hκ ε)) _
  -- `-⟨f,Hf⟩ ≤ ⟨f,Nf⟩`
  have hNH : ∀ f : L2 d, -(⟪f, (opP h C.m - opX U) f⟫_ℂ).re ≤
      (⟪f, fcal (fun ε => h * fOf κ ε) (hamh h C.m U) f⟫_ℂ).re := fun f => by
    have h1 := neg_form_le_fcal hA hκ.continuous_fOf
      (fun e => (le_max_left _ _).trans (Op.neg_part_le_fOf hκ e)) f
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    rw [fcal_const_mul_apply hκ.continuous_fOf h hA, inner_smul_right, re_ofReal_mul]
    refine le_trans (le_of_eq ?_) h2
    rw [show opP h C.m - opX U = ham h C.m U from rfl, ← ham_eq_smul_hamh hh]
    change -(⟪f, (h : ℂ) • hamh h C.m U f⟫_ℂ).re = _
    rw [inner_smul_right, re_ofReal_mul, mul_neg]
  have hsmall : (1 + (h ^ 3)⁻¹) * (D * h ^ 4) ≤ C.c₀ := by
    have h1 : (1 + (h ^ 3)⁻¹) * (D * h ^ 4) = D * h ^ 4 + D * h := by field_simp
    have h2 : h ^ 4 ≤ h := by
      calc h ^ 4 ≤ h ^ 1 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
        _ = h := pow_one h
    have h3 : D * h ^ 4 ≤ D * h := by gcongr
    rw [h1]
    linarith
  have key := orbital_ineq (M := opP h C.m) (U := opX U) hN hNH (opP_chi_add C h)
    (by positivity : 0 < h ^ 3) (hout h hh hle2) hsmall (form_m_add_le_dirichlet C hh f hf)
  -- back to `[0,∞]`
  obtain ⟨h1, h2⟩ := Kinetic.inner_mulFn_self (memLp_potential hUc hU0 hu) f
  have h3 : ∫⁻ x, ENNReal.ofReal (U x) * ‖f x‖ₑ ^ 2 = ENNReal.ofReal (⟪f, opX U f⟫_ℂ).re := by
    rw [show opX U f = mulFn (fun x => (U x : ℂ)) f from rfl, h2, ofReal_re,
      ofReal_integral_eq_lintegral_ofReal h1
        (.of_forall fun x => mul_nonneg (hU0 x) (sq_nonneg _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hU0 x), Kinetic.ofReal_norm_sq]
  have h4 := form_nonneg hN (opP h C.χ f)
  rw [show ∫⁻ x, ENNReal.ofReal (W x + h * V x) * ‖f x‖ₑ ^ 2 =
    ∫⁻ x, ENNReal.ofReal (U x) * ‖f x‖ₑ ^ 2 from rfl, h3, ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal key).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hf]

end Asm

end NextOrder
