module

public import NextOrder.Assembly.Derivative
public import NextOrder.Stub.A2
public import NextOrder.Stub.A3
public import NextOrder.Stub.C1
public import NextOrder.Stub.K1
public import NextOrder.Locality.Nodes

/-!
# The trial family at fixed `V`, `η`, `h` (node A14 of ASSEMBLY)

`H = m(hD) - U(x)`, `U = W + hV`, `g_η = gOf (kscale κ η)`, and `b ≥ U`.  The trial family is

`g_m = χ(hD) G 1_Q b_m`,  `G = √g_η(H/h) Θ₁(H)`,

where `(b_m)` is an orthonormal basis of `L²(ℝ^d)` and `Q` is the cell.  Its density is
`r(x) = ‖G e_x‖² = dens (g_η Θ₁(h·)²) x`.

* `Asm.Trial.exists_pow_mul_gOf_le`, `Asm.Trial.abs_gOf_sub_le`: the cut-off `Θ₁` changes `g_η` by
  `O(h³)`;
* `Asm.Trial.ofReal_mul_dirichlet`: `h² ∫ |∇χ(hD)v|²` as a quadratic form in `v`;
* `Asm.Trial.orbital_upper`: the kinetic energy of one orbital;
* `Asm.Trial.exists_family`: the sum over the family;
* `Asm.upper_fixed`: the node.

**The energy of one orbital.**  Let `v = Gu` and `z = (H+b)^{1/2} v`.  Both are in the range of
`Θ(H)`, so `‖ψ_j(hD)v‖ ≤ δ‖v‖`, `‖ψ_j(hD)z‖ ≤ δ‖z‖`, `j = 0, 1`, with `δ = O(h²)`
(`Asm.localisation`), and `‖z‖² ≤ (b+1)‖v‖²`.  Write `χ`, `ψ_j` for `χ(hD)`, `ψ_j(hD)`.

* (a) `h² ∫ |∇χv|² ≤ ⟨v, m(hD)v⟩ + A₀ ‖ψ_0v‖²`, since `|p|²χ² ≤ m + A₀ψ_0²`, `A₀ = sup |p|²χ²`;
* (b) `⟨v, m(hD)v⟩ = ‖z‖² - b‖v‖² + ⟨v,Uv⟩`;
* (c) `‖z‖² ≤ ‖χz‖² + ‖ψ_0z‖²`, since `1 - χ² ≤ ψ_0²`;
* (d) `‖χv‖² ≤ ‖v‖²`;
* (e) with `y = (1-χ)v = ψ_0y`: `⟨v,Uv⟩ = ⟨χv,Uχv⟩ + 2Re⟨y,Uχv⟩ + ⟨y,Uy⟩`, and in the second term
  `χv = ψ_1χv + (1-ψ_1)χv`, where `‖ψ_1χv‖ ≤ δ‖v‖` and `‖ψ_0U(1-ψ_1)‖ ≤ δ`;
* (f) `‖v‖ ≤ 2‖χv‖`.

Together `h² ∫ |∇χv|² + b‖χv‖² ≤ ‖χz‖² + ⟨χv,Uχv⟩ + O(δ²)‖χv‖²`.  All terms are nonnegative, so the
sum over the family is taken in `[0,∞]`.  With the trace per cell (`Asm.tsum_frame_eq`,
`Asm.tsum_potential`) the terms with `b` cancel.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos fourierMul mulFn IsBessel dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder

variable {d : ℕ}

namespace Asm

namespace Trial

/-! ## The profile `g_η` far from the energy `0` -/

/-- `ε^n g(ε)` is bounded for `ε ≥ 0`. -/
theorem exists_pow_mul_gOf_le {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε, 0 ≤ ε → ε ^ n * gOf κ ε ≤ M := by
  refine ⟨∫ s, |s| ^ n * |κ s|, integral_nonneg fun s => by positivity, fun ε hε => ?_⟩
  have hi := hκ.band.moments n
  rw [gOf, ← integral_const_mul]
  refine (setIntegral_mono_on (hκ.band.integrable.integrableOn.const_mul _) hi.integrableOn
    measurableSet_Ioi fun s hs => ?_).trans
      (setIntegral_le_integral hi (.of_forall fun s => by positivity))
  have h1 : ε ≤ |s| := (mem_Ioi.1 hs).le.trans (le_abs_self s)
  rw [abs_of_nonneg (hκ.nonneg s)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε h1 n) (hκ.nonneg s)

/-- The cut-off `Θ₁(hε)²` changes `g(ε)` by `O(h³)` and `ε g(ε)` by `O(h²)`. -/
theorem abs_gOf_sub_le {κ : ℝ → ℝ} {T : ℝ} (hκ : IsKernel κ T) {M : ℝ}
    (hM : ∀ ε, 0 ≤ ε → ε ^ 3 * gOf κ ε ≤ M) {h : ℝ} (hh : 0 < h) (hM0 : 0 ≤ M) (ε : ℝ) :
    |gOf κ ε * thetaCut₁ (h * ε) ^ 2 - gOf κ ε| ≤ 4096 * M * h ^ 3 ∧
      |ε * (gOf κ ε * thetaCut₁ (h * ε) ^ 2) - ε * gOf κ ε| ≤ 256 * M * h ^ 2 := by
  have hg := hκ.gOf_nonneg ε
  obtain ⟨ht0, ht1⟩ := thetaCut₁_mem (h * ε)
  rcases le_or_gt (h * ε) (1 / 16) with hε | hε
  · rw [thetaCut₁_eq_one hε, one_pow, mul_one, sub_self, sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩
  · have hε0 : 0 < ε := by
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hc)
      linarith
    have h1 := hM ε hε0.le
    have h2 : (1 : ℝ) ≤ 16 * (h * ε) := by linarith
    have h3 : thetaCut₁ (h * ε) ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    have h4 := sq_nonneg (thetaCut₁ (h * ε))
    have h5 : |gOf κ ε * thetaCut₁ (h * ε) ^ 2 - gOf κ ε| ≤ gOf κ ε := by
      rw [abs_le]
      constructor <;> nlinarith
    constructor
    · calc _ ≤ gOf κ ε := h5
        _ ≤ gOf κ ε * (16 * (h * ε)) ^ 3 := le_mul_of_one_le_right hg (one_le_pow₀ h2)
        _ = 4096 * h ^ 3 * (ε ^ 3 * gOf κ ε) := by ring
        _ ≤ 4096 * h ^ 3 * M := by gcongr
        _ = _ := by ring
    · rw [← mul_sub, abs_mul, abs_of_pos hε0]
      calc _ ≤ ε * gOf κ ε := by gcongr
        _ ≤ ε * gOf κ ε * (16 * (h * ε)) ^ 2 := le_mul_of_one_le_right (by positivity)
            (one_le_pow₀ h2)
        _ = 256 * h ^ 2 * (ε ^ 3 * gOf κ ε) := by ring
        _ ≤ 256 * h ^ 2 * M := by gcongr
        _ = _ := by ring

/-! ## Functions of the Hamiltonian -/

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- If `Θ(hε) q(ε) = q(ε)`, then `Θ(hA) q(A) = q(A)`. -/
theorem thetaCut_fcal {q : ℝ → ℝ} (hq : Continuous q) {h : ℝ}
    (hθ : ∀ ε, thetaCut (h * ε) * q ε = q ε) (A : E →L[ℂ] E) (w : E) :
    fcal (fun ε => thetaCut (h * ε)) A (fcal q A w) = fcal q A w := by
  have hc : Continuous fun ε : ℝ => thetaCut (h * ε) :=
    continuous_thetaCut.comp (continuous_const.mul continuous_id)
  rw [← fcal_mul_apply hc hq]
  simp only [hθ]

/-- `‖√(hA+b) v‖² = h ⟨v,Av⟩ + b ‖v‖²`, if `hA + b ≥ 0`. -/
theorem norm_sqrt_shift_sq {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {h b : ℝ}
    (hs : ∀ e ∈ spectrum ℝ A, 0 ≤ h * e + b) (v : E) :
    ‖fcal (fun ε => √(max (h * ε + b) 0)) A v‖ ^ 2 =
      h * (⟪v, A v⟫_ℂ).re + b * ‖v‖ ^ 2 := by
  have hc : Continuous fun ε : ℝ => √(max (h * ε + b) 0) := by fun_prop
  have h1 : fcal (fun ε => √(max (h * ε + b) 0) * √(max (h * ε + b) 0)) A =
      fcal (fun ε => h * ε + b) A := fcal_congr_on fun e he => by
    rw [Real.mul_self_sqrt (le_max_right _ _), max_eq_left (hs e he)]
  have h2 : ⟪v, fcal (fun ε => √(max (h * ε + b) 0) * √(max (h * ε + b) 0)) A v⟫_ℂ =
      ((‖fcal (fun ε => √(max (h * ε + b) 0)) A v‖ ^ 2 : ℝ) : ℂ) := by
    rw [fcal_mul_apply hc hc, ← ContinuousLinearMap.adjoint_inner_left, adjoint_fcal,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 : ⟪v, fcal (fun ε => h * ε + b) A v⟫_ℂ =
      (h : ℂ) * ⟪v, A v⟫_ℂ + ((b * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [fcal_add_apply (f := fun ε => h * ε) (g := fun _ => b) (by fun_prop) continuous_const,
      fcal_const_mul_apply (f := fun ε => ε) continuous_id h hA, fcal_id hA, fcal_const b hA,
      inner_add_right, inner_smul_right]
    congr 1
    change ⟪v, (b : ℂ) • v⟫_ℂ = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1, h3] at h2
  have h4 := congrArg re h2
  rw [add_re, re_ofReal_mul, ofReal_re, ofReal_re] at h4
  exact h4.symm

/-- On the range of `Θ(hA)` the operator `√(hA+b)` is bounded. -/
theorem norm_sqrt_shift_sq_le {A : E →L[ℂ] E} {h b : ℝ} (hb : 0 ≤ b) {v : E}
    (hv : fcal (fun ε => thetaCut (h * ε)) A v = v) :
    ‖fcal (fun ε => √(max (h * ε + b) 0)) A v‖ ^ 2 ≤ (b + 1) * ‖v‖ ^ 2 := by
  have hc : Continuous fun ε : ℝ => √(max (h * ε + b) 0) := by fun_prop
  have hc' : Continuous fun ε : ℝ => thetaCut (h * ε) :=
    continuous_thetaCut.comp (continuous_const.mul continuous_id)
  have h1 : ‖fcal (fun ε => √(max (h * ε + b) 0) * thetaCut (h * ε)) A‖ ≤ √(b + 1) := by
    refine norm_fcal_le (Real.sqrt_nonneg _) (fun ε => ?_) A
    obtain ⟨h2, h3⟩ := thetaCut_mem (h * ε)
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h2)]
    rcases le_total (1 / 4) (h * ε) with h4 | h4
    · rw [thetaCut_eq_zero h4, mul_zero]
      exact Real.sqrt_nonneg _
    · exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) h3).trans
        (Real.sqrt_le_sqrt (max_le (by linarith) (by linarith)))
  have h2 : fcal (fun ε => √(max (h * ε + b) 0)) A v =
      fcal (fun ε => √(max (h * ε + b) 0) * thetaCut (h * ε)) A v := by
    rw [fcal_mul_apply hc hc', hv]
  rw [h2]
  calc _ ≤ (√(b + 1) * ‖v‖) ^ 2 := by
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ h1 v
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by linarith)]

end Abstract

/-! ## Quadratic forms of functions of `hD` -/

/-- If `G₁ ≤ G₂ + c G₃²`, then `⟨f, G₁(hD)f⟩ ≤ ⟨f, G₂(hD)f⟩ + c ‖G₃(hD)f‖²`. -/
theorem form_opP_le {h c : ℝ} {G₁ G₂ G₃ : Pos d → ℝ}
    (h₁ : MemLp (fun ζ => (G₁ ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d)))
    (h₂ : MemLp (fun ζ => (G₂ ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d)))
    (h₃ : MemLp (fun ζ => (G₃ ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d)))
    (hle : ∀ p, G₁ p ≤ G₂ p + c * G₃ p ^ 2) (f : L2 d) :
    (⟪f, opP h G₁ f⟫_ℂ).re ≤ (⟪f, opP h G₂ f⟫_ℂ).re + c * ‖opP h G₃ f‖ ^ 2 := by
  have h4 : MemLp (fun ζ => ((G₃ ((2 * Real.pi * h) • ζ) ^ 2 : ℝ) : ℂ)) ∞
      (volume : Measure (Pos d)) := by
    simp only [ofReal_pow]
    exact (Kinetic.fourierMul_pow (K := ℂ) h₃ 2).1
  obtain ⟨i1, e1⟩ := Kinetic.inner_fourierMul_self h₁ f
  obtain ⟨i2, e2⟩ := Kinetic.inner_fourierMul_self h₂ f
  obtain ⟨i4, -⟩ := Kinetic.inner_fourierMul_self h4 f
  have e3 : ‖opP h G₃ f‖ ^ 2 = ∫ ζ, G₃ ((2 * Real.pi * h) • ζ) ^ 2 *
      ‖(𝓕 f : L2 d) ζ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, Kinetic.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Kinetic.fourier_fourierMul_ae h₃ f] with ζ hζ
    rw [opP, hζ, norm_smul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [opP, e1, ofReal_re, opP, e2, ofReal_re, e3, ← integral_const_mul,
    ← integral_add i2 (i4.const_mul c)]
  refine integral_mono i1 (i2.add (i4.const_mul c)) fun ζ => ?_
  have h5 := mul_le_mul_of_nonneg_right (hle ((2 * Real.pi * h) • ζ))
    (sq_nonneg ‖(𝓕 f : L2 d) ζ‖)
  calc _ ≤ _ := h5
    _ = _ := by ring

/-! ## The energy of one orbital -/

section Orbital
variable {B : ℝ} (C : Cut d B) {U : Pos d → ℝ} {h : ℝ}

theorem memLp_symbol {G : Pos d → ℝ} (hG : Continuous G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) (h : ℝ) :
    MemLp (fun ζ => (G ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d)) :=
  Kinetic.memLp_top_ofReal (hG.comp (continuous_const_smul _)).measurable fun _ => hc _

theorem memLp_symbol_χ (h : ℝ) :
    MemLp (fun ζ => (C.χ ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d)) :=
  memLp_symbol C.χ_smooth.continuous C.abs_χ_le h

theorem memLp_symbol_psiCut (K : ℝ) (j : ℕ) (h : ℝ) :
    MemLp (fun ζ => (psiCut K j ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d)) :=
  memLp_symbol (contDiff_psiCut K j).continuous (c := 1)
    (fun p => abs_le.2 ⟨by linarith [psiCut_nonneg K j p], psiCut_le_one K j p⟩) h

/-- The symbol `|p|² χ(p)²` is bounded. -/
theorem memLp_symbol_kin (h : ℝ) :
    MemLp (fun ζ => ((‖(2 * Real.pi * h) • ζ‖ ^ 2 * C.χ ((2 * Real.pi * h) • ζ) ^ 2 : ℝ) : ℂ)) ∞
      (volume : Measure (Pos d)) := by
  have hc : Continuous fun p : Pos d => ‖p‖ ^ 2 * C.χ p ^ 2 :=
    (continuous_norm.pow 2).mul (C.χ_smooth.continuous.pow 2)
  obtain ⟨A, hA⟩ := hc.bounded_above_of_compact_support
    ((C.χ_compact.comp_left (g := fun x : ℝ => x ^ 2) (by simp)).mul_left)
  exact memLp_symbol hc (c := A) (fun p => by simpa only [Real.norm_eq_abs] using hA p) h

/-- `h² ∫ |∇χ(hD)v|² = ⟨v, |hD|²χ(hD)² v⟩`: the kinetic energy of `χ(hD)v`, with the true
Laplacian. -/
theorem ofReal_mul_dirichlet (hh : 0 < h) (v : L2 d) :
    ENNReal.ofReal (h ^ 2) * dirichlet (opP h C.χ v : Pos d → ℂ) =
      ENNReal.ofReal (⟪v, opP h (fun p => ‖p‖ ^ 2 * C.χ p ^ 2) v⟫_ℂ).re := by
  obtain ⟨i1, e1⟩ := Kinetic.inner_fourierMul_self (memLp_symbol_kin C h) v
  rw [opP, opP, e1, ofReal_re,
    ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun _ => by positivity),
    Kinetic.dirichlet_eq_fourier, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Kinetic.fourier_fourierMul_ae (memLp_symbol_χ C h) v] with ζ hζ
  rw [hζ, ← Kinetic.ofReal_norm_sq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), norm_smul, norm_smul, norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * h), Real.norm_eq_abs, mul_pow |_|,
    sq_abs]
  congr 1
  ring

/-- `‖z‖² ≤ ‖χ(hD)z‖² + ‖ψ_0(hD)z‖²`, since `1 - χ² ≤ ψ_0²`. -/
theorem norm_sq_le_χ (h : ℝ) (z : L2 d) :
    ‖z‖ ^ 2 ≤ ‖opP h C.χ z‖ ^ 2 + ‖opP h (psiCut C.K 0) z‖ ^ 2 := by
  have h2 : MemLp (fun ζ => ((C.χ ((2 * Real.pi * h) • ζ) ^ 2 : ℝ) : ℂ)) ∞
      (volume : Measure (Pos d)) := by
    simp only [ofReal_pow]
    exact (Kinetic.fourierMul_pow (K := ℂ) (memLp_symbol_χ C h) 2).1
  have h3 := form_opP_le (c := 1) (G₁ := fun _ => 1) (G₂ := fun p => C.χ p ^ 2)
    (by simpa using memLp_top_const (1 : ℂ)) h2 (memLp_symbol_psiCut C.K 0 h)
    (fun p => by linarith [one_sub_chi_sq_le C 0 p]) z
  have h4 := form_opP_le (c := 1) (G₁ := fun p => C.χ p ^ 2) (G₂ := fun _ => 0) h2
    (by simp) (memLp_symbol_χ C h) (fun p => by linarith) z
  rw [Op.opP_const, ofReal_one, one_smul, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h3
  have h0 : ((0 : ℂ) • (1 : L2 d →L[ℂ] L2 d)) z = 0 := zero_smul ℂ z
  rw [Op.opP_const, ofReal_zero, h0, inner_zero_right, zero_re] at h4
  have h5 : (((‖z‖ : ℝ) : ℂ) ^ 2).re = ‖z‖ ^ 2 := by rw [← ofReal_pow, ofReal_re]
  have h6 := h5.symm.trans_le h3
  linarith

/-- **The energy of one orbital**, steps (a) to (f) of A14.  Let `H = m(hD) - U`, let `v` and `z` be
in the range of `Θ(H)`, with `‖z‖² = ⟨v,Hv⟩ + b‖v‖²`.  If the localisation errors are at most `δ`,
then

`⟨v, |hD|²χ² v⟩ + b ‖χv‖² ≤ ‖χz‖² + ⟨χv, Uχv⟩ + O(δ²) ‖χv‖²`. -/
theorem orbital_upper {u b A₀ δ : ℝ} (hU : ∀ x, |U x| ≤ u) (hb : 0 ≤ b) (hA₀ : 0 ≤ A₀)
    (hA : ∀ p : Pos d, ‖p‖ ^ 2 * C.χ p ^ 2 ≤ C.m p + A₀ * psiCut C.K 0 p ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {T : L2 d →L[ℂ] L2 d}
    (h0 : ‖opP h (psiCut C.K 0) * T‖ ≤ δ) (h1 : ‖opP h (psiCut C.K 1) * T‖ ≤ δ)
    (hcom : ‖opP h (psiCut C.K 0) * opX U * (opP h fun p : Pos d => 1 - psiCut C.K 1 p)‖ ≤ δ)
    {v z : L2 d} (hv : T v = v) (hz : T z = z)
    (hzv : ‖z‖ ^ 2 = (⟪v, ham h C.m U v⟫_ℂ).re + b * ‖v‖ ^ 2)
    (hzle : ‖z‖ ^ 2 ≤ (b + 1) * ‖v‖ ^ 2) :
    (⟪v, opP h (fun p => ‖p‖ ^ 2 * C.χ p ^ 2) v⟫_ℂ).re + b * ‖opP h C.χ v‖ ^ 2 ≤
      ‖opP h C.χ z‖ ^ 2 + (⟪opP h C.χ v, opX U (opP h C.χ v)⟫_ℂ).re +
        4 * (A₀ + b + 3 * u + 3) * δ ^ 2 * ‖opP h C.χ v‖ ^ 2 := by
  have hu : 0 ≤ u := (abs_nonneg _).trans (hU 0)
  set X := opP h C.χ with hX
  set P0 := opP h (psiCut C.K 0 : Pos d → ℝ) with hP0
  set P1 := opP h (psiCut C.K 1 : Pos d → ℝ) with hP1
  set x := X v with hx
  set y := v - x with hy
  have hvxy : v = x + y := by rw [hy]; abel
  -- localisation
  have b0 : ‖P0 v‖ ≤ δ * ‖v‖ := by
    have := ContinuousLinearMap.le_of_opNorm_le _ h0 v
    rwa [mul_apply_eq_comp, hv] at this
  have b1 : ‖P1 v‖ ≤ δ * ‖v‖ := by
    have := ContinuousLinearMap.le_of_opNorm_le _ h1 v
    rwa [mul_apply_eq_comp, hv] at this
  have b0z : ‖P0 z‖ ≤ δ * ‖z‖ := by
    have := ContinuousLinearMap.le_of_opNorm_le _ h0 z
    rwa [mul_apply_eq_comp, hz] at this
  have hX1 : ∀ w, ‖X w‖ ≤ ‖w‖ := fun w =>
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_opP_χ_le C h) w).trans (one_mul _).le
  -- `y = (1-χ)(hD)v` and `ψ_0 y = y`
  have hYop : (opP h fun p => 1 - C.χ p) = 1 - X := by
    rw [hX, opP, opP]
    simp only [ofReal_sub, ofReal_one]
    rw [Kinetic.fourierMul_sub (memLp_top_const 1) (memLp_symbol_χ C h), Kinetic.fourierMul_one]
  have hY1 : ∀ p, |1 - C.χ p| ≤ 1 := fun p =>
    abs_le.2 ⟨by linarith [(C.χ_mem p).2], by linarith [(C.χ_mem p).1]⟩
  have hYm : MemLp (fun ζ => ((1 - C.χ ((2 * Real.pi * h) • ζ) : ℝ) : ℂ)) ∞
      (volume : Measure (Pos d)) :=
    memLp_symbol (G := fun p => 1 - C.χ p) (continuous_const.sub C.χ_smooth.continuous) hY1 h
  have hYP : (opP h fun p => 1 - C.χ p) * P0 = opP h fun p => 1 - C.χ p := by
    rw [hP0, opP, opP, ← Kinetic.fourierMul_mul hYm (memLp_symbol_psiCut C.K 0 h)]
    simp_rw [← ofReal_mul, one_sub_chi_mul_psiCut C 0]
  have hyv : y = (opP h fun p => 1 - C.χ p) v := by rw [hYop, hy, hx]; rfl
  have hyP : P0 y = y := by
    have hcomm := Kinetic.fourierMul_commute (K := ℂ)
      (fun ζ : Pos d => (psiCut C.K 0 ((2 * Real.pi * h) • ζ) : ℂ))
      (fun ζ : Pos d => ((1 - C.χ ((2 * Real.pi * h) • ζ) : ℝ) : ℂ))
    have h2 : P0 * (opP h fun p => 1 - C.χ p) = opP h fun p => 1 - C.χ p := by
      exact hcomm.eq.trans hYP
    rw [hyv]
    exact congrArg (fun S : L2 d →L[ℂ] L2 d => S v) h2
  have by0 : ‖y‖ ≤ δ * ‖v‖ := by
    have h2 : y = (opP h fun p => 1 - C.χ p) (P0 v) := by
      rw [hyv]
      exact (congrArg (fun S : L2 d →L[ℂ] L2 d => S v) hYP).symm
    rw [h2]
    exact (Op.norm_opP_le zero_le_one hY1 h _).trans (by rw [one_mul]; exact b0)
  -- (f)
  have hn : ‖v‖ ≤ 2 * ‖x‖ := by
    have h2 : ‖v‖ ≤ ‖x‖ + ‖y‖ := by
      conv_lhs => rw [hvxy]
      exact norm_add_le _ _
    have h3 : δ * ‖v‖ ≤ 1 / 2 * ‖v‖ := by gcongr
    linarith
  -- (e)
  have hUs : ∀ f g : L2 d, ⟪opX U f, g⟫_ℂ = ⟪f, opX U g⟫_ℂ := fun f g => by
    rw [← ContinuousLinearMap.adjoint_inner_right, (Op.isSelfAdjoint_opX U).adjoint_eq]
  have hUn : ∀ f, ‖opX U f‖ ≤ u * ‖f‖ := Op.norm_opX_le hu hU
  have e1 : (⟪v, opX U v⟫_ℂ).re =
      (⟪x, opX U x⟫_ℂ).re + 2 * (⟪y, opX U x⟫_ℂ).re + (⟪y, opX U y⟫_ℂ).re := by
    have h2 : (⟪x, opX U y⟫_ℂ).re = (⟪y, opX U x⟫_ℂ).re := by
      rw [← hUs]; exact inner_re_symm (𝕜 := ℂ) _ _
    conv_lhs => rw [hvxy]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, add_re, add_re, add_re, h2]
    ring
  have e2 : (⟪y, opX U y⟫_ℂ).re ≤ u * (δ * ‖v‖) ^ 2 := by
    refine ((re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ ‖y‖ * (u * ‖y‖) := by gcongr; exact hUn y
      _ = u * ‖y‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hx1 : ‖P1 x‖ ≤ δ * ‖v‖ := by
    have h2 : P1 x = X (P1 v) := congrArg (fun S : L2 d →L[ℂ] L2 d => S v)
      (Kinetic.fourierMul_commute (K := ℂ) _ _).eq
    rw [h2]
    exact (hX1 _).trans b1
  have e3 : (⟪y, opX U x⟫_ℂ).re ≤ (u + 1) * (δ * ‖v‖) ^ 2 := by
    have h2 : ⟪y, opX U x⟫_ℂ = ⟪y, opX U (P1 x)⟫_ℂ +
        ⟪y, (P0 * opX U * (opP h fun p : Pos d => 1 - psiCut C.K 1 p)) x⟫_ℂ := by
      have h3 : ⟪y, (P0 * opX U * (opP h fun p : Pos d => 1 - psiCut C.K 1 p)) x⟫_ℂ =
          ⟪y, opX U (x - P1 x)⟫_ℂ := by
        rw [opP_one_sub_psiCut]
        change ⟪y, P0 (opX U (x - P1 x))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, hP0, adjoint_opP, ← hP0, hyP]
      rw [h3, map_sub, inner_sub_right]
      ring
    rw [h2, add_re]
    have h4 : (⟪y, opX U (P1 x)⟫_ℂ).re ≤ u * (δ * ‖v‖) ^ 2 := by
      refine ((re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
      calc _ ≤ δ * ‖v‖ * (u * (δ * ‖v‖)) := by
            refine mul_le_mul by0 ((hUn _).trans ?_) (norm_nonneg _) (by positivity)
            gcongr
        _ = _ := by ring
    have h5 : (⟪y, (P0 * opX U * (opP h fun p : Pos d => 1 - psiCut C.K 1 p)) x⟫_ℂ).re ≤
        (δ * ‖v‖) ^ 2 := by
      refine ((re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
      calc _ ≤ δ * ‖v‖ * (δ * ‖v‖) := by
            refine mul_le_mul by0 ((ContinuousLinearMap.le_of_opNorm_le _ hcom _).trans ?_)
              (norm_nonneg _) (by positivity)
            gcongr
            exact hX1 v
        _ = _ := by ring
    linarith
  -- the sum
  have ha := form_opP_le (c := A₀) (memLp_symbol_kin C h) (C.memLp_m h)
    (memLp_symbol_psiCut C.K 0 h) hA v
  have hc := norm_sq_le_χ C h z
  have hH : (⟪v, ham h C.m U v⟫_ℂ).re = (⟪v, opP h C.m v⟫_ℂ).re - (⟪v, opX U v⟫_ℂ).re := by
    rw [ham, _root_.sub_apply, inner_sub_right, sub_re]
  have hxv : ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr; exact hX1 v
  have s0 : ‖P0 v‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by gcongr
  have s1 : ‖P0 z‖ ^ 2 ≤ (b + 1) * (δ * ‖v‖) ^ 2 := by
    calc _ ≤ (δ * ‖z‖) ^ 2 := by gcongr
      _ = δ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ δ ^ 2 * ((b + 1) * ‖v‖ ^ 2) := by gcongr
      _ = _ := by ring
  have s2 : (δ * ‖v‖) ^ 2 ≤ 4 * δ ^ 2 * ‖x‖ ^ 2 := by
    calc _ ≤ (δ * (2 * ‖x‖)) ^ 2 := by gcongr
      _ = _ := by ring
  have s3 : A₀ * ‖P0 v‖ ^ 2 ≤ A₀ * (δ * ‖v‖) ^ 2 := by gcongr
  have s4 : b * ‖x‖ ^ 2 ≤ b * ‖v‖ ^ 2 := by gcongr
  have s5 : (A₀ + b + 3 * u + 3) * (δ * ‖v‖) ^ 2 ≤
      (A₀ + b + 3 * u + 3) * (4 * δ ^ 2 * ‖x‖ ^ 2) := by gcongr
  linarith

end Orbital

/-! ## The sum over the trial family -/

section Family
variable {B : ℝ} (C : Cut d B) {U : Pos d → ℝ} {h : ℝ}

/-- Families with a countable index set and families with the index set `ℕ`. -/
theorem exists_nat_family {A ι : Type} [AddCommGroup A] [Countable ι] {v : A →+ Pos d}
    {g : ι → L2 d} (hg : IsBessel (orbit v g)) : ∃ g' : ℕ → L2 d, IsBessel (orbit v g') ∧
      (∀ x, ∑' p, ‖orbit v g' p x‖ₑ ^ 2 = ∑' p, ‖orbit v g p x‖ₑ ^ 2) ∧
      ∀ F : L2 d → ℝ≥0∞, F 0 = 0 → ∑' n, F (g' n) = ∑' i, F (g i) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have he' : Function.Injective (Prod.map (id : A → A) e) := Function.injective_id.prodMap he
  have h1 : orbit v (Function.extend e g 0) = Function.extend (Prod.map id e) (orbit v g) 0 := by
    funext ⟨a, n⟩
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      change _ = Function.extend (Prod.map id e) (orbit v g) 0 (Prod.map id e (a, i))
      rw [he'.extend_apply, orbit, orbit, he.extend_apply]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨b, i⟩, h⟩; exact hn ⟨i, congrArg Prod.snd h⟩),
        orbit, Function.extend_apply' _ _ _ hn, Pi.zero_apply, map_zero, Pi.zero_apply]
  refine ⟨Function.extend e g 0, by rw [h1]; exact hg.extend he', fun x => ?_, fun F hF =>
    Kinetic.tsum_comp_extend he g F hF⟩
  rw [h1]
  exact Kinetic.tsum_comp_extend he' (orbit v g) (fun f => ‖f x‖ₑ ^ 2) (by simp)

theorem ofReal_form_opX {c : ℝ} (hU : Continuous U) (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ c)
    (f : L2 d) : ENNReal.ofReal (⟪f, opX U f⟫_ℂ).re =
      ∫⁻ x, ENNReal.ofReal (U x) * ‖f x‖ₑ ^ 2 := by
  obtain ⟨i1, e1⟩ := Kinetic.inner_mulFn_self (memLp_potential hU hU0 hu) f
  rw [opX, e1, ofReal_re, ofReal_integral_eq_lintegral_ofReal i1
    (.of_forall fun x => mul_nonneg (hU0 x) (sq_nonneg _))]
  exact lintegral_congr fun x => by
    rw [ENNReal.ofReal_mul (hU0 x), Kinetic.ofReal_norm_sq]

theorem integrableOn_of_continuous {Q : Set (Pos d)} (hQb : Bornology.IsBounded Q) {f : Pos d → ℝ}
    (hf : Continuous f) : IntegrableOn f Q :=
  (hf.continuousOn.integrableOn_compact hQb.isCompact_closure).mono_set subset_closure

/-- **The trial family** `χ(hD) G 1_Q b_m`, `G = √g(H/h) Θ₁(H)`: Bessel's inequality, the density
and the kinetic energy per cell. -/
theorem exists_family {A : Type} [AddCommGroup A] [Countable A] {v : A →+ Pos d} {Q : Set (Pos d)}
    (hQ : IsTiling v Q) (hQb : Bornology.IsBounded Q) {u b A₀ δ : ℝ} (hU : Continuous U)
    (hU0 : ∀ x, 0 ≤ U x) (hu : ∀ x, U x ≤ u) (hp : ∀ a x, U (x + v a) = U x) (hub : u ≤ b)
    (hh : 0 < h) (hA₀ : 0 ≤ A₀)
    (hA : ∀ p : Pos d, ‖p‖ ^ 2 * C.χ p ^ 2 ≤ C.m p + A₀ * psiCut C.K 0 p ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h0 : ‖opP h (psiCut C.K 0) * fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U)‖ ≤ δ)
    (h1 : ‖opP h (psiCut C.K 1) * fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U)‖ ≤ δ)
    (hcom : ‖opP h (psiCut C.K 0) * opX U * (opP h fun p : Pos d => 1 - psiCut C.K 1 p)‖ ≤ δ)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ ε, 0 ≤ g ε) (hg1 : ∀ ε, g ε ≤ 1) :
    ∃ gn : ℕ → L2 d, IsBessel (orbit v gn) ∧
      (∀ᵐ x, ∑' p, ‖orbit v gn p x‖ₑ ^ 2 = ENNReal.ofReal
        (dens h C.m U C.χS (fun ε => g ε * thetaCut₁ (h * ε) ^ 2) x)) ∧
      ∑' n, dirichlet (gn n : Pos d → ℂ) ≠ ⊤ ∧
      h ^ 2 * (∑' n, dirichlet (gn n : Pos d → ℂ)).toReal ≤
        h * (∫ x in Q, dens h C.m U C.χS (fun ε => ε * (g ε * thetaCut₁ (h * ε) ^ 2)) x) +
        (∫ x in Q, U x * dens h C.m U C.χS (fun ε => g ε * thetaCut₁ (h * ε) ^ 2) x) +
        4 * (A₀ + b + 3 * u + 3) * δ ^ 2 *
          ∫ x in Q, dens h C.m U C.χS (fun ε => g ε * thetaCut₁ (h * ε) ^ 2) x := by
  obtain ⟨s, β, -⟩ := exists_hilbertBasis ℂ (L2 d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (L2 d) := Lp.SecondCountableTopology
  have : Countable s := Kinetic.countable_basis β
  have hu0 : 0 ≤ u := (hU0 0).trans (hu 0)
  have hb : 0 ≤ b := hu0.trans hub
  have hUm := memLp_potential hU hU0 hu
  have hs := le_of_mem_spectrum_hamh C hU0 hu hh
  -- the functions of the energy
  have hc₁ : Continuous fun ε : ℝ => thetaCut₁ (h * ε) :=
    continuous_thetaCut₁.comp (continuous_const.mul continuous_id)
  set gt : ℝ → ℝ := fun ε => g ε * thetaCut₁ (h * ε) ^ 2 with hgt
  have hgtc : Continuous gt := hg.mul (hc₁.pow 2)
  have hgt0 : ∀ ε, 0 ≤ gt ε := fun ε => mul_nonneg (hg0 ε) (sq_nonneg _)
  set q : ℝ → ℝ := fun ε => √(g ε) * thetaCut₁ (h * ε) with hq
  have hqc : Continuous q := hg.sqrt.mul hc₁
  have hqq : ∀ ε, gt ε = q ε * q ε := fun ε => by
    rw [hgt, hq]
    linear_combination -thetaCut₁ (h * ε) ^ 2 * Real.mul_self_sqrt (hg0 ε)
  have hθq : ∀ ε, thetaCut (h * ε) * q ε = q ε := fun ε => by
    rw [hq]
    linear_combination √(g ε) * thetaCut_mul_thetaCut₁ (h * ε)
  set ζ : ℝ → ℝ := fun ε => √(max (h * ε + b) 0) with hζ
  have hζc : Continuous ζ := by rw [hζ]; fun_prop
  -- the operators
  set H := hamh h C.m U with hH
  have hHs : IsSelfAdjoint H := Op.isSelfAdjoint_hamh h C.m U
  have hHc : LatComm v H := latComm_hamh hUm hp h C.m
  set X := opP h C.χ with hX
  set G := fcal q H with hG
  set Z := fcal (fun ε => ζ ε * q ε) H with hZ
  have hGa : ContinuousLinearMap.adjoint G = G := adjoint_fcal q H
  have hZa : ContinuousLinearMap.adjoint Z = Z := adjoint_fcal _ H
  have hG1 : ‖G‖ ≤ 1 := norm_fcal_le zero_le_one (fun ε => by
    have h2 := thetaCut₁_mem (h * ε)
    rw [hq, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h2.1)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) h2.2).trans (Real.sqrt_le_one.2 (hg1 ε))) H
  have hbe := isBessel_trial hQ β (latComm_opP (v := v) h C.χ) (hHc.fcal q) (norm_opP_χ_le C h) hG1
  have hde := density_trial hQ β (represents_pt (v := v) C hh) (latComm_opP h C.χ) (hHc.fcal q) hGa
  obtain ⟨gn, hn1, hn2, hn3⟩ := exists_nat_family hbe
  set r : Pos d → ℝ := dens h C.m U C.χS gt with hr
  set k : Pos d → ℝ := dens h C.m U C.χS (fun ε => ε * gt ε) with hk
  have hrc : Continuous r := continuous_dens_aux h C.m U C.χS gt
  have hkc : Continuous k := continuous_dens_aux h C.m U C.χS _
  have hrG : ∀ x, r x = ‖G (pt h x C.χS)‖ ^ 2 := fun x => dens_eq_norm_sq hqc hqq x
  have hr0 : ∀ x, 0 ≤ r x := fun x => by rw [hrG]; positivity
  have hrd : ∀ᵐ x, ∑' p, ‖orbit v gn p x‖ₑ ^ 2 = ENNReal.ofReal (r x) := by
    filter_upwards [hde] with x hx
    rw [hn2, hx, hrG, Kinetic.ofReal_norm_sq]
  have hkf : Continuous fun ε : ℝ => ε * gt ε := continuous_id.mul hgtc
  have hkZ : ∀ x, h * k x + b * r x = ‖Z (pt h x C.χS)‖ ^ 2 := fun x => by
    refine Eq.trans ?_ (dens_eq_norm_sq (f := fun ε => ζ ε * q ε * (ζ ε * q ε))
      (g := fun ε => ζ ε * q ε) (hζc.mul hqc) (fun _ => rfl) x)
    rw [hk, hr, ← dens_const_mul hkf h, ← dens_const_mul hgtc b,
      ← dens_add (f₁ := fun ε => h * (ε * gt ε)) (f₂ := fun ε => b * gt ε)
        (continuous_const.mul hkf) (continuous_const.mul hgtc)]
    refine dens_congr C hU0 hu hh (fun ε hε => ?_) x
    have h2 : 0 ≤ h * ε + b := by
      rw [← neg_div, div_le_iff₀ hh] at hε
      linarith
    have h3 : ζ ε * ζ ε = h * ε + b := by
      rw [hζ]
      simp only
      rw [Real.mul_self_sqrt (le_max_right _ _), max_eq_left h2]
    calc _ = (h * ε + b) * gt ε := by ring
      _ = _ := by rw [← h3, hqq]; ring
  -- the four sums
  set w : s → L2 d := fun m => cut Q (β m) with hw
  have hSx : ∑' m, ‖X (G (w m))‖ₑ ^ 2 = ∫⁻ x in Q, ENNReal.ofReal (r x) := by
    have h2 := tsum_frame_eq hQ β (represents_pt (v := v) C hh) (hHc.fcal q)
    refine Eq.trans (tsum_congr fun m => ?_) (h2.trans (lintegral_congr fun x => ?_))
    · rw [show ContinuousLinearMap.adjoint (fcal q H) = G from hGa]
    · rw [hrG, Kinetic.ofReal_norm_sq]
  have hSz : ∑' m, ‖X (Z (w m))‖ₑ ^ 2 = ∫⁻ x in Q, ENNReal.ofReal (h * k x + b * r x) := by
    have h2 := tsum_frame_eq hQ β (represents_pt (v := v) C hh) (hHc.fcal fun ε => ζ ε * q ε)
    refine Eq.trans (tsum_congr fun m => ?_) (h2.trans (lintegral_congr fun x => ?_))
    · rw [show ContinuousLinearMap.adjoint (fcal (fun ε => ζ ε * q ε) H) = Z from hZa]
    · rw [hkZ, Kinetic.ofReal_norm_sq]
  have hSU : ∑' m, ENNReal.ofReal (⟪X (G (w m)), opX U (X (G (w m)))⟫_ℂ).re =
      ∫⁻ x in Q, ENNReal.ofReal (U x * r x) := by
    have h2 := tsum_potential hQ hrd (U := fun x => ENNReal.ofReal (U x))
      (ENNReal.measurable_ofReal.comp hU.measurable) fun a x => by simp only [hp]
    have h3 := hn3 (fun f => ENNReal.ofReal (⟪f, opX U f⟫_ℂ).re) (by simp)
    refine h3.symm.trans (Eq.trans (tsum_congr fun n => ofReal_form_opX hU hU0 hu _) (h2.trans ?_))
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_mul (hU0 x)]
  -- one orbital
  set K := 4 * (A₀ + b + 3 * u + 3) * δ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hone (m : s) : ENNReal.ofReal (h ^ 2) * dirichlet (X (G (w m)) : Pos d → ℂ) +
      ENNReal.ofReal b * ‖X (G (w m))‖ₑ ^ 2 ≤ ‖X (Z (w m))‖ₑ ^ 2 +
        ENNReal.ofReal (⟪X (G (w m)), opX U (X (G (w m)))⟫_ℂ).re +
          ENNReal.ofReal K * ‖X (G (w m))‖ₑ ^ 2 := by
    set y := G (w m) with hy
    have hz : Z (w m) = fcal ζ H y := fcal_mul_apply hζc hqc H (w m)
    have hTy : fcal (fun ε => thetaCut (h * ε)) H y = y := thetaCut_fcal hqc hθq H (w m)
    have hTz : fcal (fun ε => thetaCut (h * ε)) H (Z (w m)) = Z (w m) :=
      thetaCut_fcal (q := fun ε => ζ ε * q ε) (hζc.mul hqc)
        (fun ε => by linear_combination ζ ε * hθq ε) H (w m)
    have hz1 : ‖Z (w m)‖ ^ 2 = (⟪y, ham h C.m U y⟫_ℂ).re + b * ‖y‖ ^ 2 := by
      rw [hz, norm_sqrt_shift_sq hHs (h := h) (b := b) (fun e he => ?_) y]
      · congr 1
        have h2 : ham h C.m U y = (h : ℂ) • H y := by
          change _ = (h : ℂ) • ((h⁻¹ : ℝ) : ℂ) • ham h C.m U y
          rw [smul_smul, ← ofReal_mul, mul_inv_cancel₀ hh.ne', ofReal_one, one_smul]
        rw [h2, inner_smul_right, re_ofReal_mul]
      · have h2 := hs e he
        rw [← neg_div, div_le_iff₀ hh] at h2
        linarith
    have hz2 : ‖Z (w m)‖ ^ 2 ≤ (b + 1) * ‖y‖ ^ 2 := by
      rw [hz]; exact norm_sqrt_shift_sq_le hb hTy
    have h2 := orbital_upper C (h := h) (u := u)
      (fun x => by rw [abs_of_nonneg (hU0 x)]; exact hu x) hb hA₀ hA hδ0 hδ h0 h1 hcom
      hTy hTz hz1 hz2
    have h3 : 0 ≤ (⟪X y, opX U (X y)⟫_ℂ).re := by
      rw [opX, (Kinetic.inner_mulFn_self hUm (X y)).2, ofReal_re]
      exact integral_nonneg fun x => mul_nonneg (hU0 x) (sq_nonneg _)
    have h4 : 0 ≤ (⟪y, opP h (fun p => ‖p‖ ^ 2 * C.χ p ^ 2) y⟫_ℂ).re := by
      rw [opP, (Kinetic.inner_fourierMul_self (memLp_symbol_kin C h) y).2, ofReal_re]
      exact integral_nonneg fun _ => by positivity
    rw [ofReal_mul_dirichlet C hh y, ← Kinetic.ofReal_norm_sq, ← Kinetic.ofReal_norm_sq,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add h4 (by positivity),
      ← ENNReal.ofReal_add (sq_nonneg _) h3,
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) h3) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  -- the sum, first in `[0,∞]`
  have hSD : ∑' n, dirichlet (gn n : Pos d → ℂ) =
      ∑' m, dirichlet (X (G (w m)) : Pos d → ℂ) :=
    hn3 (fun f => dirichlet (f : Pos d → ℂ)) Loc.dirichlet_coe_zero
  set D := ∑' n, dirichlet (gn n : Pos d → ℂ) with hD
  have hsum := tsum_le_tsum hone
  simp only [tsum_add, ENNReal.tsum_mul_left] at hsum
  rw [← hSD, hSx, hSz, hSU] at hsum
  -- the integrals over the cell
  have ir : IntegrableOn r Q := integrableOn_of_continuous hQb hrc
  have ik : IntegrableOn k Q := integrableOn_of_continuous hQb hkc
  have iU : IntegrableOn (fun x => U x * r x) Q := integrableOn_of_continuous hQb (hU.mul hrc)
  have iz : IntegrableOn (fun x => h * k x + b * r x) Q := (ik.const_mul h).add (ir.const_mul b)
  have ez : ∫ x in Q, (h * k x + b * r x) = h * (∫ x in Q, k x) + b * ∫ x in Q, r x := by
    rw [integral_add (ik.const_mul h) (ir.const_mul b), integral_const_mul, integral_const_mul]
  have nr : 0 ≤ ∫ x in Q, r x := integral_nonneg hr0
  have nU : 0 ≤ ∫ x in Q, U x * r x := integral_nonneg fun x => mul_nonneg (hU0 x) (hr0 x)
  have nz0 : ∀ x, 0 ≤ h * k x + b * r x := fun x => by rw [hkZ]; positivity
  have nz : 0 ≤ ∫ x in Q, (h * k x + b * r x) := integral_nonneg nz0
  rw [← ofReal_integral_eq_lintegral_ofReal ir (.of_forall hr0),
    ← ofReal_integral_eq_lintegral_ofReal iz (.of_forall nz0),
    ← ofReal_integral_eq_lintegral_ofReal iU (.of_forall fun x => mul_nonneg (hU0 x) (hr0 x)),
    ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add nz nU,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  have hDtop : D ≠ ⊤ := fun hDt => by
    rw [hDt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add] at hsum
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hsum)
  refine ⟨gn, hn1, hrd, hDtop, ?_⟩
  rw [← ENNReal.ofReal_toReal hDtop, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ez] at hsum
  linarith

end Family

end Trial

/-- **A14.  The trial family at fixed `V`, `η`, `h`.**  `g_m = χ(hD) G 1_Q b_m` with
`G = √g_η(H/h) Θ₁(H)`, `H = m(hD) - W - hV`, and `r = dens (g_η Θ₁(h·)²)`.  The kinetic energy is
the one of the true Laplacian. -/
theorem upper_fixed {V ρ : Pos d → ℝ} {Λ B : ℝ} {κ : ℝ → ℝ} (hd : 2 ≤ d)
    (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1) {η : ℝ}
    (hη : 0 < η) (hV : SmoothPer (latt Λ) V) (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) :
    ∃ A h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ (g : ℕ → L2 d) (r : Pos d → ℝ),
      IsBessel (orbit (latt Λ) g) ∧ ContDiff ℝ 1 r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ a x, r (x + latt Λ a) = r x) ∧
      (∀ᵐ x, ∑' p, ‖orbit (latt Λ) g p x‖ₑ ^ 2 = ENNReal.ofReal (r x)) ∧
      (∀ x, h ^ d * |r x - dens h C.m (fun x => potential ρ x + h * V x) C.χS
        (gOf (kscale κ η)) x| ≤ A * h ^ 3) ∧
      (∀ x, h ^ d * ‖fderiv ℝ r x - fderiv ℝ (dens h C.m (fun x => potential ρ x + h * V x) C.χS
        (gOf (kscale κ η))) x‖ ≤ A * h) ∧
      ∑' n, dirichlet (g n : Pos d → ℂ) ≠ ⊤ ∧
      h ^ (d + 2) * (∑' n, dirichlet (g n : Pos d → ℂ)).toReal ≤
        h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ), dens h C.m
          (fun x => potential ρ x + h * V x) C.χS (fun ε => ε * gOf (kscale κ η) ε) x) +
        (∫ x in Geom.cell d (.periodic Λ), (potential ρ x + h * V x) * (h ^ d * r x)) +
          A * h ^ 3 := by
  have hW : Adm (.periodic Λ) (potential ρ) := hρ.adm hd
  have hΛ : 0 < Λ := hW.proper
  have hpi := Real.pi_pos
  have hQ : IsTiling (latt Λ) (Geom.cell d (.periodic Λ)) := isTiling_cell hΛ
  have hQb : Bornology.IsBounded (Geom.cell d (.periodic Λ)) := Loc.isBounded_geomCell Λ
  set Q := Geom.cell d (.periodic Λ) with hQdef
  have hκη := hκ.scale hη
  set g := gOf (kscale κ η) with hg
  have hgc : Continuous g := hκη.continuous_gOf
  -- all constants
  obtain ⟨v₀, hP⟩ := exists_pots hW hB hV
  obtain ⟨M, hM0, hM⟩ := Trial.exists_pow_mul_gOf_le hκη 3
  obtain ⟨ℓ, h₁, hℓ, hh1, hloc⟩ := localisation hW hV hB C
  obtain ⟨A₁, hA1, hcom⟩ := exists_commutator_psiCut hP C.K 0
  obtain ⟨v₁, t₁, hv₁, ht₁, hfr⟩ := exists_frame hW hB C
  obtain ⟨Bn, h₂, hh2, hh21, hpot, -⟩ := hfr t₁ ht₁ le_rfl V hV
  obtain ⟨A₀, hA₀, hA⟩ := exists_normSq_mul_chi_sq_le C
  obtain ⟨A₂, hA2, hgrad⟩ := exists_norm_fderiv_dens_le (d := d) C.χS
  set L := max ℓ A₁ with hL
  have hL0 : 0 ≤ L := hℓ.trans (le_max_left _ _)
  set b := C.K ^ 2 - 1 with hb
  set R₀ := ((2 * Real.pi) ^ d)⁻¹ * ∫ p, C.χ p ^ 2 with hR
  have hR0 : 0 ≤ R₀ := mul_nonneg (by positivity) (integral_nonneg fun p => sq_nonneg _)
  set K₁ := 4 * (A₀ + b + 3 * b + 3) * L ^ 2 with hK1
  set vol := volume.real Q with hvol
  have hvol0 : 0 ≤ vol := measureReal_nonneg
  have hb0 : 0 ≤ b := by
    have := hpot h₂ hh2 le_rfl
    linarith [this.lower 0, this.upper 0]
  have hK0 : 0 ≤ K₁ := by positivity
  refine ⟨R₀ * (4096 * M) + A₂ * (4096 * M) + (256 * M * R₀ * vol + K₁ * R₀ * vol),
    min (min h₁ h₂) (1 / (2 * (L + 1))), lt_min (lt_min hh1 hh2) (by positivity),
    fun h hh hle => ?_⟩
  have hle1 : h ≤ h₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : h ≤ h₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : h * (2 * (L + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  have hh1' : h ≤ 1 := hle2.trans hh21
  have hhd : 0 < h ^ d := by positivity
  set U : Pos d → ℝ := fun x => potential ρ x + h * V x with hU
  have hpU := hpot h hh hle2
  have hUc : Continuous U := hpU.cb.smooth.continuous
  have hU0 : ∀ x, 0 ≤ U x := fun x => hv₁.le.trans (hpU.lower x)
  have hUb : ∀ x, U x ≤ b := hpU.upper
  have hUp : ∀ a x, U (x + latt Λ a) = U x := fun a x => by
    simp only [hU, hV.per a x]
    rw [show potential ρ (x + latt Λ a) = potential ρ x from hW.invariant a x]
  -- the localisation errors
  have hδ : L * h ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hL0 hh.le]
  have hl0 := (hloc h hh hle1 0 zero_le_one).trans
    (mul_le_mul_of_nonneg_right (le_max_left ℓ A₁) (sq_nonneg h))
  have hl1 := (hloc h hh hle1 1 le_rfl).trans
    (mul_le_mul_of_nonneg_right (le_max_left ℓ A₁) (sq_nonneg h))
  have hl2 := (hcom h hh hh1' 0 le_rfl).2.1.trans
    (mul_le_mul_of_nonneg_right (le_max_right ℓ A₁) (sq_nonneg h))
  obtain ⟨gn, hn1, hn2, hn3, hn4⟩ := Trial.exists_family C hQ hQb hUc hU0 hUb hUp le_rfl hh hA₀ hA
    (by positivity) hδ hl0 hl1 hl2 hgc hκη.gOf_nonneg hκη.gOf_le_one
  -- the profile `g_η Θ₁²` and the errors
  have hc₁ : Continuous fun ε : ℝ => thetaCut₁ (h * ε) :=
    continuous_thetaCut₁.comp (continuous_const.mul continuous_id)
  set gt : ℝ → ℝ := fun ε => g ε * thetaCut₁ (h * ε) ^ 2 with hgt
  have hgtc : Continuous gt := hgc.mul (hc₁.pow 2)
  have hkc : Continuous fun ε => ε * g ε := continuous_id.mul hgc
  have hktc : Continuous fun ε => ε * gt ε := continuous_id.mul hgtc
  have herr := Trial.abs_gOf_sub_le hκη hM hh hM0
  set r : Pos d → ℝ := dens h C.m U C.χS gt with hr
  -- `h^d |dens f| ≤ c R₀`
  have hdens : ∀ (f : ℝ → ℝ) (c : ℝ), Continuous f → (∀ ε, |f ε| ≤ c) → ∀ x,
      h ^ d * |dens h C.m U C.χS f x| ≤ c * R₀ := fun f c hf hc x => by
    have h3 := abs_dens_le C hUc hU0 hUb hh hf (fun ε _ => hc ε) x
    rw [mul_pow, mul_assoc] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (by positivity : 0 ≤ (2 * Real.pi) ^ d))
    rw [inv_mul_cancel_left₀ (by positivity)] at h4
    exact h4.trans (le_of_eq (by rw [hR]; ring))
  have hr0 : ∀ x, 0 ≤ r x := fun x => dens_nonneg C hU0 hUb hh
    (fun ε _ => mul_nonneg (hκη.gOf_nonneg ε) (sq_nonneg _)) x
  have hrc : Continuous r := continuous_dens C hh gt
  have hr1 : ∀ x, h ^ d * r x ≤ R₀ := fun x => by
    have h3 := hdens gt 1 hgtc (fun ε => by
      obtain ⟨h4, h5⟩ := thetaCut₁_mem (h * ε)
      rw [hgt, abs_of_nonneg (mul_nonneg (hκη.gOf_nonneg ε) (sq_nonneg _))]
      exact (mul_le_of_le_one_right (hκη.gOf_nonneg ε) (pow_le_one₀ h4 h5)).trans
        (hκη.gOf_le_one ε)) x
    rw [one_mul] at h3
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hhd.le).trans h3
  refine ⟨gn, r, hn1, contDiff_dens hh _ _ _ _, hr0, fun a x =>
    dens_periodic C (memLp_potential hUc hU0 hUb) hUp hh gt a x, hn2, fun x => ?_, fun x => ?_,
    hn3, ?_⟩
  · -- the density
    rw [hr, ← dens_sub C hh hgtc hgc]
    refine (hdens _ _ (hgtc.sub hgc) (fun ε => (herr ε).1) x).trans ?_
    calc _ = R₀ * (4096 * M) * h ^ 3 := by ring
      _ ≤ _ := by
        gcongr
        rw [add_assoc]
        exact le_add_of_nonneg_right (by positivity)
  · -- the gradient
    have h3 : fderiv ℝ r x - fderiv ℝ (dens h C.m U C.χS g) x =
        fderiv ℝ (dens h C.m U C.χS fun ε => gt ε - g ε) x := by
      rw [← fderiv_sub ((contDiff_dens hh _ _ _ _).differentiable one_ne_zero x)
        ((contDiff_dens hh _ _ _ _).differentiable one_ne_zero x)]
      congr 1
      exact (funext fun y => dens_sub C hh hgtc hgc y).symm
    rw [h3]
    refine (hgrad h hh C.m U _ (4096 * M * h ^ 3)
      (norm_fcal_le (by positivity) (fun ε => (herr ε).1) _) x).trans ?_
    calc _ = A₂ * (4096 * M) * h ^ 2 := by field_simp
      _ ≤ A₂ * (4096 * M) * h := by
        gcongr
        nlinarith
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        exact le_add_of_nonneg_left (by positivity)
  · -- the energy
    have ir : IntegrableOn r Q := Trial.integrableOn_of_continuous hQb hrc
    have ikt : IntegrableOn (dens h C.m U C.χS fun ε => ε * gt ε) Q :=
      Trial.integrableOn_of_continuous hQb (continuous_dens C hh _)
    have ik : IntegrableOn (dens h C.m U C.χS fun ε => ε * g ε) Q :=
      Trial.integrableOn_of_continuous hQb (continuous_dens C hh _)
    have hfin : volume Q ≠ ⊤ := hQb.measure_lt_top.ne
    have ic : ∀ c : ℝ, IntegrableOn (fun _ : Pos d => c) Q := fun c => integrableOn_const hfin
    have e1 : h ^ d * (∫ x in Q, dens h C.m U C.χS (fun ε => ε * gt ε) x) ≤
        h ^ d * (∫ x in Q, dens h C.m U C.χS (fun ε => ε * g ε) x) +
          vol * (256 * M * h ^ 2 * R₀) := by
      rw [← integral_const_mul, ← integral_const_mul, hvol, ← smul_eq_mul, ← setIntegral_const,
        ← integral_add (ik.const_mul _) (ic _)]
      refine integral_mono (ikt.const_mul _) ((ik.const_mul _).add (ic _)) fun x => ?_
      have h3 := hdens (fun ε => ε * gt ε - ε * g ε) _ (hktc.sub hkc) (fun ε => (herr ε).2) x
      rw [dens_sub C hh hktc hkc] at h3
      have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) hhd.le).trans h3
      rw [mul_sub] at h4
      exact sub_le_iff_le_add'.1 h4
    have e2 : h ^ d * (∫ x in Q, r x) ≤ vol * R₀ := by
      rw [← integral_const_mul, hvol, ← smul_eq_mul, ← setIntegral_const]
      exact integral_mono (ir.const_mul _) (ic _) hr1
    have e3 : ∫ x in Q, U x * (h ^ d * r x) = h ^ d * ∫ x in Q, U x * r x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by ring)
    rw [e3]
    have h3 := mul_le_mul_of_nonneg_left hn4 hhd.le
    have h4 : h ^ 4 ≤ h ^ 3 := pow_le_pow_of_le_one hh.le hh1' (by norm_num)
    have nr : 0 ≤ ∫ x in Q, r x := integral_nonneg hr0
    have e4 : K₁ * h ^ 4 * (h ^ d * ∫ x in Q, r x) ≤ K₁ * R₀ * vol * h ^ 3 := by
      calc _ ≤ K₁ * h ^ 3 * (vol * R₀) := by gcongr
        _ = _ := by ring
    have e5 : h * (h ^ d * ∫ x in Q, dens h C.m U C.χS (fun ε => ε * gt ε) x) ≤
        h * (h ^ d * (∫ x in Q, dens h C.m U C.χS (fun ε => ε * g ε) x) +
          vol * (256 * M * h ^ 2 * R₀)) := by gcongr
    have e6 : 0 ≤ (R₀ * (4096 * M) + A₂ * (4096 * M)) * h ^ 3 := by positivity
    calc h ^ (d + 2) * (∑' n, dirichlet (gn n : Pos d → ℂ)).toReal
        = h ^ d * (h ^ 2 * (∑' n, dirichlet (gn n : Pos d → ℂ)).toReal) := by ring
      _ ≤ _ := h3
      _ = h * (h ^ d * ∫ x in Q, dens h C.m U C.χS (fun ε => ε * gt ε) x) +
          h ^ d * (∫ x in Q, U x * r x) + K₁ * h ^ 4 * (h ^ d * ∫ x in Q, r x) := by
        rw [hK1]; ring
      _ ≤ h * (h ^ d * (∫ x in Q, dens h C.m U C.χS (fun ε => ε * g ε) x) +
            vol * (256 * M * h ^ 2 * R₀)) +
          h ^ d * (∫ x in Q, U x * r x) + K₁ * R₀ * vol * h ^ 3 := by gcongr
      _ ≤ _ := by
        rw [pow_succ h d]
        linarith

end Asm

end NextOrder
