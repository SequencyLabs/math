module

public import NextOrder.Defs

/-!
# Cut-offs in momentum and in energy (node A08)

* `Op.exists_cut`: for every `B ≥ 0` there is a pair `C : Cut d B`.  With `a = K² = B + 4`,
  `e = |p|²` and a smooth step function `σ` (`Real.smoothTransition`: `0` on `(-∞,0]`, `1` on
  `[1,∞)`): `m = e - (e-a)σ(e-a)` and `χ = 1 - σ(2(e-a) - 1)`.
* `Asm.psiCut K j`: the smooth functions `ψ_j(p) = σ(|p|² - K² + j + 1)`, equal to `1` for
  `|p|² ≥ K² - j` and to `0` for `|p|² ≤ K² - j - 1`.  They depend on `K` only, and the
  inequalities between `ψ_j` and `(m,χ)` hold for **every** `C : Cut d B`.
* `Asm.thetaCut`, `Asm.thetaCut₁`: the energy cut-offs `Θ` and `Θ₁` with `Θ Θ₁ = Θ₁`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos fourierMul mulFn)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ}

/-! ## The pair `(m,χ)` -/

namespace Op

private theorem contDiff_normSq (c : ℝ) : ContDiff ℝ ∞ fun p : Pos d => ‖p‖ ^ 2 + c :=
  (contDiff_norm_sq ℝ).add contDiff_const

private theorem hasCompactSupport_of_normSq {f : Pos d → ℝ} (c : ℝ)
    (h : ∀ p : Pos d, c ≤ ‖p‖ ^ 2 → f p = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) (√(max c 0))) fun p hp => ?_
  refine h p ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hp
  have h1 := Real.sq_sqrt (le_max_right c 0)
  have h2 : √(max c 0) ^ 2 ≤ ‖p‖ ^ 2 := by gcongr
  exact (le_max_left c 0).trans (h1.symm.le.trans h2)

private theorem bounded_iteratedFDeriv_add_const {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (c : ℝ) (n : ℕ) :
    ∃ C, ∀ p, ‖iteratedFDeriv ℝ n (fun p => f p + c) p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (m := n)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv n)
  refine ⟨C + |c|, fun p => ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun p => f p + c) p =
      iteratedFDeriv ℝ n f p + iteratedFDeriv ℝ n (fun _ => c) p :=
    iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt
      contDiff_const.contDiffAt
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (hC p) ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
    exact abs_nonneg c

private theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h := expNegInvGlue.pos_of_pos (x := 1 / 2) (by norm_num)
  rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  norm_num

/-- `x σ(x) ≥ 0`. -/
private theorem mul_smoothTransition_nonneg (x : ℝ) : 0 ≤ x * Real.smoothTransition x := by
  rcases le_total x 0 with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos hx, mul_zero]
  · exact mul_nonneg hx (Real.smoothTransition.nonneg x)

/-- `¼ σ(2x-1)² ≤ x σ(x)`. -/
private theorem sq_smoothTransition_le (x : ℝ) :
    1 / 4 * Real.smoothTransition (2 * x - 1) ^ 2 ≤ x * Real.smoothTransition x := by
  rcases le_total x (1 / 2) with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0)]
    simpa using mul_smoothTransition_nonneg x
  · have h1 := Real.smoothTransition.monotone hx
    rw [smoothTransition_half] at h1
    have h2 := Real.smoothTransition.le_one (2 * x - 1)
    have h3 := Real.smoothTransition.nonneg (2 * x - 1)
    nlinarith

/-- A08.  Existence of the cut-offs. -/
theorem exists_cut (d : ℕ) {B : ℝ} (hB : 0 ≤ B) : Nonempty (Cut d B) := by
  have hK : √(B + 4) ^ 2 = B + 4 := Real.sq_sqrt (by linarith)
  have hsq : ∀ {p : Pos d}, ‖p‖ ≤ √(B + 4) → ‖p‖ ^ 2 ≤ B + 4 := fun hp => by
    rw [← hK]; gcongr
  have hsq' : ∀ {p : Pos d}, √(B + 4) ≤ ‖p‖ → B + 4 ≤ ‖p‖ ^ 2 := fun hp => by
    rw [← hK]; gcongr
  -- the function `m - K²` has compact support
  set n : Pos d → ℝ := fun p => (‖p‖ ^ 2 + -(B + 4)) *
    (1 - Real.smoothTransition (‖p‖ ^ 2 + -(B + 4))) with hn
  have hn_smooth : ContDiff ℝ ∞ n := (contDiff_normSq _).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_normSq _)))
  have hn_supp : HasCompactSupport n := hasCompactSupport_of_normSq (B + 5) fun p hp => by
    rw [hn]
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]
  have hχ_smooth : ContDiff ℝ ∞ fun p : Pos d =>
      1 - Real.smoothTransition (2 * (‖p‖ ^ 2 + -(B + 4)) - 1) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_normSq _)).sub contDiff_const))
  exact ⟨{
    m := fun p => n p + (B + 4)
    χ := fun p => 1 - Real.smoothTransition (2 * (‖p‖ ^ 2 + -(B + 4)) - 1)
    K := √(B + 4)
    c₀ := 1 / 4
    c₀_pos := by norm_num
    K_pos := Real.sqrt_pos.2 (by linarith)
    gap := hK.ge
    m_smooth := hn_smooth.add contDiff_const
    m_bounded := bounded_iteratedFDeriv_add_const hn_smooth hn_supp _
    m_eq := fun p hp => by
      rw [hn]
      beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [hsq hp])]
      ring
    m_ge := fun p hp => by
      rw [hK]
      have h1 : 0 ≤ ‖p‖ ^ 2 + -(B + 4) := by linarith [hsq' hp]
      have h2 := Real.smoothTransition.le_one (‖p‖ ^ 2 + -(B + 4))
      have h3 : 0 ≤ n p := mul_nonneg h1 (by linarith)
      linarith
    χ_smooth := hχ_smooth
    χ_compact := hasCompactSupport_of_normSq (B + 5) fun p hp => by
      rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    χ_mem := fun p => ⟨by linarith [Real.smoothTransition.le_one (2 * (‖p‖ ^ 2 + -(B + 4)) - 1)],
      by linarith [Real.smoothTransition.nonneg (2 * (‖p‖ ^ 2 + -(B + 4)) - 1)]⟩
    χ_eq := fun p hp => by
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [hsq hp]), sub_zero]
    absorb := fun p => by
      have h := sq_smoothTransition_le (‖p‖ ^ 2 + -(B + 4))
      have h2 : n p = (‖p‖ ^ 2 + -(B + 4)) - (‖p‖ ^ 2 + -(B + 4)) *
        Real.smoothTransition (‖p‖ ^ 2 + -(B + 4)) := by rw [hn]; ring
      rw [h2]
      linarith }⟩

end Op

/-! ## The cut-offs `ψ_j` in momentum -/

namespace Asm

/-- `ψ_j(p) = σ(|p|² - K² + j + 1)`: smooth, `1` for `|p|² ≥ K² - j`, and `0` for
`|p|² ≤ K² - j - 1`. -/
def psiCut (K : ℝ) (j : ℕ) (p : Pos d) : ℝ := Real.smoothTransition (‖p‖ ^ 2 - K ^ 2 + j + 1)

variable {K : ℝ} {j : ℕ} {p : Pos d}

theorem psiCut_nonneg (K : ℝ) (j : ℕ) (p : Pos d) : 0 ≤ psiCut K j p :=
  Real.smoothTransition.nonneg _

theorem psiCut_le_one (K : ℝ) (j : ℕ) (p : Pos d) : psiCut K j p ≤ 1 :=
  Real.smoothTransition.le_one _

theorem psiCut_eq_one (h : K ^ 2 - j ≤ ‖p‖ ^ 2) : psiCut K j p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem psiCut_eq_zero (h : ‖p‖ ^ 2 ≤ K ^ 2 - j - 1) : psiCut K j p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem lt_of_psiCut_ne_zero (h : psiCut K j p ≠ 0) : K ^ 2 - j - 1 < ‖p‖ ^ 2 :=
  not_le.1 fun h' => h (psiCut_eq_zero h')

theorem lt_of_psiCut_ne_one (h : psiCut K j p ≠ 1) : ‖p‖ ^ 2 < K ^ 2 - j :=
  not_le.1 fun h' => h (psiCut_eq_one h')

theorem contDiff_psiCut (K : ℝ) (j : ℕ) : ContDiff ℝ ∞ (psiCut K j : Pos d → ℝ) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_norm_sq ℝ).sub contDiff_const).add contDiff_const).add contDiff_const)

/-- `1 - ψ_j` is smooth. -/
theorem contDiff_one_sub_psiCut (K : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ fun p : Pos d => 1 - psiCut K j p :=
  contDiff_const.sub (contDiff_psiCut K j)

/-- `1 - ψ_j` has compact support. -/
theorem hasCompactSupport_one_sub_psiCut (K : ℝ) (j : ℕ) :
    HasCompactSupport fun p : Pos d => 1 - psiCut K j p :=
  Op.hasCompactSupport_of_normSq (K ^ 2 - j) fun p hp => by rw [psiCut_eq_one hp, sub_self]

/-- `ψ_j ψ_{j+1} = ψ_j`. -/
theorem psiCut_mul_succ (K : ℝ) (j : ℕ) (p : Pos d) :
    psiCut K j p * psiCut K (j + 1) p = psiCut K j p := by
  by_cases h : psiCut K j p = 0
  · rw [h, zero_mul]
  · have := lt_of_psiCut_ne_zero h
    rw [psiCut_eq_one (j := j + 1) (by push_cast; linarith), mul_one]

/-- `ψ_j (1 - ψ_{j+1}) = 0`. -/
theorem psiCut_mul_one_sub_succ (K : ℝ) (j : ℕ) (p : Pos d) :
    psiCut K j p * (1 - psiCut K (j + 1) p) = 0 := by
  rw [mul_sub, psiCut_mul_succ, mul_one, sub_self]

/-- `ψ_j` is constant, equal to `0`, near every point where `ψ_{j+1} ≠ 1`. -/
theorem psiCut_eventuallyEq_zero (h : psiCut K (j + 1) p ≠ 1) : psiCut K j =ᶠ[𝓝 p] fun _ => 0 := by
  have h1 := lt_of_psiCut_ne_one h
  push_cast at h1
  have h2 : ∀ᶠ q : Pos d in 𝓝 p, ‖q‖ ^ 2 < K ^ 2 - (j + 1) :=
    (by fun_prop : Continuous fun q : Pos d => ‖q‖ ^ 2).continuousAt.eventually_lt
      continuousAt_const h1
  filter_upwards [h2] with q hq
  exact psiCut_eq_zero (by linarith)

theorem fderiv_psiCut_eq_zero (h : psiCut K (j + 1) p ≠ 1) : fderiv ℝ (psiCut K j) p = 0 := by
  rw [(psiCut_eventuallyEq_zero h).fderiv_eq, fderiv_fun_const]

/-! ### `ψ_j` and a pair `(m,χ)` -/

variable {B : ℝ} (C : Cut d B)
include C

/-- `m = |p|²` in the ball and `m ≥ K²` outside, so `min(|p|²,K²) ≤ m(p)`. -/
theorem cut_min_le_m (p : Pos d) : min (‖p‖ ^ 2) (C.K ^ 2) ≤ C.m p := by
  rcases le_total ‖p‖ C.K with h | h
  · rw [C.m_eq p h]; exact min_le_left _ _
  · exact (min_le_right _ _).trans (C.m_ge p h)

theorem cut_m_nonneg (p : Pos d) : 0 ≤ C.m p :=
  (le_min (sq_nonneg _) (sq_nonneg _)).trans (cut_min_le_m C p)

theorem cut_m_le_normSq (p : Pos d) : C.m p ≤ ‖p‖ ^ 2 := by
  have h1 := C.absorb p
  have h2 : 0 ≤ C.c₀ * (1 - C.χ p) ^ 2 := mul_nonneg C.c₀_pos.le (sq_nonneg _)
  linarith

/-- `m > K² - j - 1` on the support of `ψ_j`. -/
theorem lt_m_of_psiCut_ne_zero (h : psiCut C.K j p ≠ 0) : C.K ^ 2 - j - 1 < C.m p := by
  have h1 := lt_of_psiCut_ne_zero h
  have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
  exact (lt_min h1 (by linarith)).trans_le (cut_min_le_m C p)

/-- `m ≥ B + 1` on the support of `ψ_j`, `j ≤ 2`. -/
theorem le_m_of_psiCut_ne_zero (hj : j ≤ 2) (h : psiCut C.K j p ≠ 0) : B + 1 ≤ C.m p := by
  have h1 := lt_m_of_psiCut_ne_zero C h
  have h2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  linarith [C.gap]

/-- `(B+1) ψ_j² ≤ m ψ_j²` for `j ≤ 2`. -/
theorem mul_psiCut_sq_le (hj : j ≤ 2) (p : Pos d) :
    (B + 1) * psiCut C.K j p ^ 2 ≤ C.m p * psiCut C.K j p ^ 2 := by
  by_cases h : psiCut C.K j p = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (le_m_of_psiCut_ne_zero C hj h) (sq_nonneg _)

/-- `ψ_j = 1` outside the ball of radius `K`. -/
theorem psiCut_eq_one_of_le (j : ℕ) (h : C.K ≤ ‖p‖) : psiCut C.K j p = 1 := by
  refine psiCut_eq_one ?_
  have h1 : C.K ^ 2 ≤ ‖p‖ ^ 2 := by have := C.K_pos.le; gcongr
  have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

/-- `ψ_j = 1` where `χ ≠ 1`: `(1-χ) ψ_j = 1 - χ`. -/
theorem one_sub_chi_mul_psiCut (j : ℕ) (p : Pos d) :
    (1 - C.χ p) * psiCut C.K j p = 1 - C.χ p := by
  rcases le_total ‖p‖ C.K with h | h
  · rw [C.χ_eq p h, sub_self, zero_mul]
  · rw [psiCut_eq_one_of_le C j h, mul_one]

/-- `1 - χ² ≤ ψ_j²`. -/
theorem one_sub_chi_sq_le (j : ℕ) (p : Pos d) : 1 - C.χ p ^ 2 ≤ psiCut C.K j p ^ 2 := by
  rcases le_total ‖p‖ C.K with h | h
  · rw [C.χ_eq p h]
    linarith [sq_nonneg (psiCut C.K j p)]
  · rw [psiCut_eq_one_of_le C j h]
    linarith [sq_nonneg (C.χ p)]

/-- `|p|² χ² ≤ m + A ψ_0²`, with a constant `A` that depends on the pair `(m,χ)` only. -/
theorem exists_normSq_mul_chi_sq_le : ∃ A, 0 ≤ A ∧ ∀ p : Pos d,
    ‖p‖ ^ 2 * C.χ p ^ 2 ≤ C.m p + A * psiCut C.K 0 p ^ 2 := by
  have hc : Continuous fun p : Pos d => ‖p‖ ^ 2 * C.χ p ^ 2 :=
    (continuous_norm.pow 2).mul (C.χ_smooth.continuous.pow 2)
  obtain ⟨A, hA⟩ := hc.bounded_above_of_compact_support
    ((C.χ_compact.comp_left (g := fun x : ℝ => x ^ 2) (by simp)).mul_left)
  refine ⟨|A|, abs_nonneg A, fun p => ?_⟩
  rcases le_total ‖p‖ C.K with h | h
  · rw [C.m_eq p h, C.χ_eq p h, one_pow, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [psiCut_eq_one_of_le C 0 h, one_pow, mul_one]
    have h1 := (le_abs_self _).trans ((hA p).trans (le_abs_self A))
    linarith [cut_m_nonneg C p]

omit C

/-! ## The cut-offs `Θ`, `Θ₁` in energy -/

/-- `Θ(E) = 1 - σ(8E - 1)`: `1` for `E ≤ 1/8`, `0` for `E ≥ 1/4`. -/
def thetaCut (E : ℝ) : ℝ := 1 - Real.smoothTransition (8 * E - 1)

/-- `Θ₁(E) = 1 - σ(16E - 1)`: `1` for `E ≤ 1/16`, `0` for `E ≥ 1/8`. -/
def thetaCut₁ (E : ℝ) : ℝ := 1 - Real.smoothTransition (16 * E - 1)

variable {E : ℝ}

theorem contDiff_thetaCut : ContDiff ℝ ∞ thetaCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_thetaCut₁ : ContDiff ℝ ∞ thetaCut₁ :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem continuous_thetaCut : Continuous thetaCut := contDiff_thetaCut.continuous

theorem continuous_thetaCut₁ : Continuous thetaCut₁ := contDiff_thetaCut₁.continuous

theorem thetaCut_mem (E : ℝ) : thetaCut E ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem thetaCut₁_mem (E : ℝ) : thetaCut₁ E ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem thetaCut_eq_one (h : E ≤ 1 / 8) : thetaCut E = 1 := by
  rw [thetaCut, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem thetaCut_eq_zero (h : 1 / 4 ≤ E) : thetaCut E = 0 := by
  rw [thetaCut, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem thetaCut₁_eq_one (h : E ≤ 1 / 16) : thetaCut₁ E = 1 := by
  rw [thetaCut₁, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem thetaCut₁_eq_zero (h : 1 / 8 ≤ E) : thetaCut₁ E = 0 := by
  rw [thetaCut₁, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- `Θ Θ₁ = Θ₁`. -/
theorem thetaCut_mul_thetaCut₁ (E : ℝ) : thetaCut E * thetaCut₁ E = thetaCut₁ E := by
  rcases le_total E (1 / 8) with h | h
  · rw [thetaCut_eq_one h, one_mul]
  · rw [thetaCut₁_eq_zero h, mul_zero]

end Asm

end NextOrder
