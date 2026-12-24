/-
Deformed plane waves: the orbitals `g e^{2πikF}`.
-/
module

public import Determinant.Few.Cdf

/-!
# The orbitals `g(x) e^{2πikF(x_i)} v`

Here `g ∈ L²(ℝ^d)` is real with `∫ |g|² = 1`, `F` is the distribution function of the coordinate
`x_i` under `|g|² dx` and `v` is a unit vector of `ℂ^q`.  The orbitals are orthonormal
(`orthonormal_wave`), all have the density `|g|²` (`norm_wave_sq`), and a gradient constant `a²`
of `g` gives the gradient constant `2 (1 + 16 π² k²) a²` of the `k`-th orbital
(`isGradConst_waveFun`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace
open Kinetic (Pos OneBody diffSq IsGradConst)

namespace Determinant

variable {d q : ℕ} {g : Pos d → ℝ}

/-- The phase `e^{2πikF(x_i)}`. -/
def phase (g : Pos d → ℝ) (i : Fin d) (k : ℕ) (x : Pos d) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * k * cdf (law g i) (x i) : ℝ) : ℂ))

/-- The orbital `g(x) e^{2πikF(x_i)} v`. -/
def waveFun (g : Pos d → ℝ) (i : Fin d) (v : EuclideanSpace ℂ (Fin q)) (k : ℕ) (x : Pos d) :
    EuclideanSpace ℂ (Fin q) := ((g x : ℂ) * phase g i k x) • v

/-- Phases have modulus one. -/
theorem norm_phase (i : Fin d) (k : ℕ) (x : Pos d) : ‖phase g i k x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- `|e^{iα} - e^{iβ}| ≤ |α - β|`. -/
theorem norm_exp_sub_exp_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β)‖ ≤ |α - β| := by
  have h : Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β) =
      Complex.exp (Complex.I * β) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- `|g e^{2πikF} v| = |g|`. -/
theorem norm_waveFun {v : EuclideanSpace ℂ (Fin q)} (hv : ‖v‖ = 1) (i : Fin d) (k : ℕ)
    (x : Pos d) : ‖waveFun g i v k x‖ = |g x| := by
  rw [waveFun, norm_smul, norm_mul, norm_phase, hv, mul_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

section Bounds

variable (hg : MemLp g 2 volume) (h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1) {a : ℝ≥0}
  (ha : IsGradConst g ((a : ℝ≥0∞) ^ 2)) (i : Fin d) {v : EuclideanSpace ℂ (Fin q)} (hv : ‖v‖ = 1)

include hg h1 ha

/-- The phase is continuous. -/
theorem continuous_phase (k : ℕ) : Continuous (phase g i k) := by
  have h2 : Continuous fun x : Pos d => cdf (law g i) (x i) :=
    (continuous_cdf_law hg h1 ha i).comp (by fun_prop)
  unfold phase
  fun_prop

/-- The phase is Lipschitz with constant `4πka`. -/
theorem norm_phase_sub_le (k : ℕ) (x z : Pos d) :
    ‖phase g i k (x + z) - phase g i k x‖ ≤ 4 * Real.pi * k * a * ‖z‖ := by
  refine (norm_exp_sub_exp_le _ _).trans ?_
  have h2 := abs_cdf_law_sub_le hg h1 ha i ((x + z) i) (x i)
  have h3 : |(x + z) i - x i| ≤ ‖z‖ := by
    simpa using PiLp.norm_apply_le z i
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 2 * Real.pi * k * (2 * a * ‖z‖) := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

include hv

/-- The orbitals are in `L²`. -/
theorem memLp_waveFun (k : ℕ) : MemLp (waveFun g i v k) 2 volume := by
  refine hg.of_le ?_ (Eventually.of_forall fun x => (norm_waveFun hv i k x).le)
  exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
    (continuous_phase hg h1 ha i k).aestronglyMeasurable).smul_const v

/-- **The gradient constant of the `k`-th orbital** is `2 (1 + 16π²k²) a²`. -/
theorem isGradConst_waveFun (k : ℕ) : IsGradConst (waveFun g i v k)
    (ENNReal.ofReal (2 * (1 + 16 * Real.pi ^ 2 * (k : ℝ) ^ 2) * (a : ℝ) ^ 2)) := fun z => by
  set c : ℝ := 4 * Real.pi * k * a with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt (x : Pos d) : ‖waveFun g i v k (x + z) - waveFun g i v k x‖ₑ ^ 2 ≤
      2 * (‖g (x + z) - g x‖ₑ ^ 2 + (ENNReal.ofReal c * ‖z‖ₑ) ^ 2 * ‖g x‖ₑ ^ 2) := by
    rw [← mul_pow]
    refine le_trans ?_ (Kinetic.ennreal_add_sq_le _ _)
    gcongr
    have h2 : waveFun g i v k (x + z) - waveFun g i v k x =
        (((g (x + z) - g x : ℝ) : ℂ) * phase g i k (x + z)) • v +
          ((g x : ℂ) * (phase g i k (x + z) - phase g i k x)) • v := by
      rw [waveFun, waveFun, ← add_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [h2]
    refine (eNorm_add_le _ _).trans ?_
    have h3 : ‖v‖ₑ = 1 := by rw [← ofReal_norm, hv, ENNReal.ofReal_one]
    have h4 : ‖phase g i k (x + z)‖ₑ = 1 := by rw [← ofReal_norm, norm_phase, ENNReal.ofReal_one]
    have h5 (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    rw [eNorm_smul, eNorm_smul, eNorm_mul, eNorm_mul, h3, h4, h5, h5, mul_one, mul_one, mul_one,
      mul_comm ‖g x‖ₑ]
    gcongr
    rw [← ofReal_norm z, ← ENNReal.ofReal_mul hc0, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_phase_sub_le hg h1 ha i k x z)
  calc diffSq (waveFun g i v k) z
      ≤ ∫⁻ x, 2 * (‖g (x + z) - g x‖ₑ ^ 2 +
          (ENNReal.ofReal c * ‖z‖ₑ) ^ 2 * ‖g x‖ₑ ^ 2) := lintegral_mono hpt
    _ = 2 * (diffSq g z + (ENNReal.ofReal c * ‖z‖ₑ) ^ 2) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left'
          (Kinetic.aemeasurable_diff hg.aestronglyMeasurable z),
          lintegral_const_mul' _ _ (by finiteness), h1, mul_one]
        rfl
    _ ≤ 2 * (‖z‖ₑ ^ 2 * (a : ℝ≥0∞) ^ 2 + (ENNReal.ofReal c * ‖z‖ₑ) ^ 2) := by
        gcongr
        exact ha z
    _ = ‖z‖ₑ ^ 2 * (2 * ((a : ℝ≥0∞) ^ 2 + ENNReal.ofReal c ^ 2)) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow a.coe_nonneg,
          ← ENNReal.ofReal_pow hc0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have h2 (r : ℝ) : 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        rw [h2]
        congr 2
        rw [hc]
        ring

/-- The orbital as an element of `L²`. -/
def wave (k : ℕ) : OneBody d q := (memLp_waveFun hg h1 ha i hv k).toLp

/-- The orbital in `L²` is given by its function. -/
theorem coeFn_wave (k : ℕ) : wave hg h1 ha i hv k =ᵐ[volume] waveFun g i v k :=
  MemLp.coeFn_toLp _

/-- Every orbital has the density `|g|²`. -/
theorem norm_wave_sq (k : ℕ) : ∀ᵐ x, ‖wave hg h1 ha i hv k x‖ ^ 2 = g x ^ 2 := by
  filter_upwards [coeFn_wave hg h1 ha i hv k] with x hx
  rw [hx, norm_waveFun hv, sq_abs]

/-- The kinetic energy of the `k`-th orbital. -/
theorem dirichlet_wave_le (k : ℕ) : Kinetic.dirichlet (wave hg h1 ha i hv k) ≤
    ENNReal.ofReal (d * (2 * (1 + 16 * Real.pi ^ 2 * (k : ℝ) ^ 2) * (a : ℝ) ^ 2)) := by
  rw [Kinetic.dirichlet_congr (coeFn_wave hg h1 ha i hv k), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]
  exact (isGradConst_waveFun hg h1 ha i hv k).dirichlet_le (memLp_waveFun hg h1 ha i hv k)

/-- The orbitals are orthonormal. -/
theorem orthonormal_wave : Orthonormal ℂ (wave hg h1 ha i hv) := by
  rw [orthonormal_iff_ite]
  intro k l
  have h2 : ⟪wave hg h1 ha i hv k, wave hg h1 ha i hv l⟫_ℂ =
      ∫ x, ((g x ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) - k) *
        ((cdf (law g i) (x i) : ℝ) : ℂ)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_wave hg h1 ha i hv k, coeFn_wave hg h1 ha i hv l] with x h3 h4
    rw [h3, h4, waveFun, waveFun, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv, phase, phase, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h5 : (2 * Real.pi * Complex.I * ((l : ℂ) - k) * ((cdf (law g i) (x i) : ℝ) : ℂ)) =
        -Complex.I * ((2 * Real.pi * k * cdf (law g i) (x i) : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi * l * cdf (law g i) (x i) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h5, Complex.exp_add]
    push_cast
    ring
  rw [h2, integral_comp_cdf (Θ := fun s => Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) - k) *
    (s : ℂ))) hg h1 ha i (by fun_prop)]
  split_ifs with hkl
  · subst hkl
    simp
  · have h6 : ((l : ℂ) - k) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast Ne.symm hkl
    have h7 : (2 * Real.pi * Complex.I * ((l : ℂ) - k)) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero h6
    rw [integral_exp_mul_complex h7]
    have h8 : Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) - k) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(l : ℤ) - k, by push_cast; ring⟩
    rw [h8]
    simp

end Bounds

end Determinant
