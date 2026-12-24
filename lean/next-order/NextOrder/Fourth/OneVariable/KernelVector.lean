module

public import NextOrder.Fourth.OneVariable.GreenKernel
public import NextOrder.Fourth.OneVariable.Diagonal
public import NextOrder.Fourth.OneVariable.PointEvaluation
public import NextOrder.Assembly.Calculus

/-!
# The vector `G(x,·)` in terms of the resolvent

`Dat.vec_eq`: the vector `g = G(x,·)` satisfies `g + (-h²∂²+k)⁻¹(Q-k)g = (-h²∂²+k)⁻¹δ_x`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform
open Kinetic (fourierMul mulFn)
open scoped InnerProductSpace ComplexConjugate Real ENNReal SchwartzMap Laplacian ContDiff

namespace NextOrder.Fourth.OV

namespace Dat
variable {h β c C : ℝ} {γ γ1 γ2 : ℝ → ℂ}

/-- The complex conjugate data. -/
theorem conjD (D : Dat h β c C γ γ1 γ2) : Dat h β c C (fun x => conj (γ x)) (fun x => conj (γ1 x))
    (fun x => conj (γ2 x)) where
  h_pos := D.h_pos
  β_pos := D.β_pos
  c_pos := D.c_pos
  d1 x := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (D.d1 x))
  d2 x := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (D.d2 x))
  cont := continuous_conj.comp D.cont
  lower x := by rw [norm_conj]; exact D.lower x
  upper x := by rw [norm_conj]; exact D.upper x
  upper1 x := by rw [norm_conj]; exact D.upper1 x
  upper2 x := by rw [norm_conj]; exact D.upper2 x
  re x := by rw [← map_inv₀, conj_re]; exact D.re x

theorem ker_conj (D : Dat h β c C γ γ1 γ2) (x y : ℝ) :
    ker h (fun x => conj (γ x)) x y = conj (ker h γ x y) := by
  have h1 (x : ℝ) : rt (fun x => conj (γ x)) x = conj (rt γ x) := by
    have h0 : (γ x).arg ≠ π := slitPlane_arg_ne_pi (D.slit x)
    have h2 : conj (1/2 : ℂ) = 1/2 := by simp [Complex.conj_ofNat]
    rw [rt, rt, conj_cpow _ _ h0, h2]
  have h2 (x : ℝ) : PP (fun x => conj (γ x)) x = conj (PP γ x) := by
    rw [PP, PP, ← intervalIntegral.intervalIntegral_conj]; simp
  have h3 (x : ℝ) : up h (fun x => conj (γ x)) x = conj (up h γ x) := by
    rw [up, up, h1, h2, map_mul, ← exp_conj]; simp
  have h4 (x : ℝ) : um h (fun x => conj (γ x)) x = conj (um h γ x) := by
    rw [um, um, h1, h2, map_mul, ← exp_conj]; simp
  rw [ker, ker]
  split_ifs <;> simp [h3, h4, Complex.conj_ofNat]

theorem QN_conj (h : ℝ) (γ γ1 γ2 : ℝ → ℂ) (x : ℝ) :
    QN h (fun x => conj (γ x)) (fun x => conj (γ1 x)) (fun x => conj (γ2 x)) x =
      conj (QN h γ γ1 γ2 x) := by
  have h2 : conj (2:ℂ) = 2 := Complex.conj_ofNat 2
  have h4 : conj (4:ℂ) = 4 := Complex.conj_ofNat 4
  simp [QN, h2, h4]

variable (D : Dat h β c C γ γ1 γ2)
include D

theorem memLp_ker (x : ℝ) : MemLp (ker h γ x) 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq_norm (D.continuous_ker x).aestronglyMeasurable).2
    (D.integral_ker_sq x).1

/-- `G(x,·)` as a vector. -/
def vec (x : ℝ) : LR := (D.memLp_ker x).toLp

theorem norm_vec_sq (x : ℝ) : ‖D.vec x‖ ^ 2 ≤ C^2 / (4 * h * β) := by
  rw [Kinetic.norm_sq_eq_integral]
  refine le_trans (le_of_eq ?_) (D.integral_ker_sq x).2
  refine integral_congr_ae ?_
  filter_upwards [(D.memLp_ker x).coeFn_toLp] with y hy
  rw [vec, hy]

theorem norm_vec_sub_sq {x x' : ℝ} (h1 : x ≤ x') (h2 : x' ≤ x + h) : ‖D.vec x' - D.vec x‖ ^ 2 ≤
    ((C/c + 1/(c*h)) * (C/(2*h)) * Real.exp β * (x' - x))^2 * (h/β) := by
  rw [Kinetic.norm_sq_eq_integral]
  refine le_trans (le_of_eq ?_) (D.integral_ker_sub_sq h1 h2)
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (D.vec x') (D.vec x), (D.memLp_ker x).coeFn_toLp,
    (D.memLp_ker x').coeFn_toLp] with y a1 a2 a3
  rw [a1, Pi.sub_apply, vec, vec, a2, a3]

/-- The Lipschitz constant. -/
theorem norm_vec_sub_le {x x' : ℝ} (hd : |x' - x| ≤ h) : ‖D.vec x' - D.vec x‖ ≤
    (C/c + 1/(c*h)) * (C/(2*h)) * Real.exp β * √(h/β) * |x' - x| := by
  have hh := D.h_pos; have hβ := D.β_pos; have hc := D.c_pos; have hC := D.hC
  wlog hx : x ≤ x' generalizing x x'
  · rw [← norm_neg, neg_sub, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (not_le.1 hx).le
  rw [abs_of_nonneg (by linarith)] at hd ⊢
  have h1 := D.norm_vec_sub_sq hx (by linarith)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by
    have : 0 ≤ x' - x := by linarith
    positivity) two_ne_zero).1 (h1.trans_eq ?_)
  have hs : √(h/β)^2 = h/β := Real.sq_sqrt (by positivity)
  calc _ = ((C/c + 1/(c*h)) * (C/(2*h)) * Real.exp β * (x' - x))^2 * √(h/β)^2 := by rw [hs]
    _ = _ := by ring

theorem continuous_vec : Continuous D.vec := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  have hh := D.h_pos; have hβ := D.β_pos; have hc := D.c_pos; have hC := D.hC
  set K := (C/c + 1/(c*h)) * (C/(2*h)) * Real.exp β * √(h/β) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min h (ε/(K+1)), by positivity, fun x' hx' => ?_⟩
  rw [Real.dist_eq] at hx'
  rw [dist_eq_norm]
  refine (D.norm_vec_sub_le (hx'.le.trans (min_le_left _ _))).trans_lt ?_
  have h2 := hx'.trans_le (min_le_right h (ε/(K+1)))
  calc K * |x' - x| ≤ (K+1) * |x' - x| := by gcongr; linarith
    _ < (K+1) * (ε/(K+1)) := by gcongr
    _ = ε := by field_simp

omit D in
theorem schwartz_data (φ : 𝓢(ℝ, ℂ)) : ∃ M, (∀ x, HasDerivAt φ (deriv φ x) x) ∧
    (∀ x, HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x) ∧ Continuous (iteratedDeriv 2 φ) ∧
    (∀ x, ‖φ x‖ ≤ M) ∧ (∀ x, ‖deriv φ x‖ ≤ M) ∧ ∀ x, ‖iteratedDeriv 2 φ x‖ ≤ M := by
  have hs : ContDiff ℝ ∞ φ := φ.smooth'
  obtain ⟨C0, -, h0⟩ := φ.decay 0 0
  obtain ⟨C1, -, h1⟩ := φ.decay 0 1
  obtain ⟨C2, -, h2⟩ := φ.decay 0 2
  refine ⟨max C0 (max C1 C2), fun x => (hs.differentiable (by simp) x).hasDerivAt, fun x => ?_,
    hs.continuous_iteratedDeriv 2 (by simp), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := (hs.differentiable_iteratedDeriv 1 (by simp) x).hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_one] at this
    exact this
  · refine le_trans ?_ (le_max_left _ _)
    have := h0 x
    simpa using this
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have := h1 x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this
    simpa using this
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    have := h2 x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at this
    simpa using this

/-- **The vector identity**: `g + (−h²∂²+k)⁻¹ (Q - k) g = e⁰`, for `g = G(x,·)`. -/
theorem vec_eq {k : ℝ} (hk : 0 < k) {m : ℝ → ℂ} (hm : Continuous m)
    (hmb : ∃ K, ∀ x, ‖m x‖ ≤ K) (hQ : ∀ x, QN h γ γ1 γ2 x = k + m x) (x : ℝ) :
    D.vec x + fourierMul (fun t => (a0 h k t : ℂ)) (mulFn m (D.vec x)) =
      Kinetic.shift x (symL fun t => (a0 h k t : ℂ)) := by
  obtain ⟨K, hK⟩ := hmb
  have hmL : MemLp m ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hm.aestronglyMeasurable K (.of_forall hK)
  refine ext_inner_right ℂ fun u => ?_
  have c1 : Continuous fun u : LR => ⟪D.vec x + fourierMul (fun t => (a0 h k t : ℂ))
      (mulFn m (D.vec x)), u⟫_ℂ := continuous_const.inner continuous_id
  have c2 : Continuous fun u : LR => ⟪Kinetic.shift x (symL fun t => (a0 h k t : ℂ)), u⟫_ℂ :=
    continuous_const.inner continuous_id
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).equalizer c1 c2 (funext fun ψ => ?_)) u
  change ⟪D.vec x + fourierMul (fun t => (a0 h k t : ℂ)) (mulFn m (D.vec x)), ψ.toLp 2⟫_ℂ =
    ⟪Kinetic.shift x (symL fun t => (a0 h k t : ℂ)), ψ.toLp 2⟫_ℂ
  set φ := phi h k ψ with hφ
  rw [inner_shift_symL (memLp_two_a0 D.h_pos hk) φ ψ (fourier_phi hk ψ), inner_add_left]
  have e1 : ⟪fourierMul (fun t => (a0 h k t : ℂ)) (mulFn m (D.vec x)), ψ.toLp 2⟫_ℂ =
      ⟪D.vec x, mulFn (fun t => conj (m t)) (φ.toLp 2)⟫_ℂ := by
    rw [Kinetic.inner_fourierMul_left, Kinetic.inner_mulFn_left]
    congr 2
    rw [← fourierMul_schwartz (memLp_top_a0 hk) (fourier_phi hk ψ)]
    congr 2
    funext t; simp
  rw [e1, ← inner_add_right, L2.inner_def]
  obtain ⟨M, d1, d2, cf, b0, b1, b2⟩ := schwartz_data φ
  rw [← D.conjD.integral_ker d1 d2 cf b0 b1 b2 x]
  refine integral_congr_ae ?_
  have hmc : MemLp (fun t => conj (m t)) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound (continuous_conj.comp hm).aestronglyMeasurable K
      (.of_forall fun t => by rw [norm_conj]; exact hK t)
  filter_upwards [(D.memLp_ker x).coeFn_toLp, Kinetic.mulFn_ae hmc (φ.toLp 2),
    Lp.coeFn_add (ψ.toLp 2) (mulFn (fun t => conj (m t)) (φ.toLp 2)),
    SchwartzMap.coeFn_toLp ψ (p := 2) two_ne_zero volume,
    SchwartzMap.coeFn_toLp φ (p := 2) two_ne_zero volume] with y a1 a2 a3 a4 a5
  rw [a3, Pi.add_apply, a2, a4, a5, vec, a1, RCLike.inner_apply, D.ker_conj, QN_conj, hQ,
    ← phi_eq hk ψ y, smul_eq_mul]
  simp only [map_add, conj_ofReal]
  rw [← hφ]; ring

end Dat

end NextOrder.Fourth.OV
