/-
Sanity checks for the definitions of `Determinant/Statement.lean`.
-/
module

public import Determinant.Sanity.PC5584
public import Kinetic.Consequences

/-!
# The definitions are neither empty nor degenerate

No proof here uses `Determinant.toleranceHeadline`.

* `inner_eq`, `norm_sq_eq`, `integral_norm_sq`: the inner product of `L²(ℝ^d; ℂ^q)` and the norm of
  `ℂ^q` in coordinates; `volume_cube`: the measure on `ℝ^d` is the Lebesgue measure.
* `IsSlater.integral_eq`: a density of `N` orthonormal functions has integral `N`;
  `slaterInf_eq_top`: for every other mass the infimum is `∞`, not `0`.
* `slaterInf_ne_top`: the infimum is finite for every density of the statement.
* `exists_admissible_mass`, `exists_density_two`: such densities exist for every mass `N ≥ 1`.
* `gradCost_le_slaterInf`, `T_le_slaterInf`, `lower_bound`: the infimum is not too small.
* `dirichlet_jump`: a function with a jump has infinite energy.
* `integrable_rpow`: the integral in `B q ρ` is a true integral.
* `cTF_two`, `cTF_three`: the constant is `π` for `d = 2` and `(3/10) (6π²)^(2/3)` for `d = 3`.
* `exists_slater_of_statement`: the second statement gives back `ToleranceBound`, up to the
  uniformity of the constant in `q`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate
open Kinetic.Textbook

namespace Determinant

variable {d q N : ℕ}

/-! ## The Hilbert space and the measure -/

/-- The inner product of `L²(ℝ^d; ℂ^q)` is `∫ ∑_s conj(f_s) g_s`. -/
theorem inner_eq (f g : Lp (Cq q) 2 (volume : Measure (Rd d))) :
    ⟪f, g⟫_ℂ = ∫ x, ∑ s, conj (f x s) * g x s := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm])

/-- The norm of `ℂ^q` sums over the spin states. -/
theorem norm_sq_eq (v : Cq q) : ‖v‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 := EuclideanSpace.norm_sq_eq v

/-- `‖f‖² = ∫ |f|²` in `L²(ℝ^d; ℂ^q)`. -/
theorem integral_norm_sq (f : Lp (Cq q) 2 (volume : Measure (Rd d))) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def]
    exact integral_congr_ae (.of_forall fun x => by simp [inner_self_eq_norm_sq_to_K])
  exact_mod_cast h1

/-- The measure on `ℝ^d` is the Lebesgue measure: the unit cube has volume `1`. -/
theorem volume_cube (d : ℕ) : volume {x : Rd d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (s := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1)
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet
  have h2 : {x : Rd d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [h2, h, volume_pi_pi]
  simp

/-! ## Mass -/

/-- **Mass.**  The density of `N` orthonormal functions is integrable with integral `N`. -/
theorem IsSlater.integral_eq {ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d))} {ρ : Rd d → ℝ}
    (h : IsSlater ψ ρ) : Integrable ρ ∧ ∫ x, ρ x = N := by
  have h1 (i : Fin N) : Integrable fun x => ‖ψ i x‖ ^ 2 :=
    (Lp.memLp (ψ i)).integrable_norm_pow two_ne_zero
  refine ⟨(integrable_finsetSum _ fun i _ => h1 i).congr h.density, ?_⟩
  rw [← integral_congr_ae h.density, integral_finsetSum _ fun i _ => h1 i]
  simp [integral_norm_sq, h.orthonormal.norm_eq_one]

/-- If `∫ ρ` is not `N`, then there is no Slater determinant and the infimum is `∞`, not `0`. -/
theorem slaterInf_eq_top {ρ : Rd d → ℝ} (h : ∫ x, ρ x ≠ N) : slaterInf q N ρ = ⊤ := by
  simp only [slaterInf, iInf_eq_top]
  exact fun ψ hψ => absurd hψ.integral_eq.2 h

/-! ## Finiteness and existence -/

/-- **Finiteness**, for all `d, q, N ≥ 1` and every density of the statement.  This uses the
explicit orbitals of `exists_waves` and not the headline. -/
theorem slaterInf_ne_top (hd : 1 ≤ d) (hq : 1 ≤ q) (hN : 1 ≤ N) {ρ : Rd d → ℝ}
    {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) (hm : ∫ x, ρ x = N) : slaterInf q N ρ ≠ ⊤ := by
  obtain ⟨ψ, h1, h2⟩ := exists_waves hd hN (v := (EuclideanSpace.single ⟨0, hq⟩ 1 : Cq q))
    (by simp) h hm
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((iInf₂_le ψ h1).trans h2)

/-- The same for the second statement: `T_S[ρ] < ∞`. -/
theorem TS_ne_top (hd : 1 ≤ d) (hq : 1 ≤ q) (hN : 1 ≤ N) {ρ : Rd d → ℝ}
    {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) (hm : ∫ x, ρ x = N) :
    PC5584.TS q N ρ ≠ ⊤ := by
  rw [PC5584.TS_eq]
  exact ENNReal.mul_ne_top (by simp) (slaterInf_ne_top hd hq hN h hm)

/-- **Existence.**  In every dimension and for every `N ≥ 0` there is an admissible density of mass
`N`, a multiple of the square of a smooth function with compact support. -/
theorem exists_admissible_mass (d N : ℕ) :
    ∃ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G ∧ ∫ x, ρ x = N := by
  let f : ContDiffBump (0 : Rd d) := default
  have h := admissible_sq f.contDiff f.hasCompactSupport f.nonneg'
  have hi : Integrable fun x => f x ^ 2 := h.isH1Density.integrable
  have hc : 0 < ∫ x, f x ^ 2 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (f.continuous.pow 2) hi
      (fun x => sq_nonneg _) ?_
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
    norm_num
  refine ⟨_, _, admissible_const_mul h (c := N / ∫ x, f x ^ 2) (by positivity), ?_⟩
  rw [integral_const_mul, div_mul_cancel₀ _ hc.ne']

/-- An admissible density of mass `1` in dimension `2`, with finite `T_S`. -/
theorem exists_density_two : ∃ (ρ : Rd 2 → ℝ) (G : Fin 2 → Rd 2 → ℝ), Admissible ρ G ∧
    ∫ x, ρ x = 1 ∧ slaterInf 1 1 ρ ≠ ⊤ := by
  obtain ⟨ρ, G, h1, h2⟩ := exists_admissible_mass 2 1
  exact ⟨ρ, G, h1, by simpa using h2, slaterInf_ne_top (by simp) le_rfl le_rfl h1 h2⟩

/-- The Gaussian `exp(-|x|²)` is an admissible density, so compact support is not needed. -/
theorem admissible_gauss (d : ℕ) : Admissible (Kinetic.Consequences.gauss d)
    fun j x => -(x j) * Kinetic.Consequences.root d x := by
  have h := Kinetic.Consequences.isWeakGradient_root d
  have h1 := Kinetic.Consequences.sqrt_gauss d
  exact ⟨fun x => (Real.exp_pos _).le, h1 ▸ h.memLp, h.memLp_grad, by
    rw [h1]; exact h.integral_eq⟩

/-! ## The infimum is not too small -/

/-- A Slater determinant is a density matrix: `T(ρ) ≤` its kinetic energy. -/
theorem kineticInf_le_slaterKinetic {ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d))}
    {ρ : Rd d → ℝ} (h : IsSlater ψ ρ) : Kinetic.kineticInf q ρ ≤ slaterKinetic ψ := by
  have h1 := Kinetic.kineticInf_le_of_orbitals (l := fun _ : Fin N => (1 : ℝ))
    (fun _ => zero_le_one) (fun _ => le_rfl) Summable.of_finite h.orthonormal
    (ρ := ρ) (h.density.mono fun x hx => by
      rw [← hx]
      simpa using hasSum_fintype fun i => ‖ψ i x‖ ^ 2)
  refine h1.trans (le_of_eq ?_)
  simp only [tsum_fintype, ENNReal.ofReal_one, one_mul, slaterKinetic]
  exact Finset.sum_congr rfl fun i _ => (dirichlet_eq (Lp.memLp (ψ i))).symm

/-- `T(ρ) ≤ T_S(ρ)`: the infimum over determinants is at least that over density matrices. -/
theorem T_le_slaterInf (hd : 1 ≤ d) (hq : 1 ≤ q) {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (h : Admissible ρ G) : T q ρ ≤ slaterInf q N ρ := by
  rw [T_eq_kineticInf hd hq h.isH1Density]
  exact le_iInf₂ fun ψ hψ => kineticInf_le_slaterKinetic hψ

/-- **The leading term cannot be smaller**: `B q ρ - C ∫ |∇√ρ|² ≤ T_S(ρ)`, by the lower bound for
density matrices.  So the constant of the statement is the right one, and `slaterInf` is not small
for trivial reasons. -/
theorem lower_bound (hd : 2 ≤ d) : ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      B q ρ - C * ∑ j, ∫ x, G j x ^ 2 ≤ (slaterInf q N ρ).toReal := by
  obtain ⟨C, hC⟩ := twoSided d hd
  refine ⟨C, fun q hq N hN ρ G h hm => ?_⟩
  obtain ⟨-, -, h1⟩ := hC q hq ρ G h
  have h2 := ENNReal.toReal_mono (slaterInf_ne_top (by lia) hq hN h hm)
    (T_le_slaterInf (N := N) (by lia) hq h)
  linarith [(abs_le.1 h1).1]

/-- **Hoffmann-Ostenhof inequality**: `∫ |∇√ρ|² ≤ T_S(ρ)`. -/
theorem gradCost_le_slaterInf (ρ : Rd d → ℝ) : Kinetic.gradCost ρ ≤ slaterInf q N ρ := by
  refine le_iInf₂ fun ψ hψ => ?_
  by_cases hT : slaterKinetic ψ = ⊤
  · rw [hT]
    exact le_top
  have h1 : ∑' i, Kinetic.dirichlet (ψ i : Rd d → Cq q) = slaterKinetic ψ := by
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (dirichlet_eq (Lp.memLp (ψ i))).symm
  rw [← h1]
  refine (Kinetic.isH1Density_of_columns (hψ.density.mono fun x hx => ?_) ?_ ?_).2
  · rw [← hx]
    exact hasSum_fintype _
  · rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun i _ => by finiteness
  · rwa [h1]

/-- **A jump costs infinite energy**: the indicator function of the unit ball, with values in the
line of a vector `v ≠ 0`, has no weak gradient in `L²`. -/
theorem dirichlet_jump (hd : 1 ≤ d) {v : Cq q} (hv : v ≠ 0) :
    dirichlet ((Metric.ball (0 : Rd d) 1).indicator fun _ => v) = ⊤ := by
  have hm : MeasurableSet (Metric.ball (0 : Rd d) 1) := measurableSet_ball
  have h : MemLp ((Metric.ball (0 : Rd d) 1).indicator fun _ => v) 2 volume :=
    memLp_indicator_const 2 hm.nullMeasurableSet v (.inr measure_ball_lt_top.ne)
  rw [dirichlet_eq h, Kinetic.dirichlet_indicator_ball hd hv]

/-! ## The semiclassical term -/

/-- `∫ ρ^(1+2/d)` is a true integral for every admissible density. -/
theorem integrable_rpow (hd : 2 ≤ d) {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (h : Admissible ρ G) : Integrable fun x => ρ x ^ (1 + (2 : ℝ) / d) :=
  (mainTheorem d hd).1 ρ G h

/-- `B q ρ > 0` for a density of mass `N ≥ 1`. -/
theorem B_pos (hd : 2 ≤ d) (hq : 1 ≤ q) (hN : 1 ≤ N) {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (h : Admissible ρ G) (hm : ∫ x, ρ x = N) : 0 < B q ρ := by
  rw [← h.bulk_eq]
  refine Kinetic.Consequences.bulk_toReal_pos hd hq h.isH1Density fun h0 => ?_
  rw [integral_congr_ae h0] at hm
  simp only [Pi.zero_apply, integral_zero] at hm
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- `c_TF` is half of the constant of the project for one spin state. -/
theorem cTF_eq (d : ℕ) : PC5584.cTF d = 1 / 2 * Kinetic.tfConst d := by
  have h := PC5584.tfConst_eq_cTF d 1
  rw [tfConst_eq] at h
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  linarith

/-- In dimension `2` the constant is `π`. -/
theorem cTF_two : PC5584.cTF 2 = Real.pi := by
  rw [cTF_eq, Kinetic.tfConst_two]
  ring

/-- In dimension `3` the constant is `(3/10) (6π²)^(2/3)`. -/
theorem cTF_three : PC5584.cTF 3 = 3 / 10 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
  rw [cTF_eq, Kinetic.tfConst_three]
  ring

/-! ## The second statement gives back the statement of the project -/

/-- **Converse.**  The second statement implies the bound of `ToleranceBound` with a constant that
may depend on `q`: an infimum below the bound with `ε/2` gives a determinant below the bound with
`ε`, since `B q ρ > 0`.  So, apart from the uniformity in `q`, the project claims no more than
the informal problem. -/
theorem exists_slater_of_statement (H : PC5584.Statement) (hd : 2 ≤ d) (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
        ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
          slaterKinetic ψ ≠ ⊤ ∧
          (slaterKinetic ψ).toReal ≤ (1 + ε) * B q ρ + C * ∑ j, ∫ x, G j x ^ 2 := by
  obtain ⟨C, hC⟩ := H d hd q hq (ε / 2) (by positivity)
  refine ⟨2 * C, fun N hN ρ G h hm => ?_⟩
  set g : Rd d → Rd d := fun x => WithLp.toLp 2 fun j => G j x with hg
  have hgL : MemLp g 2 volume := MemLp.of_eval_piLp h.grad_memLp
  have h1 := hC N hN ρ (.of_forall h.nonneg) h.sqrt_memLp g hgL
    (PC5584.isWeakGradient_iff.1 h.isWeakGradient) hm
  have hc := PC5584.cTF_nonneg d
  have hB := B_pos hd hq hN h hm
  have hK : 0 ≤ (1 + ε / 2) * (q : ℝ) ^ (-(2 : ℝ) / d) * PC5584.cTF d := by positivity
  have hI : 0 ≤ ∫ x, ρ x ^ (1 + (2 : ℝ) / d) :=
    integral_nonneg fun x => Real.rpow_nonneg (h.nonneg x) _
  have hP : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h2 : ∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + (2 : ℝ) / d) =
      ENNReal.ofReal (∫ x, ρ x ^ (1 + (2 : ℝ) / d)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_rpow hd h)
      (.of_forall fun x => Real.rpow_nonneg (h.nonneg x) _)]
    exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (h.nonneg x) (by positivity)
  have h3 : ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hgL.integrable_norm_pow two_ne_zero)
      (.of_forall fun x => sq_nonneg _)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h4 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  have hS := slaterInf_ne_top (by lia) hq hN h hm
  rw [PC5584.TS_eq, h2, h3, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_toReal hS, h4, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← PC5584.sum_integral_sq_eq hgL] at h1
  have h5 : (slaterInf q N ρ).toReal < (1 + ε) * B q ρ + 2 * C * ∑ j, ∫ x, G j x ^ 2 := by
    have h6 : 0 < ε / 2 * B q ρ := by positivity
    have h7 : B q ρ = 2 * (PC5584.cTF d * (q : ℝ) ^ (-(2 : ℝ) / d)) *
        ∫ x, ρ x ^ (1 + (2 : ℝ) / d) := by rw [B, PC5584.tfConst_eq_cTF]
    simp only [hg] at h1
    rw [h7] at h6 ⊢
    linarith
  rw [← ENNReal.lt_ofReal_iff_toReal_lt hS] at h5
  obtain ⟨ψ, h8⟩ := iInf_lt_iff.1 h5
  obtain ⟨hψ, h9⟩ := iInf_lt_iff.1 h8
  exact ⟨ψ, hψ, h9.ne_top, ((ENNReal.lt_ofReal_iff_toReal_lt h9.ne_top).1 h9).le⟩

end Determinant
