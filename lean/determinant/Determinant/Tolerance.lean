/-
The bound with a tolerance for Slater determinants.
-/
module

public import Determinant.Core
public import Determinant.Source
public import Determinant.Spin

/-!
# The bound with a tolerance

`toleranceHeadline`: in every dimension `d ≥ 2` and for every `ε > 0` the least kinetic energy of
Slater determinants with density `ρ` is at most `(1 + ε) B q ρ + C ∫ |∇√ρ|²`, where `C` depends on
`d` and `ε` only.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

section Admissible

variable {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}

theorem admissible_integrable (h : Admissible ρ G) : Integrable ρ := by
  have h1 := h.sqrt_memLp.integrable_sq
  exact h1.congr (.of_forall fun x => Real.sq_sqrt (h.nonneg x))

theorem admissible_dirichlet_sqrt_le (h : Admissible ρ G) :
    dirichlet (fun x => √(ρ x)) ≤ ENNReal.ofReal (∑ j, ∫ x, G j x ^ 2) := by
  refine (iInf₂_le_of_le G h.grad_memLp (iInf_le _ h.isWeakGradient)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (h.grad_memLp j).integrable_sq
    (.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- An admissible density has a measurable admissible representative. -/
theorem admissible_exists_measurable (h : Admissible ρ G) :
    ∃ ρ' : Rd d → ℝ, Measurable ρ' ∧ Admissible ρ' G ∧ ρ' =ᵐ[volume] ρ := by
  have hm := h.sqrt_memLp.aestronglyMeasurable
  set g := hm.mk _ with hg
  have hgm : Measurable g := hm.stronglyMeasurable_mk.measurable
  have h1 : (fun x => √(g x ^ 2)) =ᵐ[volume] fun x => √(ρ x) := by
    filter_upwards [hm.ae_eq_mk] with x hx
    rw [Real.sqrt_sq_eq_abs, hg, ← hx, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨fun x => g x ^ 2, hgm.pow_const 2, ⟨fun x => sq_nonneg _,
    (memLp_congr_ae h1).2 h.sqrt_memLp, h.grad_memLp, fun j φ hφ hc => ?_⟩, ?_⟩
  · rw [← h.isWeakGradient j φ hφ hc]
    exact integral_congr_ae (h1.mono fun x hx => by simp only [hx])
  · filter_upwards [hm.ae_eq_mk] with x hx
    rw [hg, ← hx, Real.sq_sqrt (h.nonneg x)]

end Admissible

/-- The loss from the factor `1 - 2σ` is small. -/
theorem exists_sigma (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 4 ∧ (1 - 2 * σ) ^ (-(2 : ℝ) / d) ≤ 1 + ε := by
  have h1 : Tendsto (fun σ : ℝ => (1 - 2 * σ) ^ (-(2 : ℝ) / d)) (𝓝[>] 0) (𝓝 1) := by
    have h2 : ContinuousAt (fun σ : ℝ => (1 - 2 * σ) ^ (-(2 : ℝ) / d)) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (.inl (by norm_num))
    have h3 := h2.tendsto
    simp only [mul_zero, sub_zero, Real.one_rpow] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ≤ 1 / 4 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  obtain ⟨σ, ⟨h5, h6⟩, h7⟩ := ((h1.eventually_le_const (by linarith : (1 : ℝ) < 1 + ε)).and h4
    |>.and self_mem_nhdsWithin).exists
  exact ⟨σ, h7, h6, h5⟩

/-- The two fields of a density of large mass, combined to a Slater determinant. -/
theorem exists_slater_large {ζ δ c₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1 / 8) (hζδ : ζ ≤ c₀ * δ / 4) {N : ℕ} {ρ : Rd d → ℝ} (hρ : Measurable ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (hs : MemLp (fun x => √(ρ x)) 2 volume) (hint : Integrable ρ)
    (hmass : ∫ x, ρ x = N) {v : Rd d → Vec N} (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ = 1)
    (hvg : ∀ a : Vec N, |∫ x, ⟪a, v x⟫_ℝ ^ 2 ∂dens ρ - ‖a‖ ^ 2| ≤ 4 * ζ * ‖a‖ ^ 2) {E : ℝ≥0∞}
    (hstep : (∀ b : Vec N, 1 / 2 * ‖b‖ ^ 2 ≤ ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂dens ρ) →
      (∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂dens ρ ≤ 2 * ‖b‖ ^ 2) →
      ∀ D : Vec N →L[ℝ] Vec N, (∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ) →
      LinearMap.trace ℝ (Vec N) (D : Vec N →ₗ[ℝ] Vec N) = N → ‖D - 1‖ ≤ c₀ →
      ∃ y : Rd d → Vec N, Measurable y ∧ (∀ x, ‖y x‖ = 1) ∧
        (∀ a b : Vec N, ∫ x, ⟪a, y x⟫_ℝ * ⟪b, y x⟫_ℝ ∂dens ρ = ⟪a, D b⟫_ℝ) ∧
        (∀ a b : Vec N, ∫ x, ⟪a, y x⟫_ℝ * ⟪b, v x⟫_ℝ ∂dens ρ = 0) ∧
        energy (fun x => √(ρ x) • y x) ≤ E) :
    ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ ENNReal.ofReal (1 - δ) * energy (fun x => √(ρ x) • v x) +
        ENNReal.ofReal δ * E := by
  have := isFiniteMeasure_dens hint
  set M : Vec N →L[ℝ] Vec N := gramOp (dens ρ) v with hM
  have hMi (a b : Vec N) := inner_gramOp (μ := dens ρ) hv hv1 a b
  set D : Vec N →L[ℝ] Vec N := δ⁻¹ • (1 - (1 - δ) • M) with hD
  have hDi (a b : Vec N) : ⟪a, D b⟫_ℝ = δ⁻¹ * (⟪a, b⟫_ℝ - (1 - δ) * ⟪a, M b⟫_ℝ) := by
    simp [hD, inner_smul_right, inner_sub_right]
  have hMs := gramOp_symm (μ := dens ρ) hv hv1
  have hDs (a b : Vec N) : ⟪D a, b⟫_ℝ = ⟪a, D b⟫_ℝ := by
    rw [real_inner_comm, hDi, hDi, real_inner_comm b a, hM, ← hMs a b,
      real_inner_comm (gramOp (dens ρ) v a) b]
  have hDtr : LinearMap.trace ℝ (Vec N) (D : Vec N →ₗ[ℝ] Vec N) = N := by
    have h1 : (D : Vec N →ₗ[ℝ] Vec N) =
        δ⁻¹ • (LinearMap.id - (1 - δ) • (M : Vec N →ₗ[ℝ] Vec N)) := by ext x; simp [hD]
    rw [h1, map_smul, map_sub, map_smul, trace_gramOp hv hv1, dens_real_univ hρ h0, hmass,
      LinearMap.trace_id]
    simp
    field_simp
    ring
  have hDc : ‖D - 1‖ ≤ c₀ := by
    have hc : 0 ≤ c₀ := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hδ (neg_pos.2 hc)]
    refine norm_le_of_quadratic (fun a b => ?_) hc fun a => ?_
    · change ⟪D a - a, b⟫_ℝ = ⟪a, D b - b⟫_ℝ
      rw [inner_sub_left, inner_sub_right, hDs]
    · have h2 : ⟪a, (D - 1) a⟫_ℝ = -(δ⁻¹ * (1 - δ)) * (⟪a, M a⟫_ℝ - ‖a‖ ^ 2) := by
        change ⟪a, D a - a⟫_ℝ = _
        rw [inner_sub_right, hDi, real_inner_self_eq_norm_sq]
        field_simp
        ring
      have h3 : ⟪a, M a⟫_ℝ = ∫ x, ⟪a, v x⟫_ℝ ^ 2 ∂dens ρ := by simp_rw [hM, hMi, sq]
      have h4 : 0 ≤ δ⁻¹ * (1 - δ) := mul_nonneg (by positivity) (by linarith)
      rw [h2, abs_mul, abs_neg, abs_of_nonneg h4, h3]
      refine (mul_le_mul_of_nonneg_left (hvg a) h4).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h5 : δ⁻¹ * (1 - δ) * (4 * ζ) ≤ δ⁻¹ * (4 * ζ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_of_le_one_right (by positivity) (by linarith)
      refine h5.trans ?_
      rw [inv_mul_le_iff₀ hδ]
      linarith
  have hvb (b : Vec N) := abs_le.1 (hvg b)
  obtain ⟨y, hy, hy1, hyg, hyc, hyE⟩ := hstep
    (fun b => by nlinarith [(hvb b).1, sq_nonneg ‖b‖])
    (fun b => by nlinarith [(hvb b).2, sq_nonneg ‖b‖]) D hDs hDtr hDc
  have hs2 : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have ht2 : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hcomp {f g : Rd d → Vec N} (j k : Fin N) :
      ∫ x, (√(ρ x) • f x) j * (√(ρ x) • g x) k =
        ∫ x, ⟪(EuclideanSpace.single j 1 : Vec N), f x⟫_ℝ *
          ⟪(EuclideanSpace.single k 1 : Vec N), g x⟫_ℝ ∂dens ρ := by
    rw [← integral_smul_components hρ h0]
    simp_rw [inner_single_one]
  obtain ⟨ψ, hψ, hψE⟩ := exists_slater_of_fields (s := √(1 - δ)) (t := √δ) (ρ := ρ)
    (memLp_sqrt_smul hs hv hv1) (memLp_sqrt_smul hs hy hy1) (.of_forall fun x => by
      rw [norm_sqrt_smul hv1, norm_sqrt_smul hy1, Real.sq_sqrt (h0 x), hs2, ht2]; ring)
    (fun j k => by
      rw [hcomp, hcomp, hyg, ← hMi, hDi, hs2, ht2, ← hM, inner_single_one, ← mul_assoc,
        mul_inv_cancel₀ hδ.ne', one_mul, add_sub_cancel, EuclideanSpace.inner_single_left,
        PiLp.single_apply]
      simp)
    (fun j k => by
      rw [hcomp, hcomp, hyc]
      exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans (hyc _ _))
  refine ⟨ψ, hψ, hψE.trans ?_⟩
  rw [hs2, ht2]
  gcongr

/-- Arithmetic for the first field. -/
theorem first_arith {ε ζ s b p CS C₁ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1 / 8) (hζε : ζ ≤ ε / 64) (hs : 0 ≤ s) (hsε : s ≤ 1 + ε / 8) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hCS : 0 ≤ CS) (hC₁ : 0 ≤ C₁) :
    (1 - 2 * ζ)⁻¹ * ((1 + ζ) * (s * b + CS * p) + C₁ * p) ≤
      (1 + ε / 8) ^ 2 * b + (2 * CS + 2 * C₁) * p := by
  have h4 : (1 - 2 * ζ)⁻¹ * (1 + ζ) ≤ 1 + ε / 8 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    nlinarith
  have h5 : (1 - 2 * ζ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h6 : (1 - 2 * ζ)⁻¹ * (1 + ζ) * (s * b) ≤ (1 + ε / 8) * ((1 + ε / 8) * b) := by gcongr
  have h7 : (1 - 2 * ζ)⁻¹ * (1 + ζ) * (CS * p) ≤ 2 * (CS * p) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  have h8 : (1 - 2 * ζ)⁻¹ * (C₁ * p) ≤ 2 * (C₁ * p) := by gcongr
  calc (1 - 2 * ζ)⁻¹ * ((1 + ζ) * (s * b + CS * p) + C₁ * p)
      = (1 - 2 * ζ)⁻¹ * (1 + ζ) * (s * b) + (1 - 2 * ζ)⁻¹ * (1 + ζ) * (CS * p) +
        (1 - 2 * ζ)⁻¹ * (C₁ * p) := by ring
    _ ≤ (1 + ε / 8) * ((1 + ε / 8) * b) + 2 * (CS * p) + 2 * (C₁ * p) := by gcongr
    _ = _ := by ring

/-- Arithmetic for the final energy. -/
theorem final_arith {ε ε₀ δ a b p CS CV C₂ X : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεε : ε ≤ ε₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : 0 ≤ b) (hp : 0 ≤ p) (hCS : 0 ≤ CS)
    (hCV : 0 ≤ CV) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X) (hδQ : δ * (C₂ * (a + 2)) ≤ ε / 8) :
    (1 - δ) * ((1 + ε / 8) ^ 2 * b + CV * p) +
        δ * (C₂ * (a * b + CS * p + ((1 + ε / 8) ^ 2 * b + CV * p))) ≤
      (1 + ε₀) * b + (CV + C₂ * (CS + CV) + X) * p := by
  have h2 : (1 + ε / 8) ^ 2 ≤ 1 + 5 * ε / 16 := by nlinarith
  have h1 : (1 - δ) * ((1 + ε / 8) ^ 2 * b + CV * p) ≤ (1 + 5 * ε / 16) * b + CV * p := by
    have h0 : (0 : ℝ) ≤ (1 + ε / 8) ^ 2 * b + CV * p := by positivity
    refine (mul_le_of_le_one_left h0 (by linarith)).trans ?_
    gcongr
  have h3 : δ * (C₂ * (a * b + (1 + ε / 8) ^ 2 * b)) ≤ ε / 8 * b := by
    have h4 : a * b + (1 + ε / 8) ^ 2 * b ≤ (a + 2) * b := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hb
      linarith
    calc δ * (C₂ * (a * b + (1 + ε / 8) ^ 2 * b)) ≤ δ * (C₂ * ((a + 2) * b)) := by gcongr
      _ = δ * (C₂ * (a + 2)) * b := by ring
      _ ≤ ε / 8 * b := by gcongr
  have h5 : δ * (C₂ * (CS * p + CV * p)) ≤ C₂ * (CS + CV) * p := by
    have h6 : 0 ≤ C₂ * (CS * p + CV * p) := by positivity
    refine (mul_le_of_le_one_left h6 (by linarith)).trans (le_of_eq (by ring))
  have h7 : 0 ≤ X * p := by positivity
  have h9 : ε * b ≤ ε₀ * b := by gcongr
  have h10 : 0 ≤ ε * b := by positivity
  calc _ = (1 - δ) * ((1 + ε / 8) ^ 2 * b + CV * p) +
        (δ * (C₂ * (a * b + (1 + ε / 8) ^ 2 * b)) + δ * (C₂ * (CS * p + CV * p))) := by ring
    _ ≤ ((1 + 5 * ε / 16) * b + CV * p) + (ε / 8 * b + C₂ * (CS + CV) * p) := by gcongr
    _ ≤ _ := by linarith

/-- A diagonal Gram matrix with small entries is a small quadratic form. -/
theorem quadratic_le_of_diagonal {m : ℕ} {Z : Rd d → Vec m} (hZL : MemLp Z 2 volume)
    {mu : Fin m → ℝ} {η : ℝ} (hZg : ∀ i j, ∫ x, Z x i * Z x j = if i = j then mu i else 0)
    (hmu : ∀ i, mu i ≤ η) (c : Vec m) : ∫ x, ⟪c, Z x⟫_ℝ ^ 2 ≤ η * ‖c‖ ^ 2 := by
  have h1 (i j : Fin m) : Integrable (fun x => Z x i * Z x j) :=
    (memLp_apply hZL i).integrable_mul (memLp_apply hZL j)
  have h2 (x : Rd d) : ⟪c, Z x⟫_ℝ ^ 2 = ∑ i, ∑ j, c i * c j * (Z x i * Z x j) := by
    have h3 : ⟪c, Z x⟫_ℝ = ∑ i, c i * Z x i := by simp [PiLp.inner_apply, mul_comm]
    rw [h3, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h1 i j).const_mul _,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h1 i j).const_mul _]
  simp_rw [integral_const_mul, hZg, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  nlinarith [hmu i, mul_self_nonneg (c i)]

/-- **The bound with a tolerance for one spin state.** -/
theorem toleranceOne (hd : 2 ≤ d) : ToleranceOne d := by
  intro ε₀ hε₀
  obtain ⟨η, c₀, C₂, N₀, hη, hη1, hc₀, hC₂, hsecond⟩ := second_step
  obtain ⟨CS, hCS, hsource⟩ := source hd
  obtain ⟨CF, hCF, hfew⟩ := few_particles (d := d) (by lia)
  set ε : ℝ := min ε₀ 1 with hε
  have hε0 : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε : ε ≤ ε₀ := min_le_left _ _
  set a₂ : ℝ := (η / 2) ^ (-(2 : ℝ) / d) with ha₂
  have ha₂0 : 0 ≤ a₂ := Real.rpow_nonneg (by positivity) _
  set Q : ℝ := C₂ * (a₂ + 2) + 1 with hQ
  have hQ1 : 1 ≤ Q := by have : 0 ≤ C₂ * (a₂ + 2) := by positivity
                         linarith
  set δ : ℝ := min (ε / (8 * Q)) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδQ : δ * (C₂ * (a₂ + 2)) ≤ ε / 8 := by
    have h1 : δ ≤ ε / (8 * Q) := min_le_left _ _
    have h2 : δ * Q ≤ ε / 8 := by
      calc δ * Q ≤ ε / (8 * Q) * Q := by gcongr
        _ = ε / 8 := by field_simp
    nlinarith
  obtain ⟨σ, hσ, hσ1, hσε⟩ := exists_sigma d (ε := ε / 8) (by positivity)
  set ζ : ℝ := min (c₀ * δ / 4) (min (ε / 64) (1 / 8)) with hζdef
  have hζ : 0 < ζ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hζ1 : ζ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hζε : ζ ≤ ε / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hζδ : ζ ≤ c₀ * δ / 4 := min_le_left _ _
  obtain ⟨N₁, C₁, hC₁, hfirst⟩ := first_step hσ (hσ1.trans (by norm_num)) hζ
    (hζ1.trans (by norm_num))
  set Ns : ℕ := max N₀ N₁ with hNs
  set CV : ℝ := 2 * CS + 2 * C₁ with hCV
  set C : ℝ := CV + C₂ * (CS + CV) + CF * (Ns : ℝ) ^ 2 with hC
  have hCV0 : 0 ≤ CV := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro N hN ρ₀ G hρ₀ hmass₀
  obtain ⟨ρ, hρm, hρ, hρρ⟩ := admissible_exists_measurable hρ₀
  have hmass : ∫ x, ρ x = N := (integral_congr_ae hρρ).trans hmass₀
  have hB : B 1 ρ = B 1 ρ₀ := by
    have h1 : ∫ x, ρ x ^ (1 + (2 : ℝ) / d) = ∫ x, ρ₀ x ^ (1 + (2 : ℝ) / d) :=
      integral_congr_ae (hρρ.mono fun x hx => by simp only [hx])
    unfold B
    rw [h1]
  suffices h : ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ ENNReal.ofReal ((1 + ε₀) * B 1 ρ + C * ∑ j, ∫ x, G j x ^ 2) by
    obtain ⟨ψ, hψ, hE⟩ := h
    refine ⟨ψ, ⟨hψ.orthonormal, ?_⟩, by rwa [hB] at hE⟩
    filter_upwards [hψ.density, hρρ] with x h1 h2
    rw [h1, h2]
  set b : ℝ := B 1 ρ with hb
  have hb0 : 0 ≤ b := B_nonneg 1 hρ.nonneg
  set p : ℝ := ∑ j, ∫ x, G j x ^ 2 with hp
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  by_cases hNlarge : Ns ≤ N
  · have hint := admissible_integrable hρ
    have hs := hρ.sqrt_memLp
    -- the first field
    obtain ⟨n, Y, lam, hY, hY1, hYg, hYlam, hYE⟩ :=
      hsource (1 - 2 * σ) (by linarith) (by linarith) ρ G hρm hρ σ hσ
    obtain ⟨v, hv, hv1, hvg, hvE⟩ := hfirst N ((le_max_right _ _).trans hNlarge) hN d ρ hρm
      hρ.nonneg hs hint hmass n Y lam hY hY1 hYg
      fun i => ⟨(hYlam i).1, (hYlam i).2.trans (by linarith)⟩
    set eV : ℝ := (1 + ε / 8) ^ 2 * b + CV * p with heV
    have hvE' : energy (fun x => √(ρ x) • v x) ≤ ENNReal.ofReal eV := by
      have h1 : 0 ≤ (1 - 2 * ζ)⁻¹ := inv_nonneg.2 (by linarith)
      have h2 : 0 ≤ (1 - 2 * σ) ^ (-(2 : ℝ) / d) := Real.rpow_nonneg (by linarith) _
      have h3 : 0 ≤ (1 - 2 * σ) ^ (-(2 : ℝ) / d) * b + CS * p := by positivity
      calc energy (fun x => √(ρ x) • v x)
          ≤ ENNReal.ofReal (1 - 2 * ζ)⁻¹ * (ENNReal.ofReal (1 + ζ) *
              ENNReal.ofReal ((1 - 2 * σ) ^ (-(2 : ℝ) / d) * b + CS * p) +
              ENNReal.ofReal C₁ * ENNReal.ofReal p) := by
            refine hvE.trans ?_
            gcongr
            exact admissible_dirichlet_sqrt_le hρ
        _ = ENNReal.ofReal ((1 - 2 * ζ)⁻¹ * ((1 + ζ) *
              ((1 - 2 * σ) ^ (-(2 : ℝ) / d) * b + CS * p) + C₁ * p)) := by
            rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hC₁,
              ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul h1]
        _ ≤ ENNReal.ofReal eV := by
            exact ENNReal.ofReal_le_ofReal
              (first_arith hε0 hε1 hζ hζ1 hζε h2 hσε hb0 hp0 hCS hC₁)
    -- the second field
    obtain ⟨m, Z, mu, hZ, hZ1, hZg, hZmu, hZE⟩ :=
      hsource (η / 2) (by positivity) (by linarith) ρ G hρm hρ (η / 2) (by positivity)
    have hZη (c : Vec m) : ∫ x, ⟪c, Z x⟫_ℝ ^ 2 ≤ η * ‖c‖ ^ 2 := by
      have hZL : MemLp Z 2 volume := hs.of_le_mul (c := 1) hZ.aestronglyMeasurable
        (.of_forall fun x => by rw [hZ1]; simp [abs_of_nonneg])
      exact quadratic_le_of_diagonal hZL hZg (fun i => (hZmu i).2.trans (by linarith)) c
    obtain ⟨ψ, hψ, hψE⟩ := exists_slater_large (c₀ := c₀)
      (E := ENNReal.ofReal (C₂ * (a₂ * b + CS * p + eV))) hδ hδ1 hζ hζ1 hζδ hρm hρ.nonneg hs hint
      hmass hv hv1 hvg fun h1 h2 D hD hDtr hDc => by
        obtain ⟨y, hy, hy1, hyg, hyc, hyE⟩ := hsecond N ((le_max_left _ _).trans hNlarge) hN d ρ
          hρm hρ.nonneg hs hint hmass m Z hZ hZ1 hZη v hv (fun x => (hv1 x).le) h1 h2 D
          hD hDtr hDc
        refine ⟨y, hy, hy1, hyg, hyc, hyE.trans ?_⟩
        rw [ENNReal.ofReal_mul hC₂, ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr
    refine ⟨ψ, hψ, hψE.trans ?_⟩
    have heV0 : 0 ≤ eV := by positivity
    calc ENNReal.ofReal (1 - δ) * energy (fun x => √(ρ x) • v x) +
          ENNReal.ofReal δ * ENNReal.ofReal (C₂ * (a₂ * b + CS * p + eV))
        ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal eV +
          ENNReal.ofReal δ * ENNReal.ofReal (C₂ * (a₂ * b + CS * p + eV)) := by gcongr
      _ = ENNReal.ofReal ((1 - δ) * eV + δ * (C₂ * (a₂ * b + CS * p + eV))) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hδ.le,
            ← ENNReal.ofReal_add (mul_nonneg (by linarith) heV0) (by positivity)]
      _ ≤ ENNReal.ofReal ((1 + ε₀) * b + C * p) := by
          exact ENNReal.ofReal_le_ofReal
            (final_arith hε0 hε1 hεε hδ hδ1 hb0 hp0 hCS hCV0 hC₂ (by positivity) hδQ)
  · obtain ⟨ψ, hψ, hψE⟩ := hfew N hN ρ G hρ hmass
    refine ⟨ψ, hψ, hψE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h1 : (N : ℝ) ^ 2 ≤ (Ns : ℝ) ^ 2 := by
      gcongr
      exact (not_le.1 hNlarge).le
    have h2 : CF * (N : ℝ) ^ 2 * p ≤ C * p := by
      gcongr
      have h3 : CF * (N : ℝ) ^ 2 ≤ CF * (Ns : ℝ) ^ 2 := by gcongr
      have h4 : 0 ≤ CV + C₂ * (CS + CV) := by positivity
      rw [hC]; linarith
    have h5 : 0 ≤ (1 + ε₀) * b := by positivity
    linarith

/-- **The bound with a tolerance**, in every dimension `d ≥ 2`, for every number of spin states and
every particle number. -/
theorem toleranceHeadline : ToleranceHeadline := fun _ hd =>
  toleranceBound_of_one hd (toleranceOne hd)

end Determinant
