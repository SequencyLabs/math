/-
The exceptional events for the Gaussian matrix: each has probability at most `1/20`.
-/
module

public import Determinant.Nets
public import Determinant.RandomField.Means
public import Determinant.RandomField.NetExt

/-!
# Exceptional events

`Data` collects the assumptions of the second random matrix together with the conditions on the
parameters.  The parameter `τ` is the deviation from the mean and the mesh of all nets.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.Second

/-- The assumptions on the fields `w`, `v` and on the parameters. -/
structure Data {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {N J : ℕ} (w : Ω → Vec J)
    (v : Ω → Vec N) (η τ : ℝ) : Prop where
  hN : 0 < N
  hw : Measurable w
  hv : Measurable v
  hw1 : ∀ x, ‖w x‖ = 1
  hv1 : ∀ x, ‖v x‖ ≤ 1
  hμ : μ.real Set.univ = N
  hη : ∀ b : Vec J, ∫ x, ⟪b, w x⟫_ℝ ^ 2 ∂μ ≤ η * ‖b‖ ^ 2
  hv2 : ∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2
  hη0 : 0 < η
  hη1 : η ≤ 1
  hτ0 : 0 < τ
  hτ1 : τ ≤ 1 / 10
  hE : 2 * Real.log (3 / τ) + 5 ≤ τ ^ 2 / (80 * η)
  hN1 : 10 / τ ≤ N
  hN2 : 160 / τ ^ 2 ≤ N

/-- Symmetric traceless matrices. -/
def symTraceless (N : ℕ) : Submodule ℝ (Vec N →L[ℝ] Vec N) where
  carrier := {H | (∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) ∧
    LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0}
  add_mem' := by
    rintro H K ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x y => ?_, ?_⟩
    · change ⟪H x + K x, y⟫_ℝ = ⟪x, H y + K y⟫_ℝ
      rw [inner_add_left, inner_add_right, h1, h3]
    · have : ((H + K : Vec N →L[ℝ] Vec N) : Vec N →ₗ[ℝ] Vec N) = (H : Vec N →ₗ[ℝ] Vec N) + K := rfl
      rw [this, map_add, h2, h4, add_zero]
  zero_mem' := by
    refine ⟨fun x y => ?_, ?_⟩
    · change ⟪(0 : Vec N), y⟫_ℝ = ⟪x, 0⟫_ℝ
      simp
    · have : ((0 : Vec N →L[ℝ] Vec N) : Vec N →ₗ[ℝ] Vec N) = 0 := rfl
      rw [this, map_zero]
  smul_mem' := by
    rintro c H ⟨h1, h2⟩
    refine ⟨fun x y => ?_, ?_⟩
    · change ⟪c • H x, y⟫_ℝ = ⟪x, c • H y⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right, h1]
    · have : ((c • H : Vec N →L[ℝ] Vec N) : Vec N →ₗ[ℝ] Vec N) = c • (H : Vec N →ₗ[ℝ] Vec N) := rfl
      rw [this, map_smul, h2, smul_zero]

/-- The dimension of the space of `N × N` matrices. -/
theorem finrank_clm (N : ℕ) : Module.finrank ℝ (Vec N →L[ℝ] Vec N) = N * N := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Vec N) (F' := Vec N)).finrank_eq,
    Module.finrank_linearMap]
  simp

/-- The dimension of the space of symmetric traceless matrices is at most `N²`. -/
theorem finrank_symTraceless (N : ℕ) : Module.finrank ℝ (symTraceless N) ≤ N * N :=
  (Submodule.finrank_le _).trans (finrank_clm N).le

namespace Data

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N J : ℕ}
  {w : Ω → Vec J} {v : Ω → Vec N} {η τ : ℝ} (D : Data μ w v η τ)
include D

omit [IsFiniteMeasure μ] in
/-- The logarithm of the base in the size of the nets is not negative. -/
theorem log_nonneg : 0 ≤ Real.log (3 / τ) :=
  Real.log_nonneg (by rw [le_div_iff₀ D.hτ0]; linarith [D.hτ1])

omit [IsFiniteMeasure μ] in
/-- The exponent in the union bound. -/
theorem exponent {k n : ℕ} (hk : k ≤ 2 * n) (hn : 1 ≤ n) {t l : ℝ}
    (h : n * (τ ^ 2 / (80 * η)) ≤ t ^ 2 / (5 * l ^ 2)) :
    k * Real.log (3 / τ) + 5 ≤ t ^ 2 / (5 * l ^ 2) := by
  have h1 := D.log_nonneg
  have h2 := D.hE
  have h3 : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ h
  calc k * Real.log (3 / τ) + 5 ≤ 2 * n * Real.log (3 / τ) + n * 5 := by
        gcongr; linarith
    _ = n * (2 * Real.log (3 / τ) + 5) := by ring
    _ ≤ _ := by gcongr

omit [IsFiniteMeasure μ] in
/-- `N` is positive as a real number. -/
theorem castN : (0 : ℝ) < N := by exact_mod_cast D.hN

omit [IsFiniteMeasure μ] in
/-- The Lipschitz constant `(η / N)^(1/2)` is positive. -/
theorem lip_pos : 0 < √η * (√(N : ℝ))⁻¹ :=
  mul_pos (Real.sqrt_pos.2 D.hη0) (inv_pos.2 (Real.sqrt_pos.2 D.castN))

omit [IsFiniteMeasure μ] in
/-- The square of the Lipschitz constant is `η / N`. -/
theorem lip_sq : (√η * (√(N : ℝ))⁻¹) ^ 2 = η / N := by
  rw [mul_pow, inv_pow, Real.sq_sqrt D.hη0.le, Real.sq_sqrt D.castN.le, div_eq_mul_inv]

omit [IsFiniteMeasure μ] in
/-- The base in the size of the nets is positive. -/
theorem base_pos : 0 < 3 / τ := div_pos (by norm_num) D.hτ0

omit [IsFiniteMeasure μ] in
/-- The exponent for functions with the Lipschitz constant `(η / N)^(1/2)`. -/
theorem expo_vec : (N : ℝ) * (τ ^ 2 / (80 * η)) ≤ τ ^ 2 / (5 * (√η * (√(N : ℝ))⁻¹) ^ 2) := by
  have h0 := D.hη0
  have h1 := D.castN
  rw [D.lip_sq]
  have h2 : τ ^ 2 / (5 * (η / N)) = 16 * (N * (τ ^ 2 / (80 * η))) := by field_simp; ring
  rw [h2]
  have : 0 ≤ (N : ℝ) * (τ ^ 2 / (80 * η)) := by positivity
  linarith

variable {A : Finset (Vec N)}

/-- The Gram matrix of the field on the net. -/
theorem event_gram (hA1 : ∀ y ∈ A, ‖y‖ = 1) (hAc : (A.card : ℝ) ≤ (3 / τ) ^ N) :
    stdGaussian (Mat N J) {Z | ¬ ∀ a ∈ A, |l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ) - 1| ≤ 2 * τ} ≤
      ENNReal.ofReal (1 / 20) := by
  have hN' := D.castN
  have hlip : ∀ a ∈ A, ∀ Z Z' : Mat N J, |l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ) -
      l2 μ (fun x => ⟪a, fieldL Z' (w x)⟫_ℝ)| ≤ √η * (√(N : ℝ))⁻¹ * ‖Z - Z'‖ := fun a ha =>
    lipschitz_l2_comp D.hw D.hw1 D.hη0.le D.hη (φ := fun y => y) (fun _ _ => le_rfl) rfl
      measurable_id (hA1 a ha)
  refine (measure_mono ?_).trans (union_bound A
    (fun a (Z : Mat N J) => l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ)) D.lip_pos D.hτ0.le D.base_pos
    hlip hAc (D.exponent (by omega) D.hN D.expo_vec))
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  push Not at hZ
  obtain ⟨a, ha, haZ⟩ := hZ
  refine ⟨a, ha, ?_⟩
  obtain ⟨h1, h2⟩ := sq_integral_lipschitz D.lip_pos.le (hlip a ha)
  have h3 : ∫ Z : Mat N J, l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ) ^ 2
      ∂stdGaussian (Mat N J) = 1 := by
    have hm := integrable_sq_of_lipschitz (lipschitzWith_of_abs_sub_le D.lip_pos.le (hlip a ha))
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      (hm.aestronglyMeasurable.pow 2)]
    simp only [sq_l2]
    rw [lintegral_gram D.hN D.hw D.hw1 D.hμ (hA1 a ha), ENNReal.toReal_one]
  have h0 : 0 ≤ ∫ Z : Mat N J, l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ) ∂stdGaussian (Mat N J) :=
    integral_nonneg fun _ => l2_nonneg
  rw [h3] at h1 h2
  rw [D.lip_sq] at h2
  have h4 : 10 * (η / N) ≤ τ := by
    have h5 := D.hN1
    have h6 := D.hη1
    rw [div_le_iff₀ D.hτ0] at h5
    rw [mul_div_assoc', div_le_iff₀ hN']
    nlinarith
  set g := ∫ Z : Mat N J, l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ) ∂stdGaussian (Mat N J)
  have h7 : g ≤ 1 := by nlinarith
  have h8 : 1 - τ ≤ g := by nlinarith
  have h9 : |g - 1| ≤ τ := by rw [abs_le]; constructor <;> linarith [D.hτ0]
  have h10 := abs_sub_le (l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ)) g 1
  linarith

/-- Large values of the field on the net. -/
theorem event_large (hA1 : ∀ y ∈ A, ‖y‖ = 1) (hAc : (A.card : ℝ) ≤ (3 / τ) ^ N) {m t : ℝ}
    (hm : 0 ≤ m) (ht : 0 ≤ t)
    (h : ∀ a : Vec N, ‖a‖ = 1 →
      ∫⁻ Z : Mat N J, ENNReal.ofReal (∫ x, max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0 ^ 2 ∂μ)
        ∂stdGaussian (Mat N J) ≤ ENNReal.ofReal ((t / 2) ^ 2)) :
    stdGaussian (Mat N J) {Z | ¬ ∀ a ∈ A,
      l2 μ (fun x => max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0) ≤ t / 2 + τ} ≤
        ENNReal.ofReal (1 / 20) := by
  have hφ : ∀ y y' : ℝ, |max (|y| - m) 0 - max (|y'| - m) 0| ≤ |y - y'| := fun y y' => by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le _ _
  have hlip : ∀ a ∈ A, ∀ Z Z' : Mat N J, |l2 μ (fun x => max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0) -
      l2 μ (fun x => max (|⟪a, fieldL Z' (w x)⟫_ℝ| - m) 0)| ≤
        √η * (√(N : ℝ))⁻¹ * ‖Z - Z'‖ := fun a ha =>
    lipschitz_l2_comp D.hw D.hw1 D.hη0.le D.hη (φ := fun y => max (|y| - m) 0) hφ
      (by simp [hm]) (by fun_prop) (hA1 a ha)
  refine (measure_mono ?_).trans (union_bound A
    (fun a (Z : Mat N J) => l2 μ (fun x => max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0))
    D.lip_pos D.hτ0.le D.base_pos hlip hAc (D.exponent (by omega) D.hN D.expo_vec))
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  push Not at hZ
  obtain ⟨a, ha, haZ⟩ := hZ
  refine ⟨a, ha, ?_⟩
  obtain ⟨h1, -⟩ := sq_integral_lipschitz D.lip_pos.le (hlip a ha)
  have h3 : ∫ Z : Mat N J, l2 μ (fun x => max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0) ^ 2
      ∂stdGaussian (Mat N J) ≤ (t / 2) ^ 2 := by
    have hm := integrable_sq_of_lipschitz (lipschitzWith_of_abs_sub_le D.lip_pos.le (hlip a ha))
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      (hm.aestronglyMeasurable.pow 2)]
    simp only [sq_l2]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h a (hA1 a ha))
  have h4 := abs_le_of_sq_le_sq (h1.trans h3) (by positivity : 0 ≤ t / 2)
  refine le_trans ?_ (le_abs_self _)
  linarith [(abs_le.1 h4).2]

/-- The cross terms on the net. -/
theorem event_cross (hA1 : ∀ y ∈ A, ‖y‖ = 1) (hAc : (A.card : ℝ) ≤ (3 / τ) ^ N) :
    stdGaussian (Mat N J) {Z | ¬ ∀ a ∈ A, ∀ b ∈ A,
      |∫ x, ⟪a, fieldL Z (w x)⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ τ} ≤ ENNReal.ofReal (1 / 20) := by
  have hN' := D.castN
  have hη0 := D.hη0
  set F : Vec N × Vec N → Mat N J → ℝ :=
    fun p Z => ∫ x, ⟪p.1, fieldL Z (w x)⟫_ℝ * ⟪p.2, v x⟫_ℝ ∂μ with hF
  have hlip : ∀ p ∈ A ×ˢ A, ∀ Z Z' : Mat N J, |F p Z - F p Z'| ≤
      √2 * (√η * (√(N : ℝ))⁻¹) * ‖Z - Z'‖ := fun p hp => by
    rw [Finset.mem_product] at hp
    exact lipschitz_cross D.hw D.hw1 D.hη0.le D.hη D.hv D.hv1 D.hv2 (hA1 _ hp.1) (hA1 _ hp.2)
  have hcard : (((A ×ˢ A).card : ℕ) : ℝ) ≤ (3 / τ) ^ (2 * N) := by
    rw [Finset.card_product, Nat.cast_mul, two_mul, pow_add]
    exact mul_le_mul hAc hAc (Nat.cast_nonneg _) (pow_nonneg D.base_pos.le _)
  have hex : (N : ℝ) * (τ ^ 2 / (80 * η)) ≤ τ ^ 2 / (5 * (√2 * (√η * (√(N : ℝ))⁻¹)) ^ 2) := by
    rw [mul_pow, D.lip_sq, Real.sq_sqrt (by norm_num)]
    have h2 : τ ^ 2 / (5 * (2 * (η / N))) = 8 * (N * (τ ^ 2 / (80 * η))) := by
      field_simp; ring
    rw [h2]
    have : 0 ≤ (N : ℝ) * (τ ^ 2 / (80 * η)) := by positivity
    linarith
  refine (measure_mono ?_).trans (union_bound (A ×ˢ A) F
    (mul_pos (Real.sqrt_pos.2 (by norm_num)) D.lip_pos) D.hτ0.le D.base_pos hlip hcard
    (D.exponent le_rfl D.hN hex))
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  push Not at hZ
  obtain ⟨a, ha, b, hb, habZ⟩ := hZ
  refine ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
  have h0 : ∫ Z, F (a, b) Z ∂stdGaussian (Mat N J) = 0 := by
    have h1 : ∀ Z, F (a, b) (LinearIsometryEquiv.neg ℝ (E := Mat N J) Z) = -F (a, b) Z := by
      intro Z
      have h2 : ∀ y : Vec J, fieldL (LinearIsometryEquiv.neg ℝ (E := Mat N J) Z) y =
          -fieldL Z y := fun y => by
        rw [LinearIsometryEquiv.coe_neg, fieldL_apply, fieldL_apply, map_neg, ← smul_neg]
        rfl
      simp only [hF, h2, inner_neg_right, neg_mul, integral_neg]
    have hc : Continuous (F (a, b)) := (lipschitzWith_of_abs_sub_le (by positivity)
      (hlip (a, b) (Finset.mem_product.2 ⟨ha, hb⟩))).continuous
    have h3 : ∫ Z, F (a, b) Z ∂stdGaussian (Mat N J) =
        ∫ Z, F (a, b) (LinearIsometryEquiv.neg ℝ (E := Mat N J) Z) ∂stdGaussian (Mat N J) := by
      conv_lhs => rw [← stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Mat N J))]
      exact integral_map (LinearIsometryEquiv.continuous _).measurable.aemeasurable
        hc.aestronglyMeasurable
    simp only [h1, integral_neg] at h3
    linarith
  rw [h0, sub_zero]
  exact habZ.le

omit [IsFiniteMeasure μ] in
/-- The exponent for averages, with the Lipschitz constant `c η^(1/2)`. -/
theorem expo_mat {c : ℝ} (hc : 0 < c) (hc4 : c ≤ 4) :
    ((N * N : ℕ) : ℝ) * (τ ^ 2 / (80 * η)) ≤ (τ * N) ^ 2 / (5 * (c * √η) ^ 2) := by
  have hN' := D.castN
  have hη0 := D.hη0
  rw [mul_pow c, Real.sq_sqrt D.hη0.le]
  have h1 : ((N * N : ℕ) : ℝ) * (τ ^ 2 / (80 * η)) = (τ * N) ^ 2 / (80 * η) := by
    push_cast; ring
  rw [h1]
  have h2 : c ^ 2 ≤ 16 := by nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- A bound for the averages over a net of matrices. -/
theorem event_average {ι : Type*} (S : Finset ι) {k : ℕ} (hk : k ≤ N * N)
    (hS : (S.card : ℝ) ≤ (3 / τ) ^ k) (ψ : ι → Ω → Vec N → ℝ)
    (hψm : ∀ i, Measurable (Function.uncurry (ψ i))) (h0 : ∀ i x y, 0 ≤ ψ i x y)
    (hψ : ∀ i ∈ S, ∀ x y y', |ψ i x y - ψ i x y'| ≤ 4 * ‖y - y'‖)
    (hψ1 : ∀ i ∈ S, ∀ x y, ψ i x y ≤ 1)
    (hmean : ∀ i ∈ S, ∀ x, ∫⁻ g, ENNReal.ofReal (ψ i x ((√(N : ℝ))⁻¹ • g)) ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal τ) :
    stdGaussian (Mat N J) {Z | ¬ ∀ i ∈ S, ∫ x, ψ i x (fieldL Z (w x)) ∂μ ≤ 2 * τ * N} ≤
      ENNReal.ofReal (1 / 20) := by
  have hN' := D.castN
  have hη0 := D.hη0
  have hτ0 := D.hτ0
  have hl : 0 < 4 * √η := mul_pos (by norm_num) (Real.sqrt_pos.2 D.hη0)
  have hi : ∀ i ∈ S, ∀ Z : Mat N J, Integrable (fun x => ψ i x (fieldL Z (w x))) μ :=
    fun i hiS Z => integrable_of_bdd
      ((hψm i).comp (measurable_id.prodMk (measurable_field D.hw Z))) 1 fun x => by
        rw [abs_of_nonneg (h0 _ _ _)]; exact hψ1 i hiS _ _
  have hlip : ∀ i ∈ S, ∀ Z Z' : Mat N J, |∫ x, ψ i x (fieldL Z (w x)) ∂μ -
      ∫ x, ψ i x (fieldL Z' (w x)) ∂μ| ≤ 4 * √η * ‖Z - Z'‖ := fun i hiS =>
    lipschitz_average D.hw D.hw1 D.hη0.le D.hη D.hN D.hμ (by norm_num) (hψ i hiS) (hi i hiS)
  refine (measure_mono ?_).trans (union_bound S
    (fun i (Z : Mat N J) => ∫ x, ψ i x (fieldL Z (w x)) ∂μ) hl (t := τ * N) (by positivity)
    D.base_pos hlip hS
    (D.exponent (n := N * N) (by omega) (Nat.mul_pos D.hN D.hN)
      (D.expo_mat (by norm_num) le_rfl)))
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  push Not at hZ
  obtain ⟨i, hiS, hiZ⟩ := hZ
  refine ⟨i, hiS, ?_⟩
  have h1 := integral_le_of_lintegral_le hl.le (by positivity : 0 ≤ τ * N) (hlip i hiS)
    (fun Z => integral_nonneg fun x => h0 _ _ _)
    (lintegral_integral_field_le D.hw D.hw1 D.hμ (hψm i) (h0 i) (hi i hiS) hτ0.le (hmean i hiS))
  refine le_trans ?_ (le_abs_self _)
  linarith

/-- Averages of quadratic forms, for all symmetric traceless matrices of norm at most one. -/
theorem event_quad :
    stdGaussian (Mat N J) {Z | ¬ ∀ H : Vec N →L[ℝ] Vec N, (∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) →
      LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0 → ‖H‖ ≤ 1 →
      ∫ x, |⟪clip (fieldL Z (w x)), H (clip (fieldL Z (w x)))⟫_ℝ| ∂μ ≤ 3 * τ * N} ≤
        ENNReal.ofReal (1 / 20) := by
  have hN' := D.castN
  have hτ0 := D.hτ0
  obtain ⟨S, hS1, hSc, hS⟩ := exists_net_ball (symTraceless N) D.hτ0 (by linarith [D.hτ1])
  have hclip := measurable_clip (N := N)
  refine (measure_mono ?_).trans (D.event_average S (finrank_symTraceless N) hSc
    (fun H _ y => |⟪clip y, (H : Vec N →L[ℝ] Vec N) (clip y)⟫_ℝ|) (fun H => by
      simp only [Function.uncurry_def]; fun_prop) (fun _ _ _ => abs_nonneg _)
    (fun H hH x y y' => (abs_abs_sub_abs_le _ _).trans (abs_quad_clip_sub_le _ (hS1 H hH) y y'))
    (fun H hH x y => abs_inner_le_one (norm_clip_le_one _)
      (((H : Vec N →L[ℝ] Vec N).le_of_opNorm_le (hS1 H hH) _).trans (by
        rw [one_mul]; exact norm_clip_le_one _)))
    (fun H hH x => (lintegral_quad_clip D.hN _ H.2.1 H.2.2 (hS1 H hH)).trans
      (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨hτ0.le, by
        have h1 := D.hN2
        rw [div_le_iff₀ (by positivity)] at h1
        rw [div_le_iff₀ hN', mul_comm]; exact h1⟩))))
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  contrapose hZ
  intro H h1 h2 h3
  obtain ⟨K, hK, hKH⟩ := hS ⟨H, h1, h2⟩ h3
  have h4 := quad_le_add (measurable_field (N := N) D.hw Z) D.hμ
    (H := H) (H' := (K : Vec N →L[ℝ] Vec N)) hKH
  have h5 := hZ K hK
  linarith

/-- Averages of bilinear forms, for all matrices of norm at most one. -/
theorem event_lin :
    stdGaussian (Mat N J) {Z | ¬ ∀ T : Vec N →L[ℝ] Vec N, ‖T‖ ≤ 1 →
      ∫ x, |⟪clip (fieldL Z (w x)), T (v x)⟫_ℝ| ∂μ ≤ 3 * τ * N} ≤ ENNReal.ofReal (1 / 20) := by
  have hN' := D.castN
  have hτ0 := D.hτ0
  have hv := D.hv
  obtain ⟨S, hS1, hSc, hS⟩ := exists_net_ball (Vec N →L[ℝ] Vec N) D.hτ0 (by linarith [D.hτ1])
  have hclip := measurable_clip (N := N)
  have hTv : ∀ T ∈ S, ∀ x, ‖T (v x)‖ ≤ 1 := fun T hT x =>
    (T.le_of_opNorm_le (hS1 T hT) _).trans (by rw [one_mul]; exact D.hv1 x)
  refine (measure_mono ?_).trans (D.event_average S (finrank_clm N).le hSc
    (fun T x y => |⟪clip y, T (v x)⟫_ℝ|) (fun T => by
      simp only [Function.uncurry_def]; fun_prop) (fun _ _ _ => abs_nonneg _)
    (fun T hT x y y' => ((abs_abs_sub_abs_le _ _).trans
      (abs_lin_clip_sub_le (hTv T hT x) y y')).trans (by nlinarith [norm_nonneg (y - y')]))
    (fun T hT x y => abs_inner_le_one (norm_clip_le_one _) (hTv T hT x))
    (fun T hT x => (lintegral_lin_clip D.hN (hTv T hT x)).trans
      (ENNReal.ofReal_le_ofReal (by
        have h1 := D.hN2
        rw [div_le_iff₀ (by positivity)] at h1
        have h2 : (√(N : ℝ))⁻¹ ^ 2 ≤ τ ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hN'.le, inv_le_iff_one_le_mul₀ hN']
          nlinarith
        exact (pow_le_pow_iff_left₀ (by positivity) hτ0.le two_ne_zero).1 h2))))
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  contrapose hZ
  intro H h3
  obtain ⟨K, hK, hKH⟩ := hS H h3
  have h4 := lin_le_add (measurable_field (N := N) D.hw Z) D.hv D.hv1 D.hμ (H := H) (H' := K) hKH
  have h5 := hZ K hK
  linarith

/-- The defect of the length is a measurable function of `Z`. -/
theorem measurable_radius {s : ℝ} (hs : 0 ≤ s) : Measurable fun Z : Mat N J =>
    ENNReal.ofReal (∫ x, max (|‖fieldL Z (w x)‖ ^ 2 - 1| - s) 0 ∂μ) := by
  have h1 : ∀ Z : Mat N J, ENNReal.ofReal (∫ x, max (|‖fieldL Z (w x)‖ ^ 2 - 1| - s) 0 ∂μ) =
      ∫⁻ x, ENNReal.ofReal (max (|‖fieldL Z (w x)‖ ^ 2 - 1| - s) 0) ∂μ := fun Z =>
    ofReal_integral_eq_lintegral_ofReal
      (integrable_excess (measurable_field D.hw Z) (norm_field_le D.hw1 Z) hs)
      (.of_forall fun x => le_max_right _ _)
  simp_rw [h1]
  have h2 := measurable_field_uncurry (N := N) (J := J) D.hw
  have h3 : Measurable fun p : Mat N J × Ω =>
      ENNReal.ofReal (max (|‖fieldL p.1 (w p.2)‖ ^ 2 - 1| - s) 0) := by fun_prop
  exact h3.lintegral_prod_right'

/-- The length of the field. -/
theorem event_radius {s : ℝ} (hs : 0 < s)
    (h : ∫⁻ g, ENNReal.ofReal (|‖(√(N : ℝ))⁻¹ • g‖ ^ 2 - 1| - s) ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal (s / 20 / N)) :
    stdGaussian (Mat N J) {Z | ¬ ∫ x, max (|‖fieldL Z (w x)‖ ^ 2 - 1| - s) 0 ∂μ ≤ s} ≤
      ENNReal.ofReal (1 / 20) := by
  have hN' := D.castN
  have h1 := lintegral_integral_field_le (μ := μ) (J := J) (N := N) D.hw D.hw1 D.hμ
    (ψ := fun _ y => max (|‖y‖ ^ 2 - 1| - s) 0) (by
      simp only [Function.uncurry_def]; fun_prop) (fun _ _ => le_max_right _ _)
    (fun Z => integrable_excess (measurable_field D.hw Z) (norm_field_le D.hw1 Z) hs.le)
    (c := s / 20 / N) (by positivity) fun _ => by
      refine le_trans (lintegral_mono fun g => le_of_eq ?_) h
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [div_mul_cancel₀ _ hN'.ne'] at h1
  have hs' : ENNReal.ofReal s ≠ 0 := by simpa using hs
  have h2 := meas_ge_le_lintegral_div (μ := stdGaussian (Mat N J))
    (f := fun Z : Mat N J => ENNReal.ofReal (∫ x, max (|‖fieldL Z (w x)‖ ^ 2 - 1| - s) 0 ∂μ))
    (measurable_radius D hs.le).aemeasurable hs' ENNReal.ofReal_ne_top
  refine (measure_mono fun Z hZ => ?_).trans (h2.trans ?_)
  · simp only [Set.mem_ofPred_eq, not_le] at hZ ⊢
    exact ENNReal.ofReal_le_ofReal hZ.le
  · refine (ENNReal.div_le_div_right h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hs]
    congr 1
    field_simp

end Data

end Determinant.Second
