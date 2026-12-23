module

public import NextOrder.Locality.Split
public import NextOrder.Locality.LocGrad
public import NextOrder.Locality.Step
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Comparison of two lattices
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Compare

theorem innerInf_congr {χ ρ ρ' : Pos d → ℝ} (h : ∀ᵐ x, χ x ≠ 0 → ρ x = ρ' x) :
    innerInf χ ρ = innerInf χ ρ' := by
  unfold innerInf
  refine iInf_congr fun g => iInf_congr fun _ => iInf_congr_Prop ⟨fun h1 => ?_, fun h1 => ?_⟩
    fun _ => rfl
  · filter_upwards [h, h1] with x a b c using by rw [b c, a c]
  · filter_upwards [h, h1] with x a b c using by rw [b c, a c]

theorem outerInf_congr {A : Type} [AddCommGroup A] {v : A →+ Pos d} {χ ρ ρ' : Pos d → ℝ}
    (h : ∀ᵐ x, χ x ≠ 0 → ρ x = ρ' x) : outerInf v χ ρ = outerInf v χ ρ' := by
  unfold outerInf
  refine iInf_congr fun g => iInf_congr fun _ => iInf_congr_Prop ⟨fun h1 => ?_, fun h1 => ?_⟩
    fun _ => rfl
  · filter_upwards [h, h1] with x a b c using by rw [b c, a c]
  · filter_upwards [h, h1] with x a b c using by rw [b c, a c]

/-- Lemma `lem:four`: the alternating sum of the four energies, in real numbers. -/
theorem four_numbers {a₁ a₂ b₁ b₂ G t₁₁ t₁₂ t₂₁ t₂₂ : ℝ≥0∞} (hG : G ≠ ⊤)
    (h₁₁ : t₁₁ ≤ a₁ + b₁) (h₁₂ : t₁₂ ≤ a₁ + b₂) (h₂₁ : t₂₁ ≤ a₂ + b₁) (h₂₂ : t₂₂ ≤ a₂ + b₂)
    (g₁₁ : a₁ + b₁ ≤ t₁₁ + G) (g₁₂ : a₁ + b₂ ≤ t₁₂ + G) (g₂₁ : a₂ + b₁ ≤ t₂₁ + G)
    (g₂₂ : a₂ + b₂ ≤ t₂₂ + G) (f₁₁ : t₁₁ ≠ ⊤) (f₁₂ : t₁₂ ≠ ⊤) (f₂₁ : t₂₁ ≠ ⊤) (f₂₂ : t₂₂ ≠ ⊤) :
    |t₁₁.toReal - t₁₂.toReal - t₂₁.toReal + t₂₂.toReal| ≤ 2 * G.toReal := by
  have k₁ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨f₁₁, hG⟩) g₁₁
  have k₂ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨f₂₂, hG⟩) g₂₂
  obtain ⟨a1, b1⟩ := ENNReal.add_ne_top.1 k₁
  obtain ⟨a2, b2⟩ := ENNReal.add_ne_top.1 k₂
  lift a₁ to ℝ≥0 using a1
  lift a₂ to ℝ≥0 using a2
  lift b₁ to ℝ≥0 using b1
  lift b₂ to ℝ≥0 using b2
  lift G to ℝ≥0 using hG
  lift t₁₁ to ℝ≥0 using f₁₁
  lift t₁₂ to ℝ≥0 using f₁₂
  lift t₂₁ to ℝ≥0 using f₂₁
  lift t₂₂ to ℝ≥0 using f₂₂
  norm_cast at *
  simp only [ENNReal.coe_toReal]
  rw [abs_le]
  have : (0 : ℝ) ≤ G := G.2
  simp only [← NNReal.coe_le_coe, NNReal.coe_add] at *
  constructor <;> linarith

theorem IsLatDensity.tailOn_ne_top {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    {ρ : Pos d → ℝ} (hρ : IsLatDensity v Q ρ) {R : ℝ} (hR : 0 < R) : tailOn Q R ρ ≠ ⊤ := by
  obtain ⟨G, hG⟩ := exists_grad_of_gradOn hρ.grad
  have h1 := hρ.grad
  rw [gradOn_eq hG] at h1
  rw [tailOn_eq hG]
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top h1 (Finset.sum_le_sum fun j _ =>
    lintegral_mono_set inter_subset_left), ?_⟩
  have e : ∀ x, ENNReal.ofReal (ρ x / R ^ 2) = ENNReal.ofReal (R ^ 2)⁻¹ * ENNReal.ofReal (ρ x) :=
    fun x => by rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top hρ.mass (lintegral_mono_set inter_subset_left))

/-- The hole `η = 1 - κ` in a density: `η² ρ` is again a density of the class, and its gradient
energy is at most `8 tail_R(ρ)`. -/
theorem hole_density {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    (hQ : IsTiling v Q) {R : ℝ} (hR : 0 < R)
    (hb : Metric.ball 0 (2 * R) ⊆ Q) {κ : Pos d → ℝ} (hκ : IsHole v κ (2 * R)) (hκ1 : ∀ x, κ x ≤ 1)
    (hκR : ∀ x, ‖x‖ ≤ R / 2 → κ x = 1) (hg : ∀ x, ‖fderiv ℝ κ x‖ ≤ 1 * 2 * (1 + 1 / 5) / R)
    {ρ : Pos d → ℝ} (hρ : IsLatDensity v Q ρ) :
    IsLatDensity v Q (fun x => (1 - periodize v κ x) ^ 2 * ρ x) ∧
      gradOn Q (fun x => (1 - periodize v κ x) ^ 2 * ρ x) ≤ 8 * tailOn Q R ρ := by
  obtain ⟨G, hG⟩ := exists_grad_of_gradOn hρ.grad
  have hKs := hκ.contDiff_periodize hQ
  have K0 := hκ.periodize_nonneg
  have K1 : ∀ x, periodize v κ x ≤ 1 := fun x => by
    by_cases hx : ∃ a, κ (x + v a) ≠ 0
    · obtain ⟨a, ha⟩ := hx
      rw [hκ.periodize_eq (hκ.norm_lt ha)]; exact hκ1 _
    · push Not at hx
      rw [periodize_eq_zero hx]; exact zero_le_one
  set η : Pos d → ℝ := fun x => 1 - periodize v κ x with hη
  have hηs : ContDiff ℝ ∞ η := contDiff_const.sub hKs
  have pη : ∀ j x, pd η j x = -pd (periodize v κ) j x := fun j x => by
    have h1 := (hKs.differentiable (by simp) x).hasFDerivAt.const_sub 1
    simp only [pd, hη]; rw [h1.fderiv]; simp
  have e1 : ∀ x, η x * √(ρ x) = √(η x ^ 2 * ρ x) := fun x => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.2 (K1 x))]
  have hG' : IsLocWeakGradient (fun x => √(η x ^ 2 * ρ x))
      fun j x => η x * G j x + pd η j x * √(ρ x) := by
    have := hG.mul hηs
    simp_rw [e1] at this
    exact this
  have hle : gradOn Q (fun x => η x ^ 2 * ρ x) ≤ 8 * tailOn Q R ρ := by
    have mG : ∀ j, AEMeasurable (fun x => ‖G j x‖ₑ ^ 2) := fun j =>
      (aestronglyMeasurable_of_loc (hG.memLp_grad j)).eNorm.pow_const 2
    have mG' : ∀ j, AEMeasurable (fun x => ‖η x * G j x + pd η j x * √(ρ x)‖ₑ ^ 2) := fun j =>
      (aestronglyMeasurable_of_loc (hG'.memLp_grad j)).eNorm.pow_const 2
    have hS : MeasurableSet {x : Pos d | R / 2 < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    rw [gradOn_eq hG', tailOn_eq hG, ← lintegral_finsetSum' _ fun j _ => (mG' j).restrict,
      ← lintegral_finsetSum' _ fun j _ => (mG j).restrict,
      ← lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun j _ => (mG j).restrict),
      ← lintegral_const_mul' _ _ (by norm_num), Set.inter_comm, ← setLIntegral_indicator hS]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hQ.measurableSet, ae_restrict_of_ae hρ.nonneg] with x hxQ h0
    obtain ⟨c1, c2⟩ := hκ.eq_on_cell hQ hb hxQ
    by_cases hx : R / 2 < ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {x : Pos d | R / 2 < ‖x‖} from hx)]
      simp_rw [← ofReal_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity),
        show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : gradSq (periodize v κ) x ≤ 6 / R ^ 2 := by
        rw [c2]
        refine (gradSq_le_norm κ x).trans ((pow_le_pow_left₀ (norm_nonneg _) (hg x) 2).trans ?_)
        rw [div_pow]; gcongr; norm_num
      have h2 : ∀ j, (η x * G j x + pd η j x * √(ρ x)) ^ 2 ≤
          4 * G j x ^ 2 + 4 / 3 * (pd (periodize v κ) j x ^ 2 * ρ x) := fun j => by
        have h3 : √(ρ x) ^ 2 = ρ x := Real.sq_sqrt h0
        have h4 : η x ^ 2 ≤ 1 := by
          have h1 := K0 x; have h2 := K1 x
          change (1 - periodize v κ x) ^ 2 ≤ 1
          nlinarith
        have h5 : (η x * G j x) ^ 2 ≤ G j x ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) h4
        rw [pη]
        nlinarith [sq_nonneg (3 * (η x * G j x) + pd (periodize v κ) j x * √(ρ x)),
          congrArg (fun t => pd (periodize v κ) j x ^ 2 * t) h3]
      calc ∑ j, (η x * G j x + pd η j x * √(ρ x)) ^ 2
          ≤ ∑ j, (4 * G j x ^ 2 + 4 / 3 * (pd (periodize v κ) j x ^ 2 * ρ x)) :=
            Finset.sum_le_sum fun j _ => h2 j
        _ = 4 * ∑ j, G j x ^ 2 + 4 / 3 * (gradSq (periodize v κ) x * ρ x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, gradSq, Finset.sum_mul]
        _ ≤ 4 * ∑ j, G j x ^ 2 + 4 / 3 * (6 / R ^ 2 * ρ x) := by gcongr
        _ ≤ 8 * (∑ j, G j x ^ 2 + ρ x / R ^ 2) := by
            have : 0 ≤ ∑ j, G j x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have e : 4 / 3 * (6 / R ^ 2 * ρ x) = 8 * (ρ x / R ^ 2) := by ring
            rw [e]; linarith
    · have hx' : κ x = 1 := hκR x (not_lt.1 hx)
      have z1 : η x = 0 := by simp only [hη]; rw [c1, hx']; ring
      have z2 : ∀ j, pd η j x = 0 := fun j =>
        pd_eq_zero_of_min (fun y => sub_nonneg.2 (K1 y)) z1 j
      simp [z1, z2]
  have hfin : tailOn Q R ρ ≠ ⊤ := hρ.tailOn_ne_top hR
  refine ⟨⟨hρ.nonneg.mono fun x hx => mul_nonneg (sq_nonneg _) hx, fun a => ?_,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hfin) hle, ?_⟩, hle⟩
  · filter_upwards [hρ.periodic a] with x hx
    rw [hx, periodize_add]
  · refine ne_top_of_le_ne_top hρ.mass (lintegral_mono_ae (ae_restrict_of_ae ?_))
    filter_upwards [hρ.nonneg] with x hx
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hx ?_)
    have h1 := K0 x; have h2 := K1 x
    change (1 - periodize v κ x) ^ 2 ≤ 1
    nlinarith

theorem exc_compare {A A' : Type} [AddCommGroup A] [AddCommGroup A'] {v : A →+ Pos d}
    {v' : A' →+ Pos d} {Q Q' : Set (Pos d)} (hQ : IsTiling v Q) (hQ' : IsTiling v' Q') {C : ℝ≥0}
    (hC : TwoSidedOn v Q C) (hC' : TwoSidedOn v' Q' C) {R : ℝ} (hR : 0 < R)
    (hs : ∀ a, a ≠ 0 → 4 * R ≤ ‖v a‖) (hs' : ∀ a, a ≠ 0 → 4 * R ≤ ‖v' a‖)
    (hb : Metric.ball 0 (2 * R) ⊆ Q) (hb' : Metric.ball 0 (2 * R) ⊆ Q') {ρ ρ' : Pos d → ℝ}
    (hρ : IsLatDensity v Q ρ) (hρ' : IsLatDensity v' Q' ρ')
    (heq : ∀ᵐ x, ‖x‖ < 2 * R → ρ x = ρ' x) :
    |excOn v Q ρ - excOn v' Q' ρ'| ≤
      (8 * C + 5 / 2) * ((tailOn Q R ρ).toReal + (tailOn Q' R ρ').toReal) := by
  obtain ⟨φ, a1, a2, a3, a4, a5⟩ := exists_bump (d := d) (β := Real.pi / 2) (m := 1) (R := R)
    (by positivity) one_pos hR (ε := 1 / 200) (by norm_num)
  obtain ⟨κ, b1, b2, b3, b4, b5⟩ := exists_bump (d := d) (β := 1) (m := 2) (R := R)
    one_pos two_pos hR (ε := 1 / 5) (by norm_num)
  simp only [one_mul] at a3 a4
  have hφ : IsHole v φ (2 * R) := ⟨a1, fun x => (a2 x).1, a4, fun a ha => by linarith [hs a ha]⟩
  have hφ' : IsHole v' φ (2 * R) := ⟨a1, fun x => (a2 x).1, a4, fun a ha => by linarith [hs' a ha]⟩
  have hκ : IsHole v κ (2 * R) := ⟨b1, fun x => (b2 x).1, fun x hx => b4 x (by linarith),
    fun a ha => by linarith [hs a ha]⟩
  have hκ' : IsHole v' κ (2 * R) := ⟨b1, fun x => (b2 x).1, fun x hx => b4 x (by linarith),
    fun a ha => by linarith [hs' a ha]⟩
  have hκR : ∀ x, ‖x‖ ≤ R / 2 → κ x = 1 := fun x hx => b3 x (by linarith)
  obtain ⟨d1, d2⟩ := hole_density hQ hR hb hκ (fun x => (b2 x).2) hκR b5 hρ
  obtain ⟨d1', d2'⟩ := hole_density hQ' hR hb' hκ' (fun x => (b2 x).2) hκR b5 hρ'
  -- notation
  set η : Pos d → ℝ := fun x => 1 - periodize v κ x with hη
  set η' : Pos d → ℝ := fun x => 1 - periodize v' κ x with hη'
  have hball : ∀ᵐ x, ‖x‖ < 2 * R → η x ^ 2 * ρ x = η' x ^ 2 * ρ' x := by
    filter_upwards [heq] with x hx h1
    have h2 : ‖x + v 0‖ < 2 * R := by simpa using h1
    have h3 : ‖x + v' 0‖ < 2 * R := by simpa using h1
    simp only [hη, hη']
    rw [hx h1, hκ.periodize_eq h2, hκ'.periodize_eq h3, map_zero, map_zero]
  have hsin : ∀ x, Real.sin (φ x) ≠ 0 → ‖x‖ < 2 * R := fun x hx =>
    hφ.norm_lt fun h0 => hx (by rw [h0, Real.sin_zero])
  -- the hole is not seen by the outer problem
  have hout : ∀ {B : Type} [AddCommGroup B] {w : B →+ Pos d}, IsHole w φ (2 * R) →
      IsHole w κ (2 * R) → ∀ x, Real.cos (periodize w φ x) ≠ 0 → periodize w κ x = 0 := by
    intro B _ w h1 h2 x hx
    refine periodize_eq_zero fun a => ?_
    by_contra h3
    have h4 : 2 * ‖x + w a‖ < 2 * R := by
      by_contra h5; exact h3 (b4 _ (not_lt.1 h5))
    have h6 : ‖x + w a‖ ≤ R := by linarith
    refine hx ?_
    rw [h1.periodize_eq (a := a) (by linarith), a3 _ h6, Real.cos_pi_div_two]
  -- splitting and gluing for one lattice and one density
  set S : Set (Pos d) := {x | R / 2 < ‖x‖ ∧ ‖x‖ < 2 * R} with hSdef
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  set c : ℝ := (Real.pi / 2 * 1 * (1 + 1 / 200) / R) ^ 2 with hc
  have hgφ : ∀ x, gradSq φ x ≤ c := fun x =>
    (gradSq_le_norm φ x).trans (pow_le_pow_left₀ (norm_nonneg _) (a5 x) 2)
  have hgφ0 : ∀ x, x ∉ S → gradSq φ x = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [sq_eq_zero_iff]
    by_cases h1 : ‖x‖ < 2 * R
    · have h2 : ‖x‖ ≤ R / 2 := by
        by_contra h3; exact hx ⟨not_le.1 h3, h1⟩
      have h4 : pd (fun y => Real.pi / 2 - φ y) j x = 0 :=
        pd_eq_zero_of_min (fun y => by have := (a2 y).2; linarith)
          (by rw [a3 x (by linarith)]; ring) j
      have h5 := (a1.differentiable (by simp) x).hasFDerivAt.const_sub (Real.pi / 2)
      simp only [pd] at h4 ⊢
      rw [h5.fderiv] at h4
      simpa using h4
    · exact pd_eq_zero_of_min (fun y => (a2 y).1) (a4 x (not_lt.1 h1)) j
  have one : ∀ {B : Type} [AddCommGroup B] {w : B →+ Pos d} {P : Set (Pos d)}, IsTiling w P →
      IsHole w φ (2 * R) → Metric.ball 0 (2 * R) ⊆ P → ∀ {σ : Pos d → ℝ}, IsLatDensity w P σ →
      latInf w σ ≤ innerInf (fun x => Real.sin (φ x)) σ +
        outerInf w (fun x => Real.cos (periodize w φ x)) σ ∧
      innerInf (fun x => Real.sin (φ x)) σ + outerInf w (fun x => Real.cos (periodize w φ x)) σ ≤
        latInf w σ + ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (σ x) := by
    intro B _ w P hP hh hbP σ hσ
    have cV : Measurable fun x => Real.cos (periodize w φ x) :=
      (Real.continuous_cos.comp (hh.contDiff_periodize hP).continuous).measurable
    constructor
    · refine latInf_le_inner_add_outer hP a1.sin.continuous.measurable
        cV (fun x => Real.abs_sin_le_one _)
        (fun x => Real.abs_cos_le_one _) (fun a x => by rw [periodize_add]) (fun x => ?_)
        hσ.periodic
      by_cases hx : ∃ a, φ (x + w a) ≠ 0
      · obtain ⟨a, ha⟩ := hx
        have h1 := hh.norm_lt ha
        rw [tsum_eq_single a fun b hb => by rw [hh.eq_zero h1 hb]; simp, hh.periodize_eq h1,
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Real.sin_sq_add_cos_sq,
          ENNReal.ofReal_one]
      · push Not at hx
        simp [hx, periodize_eq_zero hx]
    · refine (inner_add_outer_le hP hh hbP (fun j x => (abs_pd_le φ j x).trans (a5 x))
        σ).trans (add_le_add le_rfl ?_)
      have hSP : S ⊆ P := fun x hx => hbP (mem_ball_zero_iff.2 hx.2)
      calc ∫⁻ x in P, ENNReal.ofReal (gradSq φ x) * ENNReal.ofReal (σ x)
          ≤ ∫⁻ x in P, S.indicator (fun x => ENNReal.ofReal c * ENNReal.ofReal (σ x)) x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ S
            · rw [Set.indicator_of_mem hx]; gcongr; exact hgφ x
            · rw [hgφ0 x hx]; simp
        _ = _ := by
            rw [setLIntegral_indicator hSm, Set.inter_eq_left.2 hSP,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  obtain ⟨u₁, l₁⟩ := one hQ hφ hb hρ
  obtain ⟨u₂, l₂⟩ := one hQ' hφ' hb' hρ'
  obtain ⟨u₃, l₃⟩ := one hQ hφ hb d1
  obtain ⟨u₄, l₄⟩ := one hQ' hφ' hb' d1'
  -- the inner and the outer numbers agree
  have i₁ : innerInf (fun x => Real.sin (φ x)) ρ' = innerInf (fun x => Real.sin (φ x)) ρ :=
    innerInf_congr (heq.mono fun x hx h1 => (hx (hsin x h1)).symm)
  have i₂ : innerInf (fun x => Real.sin (φ x)) (fun x => η' x ^ 2 * ρ' x) =
      innerInf (fun x => Real.sin (φ x)) (fun x => η x ^ 2 * ρ x) :=
    innerInf_congr (hball.mono fun x hx h1 => (hx (hsin x h1)).symm)
  have o₁ : outerInf v (fun x => Real.cos (periodize v φ x)) (fun x => η x ^ 2 * ρ x) =
      outerInf v (fun x => Real.cos (periodize v φ x)) ρ :=
    outerInf_congr (.of_forall fun x h1 => by simp only [hη]; rw [hout hφ hκ x h1]; ring)
  have o₂ : outerInf v' (fun x => Real.cos (periodize v' φ x)) (fun x => η' x ^ 2 * ρ' x) =
      outerInf v' (fun x => Real.cos (periodize v' φ x)) ρ' :=
    outerInf_congr (.of_forall fun x h1 => by simp only [hη']; rw [hout hφ' hκ' x h1]; ring)
  set G₀ : ℝ≥0∞ := ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (ρ x) with hG₀
  have s₁ : ∫⁻ x in S, ENNReal.ofReal (ρ' x) = ∫⁻ x in S, ENNReal.ofReal (ρ x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae heq] with x h1 h2
    rw [h2 h1.2]
  have s₂ : ∫⁻ x in S, ENNReal.ofReal (η x ^ 2 * ρ x) ≤ ∫⁻ x in S, ENNReal.ofReal (ρ x) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hρ.nonneg] with x hx h0
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left h0 ?_)
    have h2 : ‖x + v 0‖ < 2 * R := by simpa using hx.2
    simp only [hη]
    rw [hκ.periodize_eq h2, map_zero, add_zero]
    nlinarith [(b2 x).1, (b2 x).2]
  have s₃ : ∫⁻ x in S, ENNReal.ofReal (η' x ^ 2 * ρ' x) =
      ∫⁻ x in S, ENNReal.ofReal (η x ^ 2 * ρ x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hball] with x h1 h2
    rw [h2 h1.2]
  have hG₀fin : G₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top hρ.mass (lintegral_mono_set fun x hx => hb (mem_ball_zero_iff.2 hx.2)))
  have g₂ : ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (ρ' x) = G₀ := by rw [s₁]
  have g₃ : ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (η x ^ 2 * ρ x) ≤ G₀ :=
    mul_le_mul_right s₂ _
  have g₄ : ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (η' x ^ 2 * ρ' x) ≤ G₀ := by
    rw [s₃]; exact g₃
  rw [i₁] at u₂ l₂
  rw [o₁] at u₃ l₃
  rw [i₂, o₂] at u₄ l₄
  rw [g₂] at l₂
  obtain ⟨f₁, B₁, -⟩ := hC ρ hρ
  obtain ⟨f₂, B₂, -⟩ := hC' ρ' hρ'
  obtain ⟨f₃, B₃, e₃⟩ := hC _ d1
  obtain ⟨f₄, B₄, e₄⟩ := hC' _ d1'
  have key := four_numbers hG₀fin u₁ u₂ u₃ u₄ l₁ l₂ (l₃.trans (add_le_add le_rfl g₃))
    (l₄.trans (add_le_add le_rfl g₄)) f₁ f₂ f₃ f₄
  -- the Thomas-Fermi terms cancel
  have hB : bulkOn Q ρ + bulkOn Q' (fun x => η' x ^ 2 * ρ' x) =
      bulkOn Q' ρ' + bulkOn Q (fun x => η x ^ 2 * ρ x) := by
    have hBm : MeasurableSet (Metric.ball (0 : Pos d) (2 * R)) := measurableSet_ball
    have far : ∀ {B : Type} [AddCommGroup B] {w : B →+ Pos d} {P : Set (Pos d)}, IsTiling w P →
        IsHole w κ (2 * R) → Metric.ball 0 (2 * R) ⊆ P → ∀ x ∈ P \ Metric.ball 0 (2 * R),
          periodize w κ x = 0 := fun hP hh hbP x hx => by
      rw [(hh.eq_on_cell hP hbP hx.1).1]
      exact hh.zero x (not_lt.1 fun h => hx.2 (mem_ball_zero_iff.2 h))
    have sp : ∀ {P : Set (Pos d)}, Metric.ball 0 (2 * R) ⊆ P → ∀ f : Pos d → ℝ≥0∞,
        ∫⁻ x in P, f x = (∫⁻ x in Metric.ball 0 (2 * R), f x) +
          ∫⁻ x in P \ Metric.ball 0 (2 * R), f x := fun {P} hP f => by
      rw [← lintegral_inter_add_sdiff f P hBm, Set.inter_eq_right.2 hP]
    have n₁ : ∫⁻ x in Q \ Metric.ball 0 (2 * R), ENNReal.ofReal (η x ^ 2 * ρ x) ^ (1 + 2 / d : ℝ) =
        ∫⁻ x in Q \ Metric.ball 0 (2 * R), ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ) :=
      setLIntegral_congr_fun (hQ.measurableSet.diff hBm) fun x hx => by
        simp only [hη]; rw [far hQ hκ hb x hx]; simp
    have n₂ : ∫⁻ x in Q' \ Metric.ball 0 (2 * R),
        ENNReal.ofReal (η' x ^ 2 * ρ' x) ^ (1 + 2 / d : ℝ) =
        ∫⁻ x in Q' \ Metric.ball 0 (2 * R), ENNReal.ofReal (ρ' x) ^ (1 + 2 / d : ℝ) :=
      setLIntegral_congr_fun (hQ'.measurableSet.diff hBm) fun x hx => by
        simp only [hη']; rw [far hQ' hκ' hb' x hx]; simp
    have n₃ : ∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (η' x ^ 2 * ρ' x) ^ (1 + 2 / d : ℝ) =
        ∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (η x ^ 2 * ρ x) ^ (1 + 2 / d : ℝ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hBm, ae_restrict_of_ae hball] with x h1 h2
      rw [h2 (mem_ball_zero_iff.1 h1)]
    have n₄ : ∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (ρ' x) ^ (1 + 2 / d : ℝ) =
        ∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hBm, ae_restrict_of_ae heq] with x h1 h2
      rw [h2 (mem_ball_zero_iff.1 h1)]
    simp only [bulkOn]
    rw [sp hb (fun x => ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ)),
      sp hb (fun x => ENNReal.ofReal (η x ^ 2 * ρ x) ^ (1 + 2 / d : ℝ)),
      sp hb' (fun x => ENNReal.ofReal (ρ' x) ^ (1 + 2 / d : ℝ)),
      sp hb' (fun x => ENNReal.ofReal (η' x ^ 2 * ρ' x) ^ (1 + 2 / d : ℝ)), n₁, n₂, n₃, n₄,
      ← mul_add, ← mul_add]
    congr 1
    ring
  -- constants
  have t₁ : tailOn Q R ρ ≠ ⊤ := hρ.tailOn_ne_top hR
  have t₂ : tailOn Q' R ρ' ≠ ⊤ := hρ'.tailOn_ne_top hR
  have tl : ∀ {P : Set (Pos d)} {σ : Pos d → ℝ}, gradOn P σ ≠ ⊤ → Metric.ball 0 (2 * R) ⊆ P →
      ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (σ x) ≤
        ENNReal.ofReal (5 / 2) * tailOn P R σ := by
    intro P σ h1 h2
    obtain ⟨G, hG⟩ := exists_grad_of_gradOn h1
    rw [tailOn_eq hG]
    refine le_trans ?_ (mul_le_mul_right le_add_self _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun x => ?_).trans
      (lintegral_mono_set fun x hx => ⟨h2 (mem_ball_zero_iff.2 hx.2), hx.1⟩)
    have hc0 : 0 ≤ c := sq_nonneg _
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by norm_num)]
    rcases le_total 0 (σ x) with h0 | h0
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [hc, div_pow, div_mul_eq_mul_div, mul_div_assoc']
      gcongr
      nlinarith [Real.pi_lt_d4, Real.pi_pos]
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc0 h0)]
      exact bot_le
  have hG₁ : G₀ ≤ ENNReal.ofReal (5 / 2) * tailOn Q R ρ := tl hρ.grad hb
  have hG₂ : G₀ ≤ ENNReal.ofReal (5 / 2) * tailOn Q' R ρ' := g₂ ▸ tl hρ'.grad hb'
  clear_value G₀
  have q₁ := ENNReal.toReal_mono (by finiteness) d2
  have q₂ := ENNReal.toReal_mono (by finiteness) d2'
  have q₃ := ENNReal.toReal_mono (by finiteness) hG₁
  have q₄ := ENNReal.toReal_mono (by finiteness) hG₂
  have q₅ := congrArg ENNReal.toReal hB
  rw [ENNReal.toReal_add B₁ B₄, ENNReal.toReal_add B₂ B₃] at q₅
  rw [ENNReal.toReal_mul] at q₁ q₂ q₃ q₄
  rw [ENNReal.toReal_ofReal (by norm_num)] at q₃ q₄
  norm_num at q₁ q₂
  have r₁ := mul_le_mul_of_nonneg_left q₁ C.2
  have r₂ := mul_le_mul_of_nonneg_left q₂ C.2
  simp only [excOn, NNReal.val_eq_coe] at e₃ e₄ key r₁ r₂ ⊢
  rw [abs_le] at e₃ e₄ key ⊢
  constructor <;> nlinarith [e₃.1, e₃.2, e₄.1, e₄.2, key.1, key.2]

end Compare

end NextOrder.Loc
