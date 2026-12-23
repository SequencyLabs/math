/-
Kinetic energy at prescribed density: the negative part of a bounded operator as a time series.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Patch
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# The certificate (`notes/proof/LOWER.md`, Lemmas 10 and 11)

`opNeg D = ½(|D| - D)` is the negative part `D_-` of a bounded self-adjoint operator on an abstract
Hilbert space (the functional calculus does not elaborate on `Lp`; apply the results to `Lp`).

* `opNeg_nonneg`, `opNeg_add_nonneg`: `D_- ≥ 0` and `D_- + D ≥ 0`.
* `hasSum_opNeg`: if `‖D‖ ≤ M`, then `⟨v, D_- v⟩ + ½ ⟨v, D v⟩` is the sum over `k ∈ ℕ` of
  `M c_k (¾ ‖v‖² - Re ⟨v, U_D((k+1)/(2M)) v⟩ + ¼ Re ⟨v, U_D(2(k+1)/(2M)) v⟩)` with
  `c_k = cosCoef k = 2/(π² (k+1)²)`, `∑ c_k = 1/3`.  The index `n ≥ 1` of `LOWER.md` is `k + 1`.
* `hasSum_opNeg_sub`: the same for the difference of two operators.
* `inner_opNeg_const` (Lemma 11): for the patch operator with a constant potential `s`,
  `⟨φ^x, (D_s)_- φ^x⟩ = frozen Λ n φ s = ∫ |φ|² (s - θ_n)₊`, and `ofReal_mul_frozen` is its value
  `∫ |φ|² (Λ² + Λ s - |ξ|²)₊` after multiplication by `Λ`.

Departure from `LOWER.md`: Lemma 11 is proved with the uniqueness of the positive square root
(`opNeg_eq_of_sq`) in place of the time series.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Topology
open scoped ENNReal NNReal InnerProductSpace SchwartzMap ComplexConjugate ComplexOrder

namespace Kinetic

/-! ## The series for `|x|` -/

section Series

/-- `c_k = 2/(π² (k+1)²)`. -/
def cosCoef (k : ℕ) : ℝ := 2 / Real.pi ^ 2 * (1 / (k + 1 : ℝ) ^ 2)

/-- One term of the series for `|x|`. -/
def cosTerm (k : ℕ) (x : ℝ) : ℝ := cosCoef k * (3 / 4 - Real.cos (2 * Real.pi * (k + 1 : ℝ) * x) +
  1 / 4 * Real.cos (2 * Real.pi * (2 * (k + 1 : ℝ)) * x))

theorem cosCoef_nonneg (k : ℕ) : 0 ≤ cosCoef k := by unfold cosCoef; positivity

/-- `∑ c_k = 1/3`. -/
theorem hasSum_cosCoef : HasSum cosCoef (1 / 3) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
  have h2 := h.mul_left (2 / Real.pi ^ 2)
  have := Real.pi_pos.ne'
  convert! h2 using 1
  · funext k
    simp [cosCoef]
  · simp
    field_simp
    norm_num

/-- `|x|` as a cosine series, for `|x| ≤ 1/2`. -/
theorem hasSum_cosTerm {x : ℝ} (hx : |x| ≤ 1 / 2) : HasSum (fun k => cosTerm k x) |x| := by
  have h0 := abs_nonneg x
  have h1 := hasSum_one_sub_cos (x := |x|) ⟨h0, by linarith⟩
  have h2 := hasSum_one_sub_cos (x := 2 * |x|) ⟨by linarith, by linarith⟩
  have h := (h1.sub (h2.mul_left (1 / 4))).mul_left (2 / Real.pi ^ 2)
  have e : ∀ a : ℝ, Real.cos (a * |x|) = Real.cos (a * x) := fun a => by
    rcases abs_choice x with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  convert! h using 1
  · ext k
    have e2 : Real.cos (2 * Real.pi * (k + 1 : ℝ) * (2 * |x|)) =
        Real.cos (2 * Real.pi * (2 * (k + 1 : ℝ)) * x) := by
      rw [← e]
      congr 1
      ring
    rw [e2, e, cosTerm, cosCoef]
    ring
  · have := Real.pi_pos.ne'
    field_simp
    ring

theorem abs_cosTerm_le (k : ℕ) (x : ℝ) : ‖cosTerm k x‖ ≤ 2 * cosCoef k := by
  have h1 := Real.abs_cos_le_one (2 * Real.pi * (k + 1 : ℝ) * x)
  have h2 := Real.abs_cos_le_one (2 * Real.pi * (2 * (k + 1 : ℝ)) * x)
  rw [cosTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg (cosCoef_nonneg k), mul_comm,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (cosCoef_nonneg k)
  rw [abs_le] at *
  constructor <;> linarith

end Series

/-! ## The negative part of a bounded operator -/

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The negative part `D_- = ½(|D| - D)`. -/
def opNeg (D : H →L[ℂ] H) : H →L[ℂ] H := (1 / 2 : ℂ) • (CFC.abs D - D)

theorem opNeg_eq_cfc {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) :
    opNeg D = cfc (fun s : ℝ => 1 / 2 * (|s| - s)) D := by
  have h1 : CFC.abs D = cfc (fun s : ℝ => |s|) D := by
    rw [CFC.abs_eq_cfc_norm D hD]
    rfl
  rw [cfc_const_mul (1 / 2 : ℝ) (fun s : ℝ => |s| - s) D, cfc_sub (fun s : ℝ => |s|) _ D,
    cfc_id' ℝ D, ← h1, opNeg, ← Complex.coe_smul]
  norm_num

/-- `D_- ≥ 0`. -/
theorem opNeg_nonneg {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) : 0 ≤ opNeg D := by
  rw [opNeg_eq_cfc hD]
  exact cfc_nonneg fun s _ => by linarith [le_abs_self s]

/-- `D_- + D ≥ 0`. -/
theorem opNeg_add_nonneg {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) : 0 ≤ opNeg D + D := by
  have h : opNeg D + D = cfc (fun s : ℝ => 1 / 2 * (|s| - s) + s) D := by
    rw [cfc_add D (fun s : ℝ => 1 / 2 * (|s| - s)) (fun s => s), ← opNeg_eq_cfc hD, cfc_id' ℝ D]
  rw [h]
  exact cfc_nonneg fun s _ => by linarith [neg_abs_le s]

/-- If `A ≥ 0` and `A² = D²`, then `|D| = A`. -/
theorem opNeg_eq_of_sq {D A : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hA : 0 ≤ A)
    (h : A * A = D * D) : opNeg D = (1 / 2 : ℂ) • (A - D) := by
  rw [opNeg, CFC.abs, hD.star_eq, CFC.sqrt_unique h hA]

/-- One term of the series under the functional calculus. -/
theorem cfc_cosTerm {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (c a b : ℝ) :
    cfc (fun s : ℝ => c * (3 / 4 - Real.cos (a * s) + 1 / 4 * Real.cos (b * s))) D =
      c • ((3 / 4 : ℝ) • (1 : H →L[ℂ] H) - cfc (fun s : ℝ => Real.cos (a * s)) D +
        (1 / 4 : ℝ) • cfc (fun s : ℝ => Real.cos (b * s)) D) := by
  have h1 : ContinuousOn (fun s : ℝ => Real.cos (a * s)) (spectrum ℝ D) := by fun_prop
  have h2 : ContinuousOn (fun s : ℝ => Real.cos (b * s)) (spectrum ℝ D) := by fun_prop
  have h3 : ContinuousOn (fun _ : ℝ => (3 / 4 : ℝ)) (spectrum ℝ D) := continuousOn_const
  rw [cfc_const_mul c (fun s : ℝ => 3 / 4 - Real.cos (a * s) + 1 / 4 * Real.cos (b * s)) D
      ((h3.sub h1).add (h2.const_mul _)),
    cfc_add D (fun s : ℝ => 3 / 4 - Real.cos (a * s)) (fun s : ℝ => 1 / 4 * Real.cos (b * s))
      (h3.sub h1) (h2.const_mul _),
    cfc_sub (fun _ : ℝ => 3 / 4) (fun s : ℝ => Real.cos (a * s)) D h3 h1,
    cfc_const (3 / 4 : ℝ) D hD, cfc_const_mul (1 / 4 : ℝ) _ D h2, Algebra.algebraMap_eq_smul_one]

/-- If `A ≥ 0` and `A² = D²`, then `⟨v, D_- v⟩ = ½ (⟨v, A v⟩ - ⟨v, D v⟩)`. -/
theorem re_inner_opNeg_of_sq {D A : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hA : 0 ≤ A)
    (h : A * A = D * D) (v : H) : (⟪v, opNeg D v⟫_ℂ).re =
      1 / 2 * ((⟪v, A v⟫_ℂ).re - (⟪v, D v⟫_ℂ).re) := by
  have h1 : opNeg D v = ((1 / 2 : ℝ) : ℂ) • (A v - D v) := by
    rw [opNeg_eq_of_sq hD hA h]
    simp
  rw [h1, inner_smul_right, inner_sub_right, Complex.re_ofReal_mul, Complex.sub_re]

/-- `⟨v, |D| v⟩ / (2M)` as a series over the discrete times `(k+1)/(2M)`. -/
theorem hasSum_inner_abs {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) {M : ℝ} (hM : 0 < M)
    (hn : ‖D‖ ≤ M) (v : H) :
    HasSum (fun k : ℕ => cosCoef k * (3 / 4 * ‖v‖ ^ 2 -
        (⟪v, evol D ((k + 1) * (1 / (2 * M))) v⟫_ℂ).re +
          1 / 4 * (⟪v, evol D (2 * (k + 1) * (1 / (2 * M))) v⟫_ℂ).re))
      (1 / (2 * M) * (⟪v, CFC.abs D v⟫_ℂ).re) := by
  set τ : ℝ := 1 / (2 * M) with hτ
  have hτ0 : 0 < τ := by positivity
  let L : (H →L[ℂ] H) →L[ℝ] ℝ := Complex.reCLM ∘L ((innerSL ℂ v).restrictScalars ℝ) ∘L
    ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ)
  have hL : ∀ A, L A = (⟪v, A v⟫_ℂ).re := fun A => rfl
  have hs : ∀ s ∈ spectrum ℝ D, |τ * s| ≤ 1 / 2 := by
    intro s hs
    have h1 : |s| ≤ M := by simpa using (spectrum.norm_le_norm_of_mem hs).trans hn
    rw [abs_mul, abs_of_pos hτ0, hτ]
    calc 1 / (2 * M) * |s| ≤ 1 / (2 * M) * M := by gcongr
      _ = 1 / 2 := by field_simp
  have h1 : TendstoUniformlyOn (fun (F : Finset ℕ) (s : ℝ) => ∑ k ∈ F, cosTerm k (τ * s))
      (fun s => |τ * s|) atTop (spectrum ℝ D) := by
    refine (tendstoUniformlyOn_tsum (hasSum_cosCoef.summable.mul_left 2)
      (f := fun k s => cosTerm k (τ * s)) (fun k s _ => abs_cosTerm_le k _)).congr_right
        fun s hs' => (hasSum_cosTerm (hs s hs')).tsum_eq
  have hc : ∀ k, Continuous fun s : ℝ => cosTerm k (τ * s) := fun k => by
    unfold cosTerm
    fun_prop
  have h2 := tendsto_cfc_fun h1
    (.of_forall fun F => (continuous_finsetSum _ fun k _ => hc k).continuousOn)
  have h3 := (L.continuous.tendsto _).comp h2
  have e0 : CFC.abs D = cfc (fun s : ℝ => |s|) D := by
    rw [CFC.abs_eq_cfc_norm D hD]
    rfl
  have e1 : L (cfc (fun s : ℝ => |τ * s|) D) = τ * (⟪v, CFC.abs D v⟫_ℂ).re := by
    simp only [abs_mul, abs_of_pos hτ0]
    rw [cfc_const_mul .., map_smul, hL, smul_eq_mul, e0]
  rw [e1] at h3
  refine Tendsto.congr (fun F => ?_) h3
  rw [Function.comp_apply, show (fun s : ℝ => ∑ k ∈ F, cosTerm k (τ * s)) =
    ∑ k ∈ F, fun s => cosTerm k (τ * s) by ext s; simp,
    cfc_sum _ _ _ (fun k _ => (hc k).continuousOn), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : cfc (fun s : ℝ => cosTerm k (τ * s)) D = cosCoef k • ((3 / 4 : ℝ) • (1 : H →L[ℂ] H)
      - cfc (fun s : ℝ => Real.cos (2 * Real.pi * ((k + 1) * τ) * s)) D
      + (1 / 4 : ℝ) • cfc (fun s : ℝ => Real.cos (2 * Real.pi * (2 * (k + 1) * τ) * s)) D) := by
    rw [← cfc_cosTerm hD]
    refine cfc_congr fun s _ => ?_
    simp only [cosTerm]
    ring_nf
  rw [e2]
  have h7 : ∀ (a : ℝ) (X Y Z : H →L[ℂ] H), L (a • ((3 / 4 : ℝ) • X - Y + (1 / 4 : ℝ) • Z))
      = a * (3 / 4 * L X - L Y + 1 / 4 * L Z) := fun a X Y Z => by
    simp only [map_smul, map_add, map_sub, smul_eq_mul]
  rw [h7, hL, hL, hL, ← re_inner_evol_eq_cfc hD, ← re_inner_evol_eq_cfc hD]
  have h6 : (⟪v, (1 : H →L[ℂ] H) v⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [show (1 : H →L[ℂ] H) v = v from rfl, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h6]

theorem re_inner_opNeg (D : H →L[ℂ] H) (v : H) : (⟪v, opNeg D v⟫_ℂ).re =
    1 / 2 * (⟪v, CFC.abs D v⟫_ℂ).re - 1 / 2 * (⟪v, D v⟫_ℂ).re := by
  have h : opNeg D v = ((1 / 2 : ℝ) : ℂ) • (CFC.abs D v - D v) := by
    rw [opNeg]
    simp
  rw [h, inner_smul_right, inner_sub_right, Complex.re_ofReal_mul, Complex.sub_re]
  ring

/-- **Lemma 10**: the time series for the negative part. -/
theorem hasSum_opNeg {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) {M : ℝ} (hM : 0 < M)
    (hn : ‖D‖ ≤ M) (v : H) :
    HasSum (fun k : ℕ => M * (cosCoef k * (3 / 4 * ‖v‖ ^ 2 -
        (⟪v, evol D ((k + 1) * (1 / (2 * M))) v⟫_ℂ).re +
          1 / 4 * (⟪v, evol D (2 * (k + 1) * (1 / (2 * M))) v⟫_ℂ).re)))
      ((⟪v, opNeg D v⟫_ℂ).re + 1 / 2 * (⟪v, D v⟫_ℂ).re) := by
  convert! (hasSum_inner_abs hD hM hn v).mul_left M using 1
  rw [re_inner_opNeg]
  field_simp
  ring

/-- **Lemma 10 for a difference**: the constant terms cancel. -/
theorem hasSum_opNeg_sub {D D' : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D')
    {M : ℝ} (hM : 0 < M) (hn : ‖D‖ ≤ M) (hn' : ‖D'‖ ≤ M) (v : H) :
    HasSum (fun k : ℕ => M * (cosCoef k *
        (-(⟪v, (evol D ((k + 1) * (1 / (2 * M))) - evol D' ((k + 1) * (1 / (2 * M)))) v⟫_ℂ).re +
          1 / 4 * (⟪v, (evol D (2 * (k + 1) * (1 / (2 * M))) -
            evol D' (2 * (k + 1) * (1 / (2 * M)))) v⟫_ℂ).re)))
      ((⟪v, opNeg D v⟫_ℂ).re - (⟪v, opNeg D' v⟫_ℂ).re + 1 / 2 * (⟪v, (D - D') v⟫_ℂ).re) := by
  convert! (hasSum_opNeg hD hM hn v).sub (hasSum_opNeg hD' hM hn' v) using 1
  · funext k
    simp only [_root_.sub_apply, inner_sub_right, Complex.sub_re]
    ring
  · simp only [_root_.sub_apply, inner_sub_right, Complex.sub_re]
    ring

end Operator

/-! ## Constant input -/

section Constant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `∫ |φ|² (s - θ_n)₊`. -/
def frozen (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (s : ℝ) : ℝ :=
  ∫ ξ, max (s - patchTheta Λ n ξ) 0 * ‖φ ξ‖ ^ 2

variable {Λ : ℝ} {n : E} {φ : 𝓢(E, ℂ)}

/-- `|(φ^x)^| = |φ|`. -/
theorem norm_fourier_shift_checkLp (φ : 𝓢(E, ℂ)) (x : E) :
    ∀ᵐ ξ, ‖(𝓕 (shift x (checkLp φ)) : Lp ℂ 2 (volume : Measure E)) ξ‖ = ‖φ ξ‖ := by
  filter_upwards [fourier_shift_ae x (checkLp φ), fourier_checkLp_ae φ] with ξ h1 h2
  rw [h1, h2, norm_smul, Circle.norm_coe, one_mul]

theorem integrable_frozen (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (s : ℝ) :
    Integrable fun ξ => max (s - patchTheta Λ n ξ) 0 * ‖φ ξ‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_bound_of_memLp_top (memLp_patchTheta Λ n)
  have h1 : Integrable fun ξ => ‖φ ξ‖ ^ 2 :=
    (φ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  refine h1.bdd_mul (c := |s| + C)
    ((measurable_const.sub (measurable_patchTheta Λ n)).max measurable_const).aestronglyMeasurable
      (hC.mono fun ξ hξ => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs] at hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hξ))
  linarith [le_abs_self s, neg_abs_le (patchTheta Λ n ξ)]

theorem frozen_nonneg (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) (s : ℝ) : 0 ≤ frozen Λ n φ s :=
  integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)

/-- `frozen` is Lipschitz in `s`, hence continuous. -/
theorem continuous_frozen (Λ : ℝ) (n : E) (φ : 𝓢(E, ℂ)) : Continuous (frozen Λ n φ) := by
  -- `|max (s - θ) 0 - max (s' - θ) 0| ≤ |s - s'|`, so `|frozen s - frozen s'| ≤ |s-s'| ∫ |φ|²`.
  have h1 : Integrable fun ξ => ‖φ ξ‖ ^ 2 :=
    (φ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  refine (LipschitzWith.of_dist_le_mul (K := (∫ ξ, ‖φ ξ‖ ^ 2).toNNReal) fun s s' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _),
    frozen, frozen, ← integral_sub (integrable_frozen Λ n φ s) (integrable_frozen Λ n φ s'),
    ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h1.mul_const _) (.of_forall fun ξ => ?_)
  rw [← sub_mul, norm_mul, norm_pow, norm_norm, mul_comm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) (sq_nonneg _)
  rw [sub_sub_sub_cancel_right, sub_self, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

/-- **Lemma 11**: the value of the certificate for a constant potential. -/
theorem inner_opNeg_const (hφ : IsPatchSymbol Λ n φ) (s : ℝ) (x : E) :
    (⟪shift x (checkLp φ), opNeg (patchD Λ n fun _ => s) (shift x (checkLp φ))⟫_ℂ).re =
      frozen Λ n φ s := by
  -- `D_s = m(p)` with `m = θ - s S²` (`patchOp_const`), and `|m|(p) ≥ 0` has the square `D_s²`.
  set m : E → ℝ := fun ξ => patchTheta Λ n ξ - s * patchS Λ n ξ ^ 2 with hm
  have hmm : Measurable m :=
    (measurable_patchTheta Λ n).sub (((measurable_patchS Λ n).pow_const 2).const_mul s)
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_memLp_top (memLp_patchTheta Λ n)
  have hmb : ∀ᵐ ξ, |m ξ| ≤ C + |s| := hC.mono fun ξ hξ => by
    rw [Complex.norm_real, Real.norm_eq_abs] at hξ
    refine (abs_sub _ _).trans (add_le_add hξ ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg s)
      (pow_le_one₀ (abs_nonneg _) (abs_patchS_le Λ n ξ))
  have hmL : MemLp (fun ξ => (m ξ : ℂ)) ∞ (volume : Measure E) :=
    memLp_top_of_bound (Complex.measurable_ofReal.comp hmm).aestronglyMeasurable (C + |s|)
      (hmb.mono fun ξ hξ => by simpa using hξ)
  have haL : MemLp (fun ξ => ((|m ξ| : ℝ) : ℂ)) ∞ (volume : Measure E) :=
    memLp_top_of_bound (Complex.measurable_ofReal.comp
      (continuous_abs.measurable.comp hmm)).aestronglyMeasurable (C + |s|)
        (hmb.mono fun ξ hξ => by simpa using hξ)
  have hD : (patchD Λ n fun _ => s) = fourierMul fun ξ => (m ξ : ℂ) :=
    patchOp_const (memLp_patchTheta Λ n) (memLp_patchS Λ n) s
  set A : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    fourierMul fun ξ => ((|m ξ| : ℝ) : ℂ) with hA
  have hA0 : 0 ≤ A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨(isSelfAdjoint_fourierMul _).isSymmetric, fun f => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re, hA,
      (inner_fourierMul_self haL f).2]
    exact integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hA2 : A * A = (patchD Λ n fun _ => s) * patchD Λ n fun _ => s := by
    rw [hD, hA, ← fourierMul_mul haL haL, ← fourierMul_mul hmL hmL]
    refine fourierMul_congr (.of_forall fun ξ => ?_)
    simp only [← Complex.ofReal_mul, abs_mul_abs_self]
  set f := shift x (checkLp φ) with hf
  rw [re_inner_opNeg_of_sq (isSelfAdjoint_patchD Λ n _) hA0 hA2, hD, hA,
    (inner_fourierMul_self haL f).2, (inner_fourierMul_self hmL f).2, Complex.ofReal_re,
    Complex.ofReal_re, ← integral_sub (inner_fourierMul_self haL f).1
      (inner_fourierMul_self hmL f).1, ← integral_const_mul, frozen]
  refine integral_congr_ae ((norm_fourier_shift_checkLp φ x).mono fun ξ hξ => ?_)
  simp only
  rw [hξ]
  rcases le_or_gt 1 ‖ξ - Λ • n‖ with h | h
  · rw [hφ.eq_zero ξ h]
    simp
  · rw [hm]
    simp only
    rw [patchS_eq_one h.le, one_pow, mul_one, ← sub_mul, ← mul_assoc]
    congr 1
    rcases le_total (patchTheta Λ n ξ - s) 0 with h0 | h0
    · rw [abs_of_nonpos h0, max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg h0, max_eq_right (by linarith)]
      ring

/-- `Λ ∫ |φ|² (s - θ_n)₊ = ∫ |φ|² (Λ² + Λ s - |ξ|²)₊` in `[0,∞]`. -/
theorem ofReal_mul_frozen (hφ : IsPatchSymbol Λ n φ) (hΛ : 0 < Λ) (hn : ‖n‖ = 1) (s : ℝ) :
    ENNReal.ofReal (Λ * frozen Λ n φ s) =
      ∫⁻ ξ, ‖φ ξ‖ₑ ^ 2 * ENNReal.ofReal (Λ ^ 2 + Λ * s - ‖ξ‖ ^ 2) := by
  rw [frozen, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((integrable_frozen Λ n φ s).const_mul Λ)
    (.of_forall fun ξ => mul_nonneg hΛ.le (mul_nonneg (le_max_right _ _) (sq_nonneg _)))]
  refine lintegral_congr fun ξ => ?_
  rcases le_or_gt 1 ‖ξ - Λ • n‖ with h | h
  · rw [hφ.eq_zero ξ h]
    simp
  · rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hΛ.le (le_max_right _ _)), ofReal_norm_sq,
      mul_comm, mul_max_of_nonneg _ _ hΛ.le, mul_sub, mul_patchTheta hΛ.ne' hn h.le, mul_zero]
    congr 1
    rw [show Λ * s - (‖ξ‖ ^ 2 - Λ ^ 2) = Λ ^ 2 + Λ * s - ‖ξ‖ ^ 2 by ring]
    rcases le_total 0 (Λ ^ 2 + Λ * s - ‖ξ‖ ^ 2) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]

end Constant

end Kinetic
