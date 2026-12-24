module

public import NextOrder.Fourth.Rods.ToolsPackets

/-!
# T2: decay of matrix elements of packets in the displacement

The filtered packet `pkf h z f v = f(hD)U_zv` is in the balls `InW k` at `z`, with a constant that
decreases like every power of `1/(1+|ξ|)`, `z = (q,ξ)`.  If `u` is in a ball at another centre `z'`
with the same scales `√h`, then `⟨f(hD)U_zv, u⟩` decays like every power of
`1/(1+|z-z'|/√h)` (`inner_pkf_InW`; from `inner_InW_decay` for each coordinate).

`pkf_sub_pk`: for a momentum in the ball where `χ = 1`, with a margin, `χ(hD)U_zv` is `U_zv` up to
`O(h^N)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R6

/-- The filtered packet is given by a Schwartz function. -/
theorem exists_pkf_eq_toLp (f v : 𝓢(Pos d, ℂ)) {h : ℝ} (hh : 0 < h) (z : Phase d) :
    ∃ ψ : 𝓢(Pos d, ℂ), pkf h z f v = ψ.toLp 2 (volume : Measure (Pos d)) :=
  ⟨_, (Ret.pk_ops (CbB.const 1 0) (CbB.const (d := d) 1 0) hh z v).2.2.1 f⟩

/-- From the coordinates to the norm. -/
theorem one_add_pow_mul_le {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {k : ℕ}
    {X S Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h0 : X ≤ S) (hS : ∀ i, r i ^ k * X ≤ S)
    (hYr : Y ≤ ∑ i, r i) : (1 + Y) ^ k * X ≤ (Fintype.card ι + 1 : ℝ) ^ (k + 1) * S := by
  have h1 := Op.Point.sum_pow_le (fun i : Option ι => i.elim 1 fun j => r j)
    (by rintro (_ | j) <;> simp [hr]) k
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, one_pow, Fintype.card_option,
    Nat.cast_add, Nat.cast_one] at h1
  have h2 : (1 + ∑ i, r i ^ k) * X ≤ (Fintype.card ι + 1 : ℝ) * S := by
    have h3 : ∑ i, r i ^ k * X ≤ ∑ _i : ι, S := Finset.sum_le_sum fun i _ => hS i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    rw [add_mul, one_mul, Finset.sum_mul]
    linarith
  calc (1 + Y) ^ k * X ≤ (1 + ∑ i, r i) ^ k * X := by gcongr
    _ ≤ ((Fintype.card ι + 1 : ℝ) ^ k * (1 + ∑ i, r i ^ k)) * X := by gcongr
    _ = (Fintype.card ι + 1 : ℝ) ^ k * ((1 + ∑ i, r i ^ k) * X) := by ring
    _ ≤ (Fintype.card ι + 1 : ℝ) ^ k * ((Fintype.card ι + 1 : ℝ) * S) := by gcongr
    _ = _ := by ring

/-- The displacement is bounded by the sum of the coordinates. -/
theorem displacement_le_sum {h : ℝ} (hh : 0 < h) (z z' : Phase d) :
    (‖z'.1 - z.1‖ + ‖z'.2 - z.2‖) / √h ≤ ∑ i, |cenDist (cen h z) (cen h z') i| := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  rw [Fintype.sum_sum_type]
  simp only [cenDist, cen, abs_div, abs_of_pos hs]
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  gcongr
  · exact Op.norm_le_sum_abs (z'.1 - z.1)
  · exact Op.norm_le_sum_abs (z'.2 - z.2)

end R6

open R6

/-- The filtered packet belongs to every class at its centre, with a constant that decreases in the
momentum. -/
theorem pkf_mem_InW (f v : 𝓢(Pos d, ℂ)) (k l : ℕ) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
    ∀ z : Phase d, (cen h z).InW k (A * ((1 + ‖z.2‖) ^ l)⁻¹) (pkf h z f v) :=
  Op.InW_pkf f v k l

/-- T2.  Decay in the displacement; no propagation inside. -/
theorem inner_pkf_InW (f v : 𝓢(Pos d, ℂ)) (k l : ℕ) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
    ∀ z z' : Phase d, ∀ (C : ℝ) (u : L2 d), 0 ≤ C → (cen h z').InW k C u →
      ‖⟪pkf h z f v, u⟫_ℂ‖ ≤ A * C *
        ((1 + (‖z'.1 - z.1‖ + ‖z'.2 - z.2‖) / √h) ^ k)⁻¹ * ((1 + ‖z.2‖) ^ l)⁻¹ := by
  obtain ⟨A, hA, H⟩ := pkf_mem_InW f v k l
  refine ⟨(Fintype.card (Fin d ⊕ Fin d) + 1 : ℝ) ^ (k + 1) * (2 ^ k * A), by positivity,
    fun h hh hh1 z z' C u hC hu => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hz := H h hh hh1 z
  obtain ⟨ψ, hψ⟩ := exists_pkf_eq_toLp f v hh z
  rw [hψ] at hz ⊢
  set P := ((1 + ‖z.2‖) ^ l)⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  set X := ‖⟪ψ.toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ with hX
  have h0 : X ≤ 2 ^ k * (A * P * C) := by
    have h1 : X ≤ A * P * C := (norm_inner_le_norm _ _).trans
      (mul_le_mul (hz.norm_le (by positivity)) (hu.norm_le hC) (norm_nonneg _) (by positivity))
    exact h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
  have h2 := one_add_pow_mul_le (r := fun i => |cenDist (cen h z) (cen h z') i|)
    (fun i => abs_nonneg _) (norm_nonneg _) (by positivity) h0
    (fun i => inner_InW_decay (c := cen h z) (c' := cen h z') rfl rfl i k _ _ ψ u
      (by positivity) hC hz hu) (displacement_le_sum hh z z')
  have h3 : 0 < (1 + (‖z'.1 - z.1‖ + ‖z'.2 - z.2‖) / √h) ^ k := by positivity
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h3, mul_comm X]
  exact h2.trans_eq (by ring)

/-- `χ(hD)U_zv = U_zv` up to `O(h^N)` where `χ = 1`. -/
theorem pkf_sub_pk {B : ℝ} (C : Cut d B) (v : 𝓢(Pos d, ℂ)) (N : ℕ) : ∃ A, 0 ≤ A ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ z : Phase d, ‖z.2‖ ^ 2 ≤ B + 1 →
      ‖pkf h z C.χS v - pk h z v‖ ≤ A * h ^ N := by
  have ht : (fun κ : Pos d => (((1 + ‖κ‖ ^ 2) ^ N : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  set G : 𝓢(Pos d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun κ : Pos d => (((1 + ‖κ‖ ^ 2) ^ N : ℝ) : ℂ)) (𝓕 v) with hG
  have hK := C.K_pos
  have hgap := C.gap
  set δ := C.K - √(max (B + 1) 0) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, Real.sqrt_lt' hK]
    exact max_lt (by linarith) (by positivity)
  have hpi := Real.pi_pos
  refine ⟨(2 * Real.pi / δ) ^ (2 * N) * ‖G.toLp 2 (volume : Measure (Pos d))‖, by positivity,
    fun h hh _ z hz => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hops := Ret.pk_ops (CbB.const 1 0) (CbB.const (d := d) 1 0) hh z
  have ht' : (fun κ : Pos d => C.χS (z.2 + (2 * Real.pi * √h) • κ)).HasTemperateGrowth := by
    refine C.χS.hasTemperateGrowth.comp (g := C.χS)
      (f := fun κ : Pos d => z.2 + (2 * Real.pi * √h) • κ) ?_
    fun_prop
  -- the symbol
  have hsym (y : Pos d) : |C.χ (z.2 + y) - 1| ≤ (‖y‖ / δ) ^ (2 * N) := by
    rcases le_or_gt ‖z.2 + y‖ C.K with h1 | h1
    · rw [C.χ_eq _ h1, sub_self, abs_zero]; positivity
    · have h2 : ‖z.2‖ ≤ √(max (B + 1) 0) :=
        Real.le_sqrt_of_sq_le (hz.trans (le_max_left _ _))
      have h3 : δ ≤ ‖y‖ := by
        have := norm_add_le z.2 y
        rw [hδ]; linarith
      have h4 := C.χ_mem (z.2 + y)
      calc |C.χ (z.2 + y) - 1| ≤ 1 := abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
        _ ≤ _ := one_le_pow₀ ((one_le_div hδ0).2 h3)
  have e0 : pkf h z C.χS v - pk h z v = pkf h z C.χS v - (1 : ℂ) • pk h z v := by rw [one_smul]
  rw [e0, (hops v).2.2.1 C.χS, ← Ret.pk_sub_smul hh, (hops _).2.2.2,
    ← SchwartzMap.norm_fourier_toL2_eq]
  have h1 : ‖(𝓕 ((SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => C.χS (z.2 + (2 * Real.pi * √h) • κ))) v - (1 : ℂ) • v)).toLp 2
        (volume : Measure (Pos d))‖ ≤ ((2 * Real.pi / δ) ^ (2 * N) * h ^ N) *
      ‖G.toLp 2 (volume : Measure (Pos d))‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ((SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => C.χS (z.2 + (2 * Real.pi * √h) • κ))) v - (1 : ℂ) • v)) two_ne_zero volume,
      G.coeFn_toLp two_ne_zero volume] with κ e1 e2
    rw [e1, e2, FourierTransform.fourier_sub, FourierTransform.fourier_smul,
      SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq, _root_.sub_apply,
      _root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht', hG,
      SchwartzMap.smulLeftCLM_apply_apply ht, ← sub_smul, norm_smul, norm_smul, ← mul_assoc]
    gcongr
    rw [C.χS_apply, ← ofReal_one, ← ofReal_sub, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    refine (hsym _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 * Real.pi * √h * ‖κ‖ / δ) ^ (2 * N)
        = (2 * Real.pi / δ) ^ (2 * N) * (√h ^ 2) ^ N * (‖κ‖ ^ 2) ^ N := by
          rw [← pow_mul, ← pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ (2 * Real.pi / δ) ^ (2 * N) * h ^ N * (1 + ‖κ‖ ^ 2) ^ N := by
          rw [Real.sq_sqrt hh.le]; gcongr; linarith
  exact h1.trans_eq (by ring)

end NextOrder.Fourth.Rods
