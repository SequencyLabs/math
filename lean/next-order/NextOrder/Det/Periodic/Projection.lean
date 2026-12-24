module

public import NextOrder.Locality.StatementLink

/-!
# A projection from a sequence of projections (Step 4)

`W_0, W_1, …` are operators on a Hilbert space with `W_l W_l* = 1` and `∑ ‖W_l f‖² = ‖f‖²`: the
adjoints are isometries with orthogonal ranges that span the space.  If `D_0, D_1, …` are orthogonal
projections, then so is `P = ∑_l W_l* D_l W_l`, and `W_l P = D_l W_l`, `‖P f‖² = ∑ ‖D_l W_l f‖²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder.PerDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Operators `X_l` with `∑ ‖X_l f‖² ≤ ‖f‖²` are the components of an operator into the square
summable sequences. -/
theorem exists_column {X : ℕ → H →L[ℂ] H} (hX : ∀ f, ∑' l, ‖X l f‖ₑ ^ 2 ≤ ‖f‖ₑ ^ 2) :
    ∃ T : H →L[ℂ] lp (fun _ : ℕ => H) 2, ∀ f l, T f l = X l f := by
  have sm : ∀ f, Summable fun l => ‖X l f‖ ^ 2 := fun f => by
    have h1 : ∑' l, ENNReal.ofReal (‖X l f‖ ^ 2) ≠ ⊤ := by
      simp_rw [ofReal_norm_sq]
      exact ne_top_of_le_ne_top (by finiteness) (hX f)
    have h2 := ENNReal.summable_toReal h1
    refine h2.congr fun l => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  have mem : ∀ f, Memℓp (fun l => X l f) 2 := fun f => by
    refine memℓp_gen ?_
    simpa using sm f
  let T₀ : H →ₗ[ℂ] lp (fun _ : ℕ => H) 2 :=
    { toFun := fun f => ⟨fun l => X l f, mem f⟩
      map_add' := fun x y => by ext l; exact map_add (X l) x y
      map_smul' := fun c x => by ext l; exact map_smul (X l) c x }
  have hb : ∀ f, ‖T₀ f‖ ≤ 1 * ‖f‖ := fun f => by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := lp.hasSum_norm (p := 2) (by norm_num) (T₀ f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
    have h2 : ∑' l, ‖X l f‖ ^ 2 = ‖T₀ f‖ ^ 2 := h1.tsum_eq
    rw [← h2, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_sq,
      ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) (sm f)]
    simp_rw [ofReal_norm_sq]
    exact hX f
  exact ⟨T₀.mkContinuous 1 hb, fun f l => rfl⟩

/-- **The projection.**  `W_l W_l* = 1`, `∑ ‖W_l f‖² = ‖f‖²`, `D_l` projections. -/
theorem exists_projection {W D : ℕ → H →L[ℂ] H}
    (hW1 : ∀ l g, W l (ContinuousLinearMap.adjoint (W l) g) = g)
    (hW2 : ∀ f, ∑' l, ‖W l f‖ₑ ^ 2 = ‖f‖ₑ ^ 2) (hD : ∀ l, D l * D l = D l)
    (hDs : ∀ l, IsSelfAdjoint (D l)) :
    ∃ P : H →L[ℂ] H, 0 ≤ P ∧ P ≤ 1 ∧ P * P = P ∧ (∀ l f, W l (P f) = D l (W l f)) ∧
      ∀ f, ‖P f‖ₑ ^ 2 = ∑' l, ‖D l (W l f)‖ₑ ^ 2 := by
  have DD : ∀ l f, D l (D l f) = D l f := fun l f => congrArg (fun T : H →L[ℂ] H => T f) (hD l)
  have Di : ∀ l f g, ⟪D l f, g⟫_ℂ = ⟪f, D l g⟫_ℂ := fun l f g => by
    rw [← ContinuousLinearMap.adjoint_inner_right, (hDs l).adjoint_eq]
  have Dn : ∀ l f, ‖D l f‖ₑ ≤ ‖f‖ₑ := fun l f => by
    have h1 : ‖D l f‖ ^ 2 ≤ ‖D l f‖ * ‖f‖ := by
      have h2 : ⟪D l f, D l f⟫_ℂ = ⟪f, D l f⟫_ℂ := by rw [Di, DD]
      have h3 : ‖D l f‖ ^ 2 = ‖⟪f, D l f⟫_ℂ‖ := by
        rw [← h2, inner_self_eq_norm_sq_to_K]; simp
      rw [h3, mul_comm]
      exact norm_inner_le_norm _ _
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (norm_nonneg (D l f)).eq_or_lt with h | h
    · rw [← h]; positivity
    · nlinarith
  obtain ⟨T, hT⟩ := exists_column (X := fun l => D l ∘L W l) fun f => by
    rw [← hW2 f]
    exact tsum_le_tsum fun l => by
      change ‖D l (W l f)‖ₑ ^ 2 ≤ _
      gcongr; exact Dn l _
  have hT' : ∀ f l, T f l = D l (W l f) := hT
  set P : H →L[ℂ] H := ContinuousLinearMap.adjoint T ∘L T with hP
  have Pi : ∀ f g, ⟪P f, g⟫_ℂ = ∑' l, ⟪D l (W l f), D l (W l g)⟫_ℂ := fun f g => by
    rw [hP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      lp.inner_eq_tsum]
    simp_rw [hT']
  have P0 : 0 ≤ P := ContinuousLinearMap.nonneg_iff_isPositive.2
    (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  have Ps : IsSelfAdjoint P := .of_nonneg P0
  have orth : ∀ l m, l ≠ m → ∀ g, W l (ContinuousLinearMap.adjoint (W m) g) = 0 :=
    fun l m hlm g => by
      have h1 := hW2 (ContinuousLinearMap.adjoint (W m) g)
      have h2 : ‖ContinuousLinearMap.adjoint (W m) g‖ₑ ^ 2 = ‖g‖ₑ ^ 2 := by
        have h3 : ⟪ContinuousLinearMap.adjoint (W m) g, ContinuousLinearMap.adjoint (W m) g⟫_ℂ =
            ⟪g, g⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left, hW1]
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
        rw [← ofReal_norm_sq, ← ofReal_norm_sq]
        exact congrArg _ (by exact_mod_cast h3)
      have h4 := sum_le_tsum (f := fun l => ‖W l (ContinuousLinearMap.adjoint (W m) g)‖ₑ ^ 2)
        {l, m}
      rw [Finset.sum_pair hlm, h1, h2, hW1] at h4
      have h5 : ‖W l (ContinuousLinearMap.adjoint (W m) g)‖ₑ ^ 2 ≤ 0 := by
        refine ENNReal.le_of_add_le_add_right (a := ‖g‖ₑ ^ 2) (by finiteness) ?_
        rwa [zero_add]
      simpa using le_antisymm h5 bot_le
  have WP : ∀ l f, W l (P f) = D l (W l f) := fun m f => by
    refine ext_inner_right ℂ fun h => ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, Pi, tsum_eq_single m fun l hl => by
      rw [orth l m hl, map_zero, inner_zero_right], hW1, Di, DD, Di]
  have PP : P * P = P := by
    ext1 f
    refine ext_inner_right ℂ fun g => ?_
    change ⟪P (P f), g⟫_ℂ = _
    rw [Pi, Pi]
    exact tsum_congr fun l => by rw [WP, DD]
  refine ⟨P, P0, ?_, PP, WP, fun f => ?_⟩
  · rw [← sub_nonneg]
    have e : 1 - P = star (1 - P) * (1 - P) := by
      rw [star_sub, star_one, Ps.star_eq, sub_mul, one_mul, mul_sub, mul_one, PP]; abel
    rw [e]; exact star_mul_self_nonneg _
  · have h1 : ‖P f‖ₑ ^ 2 = ‖T f‖ₑ ^ 2 := by
      have h2 : ⟪P f, P f⟫_ℂ = ⟪T f, T f⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, Ps.adjoint_eq]
        change ⟪f, (P * P) f⟫_ℂ = _
        rw [PP, hP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
      rw [← ofReal_norm_sq, ← ofReal_norm_sq]
      exact congrArg _ (by exact_mod_cast h2)
    have h3 := lp.hasSum_norm (p := 2) (by norm_num) (T f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, hT'] at h3
    rw [h1, ← ofReal_norm_sq, ← h3.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) h3.summable]
    simp_rw [ofReal_norm_sq]

end NextOrder.PerDet
