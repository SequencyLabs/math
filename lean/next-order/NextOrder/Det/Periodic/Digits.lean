module

public import NextOrder.Assembly.Calculus

/-!
# Binary digits of an operator `0 ≤ γ ≤ 1` (Step 2)

`γ = ∑_{l ≥ 0} 2^{-(l+1)} D_l` with orthogonal projections `D_l` that commute with everything that
commutes with `γ` (`exists_digits`).

The first digit is a projection `D` with `0 ≤ 2γ - D ≤ 1` (`exists_digit`); the next one is the
first digit of `2γ - D`, and so on.  Let `x`, `y` be the positive and the negative part of `2γ - 1`.
Then `D` is the projection onto the closure of the range of `x`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace NextOrder.PerDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `C` and its adjoint commute with `T`. -/
def CommStar (C T : E →L[ℂ] E) : Prop := Commute C T ∧ Commute (star C) T

/-- The first digit. -/
theorem exists_digit {γ : E →L[ℂ] E} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∃ D : E →L[ℂ] E, D * D = D ∧ IsSelfAdjoint D ∧ 0 ≤ (2 : ℝ) • γ - D ∧ (2 : ℝ) • γ - D ≤ 1 ∧
      ∀ C, CommStar C γ → CommStar C D := by
  have hs : IsSelfAdjoint γ := .of_nonneg h0
  have sp0 : ∀ t ∈ spectrum ℝ γ, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg h0 ht
  have sp1 : ∀ t ∈ spectrum ℝ γ, t ≤ 1 := fun t ht => by
    have h2 : (1 : E →L[ℂ] E) = algebraMap ℝ (E →L[ℂ] E) 1 := by simp
    rw [h2] at h1
    exact (le_algebraMap_iff_spectrum_le hs).1 h1 t ht
  set p : ℝ → ℝ := fun t => max (2 * t - 1) 0 with hp
  set q : ℝ → ℝ := fun t => max (1 - 2 * t) 0 with hq
  have cp : Continuous p := by fun_prop
  have cq : Continuous q := by fun_prop
  set x := fcal p γ with hx
  set y := fcal q γ with hy
  have hxs : IsSelfAdjoint x := Asm.isSelfAdjoint_fcal p γ
  have hys : IsSelfAdjoint y := Asm.isSelfAdjoint_fcal q γ
  have hyx : y * x = 0 := by
    rw [hy, hx, ← Asm.fcal_mul cq cp]
    have : (fun t => q t * p t) = fun _ => (0 : ℝ) := by
      funext t
      simp only [hp, hq]
      rcases le_total (2 * t) 1 with h | h
      · rw [max_eq_right (by linarith : 2 * t - 1 ≤ 0), mul_zero]
      · rw [max_eq_right (by linarith : 1 - 2 * t ≤ 0), zero_mul]
    rw [this, Asm.fcal_const 0 hs]; simp
  have hγ : (2 : ℝ) • γ = 1 + x - y := by
    have e1 : fcal (fun t => 2 * t) γ = (2 : ℝ) • γ := by
      ext1 f
      refine (Asm.fcal_const_mul_apply (f := fun t => t) continuous_id 2 hs f).trans ?_
      rw [Asm.fcal_id hs]; rfl
    have e2 : (fun t : ℝ => 2 * t) = fun t => (1 + p t) - q t := by
      funext t
      simp only [hp, hq]
      rcases le_total (2 * t) 1 with h | h
      · rw [max_eq_right (by linarith : 2 * t - 1 ≤ 0), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith : 1 - 2 * t ≤ 0)]; ring
    rw [← e1, e2, Asm.fcal_sub (f := fun t => 1 + p t) (continuous_const.add cp) cq,
      Asm.fcal_add (f := fun _ => (1 : ℝ)) continuous_const cp, Asm.fcal_const 1 hs]
    simp [hx, hy]
  have x0 : 0 ≤ x := Asm.fcal_nonneg (fun t => le_max_right _ _) γ
  have y0 : 0 ≤ y := Asm.fcal_nonneg (fun t => le_max_right _ _) γ
  have x1 : 0 ≤ 1 - x := by
    have e : 1 - x = fcal (fun t => 1 - p t) γ := by
      rw [Asm.fcal_sub continuous_const cp, Asm.fcal_const 1 hs]; simp [hx]
    rw [e]
    refine Asm.fcal_nonneg_on fun t ht => ?_
    have := sp1 t ht
    exact sub_nonneg.2 (max_le (by linarith) zero_le_one)
  have y1 : 0 ≤ 1 - y := by
    have e : 1 - y = fcal (fun t => 1 - q t) γ := by
      rw [Asm.fcal_sub continuous_const cq, Asm.fcal_const 1 hs]; simp [hy]
    rw [e]
    refine Asm.fcal_nonneg_on fun t ht => ?_
    have := sp0 t ht
    exact sub_nonneg.2 (max_le (by linarith) zero_le_one)
  -- the projection onto the closure of the range of `x`
  set K : Submodule ℂ E := (LinearMap.range (x : E →ₗ[ℂ] E)).topologicalClosure with hK
  have cK : IsClosed (K : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := cK.completeSpace_coe
  set D : E →L[ℂ] E := K.starProjection with hD
  have Ds : IsSelfAdjoint D := isSelfAdjoint_starProjection K
  have DD : D * D = D := K.isIdempotentElem_starProjection
  have mem (f : E) : D f ∈ K := K.starProjection_apply_mem f
  have fix {f : E} (hf : f ∈ K) : D f = f := Submodule.starProjection_eq_self_iff.2 hf
  -- an operator that maps the range of `x` into a closed set does so on `K`
  have ext (T S : E →L[ℂ] E) (h : T * x = S * x) : T * D = S * D := by
    ext1 f
    have hcl : IsClosed {g : E | T g = S g} := isClosed_eq T.continuous S.continuous
    have : (K : Set E) ⊆ {g : E | T g = S g} := by
      rw [hK, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ hcl
      rintro _ ⟨g, rfl⟩
      exact congrArg (fun A : E →L[ℂ] E => A g) h
    exact this (mem f)
  have Dx : D * x = x := by
    ext1 f
    exact fix (Submodule.le_topologicalClosure _ ⟨f, rfl⟩)
  have xD : x * D = x := by
    have := congrArg star Dx
    rwa [star_mul, hxs.star_eq, Ds.star_eq] at this
  have yD : y * D = 0 := by rw [ext y 0 (by rw [hyx, zero_mul]), zero_mul]
  have Dy : D * y = 0 := by
    have := congrArg star yD
    rwa [star_mul, hys.star_eq, Ds.star_eq, star_zero] at this
  have cs : ∀ C, CommStar C γ → CommStar C D := fun C hC => by
    have key : ∀ T, Commute T γ → D * T * D = T * D := fun T hT => by
      have h2 : Commute x T := Asm.fcal_commute hT.symm p
      exact ext (D * T) T (by rw [mul_assoc, ← h2.eq, ← mul_assoc, Dx])
    have a1 := key C hC.1
    have a2 := key (star C) hC.2
    have a3 := congrArg star a2
    simp only [star_mul, star_star, Ds.star_eq] at a3
    have a4 := congrArg star a1
    simp only [star_mul, Ds.star_eq] at a4
    refine ⟨?_, ?_⟩
    · change C * D = D * C
      rw [← a1, mul_assoc, a3]
    · change star C * D = D * star C
      rw [← a2, mul_assoc, a4]
  refine ⟨D, DD, Ds, ?_, ?_, cs⟩
  · have e : (2 : ℝ) • γ - D = star D * x * D + star (1 - D) * (1 - y) * (1 - D) := by
      rw [hγ, star_sub, star_one, Ds.star_eq, Dx, xD]
      have : (1 - D) * (1 - y) * (1 - D) = 1 - y - D := by
        have b1 : (1 - D) * (1 - y) = 1 - y - D := by
          rw [sub_mul, one_mul, mul_sub, mul_one, Dy, sub_zero]
        rw [b1, mul_sub, mul_one, sub_mul, sub_mul, one_mul, yD, DD]; abel
      rw [this]; abel
    rw [e]
    exact add_nonneg (star_left_conjugate_nonneg x0 D) (star_left_conjugate_nonneg y1 _)
  · rw [← sub_nonneg]
    have e : 1 - ((2 : ℝ) • γ - D) = star D * (1 - x) * D + star (1 - D) * y * (1 - D) := by
      rw [hγ, star_sub, star_one, Ds.star_eq]
      have b1 : D * (1 - x) * D = D - x := by
        rw [mul_sub, mul_one, Dx, sub_mul, DD, xD]
      have b2 : (1 - D) * y * (1 - D) = y := by
        rw [sub_mul, one_mul, Dy, sub_zero, mul_sub, mul_one, yD, sub_zero]
      rw [b1, b2]; abel
    rw [e]
    exact add_nonneg (star_left_conjugate_nonneg x1 D) (star_left_conjugate_nonneg y0 _)

/-- **Binary digits.** -/
theorem exists_digits {γ : E →L[ℂ] E} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∃ D : ℕ → E →L[ℂ] E, (∀ l, D l * D l = D l) ∧ (∀ l, IsSelfAdjoint (D l)) ∧
      (∀ C, CommStar C γ → ∀ l, CommStar C (D l)) ∧
      ∀ f, ∑' l : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (l + 1) * ‖D l f‖ₑ ^ 2 = ‖Kinetic.opSqrt γ f‖ₑ ^ 2 := by
  classical
  -- the remainders
  let T : Type _ := {G : E →L[ℂ] E // 0 ≤ G ∧ G ≤ 1}
  choose d dd ds d0 d1 dc using fun G : T => exists_digit G.2.1 G.2.2
  let step : T → T := fun G => ⟨(2 : ℝ) • G.1 - d G, d0 G, d1 G⟩
  let G : ℕ → T := fun l => step^[l] ⟨γ, h0, h1⟩
  have G0 : (G 0).1 = γ := rfl
  have Gs (l : ℕ) : (G (l + 1)).1 = (2 : ℝ) • (G l).1 - d (G l) := by
    change (step^[l + 1] _).1 = _
    rw [Function.iterate_succ_apply']
  have hc : ∀ C, CommStar C γ → ∀ l, CommStar C (G l).1 := fun C hC l => by
    induction l with
    | zero => exact hC
    | succ l ih =>
      have h2 := dc (G l) C ih
      rw [Gs]
      exact ⟨(ih.1.smul_right _).sub_right h2.1, (ih.2.smul_right _).sub_right h2.2⟩
  refine ⟨fun l => d (G l), fun l => dd _, fun l => ds _, fun C hC l => dc _ C (hc C hC l),
    fun f => ?_⟩
  -- quadratic forms
  set a : ℕ → ℝ := fun l => (⟪f, (G l).1 f⟫_ℂ).re with ha
  have a0 (l : ℕ) : 0 ≤ a l := Kinetic.form_nonneg (G l).2.1 f
  have a1 (l : ℕ) : a l ≤ ‖f‖ ^ 2 := by
    have h2 := Kinetic.form_nonneg (N := 1 - (G l).1) (sub_nonneg.2 (G l).2.2) f
    rw [sub_apply, inner_sub_right, Complex.sub_re, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K] at h2
    have h3 : (((‖f‖ : ℝ) : ℂ) ^ 2).re = ‖f‖ ^ 2 := by norm_cast
    have h4 : 0 ≤ ‖f‖ ^ 2 - a l := h3 ▸ h2
    linarith
  have dn (l : ℕ) : (⟪f, d (G l) f⟫_ℂ).re = ‖d (G l) f‖ ^ 2 := by
    have h2 : d (G l) f = d (G l) (d (G l) f) := by
      conv_lhs => rw [← dd (G l)]
      rfl
    rw [h2, ← ContinuousLinearMap.adjoint_inner_left, (ds (G l)).adjoint_eq,
      inner_self_eq_norm_sq_to_K, ← h2]
    norm_cast
  have as (l : ℕ) : a (l + 1) = 2 * a l - ‖d (G l) f‖ ^ 2 := by
    rw [← dn]
    simp only [ha]
    rw [Gs, sub_apply, inner_sub_right, Complex.sub_re]
    congr 1
    change (⟪f, (2 : ℝ) • (G l).1 f⟫_ℂ).re = _
    rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
  have sum (L : ℕ) : ∑ l ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (l + 1) * ‖d (G l) f‖ ^ 2 =
      a 0 - (2 : ℝ)⁻¹ ^ L * a L := by
    induction L with
    | zero => simp
    | succ L ih => rw [Finset.sum_range_succ, ih, as]; ring
  have lim : Tendsto (fun L : ℕ => a 0 - (2 : ℝ)⁻¹ ^ L * a L) atTop (𝓝 (a 0)) := by
    have h2 : Tendsto (fun L : ℕ => (2 : ℝ)⁻¹ ^ L * ‖f‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).mul_const (‖f‖ ^ 2)
    have h3 : Tendsto (fun L : ℕ => (2 : ℝ)⁻¹ ^ L * a L) atTop (𝓝 0) :=
      squeeze_zero (fun L => mul_nonneg (by positivity) (a0 L))
        (fun L => mul_le_mul_of_nonneg_left (a1 L) (by positivity)) h2
    simpa using tendsto_const_nhds.sub h3
  have hs : HasSum (fun l : ℕ => (2 : ℝ)⁻¹ ^ (l + 1) * ‖d (G l) f‖ ^ 2) (a 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun l => by positivity]
    exact lim.congr fun L => (sum L).symm
  have h5 := hs.tsum_eq ▸ ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hs.summable
  rw [← Kinetic.ofReal_norm_sq, Kinetic.norm_sqrt_sq h0]
  refine Eq.trans (tsum_congr fun l => ?_) h5.symm
  rw [ENNReal.ofReal_mul (by positivity), Kinetic.ofReal_norm_sq, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end NextOrder.PerDet
