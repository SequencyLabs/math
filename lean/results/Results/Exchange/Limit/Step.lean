import Results.Exchange.Flux

/-! Package B23: the symmetric smooth step `ζ` and smooth cut-offs with bounded derivatives. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Limit

variable {n : ℕ}

/-! ### The step `ζ` -/

/-- The symmetric smooth step from `0` to `1` between `-1` and `1`. -/
def zet (s : ℝ) : ℝ := Real.smoothTransition ((s + 1) / 2)

/-- `zet` is smooth. -/
theorem contDiff_zet : ContDiff ℝ ∞ zet :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

/-- `zet` is a step. -/
theorem isStep_zet : IsStep zet := by
  refine ⟨contDiff_zet, fun s hs => ?_, fun s hs => ?_⟩
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The symmetry of `zet`. -/
theorem zet_neg (s : ℝ) : zet (-s) = 1 - zet s := by
  have key : ∀ t : ℝ, Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := by
    intro t
    have h := (Real.smoothTransition.pos_denom t).ne'
    have e : (1 : ℝ) - (1 - t) = t := by ring
    unfold Real.smoothTransition
    rw [e, add_comm (expNegInvGlue (1 - t)), eq_sub_iff_add_eq, ← add_div,
      add_comm (expNegInvGlue (1 - t)), div_self h]
  unfold zet
  rw [show (-s + 1) / 2 = 1 - (s + 1) / 2 by ring, key]

/-- The first derivative of `zet` is even. -/
theorem deriv_zet_neg (s : ℝ) : deriv zet (-s) = deriv zet s := by
  have h : (fun t => zet (-t)) = fun t => 1 - zet t := funext zet_neg
  have h2 := congrFun (congrArg deriv h) s
  rw [deriv_comp_neg, deriv_const_sub] at h2
  linarith

/-- The second derivative of `zet` is odd. -/
theorem deriv2_zet_neg (s : ℝ) : deriv (deriv zet) (-s) = -deriv (deriv zet) s := by
  have h : (fun t => deriv zet (-t)) = deriv zet := funext deriv_zet_neg
  have h2 := congrFun (congrArg deriv h) s
  rw [deriv_comp_neg] at h2
  linarith

/-- The derivative of `zet` lives in `[-1, 1]`. -/
theorem abs_le_of_deriv_zet {s : ℝ} (h : deriv zet s ≠ 0) : |s| ≤ 1 := by
  by_contra hs
  rw [abs_le, not_and_or, not_le, not_le] at hs
  refine h ?_
  rcases hs with hs | hs
  · have e : zet =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht using isStep_zet.2.1 t (le_of_lt ht)
    rw [e.deriv_eq, deriv_const]
  · have e : zet =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hs] with t ht using isStep_zet.2.2 t (le_of_lt ht)
    rw [e.deriv_eq, deriv_const]

/-- `zet'` is smooth. -/
theorem contDiff_deriv_zet : ContDiff ℝ ∞ (deriv zet) :=
  (contDiff_infty_iff_deriv.1 contDiff_zet).2

/-- `zet''` is smooth. -/
theorem contDiff_deriv2_zet : ContDiff ℝ ∞ (deriv (deriv zet)) :=
  (contDiff_infty_iff_deriv.1 contDiff_deriv_zet).2

-- Unfolding `zet` in unification is very slow.
attribute [irreducible] zet

/-! ### Cut-offs with values in `[0, 1]` and bounded derivative -/

/-- A smooth function with values in `[0, 1]` and derivative bounded by `K`. -/
structure Nice (f : Pos n → ℝ) (K : ℝ) : Prop where
  /-- Smooth. -/
  smooth : ContDiff ℝ ∞ f
  /-- Nonnegative. -/
  nonneg : ∀ x, 0 ≤ f x
  /-- At most one. -/
  le_one : ∀ x, f x ≤ 1
  /-- Bounded derivative. -/
  deriv_le : ∀ x, ‖fderiv ℝ f x‖ ≤ K

/-- The derivative bound may be increased. -/
theorem Nice.mono {f : Pos n → ℝ} {K K' : ℝ} (h : Nice f K) (hK : K ≤ K') : Nice f K' :=
  ⟨h.smooth, h.nonneg, h.le_one, fun x => (h.deriv_le x).trans hK⟩

/-- The constant `1`. -/
theorem nice_one : Nice (fun _ : Pos n => (1 : ℝ)) 0 :=
  ⟨contDiff_const, fun _ => zero_le_one, fun _ => le_rfl, fun x => by simp⟩

/-- Products. -/
theorem Nice.mul {f g : Pos n → ℝ} {K L : ℝ} (hf : Nice f K) (hg : Nice g L) :
    Nice (fun x => f x * g x) (K + L) := by
  refine ⟨hf.smooth.mul hg.smooth, fun x => mul_nonneg (hf.nonneg x) (hg.nonneg x),
    fun x => (mul_le_of_le_one_left (hg.nonneg x) (hf.le_one x)).trans (hg.le_one x),
    fun x => ?_⟩
  have df : DifferentiableAt ℝ f x := hf.smooth.differentiable (by simp) x
  have dg : DifferentiableAt ℝ g x := hg.smooth.differentiable (by simp) x
  rw [fderiv_fun_mul df dg, add_comm K]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.le_one x)).trans (hg.deriv_le x)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg.le_one x)).trans (hf.deriv_le x)

/-- Complements. -/
theorem Nice.one_sub {f : Pos n → ℝ} {K : ℝ} (hf : Nice f K) : Nice (fun x => 1 - f x) K := by
  refine ⟨contDiff_const.sub hf.smooth, fun x => sub_nonneg.2 (hf.le_one x),
    fun x => sub_le_self _ (hf.nonneg x), fun x => ?_⟩
  rw [fderiv_const_sub, norm_neg]
  exact hf.deriv_le x

/-- Finite products. -/
theorem Nice.prod {ι : Type*} (s : Finset ι) {f : ι → Pos n → ℝ} {K : ℝ}
    (hf : ∀ i ∈ s, Nice (f i) K) : Nice (fun x => ∏ i ∈ s, f i x) (s.card * K) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (nice_one (n := n))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono (le_of_eq ?_)
    push_cast
    ring

/-! ### Cut-offs of balls -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `1` on `‖L x - c‖ ≤ r`, `0` outside `‖L x - c‖ < R`. -/
def bump (L : Pos n →L[ℝ] E) (c : E) (r R : ℝ) (x : Pos n) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖L x - c‖ ^ 2) / (R ^ 2 - r ^ 2))

/-- The value on the inner ball. -/
theorem bump_eq_one (L : Pos n →L[ℝ] E) (c : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {x : Pos n}
    (hx : ‖L x - c‖ ≤ r) : bump L c r R x = 1 := by
  have h : 0 < R ^ 2 - r ^ 2 := sub_pos.2 (by gcongr)
  refine Real.smoothTransition.one_of_one_le ((one_le_div h).2 ?_)
  gcongr

/-- The support lies in the outer ball. -/
theorem lt_of_bump_ne_zero (L : Pos n →L[ℝ] E) (c : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {x : Pos n} (hx : bump L c r R x ≠ 0) : ‖L x - c‖ < R := by
  have h : 0 < R ^ 2 - r ^ 2 := sub_pos.2 (by gcongr)
  by_contra hc
  rw [not_lt] at hc
  refine hx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ h.le))
  have hR : 0 ≤ R := hr.trans hrR.le
  exact sub_nonpos.2 (by gcongr)

/-- The derivative of `smoothTransition` is bounded. -/
theorem exists_deriv_smoothTransition :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B := by
  obtain ⟨M, hM⟩ := (Flux.step_bounds isStep_zet).2.1
  refine ⟨2 * M, mul_nonneg zero_le_two ((abs_nonneg _).trans (hM 0)), fun t => ?_⟩
  have e : Real.smoothTransition = fun t => zet (2 * t + (-1)) := by
    funext t
    rw [zet]
    congr 1
    ring
  have hd : Differentiable ℝ zet := contDiff_zet.differentiable (by simp)
  have h : HasDerivAt (fun t => zet (2 * t + (-1))) (deriv zet (2 * t + (-1)) * 2) t :=
    (hd _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul 2).add_const (-1) |>.congr_deriv (mul_one _))
  rw [e, h.deriv, abs_mul, abs_two, mul_comm]
  exact mul_le_mul_of_nonneg_left (hM _) zero_le_two

/-- The derivative bound of `smoothTransition`. -/
def Bst : ℝ := exists_deriv_smoothTransition.choose

/-- `Bst` is nonnegative. -/
theorem Bst_nonneg : 0 ≤ Bst := exists_deriv_smoothTransition.choose_spec.1

/-- `Bst` bounds the derivative. -/
theorem abs_deriv_smoothTransition (t : ℝ) : |deriv Real.smoothTransition t| ≤ Bst :=
  exists_deriv_smoothTransition.choose_spec.2 t

/-- The chain rule with an outer function of one variable. -/
theorem fderiv_comp_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) {u : Pos n → ℝ}
    {u' : Pos n →L[ℝ] ℝ} {x : Pos n} (hu : HasFDerivAt u u' x) :
    fderiv ℝ (fun y => g (u y)) x = deriv g (u x) • u' :=
  ((hg (u x)).hasDerivAt.comp_hasFDerivAt x hu).fderiv

/-- The cut-off of a ball is a nice function. -/
theorem nice_bump (L : Pos n →L[ℝ] E) (c : E) {r R ℓ : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hℓ : 0 ≤ ℓ) (hL : ∀ x, ‖L x‖ ≤ ℓ * ‖x‖) :
    Nice (bump L c r R) (Bst * (2 * R / (R ^ 2 - r ^ 2)) * ℓ) := by
  have h : 0 < R ^ 2 - r ^ 2 := sub_pos.2 (by gcongr)
  have hR : 0 ≤ R := hr.trans hrR.le
  have hs : ContDiff ℝ ∞ fun x : Pos n => (R ^ 2 - ‖L x - c‖ ^ 2) / (R ^ 2 - r ^ 2) :=
    (contDiff_const.sub ((L.contDiff.sub contDiff_const).norm_sq ℝ)).div_const _
  refine ⟨Real.smoothTransition.contDiff.comp hs, fun x => Real.smoothTransition.nonneg _,
    fun x => Real.smoothTransition.le_one _, fun x => ?_⟩
  have hu : HasFDerivAt (fun x : Pos n => (R ^ 2 - ‖L x - c‖ ^ 2) / (R ^ 2 - r ^ 2))
      ((R ^ 2 - r ^ 2)⁻¹ • -((2 : ℕ) • ((innerSL ℝ (L x - c)).comp L : Pos n →L[ℝ] ℝ))) x := by
    have h0 : HasFDerivAt (fun x => L x - c) L x := L.hasFDerivAt.sub_const c
    have h1 := (h0.norm_sq.const_sub (R ^ 2)).mul_const (R ^ 2 - r ^ 2)⁻¹
    simpa only [div_eq_mul_inv] using h1
  have e0 : bump L c r R = fun x : Pos n =>
      Real.smoothTransition ((R ^ 2 - ‖L x - c‖ ^ 2) / (R ^ 2 - r ^ 2)) := rfl
  rw [e0, fderiv_comp_real (Real.smoothTransition.contDiff (n := 1) |>.differentiable
    one_ne_zero) hu, norm_smul, Real.norm_eq_abs]
  have hK : 0 ≤ Bst * (2 * R / (R ^ 2 - r ^ 2)) * ℓ :=
    mul_nonneg (mul_nonneg Bst_nonneg (div_nonneg (by linarith) h.le)) hℓ
  rcases lt_or_ge R ‖L x - c‖ with hbig | hsmall
  · have hneg : (R ^ 2 - ‖L x - c‖ ^ 2) / (R ^ 2 - r ^ 2) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.2 (by gcongr)) h
    have e : Real.smoothTransition =ᶠ[𝓝 ((R ^ 2 - ‖L x - c‖ ^ 2) / (R ^ 2 - r ^ 2))]
        fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    rw [e.deriv_eq, deriv_const, abs_zero, zero_mul]
    exact hK
  · have hin : ‖(innerSL ℝ (L x - c)).comp L‖ ≤ R * ℓ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul hsmall (L.opNorm_le_bound hℓ hL) (norm_nonneg _) hR
    have hb : ‖(R ^ 2 - r ^ 2)⁻¹ • -((2 : ℕ) • ((innerSL ℝ (L x - c)).comp L : Pos n →L[ℝ] ℝ))‖
        ≤ 2 * R / (R ^ 2 - r ^ 2) * ℓ := by
      rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos h, div_eq_inv_mul,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h.le)
      refine norm_nsmul_le.trans ?_
      rw [Nat.cast_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left hin zero_le_two
    rw [mul_assoc]
    exact mul_le_mul (abs_deriv_smoothTransition _) hb (norm_nonneg _) Bst_nonneg

end Results.Exchange.Limit
