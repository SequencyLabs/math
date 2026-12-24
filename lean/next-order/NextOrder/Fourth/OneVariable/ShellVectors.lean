module

public import NextOrder.Assembly.Cell
public import NextOrder.Fourth.OneVariable.CoordinateOperators

/-!
# The resolvent in `n+1` dimensions, restricted to a set of transversal momenta

`A = AP i h c V = (-h²∂_i² - V(x_i) + c)⁻¹` on `L²(ℝ^{n+1})`, and `Π_S = PiP i S` is the Fourier
multiplier with the indicator function of `{ζ : ζ' ∈ S}`, for a bounded measurable set `S ⊆ ℝ^n`.

* `ext_tensL`: two operators are equal if they agree on all products `f ⊗ w`.
* `commute_AP_PiP`: `A` and `Π_S` commute.
* `represents_eP`: `(AΠ_S u)(x) = ⟨e_x, u⟩` with the explicit vectors
  `e_x = eR(x_i) ⊗ shift x' (symL 1_S)`.
* `norm_fcal_eP`: `‖f(A) e_x‖² = |S| ‖f(A₁) eR(x_i)‖²`, where `A₁` is the resolvent on `L²(ℝ)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform NextOrder.Asm
open Kinetic (Pos fourierMul mulFn testC)
open scoped InnerProductSpace ComplexConjugate Real ENNReal SchwartzMap

namespace NextOrder.Fourth.OV

/-! ## Products are total -/

section Gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `e^{-|x|²} e^{2πi⟨b,x⟩}`. -/
def gaussE (b x : E) : ℂ := Real.exp (-‖x‖^2) * (Real.fourierChar ⟪b, x⟫_ℝ : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_gaussE (b x : E) : ‖gaussE b x‖ = Real.exp (-‖x‖^2) := by
  rw [gaussE, norm_mul, norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_gaussE (b : E) : Continuous (gaussE b) := by
  unfold gaussE
  exact (by fun_prop : Continuous fun x : E => (Real.exp (-‖x‖^2) : ℂ)).mul
    (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop)))

theorem memLp_gaussE (b : E) : MemLp (gaussE b) 2 (volume : Measure E) := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_gaussE b).aestronglyMeasurable).2 ?_
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := 2) (by simp)
    0 0).norm
  refine h.congr (.of_forall fun x => ?_)
  beta_reduce
  rw [norm_gaussE, ← Real.exp_natCast_mul, norm_exp]
  congr 1
  have e : (-2 * (‖x‖ : ℂ)^2 + 0 * (⟪(0:E), x⟫_ℝ : ℂ)) = ((-2 * ‖x‖^2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, ofReal_re]; push_cast; ring

end Gauss

variable {n : ℕ}

theorem norm_sq_spl (i : Fin (n+1)) (x : Pos (n+1)) :
    ‖x‖^2 = ‖(spl i x).1‖^2 + ‖(spl i x).2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
  simp [spl]

theorem inner_spl (i : Fin (n+1)) (x y : Pos (n+1)) :
    ⟪x, y⟫_ℝ = ⟪(spl i x).1, (spl i y).1⟫_ℝ + ⟪(spl i x).2, (spl i y).2⟫_ℝ := by
  simp only [PiLp.inner_apply, spl]
  rw [Fin.sum_univ_succAbove _ i]

theorem tens_gaussE (i : Fin (n+1)) (ζ x : Pos (n+1)) :
    tens i (gaussE (spl i ζ).1) (gaussE (spl i ζ).2) x = gaussE ζ x := by
  simp only [tens, gaussE]
  rw [norm_sq_spl i x, inner_spl i ζ x, neg_add, Real.exp_add, AddChar.map_add_eq_mul,
    Circle.coe_mul, ofReal_mul]
  ring

/-- A vector that is orthogonal to all products is zero. -/
theorem eq_zero_of_inner_tensL (i : Fin (n+1)) {u : L2 (n+1)}
    (h : ∀ (f : LR) (w : L2 n), ⟪tensL i f w, u⟫_ℂ = 0) : u = 0 := by
  have h0 := memLp_gaussE (0 : Pos (n+1))
  have hinf : MemLp (gaussE (0 : Pos (n+1))) ∞ (volume : Measure (Pos (n+1))) :=
    memLp_top_of_bound (continuous_gaussE _).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [norm_gaussE, Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x‖])
  have i1 : Integrable fun x => gaussE 0 x * u x := h0.integrable_mul (Lp.memLp u)
  have i2 : MemLp (fun x => gaussE 0 x * u x) 2 (volume : Measure (Pos (n+1))) :=
    (MemLp.mul (r := 2) (Lp.memLp u) hinf).ae_eq (.of_forall fun _ => mul_comm _ _)
  have e1 (ζ : Pos (n+1)) : 𝓕 (fun x => gaussE 0 x * u x) ζ = 0 := by
    rw [← h (memLp_gaussE (spl i ζ).1).toLp (memLp_gaussE (spl i ζ).2).toLp, L2.inner_def,
      Real.fourier_eq, tensL_congr]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_tens i (memLp_gaussE (spl i ζ).1) (memLp_gaussE (spl i ζ).2)).coeFn_toLp]
      with x hx
    rw [hx, tens_gaussE, RCLike.inner_apply]
    simp only [gaussE, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, map_mul,
      conj_ofReal, Circle.smul_def, smul_eq_mul]
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, real_inner_comm]
    ring
  have e2 : i2.toLp = 0 := by
    refine Kinetic.fourier_injective (Lp.ext ((Kinetic.fourier_toLp_ae i1 i2).trans ?_))
    have e3 : (𝓕 (0 : L2 (n+1)) : L2 (n+1)) = 0 := map_zero (Lp.fourierTransformₗᵢ (Pos (n+1)) ℂ)
    rw [e3]
    exact EventuallyEq.trans (.of_forall e1) (Lp.coeFn_zero _ _ _).symm
  refine Lp.ext ?_
  have e3 := i2.coeFn_toLp
  rw [e2] at e3
  filter_upwards [e3, Lp.coeFn_zero ℂ 2 (volume : Measure (Pos (n+1)))] with x a1 a2
  rw [a2] at a1 ⊢
  have a3 : gaussE 0 x ≠ 0 := norm_pos_iff.1 (by rw [norm_gaussE]; exact Real.exp_pos _)
  exact (mul_eq_zero.1 a1.symm).resolve_left a3

/-- Two bounded operators that agree on all products are equal. -/
theorem ext_tensL (i : Fin (n+1)) {S T : L2 (n+1) →L[ℂ] L2 (n+1)}
    (h : ∀ (f : LR) (w : L2 n), S (tensL i f w) = T (tensL i f w)) : S = T := by
  have h1 : ContinuousLinearMap.adjoint (S - T) = 0 := by
    refine ContinuousLinearMap.ext fun v => eq_zero_of_inner_tensL i fun f w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, sub_apply, h, sub_self, inner_zero_left]
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  rw [ContinuousLinearMap.adjoint_adjoint, map_zero] at h2
  exact sub_eq_zero.1 h2

/-- A closed subspace that contains all products is everything. -/
theorem mem_of_tensL (i : Fin (n+1)) {K : Submodule ℂ (L2 (n+1))}
    (hK : IsClosed (K : Set (L2 (n+1)))) (h : ∀ (f : LR) (w : L2 n), tensL i f w ∈ K)
    (u : L2 (n+1)) : u ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  have h1 : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv =>
    eq_zero_of_inner_tensL i fun f w => (Submodule.mem_orthogonal _ _).1 hv _ (h f w)
  rw [(Submodule.orthogonal_eq_bot_iff).1 h1]
  exact Submodule.mem_top

/-- The vectors for which a point evaluation holds are a closed subspace. -/
theorem ae_eq_inner_of_tensL (i : Fin (n+1)) {T : L2 (n+1) →L[ℂ] L2 (n+1)}
    {e : Pos (n+1) → L2 (n+1)}
    (h : ∀ (f : LR) (w : L2 n), T (tensL i f w) =ᵐ[volume] fun x => ⟪e x, tensL i f w⟫_ℂ)
    (u : L2 (n+1)) : T u =ᵐ[volume] fun x => ⟪e x, u⟫_ℂ := by
  let K : Submodule ℂ (L2 (n+1)) :=
    { carrier := {u | T u =ᵐ[volume] fun x => ⟪e x, u⟫_ℂ}
      zero_mem' := by
        change (T 0 : L2 (n+1)) =ᵐ[volume] _
        rw [map_zero]
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Pos (n+1)))] with x hx
        rw [hx, inner_zero_right]; rfl
      add_mem' := fun {a b} ha hb => by
        change (T (a + b) : L2 (n+1)) =ᵐ[volume] _
        rw [map_add]
        filter_upwards [Lp.coeFn_add (T a) (T b), ha, hb] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, inner_add_right]
      smul_mem' := fun c a ha => by
        change (T (c • a) : L2 (n+1)) =ᵐ[volume] _
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c (T a), ha] with x h1 h2
        rw [h1, Pi.smul_apply, h2, inner_smul_right, smul_eq_mul] }
  refine mem_of_tensL i (K := K) (isSeqClosed_iff_isClosed.1 fun v a hv ha => ?_) h u
  have l1 : Tendsto (fun k => T (v k)) atTop (𝓝 (T a)) := (T.continuous.tendsto a).comp ha
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp l1).exists_seq_tendsto_ae
  have h3 : ∀ᵐ x, ∀ k, T (v k) x = ⟪e x, v k⟫_ℂ := ae_all_iff.2 fun k => hv k
  change (T a : L2 (n+1)) =ᵐ[volume] _
  filter_upwards [hns, h3] with x a1 a2
  refine tendsto_nhds_unique a1 ?_
  simp_rw [a2]
  exact tendsto_const_nhds.inner (ha.comp hmono.tendsto_atTop)

/-! ## Translations -/

/-- Translations of products. -/
theorem shift_tensL (i : Fin (n+1)) (x : Pos (n+1)) (f : LR) (w : L2 n) :
    Kinetic.shift x (tensL i f w) =
      tensL i (Kinetic.shift (spl i x).1 f) (Kinetic.shift (spl i x).2 w) := by
  have hq : QuasiMeasurePreserving (fun y : Pos (n+1) => y - x) volume volume :=
    (measurePreserving_sub_right volume x).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [Kinetic.shift_ae x (tensL i f w), hq.ae (tensL_ae i f w), tensL_ae i
    (Kinetic.shift (spl i x).1 f) (Kinetic.shift (spl i x).2 w), tens_congr i
    (Kinetic.shift_ae (spl i x).1 f) (Kinetic.shift_ae (spl i x).2 w)] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

section Commutation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem commute_resA {S W T : E →L[ℂ] E} (hK : ‖S * W * S‖ ≤ 1/2) (hS : Commute T S)
    (hW : Commute T W) : Commute T (resA S W) := by
  have h1 : Commute T (1 - S * W * S) :=
    (Commute.one_right T).sub_right ((hS.mul_right hW).mul_right hS)
  obtain ⟨u, hu⟩ := isUnit_res hK
  have h2 : Commute T (Ring.inverse (1 - S * W * S)) := by
    rw [← hu, Ring.inverse_unit]
    exact Commute.units_inv_right (by rw [hu]; exact h1)
  exact (hS.mul_right h2).mul_right hS

end Commutation

section Dim
variable {h c : ℝ} {V : ℝ → ℝ} {v1 Λ : ℝ} (P : PotR V v1 c)
include P

theorem PotR.memLp_coord (i : Fin (n+1)) :
    MemLp (fun x : Pos (n+1) => (V (x i) : ℂ)) ∞ (volume : Measure (Pos (n+1))) :=
  Kinetic.memLp_top_ofReal (P.cont.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable
    fun x => by rw [abs_of_nonneg (P.nonneg _)]; exact P.upper _

/-- `A` commutes with the translations of the lattice. -/
theorem latComm_AP (hper : ∀ t, V (t + Λ) = V t) (i : Fin (n+1)) (h : ℝ) :
    LatComm (latt (d := n+1) Λ) (AP i h c V) := by
  have hper' : ∀ (k : ℤ) (t : ℝ), V (t + Λ * k) = V t := fun k t => by
    have := (show Function.Periodic V Λ from hper).int_mul k t
    rwa [mul_comm] at this
  have h1 : LatComm (latt (d := n+1) Λ) (SP i h c) := fun _ _ =>
    (Kinetic.shift_fourierMul _ _ _).symm
  have h2 : LatComm (latt (d := n+1) Λ) (WP i V) := by
    refine latComm_opX (U := fun x : Pos (n+1) => V (x i)) (P.memLp_coord i) fun a x => ?_
    exact hper' (a i) (x i)
  exact latComm_iff.2 fun a => (commute_resA (norm_KP_le P i h) (latComm_iff.1 h1 a).symm
    (latComm_iff.1 h2 a).symm).symm

/-- The resolvent on the line commutes with the translations by periods. -/
theorem AR_shift (h : ℝ) {a : ℝ} (ha : ∀ t, V (t + a) = V t) (u : LR) :
    AR h c V (Kinetic.shift a u) = Kinetic.shift a (AR h c V u) := by
  let T : LR →L[ℂ] LR := ((Kinetic.shift a : LR ≃ₗᵢ[ℂ] LR).toContinuousLinearEquiv : LR →L[ℂ] LR)
  have h1 : Commute T (SR h c) := ContinuousLinearMap.ext fun f =>
    Kinetic.shift_fourierMul _ a f
  have h2 : Commute T (WR V) := ContinuousLinearMap.ext fun f => by
    change Kinetic.shift a (WR V f) = WR V (Kinetic.shift a f)
    rw [WR, Kinetic.shift_mulFn P.memLp]
    congr 2
    funext t
    have := ha (t - a)
    rw [sub_add_cancel] at this
    rw [this]
  exact (congrArg (fun L : LR →L[ℂ] LR => L u) (commute_resA (norm_K_le P h) h1 h2).eq).symm

theorem eR_shift (h : ℝ) {a : ℝ} (ha : ∀ t, V (t + a) = V t) (x : ℝ) :
    eR h c V (x + a) = Kinetic.shift a (eR h c V x) := by
  have h2 (f : LR) : WR V (Kinetic.shift a f) = Kinetic.shift a (WR V f) := by
    rw [WR, Kinetic.shift_mulFn P.memLp]
    congr 2
    funext t
    have := ha (t - a)
    rw [sub_add_cancel] at this
    rw [this]
  set s := symL (E := ℝ) fun t => (a0 h c t : ℂ) with hs
  change Kinetic.shift (x + a) s + AR h c V (WR V (Kinetic.shift (x + a) s)) =
    Kinetic.shift a (Kinetic.shift x s + AR h c V (WR V (Kinetic.shift x s)))
  rw [add_comm x a, ← Kinetic.shift_shift, h2, AR_shift P h ha, map_add]

end Dim

/-! ## The projections onto sets of transversal momenta -/

/-- The indicator function of `S`, with real values. -/
def ind (S : Set (Pos n)) (ζ : Pos n) : ℝ := S.indicator (fun _ => 1) ζ

/-- The projection of `L²(ℝ^n)` onto the momenta in `S`. -/
def PiR (S : Set (Pos n)) : L2 n →L[ℂ] L2 n := fourierMul fun ζ => (ind S ζ : ℂ)

/-- The projection of `L²(ℝ^{n+1})` onto the momenta with `ζ' ∈ S`. -/
def PiP (i : Fin (n+1)) (S : Set (Pos n)) : L2 (n+1) →L[ℂ] L2 (n+1) :=
  fourierMul fun ζ => (ind S (spl i ζ).2 : ℂ)

variable {S : Set (Pos n)}

theorem ind_mem (S : Set (Pos n)) (ζ : Pos n) : ind S ζ = 0 ∨ ind S ζ = 1 := by
  by_cases h : ζ ∈ S <;> simp [ind, h]

theorem ind_nonneg (S : Set (Pos n)) (ζ : Pos n) : 0 ≤ ind S ζ := by
  rcases ind_mem S ζ with h | h <;> rw [h]; norm_num

theorem abs_ind_le (S : Set (Pos n)) (ζ : Pos n) : |ind S ζ| ≤ 1 := by
  rcases ind_mem S ζ with h | h <;> rw [h] <;> norm_num

theorem ind_mul_self (S : Set (Pos n)) (ζ : Pos n) : ind S ζ * ind S ζ = ind S ζ := by
  rcases ind_mem S ζ with h | h <;> rw [h] <;> norm_num

theorem measurable_ind (hS : MeasurableSet S) : Measurable (ind S) :=
  measurable_const.indicator hS

theorem memLp_top_ind (hS : MeasurableSet S) :
    MemLp (fun ζ => (ind S ζ : ℂ)) ∞ (volume : Measure (Pos n)) :=
  Kinetic.memLp_top_ofReal (measurable_ind hS) (abs_ind_le S)

theorem memLp_top_indP (i : Fin (n+1)) (hS : MeasurableSet S) :
    MemLp (fun ζ => (ind S (spl i ζ).2 : ℂ)) ∞ (volume : Measure (Pos (n+1))) :=
  Kinetic.memLp_top_ofReal ((measurable_ind hS).comp (measurable_spl i).snd)
    fun _ => abs_ind_le S _

theorem memLp_two_ind (hS : MeasurableSet S) (hSb : volume S ≠ ⊤) :
    MemLp (fun ζ => (ind S ζ : ℂ)) 2 (volume : Measure (Pos n)) := by
  have h : (fun ζ => (ind S ζ : ℂ)) = S.indicator fun _ => (1:ℂ) := by
    funext ζ; by_cases h : ζ ∈ S <;> simp [ind, h]
  rw [h]
  exact memLp_indicator_const 2 hS.nullMeasurableSet 1 (.inr hSb)

/-- `‖symL 1_S‖² = |S|`. -/
theorem norm_symL_ind_sq (hS : MeasurableSet S) (hSb : volume S ≠ ⊤) :
    ‖symL fun ζ => (ind S ζ : ℂ)‖^2 = volume.real S := by
  rw [← Lp.norm_fourier_eq, Kinetic.norm_sq_eq_integral, ← integral_indicator_one hS]
  refine integral_congr_ae ?_
  filter_upwards [fourier_symL_ae (memLp_two_ind hS hSb)] with ζ hζ
  rw [hζ, norm_real, Real.norm_eq_abs, sq_abs, sq, ind_mul_self]
  rfl

theorem PiP_tensL (i : Fin (n+1)) (hS : MeasurableSet S) (f : LR) (w : L2 n) :
    PiP i S (tensL i f w) = tensL i f (PiR S w) := by
  have h1 := fourierMul_tensL (n := n) i (m1 := fun _ => 1) (m2 := fun ζ => (ind S ζ : ℂ))
    measurable_const (measurable_ofReal.comp (measurable_ind hS)) (C1 := 1) (C2 := 1)
    (fun t => by simp) (fun y => by rw [norm_real]; exact abs_ind_le S y) f w
  rw [Kinetic.fourierMul_one] at h1
  have h2 : tens i (fun _ : ℝ => (1:ℂ)) (fun ζ => (ind S ζ : ℂ)) =
      fun ζ => (ind S (spl i ζ).2 : ℂ) := by funext ζ; simp [tens]
  rw [h2] at h1
  exact h1

theorem isSelfAdjoint_PiP (i : Fin (n+1)) (S : Set (Pos n)) : IsSelfAdjoint (PiP i S) :=
  Kinetic.isSelfAdjoint_fourierMul _

theorem PiP_mul_self (i : Fin (n+1)) (hS : MeasurableSet S) : PiP i S * PiP i S = PiP i S := by
  rw [PiP, ← Kinetic.fourierMul_mul (memLp_top_indP i hS) (memLp_top_indP i hS)]
  congr 1; funext ζ
  rw [← ofReal_mul, ind_mul_self]

section DimP
variable {h c : ℝ} {V : ℝ → ℝ} {v1 Λ : ℝ} (P : PotR V v1 c)
include P

/-- `A` commutes with `Π_S`: both act on different factors. -/
theorem commute_AP_PiP (i : Fin (n+1)) (h : ℝ) (hS : MeasurableSet S) :
    Commute (AP i h c V) (PiP i S) := ext_tensL i fun f w => by
  change AP i h c V (PiP i S (tensL i f w)) = PiP i S (AP i h c V (tensL i f w))
  rw [PiP_tensL i hS, AP_tensL P, AP_tensL P, PiP_tensL i hS]

theorem commute_WP_PiP (i : Fin (n+1)) (hS : MeasurableSet S) :
    Commute (WP i V) (PiP i S) := ext_tensL i fun f w => by
  change WP i V (PiP i S (tensL i f w)) = PiP i S (WP i V (tensL i f w))
  rw [PiP_tensL i hS, WP_tensL P, WP_tensL P, PiP_tensL i hS]

omit P in
theorem isSelfAdjoint_AP (i : Fin (n+1)) (h c : ℝ) (V : ℝ → ℝ) : IsSelfAdjoint (AP i h c V) :=
  isSelfAdjoint_resA (Kinetic.isSelfAdjoint_fourierMul _) (Kinetic.isSelfAdjoint_mulFn _)

theorem adjoint_AP_mul_PiP (i : Fin (n+1)) (h : ℝ) (hS : MeasurableSet S) :
    ContinuousLinearMap.adjoint (AP i h c V * PiP i S) = AP i h c V * PiP i S := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, (isSelfAdjoint_AP i h c V).star_eq,
    (isSelfAdjoint_PiP i S).star_eq]
  exact (commute_AP_PiP P i h hS).eq.symm

/-! ## The point vectors -/

omit P in
/-- The point vectors of `AΠ_S`. -/
def eP (i : Fin (n+1)) (h c : ℝ) (V : ℝ → ℝ) (S : Set (Pos n)) (x : Pos (n+1)) : L2 (n+1) :=
  tensL i (eR h c V (x i)) (Kinetic.shift (spl i x).2 (symL fun ζ => (ind S ζ : ℂ)))

/-- **Point evaluation in `n+1` dimensions**: `(AΠ_S u)(x) = ⟨e_x, u⟩`. -/
theorem represents_eP (hh : 0 < h) (hper : ∀ t, V (t + Λ) = V t) (i : Fin (n+1))
    (hS : MeasurableSet S) (hSb : volume S ≠ ⊤) :
    Represents (latt Λ) (AP i h c V * PiP i S) (eP i h c V S) where
  ae_eq := ae_eq_inner_of_tensL i fun f w => by
    change AP i h c V (PiP i S (tensL i f w)) =ᵐ[volume] _
    rw [PiP_tensL i hS, AP_tensL P]
    refine (tensL_ae i _ _).trans ((tens_congr i (AR_ae P hh f)
      (fourierMul_ae_eq_shift (memLp_two_ind hS hSb) (memLp_top_ind hS) w)).trans ?_)
    refine .of_forall fun x => ?_
    beta_reduce
    rw [eP, inner_tensL]
    rfl
  covariant a x := by
    have hper' : ∀ t : ℝ, V (t + Λ * a i) = V t := fun t => by
      have := (show Function.Periodic V Λ from hper).int_mul (a i) t
      rwa [mul_comm] at this
    rw [eP, eP, shift_tensL]
    have e1 : (x + latt Λ a) i = x i + Λ * a i := rfl
    have e2 : (spl i (x + latt Λ a)).2 = (spl i (latt Λ a)).2 + (spl i x).2 := by
      rw [add_comm]; rfl
    rw [e1, e2, eR_shift P h hper', ← Kinetic.shift_shift]
    rfl
  continuous := by
    have h1 : Continuous fun x : Pos (n+1) => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have h2 : Continuous fun x : Pos (n+1) => (spl i x).2 := by
      unfold spl
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) (i.succAbove j)).continuous)
    exact (tensB i).continuous₂.comp (((continuous_eR h c V).comp h1).prodMk
      ((Kinetic.continuous_shift _).comp h2))

/-- **The density in `n+1` dimensions**: the set `S` contributes its volume times the density in one
dimension. -/
theorem norm_fcal_eP (i : Fin (n+1)) (h : ℝ) (hS : MeasurableSet S) (hSb : volume S ≠ ⊤)
    {f : ℝ → ℝ} (hf : Continuous f) (x : Pos (n+1)) :
    ‖fcal f (AP i h c V) (eP i h c V S x)‖^2 =
      volume.real S * ‖fcal f (AR h c V) (eR h c V (x i))‖^2 := by
  set w := Kinetic.shift (spl i x).2 (symL fun ζ => (ind S ζ : ℂ)) with hw
  have h1 := fcal_intertwine (isSelfAdjoint_AR h c V) (isSelfAdjoint_AP i h c V)
    (T := (tensB i).flip w) (fun u => AP_tensL P i h u w) hf (eR h c V (x i))
  have h2 : fcal f (AP i h c V) (eP i h c V S x) = tensL i (fcal f (AR h c V) (eR h c V (x i))) w :=
    h1
  rw [h2, norm_tensL, mul_pow, hw, LinearIsometryEquiv.norm_map, norm_symL_ind_sq hS hSb, mul_comm]

end DimP

end NextOrder.Fourth.OV
