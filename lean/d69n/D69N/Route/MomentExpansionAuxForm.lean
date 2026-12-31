/-
D69N formalization, the route to `WitnessHartree`: tools for node C6a, third part: the second-order
formula F2 for two labelled hydrogen atoms with a bounded interaction, written for functions.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.ResponseGap
public import D69N.Route.SecondOrder
public import D69N.Route.StatementsStage2

/-!
# Second-order perturbation theory for two hydrogen atoms

`T = h_X + h_Y + 1` with the ground state `p = φ ⊗ φ` and the gap `⅜` (Q1).

* `C6a.mulOp hm hM`: the multiplication by a measurable real function `m`, `|m| ≤ M`, on `L²`; it is
  self-adjoint and `‖mulOp‖ ≤ M`.
* `C6a.bform_eq`: `T(h, f) + ⟨h, (m - δ) f⟩` in terms of the form on the Hilbert space `H¹`.
* `C6a.h1N_eq`: `h1N` is the norm of the Hilbert space; `C6a.exists_norm_le_tNorm`: it is at most a
  constant times the form norm `(T(h,h) + ‖h‖²)^{1/2}` of F2.
* `C6a.perturb`: F2 (a), (b), (c) for a function `ψ ∈ H¹` with
  `|T(h, ψ) + ⟨h, (m - δ) ψ⟩| ≤ ε ‖h‖_{H¹}`, `|m| ≤ M`, `M + |δ| ≤ 3/64`.
* `C6a.response_norm_le`: `‖w‖_{H¹} ≤ C ‖G‖` for the solution `w ⟂ p` of `T w = G`;
  `C6a.exists_response`: comparison of the response to `m` with the response to a given function.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C6a

open PairGap

variable {N : ℕ}

/-! ## Multiplication by a bounded function -/

theorem memLp_mul {m : Pos N → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M)
    {f : Pos N → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x => (m x : ℂ) * f x) 2 volume :=
  hf.of_le_mul (c := M)
    ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

theorem norm_mul_toLp_le {m : Pos N → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M)
    {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    ‖(memLp_mul hm hM hf).toLp _‖ ≤ M * ‖hf.toLp f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(memLp_mul hm hM hf).coeFn_toLp, hf.coeFn_toLp] with x h1 h2
  rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- The operator of multiplication by `m`, `|m| ≤ M`, on `L²`. -/
noncomputable def mulOp {m : Pos N → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M) :
    Lp ℂ 2 (volume : Measure (Pos N)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos N)) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul hm hM (Lp.memLp f)).toLp _
      map_add' := fun f g => Lp.ext <| by
        filter_upwards [(memLp_mul hm hM (Lp.memLp (f + g))).coeFn_toLp,
          (memLp_mul hm hM (Lp.memLp f)).coeFn_toLp, (memLp_mul hm hM (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((memLp_mul hm hM (Lp.memLp f)).toLp _)
            ((memLp_mul hm hM (Lp.memLp g)).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]
      map_smul' := fun c f => Lp.ext <| by
        filter_upwards [(memLp_mul hm hM (Lp.memLp (c • f))).coeFn_toLp,
          (memLp_mul hm hM (Lp.memLp f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul hm hM (Lp.memLp f)).toLp _)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul,
          smul_eq_mul]
        ring }
    M fun f => by
      have h := norm_mul_toLp_le hm hM (Lp.memLp f)
      rwa [Lp.toLp_coeFn] at h

theorem mulOp_toLp {m : Pos N → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M)
    {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    mulOp hm hM (hf.toLp f) = (memLp_mul hm hM hf).toLp _ := by
  refine MemLp.toLp_congr (memLp_mul hm hM (Lp.memLp _)) (memLp_mul hm hM hf) ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem norm_mulOp_le {m : Pos N → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M) :
    ‖mulOp hm hM‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ ((abs_nonneg _).trans (hM 0)) _

theorem isSelfAdjoint_mulOp {m : Pos N → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M) :
    IsSelfAdjoint (mulOp hm hM) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => ?_
  have hf := Lp.toLp_coeFn f (Lp.memLp f)
  have hg := Lp.toLp_coeFn g (Lp.memLp g)
  rw [← hf, ← hg]
  change inner ℂ (mulOp hm hM _) _ = inner ℂ _ (mulOp hm hM _)
  rw [mulOp_toLp, mulOp_toLp, inner_toLp, inner_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-! ## The form and the norms -/

/-- `h1N` is the norm of the Hilbert space `H¹`. -/
theorem h1N_eq (f : H1Fun N) : f.h1N = ‖f.toS‖ := by
  have h := ScalarSpace.norm_toS_sq f
  have h1 : f.h1N = Real.sqrt (‖f.toS‖ ^ 2) := by
    rw [h]
    rfl
  rw [h1, Real.sqrt_sq (norm_nonneg _)]

theorem toS_comb (a b : ℂ) (f g : H1Fun N) :
    (H1Fun.comb a b f g).toS = a • f.toS + b • g.toS := by
  refine scalarIncl_injective N ?_
  rw [map_add, map_smul, map_smul]
  exact MemLp.toLp_add (f.ψ_memLp.const_mul a) (g.ψ_memLp.const_mul b)

/-- `T(h, f) + ⟨h, (m - δ) f⟩` in terms of the Hilbert space. -/
theorem bform_eq {m : Pos 2 → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M) (δ : ℝ)
    (h f : H1Fun 2) : bform (fun x => pairPot x + m x - δ) h f
      = pairForm h.toS f.toS + inner ℂ (scalarIncl 2 h.toS)
        (mulOp hm hM (scalarIncl 2 f.toS) - (δ : ℂ) • scalarIncl 2 f.toS) := by
  have i1 := integrable_labPot_comp (fun _ : Fin 2 => ({0} : Finset E3)) ∅ 1 id h f
  have i2 := integrable_conj_mul h.ψ_memLp (memLp_mul hm hM f.ψ_memLp)
  have i3 := (integrable_conj_mul h.ψ_memLp f.ψ_memLp).const_mul (δ : ℂ)
  rw [pairForm, ScalarSpace.labForm_toS, ScalarSpace.incl_toS, ScalarSpace.incl_toS, mulOp_toLp,
    inner_sub_right, inner_smul_right, inner_toLp, inner_toLp, bform, add_assoc]
  congr 1
  rw [← integral_const_mul, ← integral_sub i2 i3]
  refine Eq.trans ?_ (integral_add i1 (i2.sub i3))
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pairPot_eq_labPot]
  push_cast
  ring

/-- The norm of `H¹` is at most a constant times the form norm of F2. -/
theorem exists_norm_le_tNorm : ∃ K : ℝ, 1 ≤ K ∧ ∀ u : ScalarSpace 2,
    ‖u‖ ≤ K * tNorm (scalarIncl 2) pairForm u := by
  obtain ⟨c, hc, C, h⟩ := pairForm_garding
  have hK : 0 < (1 + |C|) / c := by positivity
  refine ⟨1 + Real.sqrt ((1 + |C|) / c), by linarith [Real.sqrt_nonneg ((1 + |C|) / c)],
    fun u => ?_⟩
  have h0 := pairForm_nonneg u
  have h1 := h u
  have h2 : ‖u‖ ^ 2 ≤ (1 + |C|) / c * ((pairForm u u).re + ‖scalarIncl 2 u‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have h3 : C * ‖scalarIncl 2 u‖ ^ 2 ≤ |C| * ‖scalarIncl 2 u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    nlinarith [mul_nonneg (abs_nonneg C) h0, sq_nonneg ‖scalarIncl 2 u‖]
  have h4 : ‖u‖ ≤ Real.sqrt ((1 + |C|) / c) * tNorm (scalarIncl 2) pairForm u := by
    rw [tNorm, ← Real.sqrt_mul hK.le]
    exact Real.le_sqrt_of_sq_le h2
  refine h4.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

theorem norm_incl_le_tNorm (u : ScalarSpace 2) :
    ‖scalarIncl 2 u‖ ≤ tNorm (scalarIncl 2) pairForm u :=
  Real.le_sqrt_of_sq_le (by linarith [pairForm_nonneg u])

/-- The gap in the form in which F2 uses it: `T(f,f) ≥ ⅜ ‖f - ⟨p,f⟩ p‖²`. -/
theorem gap_sub (u : ScalarSpace 2) :
    3 / 8 * ‖scalarIncl 2 u - (inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 u) : ℂ)
      • scalarIncl 2 pairFun.toS‖ ^ 2 ≤ (pairForm u u).re := by
  refine le_trans (le_of_eq ?_) (pairForm_gap u)
  set e := scalarIncl 2 pairFun.toS with he
  set v := scalarIncl 2 u with hv
  have he1 : ‖e‖ = 1 := norm_pairFun
  have h1 : inner ℂ v ((inner ℂ e v : ℂ) • e) = ((‖(inner ℂ e v : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm v e, mul_comm, conj_mul_self_eq]
  rw [@norm_sub_sq ℂ, h1, norm_smul, he1, mul_one]
  have h2 : RCLike.re (((‖(inner ℂ e v : ℂ)‖ ^ 2 : ℝ) : ℂ)) = ‖(inner ℂ e v : ℂ)‖ ^ 2 :=
    Complex.ofReal_re _
  rw [h2]
  ring

/-! ## The second-order formula -/

/-- `⟨p, m p⟩`. -/
noncomputable def meanGs (m : Pos 2 → ℝ) : ℝ := ∫ x, m x * pairGs x ^ 2

theorem inner_mulOp_pairFun {m : Pos 2 → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M) :
    inner ℂ (scalarIncl 2 pairFun.toS) (mulOp hm hM (scalarIncl 2 pairFun.toS))
      = (meanGs m : ℂ) := by
  rw [ScalarSpace.incl_toS, mulOp_toLp, inner_toLp, meanGs, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pairFun_ψ, Complex.conj_ofReal]
  push_cast
  ring

/-- The constants of `perturb_core`. -/
theorem const_aux {C K t ε : ℝ} (hC : 0 < C) (hK : 1 ≤ K) (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    K * (C * (t + K * ε)) ≤ (K + K * C * K) * (t + ε) ∧
    C * (t + K * ε) ≤ (K + K * C * K) * (t + ε) ∧ K * ε ≤ (K + K * C * K) * ε := by
  have hK0 : 0 < K := by linarith
  have hCK : 0 < C * K := by positivity
  have h1 : C * (t + K * ε) ≤ C * K * (t + ε) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    nlinarith
  have h2 : 0 ≤ t + ε := by positivity
  have h3 : 0 < K * C * K := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc K * (C * (t + K * ε)) ≤ K * (C * K * (t + ε)) := mul_le_mul_of_nonneg_left h1 hK0.le
      _ = K * C * K * (t + ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h2
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ h2)
    nlinarith
  · exact mul_le_mul_of_nonneg_right (by linarith) hε

/-- F2 for the form of two hydrogen atoms, with the norm of `H¹` in place of the form norm. -/
theorem perturb_core : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (B : Lp ℂ 2 (volume : Measure (Pos 2)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos 2)))
      (M δ ε : ℝ) (κ a : ℂ) (χ : ScalarSpace 2), IsSelfAdjoint B → ‖B‖ ≤ M →
      M + |δ| ≤ 3 / 64 → 0 ≤ ε →
      inner ℂ (scalarIncl 2 pairFun.toS) (B (scalarIncl 2 pairFun.toS)) = a →
      inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 χ) = 0 →
      (∀ v, ‖pairForm v (κ • pairFun.toS + χ)
        + inner ℂ (scalarIncl 2 v) (B (scalarIncl 2 (κ • pairFun.toS + χ))
          - (δ : ℂ) • scalarIncl 2 (κ • pairFun.toS + χ))‖ ≤ ε * ‖v‖) →
      ‖χ‖ ≤ C * (‖B (scalarIncl 2 pairFun.toS)‖ * ‖κ‖ + ε) ∧
      ‖scalarIncl 2 χ‖ ≤ C * (‖B (scalarIncl 2 pairFun.toS)‖ * ‖κ‖ + ε) ∧
      ‖κ‖ * ‖(δ : ℂ) - a‖ ≤ ‖B (scalarIncl 2 pairFun.toS)‖ * ‖scalarIncl 2 χ‖ + C * ε ∧
      ∀ w : ScalarSpace 2, inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 w) = 0 →
        (∀ v, pairForm v w = inner ℂ (scalarIncl 2 v) (B (scalarIncl 2 pairFun.toS)
          - a • scalarIncl 2 pairFun.toS)) →
        ‖χ + κ • w‖ ≤ C * ((M + |δ|) * ‖scalarIncl 2 χ‖ + ε) := by
  obtain ⟨C, hC, F2⟩ := F2_SecondOrder_holds (3 / 8) (by norm_num)
  obtain ⟨K, hK, HK⟩ := exists_norm_le_tNorm
  have hK0 : 0 < K := by linarith
  refine ⟨K + K * C * K, by nlinarith [mul_pos (mul_pos hK0 hC) hK0],
    fun B M δ ε κ a χ hB hBM hMδ hε ha hχ H => ?_⟩
  subst ha
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hBM
  have hTu : ∀ v : ScalarSpace 2, pairForm v pairFun.toS = 0 := fun v => by
    rw [pairForm_hermitian, pairForm_pairFun, map_zero]
  have hr : ∀ v, ‖pairForm v (κ • pairFun.toS + χ)
        + inner ℂ (scalarIncl 2 v) (B (scalarIncl 2 (κ • pairFun.toS + χ))
          - (δ : ℂ) • scalarIncl 2 (κ • pairFun.toS + χ))‖
          ≤ (K * ε) * tNorm (scalarIncl 2) pairForm v := fun v => by
    refine (H v).trans ?_
    calc ε * ‖v‖ ≤ ε * (K * tNorm (scalarIncl 2) pairForm v) :=
            mul_le_mul_of_nonneg_left (HK _) hε
        _ = _ := by ring
  have F2' := @F2 (ScalarSpace 2) (Lp ℂ 2 (volume : Measure (Pos 2))) _ _ _ _ _ _ (scalarIncl 2)
  have F3 := F2' pairForm B pairFun.toS χ κ δ (K * ε) pairForm_hermitian hB norm_pairFun hTu
    gap_sub hχ ((add_le_add_left hBM _).trans (by linarith)) (by positivity)
  obtain ⟨r1, r2, r3, -⟩ := F3 hr
  clear F2' F3 F2
  have h2 : 0 ≤ ‖scalarIncl 2 χ‖ := norm_nonneg _
  obtain ⟨c1, c2, c3⟩ := const_aux hC hK (ε := ε)
    (t := ‖B (scalarIncl 2 pairFun.toS)‖ * ‖κ‖) (by positivity) hε
  have g1 := (HK χ).trans ((mul_le_mul_of_nonneg_left r1 hK0.le).trans c1)
  have g2 := (norm_incl_le_tNorm χ).trans (r1.trans c2)
  refine ⟨g1, g2, r2.trans (by linarith), fun w hw1 hw2 => ?_⟩
  have h3 : (‖B‖ + |δ|) * ‖scalarIncl 2 χ‖ ≤ (M + |δ|) * ‖scalarIncl 2 χ‖ :=
    mul_le_mul_of_nonneg_right (by linarith) h2
  obtain ⟨d1, -, -⟩ := const_aux hC hK (ε := ε)
    (t := (M + |δ|) * ‖scalarIncl 2 χ‖) (by positivity) hε
  have r3' := r3 w hw1 hw2
  have g3 := HK (χ + κ • w)
  refine g3.trans ((mul_le_mul_of_nonneg_left r3' hK0.le).trans (le_trans ?_ d1))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC.le) hK0.le

/-- The decomposition `ψ = κ p + ξ`, `κ = ⟨p, ψ⟩`, `ξ ⟂ p`. -/
theorem exists_decomp (ψ : H1Fun 2) : ∃ ξ : H1Fun 2,
    (∀ x, ψ.ψ x = ovlGs ψ.ψ * (pairGs x : ℂ) + ξ.ψ x) ∧ ovlGs ξ.ψ = 0 ∧
    ovlGs ψ.ψ • pairFun.toS + ξ.toS = ψ.toS ∧
    ψ.nSq = ‖ovlGs ψ.ψ‖ ^ 2 + ‖scalarIncl 2 ξ.toS‖ ^ 2 := by
  have he1 : ‖scalarIncl 2 pairFun.toS‖ = 1 := norm_pairFun
  have hee : (inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 pairFun.toS) : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he1]
    simp
  have hκ : inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 ψ.toS) = ovlGs ψ.ψ :=
    inner_pairFun ψ.ψ_memLp
  have hS := toS_comb 1 (-ovlGs ψ.ψ) ψ pairFun
  rw [one_smul, neg_smul, ← sub_eq_add_neg] at hS
  have hψ : ovlGs ψ.ψ • pairFun.toS + (H1Fun.comb 1 (-ovlGs ψ.ψ) ψ pairFun).toS = ψ.toS := by
    rw [hS]
    abel
  have h0 : inner ℂ (scalarIncl 2 pairFun.toS)
      (scalarIncl 2 (H1Fun.comb 1 (-ovlGs ψ.ψ) ψ pairFun).toS) = 0 := by
    rw [hS, map_sub, map_smul, inner_sub_right, inner_smul_right, hκ, hee, mul_one, sub_self]
  refine ⟨H1Fun.comb 1 (-ovlGs ψ.ψ) ψ pairFun, fun x => ?_, ?_, hψ, ?_⟩
  · change ψ.ψ x = ovlGs ψ.ψ * _ + (1 * ψ.ψ x + -ovlGs ψ.ψ * pairFun.ψ x)
    rw [pairFun_ψ]
    ring
  · rw [← h0]
    exact (inner_pairFun (H1Fun.ψ_memLp _)).symm
  · rw [← ScalarSpace.norm_incl_toS_sq, ← hψ, map_add, map_smul, @norm_add_sq ℂ,
      inner_smul_left, h0, mul_zero, norm_smul, he1, mul_one]
    simp

/-- **F2 for two hydrogen atoms.**  Let `m` be measurable with `|m| ≤ M`, `M + |δ| ≤ 3/64`, and let
`ψ ∈ H¹` satisfy `|T(h, ψ) + ⟨h, (m - δ) ψ⟩| ≤ ε ‖h‖_{H¹}` for all `h ∈ H¹`.  Write
`ψ = κ p + ξ`, `ξ ⟂ p`.  Then, with an absolute `C`,
1. `‖ξ‖_{H¹} ≤ C (‖m p‖ |κ| + ε)`;
2. `|κ| |δ - ⟨p, m p⟩| ≤ ‖m p‖ ‖ξ‖ + C ε`;
3. if `w ⟂ p` and `T w = m p - ⟨p, m p⟩ p`, then `‖ξ + κ w‖_{H¹} ≤ C ((M + |δ|) ‖ξ‖ + ε)`. -/
theorem perturb : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : Pos 2 → ℝ) (hm : Measurable m) (M : ℝ)
    (hM : ∀ x, |m x| ≤ M) (δ ε : ℝ) (ψ : H1Fun 2), M + |δ| ≤ 3 / 64 → 0 ≤ ε →
    (∀ h : H1Fun 2, ‖bform (fun x => pairPot x + m x - δ) h ψ‖ ≤ ε * h.h1N) →
    ∃ ξ : H1Fun 2, (∀ x, ψ.ψ x = ovlGs ψ.ψ * (pairGs x : ℂ) + ξ.ψ x) ∧ ovlGs ξ.ψ = 0 ∧
      ψ.nSq = ‖ovlGs ψ.ψ‖ ^ 2 + ‖scalarIncl 2 ξ.toS‖ ^ 2 ∧
      ‖ξ.toS‖ ≤ C * (‖mulOp hm hM (scalarIncl 2 pairFun.toS)‖ * ‖ovlGs ψ.ψ‖ + ε) ∧
      ‖scalarIncl 2 ξ.toS‖ ≤ C * (‖mulOp hm hM (scalarIncl 2 pairFun.toS)‖ * ‖ovlGs ψ.ψ‖ + ε) ∧
      ‖ovlGs ψ.ψ‖ * |δ - meanGs m|
        ≤ ‖mulOp hm hM (scalarIncl 2 pairFun.toS)‖ * ‖scalarIncl 2 ξ.toS‖ + C * ε ∧
      ∀ w : ScalarSpace 2, inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 w) = 0 →
        (∀ v, pairForm v w = inner ℂ (scalarIncl 2 v) (mulOp hm hM (scalarIncl 2 pairFun.toS)
          - (meanGs m : ℂ) • scalarIncl 2 pairFun.toS)) →
        ‖ξ.toS + ovlGs ψ.ψ • w‖ ≤ C * ((M + |δ|) * ‖scalarIncl 2 ξ.toS‖ + ε) := by
  obtain ⟨C, hC, H2⟩ := perturb_core
  refine ⟨C, hC, fun m hm M hM δ ε ψ hMδ hε H => ?_⟩
  obtain ⟨ξ, e1, e2, e3, e4⟩ := exists_decomp ψ
  have e5 : inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 ξ.toS) = 0 :=
    (inner_pairFun ξ.ψ_memLp).trans e2
  obtain ⟨r1, r2, r3, r4⟩ := H2 (mulOp hm hM) M δ ε (ovlGs ψ.ψ) (meanGs m : ℂ) ξ.toS
    (isSelfAdjoint_mulOp hm hM) (norm_mulOp_le hm hM) hMδ hε (inner_mulOp_pairFun hm hM) e5
    fun v => by
      obtain ⟨h, rfl⟩ := ScalarSpace.exists_h1Fun v
      rw [e3, ← bform_eq hm hM, ← h1N_eq]
      exact H h
  refine ⟨ξ, e1, e2, e4, r1, r2, ?_, r4⟩
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at r3

/-- `‖w‖_{H¹} ≤ C ‖g‖` for the solution `w ⟂ p` of `T w = g`. -/
theorem response_norm_le : ∃ C : ℝ, 0 < C ∧ ∀ (g : Lp ℂ 2 (volume : Measure (Pos 2)))
    (w : ScalarSpace 2), inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 w) = 0 →
    (∀ v, pairForm w v = inner ℂ g (scalarIncl 2 v)) → ‖w‖ ≤ C * ‖g‖ := by
  obtain ⟨K, hK, HK⟩ := exists_norm_le_tNorm
  refine ⟨K * 4, by linarith, fun g w h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := pair_solution_bounds h1 h2
  have h5 : tNorm (scalarIncl 2) pairForm w ≤ 4 * ‖g‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h6 := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [sq_nonneg ‖g‖]
  calc ‖w‖ ≤ K * tNorm (scalarIncl 2) pairForm w := HK w
    _ ≤ K * (4 * ‖g‖) := mul_le_mul_of_nonneg_left h5 (by linarith)
    _ = _ := by ring

/-- **The response to the interaction.**  Let `|m| ≤ M` and let `w₀` be the response to `G ∈ L²`,
`T w₀ = G`, `w₀ ⟂ p`.  There is `w ⟂ p` with `T w = m p - ⟨p, m p⟩ p`, and
`‖w - w₀‖_{H¹} ≤ C (‖m p - G‖ + |⟨p, m p⟩|)` with an absolute `C`. -/
theorem exists_response : ∃ C : ℝ, 0 < C ∧ ∀ (m : Pos 2 → ℝ) (hm : Measurable m) (M : ℝ)
    (hM : ∀ x, |m x| ≤ M) (G : Pos 2 → ℂ) (hG : MemLp G 2 volume) (w₀ : H1Fun 2),
    IsResponse G w₀ → ∃ w : ScalarSpace 2,
      inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 w) = 0 ∧
      (∀ v, pairForm v w = inner ℂ (scalarIncl 2 v) (mulOp hm hM (scalarIncl 2 pairFun.toS)
        - (meanGs m : ℂ) • scalarIncl 2 pairFun.toS)) ∧
      ‖w - w₀.toS‖
        ≤ C * (‖mulOp hm hM (scalarIncl 2 pairFun.toS) - hG.toLp G‖ + |meanGs m|) := by
  obtain ⟨C, hC, H⟩ := response_norm_le
  refine ⟨C, hC, fun m hm M hM G hG w₀ hw₀ => ?_⟩
  obtain ⟨h1, h2⟩ := (isResponse_iff w₀ hG).1 hw₀
  have he1 : ‖scalarIncl 2 pairFun.toS‖ = 1 := norm_pairFun
  have hee : (inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 pairFun.toS) : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he1]
    simp
  have hg : inner ℂ (scalarIncl 2 pairFun.toS) (mulOp hm hM (scalarIncl 2 pairFun.toS)
      - (meanGs m : ℂ) • scalarIncl 2 pairFun.toS) = 0 := by
    rw [inner_sub_right, inner_smul_right, hee, inner_mulOp_pairFun, mul_one, sub_self]
  have h0 := @FormGap.exists_solution_of_gap (Lp ℂ 2 (volume : Measure (Pos 2))) (ScalarSpace 2)
    _ _ _ _ (scalarIncl 2) pairForm _ _
  obtain ⟨w, h3, h4⟩ := h0 pairForm_hermitian pairForm_nonneg pairForm_garding norm_pairFun
    pairForm_pairFun (γ := 3 / 8) (by norm_num) pairForm_gap hg
  refine ⟨w, h3, fun v => ?_, ?_⟩
  · rw [pairForm_hermitian, h4, inner_conj_symm]
  · have h5 := H (mulOp hm hM (scalarIncl 2 pairFun.toS)
      - (meanGs m : ℂ) • scalarIncl 2 pairFun.toS - hG.toLp G) (w - w₀.toS)
      (by rw [map_sub, inner_sub_right, h1, h3, sub_self])
      (fun v => by rw [map_sub, sub_apply, h2, h4, ← inner_sub_left])
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs]

end C6a

end D69N
