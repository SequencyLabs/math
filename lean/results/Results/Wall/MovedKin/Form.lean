import Results.Wall.MovedKin.Coef
import Results.Wall.Forms

/-! Package A34: the sesquilinear forms on `H¹_a` built from the coefficients, their values on
states, and the two estimates. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BoundedContinuousFunction ENNReal
open D69N (E3 Pos Spin Molecule H1State FormSpace formIncl L2Spin AntisymL2)

noncomputable section

namespace Results.Wall.MovedKinAux

variable {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} {n : ℕ}

/-- `L²` of the positions. -/
abbrev L2 (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (Pos n))

/-- Sesquilinear forms on `H¹_a`. -/
abbrev Sq (n : ℕ) : Type := FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ

instance (n : ℕ) : SeminormedAddCommGroup (Sq n) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (E := FormSpace n)
    (F := FormSpace n →L[ℂ] ℂ) (σ₁₂ := starRingEnd ℂ)

instance (n : ℕ) : NormedSpace ℂ (Sq n) :=
  ContinuousLinearMap.toNormedSpace (E := FormSpace n)
    (F := FormSpace n →L[ℂ] ℂ) (σ₁₂ := starRingEnd ℂ)

/-! ### One term -/

/-- A bounded continuous function is in `L^∞`. -/
theorem memLp_top (c : Pos n →ᵇ ℂ) : MemLp (c : Pos n → ℂ) ∞ volume :=
  memLp_top_of_bound c.continuous.aestronglyMeasurable ‖c‖
    (Eventually.of_forall fun x => c.norm_coe_le_norm x)

/-- Multiplication by `c` on `L²`. -/
def mulB (c : Pos n →ᵇ ℂ) : L2 n →L[ℂ] L2 n := Forms.mulL c (memLp_top c)

/-- `mulB c` is multiplication by `c`. -/
theorem coeFn_mulB (c : Pos n →ᵇ ℂ) (f : L2 n) :
    (mulB c f : Pos n → ℂ) =ᵐ[volume] fun x => c x * f x :=
  Forms.coeFn_mulL _ _ f

/-- The norm of a product with a bounded function. -/
theorem norm_mulB (c : Pos n →ᵇ ℂ) (f : L2 n) : ‖mulB c f‖ ≤ ‖c‖ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulB c f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm x) (norm_nonneg _)

/-- `mulB` is additive in the function. -/
theorem mulB_add (c c' : Pos n →ᵇ ℂ) (f : L2 n) : mulB (c + c') f = mulB c f + mulB c' f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulB (c + c') f, coeFn_mulB c f, coeFn_mulB c' f,
    Lp.coeFn_add (mulB c f) (mulB c' f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, add_apply, add_mul]

/-- `mulB` is homogeneous in the function. -/
theorem mulB_smul (z : ℂ) (c : Pos n →ᵇ ℂ) (f : L2 n) : mulB (z • c) f = z • mulB c f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulB (z • c) f, coeFn_mulB c f, Lp.coeFn_smul z (mulB c f)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- `(u, v) ↦ ⟨P u, c Q v⟩`. -/
def tm (P Q : FormSpace n →L[ℂ] L2 n) (c : Pos n →ᵇ ℂ) : Sq n :=
  (innerSL ℂ).bilinearComp P ((mulB c).comp Q)

/-- `tm` as an inner product. -/
theorem tm_apply (P Q : FormSpace n →L[ℂ] L2 n) (c : Pos n →ᵇ ℂ) (u v : FormSpace n) :
    tm P Q c u v = inner ℂ (P u) (mulB c (Q v)) := rfl

/-- `tm` as a bounded linear function of the coefficient. -/
def termL (P Q : FormSpace n →L[ℂ] L2 n) : (Pos n →ᵇ ℂ) →L[ℂ] Sq n :=
  LinearMap.mkContinuous
    { toFun := tm P Q
      map_add' := fun c c' => by
        refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
        simp only [add_apply, tm_apply, mulB_add, inner_add_right]
      map_smul' := fun z c => by
        refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
        simp only [RingHom.id_apply, smul_apply, tm_apply, mulB_smul,
          inner_smul_right, smul_eq_mul] }
    (‖P‖ * ‖Q‖) fun c => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖inner ℂ (P u) (mulB c (Q v))‖ ≤ _
      refine (norm_inner_le_norm _ _).trans ?_
      have h1 := (norm_mulB c (Q v)).trans
        (mul_le_mul_of_nonneg_left (Q.le_opNorm v) (norm_nonneg c))
      refine (mul_le_mul (P.le_opNorm u) h1 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring

/-- `termL` as an integral. -/
theorem termL_apply (P Q : FormSpace n →L[ℂ] L2 n) (c : Pos n →ᵇ ℂ) (u v : FormSpace n) :
    termL P Q c u v = ∫ x, conj ((P u : Pos n → ℂ) x) * (c x * (Q v : Pos n → ℂ) x) := by
  change inner ℂ (P u) (mulB c (Q v)) = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulB c (Q v)] with x hx
  rw [RCLike.inner_apply, hx, mul_comm]

/-! ### The components of a state -/

/-- `∂_{j,b} u(·,s)` for `some b`, `u(·,s)` for `none`. -/
def qv (Φ : H1State n) (j : Fin n) (s : Spin n) : Option (Fin 3) → Pos n → ℂ
  | some b => Φ.grad j b s
  | none => Φ.ψ s

/-- The components of a state are square integrable. -/
theorem memLp_qv (Φ : H1State n) (j : Fin n) (s : Spin n) (k : Option (Fin 3)) :
    MemLp (qv Φ j s k) 2 volume := by
  cases k with
  | some b => exact Φ.grad_memLp j b s
  | none => exact Φ.ψ_memLp s

/-- The components as bounded operators on `H¹_a`. -/
def qop (j : Fin n) (s : Spin n) : Option (Fin 3) → FormSpace n →L[ℂ] L2 n
  | some b => (PiLp.proj 2 (fun _ : Spin n => L2 n) s).comp
      ((PiLp.proj 2 (fun _ : Fin n × Fin 3 => L2Spin n) (j, b)).comp (D69N.formGrad n))
  | none => (PiLp.proj 2 (fun _ : Spin n => L2 n) s).comp
      ((AntisymL2 n).subtypeL.comp (formIncl n))

/-- `qop` gives the components of a state. -/
theorem coeFn_qop (Φ : H1State n) (j : Fin n) (s : Spin n) (k : Option (Fin 3)) :
    (qop j s k Φ.toForm : Pos n → ℂ) =ᵐ[volume] qv Φ j s k := by
  cases k with
  | some b => exact Φ.coeFn_toForm_snd j b s
  | none => exact Φ.coeFn_toForm_fst s

/-- `termL` on two states. -/
theorem termL_states (j : Fin n) (s : Spin n) (k l : Option (Fin 3)) (c : Pos n →ᵇ ℂ)
    (Φ Ψ : H1State n) : termL (qop j s k) (qop j s l) c Φ.toForm Ψ.toForm
      = ∫ x, conj (qv Φ j s k x) * (c x * qv Ψ j s l x) := by
  rw [termL_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_qop Φ j s k, coeFn_qop Ψ j s l] with x h1 h2
  rw [h1, h2]

/-- The integrand of one term is integrable. -/
theorem integrable_term (j : Fin n) (s : Spin n) (k l : Option (Fin 3)) (c : Pos n →ᵇ ℂ)
    (Φ Ψ : H1State n) : Integrable (fun x => conj (qv Φ j s k x) * (c x * qv Ψ j s l x)) := by
  have h1 : MemLp (fun x => c x * qv Ψ j s l x) 2 volume :=
    (memLp_top c).fun_mul (memLp_qv Ψ j s l)
  have h2 : MemLp (fun x => conj (qv Φ j s k x)) 2 volume := (memLp_qv Φ j s k).star
  exact h2.integrable_mul h1

/-! ### The two forms -/

/-- The form `½ Σ |∇ T_t⁻¹ u|²`, holomorphic in `t`. -/
def formA (h : IsPush U mol w e) (n : ℕ) (t : ℂ) : Sq n :=
  (1 / 2 : ℂ) • ∑ s : Spin n, ∑ j : Fin n, ∑ a : Fin 3, ∑ k, ∑ l,
    termL (qop j s k) (qop j s l) (bK h t j a k * bK h t j a l)

/-- The form of the generator. -/
def formG (h : IsPush U mol w e) (n : ℕ) (t : ℂ) : Sq n :=
  ∑ s : Spin n, ∑ j : Fin n, ∑ l, termL (qop j s none) (qop j s l) (bH h t j l)

/-- `formA` is holomorphic. -/
theorem diff_formA (h : IsPush U mol w e) :
    DifferentiableOn ℂ (formA h n) (Metric.ball 0 (1 / 4)) := by
  refine DifferentiableOn.const_smul (c := (1 / 2 : ℂ)) ?_
  refine DifferentiableOn.fun_sum fun s _ => DifferentiableOn.fun_sum fun j _ =>
    DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun k _ =>
    DifferentiableOn.fun_sum fun l _ => ?_
  exact (termL (qop j s k) (qop j s l)).differentiable.comp_differentiableOn
    ((diff_bK h j a k).mul (diff_bK h j a l))

/-- `formG` is holomorphic. -/
theorem diff_formG (h : IsPush U mol w e) :
    DifferentiableOn ℂ (formG h n) (Metric.ball 0 (1 / 4)) := by
  refine DifferentiableOn.fun_sum fun s _ => DifferentiableOn.fun_sum fun j _ =>
    DifferentiableOn.fun_sum fun l _ => ?_
  exact (termL (qop j s none) (qop j s l)).differentiable.comp_differentiableOn (diff_bH h j l)

/-- The pulled back gradient. -/
def pg (h : IsPush U mol w e) (t : ℂ) (Φ : H1State n) (j : Fin n) (a : Fin 3) (s : Spin n)
    (x : Pos n) : ℂ := ∑ k, bK h t j a k x * qv Φ j s k x

/-- `formA` on states. -/
theorem formA_apply (h : IsPush U mol w e) (t : ℂ) (Φ Ψ : H1State n) :
    formA h n t Φ.toForm Ψ.toForm = (1 / 2 : ℂ) * ∑ s : Spin n, ∑ j : Fin n, ∑ a : Fin 3,
      ∫ x, (∑ k, bK h t j a k x * conj (qv Φ j s k x)) * pg h t Ψ j a s x := by
  simp only [formA, smul_apply, sum_apply, smul_eq_mul, termL_states]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  simp only [← integral_finsetSum _ fun l _ => integrable_term j s _ l _ Φ Ψ]
  rw [← integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => integrable_term j s k l _ Φ Ψ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pg, Finset.sum_mul_sum, mul_apply]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `formG` on states. -/
theorem formG_apply (h : IsPush U mol w e) (t : ℂ) (v u : H1State n) :
    formG h n t v.toForm u.toForm = ∑ s : Spin n, ∑ j : Fin n,
      ∫ x, conj (v.ψ s x) * ∑ l, bH h t j l x * qv u j s l x := by
  simp only [formG, sum_apply, termL_states]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_finsetSum _ fun l _ => integrable_term j s none l _ v u]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Finset.mul_sum]
  rfl

/-! ### The local quantity -/

/-- `(|u|² + |∇_j u|²)^{1/2}` at `x`. -/
def nq (Φ : H1State n) (j : Fin n) (s : Spin n) (x : Pos n) : ℝ :=
  Real.sqrt (∑ k, ‖qv Φ j s k x‖ ^ 2)

/-- `nq` restricted to `x_j ∈ U`. -/
def nqU (U : Set E3) (Φ : H1State n) (j : Fin n) (s : Spin n) (x : Pos n) : ℝ :=
  U.indicator (fun _ => (1 : ℝ)) (x j) * nq Φ j s x

/-- An indicator is its own square. -/
theorem ind_sq (U : Set E3) (y : E3) :
    U.indicator (fun _ => (1 : ℝ)) y * U.indicator (fun _ => (1 : ℝ)) y
      = U.indicator (fun _ => (1 : ℝ)) y := by
  by_cases h : y ∈ U <;> simp [h]

/-- An indicator is nonnegative. -/
theorem ind_nonneg (U : Set E3) (y : E3) : 0 ≤ U.indicator (fun _ => (1 : ℝ)) y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- An indicator is at most one. -/
theorem ind_le (U : Set E3) (y : E3) : U.indicator (fun _ => (1 : ℝ)) y ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) _

/-- `nq` is nonnegative. -/
theorem nq_nonneg (Φ : H1State n) (j : Fin n) (s : Spin n) (x : Pos n) : 0 ≤ nq Φ j s x :=
  Real.sqrt_nonneg _

/-- `nqU` is nonnegative. -/
theorem nqU_nonneg (U : Set E3) (Φ : H1State n) (j : Fin n) (s : Spin n) (x : Pos n) :
    0 ≤ nqU U Φ j s x := mul_nonneg (ind_nonneg _ _) (nq_nonneg _ _ _ _)

/-- A sum of at most four norms. -/
theorem sum_norm_le (Φ : H1State n) (j : Fin n) (s : Spin n) (x : Pos n) :
    ∑ k, ‖qv Φ j s k x‖ ≤ 2 * nq Φ j s x := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖qv Φ j s k x‖)
  have h2 : ((Finset.univ : Finset (Option (Fin 3))).card : ℝ) = 4 := by simp
  rw [h2] at h1
  have h3 : nq Φ j s x ^ 2 = ∑ k, ‖qv Φ j s k x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity [nq_nonneg Φ j s x])).2
  rw [mul_pow, h3]
  linarith

/-- One component is bounded by `nq`. -/
theorem norm_qv_le (Φ : H1State n) (j : Fin n) (s : Spin n) (k : Option (Fin 3)) (x : Pos n) :
    ‖qv Φ j s k x‖ ≤ nq Φ j s x :=
  Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun k => ‖qv Φ j s k x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k))

/-- `nq` is square integrable. -/
theorem memLp_nq (Φ : H1State n) (j : Fin n) (s : Spin n) : MemLp (nq Φ j s) 2 volume := by
  have hi : ∀ k, Integrable (fun x => ‖qv Φ j s k x‖ ^ 2) volume := fun k =>
    (memLp_two_iff_integrable_sq_norm (memLp_qv Φ j s k).aestronglyMeasurable).1 (memLp_qv Φ j s k)
  have hs : Integrable (fun x => ∑ k, ‖qv Φ j s k x‖ ^ 2) volume :=
    integrable_finsetSum _ fun k _ => hi k
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hs.1)).2 (hs.congr ?_)
  exact Eventually.of_forall fun x =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

/-- `nqU` is square integrable. -/
theorem memLp_nqU {U : Set E3} (hU : MeasurableSet U) (Φ : H1State n) (j : Fin n) (s : Spin n) :
    MemLp (nqU U Φ j s) 2 volume := by
  have h1 : MemLp (fun x : Pos n => U.indicator (fun _ => (1 : ℝ)) (x j)) ∞ volume :=
    memLp_top_of_bound ((measurable_const.indicator hU).comp
      (measurable_pi_apply j)).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le _ _)
  exact h1.fun_mul (memLp_nq Φ j s)

/-- The squares of `nqU` add up to `𝕋_U + ⟨n_U⟩`. -/
theorem sum_nqU {U : Set E3} (hU : MeasurableSet U) (Φ : H1State n) :
    ∑ s : Spin n, ∑ j : Fin n, ∫ x, nqU U Φ j s x ^ 2 = kinOn U Φ + avg (cnt U) Φ.ψ := by
  have hi : ∀ (s : Spin n) (j : Fin n) (f : Pos n → ℂ), MemLp f 2 volume →
      Integrable (fun x => U.indicator (fun _ => (1 : ℝ)) (x j) * ‖f x‖ ^ 2) volume := by
    intro s j f hf
    refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).bdd_mul (c := 1)
      ((measurable_const.indicator hU).comp (measurable_pi_apply j)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le _ _
  unfold kinOn avg cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∀ x : Pos n, (∑ i, U.indicator (fun _ => (1 : ℝ)) (x i)) * ‖Φ.ψ s x‖ ^ 2
      = ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i) * ‖Φ.ψ s x‖ ^ 2 :=
    fun x => Finset.sum_mul _ _ _
  simp only [h1]
  rw [integral_finsetSum _ fun j _ => hi s j _ (Φ.ψ_memLp s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_finsetSum _ fun a _ => hi s j _ (Φ.grad_memLp j a s),
    ← integral_add (integrable_finsetSum _ fun a _ => hi s j _ (Φ.grad_memLp j a s))
      (hi s j _ (Φ.ψ_memLp s))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h3 : nq Φ j s x ^ 2 = ∑ k, ‖qv Φ j s k x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change nqU U Φ j s x ^ 2 = _
  rw [nqU, mul_pow, sq (Set.indicator _ _ _), ind_sq, h3, Fintype.sum_option, mul_add,
    Finset.mul_sum, add_comm]
  rfl

/-- Cauchy--Schwarz over spins, electrons and positions. -/
theorem cs {U : Set E3} (hU : MeasurableSet U) (Φ Ψ : H1State n) :
    ∑ s : Spin n, ∑ j : Fin n, ∫ x, nqU U Φ j s x * nqU U Ψ j s x
      ≤ Real.sqrt (kinOn U Φ + avg (cnt U) Φ.ψ) * Real.sqrt (kinOn U Ψ + avg (cnt U) Ψ.ψ) := by
  have h1 : ∀ (s : Spin n) (j : Fin n), ∫ x, nqU U Φ j s x * nqU U Ψ j s x
      ≤ Real.sqrt (∫ x, nqU U Φ j s x ^ 2) * Real.sqrt (∫ x, nqU U Ψ j s x ^ 2) := by
    intro s j
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Pos n)))
      Real.HolderConjugate.two_two (f := nqU U Φ j s) (g := nqU U Ψ j s)
      (Eventually.of_forall (nqU_nonneg U Φ j s)) (Eventually.of_forall (nqU_nonneg U Ψ j s))
      (by rw [ENNReal.ofReal_ofNat]; exact memLp_nqU hU Φ j s)
      (by rw [ENNReal.ofReal_ofNat]; exact memLp_nqU hU Ψ j s)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    exact h
  rw [← sum_nqU hU Φ, ← sum_nqU hU Ψ]
  simp only [← Fintype.sum_prod_type']
  refine (Finset.sum_le_sum fun p _ => h1 p.1 p.2).trans ?_
  exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => integral_nonneg fun _ => sq_nonneg _)

/-! ### The estimates -/

/-- The product of two `nqU` is integrable. -/
theorem integrable_nn {U : Set E3} (hU : MeasurableSet U) (Φ Ψ : H1State n) (j : Fin n)
    (s : Spin n) : Integrable (fun x => nqU U Φ j s x * nqU U Ψ j s x) volume :=
  (memLp_nqU hU Φ j s).integrable_mul (memLp_nqU hU Ψ j s)

/-- At time zero only `∂_a u` remains. -/
theorem pg_zero_sum (a : Fin 3) (q : Option (Fin 3) → ℂ) : ∑ k, δK a k * q k = q (some a) := by
  simp [Fintype.sum_option, δK]

/-- The pointwise estimate of the kinetic difference. -/
theorem pt (i t : ℝ) (hi : i = 0 ∨ i = 1) (ht4 : t ≤ 1 / 4) (p q dp dq : ℂ)
    (N M : ℝ) (hM : 0 ≤ M) (hp : ‖p‖ ≤ N) (hq : ‖q‖ ≤ M)
    (hdp : ‖dp‖ ≤ 4 * t * (i * N)) (hdq : ‖dq‖ ≤ 4 * t * (i * M)) :
    ‖(p + dp) * (q + dq) - p * q‖ ≤ 12 * t * ((i * N) * (i * M)) := by
  have e : (p + dp) * (q + dq) - p * q = dp * (q + dq) + p * dq := by ring
  rw [e]
  rcases hi with rfl | rfl
  · simp only [zero_mul, mul_zero, norm_le_zero_iff] at hdp hdq ⊢
    simp [hdp, hdq]
  rw [one_mul] at hdp hdq ⊢
  rw [one_mul]
  have h1 : ‖q + dq‖ ≤ 2 * M := by
    refine (norm_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right ht4 hM
    linarith
  refine (norm_add_le _ _).trans ?_
  have h2 := nm hdp h1
  have h3 := nm hp hdq
  linarith

/-- The difference of the pulled back gradient from the gradient. -/
theorem pg_sub (h : IsPush U mol w e) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4) (Φ : H1State n) (j : Fin n)
    (a : Fin 3) (s : Spin n) (x : Pos n) (c : ℂ → ℂ) (hc : ∀ z, ‖c z‖ = ‖z‖) :
    ‖∑ k, (bK h t j a k x - δK a k) * c (qv Φ j s k x)‖ ≤ 4 * ‖t‖ * nqU U Φ j s x := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ k, ‖(bK h t j a k x - δK a k) * c (qv Φ j s k x)‖
      ≤ 2 * ‖t‖ * U.indicator (fun _ => (1 : ℝ)) (x j) * ‖qv Φ j s k x‖ := fun k =>
    nm (bK_sub h ht j a k x) (hc _).le
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← Finset.mul_sum, nqU]
  have h2 := sum_norm_le Φ j s x
  have h3 : 0 ≤ 2 * ‖t‖ * U.indicator (fun _ => (1 : ℝ)) (x j) :=
    mul_nonneg (by positivity) (ind_nonneg _ _)
  exact (mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq (by ring))

/-- The estimate of `A t - A 0`. -/
theorem formA_bound (h : IsPush U mol w e) (hU : MeasurableSet U) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4)
    (Φ Ψ : H1State n) : ‖formA h n t Φ.toForm Ψ.toForm - formA h n 0 Φ.toForm Ψ.toForm‖
      ≤ 18 * ‖t‖ * Real.sqrt (kinOn U Φ + avg (cnt U) Φ.ψ)
          * Real.sqrt (kinOn U Ψ + avg (cnt U) Ψ.ψ) := by
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 4 := by simp
  have hK0 : ∀ (j : Fin n) (a : Fin 3) (k : Option (Fin 3)) (x : Pos n),
      bK h 0 j a k x = δK a k := by
    intro j a k x
    have := bK_sub h h0 j a k x
    simpa [sub_eq_zero] using this
  have hint : ∀ (t' : ℂ) (s : Spin n) (j : Fin n) (a : Fin 3), Integrable
      (fun x => (∑ k, bK h t' j a k x * conj (qv Φ j s k x)) * pg h t' Ψ j a s x) volume := by
    intro t' s j a
    have e : (fun x => (∑ k, bK h t' j a k x * conj (qv Φ j s k x)) * pg h t' Ψ j a s x)
        = fun x => ∑ k, ∑ l, conj (qv Φ j s k x) * ((bK h t' j a k * bK h t' j a l) x
          * qv Ψ j s l x) := by
      funext x
      simp only [pg, Finset.sum_mul_sum, mul_apply]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      integrable_term j s k l _ Φ Ψ
  have key : ∀ (s : Spin n) (j : Fin n) (a : Fin 3),
      ‖(∫ x, (∑ k, bK h t j a k x * conj (qv Φ j s k x)) * pg h t Ψ j a s x)
        - ∫ x, (∑ k, bK h 0 j a k x * conj (qv Φ j s k x)) * pg h 0 Ψ j a s x‖
      ≤ 12 * ‖t‖ * ∫ x, nqU U Φ j s x * nqU U Ψ j s x := by
    intro s j a
    rw [← integral_sub (hint t s j a) (hint 0 s j a), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_nn hU Φ Ψ j s).const_mul _)
      (Eventually.of_forall fun x => ?_)
    have e0 : ∑ k, bK h 0 j a k x * conj (qv Φ j s k x) = conj (qv Φ j s (some a) x) := by
      simp only [hK0]; exact pg_zero_sum a fun k => conj (qv Φ j s k x)
    have e1 : pg h 0 Ψ j a s x = qv Ψ j s (some a) x := by
      simp only [pg, hK0]; exact pg_zero_sum a fun k => qv Ψ j s k x
    have e2 : ∑ k, bK h t j a k x * conj (qv Φ j s k x) = conj (qv Φ j s (some a) x)
        + ∑ k, (bK h t j a k x - δK a k) * conj (qv Φ j s k x) := by
      rw [← pg_zero_sum a fun k => conj (qv Φ j s k x), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e3 : pg h t Ψ j a s x = qv Ψ j s (some a) x
        + ∑ k, (bK h t j a k x - δK a k) * qv Ψ j s k x := by
      rw [pg, ← pg_zero_sum a fun k => qv Ψ j s k x, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e0, e1, e2, e3]
    refine pt _ _ ?_ ht _ _ _ _ _ _ (nq_nonneg Ψ j s x)
      ?_ (norm_qv_le Ψ j s _ x) ?_ ?_
    · by_cases hx : x j ∈ U
      · exact Or.inr (Set.indicator_of_mem hx _)
      · exact Or.inl (Set.indicator_of_notMem hx _)
    · rw [RCLike.norm_conj]; exact norm_qv_le Φ j s _ x
    · exact pg_sub h ht Φ j a s x conj fun z => RCLike.norm_conj z
    · exact pg_sub h ht Ψ j a s x id fun _ => rfl
  rw [formA_apply, formA_apply, ← mul_sub, norm_mul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, RCLike.norm_ofNat]
  simp only [← Finset.sum_sub_distrib]
  rw [h2]
  have h3 : ‖∑ s : Spin n, ∑ j : Fin n, ∑ a : Fin 3,
      ((∫ x, (∑ k, bK h t j a k x * conj (qv Φ j s k x)) * pg h t Ψ j a s x)
        - ∫ x, (∑ k, bK h 0 j a k x * conj (qv Φ j s k x)) * pg h 0 Ψ j a s x)‖
      ≤ ∑ s : Spin n, ∑ j : Fin n, 36 * ‖t‖ * ∫ x, nqU U Φ j s x * nqU U Ψ j s x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => key s j a).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  simp only [← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left (cs hU Φ Ψ) (show 0 ≤ 18 * ‖t‖ by positivity)
  linarith

/-- The estimate of `G t`. -/
theorem formG_bound (h : IsPush U mol w e) (hU : MeasurableSet U) {t : ℂ} (ht : ‖t‖ ≤ 1 / 4)
    (v u : H1State n) : ‖formG h n t v.toForm u.toForm‖
      ≤ 4 * Real.sqrt (kinOn U v + avg (cnt U) v.ψ)
          * Real.sqrt (kinOn U u + avg (cnt U) u.ψ) := by
  have key : ∀ (s : Spin n) (j : Fin n), ‖∫ x, conj (v.ψ s x) * ∑ l, bH h t j l x * qv u j s l x‖
      ≤ 4 * ∫ x, nqU U v j s x * nqU U u j s x := by
    intro s j
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_nn hU v u j s).const_mul _)
      (Eventually.of_forall fun x => ?_)
    have h1 : ‖∑ l, bH h t j l x * qv u j s l x‖ ≤ 4 * nqU U u j s x := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ =>
        nm (bH_le h ht j l x) le_rfl).trans ?_)
      rw [← Finset.mul_sum, nqU]
      exact (mul_le_mul_of_nonneg_left (sum_norm_le u j s x)
        (mul_nonneg (by norm_num) (ind_nonneg _ _))).trans (le_of_eq (by ring))
    have h2 : ‖conj (v.ψ s x)‖ ≤ nq v j s x := by
      rw [RCLike.norm_conj]; exact norm_qv_le v j s none x
    refine (nm h2 h1).trans (le_of_eq ?_)
    unfold nqU
    by_cases hx : x j ∈ U
    · rw [Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx]; ring
  rw [formG_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => key s j)).trans ?_
  simp only [← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cs hU v u) (by norm_num)

end Results.Wall.MovedKinAux
