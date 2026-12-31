import D69N.Foundations.Mollify
import Results.Wall.Defs

/-! A diffeomorphism of `(ℝ³)^N` that moves the electrons one by one: change of variables, the
unitary pull back, and its weak derivatives. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos HasWeakPartial IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.PD

/-- A diffeomorphism of `ℝ³` with bounded Jacobian and bounded derivatives. -/
structure Step where
  g : E3 → E3
  m : E3 → E3
  g_smooth : ContDiff ℝ ∞ g
  m_smooth : ContDiff ℝ ∞ m
  gm : ∀ y, g (m y) = y
  mg : ∀ x, m (g x) = x
  J_smooth : ContDiff ℝ ∞ (jac g)
  J_lo : ∀ x, 1 / 2 ≤ jac g x
  J_hi : ∀ x, jac g x ≤ 2
  dJ_bdd : ∃ B : ℝ, ∀ x v, ‖v‖ ≤ 1 → |fderiv ℝ (jac g) x v| ≤ B
  dg_bdd : ∃ B : ℝ, ∀ x v, ‖v‖ ≤ 1 → ‖fderiv ℝ g x v‖ ≤ B

namespace Step

variable {N : ℕ} (S : Fin N → Step)

/-- The diffeomorphism of all electrons. -/
def G (z : Pos N) : Pos N := fun j => (S j).g (z j)

/-- Its inverse. -/
def M (y : Pos N) : Pos N := fun j => (S j).m (y j)

/-- The square root of its Jacobian. -/
def J (z : Pos N) : ℝ := ∏ j, jac (S j).g (z j)

/-- `M` is a right inverse of `G`. -/
theorem G_M (y : Pos N) : G S (M S y) = y := funext fun j => (S j).gm (y j)

/-- `M` is a left inverse of `G`. -/
theorem M_G (z : Pos N) : M S (G S z) = z := funext fun j => (S j).mg (z j)

/-- `G` is smooth. -/
theorem G_smooth : ContDiff ℝ ∞ (G S) :=
  contDiff_pi.2 fun j => (S j).g_smooth.comp (contDiff_apply ℝ (fun _ : Fin N => E3) j)

/-- `M` is smooth. -/
theorem M_smooth : ContDiff ℝ ∞ (M S) :=
  contDiff_pi.2 fun j => (S j).m_smooth.comp (contDiff_apply ℝ (fun _ : Fin N => E3) j)

/-- The Jacobian factor is smooth. -/
theorem smooth_J : ContDiff ℝ ∞ (J S) :=
  contDiff_prod fun j _ => (S j).J_smooth.comp (contDiff_apply ℝ (fun _ : Fin N => E3) j)

/-- The Jacobian factor is positive. -/
theorem J_pos (z : Pos N) : 0 < J S z :=
  Finset.prod_pos fun j _ => lt_of_lt_of_le (by norm_num) ((S j).J_lo _)

/-- The derivative of `G`. -/
def DG (z : Pos N) : Pos N →L[ℝ] Pos N :=
  ContinuousLinearMap.pi fun j =>
    (fderiv ℝ (S j).g (z j)).comp (ContinuousLinearMap.proj j)

/-- `DG` is the derivative of `G`. -/
theorem hasFDerivAt_G (z : Pos N) : HasFDerivAt (G S) (DG S z) z := by
  refine hasFDerivAt_pi.2 fun j => ?_
  exact (((S j).g_smooth.differentiable (by simp) (z j)).hasFDerivAt).comp z
    (hasFDerivAt_apply j z)

/-- The determinant of `DG` is a product. -/
theorem det_DG (z : Pos N) : (DG S z).det = ∏ j, (fderiv ℝ (S j).g (z j)).det := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_pi]
  rfl

/-- `|det DG| = J²`. -/
theorem abs_det_DG (z : Pos N) : |(DG S z).det| = J S z ^ 2 := by
  rw [det_DG, J, Finset.abs_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [jac, Real.sq_sqrt (abs_nonneg _)]

/-- Change of variables. -/
theorem integral_J (f : Pos N → ℝ) : ∫ z, J S z ^ 2 * f (G S z) = ∫ y, f y := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Pos N))
    MeasurableSet.univ (fun z _ => (hasFDerivAt_G S z).hasFDerivWithinAt)
    (f := G S) (Set.injOn_of_injective (Function.LeftInverse.injective (M_G S))) f
  rw [Set.image_univ, (Function.RightInverse.surjective (G_M S)).range_eq,
    Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [abs_det_DG, smul_eq_mul]

/-- Change of variables keeps integrability. -/
theorem integrable_J {f : Pos N → ℝ} (hf : Integrable f) :
    Integrable fun z => J S z ^ 2 * f (G S z) := by
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (Pos N))
    MeasurableSet.univ (fun z _ => (hasFDerivAt_G S z).hasFDerivWithinAt)
    (f := G S) (Set.injOn_of_injective (Function.LeftInverse.injective (M_G S))) f).1
  rw [Set.image_univ, (Function.RightInverse.surjective (G_M S)).range_eq,
    integrableOn_univ, integrableOn_univ] at h
  refine (h hf).congr (ae_of_all _ fun z => ?_)
  simp only [abs_det_DG, smul_eq_mul]

/-- Change of variables for vector valued functions. -/
theorem integral_J' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Pos N → E) :
    ∫ z, J S z ^ 2 • f (G S z) = ∫ y, f y := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Pos N))
    MeasurableSet.univ (fun z _ => (hasFDerivAt_G S z).hasFDerivWithinAt)
    (f := G S) (Set.injOn_of_injective (Function.LeftInverse.injective (M_G S))) f
  rw [Set.image_univ, (Function.RightInverse.surjective (G_M S)).range_eq,
    Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [abs_det_DG]

/-- `G` maps no set of positive measure into a null set. -/
theorem qmp : QuasiMeasurePreserving (G S) (volume : Measure (Pos N)) volume := by
  refine ⟨(G_smooth S).continuous.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (G_smooth S).continuous.measurable hs]
  have h := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume : Measure (Pos N)) (s := s) (f := M S)
    ((M_smooth S).differentiable (by simp)).differentiableOn h0
  refine measure_mono_null (fun z hz => ?_) h
  exact ⟨G S z, hz, M_G S z⟩

/-- The unitary pull back. -/
def T (h : Pos N → ℂ) (z : Pos N) : ℂ := (J S z : ℂ) * h (G S z)

/-- The pull back is measurable. -/
theorem T_meas {h : Pos N → ℂ} (hh : AEStronglyMeasurable h) : AEStronglyMeasurable (T S h) :=
  (Complex.continuous_ofReal.comp (smooth_J S).continuous).aestronglyMeasurable.mul
    (hh.comp_quasiMeasurePreserving (qmp S))

/-- The modulus of the pull back. -/
theorem norm_T_sq (h : Pos N → ℂ) (z : Pos N) : ‖T S h z‖ ^ 2 = J S z ^ 2 * ‖h (G S z)‖ ^ 2 := by
  rw [T, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The pull back preserves `∫ |h|²`. -/
theorem integral_norm_T (h : Pos N → ℂ) : ∫ z, ‖T S h z‖ ^ 2 = ∫ y, ‖h y‖ ^ 2 := by
  simp only [norm_T_sq]
  exact integral_J S fun y => ‖h y‖ ^ 2

/-- The pull back preserves `L²`. -/
theorem T_memLp {h : Pos N → ℂ} (hh : MemLp h 2 volume) : MemLp (T S h) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (T_meas S hh.aestronglyMeasurable)).2 ?_
  simp only [norm_T_sq]
  exact integrable_J S (f := fun y => ‖h y‖ ^ 2)
    ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh)

/-- The pull back preserves the `L²` norm. -/
theorem eLpNorm_T {h : Pos N → ℂ} (hh : MemLp h 2 volume) :
    eLpNorm (T S h) 2 volume = eLpNorm h 2 volume := by
  refine le_antisymm (D69N.eLpNorm_two_le_of_integral_sq_le (T_memLp S hh) hh ?_)
    (D69N.eLpNorm_two_le_of_integral_sq_le hh (T_memLp S hh) ?_)
  exacts [(integral_norm_T S h).le, (integral_norm_T S h).ge]

/-- The pull back is additive. -/
theorem T_sub (h k : Pos N → ℂ) : T S (h - k) = T S h - T S k := by
  funext z; simp [T, mul_sub]

/-! ### Weak derivatives -/

/-- `L²` convergence passes to integrals against an `L²` function. -/
theorem tendsto_int_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {h : ℕ → X → ℂ}
    {f φ : X → ℂ} (hh : ∀ k, MemLp (h k) 2 μ) (hf : MemLp f 2 μ) (hφ : MemLp φ 2 μ)
    (hl : Tendsto (fun k => eLpNorm (h k - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, h k x * φ x ∂μ) atTop (𝓝 (∫ x, f x * φ x ∂μ)) := by
  have h1 : Tendsto (fun k => (hh k).toLp (h k)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' h hh f hf).2 hl
  have e : ∀ (u : X → ℂ) (hu : MemLp u 2 μ),
      ∫ x, u x * φ x ∂μ = inner ℂ (hφ.star.toLp (star φ)) (hu.toLp u) := by
    intro u hu
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hφ.star.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Pi.star_apply, ← starRingEnd_apply, Complex.conj_conj]
  simp only [e _ (hh _), e f hf]
  exact tendsto_const_nhds.inner h1

/-- The logarithmic derivative of the Jacobian of one step. -/
def beta (s : Step) (a : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ (jac s.g) x (EuclideanSpace.single a 1) / jac s.g x

/-- The matrix of the derivative of one step. -/
def Dmat (s : Step) (a b : Fin 3) (x : E3) : ℝ := fderiv ℝ s.g x (EuclideanSpace.single a 1) b

/-- The derivative of the pull back is the pull back of this. -/
def Vf (j : Fin N) (a : Fin 3) (f : Pos N → ℂ) (fd : Fin 3 → Pos N → ℂ) (y : Pos N) : ℂ :=
  (beta (S j) a ((S j).m (y j)) : ℂ) * f y
    + ∑ b, (Dmat (S j) a b ((S j).m (y j)) : ℂ) * fd b y

/-- `beta` is measurable. -/
theorem measurable_beta (s : Step) (a : Fin 3) : Measurable (beta s a) :=
  (measurable_fderiv_apply_const ℝ (jac s.g) _).div s.J_smooth.continuous.measurable

/-- `Dmat` is measurable. -/
theorem measurable_Dmat (s : Step) (a b : Fin 3) : Measurable (Dmat s a b) := by
  have h1 : Continuous fun x => fderiv ℝ s.g x (EuclideanSpace.single a 1) :=
    (s.g_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((PiLp.continuous_apply 2 _ b).comp h1).measurable

/-- `beta` is bounded. -/
theorem beta_bdd (s : Step) (a : Fin 3) : ∃ B : ℝ, ∀ x, |beta s a x| ≤ B := by
  obtain ⟨B, hB⟩ := s.dJ_bdd
  refine ⟨2 * B, fun x => ?_⟩
  have h1 := hB x (EuclideanSpace.single a 1) (by simp)
  have h2 := s.J_lo x
  have h3 : 0 < jac s.g x := lt_of_lt_of_le (by norm_num) h2
  rw [beta, abs_div, abs_of_pos h3, div_le_iff₀ h3]
  have h4 : 0 ≤ B := (abs_nonneg _).trans h1
  nlinarith

/-- `Dmat` is bounded. -/
theorem Dmat_bdd (s : Step) (a b : Fin 3) : ∃ B : ℝ, ∀ x, |Dmat s a b x| ≤ B := by
  obtain ⟨B, hB⟩ := s.dg_bdd
  refine ⟨B, fun x => ?_⟩
  have h1 := PiLp.norm_apply_le (fderiv ℝ s.g x (EuclideanSpace.single a 1)) b
  exact h1.trans (hB x _ (by simp))

/-- A bounded real multiplier. -/
theorem memLp_mul_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : X → ℝ} {f : X → ℂ}
    (hf : MemLp f 2 μ) (hc : Measurable c) {B : ℝ} (hB : ∀ x, |c x| ≤ B) :
    MemLp (fun x => (c x : ℂ) * f x) 2 μ := by
  refine MemLp.of_le_mul (c := B) hf ((Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- `Vf` is in `L²`. -/
theorem Vf_memLp (j : Fin N) (a : Fin 3) {f : Pos N → ℂ} {fd : Fin 3 → Pos N → ℂ}
    (hf : MemLp f 2 volume) (hfd : ∀ b, MemLp (fd b) 2 volume) :
    MemLp (Vf S j a f fd) 2 volume := by
  have hm : Measurable fun y : Pos N => (S j).m (y j) :=
    (S j).m_smooth.continuous.measurable.comp (measurable_pi_apply j)
  obtain ⟨B, hB⟩ := beta_bdd (S j) a
  refine (memLp_mul_bdd hf ((measurable_beta (S j) a).comp hm) fun y => hB _).add ?_
  refine memLp_finsetSum _ fun b _ => ?_
  obtain ⟨B', hB'⟩ := Dmat_bdd (S j) a b
  exact memLp_mul_bdd (hfd b) ((measurable_Dmat (S j) a b).comp hm) fun y => hB' _

/-- `Vf` is additive. -/
theorem Vf_sub (j : Fin N) (a : Fin 3) (f f' : Pos N → ℂ) (fd fd' : Fin 3 → Pos N → ℂ) :
    Vf S j a (f - f') (fun b => fd b - fd' b) = Vf S j a f fd - Vf S j a f' fd' := by
  funext y
  simp only [Vf, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The `L²` distance of the derivatives of the pull backs goes to zero. -/
theorem tendsto_Vf (j : Fin N) (a : Fin 3) {f : ℕ → Pos N → ℂ} {fd : ℕ → Fin 3 → Pos N → ℂ}
    (hf : ∀ k, MemLp (f k) 2 volume) (hfd : ∀ k b, MemLp (fd k b) 2 volume)
    (h0 : Tendsto (fun k => eLpNorm (f k) 2 volume) atTop (𝓝 0))
    (h1 : ∀ b, Tendsto (fun k => eLpNorm (fd k b) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (Vf S j a (f k) (fd k)) 2 volume) atTop (𝓝 0) := by
  have hm : Measurable fun y : Pos N => (S j).m (y j) :=
    (S j).m_smooth.continuous.measurable.comp (measurable_pi_apply j)
  have key : ∀ (c : Pos N → ℝ), Measurable c → ∀ B : ℝ, (∀ y, |c y| ≤ B) →
      ∀ h : ℕ → Pos N → ℂ, (∀ k, MemLp (h k) 2 volume) →
      Tendsto (fun k => eLpNorm (h k) 2 volume) atTop (𝓝 0) →
      Tendsto (fun k => eLpNorm (fun y => (c y : ℂ) * h k y) 2 volume) atTop (𝓝 0) := by
    intro c hcm B hB h hfk hh
    have hle : ∀ k, eLpNorm (fun y => (c y : ℂ) * h k y) 2 volume
        ≤ ENNReal.ofReal B * eLpNorm (h k) 2 volume := by
      intro k
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun y => ?_) 2
      · exact (Complex.measurable_ofReal.comp hcm).aestronglyMeasurable.mul
          (hfk k).aestronglyMeasurable
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
    have h2 := ENNReal.Tendsto.const_mul hh (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hle
  have hsum : ∀ s : Finset (Fin 3), Tendsto (fun k => eLpNorm
      (fun y => ∑ b ∈ s, (Dmat (S j) a b ((S j).m (y j)) : ℂ) * fd k b y) 2 volume) atTop
      (𝓝 0) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons b s hb ih =>
      obtain ⟨B, hB⟩ := Dmat_bdd (S j) a b
      have h2 := key _ ((measurable_Dmat (S j) a b).comp hm) B (fun y => hB _)
        (fun k => fd k b) (fun k => hfd k b) (h1 b)
      have h3 := h2.add ih
      rw [add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => zero_le) fun k => ?_
      simp only [Finset.sum_cons]
      exact eLpNorm_add_le one_le_two
  obtain ⟨B, hB⟩ := beta_bdd (S j) a
  have h2 := key _ ((measurable_beta (S j) a).comp hm) B (fun y => hB _) f hf h0
  have h3 := h2.add (hsum Finset.univ)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun _ => zero_le) fun k => ?_
  exact eLpNorm_add_le one_le_two

/-- The classical derivative of the Jacobian. -/
theorem partial_J (j : Fin N) (a : Fin 3) (z : Pos N) :
    fderiv ℝ (J S) z (Pi.single j (EuclideanSpace.single a 1))
      = J S z * beta (S j) a (z j) := by
  classical
  have h : ∀ i : Fin N, HasFDerivAt (fun z : Pos N => jac (S i).g (z i))
      ((fderiv ℝ (jac (S i).g) (z i)).comp (ContinuousLinearMap.proj i)) z := by
    intro i
    have h1 : HasFDerivAt (fun z : Pos N => z i)
        (ContinuousLinearMap.proj i : Pos N →L[ℝ] E3) z := hasFDerivAt_apply i z
    exact HasFDerivAt.comp (f := fun z : Pos N => z i) z
      (((S i).J_smooth.differentiable (by simp) (z i)).hasFDerivAt) h1
  have h2 := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h i
  have e : J S = fun z => ∏ i, jac (S i).g (z i) := rfl
  rw [e, h2.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · have hp : 0 < jac (S j).g (z j) := lt_of_lt_of_le (by norm_num) ((S j).J_lo _)
    rw [Pi.single_eq_same, beta, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    field_simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero, mul_zero]
  · exact fun hn => absurd (Finset.mem_univ j) hn

/-- The classical chain rule. -/
theorem partial_T {f : Pos N → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin N) (a : Fin 3) :
    partialDeriv (T S f) j a = T S (Vf S j a f fun b => partialDeriv f j b) := by
  funext z
  set v : Pos N := Pi.single j (EuclideanSpace.single a 1) with hv
  have h1 : HasFDerivAt (fun z => (J S z : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (J S) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      ((smooth_J S).differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (fun z => f (G S z)) ((fderiv ℝ f (G S z)).comp (DG S z)) z :=
    (hf.differentiable (by simp) (G S z)).hasFDerivAt.comp z (hasFDerivAt_G S z)
  have h3 := h1.mul h2
  have e : T S f = (fun z => (J S z : ℂ)) * fun z => f (G S z) := rfl
  have hD : DG S z v = ∑ b : Fin 3, (Dmat (S j) a b (z j))
      • (Pi.single j (EuclideanSpace.single b (1 : ℝ)) : Pos N) := by
    funext i
    rw [Finset.sum_apply]
    change fderiv ℝ (S i).g (z i) (v i) = _
    by_cases hi : i = j
    · subst hi
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr
        (fderiv ℝ (S i).g (z i) (EuclideanSpace.single a 1))
      simpa [hv, Dmat] using this.symm
    · simp [hv, hi]
  have hM : (S j).m (G S z j) = z j := (S j).mg (z j)
  rw [partialDeriv, e, h3.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, ← hv]
  rw [hv, partial_J, ← hv, hD, map_sum]
  simp only [map_smul, Complex.real_smul, T, Vf, hM, partialDeriv]
  push_cast
  ring

/-- The weak derivative of the pull back. -/
theorem weak_T (j : Fin N) (a : Fin 3) {f : Pos N → ℂ} {fd : Fin 3 → Pos N → ℂ}
    (hf : MemLp f 2 volume) (hfd : ∀ b, MemLp (fd b) 2 volume)
    (hw : ∀ b, HasWeakPartial f (fd b) j b) :
    HasWeakPartial (T S f) (T S (Vf S j a f fd)) j a := by
  intro φ hφ
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  set fk : ℕ → Pos N → ℂ := fun k => D69N.mollify k f with hfk
  set dk : ℕ → Fin 3 → Pos N → ℂ := fun k b => D69N.mollify k (fd b) with hdk
  have hfkm : ∀ k, MemLp (fk k) 2 volume := fun k => D69N.mollify_memLp k hf
  have hdkm : ∀ k b, MemLp (dk k b) 2 volume := fun k b => D69N.mollify_memLp k (hfd b)
  have hsm : ∀ k, ContDiff ℝ ∞ (fk k) := fun k => D69N.mollify_contDiff k hloc
  have hcd : ∀ k, ContDiff ℝ 1 (T S (fk k)) := fun k => by
    have h1 : ContDiff ℝ ∞ (T S (fk k)) :=
      (Complex.ofRealCLM.contDiff.comp (smooth_J S)).mul ((hsm k).comp (G_smooth S))
    exact h1.of_le (by simp)
  have he : ∀ k, ∫ x, T S (fk k) x * partialDeriv φ j a x
      = -∫ x, T S (Vf S j a (fk k) (dk k)) x * φ x := by
    intro k
    have h := D69N.hasWeakPartial_of_contDiff (hcd k) j a φ hφ
    have e : (fun b => partialDeriv (fk k) j b) = dk k := by
      funext b
      exact D69N.partialDeriv_mollify_of_hasWeakPartial k hloc (hw b)
    rw [partial_T S (hsm k), e] at h
    exact h
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hdφ : MemLp (partialDeriv φ j a) 2 volume := by
    have hc : Continuous (partialDeriv φ j a) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (hφ.2.fderiv_apply ℝ _)
  have c0 : Tendsto (fun k => eLpNorm (fk k - f) 2 volume) atTop (𝓝 0) :=
    D69N.tendsto_eLpNorm_mollify_sub hf
  have c1 : ∀ b, Tendsto (fun k => eLpNorm (dk k b - fd b) 2 volume) atTop (𝓝 0) := fun b =>
    D69N.tendsto_eLpNorm_mollify_sub (hfd b)
  have l1 : Tendsto (fun k => ∫ x, T S (fk k) x * partialDeriv φ j a x) atTop
      (𝓝 (∫ x, T S f x * partialDeriv φ j a x)) := by
    refine tendsto_int_mul (fun k => T_memLp S (hfkm k)) (T_memLp S hf) hdφ ?_
    refine c0.congr fun k => ?_
    rw [← T_sub, eLpNorm_T S ((hfkm k).sub hf)]
  have l2 : Tendsto (fun k => ∫ x, T S (Vf S j a (fk k) (dk k)) x * φ x) atTop
      (𝓝 (∫ x, T S (Vf S j a f fd) x * φ x)) := by
    refine tendsto_int_mul (fun k => T_memLp S (Vf_memLp S j a (hfkm k) (hdkm k)))
      (T_memLp S (Vf_memLp S j a hf hfd)) hφ2 ?_
    have h := tendsto_Vf S j a (f := fun k => fk k - f) (fd := fun k b => dk k b - fd b)
      (fun k => (hfkm k).sub hf) (fun k b => (hdkm k b).sub (hfd b)) c0 c1
    refine h.congr fun k => ?_
    rw [← T_sub, eLpNorm_T S ((Vf_memLp S j a (hfkm k) (hdkm k)).sub
      (Vf_memLp S j a hf hfd)), Vf_sub]
  refine tendsto_nhds_unique l1 ?_
  simp only [he]
  exact l2.neg

end Step

end Results.Wall.PD
