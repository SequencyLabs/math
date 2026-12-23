module

public import NextOrder.Dynamics.Superposition

/-!
# A global flow of a `C^n` field is `C^n` in time and initial point

`contDiff_flow`: if `v` is `C^n` (`n` finite, `∞`, or `ω`) and `Φ` is a global flow of `v`, then
`(t,z) ↦ Φ^t(z)` is `C^n`.  No bounds on derivatives of `v` are assumed.  The proof applies the
implicit function theorem in `C([0,1],E)` at time `0`, with the time as a parameter, and then the
group law.  The second part contains the equation of the linearised flow.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

universe u

namespace NextOrder.Dyn

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

/-- the parameter interval -/
abbrev UI : Type := Icc (0 : ℝ) 1

/-- primitive -/
noncomputable def primLin : C(UI, E) →ₗ[ℝ] C(UI, E) where
  toFun β := ⟨fun s => ∫ r in (0 : ℝ)..s, β (projIcc 0 1 zero_le_one r), by
    have : Continuous fun s : ℝ => ∫ r in (0 : ℝ)..s, β (projIcc 0 1 zero_le_one r) :=
      intervalIntegral.continuous_primitive
        (fun a b => (β.continuous.comp continuous_projIcc).intervalIntegrable a b) 0
    exact this.comp continuous_subtypeVal⟩
  map_add' a b := by
    ext s
    simp only [ContinuousMap.coe_mk, add_apply]
    exact intervalIntegral.integral_add
      ((a.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      ((b.continuous.comp continuous_projIcc).intervalIntegrable _ _)
  map_smul' c b := by
    ext s
    simp only [ContinuousMap.coe_mk, smul_apply, RingHom.id_apply]
    exact intervalIntegral.integral_smul _ _

/-- The primitive as a bounded linear map. -/
noncomputable def prim : C(UI, E) →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous primLin 1 (by
    intro β
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun r => β (projIcc 0 1 zero_le_one r)) (C := ‖β‖) (fun r _ => β.norm_coe_le_norm _)
    refine this.trans ?_
    rw [mul_comm]
    gcongr
    rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2)

lemma prim_apply (β : C(UI, E)) (s : UI) :
    prim β s = ∫ r in (0 : ℝ)..s, β (projIcc 0 1 zero_le_one r) := rfl

/-- the equation for the curve `s ↦ Φ (T s) z` -/
noncomputable def curveEq (v : C(E, E)) (w : (ℝ × E) × C(UI, E)) : C(UI, E) :=
  w.2 - ContinuousMap.const UI w.1.2 - w.1.1 • prim (nem v w.2)

/-- The constant functions, as a bounded linear map. -/
noncomputable def constCLM : E →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous (E := E) (F := C(UI, E))
   { toFun := fun z => ContinuousMap.const UI z, map_add' := fun _ _ => rfl, map_smul' :=
       fun _ _ => rfl } 1
    (fun z => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
      rw [one_mul]; exact le_rfl)

lemma contDiffAt_nem_const [CompleteSpace E] {n : ℕ∞ω} (v : C(E, E)) (hv : ContDiff ℝ n v) (z : E) :
    ContDiffAt ℝ n (nem v : C(UI, E) → C(UI, E)) (ContinuousMap.const UI z) := by
  match n with
  | ω => exact (analyticAt_nem_const v z (hv.contDiffAt.analyticAt)).contDiffAt
  | (n : ℕ∞) =>
    refine ContDiff.contDiffAt ?_
    rw [contDiff_iff_forall_nat_le]
    intro m hm
    exact contDiff_nem_nat m v (hv.of_le (by exact_mod_cast hm))

variable [CompleteSpace E]

lemma contDiffAt_curveEq {n : ℕ∞ω} (v : C(E, E)) (hv : ContDiff ℝ n v) (T : ℝ) (z : E) :
    ContDiffAt ℝ n (curveEq v) ((T, z), ContinuousMap.const UI z) := by
  have h1 : ContDiffAt ℝ n (fun w : (ℝ × E) × C(UI, E) => nem v w.2)
      ((T, z), ContinuousMap.const UI z) :=
    ContDiffAt.comp (g := (nem v : C(UI, E) → C(UI, E))) _ (contDiffAt_nem_const v hv z)
        contDiffAt_snd
  have h0 : ContDiff ℝ n (prim : C(UI, E) →L[ℝ] C(UI, E)) := ContinuousLinearMap.contDiff _
  have h2 : ContDiffAt ℝ n (fun w : (ℝ × E) × C(UI, E) => w.1.1 • prim (nem v w.2))
      ((T, z), ContinuousMap.const UI z) :=
    (contDiff_fst.comp contDiff_fst).contDiffAt.smul
        (ContDiffAt.comp (g := (prim : C(UI, E) →L[ℝ] C(UI, E))) _ h0.contDiffAt h1)
  exact (contDiffAt_snd.sub ((constCLM (E := E)).contDiff.comp
    (contDiff_snd.comp contDiff_fst)).contDiffAt).sub h2

/-- At time `0` the partial derivative of `curveEq` in the curve is the identity. -/
lemma isInvertible_curveEq {n : ℕ∞ω} (hn : n ≠ 0) (v : C(E, E)) (hv : ContDiff ℝ n v) (z : E) :
    (fderiv ℝ (curveEq v) ((0, z), ContinuousMap.const UI z) ∘L
      .inr ℝ (ℝ × E) C(UI, E)).IsInvertible := by
  have h1 := ((contDiffAt_curveEq v hv 0 z).differentiableAt hn).hasFDerivAt
  have h2 : HasFDerivAt (fun α : C(UI, E) => curveEq v ((0, z), α))
      (fderiv ℝ (curveEq v) ((0, z), ContinuousMap.const UI z) ∘L .inr ℝ (ℝ × E) C(UI, E))
      (ContinuousMap.const UI z) := by
    refine HasFDerivAt.comp (g := curveEq v) (ContinuousMap.const UI z) h1 ?_
    exact hasFDerivAt_prodMk_right _ _
  have h3 : HasFDerivAt (fun α : C(UI, E) => curveEq v ((0, z), α))
      (ContinuousLinearMap.id ℝ C(UI, E)) (ContinuousMap.const UI z) := by
    have : (fun α : C(UI, E) => curveEq v ((0, z), α)) = fun α => α - ContinuousMap.const UI z := by
      funext α; simp [curveEq]
    rw [this]
    exact (hasFDerivAt_id _).sub_const _
  rw [h2.unique h3]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

/-- A global flow of `v`.  The abbreviation gives this folder its own name for the dot notation. -/
abbrev IsGlobalFlow (v : E → E) (Φ : ℝ → E → E) : Prop := NextOrder.IsGlobalFlow v Φ

/-- Smoothness at the time `0`, from the implicit function theorem. -/
theorem contDiffAt_flow_zero {n : ℕ∞ω} (hn : n ≠ 0) {v : E → E} {Φ : ℝ → E → E}
    (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ n v) (z : E) :
    ContDiffAt ℝ n (fun q : ℝ × E => Φ q.1 q.2) (0, z) := by
  let V : C(E, E) := ⟨v, hv.continuous⟩
  have cdf := contDiffAt_curveEq V hv 0 z
  have hinv := isInvertible_curveEq hn V hv z
  let c : ℝ × E → C(UI, E) := fun q => ⟨fun s => Φ (q.1 * s) q.2, by
    exact h.cont.comp (by fun_prop : Continuous fun s : UI => (q.1 * (s : ℝ), q.2))⟩
  have hc : Continuous c := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact h.cont.comp (by fun_prop : Continuous fun p : (ℝ × E) × UI => (p.1.1 * (p.2 : ℝ), p.1.2))
  have hc0 : c (0, z) = ContinuousMap.const UI z := by
    ext s; simp [c, h.zero]
  have hsol : ∀ q, curveEq V (q, c q) = 0 := by
    intro q
    ext s
    have h1 : ∀ r : ℝ, HasDerivAt (fun r => Φ (q.1 * r) q.2) (q.1 • v (Φ (q.1 * r) q.2)) r := by
      intro r
      have h2 : HasDerivAt (fun r : ℝ => q.1 * r) q.1 r := by
        simpa using (hasDerivAt_id r).const_mul q.1
      exact (h.hasDerivAt (q.1 * r) q.2).scomp r h2
    have hco : Continuous fun r : ℝ => v (Φ (q.1 * r) q.2) :=
      hv.continuous.comp (h.cont.comp (by fun_prop : Continuous fun r : ℝ => (q.1 * r, q.2)))
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (s : ℝ))
      (fun r _ => h1 r) ((hco.const_smul q.1).intervalIntegrable _ _)
    have h4 : prim (nem V (c q)) s = ∫ r in (0 : ℝ)..s, v (Φ (q.1 * r) q.2) := by
      rw [prim_apply]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le s.2.1] at hr
      have : ((projIcc 0 1 zero_le_one r : UI) : ℝ) = r := by
        rw [projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.2.2⟩]
      simp [nem, V, c, this]
    rw [intervalIntegral.integral_smul, ← h4] at h3
    simp only [curveEq, sub_apply, smul_apply, ContinuousMap.const_apply, h3, zero_apply]
    simp [c, h.zero]
  have h0 : curveEq V ((0, z), ContinuousMap.const UI z) = 0 := by rw [← hc0]; exact hsol _
  have ev := cdf.eventually_apply_eq_iff_implicitFunction hn hinv
  have ht : Filter.Tendsto (fun q : ℝ × E => (q, c q)) (𝓝 (0, z))
      (𝓝 ((0, z), ContinuousMap.const UI z)) := by
    rw [← hc0]
    exact (continuous_id.prodMk hc).tendsto _
  have ev2 : c =ᶠ[𝓝 (0, z)] cdf.implicitFunction hn hinv := by
    filter_upwards [ht.eventually ev] with q hq
    exact (hq.1 (by rw [hsol q, h0])).symm
  have hψ := (cdf.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq ev2
  have h1 := ((ContinuousMap.evalCLM ℝ (⟨1, by simp⟩ : UI) :
    C(UI, E) →L[ℝ] E).contDiff.contDiffAt (x := c (0, z))).comp (0, z) hψ
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp [c]

theorem contDiff_flow_aux {n : ℕ∞ω} (hn : n ≠ 0) (hn' : n ≠ (∞ : ℕ∞ω)) {v : E → E} {Φ : ℝ → E → E}
    (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun q : ℝ × E => Φ q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, z⟩
  let A : Set ℝ := {t | ContDiffAt ℝ n (fun q : ℝ × E => Φ q.1 q.2) (t, z)}
  -- transport of smoothness over short times
  have key : ∀ t : ℝ, ∀ᶠ p in 𝓝 t ×ˢ 𝓝 t, p.1 ∈ A → p.2 ∈ A := by
    intro t
    have h1 := (contDiffAt_flow_zero hn h hv (Φ t z)).eventually hn'
    have h2 : Filter.Tendsto (fun p : ℝ × ℝ => (p.2 - p.1, Φ p.1 z)) (𝓝 (t, t)) (𝓝 (0, Φ t z)) := by
      have : Continuous fun p : ℝ × ℝ => (p.2 - p.1, Φ p.1 z) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 - p.1).prodMk
          (h.cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, z)))
      simpa using this.tendsto (t, t)
    rw [← nhds_prod_eq]
    filter_upwards [h2.eventually h1] with p hp hp1
    have h3 : ContDiffAt ℝ n (fun q : ℝ × E => (q.1 - p.1, Φ p.1 q.2)) (p.2, z) := by
      refine (contDiffAt_fst.sub contDiffAt_const).prodMk ?_
      exact ContDiffAt.comp (g := fun q : ℝ × E => Φ q.1 q.2) (p.2, z) (show ContDiffAt ℝ n _
          (p.1, z) from hp1)
        (contDiffAt_const.prodMk contDiffAt_snd)
    have h4 := ContDiffAt.comp (g := fun q : ℝ × E => Φ q.1 q.2) (p.2, z) hp h3
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp]
    rw [← h.add]; congr 1; ring
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht =>
    ((key t).curry.self_of_nhds).mono fun s hs => hs ht
  have hclosed : IsClosed A := isClosed_iff_frequently.2 fun t ht => by
    obtain ⟨s, hs, h5⟩ := (ht.and_eventually (key t).curry).exists
    exact h5.self_of_nhds hs
  have hA : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨0, contDiffAt_flow_zero hn h hv z⟩
  exact (hA ▸ mem_univ t : t ∈ A)

/-- **Smooth dependence.**  A global flow of a `C^n` field is `C^n` in time and initial point, for
finite `n`, `n = ∞` and `n = ω`. -/
theorem contDiff_flow {n : ℕ∞ω} {v : E → E} {Φ : ℝ → E → E}
    (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun q : ℝ × E => Φ q.1 q.2) := by
  by_cases hn : n = 0
  · subst hn; exact contDiff_zero.2 h.cont
  by_cases hn' : n = (∞ : ℕ∞ω)
  · subst hn'
    rw [contDiff_infty]
    intro m
    rcases m with _ | m
    · exact contDiff_zero.2 h.cont
    · exact contDiff_flow_aux (by exact_mod_cast Nat.succ_ne_zero m)
        (by exact_mod_cast ENat.natCast_ne_top _)
        h (hv.of_le (by exact_mod_cast le_top))
  · exact contDiff_flow_aux hn hn' h hv

section linearised
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {Φ : ℝ → E → E}

/-- The total derivative of `(t,z) ↦ Φ^t(z)`. -/
theorem hasFDerivAt_flow (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ 1 v) (t : ℝ) (z : E) :
    HasFDerivAt (fun q : ℝ × E => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (v (Φ t z)) + (fderiv ℝ (Φ t) z).comp (.snd ℝ ℝ E))
          (t, z) := by
  have hF := ((contDiff_flow h hv).differentiable one_ne_zero (t, z)).hasFDerivAt
  have h1 : HasFDerivAt (fun s : ℝ => Φ s z) ((fderiv ℝ (fun q : ℝ × E => Φ q.1 q.2) (t, z)).comp
      (.inl ℝ ℝ E)) t :=
    HasFDerivAt.comp (g := fun q : ℝ × E => Φ q.1 q.2) t hF (hasFDerivAt_prodMk_left t z)
  have h2 : HasFDerivAt (Φ t) ((fderiv ℝ (fun q : ℝ × E => Φ q.1 q.2) (t, z)).comp (.inr ℝ ℝ E)) z
      :=
    HasFDerivAt.comp (g := fun q : ℝ × E => Φ q.1 q.2) z hF (hasFDerivAt_prodMk_right t z)
  convert hF using 1
  have h3 := h1.hasDerivAt.unique (h.hasDerivAt t z)
  refine ContinuousLinearMap.ext fun q => ?_
  have hq : q = q.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), q.2) := by ext <;> simp
  rw [h2.fderiv]
  conv_rhs => rw [hq, map_add, map_smul]
  simp at h3 ⊢; rw [h3]

/-- `DΦ^t(z) v(z) = v(Φ^t z)`. -/
theorem fderiv_flow_field (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ 1 v) (t : ℝ) (z : E) :
    fderiv ℝ (Φ t) z (v z) = v (Φ t z) := by
  -- `s ↦ Φ t (Φ s z) = Φ s (Φ t z)`
  have h0 : DifferentiableAt ℝ (Φ t) z :=
    ((contDiff_flow h hv).differentiable one_ne_zero).comp (g := fun q : ℝ × E => Φ q.1 q.2)
      (differentiable_const t |>.prodMk differentiable_id) z
  have h1 : HasDerivAt (fun s => Φ t (Φ s z)) (fderiv ℝ (Φ t) z (v z)) 0 := by
    have h2 := h.hasDerivAt 0 z
    rw [h.zero] at h2
    refine HasFDerivAt.comp_hasDerivAt (l := Φ t) (f := fun s => Φ s z) 0 ?_ h2
    rw [h.zero]; exact h0.hasFDerivAt
  have h3 := h.hasDerivAt 0 (Φ t z)
  rw [h.zero] at h3
  refine h1.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  simp only; rw [← h.add, ← h.add, add_comm]

/-- **The linearised flow**: `∂_t DΦ^t(z) = Dv(Φ^t z) ∘ DΦ^t(z)`. -/
theorem hasDerivAt_fderiv_flow (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ 2 v) (t : ℝ) (z : E) :
    HasDerivAt (fun t => fderiv ℝ (Φ t) z) ((fderiv ℝ v (Φ t z)).comp (fderiv ℝ (Φ t) z)) t := by
  set F : ℝ × E → E := fun q => Φ q.1 q.2 with hFdef
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hF : ContDiff ℝ 2 F := contDiff_flow h hv
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have e1 : ∀ s w, fderiv ℝ (Φ s) w = (fderiv ℝ F (s, w)).comp (.inr ℝ ℝ E) := fun s w =>
    (HasFDerivAt.comp (g := F) w (hF1 (s, w)).hasFDerivAt (hasFDerivAt_prodMk_right s w)).fderiv
  have e2 : ∀ s w, fderiv ℝ F (s, w) (1, 0) = v (Φ s w) := fun s w => by
    rw [(hasFDerivAt_flow h hv1 s w).fderiv]; simp
  have hsymm : IsSymmSndFDerivAt ℝ F (t, z) := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 : HasDerivAt (fun s => fderiv ℝ F (s, z)) (fderiv ℝ (fderiv ℝ F) (t, z) (1, 0)) t := by
    have := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ F) (f := fun s : ℝ => (s, z)) t
      (hD (t, z)).hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    simpa [Function.comp_def] using this
  have h2 := ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (.inr ℝ ℝ E)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun t => fderiv ℝ (Φ t) z)
      ((fderiv ℝ (fderiv ℝ F) (t, z) (1, 0)).comp (.inr ℝ ℝ E)) t := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
    · simp [e1]
    · simp
  refine h3.congr_deriv ?_
  ext a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hsymm.eq (1, 0) (0, a)]
  -- derivative of `w ↦ DF(t,w)(1,0) = v (Φ t w)` in the direction `a`
  have h4 : HasFDerivAt (fun w => fderiv ℝ F (t, w) (1, 0))
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp ((fderiv ℝ (fderiv ℝ F) (t, z)).comp
          (.inr ℝ ℝ E))) z := by
    have h5 := HasFDerivAt.comp (g := fderiv ℝ F) z (hD (t, z)).hasFDerivAt
        (hasFDerivAt_prodMk_right t z)
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp z h5
  have h6 : HasFDerivAt (fun w => fderiv ℝ F (t, w) (1, 0)) ((fderiv ℝ v (Φ t z)).comp
      (fderiv ℝ (Φ t) z)) z := by
    simp only [e2]
    have h7 : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) z) z := by
      rw [e1]; exact HasFDerivAt.comp (g := F) z (hF1 (t, z)).hasFDerivAt (hasFDerivAt_prodMk_right
          t z)
    exact HasFDerivAt.comp (g := v) z ((hv.differentiable (by norm_num)) _).hasFDerivAt h7
  have h8 := congrArg (fun L : E →L[ℝ] E => L a) (h4.unique h6)
  simpa using h8

theorem differentiableAt_flow (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ 1 v) (t : ℝ) (z : E) :
    DifferentiableAt ℝ (Φ t) z :=
  ((contDiff_flow h hv).differentiable one_ne_zero).comp (g := fun q : ℝ × E => Φ q.1 q.2)
    ((differentiable_const t).prodMk differentiable_id) z

/-- `DΦ^{s+t}(z) = DΦ^s(Φ^t z) ∘ DΦ^t(z)`. -/
theorem fderiv_flow_add (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ 1 v) (s t : ℝ) (z : E) :
    fderiv ℝ (Φ (s + t)) z = (fderiv ℝ (Φ s) (Φ t z)).comp (fderiv ℝ (Φ t) z) := by
  have h1 : Φ (s + t) = Φ s ∘ Φ t := funext fun w => h.add s t w
  rw [h1]
  exact fderiv_comp z (differentiableAt_flow h hv s _) (differentiableAt_flow h hv t z)

/-- `DΦ^t(z)` is jointly continuous. -/
theorem continuous_fderiv_flow (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ 1 v) :
    Continuous fun q : ℝ × E => fderiv ℝ (Φ q.1) q.2 := by
  have h1 := (contDiff_flow h hv).continuous_fderiv one_ne_zero
  have h2 : (fun q : ℝ × E => fderiv ℝ (Φ q.1) q.2) = fun q =>
      (fderiv ℝ (fun q : ℝ × E => Φ q.1 q.2) q).comp (.inr ℝ ℝ E) := by
    funext q
    have hF := ((contDiff_flow h hv).differentiable one_ne_zero (q.1, q.2)).hasFDerivAt
    exact (HasFDerivAt.comp (g := fun q : ℝ × E => Φ q.1 q.2) q.2 hF
      (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  rw [h2]
  exact h1.clm_comp continuous_const

end linearised

end NextOrder.Dyn
