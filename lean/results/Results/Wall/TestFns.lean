import Results.Wall.Defs

/-! Package A56: test functions dual to `|x|⁻¹e_β` and orthogonal to polynomials
(PROOF-2, Section 13.2). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3)

noncomputable section

namespace Results.Wall

/-- A polynomial as a function on `E3`. -/
def polyFn : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] (E3 → ℂ) where
  toFun p x := MvPolynomial.eval (fun i => (x i : ℂ)) p
  map_add' p q := by funext x; simp
  map_smul' c p := by funext x; simp [MvPolynomial.smul_eval]

/-- Evaluation of a polynomial function. -/
theorem polyFn_apply (p : MvPolynomial (Fin 3) ℂ) (x : E3) :
    polyFn p x = MvPolynomial.eval (fun i => (x i : ℂ)) p := rfl

/-- Polynomial functions are continuous. -/
theorem continuous_polyFn (p : MvPolynomial (Fin 3) ℂ) : Continuous (polyFn p) := by
  have h : Continuous fun x : E3 => fun i => (x i : ℂ) := by fun_prop
  exact (MvPolynomial.continuous_eval p).comp h

/-- A polynomial which vanishes on the unit ball is zero. -/
theorem polyFn_eq_zero_of_eqOn {p : MvPolynomial (Fin 3) ℂ}
    (h : Set.EqOn (polyFn p) 0 (Metric.ball (0 : E3) 1)) : p = 0 := by
  refine MvPolynomial.funext_set (fun _ => Complex.ofReal '' Set.Ioo (-(1 / 2) : ℝ) (1 / 2))
    (fun _ => (Set.Ioo_infinite (α := ℝ) (by norm_num)).image Complex.ofReal_injective.injOn) ?_
  intro z hz
  have hz' : ∀ i, ∃ t ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2), (t : ℂ) = z i := fun i =>
    hz i (Set.mem_univ i)
  choose t ht htz using hz'
  have hx : (WithLp.toLp 2 t : E3) ∈ Metric.ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have h4 : ∀ i, t i ^ 2 ≤ 1 / 4 := fun i => by
      have := ht i
      nlinarith [this.1, this.2]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    linarith [h4 0, h4 1, h4 2]
  have h1 := h hx
  have h2 : (fun i => (((WithLp.toLp 2 t : E3) i : ℝ) : ℂ)) = z := funext htz
  rw [polyFn_apply, h2] at h1
  simpa using h1

/-- The restriction of a polynomial to a line through the origin is a polynomial. -/
theorem polyFn_line (p : MvPolynomial (Fin 3) ℂ) (x : E3) :
    ∃ q : Polynomial ℂ, ∀ t : ℝ, q.eval (t : ℂ) = polyFn p (t • x) := by
  refine ⟨MvPolynomial.aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X) p, fun t => ?_⟩
  rw [polyFn_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hp, PiLp.smul_apply,
      Complex.ofReal_mul, smul_eq_mul]
    ring

/-- Two complex polynomials which agree on a real interval are equal. -/
theorem poly_eq_of_Ioo {q r : Polynomial ℂ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, q.eval (t : ℂ) = r.eval (t : ℂ)) : q = r := by
  refine Polynomial.eq_of_infinite_eval_eq q r ?_
  refine ((Set.Ioo_infinite (α := ℝ) hab).image Complex.ofReal_injective.injOn).mono ?_
  rintro z ⟨t, ht, rfl⟩
  exact h t ht

/-- `|x|⁻¹P` is not a nonzero polynomial on the ball. -/
theorem polyFn_eq_zero_of_cou {p q : MvPolynomial (Fin 3) ℂ}
    (h : ∀ x ∈ Metric.ball (0 : E3) 1, polyFn p x + (‖x‖ : ℂ) * polyFn q x = 0) :
    q = 0 := by
  refine polyFn_eq_zero_of_eqOn fun x hx => ?_
  rw [mem_ball_zero_iff] at hx
  obtain ⟨P, hP⟩ := polyFn_line p x
  obtain ⟨Q, hQ⟩ := polyFn_line q x
  have hmem : ∀ t : ℝ, |t| ≤ 1 → t • x ∈ Metric.ball (0 : E3) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hx
  have key : ∀ t : ℝ, |t| ≤ 1 →
      P.eval (t : ℂ) + ((|t| : ℝ) : ℂ) * (‖x‖ : ℂ) * Q.eval (t : ℂ) = 0 := fun t ht => by
    have := h _ (hmem t ht)
    rw [← hP, ← hQ, norm_smul, Real.norm_eq_abs] at this
    simpa using this
  have h1 : P = -(Polynomial.C (‖x‖ : ℂ) * Polynomial.X * Q) := by
    refine poly_eq_of_Ioo (a := 0) (b := 1) one_pos fun t ht => ?_
    have := key t (by rw [abs_of_pos ht.1]; exact ht.2.le)
    rw [abs_of_pos ht.1] at this
    simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination this
  have h2 : Polynomial.C (2 * (‖x‖ : ℂ)) * Polynomial.X * Q = 0 := by
    refine poly_eq_of_Ioo (a := -1) (b := 0) (by norm_num) fun t ht => ?_
    have := key t (by rw [abs_of_neg ht.2]; linarith [ht.1])
    rw [abs_of_neg ht.2, h1] at this
    simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero] at this ⊢
    push_cast at this ⊢
    linear_combination -this
  by_cases hx0 : x = 0
  · subst hx0
    have := h 0 (by simp)
    have hp0 : P.eval 0 = 0 := by
      have := key 0 (by simp)
      simpa using this
    -- at the origin use a second point of the line
    have hq : polyFn q (0 : E3) = 0 := by
      set u : E3 := EuclideanSpace.single 0 (1 / 2) with hu
      have hun : ‖u‖ = 1 / 2 := by simp [hu]
      obtain ⟨P', hP'⟩ := polyFn_line p u
      obtain ⟨Q', hQ'⟩ := polyFn_line q u
      have key' : ∀ t : ℝ, |t| ≤ 1 →
          P'.eval (t : ℂ) + ((|t| : ℝ) : ℂ) * (1 / 2) * Q'.eval (t : ℂ) = 0 := fun t ht => by
        have hm : t • u ∈ Metric.ball (0 : E3) 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hun]
          linarith
        have := h _ hm
        rw [← hP', ← hQ', norm_smul, Real.norm_eq_abs, hun] at this
        simpa using this
      have h1' : P' = -(Polynomial.C (1 / 2 : ℂ) * Polynomial.X * Q') := by
        refine poly_eq_of_Ioo (a := 0) (b := 1) one_pos fun t ht => ?_
        have := key' t (by rw [abs_of_pos ht.1]; exact ht.2.le)
        rw [abs_of_pos ht.1] at this
        simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        linear_combination this
      have h2' : Polynomial.X * Q' = 0 := by
        refine poly_eq_of_Ioo (a := -1) (b := 0) (by norm_num) fun t ht => ?_
        have := key' t (by rw [abs_of_neg ht.2]; linarith [ht.1])
        rw [abs_of_neg ht.2, h1'] at this
        simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_zero] at this ⊢
        push_cast at this ⊢
        linear_combination -this
      have h3 : Q' = 0 := (mul_eq_zero.1 h2').resolve_left Polynomial.X_ne_zero
      have := hQ' 0
      rw [h3] at this
      simpa using this.symm
    simpa using hq
  · have hc : Polynomial.C (2 * (‖x‖ : ℂ)) ≠ 0 := by
      simp [hx0]
    have h3 : Q = 0 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hc Polynomial.X_ne_zero)
    have := hQ 1
    rw [h3, one_smul] at this
    simpa using this.symm

/-- Dual test functions: if the continuous functions `v j` on `U` are linearly independent,
then there are smooth `θ i` compactly supported in `U` with `⟨θ i, v j⟩ = δ_{ij}`. -/
theorem exists_dual_testFns {J : Type*} [Fintype J] [DecidableEq J] {U : Set E3} (hU : IsOpen U)
    (v : J → E3 → ℂ) (hv : ∀ j, ContinuousOn (v j) U)
    (hind : ∀ a : J → ℂ, (∀ᵐ x, x ∈ U → ∑ j, a j * v j x = 0) → a = 0) :
    ∃ θ : J → E3 → ℂ, (∀ i, ContDiff ℝ ∞ (θ i)) ∧ (∀ i, tsupport (θ i) ⊆ U) ∧
      ∀ i j, ∫ x, conj (θ i x) * v j x = if i = j then 1 else 0 := by
  let T : Set (E3 → ℂ) := {θ | ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U}
  have hint : ∀ θ ∈ T, ∀ j, Integrable fun x => conj (θ x) * v j x := by
    intro θ hθ j
    have hc : Continuous fun x => conj (θ x) :=
      Complex.continuous_conj.comp hθ.1.continuous
    have hsub : tsupport (fun x => conj (θ x) * v j x) ⊆ tsupport θ := by
      refine closure_mono fun x hx => ?_
      intro h0
      exact hx (by simp [h0])
    have hcont : Continuous fun x => conj (θ x) * v j x := by
      refine continuous_of_tsupport fun x hx => ?_
      have hxU : x ∈ U := hθ.2.2 (hsub hx)
      exact hc.continuousAt.mul ((hv j).continuousAt (hU.mem_nhds hxU))
    exact hcont.integrable_of_hasCompactSupport
      (hθ.2.1.of_isClosed_subset (isClosed_tsupport _) hsub)
  let M : Set (J → ℂ) := (fun θ j => ∫ x, conj (θ x) * v j x) '' T
  have hspan : Submodule.span ℂ M = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.2 hne) inferInstance
    set a : J → ℂ := fun j => f (Pi.single j 1) with ha
    have hfa : ∀ w : J → ℂ, f w = ∑ j, a j * w j := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp [ha, mul_comm]
    have ha0 : a = 0 := by
      refine hind a ?_
      refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
      · refine ContinuousOn.locallyIntegrableOn ?_ hU.measurableSet
        exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hv j)
      · intro g hg hgc hgs
        set θ : E3 → ℂ := fun x => (g x : ℂ) with hθ
        have hsupp : Function.support θ = Function.support g := by
          ext x; simp [hθ]
        have hts : tsupport θ = tsupport g := by rw [tsupport, tsupport, hsupp]
        have hθT : θ ∈ T :=
          ⟨Complex.ofRealCLM.contDiff.comp hg, hgc.comp_left Complex.ofReal_zero,
            hts ▸ hgs⟩
        have h1 : f (fun j => ∫ x, conj (θ x) * v j x) = 0 := by
          have : f (fun j => ∫ x, conj (θ x) * v j x) ∈ (Submodule.span ℂ M).map f :=
            Submodule.mem_map_of_mem (Submodule.subset_span ⟨θ, hθT, rfl⟩)
          rwa [hf, Submodule.mem_bot] at this
        rw [hfa] at h1
        simp_rw [← integral_const_mul] at h1
        rw [← integral_finsetSum _ fun j _ => (hint θ hθT j).const_mul _] at h1
        rw [← h1]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hθ, Complex.conj_ofReal, Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    refine hf0 (LinearMap.ext fun w => ?_)
    rw [hfa, ha0]
    simp
  -- the image of `T` is already a subspace
  let N : Submodule ℂ (J → ℂ) :=
    { carrier := M
      zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, by
        funext j; simp⟩
      add_mem' := by
        rintro _ _ ⟨θ, hθ, rfl⟩ ⟨η, hη, rfl⟩
        refine ⟨θ + η, ⟨hθ.1.add hη.1, hθ.2.1.add hη.2.1,
          (tsupport_add θ η).trans (Set.union_subset hθ.2.2 hη.2.2)⟩, ?_⟩
        funext j
        simp only [Pi.add_apply, map_add, add_mul]
        exact integral_add (hint θ hθ j) (hint η hη j)
      smul_mem' := by
        rintro c _ ⟨θ, hθ, rfl⟩
        have hsub : tsupport (fun x => conj c * θ x) ⊆ tsupport θ :=
          closure_mono (Function.support_mul_subset_right _ _)
        refine ⟨fun x => conj c * θ x, ⟨contDiff_const.mul hθ.1,
          hθ.2.1.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hθ.2.2⟩, ?_⟩
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, ← integral_const_mul, map_mul,
          Complex.conj_conj, mul_assoc] }
  have hN : N = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    exact le_rfl
  have hmem : ∀ i : J, (Pi.single i 1 : J → ℂ) ∈ M := fun i => by
    change (Pi.single i 1 : J → ℂ) ∈ N
    rw [hN]; trivial
  choose θ hθ hθv using hmem
  refine ⟨θ, fun i => (hθ i).1, fun i => (hθ i).2.2, fun i j => ?_⟩
  have := congrFun (hθv i) j
  simp only at this
  rw [this, Pi.single_apply]
  simp [eq_comm]

/-- An orthonormal basis, in `L²` of the unit ball, of a finite-dimensional space of
polynomials. -/
theorem exists_onb (V : Submodule ℂ (MvPolynomial (Fin 3) ℂ)) [FiniteDimensional ℂ V] :
    ∃ (K : ℕ) (q : Fin K → V),
      (∀ β β', ∫ x in Metric.ball (0 : E3) 1,
        conj (polyFn (q β).1 x) * polyFn (q β').1 x = if β = β' then 1 else 0) ∧
      ∀ p ∈ V, ∀ x, polyFn p x = ∑ β,
        (∫ y in Metric.ball (0 : E3) 1, conj (polyFn (q β).1 y) * polyFn p y)
          * polyFn (q β).1 x := by
  set μ : Measure E3 := volume.restrict (Metric.ball (0 : E3) 1) with hμ
  have hLp : ∀ p, MemLp (polyFn p) 2 μ := fun p => by
    have : IsFiniteMeasure μ := ⟨by
      rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
      (continuous_polyFn p).continuousOn
    refine MemLp.of_bound (continuous_polyFn p).aestronglyMeasurable C ?_
    exact ae_restrict_of_forall_mem measurableSet_ball
      fun x hx => hC x (Metric.ball_subset_closedBall hx)
  let L : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun p => (hLp p.1).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by simp)
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by simp) }
  have hL : ∀ p : V, L p =ᵐ[μ] polyFn p.1 := fun p => MemLp.coeFn_toLp (hLp p.1)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h0 : polyFn p.1 =ᵐ[μ] 0 := by
      refine (hL p).symm.trans ?_
      rw [hp]
      exact Lp.coeFn_zero _ _ _
    have := Measure.eqOn_open_of_ae_eq h0 Metric.isOpen_ball
      (continuous_polyFn p.1).continuousOn continuousOn_const
    exact Subtype.ext (polyFn_eq_zero_of_eqOn this)
  let E := LinearEquiv.ofInjective L hinj
  let b := stdOrthonormalBasis ℂ (LinearMap.range L)
  have hb : ∀ β, L (E.symm (b β)) = (b β : Lp ℂ 2 μ) := fun β => by
    have : (E (E.symm (b β)) : Lp ℂ 2 μ) = L (E.symm (b β)) := rfl
    rw [← this, E.apply_symm_apply]
  have hinner : ∀ p p' : V, inner ℂ (L p) (L p')
      = ∫ x, conj (polyFn p.1 x) * polyFn p'.1 x ∂μ := fun p p' => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hL p, hL p'] with x h h'
    rw [h, h', RCLike.inner_apply, mul_comm]
  refine ⟨_, fun β => E.symm (b β), fun β β' => ?_, fun p hp x => ?_⟩
  · rw [← hinner, hb, hb]
    have := orthonormal_iff_ite.1 b.orthonormal β β'
    simpa using this
  · set c : Fin _ → ℂ := fun β => ∫ y, conj (polyFn (E.symm (b β)).1 y) * polyFn p y ∂μ with hc
    have h1 : E ⟨p, hp⟩ = ∑ β, c β • b β := by
      conv_lhs => rw [← b.sum_repr' (E ⟨p, hp⟩)]
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      rw [Submodule.coe_inner, ← hb]
      exact hinner _ ⟨p, hp⟩
    have h2 : (⟨p, hp⟩ : V) = ∑ β, c β • E.symm (b β) := by
      have := congrArg E.symm h1
      simpa using this
    have h3 := congrArg (fun r : V => polyFn r.1 x) h2
    simpa [map_sum, Finset.sum_apply] using h3

/-- Lemma A56: an `L²(B(0,1))`-orthonormal basis `e` of the polynomials of degree `< d`, and test
functions `θ` dual to `|x|⁻¹e` and orthogonal to all these polynomials. -/
theorem exists_testFns (d : ℕ) : ∃ (K : ℕ) (e θ : Fin K → E3 → ℂ), (∀ β, IsPoly d (e β)) ∧
    (∀ β β', ∫ x in Metric.ball (0 : E3) 1, starRingEnd ℂ (e β x) * e β' x
      = if β = β' then 1 else 0) ∧
    (∀ F, IsPoly d F → ∀ x,
      F x = ∑ β, (∫ y in Metric.ball (0 : E3) 1, starRingEnd ℂ (e β y) * F y) * e β x) ∧
    (∀ β, ContDiff ℝ ∞ (θ β)) ∧ (∀ β, tsupport (θ β) ⊆ Metric.ball 0 1 \ {0}) ∧
    (∀ β β', ∫ x, starRingEnd ℂ (θ β x) * ((cou x : ℂ) * e β' x) = if β = β' then 1 else 0) ∧
    ∀ β F, IsPoly d F → ∫ x, starRingEnd ℂ (θ β x) * F x = 0 := by
  rcases d with _ | n
  · have h0 : ∀ F, ¬ IsPoly 0 F := fun F ⟨p, hp, _⟩ => Nat.not_lt_zero _ hp
    exact ⟨0, Fin.elim0, Fin.elim0, fun β => β.elim0, fun β => β.elim0,
      fun F hF => (h0 F hF).elim, fun β => β.elim0, fun β => β.elim0, fun β => β.elim0,
      fun β => β.elim0⟩
  set V := MvPolynomial.restrictTotalDegree (Fin 3) ℂ n with hV
  obtain ⟨K, q, horth, hexp⟩ := exists_onb V
  set e : Fin K → E3 → ℂ := fun β => polyFn (q β).1 with he
  have hpoly : ∀ β, IsPoly (n + 1) (e β) := fun β =>
    ⟨(q β).1, Nat.lt_succ_of_le ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 (q β).2),
      fun _ => rfl⟩
  have hexp' : ∀ F, IsPoly (n + 1) F → ∀ x,
      F x = ∑ β, (∫ y in Metric.ball (0 : E3) 1, starRingEnd ℂ (e β y) * F y) * e β x := by
    rintro F ⟨p, hp, hF⟩ x
    obtain rfl : F = polyFn p := funext hF
    exact hexp p ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (Nat.le_of_lt_succ hp)) x
  set U : Set E3 := Metric.ball 0 1 \ {0} with hU
  have hUo : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  set v : Fin K ⊕ Fin K → E3 → ℂ :=
    Sum.elim (fun β x => (cou x : ℂ) * e β x) e with hv
  have hvc : ∀ j, ContinuousOn (v j) U := by
    rintro (β | β)
    · have hcou : ContinuousOn (fun x : E3 => (cou x : ℂ)) U := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine continuousOn_const.div continuous_norm.continuousOn fun x hx => ?_
        exact norm_ne_zero_iff.2 hx.2
      exact hcou.mul (continuous_polyFn _).continuousOn
    · exact (continuous_polyFn _).continuousOn
  have hzero : ∀ a : Fin K → ℂ, ∑ β, a β • (q β).1 = 0 → a = 0 := by
    intro a ha
    funext β'
    have hfun : ∀ x, ∑ β, a β * e β x = 0 := fun x => by
      have := congrArg (fun r => polyFn r x) ha
      simpa [map_sum, Finset.sum_apply, he] using this
    have hint : ∀ β, Integrable (fun x => conj (e β' x) * (a β * e β x))
        (volume.restrict (Metric.ball (0 : E3) 1)) := fun β => by
      have hc : Continuous fun x => conj (e β' x) * (a β * e β x) :=
        (Complex.continuous_conj.comp (continuous_polyFn _)).mul
          (continuous_const.mul (continuous_polyFn _))
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E3) 1)).mono_set Metric.ball_subset_closedBall
    have h1 : ∫ x in Metric.ball (0 : E3) 1, ∑ β, conj (e β' x) * (a β * e β x) = 0 := by
      simp [← Finset.mul_sum, hfun]
    rw [integral_finsetSum _ fun β _ => hint β] at h1
    have h2 : ∀ β, ∫ x in Metric.ball (0 : E3) 1, conj (e β' x) * (a β * e β x)
        = if β' = β then a β else 0 := fun β => by
      simp_rw [mul_left_comm (conj (e β' _))]
      rw [integral_const_mul, horth]
      simp
    simpa [h2] using h1
  have hind : ∀ a : Fin K ⊕ Fin K → ℂ, (∀ᵐ x, x ∈ U → ∑ j, a j * v j x = 0) → a = 0 := by
    intro a ha
    set P : MvPolynomial (Fin 3) ℂ := ∑ β, a (.inl β) • (q β).1 with hP
    set R : MvPolynomial (Fin 3) ℂ := ∑ β, a (.inr β) • (q β).1 with hR
    have hsum : ∀ x, ∑ j, a j * v j x = (cou x : ℂ) * polyFn P x + polyFn R x := fun x => by
      simp [Fintype.sum_sum_type, hv, hP, hR, he, map_sum, Finset.sum_apply, Finset.mul_sum,
        mul_left_comm]
    have h1 : (fun x => polyFn P x + (‖x‖ : ℂ) * polyFn R x) =ᵐ[volume.restrict U] 0 := by
      rw [EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      filter_upwards [ha] with x hx hxU
      have h2 := hx hxU
      rw [hsum] at h2
      have h3 : (‖x‖ : ℂ) * (cou x : ℂ) = 1 := by
        rw [cou, ← Complex.ofReal_mul, mul_one_div_cancel (norm_ne_zero_iff.2 hxU.2),
          Complex.ofReal_one]
      have h4 : (‖x‖ : ℂ) * ((cou x : ℂ) * polyFn P x + polyFn R x) = 0 := by rw [h2, mul_zero]
      rw [mul_add, ← mul_assoc, h3, one_mul] at h4
      exact h4
    have hc : Continuous fun x => polyFn P x + (‖x‖ : ℂ) * polyFn R x :=
      (continuous_polyFn P).add
        ((Complex.continuous_ofReal.comp continuous_norm).mul (continuous_polyFn R))
    have h2 := Measure.eqOn_open_of_ae_eq h1 hUo hc.continuousOn continuousOn_const
    have h3 : ∀ x ∈ Metric.ball (0 : E3) 1, polyFn P x + (‖x‖ : ℂ) * polyFn R x = 0 := by
      have h4 : Set.EqOn (fun x => polyFn P x + (‖x‖ : ℂ) * polyFn R x) 0 (closure U) :=
        h2.closure hc continuous_const
      intro x hx
      refine h4 ?_
      have hd : Metric.ball (0 : E3) 1 ⊆ closure U :=
        (dense_compl_singleton (0 : E3)).open_subset_closure_inter Metric.isOpen_ball
      exact hd hx
    have hR0 : R = 0 := polyFn_eq_zero_of_cou h3
    have hP0 : P = 0 := by
      refine polyFn_eq_zero_of_eqOn fun x hx => ?_
      have := h3 x hx
      rw [hR0, map_zero] at this
      simpa using this
    funext j
    rcases j with β | β
    · exact congrFun (hzero (fun β => a (.inl β)) hP0) β
    · exact congrFun (hzero (fun β => a (.inr β)) hR0) β
  obtain ⟨θ, hθd, hθs, hθv⟩ := exists_dual_testFns hUo v hvc hind
  refine ⟨K, e, fun β => θ (.inl β), hpoly, horth, hexp', fun β => hθd _, fun β => hθs _,
    fun β β' => ?_, fun β F hF => ?_⟩
  · have := hθv (.inl β) (.inl β')
    simpa [hv] using this
  · have h0 : ∀ β', ∫ x, conj (θ (.inl β) x) * e β' x = 0 := fun β' => by
      have := hθv (.inl β) (.inr β')
      simpa [hv] using this
    have hint : ∀ β', Integrable fun x => conj (θ (.inl β) x) * e β' x := fun β' => by
      have hsub : tsupport (fun x => conj (θ (.inl β) x) * e β' x) ⊆ tsupport (θ (.inl β)) := by
        refine closure_mono fun x hx h => hx ?_
        simp [h]
      have hc : Continuous fun x => conj (θ (.inl β) x) * e β' x :=
        (Complex.continuous_conj.comp (hθd _).continuous).mul (continuous_polyFn _)
      refine hc.integrable_of_hasCompactSupport ?_
      refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset (isClosed_tsupport _) ?_
      exact hsub.trans ((hθs _).trans (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
    set c : Fin K → ℂ := fun β' =>
      ∫ y in Metric.ball (0 : E3) 1, starRingEnd ℂ (e β' y) * F y with hc
    have hFx : ∀ x, conj (θ (.inl β) x) * F x
        = ∑ β', c β' * (conj (θ (.inl β) x) * e β' x) := fun x => by
      rw [hexp' F hF x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β' _ => by rw [hc]; ring
    simp_rw [hFx]
    rw [integral_finsetSum _ fun β' _ => (hint β').const_mul _]
    simp [integral_const_mul, h0]

end Results.Wall
