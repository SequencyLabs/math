import Results.Wall.Moved.Pullback

/-! Package A33: the pullback and annihilation operators, the region, local operators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.MovedAux

variable {U V : Set E3} {m g : E3 → E3} {n : ℕ}

/-- Almost everywhere in `n + 1` electrons is almost everywhere in the first, then in the rest. -/
theorem ae_cons {p : Pos (n + 1) → Prop} (h : ∀ᵐ z, p z) :
    ∀ᵐ x : E3, ∀ᵐ y : Pos n, p (Fin.cons x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have h1 := hmp.quasiMeasurePreserving.ae h
  refine (Measure.ae_ae_of_ae_prod h1).mono fun x hx => hx.mono fun y hy => ?_
  have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm (x, y)
      = Fin.cons x y := Fin.insertNth_zero' x y
  rwa [e] at hy

/-- The function of a multiple. -/
theorem wf_smul (c : ℂ) (a : Sec n) (s : Spin n) : ∀ᵐ y, wf (c • a) s y = c * wf a s y := by
  unfold wf
  rw [Submodule.coe_smul, PiLp.smul_apply]
  filter_upwards [Lp.coeFn_smul c ((a : L2Spin n) s)] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]

/-- The field of the pulled back state. -/
theorem fld_moved (hm : IsMotion U m) (Ψ : Sec (n + 1)) (σ : Fin 2) :
    ∀ᵐ x, fld (moved m Ψ) x σ = ((jac m x : ℝ) : ℂ) • moved m (fld Ψ (m x) σ) := by
  have h1 : ∀ᵐ x : E3, ∀ s : Spin n, ∀ᵐ y : Pos n, wf (fld (moved m Ψ) x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf (moved m Ψ) (Fin.cons σ s) (Fin.cons x y) :=
    eventually_all.2 fun s => fld_ae (moved m Ψ) σ s
  have h2 : ∀ᵐ x : E3, ∀ s : Spin n, ∀ᵐ y : Pos n,
      wf (moved m Ψ) (Fin.cons σ s) (Fin.cons x y)
        = ((pj m (Fin.cons x y : Pos (n + 1)) : ℝ) : ℂ)
          * wf Ψ (Fin.cons σ s) (pm m (Fin.cons x y : Pos (n + 1))) :=
    eventually_all.2 fun s => ae_cons (p := fun z : Pos (n + 1) =>
      wf (moved m Ψ) (Fin.cons σ s) z
        = ((pj m z : ℝ) : ℂ) * wf Ψ (Fin.cons σ s) (pm m z)) (moved_ae hm Ψ (Fin.cons σ s))
  have h3 : ∀ᵐ x : E3, ∀ s : Spin n, ∀ᵐ y : Pos n, wf (fld Ψ (m x) σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf Ψ (Fin.cons σ s) (Fin.cons (m x) y) :=
    (qmp_m hm).ae (p := fun x : E3 => ∀ s : Spin n, ∀ᵐ y : Pos n, wf (fld Ψ x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf Ψ (Fin.cons σ s) (Fin.cons x y))
      (eventually_all.2 fun s => fld_ae Ψ σ s)
  filter_upwards [h1, h2, h3] with x a1 a2 a3
  refine Loc.sec_ext fun s => ?_
  have a4 : ∀ᵐ y : Pos n, wf (fld Ψ (m x) σ) s (pm m y)
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf Ψ (Fin.cons σ s) (Fin.cons (m x) (pm m y)) :=
    (qmp_pm hm).ae (p := fun y : Pos n => wf (fld Ψ (m x) σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf Ψ (Fin.cons σ s) (Fin.cons (m x) y)) (a3 s)
  have a5 := wf_smul ((jac m x : ℝ) : ℂ) (moved m (fld Ψ (m x) σ)) s
  filter_upwards [a1 s, a2 s, a4, a5, moved_ae hm (fld Ψ (m x) σ) s] with y b1 b2 b4 b5 b6
  have e1 : pj m (Fin.cons x y : Pos (n + 1)) = jac m x * pj m y := by
    rw [pj, Fin.prod_univ_succ]
    simp [pj]
  have e2 : pm m (Fin.cons x y : Pos (n + 1)) = Fin.cons (m x) (pm m y) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [pm]
  rw [b1, b2, b5, b6, b4, e1, e2, Complex.ofReal_mul]
  ring

/-- The integrand of `a(f) Ψ` is integrable. -/
theorem integrable_fld (f : Orbital) (Ψ : Sec (n + 1)) (σ : Fin 2) :
    Integrable (fun x => (starRingEnd ℂ ((f x) σ)) • fld Ψ x σ) volume :=
  Loc.integrable_conj_smul (memLp_component f σ) ((isFld_fld Ψ).memLp σ)

/-- The annihilation operator and the pullback. -/
theorem ann_moved' (hm : IsMotion U m) {f f' : Orbital}
    (hf : ∀ᵐ x, f x = ((jac m x : ℝ) : ℂ) • f' (m x)) (Ψ : Sec (n + 1)) :
    ann f (moved m Ψ) = moved m (ann f' Ψ) := by
  set L : Sec n →L[ℂ] Sec n := (movedL hm n).toContinuousLinearMap with hL
  have hLa : ∀ a, L a = moved m a := fun a => rfl
  rw [(isFld_fld (moved m Ψ)).ann_eq f, (isFld_fld Ψ).ann_eq f', ← hLa, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← L.integral_comp_comm (integrable_fld f' Ψ σ),
    ← integral_m hm (fun y => L ((starRingEnd ℂ ((f' y) σ)) • fld Ψ y σ))]
  refine integral_congr_ae ?_
  filter_upwards [hf, fld_moved hm Ψ σ] with x h1 h2
  rw [h2, h1, RCLike.real_smul_eq_coe_smul (K := ℂ) (jac m x ^ 2), map_smul, hLa,
    PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, smul_smul, smul_smul]
  congr 1
  change ((jac m x : ℝ) : ℂ) * _ * ((jac m x : ℝ) : ℂ) = (((jac m x ^ 2 : ℝ)) : ℂ) * _
  rw [Complex.ofReal_pow]
  ring

/-- Off the region the pullback does nothing. -/
theorem out_moved' (hU : MeasurableSet U) (hm : IsMotion U m) (a : Sec n) :
    out U n (moved m a) = out U n a := by
  set F : Pos n → ℂ := {x | ∀ i, x i ∉ U}.indicator fun _ => (1 : ℂ) with hF
  have hset : MeasurableSet {x : Pos n | ∀ i, x i ∉ U} := by
    have e : {x : Pos n | ∀ i, x i ∉ U} = ⋂ i, (fun x : Pos n => x i) ⁻¹' Uᶜ := by
      ext x; simp
    rw [e]
    exact MeasurableSet.iInter fun i => hU.compl.preimage (measurable_pi_apply i)
  have hmul : IsMul F (mulOp F : Sec n →L[ℂ] Sec n) := by
    refine (isMul_mulOp (measurable_const.indicator hset) (C := 1) (fun x => ?_)
      fun π x => ?_).1
    · exact (norm_indicator_le_norm_self (fun _ => (1 : ℂ)) x).trans_eq norm_one
    · have h : (x ∘ π ∈ {x : Pos n | ∀ i, x i ∉ U}) ↔ x ∈ {x : Pos n | ∀ i, x i ∉ U} :=
        ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
      by_cases hx : x ∈ {x : Pos n | ∀ i, x i ∉ U}
      · exact by
          rw [Set.indicator_of_mem (h.2 hx), Set.indicator_of_mem hx]
      · exact by
          rw [Set.indicator_of_notMem (mt h.1 hx), Set.indicator_of_notMem hx]
  have hj : ∀ᵐ x : Pos n, ∀ i, x i ∉ U → jac m (x i) = 1 :=
    eventually_all.2 fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure E3)) i).ae
        (ae_jac_off hU hm)
  refine Loc.sec_ext fun s => ?_
  have h1 : ∀ᵐ x, wf (mulOp F (moved m a) : Sec n) s x = F x * wf (moved m a) s x :=
    hmul (moved m a) s
  have h2 : ∀ᵐ x, wf (mulOp F a : Sec n) s x = F x * wf a s x := hmul a s
  change ∀ᵐ x, wf (mulOp F (moved m a) : Sec n) s x = wf (mulOp F a : Sec n) s x
  filter_upwards [h1, h2, moved_ae hm a s, hj] with x b1 b2 b3 b4
  rw [b1, b2]
  by_cases hx : x ∈ {x : Pos n | ∀ i, x i ∉ U}
  · have e1 : pm m x = x := funext fun i => hm.off _ (hx i)
    have e2 : pj m x = 1 := Finset.prod_eq_one fun i _ => b4 i (hx i)
    rw [b3, e1, e2, Complex.ofReal_one, one_mul]
  · rw [hF, Set.indicator_of_notMem hx, zero_mul, zero_mul]

/-- An orbital that vanishes on `U` is not changed by the pullback. -/
theorem orb_fixed (hU : MeasurableSet U) (hm : IsMotion U m) {f : Orbital} (hf : SuppIn Uᶜ f) :
    ∀ᵐ x, f x = ((jac m x : ℝ) : ℂ) • f (m x) := by
  have h1 : ∀ᵐ x, m x ∉ Uᶜ → f (m x) = 0 := (qmp_m hm).ae hf
  filter_upwards [hf, h1, ae_jac_off hU hm] with x a1 a2 a3
  by_cases hx : x ∈ U
  · rw [a1 (fun h => h hx), a2 (fun h => h (maps hm hx)), smul_zero]
  · rw [a3 hx, hm.off x hx, Complex.ofReal_one, one_smul]

/-- The pullback acts on the electrons in `U` only. -/
theorem local_movedL (hU : MeasurableSet U) (hm : IsMotion U m) :
    LocalIn U (fun k => (movedL hm k).toContinuousLinearMap) := by
  intro k f hf
  obtain ⟨g, hg, hgm, hmg⟩ := motion_inv hm
  have hann : ∀ a : Sec (k + 1), ann f (moved m a) = moved m (ann f a) := fun a =>
    ann_moved' hm (orb_fixed hU hm hf) a
  refine ⟨ContinuousLinearMap.ext hann, ContinuousLinearMap.ext fun a => ?_⟩
  change moved m (cre f a) = cre f (moved m a)
  refine ext_inner_right ℂ fun b => ?_
  have hb : moved m (moved g b) = b := moved_inv' hg hm hgm b
  have h1 : (inner ℂ (moved m (cre f a)) b : ℂ) = inner ℂ (cre f a) (moved g b) := by
    conv_lhs => rw [← hb]
    exact moved_inner hm _ _
  have h2 : ann f (moved g b) = moved g (ann f b) := ann_moved' hg (orb_fixed hU hg hf) b
  have h3 : (inner ℂ a (moved g (ann f b)) : ℂ) = inner ℂ (moved m a) (ann f b) := by
    rw [← moved_inner hm, moved_inv' hg hm hgm]
  rw [h1, cre, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    h2, h3]

/-- An operator on the electrons in a disjoint region commutes with the pullback. -/
theorem local_moved' (hU : MeasurableSet U) (hV : MeasurableSet V) (hd : Disjoint U V)
    (hm : IsMotion U m) {M : Op} (hM : LocalIn V M) (a : Sec n) :
    M n (moved m a) = moved m (M n a) := by
  have h := LocalIn.commute hV hU hd.symm hM (local_movedL hU hm) n
  exact congrArg (fun T : Sec n →L[ℂ] Sec n => T a) h.eq

end Results.Wall.MovedAux
