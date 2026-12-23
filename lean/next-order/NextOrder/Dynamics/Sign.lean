module

public import NextOrder.Dynamics.ReturnMap
public import NextOrder.Dynamics.SquareRoot

/-!
# The sign exponent is well defined

`signExp W z` compares the continuous square roots of `det(A+iB)` along the two paths
`t ↦ dΦ^t(z)`, `0 ≤ t ≤ τ`, and `s ↦ 1 + s(M-1)`, `0 ≤ s ≤ 1`, from `1` to `M = dΦ^τ(z)`.  For a
closed orbit with `(M-1)² = 0` (`IsGood`; almost every closed orbit) the end values differ by the
factor `(-1)^μ`, after `k` periods by `(-1)^{kμ}`; `μ` is constant along the orbit; and it is
measurable.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- The path `t ↦ dΦ^t(z)`. -/
noncomputable def orbPath (W : Pos d → ℝ) (z : Phase d) (t : ℝ) : PMap d := fderiv ℝ (flow W t) z

/-- Its derivative `DX_H(Φ^t z) ∘ dΦ^t(z)`. -/
noncomputable def orbVel (W : Pos d → ℝ) (z : Phase d) (t : ℝ) : PMap d :=
  (fderiv ℝ (hamField W) (flow W t z)).comp (orbPath W z t)

theorem orbPath_zero (hW : IsPotential W) (z : Phase d) : orbPath W z 0 = 1 := by
  have h : flow W 0 = id := funext hW.isGlobalFlow.zero
  rw [orbPath, h, fderiv_id]; rfl

theorem orbPath_add (hW : IsPotential W) (z : Phase d) (s t : ℝ) :
    orbPath W z (s + t) = (orbPath W (flow W t z) s).comp (orbPath W z t) :=
  fderiv_flow_add hW.isGlobalFlow hW.contDiff_field_one s t z

theorem continuous_orbPath (hW : IsPotential W) :
    Continuous fun q : Phase d × ℝ => orbPath W q.1 q.2 :=
  (continuous_fderiv_flow hW.isGlobalFlow hW.contDiff_field_one).comp continuous_swap

theorem continuous_orbVel (hW : IsPotential W) :
    Continuous fun q : Phase d × ℝ => orbVel W q.1 q.2 := by
  have h1 : Continuous (fderiv ℝ (hamField W)) :=
    hW.contDiff_field_one.continuous_fderiv one_ne_zero
  exact (h1.comp (hW.isGlobalFlow.cont.comp continuous_swap)).clm_comp (continuous_orbPath hW)

theorem isRootPath_orbPath (hW : IsPotential W) (z : Phase d) :
    IsRootPath (orbPath W z) (orbVel W z) where
  hasDerivAt t := hasDerivAt_fderiv_flow hW.isGlobalFlow (by exact_mod_cast hW.contDiff_field 2) t z
  cont := (continuous_orbVel hW).comp (by fun_prop : Continuous fun t : ℝ => (z, t))
  ne t := gaussDet_ne_zero (isSympl_linFlow hW t z)

/-- The return map `M = dΦ^τ(z)`. -/
noncomputable def monodromy (W : Pos d → ℝ) (z : Phase d) : PMap d := orbPath W z (period W z)

theorem isSympl_monodromy (hW : IsPotential W) (z : Phase d) : IsSympl (monodromy W z) :=
  isSympl_linFlow hW _ z

/-- The closed orbits with `(M-1)² = 0`, `M = dΦ^τ(z)`. -/
structure IsGood (W : Pos d → ℝ) (z : Phase d) : Prop where
  /-- The orbit is closed. -/
  closed : z ∈ closedPts W
  /-- `(M-1)² = 0`. -/
  unip : IsUnip (monodromy W z)

/-- If `dΦ^τ(z)` is the flow of a form `Q` as in Lemma 4.2, then `(dΦ^τ(z) - 1)² = 0`. -/
theorem isUnip_of_isReturnForm {z m : Phase d} {c : ℝ} (h : IsReturnForm W z m c) :
    IsUnip (monodromy W z) := by
  intro v
  have h1 : ∀ v, monodromy W z v = v + quadField (dH W z) m c v := fun v => by
    rw [monodromy, orbPath, h.monodromy, quadFlow_eq h.commute, one_smul]; rfl
  rw [h1 v, add_sub_cancel_left, h1, quadField_quadField h.commute, add_zero]

theorem ae_isGood (hd : 0 < d) (hW : IsPotential W) :
    ∀ᵐ z ∂liouvilleOn W univ, z ∈ closedPts W → IsGood W z := by
  filter_upwards [ae_hasReturnTime hW] with z hz hzc
  obtain ⟨m, c, h⟩ := exists_isReturnForm hd hW hzc (hz hzc)
  exact ⟨hzc, isUnip_of_isReturnForm h⟩

/-- The end value of the square root along the orbit, over one period. -/
noncomputable def orbRoot (W : Pos d → ℝ) (z : Phase d) : ℂ :=
  pathRoot (orbPath W z) (orbVel W z) 0 (period W z)

/-- The end value of the square root along `s ↦ 1 + s(M-1)`, `0 ≤ s ≤ 1`. -/
noncomputable def lineRoot (M : PMap d) : ℂ := pathRoot (linePath M) (fun _ => M - 1) 0 1

theorem isSqrtEnd_orbit (hW : IsPotential W) (z : Phase d) {b : ℝ} (hb : 0 ≤ b) (w : ℂ) :
    IsSqrtEnd (fun t => gaussDet (fderiv ℝ (flow W t) z)) b w ↔
      w = pathRoot (orbPath W z) (orbVel W z) 0 b :=
  isSqrtEnd_iff (isRootPath_orbPath hW z) (orbPath_zero hW z) (fun _ => rfl) hb w

theorem isSqrtEnd_line (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) {b : ℝ} (hb : 0 ≤ b)
    (w : ℂ) : IsSqrtEnd (fun s => gaussDet (returnPath W z s)) b w ↔
      w = pathRoot (linePath (monodromy W z)) (fun _ => monodromy W z - 1) 0 b :=
  isSqrtEnd_iff (isRootPath_linePath (isSympl_monodromy hW z) hz.unip) (linePath_zero _)
    (fun _ => rfl) hb w

theorem signExp_eq (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) [Decidable
    (orbRoot W z = lineRoot (monodromy W z))] :
    signExp W z = if orbRoot W z = lineRoot (monodromy W z) then 0 else 1 := by
  have h : (∃ w : ℂ, IsSqrtEnd (fun t => gaussDet (fderiv ℝ (flow W t) z)) (period W z) w ∧
      IsSqrtEnd (fun s => gaussDet (returnPath W z s)) 1 w) ↔
        orbRoot W z = lineRoot (monodromy W z) := by
    simp only [isSqrtEnd_orbit hW z (period_spec hW hz.closed).1.le,
      isSqrtEnd_line hW hz zero_le_one, exists_eq_left]
    rfl
  unfold signExp
  simp only [h]

theorem orbRoot_sq (hW : IsPotential W) (z : Phase d) :
    orbRoot W z ^ 2 = gaussDet (monodromy W z) := by
  have := pathRoot_sq (isRootPath_orbPath hW z) 0 (period W z)
  rwa [orbPath_zero hW, gaussDet_one, mul_one] at this

theorem lineRoot_sq {M : PMap d} (hM : IsSympl M) (h : IsUnip M) :
    lineRoot M ^ 2 = gaussDet M := by
  have := pathRoot_sq (isRootPath_linePath hM h) 0 1
  rwa [linePath_zero, gaussDet_one, mul_one, linePath_one] at this

/-- **The two end values differ by the factor `(-1)^μ`.** -/
theorem orbRoot_eq (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) :
    orbRoot W z = (-1) ^ signExp W z * lineRoot (monodromy W z) := by
  classical
  have h : orbRoot W z = lineRoot (monodromy W z) ∨ orbRoot W z = -lineRoot (monodromy W z) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [orbRoot_sq hW, lineRoot_sq (isSympl_monodromy hW z) hz.unip]
  rw [signExp_eq hW hz]
  by_cases h1 : orbRoot W z = lineRoot (monodromy W z)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), h1]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    simpa using h.resolve_left h1

/-! ### Several periods -/

/-- A symplectic map is injective. -/
theorem _root_.NextOrder.IsSympl.injective {M : PMap d} (hM : IsSympl M) :
    Function.Injective M := fun u v h => by
  refine sub_eq_zero.1 (eq_zero_of_omega fun w => ?_)
  rw [← hM (u - v) w, map_sub, h, sub_self]
  simp [omega]

/-- A step of one period in the first argument. -/
theorem orbPath_step (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) (k : ℤ) :
    orbPath W z (((k + 1 : ℤ) : ℝ) * period W z) =
      (monodromy W z).comp (orbPath W z (k * period W z)) := by
  have e : ((k + 1 : ℤ) : ℝ) * period W z = period W z + k * period W z := by push_cast; ring
  rw [e, orbPath_add hW, flow_int_mul hW (period_spec hW hz.closed).2 k]
  rfl

/-- `dΦ^{kτ}(z) = 1 + k(M-1)`, `k ∈ ℤ`. -/
theorem orbPath_int_mul (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) (k : ℤ) :
    orbPath W z (k * period W z) = linePath (monodromy W z) k := by
  have hstep : ∀ k : ℤ, linePath (monodromy W z) ((k + 1 : ℤ) : ℝ) =
      (monodromy W z).comp (linePath (monodromy W z) k) := fun k => by
    rw [comp_linePath hz.unip]; congr 1; push_cast; ring
  induction k using Int.induction_on with
  | zero => simp [orbPath_zero hW, linePath_zero]
  | succ k ih => rw [orbPath_step hW hz, ih, hstep]
  | pred k ih =>
    have h1 := orbPath_step hW hz (-(k : ℤ) - 1)
    have h2 := hstep (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2] at h1
    refine ContinuousLinearMap.ext fun v => (isSympl_monodromy hW z).injective ?_
    exact (congrArg (fun L : PMap d => L v) h1).symm

/-- The two square roots over the rectangle `[0,τ] × [0,s]`. -/
theorem rectangle_root (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) (s : ℝ) :
    pathRoot (linePath (monodromy W z)) (fun _ => monodromy W z - 1) 0 s *
      pathRoot (fun t => (orbPath W z t).comp (linePath (monodromy W z) s))
        (fun t => (orbVel W z t).comp (linePath (monodromy W z) s)) 0 (period W z) =
    (-1) ^ signExp W z *
      pathRoot (linePath (monodromy W z)) (fun _ => monodromy W z - 1) 0 (1 + s) := by
  set M := monodromy W z with hMdef
  have hM := isSympl_monodromy hW z
  have hl := isRootPath_linePath hM hz.unip
  have ho := isRootPath_orbPath hW z
  have hne : ∀ s t, gaussDet ((orbPath W z t).comp (linePath M s)) ≠ 0 := fun s t => by
    refine gaussDet_ne_zero fun u v => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (isSympl_linFlow hW t z _ _).trans (isSympl_line hM hz.unip s u v)
  have hcomp : ∀ s, IsRootPath (fun t => (orbPath W z t).comp (linePath M s))
      (fun t => (orbVel W z t).comp (linePath M s)) := fun s =>
    { hasDerivAt := fun t =>
        ((ContinuousLinearMap.compL ℝ (Phase d) (Phase d) (Phase d)).flip
          (linePath M s)).hasFDerivAt.comp_hasDerivAt t (ho.hasDerivAt t)
      cont := ho.cont.clm_comp continuous_const
      ne := hne s }
  have hcl : Continuous fun s : ℝ => linePath M s := hl.continuous
  have hc1 : Continuous fun s => pathRoot (linePath M) (fun _ => M - 1) 0 s *
      pathRoot (fun t => (orbPath W z t).comp (linePath M s))
        (fun t => (orbVel W z t).comp (linePath M s)) 0 (period W z) := by
    refine (continuous_pathRoot hl 0).mul ?_
    refine continuous_pathRoot_param (γ := fun s t => (orbPath W z t).comp (linePath M s))
      (γ' := fun s t => (orbVel W z t).comp (linePath M s)) ?_ ?_ hne 0 (period W z)
    · exact (ho.continuous.comp continuous_snd).clm_comp (hcl.comp continuous_fst)
    · exact (ho.cont.comp continuous_snd).clm_comp (hcl.comp continuous_fst)
  have hc2 : Continuous fun s => (-1) ^ signExp W z *
      pathRoot (linePath M) (fun _ => M - 1) 0 (1 + s) :=
    continuous_const.mul ((continuous_pathRoot hl 0).comp (continuous_const.add continuous_id))
  have hsign : ((-1 : ℂ) ^ signExp W z) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  refine isPreconnected_univ.eq_of_sq_eq hc1.continuousOn hc2.continuousOn (fun s _ => ?_)
    (fun _ => mul_ne_zero (by simp) (pathRoot_ne_zero _ _ _ _)) (mem_univ (0 : ℝ)) ?_ (mem_univ s)
  · simp only [Pi.pow_apply]
    rw [mul_pow, mul_pow, hsign, one_mul]
    have e1 := pathRoot_sq (hcomp s) 0 (period W z)
    have e2 := pathRoot_sq hl 0 s
    have e3 := pathRoot_sq hl 0 (1 + s)
    rw [linePath_zero, gaussDet_one, mul_one] at e2 e3
    have e4 : (orbPath W z 0).comp (linePath M s) = linePath M s := by
      rw [orbPath_zero hW]; exact ContinuousLinearMap.id_comp _
    have e5 : (orbPath W z (period W z)).comp (linePath M s) = linePath M (1 + s) :=
      comp_linePath hz.unip s
    simp only [e4, e5] at e1
    rw [e2, e3, mul_comm, e1]
  · have e6 : ∀ N : PMap d, N.comp (linePath M 0) = N := fun N => by
      rw [linePath_zero]; exact ContinuousLinearMap.comp_id _
    simp only [e6, pathRoot_self, one_mul, add_zero]
    exact orbRoot_eq hW hz

/-- A step of one period in the square root along the orbit. -/
theorem pathRoot_step (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) (k : ℤ) :
    pathRoot (orbPath W z) (orbVel W z) 0 (k * period W z) *
      pathRoot (fun t => (orbPath W z t).comp (linePath (monodromy W z) k))
        (fun t => (orbVel W z t).comp (linePath (monodromy W z) k)) 0 (period W z) =
    pathRoot (orbPath W z) (orbVel W z) 0 (((k + 1 : ℤ) : ℝ) * period W z) := by
  have h := flow_int_mul hW (period_spec hW hz.closed).2 k
  have e1 : ∀ t, orbPath W z (t + k * period W z) =
      (orbPath W z t).comp (linePath (monodromy W z) k) := fun t => by
    rw [orbPath_add hW, h, orbPath_int_mul hW hz]
  have e2 : ∀ t, orbVel W z (t + k * period W z) =
      (orbVel W z t).comp (linePath (monodromy W z) k) := fun t => by
    rw [orbVel, e1, hW.isGlobalFlow.add, h]; rfl
  have e3 : pathRoot (orbPath W z) (orbVel W z) (k * period W z)
      (((k + 1 : ℤ) : ℝ) * period W z) =
      pathRoot (fun t => (orbPath W z t).comp (linePath (monodromy W z) k))
        (fun t => (orbVel W z t).comp (linePath (monodromy W z) k)) 0 (period W z) := by
    unfold pathRoot
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := period W z)
      (fun t => logDer (orbPath W z t) (orbVel W z t)) (k * period W z)
    simp only [e1, e2] at h1
    rw [h1, zero_add]
    congr 4
    push_cast; ring
  rw [← e3, pathRoot_mul (isRootPath_orbPath hW z)]

/-- **After `k ∈ ℤ` periods** the end values differ by the factor `(-1)^{kμ}`. -/
theorem pathRoot_int_mul (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) (k : ℤ) :
    pathRoot (orbPath W z) (orbVel W z) 0 (k * period W z) = (-1) ^ (k * (signExp W z : ℤ)) *
      pathRoot (linePath (monodromy W z)) (fun _ => monodromy W z - 1) 0 k := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  -- the step, in both directions
  have hstep : ∀ k : ℤ, pathRoot (orbPath W z) (orbVel W z) 0 (k * period W z) =
      (-1) ^ (k * (signExp W z : ℤ)) *
        pathRoot (linePath (monodromy W z)) (fun _ => monodromy W z - 1) 0 k ↔
      pathRoot (orbPath W z) (orbVel W z) 0 (((k + 1 : ℤ) : ℝ) * period W z) =
      (-1) ^ ((k + 1) * (signExp W z : ℤ)) *
        pathRoot (linePath (monodromy W z)) (fun _ => monodromy W z - 1) 0 ((k + 1 : ℤ) : ℝ) :=
    fun k => by
    have h1 := rectangle_root hW hz k
    have h2 := pathRoot_ne_zero (fun t => (orbPath W z t).comp (linePath (monodromy W z) k))
      (fun t => (orbVel W z t).comp (linePath (monodromy W z) k)) 0 (period W z)
    have e1 : (1 + k : ℝ) = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [e1] at h1
    rw [← pathRoot_step hW hz k, add_mul, one_mul, zpow_add₀ hne, zpow_natCast, mul_assoc, ← h1,
      ← mul_assoc]
    exact (mul_left_inj' h2).symm
  induction k using Int.induction_on with
  | zero => simp [pathRoot_self]
  | succ k ih => exact (hstep k).1 ih
  | pred k ih =>
    refine (hstep (-(k : ℤ) - 1)).2 ?_
    rwa [sub_add_cancel]

/-! ### The exponent is constant along orbits -/

/-- `dΦ^τ(Φ^s z) ∘ dΦ^s(z) = dΦ^s(z) ∘ dΦ^τ(z)`. -/
theorem monodromy_flow_comp (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) (s : ℝ) :
    (monodromy W (flow W s z)).comp (orbPath W z s) = (orbPath W z s).comp (monodromy W z) := by
  rw [monodromy, period_flow hW, ← orbPath_add hW, add_comm, orbPath_add hW,
    (period_spec hW hz).2]
  rfl

theorem isGood_flow (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) (s : ℝ) :
    IsGood W (flow W s z) := by
  refine ⟨(flow_mem_closedPts hW s z).2 hz.closed, fun v => ?_⟩
  -- `v = dΦ^s(z) u`
  obtain ⟨u, rfl⟩ : ∃ u, orbPath W z s u = v := by
    refine ⟨orbPath W (flow W s z) (-s) v, ?_⟩
    have h1 := orbPath_add hW (flow W s z) s (-s)
    rw [flow_neg_flow hW, add_neg_cancel, orbPath_zero hW] at h1
    exact (congrArg (fun L : PMap d => L v) h1).symm
  have h2 : ∀ u, monodromy W (flow W s z) (orbPath W z s u) =
      orbPath W z s (monodromy W z u) := fun u =>
    congrArg (fun L : PMap d => L u) (monodromy_flow_comp hW hz.closed s)
  rw [h2, ← map_sub, h2, hz.unip u]

/-- **`μ` is constant along the orbit.** -/
theorem signExp_flow_of_isGood (hW : IsPotential W) {z : Phase d} (hz : IsGood W z) (s : ℝ) :
    signExp W (flow W s z) = signExp W z := by
  classical
  have hF := continuous_flow_left hW z
  have hgood := isGood_flow hW hz
  have hc1 : Continuous fun s => orbRoot W (flow W s z) := by
    unfold orbRoot
    simp only [period_flow hW]
    refine continuous_pathRoot_param (γ := fun s t => orbPath W (flow W s z) t)
      (γ' := fun s t => orbVel W (flow W s z) t) ?_ ?_
      (fun s t => gaussDet_ne_zero (isSympl_linFlow hW t _)) 0 (period W z)
    · exact (continuous_orbPath hW).comp ((hF.comp continuous_fst).prodMk continuous_snd)
    · exact (continuous_orbVel hW).comp ((hF.comp continuous_fst).prodMk continuous_snd)
  have hcM : Continuous fun s => monodromy W (flow W s z) := by
    unfold monodromy
    simp only [period_flow hW]
    exact (continuous_orbPath hW).comp (hF.prodMk continuous_const)
  have hc2 : Continuous fun s => lineRoot (monodromy W (flow W s z)) := by
    unfold lineRoot
    refine continuous_pathRoot_param
      (γ := fun s t => linePath (monodromy W (flow W s z)) t)
      (γ' := fun s _ => monodromy W (flow W s z) - 1) ?_ ?_
      (fun s t => (isRootPath_linePath (isSympl_monodromy hW _) (hgood s).unip).ne t) 0 1
    · exact continuous_linePath.comp ((hcM.comp continuous_fst).prodMk continuous_snd)
    · exact (hcM.comp continuous_fst).sub continuous_const
  have hsign : ((-1 : ℂ) ^ signExp W z) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have key : orbRoot W (flow W s z) =
      (-1) ^ signExp W z * lineRoot (monodromy W (flow W s z)) := by
    have hc3 : Continuous fun s => (-1 : ℂ) ^ signExp W z *
        lineRoot (monodromy W (flow W s z)) := continuous_const.mul hc2
    refine isPreconnected_univ.eq_of_sq_eq hc1.continuousOn hc3.continuousOn (fun s _ => ?_)
      (fun _ => mul_ne_zero (by simp) (pathRoot_ne_zero _ _ _ _)) (mem_univ (0 : ℝ)) ?_
      (mem_univ s)
    · simp only [Pi.pow_apply]
      rw [mul_pow, hsign, one_mul, orbRoot_sq hW,
        lineRoot_sq (isSympl_monodromy hW _) (hgood s).unip]
    · simp only [hW.isGlobalFlow.zero]
      exact orbRoot_eq hW hz
  have h0 : lineRoot (monodromy W (flow W s z)) ≠ 0 := pathRoot_ne_zero _ _ _ _
  have h1 := signExp_eq hW hz
  rw [signExp_eq hW (hgood s), key]
  by_cases h2 : orbRoot W z = lineRoot (monodromy W z)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h1
    rw [h1]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h1
    rw [h1]
    have : ¬ ((-1 : ℂ) ^ 1 * lineRoot (monodromy W (flow W s z)) =
        lineRoot (monodromy W (flow W s z))) := fun h => h0 (by
      have : (2 : ℂ) * lineRoot (monodromy W (flow W s z)) = 0 := by linear_combination -h
      simpa using this)
    rw [ite_eq_right_of_eq_false _ _ (eq_false this)]

/-- **`μ` is locally constant** where the period is continuous: it is constant on connected sets of
good closed orbits on which the period is continuous. -/
theorem signExp_const_of_isGood (hW : IsPotential W) {S : Set (Phase d)} (hS : ∀ z ∈ S, IsGood W z)
    (hc : IsPreconnected S) (hp : ContinuousOn (period W) S) {z z' : Phase d} (hz : z ∈ S)
    (hz' : z' ∈ S) : signExp W z = signExp W z' := by
  classical
  have hp' : Continuous fun s : S => period W s := continuousOn_iff_continuous_domRestrict.1 hp
  have hsp : PreconnectedSpace S := Subtype.preconnectedSpace hc
  have h1 : Continuous fun s : S => orbRoot W s := by
    unfold orbRoot pathRoot
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (s : S) t => logDer (orbPath W s t) (orbVel W s t)) ?_ hp'
    have h2 : Continuous fun q : S × ℝ => ((q.1 : Phase d), q.2) := by fun_prop
    exact continuous_logDer ((continuous_orbPath hW).comp h2) ((continuous_orbVel hW).comp h2)
      fun q => gaussDet_ne_zero (isSympl_linFlow hW _ _)
  have hcM : Continuous fun s : S => monodromy W s :=
    (continuous_orbPath hW).comp (continuous_subtypeVal.prodMk hp')
  have h2 : Continuous fun s : S => lineRoot (monodromy W s) := by
    unfold lineRoot
    refine continuous_pathRoot_param (γ := fun (s : S) t => linePath (monodromy W s) t)
      (γ' := fun (s : S) _ => monodromy W s - 1) ?_ ?_
      (fun s t => (isRootPath_linePath (isSympl_monodromy hW _) (hS s s.2).unip).ne t) 0 1
    · exact continuous_linePath.comp ((hcM.comp continuous_fst).prodMk continuous_snd)
    · exact (hcM.comp continuous_fst).sub continuous_const
  have h0 : ∀ s : S, lineRoot (monodromy W s) ≠ 0 := fun s => pathRoot_ne_zero _ _ _ _
  have h3 : ∀ s : S, orbRoot W s / lineRoot (monodromy W s) = (-1) ^ signExp W (s : Phase d) :=
    fun s => by rw [orbRoot_eq hW (hS s s.2), mul_div_cancel_right₀ _ (h0 s)]
  have hq : Continuous fun s : S => orbRoot W s / lineRoot (monodromy W s) := h1.div h2 h0
  have h4 : ∀ s : S, orbRoot W s / lineRoot (monodromy W s) = (-1) ^ signExp W z := fun s => by
    have e : ∀ n : ℕ, ((-1 : ℂ) ^ n) ^ 2 = 1 := fun n => by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    refine isPreconnected_univ.eq_of_sq_eq (g := fun _ => (-1 : ℂ) ^ signExp W z)
      hq.continuousOn continuousOn_const (fun s _ => ?_) (fun _ => by simp)
      (mem_univ (⟨z, hz⟩ : S)) (h3 ⟨z, hz⟩) (mem_univ s)
    exact (congrArg (· ^ 2) (h3 s)).trans ((e _).trans (e _).symm)
  have h5 := h4 ⟨z', hz'⟩
  have h6 : (-1 : ℂ) ^ signExp W z' = (-1) ^ signExp W z :=
    (h3 ⟨z', hz'⟩).symm.trans h5
  have h7 : ∀ y, signExp W y = 0 ∨ signExp W y = 1 := fun y => by
    unfold signExp; split_ifs <;> simp
  rcases h7 z with a | a <;> rcases h7 z' with b | b <;> rw [a, b] at h6 ⊢ <;> norm_num at h6

/-! ### Measurability -/

theorem measurable_monodromy (hW : IsPotential W) :
    Measurable fun z : Phase d => orbPath W z ((closedPts W).indicator (period W) z) :=
  (continuous_orbPath hW).measurable.comp (measurable_id.prodMk (measurable_period hW))

theorem measurableSet_isGood (hW : IsPotential W) : MeasurableSet {z : Phase d | IsGood W z} := by
  have h1 : IsClosed {M : PMap d | IsUnip M} := by
    simp only [IsUnip, ofPred_forall]
    refine isClosed_iInter fun v => isClosed_eq ?_ ?_
    · exact continuous_id.clm_apply
        ((continuous_id.clm_apply continuous_const).sub continuous_const)
    · exact (continuous_id.clm_apply continuous_const).sub continuous_const
  have h2 : {z : Phase d | IsGood W z} = closedPts W ∩
      (fun z => orbPath W z ((closedPts W).indicator (period W) z)) ⁻¹' {M | IsUnip M} := by
    ext z
    constructor
    · intro h
      refine ⟨h.closed, ?_⟩
      simp only [mem_preimage, indicator_of_mem h.closed]
      exact h.unip
    · rintro ⟨h, h'⟩
      simp only [mem_preimage, indicator_of_mem h] at h'
      exact ⟨h, h'⟩
  rw [h2]
  exact (measurableSet_closedPts hW).inter (measurable_monodromy hW h1.measurableSet)

theorem measurable_logDer {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {γ γ' : X → PMap d} (hγ : Continuous γ) (hγ' : Continuous γ') :
    Measurable fun x => logDer (γ x) (γ' x) := by
  have h1 : Continuous fun M : PMap d => fderiv ℝ gaussDet M :=
    contDiff_gaussDet.continuous_fderiv (by simp)
  exact ((h1.comp hγ).clm_apply hγ').measurable.div
    (contDiff_gaussDet.continuous.comp hγ).measurable

theorem measurable_lineRoot : Measurable (lineRoot : PMap d → ℂ) := by
  have h1 : Measurable fun q : PMap d × ℝ => logDer (linePath q.1 q.2) (q.1 - 1) :=
    measurable_logDer continuous_linePath (continuous_fst.sub continuous_const)
  have h2 := h1.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc 0 1))
  unfold lineRoot pathRoot
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  exact Complex.measurable_exp.comp (h2.measurable.const_mul _)

/-- The sign exponent is a Borel function on the set of the good closed orbits. -/
theorem measurable_signExp (hW : IsPotential W) :
    Measurable ({z : Phase d | IsGood W z}.indicator (signExp W)) := by
  classical
  set τ := (closedPts W).indicator (period W) with hτ
  have hG := measurableSet_isGood hW
  have h1 : Continuous fun q : Phase d × ℝ =>
      ∫ t in (0 : ℝ)..q.2, logDer (orbPath W q.1 t) (orbVel W q.1 t) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : Phase d × ℝ) t => logDer (orbPath W q.1 t) (orbVel W q.1 t)) ?_
      continuous_snd
    have h2 : Continuous fun q : (Phase d × ℝ) × ℝ => (q.1.1, q.2) := by fun_prop
    exact continuous_logDer ((continuous_orbPath hW).comp h2) ((continuous_orbVel hW).comp h2)
      fun q => gaussDet_ne_zero (isSympl_linFlow hW _ _)
  have h3 : Measurable fun z => pathRoot (orbPath W z) (orbVel W z) 0 (τ z) := by
    unfold pathRoot
    exact Complex.measurable_exp.comp ((h1.measurable.comp
      (measurable_id.prodMk (measurable_period hW))).const_mul _)
  have h4 : Measurable fun z => lineRoot (orbPath W z (τ z)) :=
    measurable_lineRoot.comp (measurable_monodromy hW)
  have h5 : {z : Phase d | IsGood W z}.indicator (signExp W) =
      {z : Phase d | IsGood W z}.indicator fun z =>
        if pathRoot (orbPath W z) (orbVel W z) 0 (τ z) = lineRoot (orbPath W z (τ z))
          then 0 else 1 := by
    ext z
    by_cases h : IsGood W z
    · rw [indicator_of_mem (show z ∈ {z : Phase d | IsGood W z} from h),
        indicator_of_mem (show z ∈ {z : Phase d | IsGood W z} from h), signExp_eq hW h, hτ,
        indicator_of_mem h.closed]
      rfl
    · rw [indicator_of_notMem (show z ∉ {z : Phase d | IsGood W z} from h),
        indicator_of_notMem (show z ∉ {z : Phase d | IsGood W z} from h)]
  rw [h5]
  exact (Measurable.ite (measurableSet_eq_fun h3 h4) measurable_const measurable_const).indicator hG

/-- The sign exponent is measurable on `𝒵` up to a null set. -/
theorem aemeasurable_signExp_liouville (hd : 0 < d) (hW : IsPotential W) (g : Geom) :
    AEMeasurable (signExp W) ((liouville g W).restrict (closedPts W)) := by
  refine ⟨_, measurable_signExp hW, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_closedPts hW)]
  refine ae_liouville_of_ae hW g ?_
  filter_upwards [ae_isGood hd hW] with z hz hzc
  exact (indicator_of_mem (show z ∈ {z : Phase d | IsGood W z} from hz hzc) _).symm

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- The proposition `SignExponentWellDefined` of the statement file. -/
theorem signExponentWellDefined : SignExponentWellDefined := by
  intro d hd g ρ h
  have hW := isPotential_of_inClass h
  refine ae_liouville_of_ae hW g ?_
  filter_upwards [ae_isGood (by omega) hW] with z hz hzc
  have hg := hz hzc
  refine ⟨fun m c hm s => ?_, fun k hk => ?_, fun t => signExp_flow_of_isGood hW hg t⟩
  · rw [quadFlow_eq hm.commute, returnPath, hm.monodromy, quadFlow_eq hm.commute, one_smul,
      add_sub_cancel_left]
  · have hτ := (period_spec hW hzc).1
    refine ⟨_, _, isSqrtEnd_orbit hW z (by positivity), isSqrtEnd_line hW hg (by positivity), ?_⟩
    have := pathRoot_int_mul hW hg k
    rw [← Int.natCast_mul, zpow_natCast] at this
    simpa only [Int.cast_natCast] using this

/-- The proposition `OrbitMeasurable` of the statement file. -/
theorem orbitMeasurable : OrbitMeasurable := by
  intro d hd g ρ h
  have hW := isPotential_of_inClass h
  exact ⟨measurableSet_closedPts hW, fun z hz => period_spec hW hz, measurable_period hW,
    measurable_action hW, fun V hV => measurable_orbitMean hW hV,
    aemeasurable_signExp_liouville (by omega) hW g⟩

end NextOrder
