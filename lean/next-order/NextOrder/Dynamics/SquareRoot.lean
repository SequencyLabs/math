module

public import NextOrder.Dynamics.Symplectic

/-!
# Continuous square roots of `det(A+iB)` along paths of symplectic maps

For a `C^1` path `γ` of linear maps with `D(γ(t)) = det(A+iB) ≠ 0`, the function
`t ↦ exp(½ ∫_0^t (D∘γ)'/(D∘γ))` is, up to a constant factor, the continuous square root of `D∘γ`
(`pathRoot`).  It is the only one with the given initial value.  This makes the end values in the
definition of `signExp` explicit, and their dependence on parameters continuous.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ}

/-- The algebra of linear maps of `ℝ^{2d}`. -/
abbrev PMap (d : ℕ) := Phase d →L[ℝ] Phase d

theorem contDiff_gaussDet : ContDiff ℝ ∞ (gaussDet : PMap d → ℂ) := by
  unfold gaussDet
  simp only [Matrix.det_apply, Matrix.of_apply]
  have h : ∀ (v : Phase d) (i : Fin d), ContDiff ℝ ∞ fun M : PMap d => ((M v).1 i : ℂ) := by
    intro v i
    have h1 : ContDiff ℝ ∞ fun M : PMap d => (M v).1 :=
      contDiff_fst.comp (contDiff_id.clm_apply contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h1)
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  exact (h _ _).add (contDiff_const.mul (h _ _))

theorem gaussDet_one : gaussDet (1 : PMap d) = 1 := by
  have h : (Matrix.of fun i j : Fin d =>
      ((((1 : PMap d) (EuclideanSpace.single j 1, 0)).1 i : ℝ) : ℂ) +
        Complex.I * ((((1 : PMap d) (0, EuclideanSpace.single j 1)).1 i : ℝ) : ℂ)) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [gaussDet, h, Matrix.det_one]

/-- The logarithmic derivative of `D = det(A+iB)` at `M` in the direction `N`. -/
noncomputable def logDer (M N : PMap d) : ℂ := fderiv ℝ gaussDet M N / gaussDet M

theorem continuous_logDer {X : Type*} [TopologicalSpace X] {γ γ' : X → PMap d}
    (hγ : Continuous γ) (hγ' : Continuous γ') (hne : ∀ x, gaussDet (γ x) ≠ 0) :
    Continuous fun x => logDer (γ x) (γ' x) := by
  have h1 : Continuous fun M : PMap d => fderiv ℝ gaussDet M :=
    contDiff_gaussDet.continuous_fderiv (by simp)
  exact ((h1.comp hγ).clm_apply hγ').div (contDiff_gaussDet.continuous.comp hγ) hne

/-- The factor `exp(½ ∫_a^b (D∘γ)'/(D∘γ))` by which the continuous square root of `D∘γ` changes. -/
noncomputable def pathRoot (γ γ' : ℝ → PMap d) (a b : ℝ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * ∫ t in a..b, logDer (γ t) (γ' t))

theorem pathRoot_self (γ γ' : ℝ → PMap d) (a : ℝ) : pathRoot γ γ' a a = 1 := by
  simp [pathRoot]

theorem pathRoot_ne_zero (γ γ' : ℝ → PMap d) (a b : ℝ) : pathRoot γ γ' a b ≠ 0 :=
  Complex.exp_ne_zero _

section path
variable {γ γ' : ℝ → PMap d}

/-- A `C^1` path on which `D = det(A+iB)` has no zeros. -/
structure IsRootPath (γ γ' : ℝ → PMap d) : Prop where
  /-- `γ'` is the derivative of `γ`. -/
  hasDerivAt : ∀ t, HasDerivAt γ (γ' t) t
  /-- `γ'` is continuous. -/
  cont : Continuous γ'
  /-- `D(γ(t)) ≠ 0`. -/
  ne : ∀ t, gaussDet (γ t) ≠ 0

theorem IsRootPath.continuous (h : IsRootPath γ γ') : Continuous γ :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt t).continuousAt

theorem IsRootPath.continuous_logDer (h : IsRootPath γ γ') :
    Continuous fun t => logDer (γ t) (γ' t) :=
  NextOrder.Dyn.continuous_logDer h.continuous h.cont h.ne

theorem pathRoot_mul (h : IsRootPath γ γ') (a b c : ℝ) :
    pathRoot γ γ' a b * pathRoot γ γ' b c = pathRoot γ γ' a c := by
  rw [pathRoot, pathRoot, pathRoot, ← Complex.exp_add, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals]
  · exact h.continuous_logDer.intervalIntegrable _ _
  · exact h.continuous_logDer.intervalIntegrable _ _

theorem hasDerivAt_pathRoot (h : IsRootPath γ γ') (a t : ℝ) :
    HasDerivAt (pathRoot γ γ' a) (pathRoot γ γ' a t * (1 / 2 * logDer (γ t) (γ' t))) t :=
  ((h.continuous_logDer.integral_hasStrictDerivAt a t).hasDerivAt.const_mul (1 / 2 : ℂ)).cexp

theorem continuous_pathRoot (h : IsRootPath γ γ') (a : ℝ) : Continuous (pathRoot γ γ' a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_pathRoot h a t).continuousAt

/-- `pathRoot² = D(γ(b))/D(γ(a))`. -/
theorem pathRoot_sq (h : IsRootPath γ γ') (a b : ℝ) :
    pathRoot γ γ' a b ^ 2 * gaussDet (γ a) = gaussDet (γ b) := by
  have h1 : ∀ t, HasDerivAt (fun t => gaussDet (γ t)) (fderiv ℝ gaussDet (γ t) (γ' t)) t :=
    fun t => ((contDiff_gaussDet.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      (h.hasDerivAt t)
  have h2 : ∀ t, HasDerivAt (fun t => pathRoot γ γ' a t ^ 2 / gaussDet (γ t)) 0 t := fun t => by
    refine (((hasDerivAt_pathRoot h a t).pow 2).fun_div (h1 t) (h.ne t)).congr_deriv ?_
    have := h.ne t
    simp only [logDer, Pi.pow_apply]
    field_simp
    ring
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
    (fun t => (h2 t).deriv) b a
  simp only [pathRoot_self] at h3
  have ha := h.ne a
  have hb := h.ne b
  field_simp at h3
  linear_combination h3

/-- The end value of the continuous square root in the definition of `signExp`, explicitly.  In
particular it exists and is unique. -/
theorem isSqrtEnd_iff (h : IsRootPath γ γ') (h0 : γ 0 = 1) {D : ℝ → ℂ}
    (hD : ∀ t, D t = gaussDet (γ t)) {b : ℝ} (hb : 0 ≤ b) (w : ℂ) :
    IsSqrtEnd D b w ↔ w = pathRoot γ γ' 0 b := by
  have hsq : ∀ t, pathRoot γ γ' 0 t ^ 2 = D t := fun t => by
    have := pathRoot_sq h 0 t
    rwa [h0, gaussDet_one, mul_one, ← hD] at this
  constructor
  · rintro ⟨r, hr, hr0, hr2, rfl⟩
    have h1 := isPreconnected_Icc.eq_of_sq_eq hr
      (continuous_pathRoot h 0).continuousOn (fun t ht => by
        simp only [Pi.pow_apply]
        rw [hr2 t ht, hsq]) (fun _ => pathRoot_ne_zero _ _ _ _) (left_mem_Icc.2 hb)
      (by rw [hr0, pathRoot_self])
    exact h1 (right_mem_Icc.2 hb)
  · rintro rfl
    exact ⟨pathRoot γ γ' 0, (continuous_pathRoot h 0).continuousOn, pathRoot_self _ _ _,
      fun t _ => hsq t, rfl⟩

end path

/-- `pathRoot` depends continuously on parameters. -/
theorem continuous_pathRoot_param {X : Type*} [TopologicalSpace X] {γ γ' : X → ℝ → PMap d}
    (hγ : Continuous (Function.uncurry γ)) (hγ' : Continuous (Function.uncurry γ'))
    (hne : ∀ x t, gaussDet (γ x t) ≠ 0) (a b : ℝ) :
    Continuous fun x => pathRoot (γ x) (γ' x) a b := by
  unfold pathRoot
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => logDer (γ x t) (γ' x t))
    (continuous_logDer hγ hγ' fun q => hne q.1 q.2) a b

/-! ### The straight path from `1` to a unipotent symplectic map -/

/-- `(M - 1)² = 0`. -/
def IsUnip (M : PMap d) : Prop := ∀ v, M (M v - v) = M v - v

/-- `1 + s (M - 1)`. -/
noncomputable def linePath (M : PMap d) (s : ℝ) : PMap d := 1 + s • (M - 1)

theorem linePath_apply (M : PMap d) (s : ℝ) (v : Phase d) :
    linePath M s v = v + s • (M v - v) := rfl

theorem linePath_zero (M : PMap d) : linePath M 0 = 1 :=
  ContinuousLinearMap.ext fun v => by rw [linePath_apply, zero_smul, add_zero]; rfl

theorem linePath_one (M : PMap d) : linePath M 1 = M :=
  ContinuousLinearMap.ext fun v => by rw [linePath_apply, one_smul]; abel

/-- `M (1 + s(M-1)) = 1 + (1+s)(M-1)` if `(M-1)² = 0`. -/
theorem comp_linePath {M : PMap d} (h : IsUnip M) (s : ℝ) :
    M.comp (linePath M s) = linePath M (1 + s) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, linePath_apply, linePath_apply, map_add, map_smul, h v]
  module

theorem continuous_linePath : Continuous fun q : PMap d × ℝ => linePath q.1 q.2 :=
  continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))

theorem isRootPath_linePath {M : PMap d} (hM : IsSympl M) (h : IsUnip M) :
    IsRootPath (linePath M) (fun _ => M - 1) where
  hasDerivAt t := by
    have := ((hasDerivAt_id t).smul_const (M - 1)).const_add (1 : PMap d)
    rwa [one_smul] at this
  cont := continuous_const
  ne t := gaussDet_ne_zero (isSympl_line hM h t)

end NextOrder.Dyn
