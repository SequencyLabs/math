module

public import NextOrder.Dynamics.Existence
public import NextOrder.Dynamics.Symplectic

/-!
# The flow of `H(x,p) = |p|² - W(x)`

For `W` smooth, positive and bounded, `NextOrder.flow W` is a global flow of the field `(2p, ∇W)`.
It is smooth, conserves `H`, is reversible, symplectic, and preserves Lebesgue measure on `ℝ^{2d}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- The assumptions on the potential `W` under which this folder works: smooth, strictly positive,
bounded.  Nothing is assumed about the derivatives of `W`.  The abbreviation gives this folder its
own name for the dot notation. -/
abbrev IsPotential (W : Pos d → ℝ) : Prop := NextOrder.IsPotential W

/-- The energy `H(x,p) = |p|² - W(x)`. -/
noncomputable def ham (W : Pos d → ℝ) (z : Phase d) : ℝ := ‖z.2‖ ^ 2 - W z.1

lemma mem_shell_iff {z : Phase d} : z ∈ shell W ↔ ham W z = 0 := by
  simp [shell, ham, sub_eq_zero]

lemma omega_hamVec (a v : Phase d) : omega (hamVec a) v = pair a v := by
  simp [omega, hamVec, pair]; ring

lemma hamVec_dH (W : Pos d → ℝ) (z : Phase d) : hamVec (dH W z) = hamField W z := by
  simp [hamVec, dH, hamField]

/-- `Ω(X_H(z), v) = dH(z) v`. -/
lemma omega_hamField (W : Pos d → ℝ) (z v : Phase d) :
    omega (hamField W z) v = pair (dH W z) v := by
  rw [← hamVec_dH, omega_hamVec]

lemma hasGradientAt_of_contDiff (hW : ContDiff ℝ 1 W) (x : Pos d) :
    HasFDerivAt W (innerSL ℝ (gradient W x)) x := by
  have h := ((hW.differentiable one_ne_zero) x).hasGradientAt.hasFDerivAt
  exact h

lemma contDiff_hamField {n : ℕ∞ω} (hW : ContDiff ℝ (n + 1) W) : ContDiff ℝ n (hamField W) := by
  have h1 : ContDiff ℝ n (gradient W) :=
    (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp (hW.fderiv_right le_rfl)
  exact (contDiff_snd.const_smul (2 : ℝ)).prodMk (h1.comp contDiff_fst)

/-- energy is conserved along every rescaled field `χ v` -/
lemma ham_hasDerivWithinAt (hW : ContDiff ℝ 1 W) {γ : ℝ → Phase d} {c : ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ (c • hamField W (γ t)) s t) : HasDerivWithinAt (fun t => ham W (γ t)) 0
        s t := by
  have h1 : HasDerivWithinAt (fun t => (γ t).1) (c • (2 : ℝ) • (γ t).2) s t :=
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t h
  have h2 : HasDerivWithinAt (fun t => (γ t).2) (c • gradient W (γ t).1) s t :=
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t h
  have h3 := (hasGradientAt_of_contDiff hW (γ t).1).comp_hasDerivWithinAt t h1
  have h4 := h2.norm_sq
  refine (h4.sub h3).congr_deriv ?_
  simp [inner_smul_right]
  ring

/-- The a priori bound for a bounded potential, by conservation of energy. -/
theorem aPriori_hamField (hW : ContDiff ℝ 1 W) (B : ℝ) (hB : ∀ x, |W x| ≤ B) :
    APriori (hamField W) := by
  intro T r
  set P := √(r ^ 2 + 2 * B) with hP
  refine ⟨max (|r| + 2 * P * (2 * |T|)) P, fun χ γ hχ h0 hγ t ht => ?_⟩
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hE : ∀ s ∈ Icc (-T) T, ham W (γ s) = ham W (γ 0) := by
    intro s hs
    have h1 : ∀ s ∈ Icc (-T) T, HasDerivWithinAt (fun t => ham W (γ t)) 0 (Icc (-T) T) s :=
      fun s hs => ham_hasDerivWithinAt hW (hγ s hs)
    have := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1 (by simp)
        h0T hs
    simpa [sub_eq_zero] using this
  have hp : ∀ s ∈ Icc (-T) T, ‖(γ s).2‖ ≤ P := by
    intro s hs
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := hE s hs
    simp only [ham] at h1
    have h2 : ‖(γ 0).2‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans h0) 2
    have := abs_le.1 (hB (γ s).1); have := abs_le.1 (hB (γ 0).1); linarith
  have hx : ‖(γ t).1 - (γ 0).1‖ ≤ 2 * P * ‖t - 0‖ := by
    refine (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (γ t).1)
      (f' := fun t => χ (γ t) • (2 : ℝ) • (γ t).2)
      (fun s hs => (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ s hs))
      (fun s hs => ?_) h0T ht
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ _).1]
    have := hp s hs
    calc χ (γ s) * (‖(2 : ℝ)‖ * ‖(γ s).2‖) ≤ 1 * (‖(2 : ℝ)‖ * ‖(γ s).2‖) :=
        by gcongr; exact (hχ _).2
      _ ≤ 2 * P := by simpa using this
  rw [Prod.norm_def]
  refine max_le_max ?_ (hp t ht)
  have h1 : ‖(γ t).1‖ ≤ ‖(γ 0).1‖ + ‖(γ t).1 - (γ 0).1‖ := norm_le_norm_add_norm_sub' _ _
  have h2 : ‖(γ 0).1‖ ≤ |r| := ((norm_fst_le _).trans h0).trans (le_abs_self r)
  have h3 : ‖t - 0‖ ≤ 2 * |T| := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hT, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  calc ‖(γ t).1‖ ≤ |r| + 2 * P * ‖t - 0‖ := by linarith
    _ ≤ _ := by gcongr

namespace IsPotential

theorem contDiffNat (hW : IsPotential W) (n : ℕ) : ContDiff ℝ n W :=
  hW.smooth.of_le (by exact_mod_cast le_top)

theorem contDiff_one (hW : IsPotential W) : ContDiff ℝ 1 W := by exact_mod_cast hW.contDiffNat 1

theorem continuous (hW : IsPotential W) : Continuous W := hW.smooth.continuous

theorem contDiff_field (hW : IsPotential W) (n : ℕ) : ContDiff ℝ n (hamField W) :=
  contDiff_hamField (by exact_mod_cast hW.contDiffNat (n + 1))

theorem contDiff_field_one (hW : IsPotential W) : ContDiff ℝ 1 (hamField W) := by
  exact_mod_cast hW.contDiff_field 1

theorem contDiff_field_infty (hW : IsPotential W) : ContDiff ℝ ∞ (hamField W) :=
  contDiff_hamField hW.smooth

theorem aPriori (hW : IsPotential W) : APriori (hamField W) := by
  obtain ⟨B, hB⟩ := hW.bdd
  exact aPriori_hamField hW.contDiff_one B fun x => by rw [abs_of_pos (hW.pos x)]; exact hB x

/-- Every point lies on a trajectory that exists for all times. -/
theorem exists_trajectory (hW : IsPotential W) (z : Phase d) :
    ∃ γ : ℝ → Phase d, IsTrajectory W γ ∧ γ 0 = z := by
  obtain ⟨γ, h0, h⟩ := exists_integralCurve hW.contDiff_field_one hW.aPriori z
  exact ⟨γ, h, h0⟩

theorem trajectory_unique (hW : IsPotential W) {γ γ' : ℝ → Phase d} (h : IsTrajectory W γ)
    (h' : IsTrajectory W γ') (h0 : γ 0 = γ' 0) : γ = γ' :=
  integralCurve_unique hW.contDiff_field_one h h' h0

theorem flow_spec (hW : IsPotential W) (z : Phase d) :
    IsTrajectory W (fun t => flow W t z) ∧ flow W 0 z = z := by
  have h := hW.exists_trajectory z
  simp only [flow, dite_eq_left h]
  exact h.choose_spec

/-- `NextOrder.flow W` is a global flow of `(2p, ∇W)`. -/
theorem isGlobalFlow (hW : IsPotential W) : IsGlobalFlow (hamField W) (flow W) :=
  .of_isIntegralCurve hW.contDiff_field_one hW.aPriori (fun z => (hW.flow_spec z).2)
    fun z => (hW.flow_spec z).1

end IsPotential

/-- The flow is `C^n` in `(t,z)` if `W` is `C^{n+1}`, for `n = ω` (real analytic) too. -/
theorem contDiff_flow' {n : ℕ∞ω} (hW : IsPotential W) (hn : ContDiff ℝ (n + 1) W) :
    ContDiff ℝ n fun q : ℝ × Phase d => flow W q.1 q.2 :=
  contDiff_flow (hW.isGlobalFlow) (contDiff_hamField hn)

/-- Conservation of energy. -/
theorem ham_flow (hW : IsPotential W) (t : ℝ) (z : Phase d) : ham W (flow W t z) = ham W z := by
  have hW1 : ContDiff ℝ 1 W := hW.smooth.of_le (by exact_mod_cast le_top)
  have h1 : ∀ s, HasDerivAt (fun s => ham W (flow W s z)) 0 s := fun s => by
    rw [← hasDerivWithinAt_univ]
    refine ham_hasDerivWithinAt hW1 (γ := fun s => flow W s z) (c := 1) ?_
    rw [one_smul]; exact ((hW.isGlobalFlow).hasDerivAt s z).hasDerivWithinAt
  have := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  simpa [(hW.isGlobalFlow).zero] using this

/-- A map that carries the field to itself (or to its negative, with `ε = -1`) carries orbits to
orbits. -/
theorem flow_equivariant (hW : IsPotential W) (R : Phase d → Phase d) (L : Phase d →L[ℝ] Phase d)
    (ε : ℝ) (hR : ∀ z, HasFDerivAt R L z) (h : ∀ z, L (hamField W z) = ε • hamField W (R z))
    (t : ℝ) (z : Phase d) : flow W (ε * t) (R z) = R (flow W t z) := by
  have hW1 : ContDiff ℝ 1 (hamField W) := by exact_mod_cast hW.contDiff_field 1
  have hΦ := hW.isGlobalFlow
  by_cases hε : ε = 0
  · -- then `L v = 0` and `R` is constant along orbits
    subst hε
    have h1 : ∀ s, HasDerivAt (fun s => R (flow W s z)) 0 s := fun s => by
      have := (hR (flow W s z)).comp_hasDerivAt s (hΦ.hasDerivAt s z)
      simpa [h, Function.comp_def] using this
    have := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
    simp only [hΦ.zero] at this
    rw [zero_mul, hΦ.zero, this]
  · have h1 : IsIntegralCurve (fun s => R (flow W (ε⁻¹ * s) z)) (fun _ => hamField W) := fun s => by
      have h2 := (hR (flow W (ε⁻¹ * s) z)).comp_hasDerivAt s
        ((hΦ.hasDerivAt (ε⁻¹ * s) z).scomp s ((hasDerivAt_id s).const_mul ε⁻¹))
      simpa [h, smul_smul, inv_mul_cancel₀ hε, Function.comp_def] using h2
    have h3 := integralCurve_unique hW1 (fun s => hΦ.hasDerivAt s (R z)) h1 (by simp [hΦ.zero])
    have := congrFun h3 (ε * t)
    simpa [← mul_assoc, inv_mul_cancel₀ hε] using this

/-- Time reversal `(x,p) ↦ (x,-p)`. -/
def reversal (z : Phase d) : Phase d := (z.1, -z.2)

/-- `Φ^{-t}(Rz) = R Φ^t(z)` for the time reversal `R`. -/
theorem flow_reversal (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    flow W (-t) (reversal z) = reversal (flow W t z) := by
  have := flow_equivariant hW reversal ((ContinuousLinearMap.fst ℝ _ _).prod
      (-ContinuousLinearMap.snd ℝ _ _)) (-1)
    (fun z => ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod (-ContinuousLinearMap.snd ℝ (Pos d)
        (Pos d))).hasFDerivAt)
    (fun z => by simp [hamField, reversal]) t z
  simpa using this

/-- The flow of a field whose derivative lies in the symplectic Lie algebra is symplectic. -/
theorem isSympl_fderiv_flow {v : Phase d → Phase d} {Φ : ℝ → Phase d → Phase d}
    (h : IsGlobalFlow v Φ) (hv : ContDiff ℝ 2 v)
    (hs : ∀ z a b, omega (fderiv ℝ v z a) b + omega a (fderiv ℝ v z b) = 0) (t : ℝ) (z : Phase d) :
    IsSympl (fderiv ℝ (Φ t) z) := by
  intro a b
  have h1 : ∀ s, HasDerivAt (fun s => omega (fderiv ℝ (Φ s) z a) (fderiv ℝ (Φ s) z b)) 0 s := by
    intro s
    have hd := hasDerivAt_fderiv_flow h hv s z
    have ha := (ContinuousLinearMap.apply ℝ (Phase d) a).hasFDerivAt.comp_hasDerivAt s hd
    have hb := (ContinuousLinearMap.apply ℝ (Phase d) b).hasFDerivAt.comp_hasDerivAt s hd
    have ha1 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s ha
    have ha2 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s ha
    have hb1 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s hb
    have hb2 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s hb
    refine ((ha1.inner ℝ hb2).sub (ha2.inner ℝ hb1)).congr_deriv ?_
    have := hs (Φ s z) (fderiv ℝ (Φ s) z a) (fderiv ℝ (Φ s) z b)
    simp only [omega] at this
    simp only [Function.comp, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    linarith
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t
      0
  have h3 : Φ 0 = id := by funext w; exact h.zero w
  rw [h2, h3]; simp

/-- The Hessian is symmetric. -/
lemma gradient_symm (hW : ContDiff ℝ 2 W) (x a b : Pos d) :
    inner ℝ (fderiv ℝ (gradient W) x a) b = (inner ℝ a (fderiv ℝ (gradient W) x b) : ℝ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (by norm_num)
  have h2 : ∀ a b, inner ℝ (fderiv ℝ (gradient W) x a) b = fderiv ℝ (fderiv ℝ W) x a b := by
    intro a b
    have hg : DifferentiableAt ℝ (gradient W) x := by
      have : ContDiff ℝ 1 (gradient W) := (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp h1
      exact (this.differentiable one_ne_zero) _
    have h3 : HasFDerivAt (fun y => inner ℝ b (gradient W y)) ((innerSL ℝ b).comp
        (fderiv ℝ (gradient W) x)) x :=
      (innerSL ℝ b).hasFDerivAt.comp x hg.hasFDerivAt
    have h4 : HasFDerivAt (fun y => fderiv ℝ W y b) ((ContinuousLinearMap.apply ℝ ℝ b).comp
        (fderiv ℝ (fderiv ℝ W) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x ((h1.differentiable one_ne_zero)
          x).hasFDerivAt
    have h5 : (fun y => inner ℝ b (gradient W y)) = fun y => fderiv ℝ W y b := by
      funext y
      rw [(hasGradientAt_of_contDiff (hW.of_le (by norm_num)) y).fderiv, real_inner_comm]; rfl
    rw [h5] at h3
    have h6 := congrArg (fun L : Pos d →L[ℝ] ℝ => L a) (h3.unique h4)
    rw [real_inner_comm]; exact h6
  have hs : IsSymmSndFDerivAt ℝ W x := hW.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [h2, real_inner_comm, h2]; exact hs.eq a b

/-- `dΦ^t(z)` is symplectic. -/
theorem isSympl_linFlow (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    IsSympl (linFlow W t z) := by
  refine isSympl_fderiv_flow (hW.isGlobalFlow) (by exact_mod_cast hW.contDiff_field 2)
      (fun z a b => ?_) t z
  have hg : DifferentiableAt ℝ (gradient W) z.1 := by
    have : ContDiff ℝ 1 (gradient W) := (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp
      ((hW.contDiffNat 2).fderiv_right (by norm_num))
    exact (this.differentiable one_ne_zero) _
  have h1 : HasFDerivAt (hamField W) (((2 : ℝ) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      ((fderiv ℝ (gradient W) z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) z :=
    ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.const_smul (2 : ℝ)).prodMk
      (hg.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt)
  rw [h1.fderiv]
  have := gradient_symm (hW.contDiffNat 2) z.1 a.1 b.1
  simp [omega, inner_smul_left, inner_smul_right, this]

/-- The flow preserves Lebesgue measure on `ℝ^{2d}` (Liouville). -/
theorem measurePreserving_flow (hW : IsPotential W) (t : ℝ) :
    MeasurePreserving (flow W t) volume volume := by
  have hΦ := hW.isGlobalFlow
  have hc : ∀ t, Continuous (flow W t) := fun t => hΦ.cont.comp
      (by fun_prop : Continuous fun z : Phase d => (t, z))
  have hinv : ∀ t z, flow W (-t) (flow W t z) = z := fun t z => by rw [← hΦ.add]; simp [hΦ.zero]
  have hinj : ∀ t, Function.Injective (flow W t) := fun t => (Function.LeftInverse.injective
      (hinv t))
  have hC1 : ContDiff ℝ 1 (hamField W) := by exact_mod_cast hW.contDiff_field 1
  have hd : ∀ t z, DifferentiableAt ℝ (flow W t) z := fun t z =>
    ((contDiff_flow hΦ hC1).differentiable one_ne_zero).comp (g := fun q : ℝ × Phase d => flow W q.1
        q.2)
      ((differentiable_const t).prodMk differentiable_id) z
  have hvol : (volume : Measure (Phase d)).IsAddHaarMeasure :=
      MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨(hc t).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (hc t).measurable hs]
  have himg : flow W t ⁻¹' s = flow W (-t) '' s := by
    ext z; constructor
    · intro hz; exact ⟨_, hz, hinv t z⟩
    · rintro ⟨w, hw, rfl⟩
      have := hinv (-t) w; rw [neg_neg] at this
      simpa [mem_preimage, this] using hw
  rw [himg, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun z _ => (hd (-t) z).hasFDerivAt.hasFDerivWithinAt) (hinj (-t)).injOn]
  have : ∀ z, ENNReal.ofReal |(fderiv ℝ (flow W (-t)) z).det| = 1 := fun z => by
    rw [show (fderiv ℝ (flow W (-t)) z).det = 1 from det_eq_one_of_isSympl (isSympl_linFlow hW (-t)
        z)]; simp
  simp [this]

end NextOrder.Dyn
