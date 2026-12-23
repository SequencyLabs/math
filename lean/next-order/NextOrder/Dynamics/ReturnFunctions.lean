module

public import NextOrder.Dynamics.Period

/-!
# Local return functions, and the derivative of the projection to the energy surface

`exists_return_functions`: countably many `C^n` functions `ϑ_i` on open sets `U_i` such that every
loop `X(t,z) = x` has `t = ϑ_i(z)` for some `i` with `z ∈ U_i`.  They solve
`Ξ(t,z)·(X(t,z) - x) = 0`.

`exists_hasFDerivAt_shellMap`: the derivative of `shellMap W` maps onto the tangent space `ker dH`
of the energy surface.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

section implicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(ξ,s) ↦ (ξ, L(ξ,s))` is invertible if `L(0,1) ≠ 0`. -/
noncomputable def graphEquiv (L : E × ℝ →L[ℝ] ℝ) (hL : L (0, 1) ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap ((ContinuousLinearMap.fst ℝ E ℝ).prod L)
    ((ContinuousLinearMap.fst ℝ E ℝ).prod ((L (0, 1))⁻¹ •
      (ContinuousLinearMap.snd ℝ E ℝ - L.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp
        (ContinuousLinearMap.fst ℝ E ℝ)))))
    (by
      refine ContinuousLinearMap.ext fun q => ?_
      have h : ∀ s : ℝ, L (q.1, s) = L (q.1, 0) + s * L (0, 1) := fun s => by
        rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
      ext1
      · simp
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst']
        rw [h]
        simp
        field_simp
        ring)
    (by
      refine ContinuousLinearMap.ext fun q => ?_
      have h : L q = L (q.1, 0) + q.2 * L (0, 1) := by
        rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
      ext1
      · simp
      · simp [h]; field_simp)

/-- The implicit function theorem for one real equation `G(z,t) = 0`, solved for `t`: the solution
is `C^n` on a whole neighbourhood, also for `n = ∞`. -/
theorem exists_implicit [CompleteSpace E] {n : ℕ∞ω} (hn : n ≠ 0) {G : E × ℝ → ℝ}
    (hG : ContDiff ℝ n G) {q : E × ℝ} (h0 : G q = 0) (hd : fderiv ℝ G q (0, 1) ≠ 0) :
    ∃ (O : Set (E × ℝ)) (U : Set E) (θ : E → ℝ), IsOpen O ∧ q ∈ O ∧ IsOpen U ∧
      ContDiffOn ℝ n θ U ∧ ∀ p ∈ O, p.1 ∈ U ∧ (G p = 0 → θ p.1 = p.2) := by
  set Ψ : E × ℝ → E × ℝ := fun p => (p.1, G p) with hΨ
  have hΨc : ContDiff ℝ n Ψ := contDiff_fst.prodMk hG
  have hGd : ∀ p, HasStrictFDerivAt G (fderiv ℝ G p) p := fun p =>
    hG.contDiffAt.hasStrictFDerivAt (hG.differentiable hn p).hasFDerivAt hn
  have hΨd : ∀ p (hp : fderiv ℝ G p (0, 1) ≠ 0),
      HasStrictFDerivAt Ψ (graphEquiv (fderiv ℝ G p) hp : E × ℝ →L[ℝ] E × ℝ) p := fun p hp =>
    hasStrictFDerivAt_fst.prodMk (hGd p)
  set Ω : Set (E × ℝ) := {p | fderiv ℝ G p (0, 1) ≠ 0} with hΩ
  have hΩo : IsOpen Ω := by
    have h1 : Continuous fun p => fderiv ℝ G p (0, 1) :=
      (hG.continuous_fderiv hn).clm_apply continuous_const
    exact isOpen_ne.preimage h1
  set P := ((hΨd q hd).toOpenPartialHomeomorph Ψ).restrOpen Ω hΩo with hP
  have hPc : ∀ p, P p = Ψ p := fun p => rfl
  have hqs : q ∈ P.source := ⟨(hΨd q hd).mem_toOpenPartialHomeomorph_source, hd⟩
  have hsub : ∀ p ∈ P.source, fderiv ℝ G p (0, 1) ≠ 0 := fun p hp => hp.2
  have hc : Continuous fun z : E => (z, (0 : ℝ)) := by fun_prop
  refine ⟨P.source ∩ {p | (p.1, (0 : ℝ)) ∈ P.target}, {z | (z, (0 : ℝ)) ∈ P.target},
    fun z => (P.symm (z, 0)).2, P.open_source.inter (P.open_target.preimage (hc.comp
      continuous_fst)), ⟨hqs, ?_⟩, P.open_target.preimage hc, ?_, ?_⟩
  · have := P.map_source hqs
    rw [hPc] at this
    simp only [hΨ, h0] at this
    exact this
  · intro z hz
    have h1 : (z, (0 : ℝ)) ∈ P.target := hz
    have h2 := P.map_target h1
    have h3 : ContDiffAt ℝ n P.symm (z, 0) :=
      P.contDiffAt_symm h1 (hΨd _ (hsub _ h2)).hasFDerivAt hΨc.contDiffAt
    exact (contDiffAt_snd.comp z
      (h3.comp z (contDiffAt_id.prodMk contDiffAt_const))).contDiffWithinAt
  · rintro p ⟨hp1, hp2⟩
    refine ⟨hp2, fun h => ?_⟩
    have h1 := P.left_inv hp1
    rw [hPc, hΨ] at h1
    simp only [h] at h1
    simp only [h1]

end implicit

variable {d : ℕ} {W : Pos d → ℝ}

theorem contDiff_flow_infty (hW : IsPotential W) :
    ContDiff ℝ ∞ fun q : ℝ × Phase d => flow W q.1 q.2 :=
  contDiff_flow hW.isGlobalFlow hW.contDiff_field_infty

/-- **Local return functions.**  There are countably many open sets `U_i` in phase space and `C^n`
functions `ϑ_i` on `U_i` such that every loop, `X(t,z) = x` with momentum `Ξ(t,z) ≠ 0`, has
`z ∈ U_i` and `t = ϑ_i(z)` for some `i`.  Here `n ≥ 1`, and `n = ∞` and `n = ω` (real analytic) are
allowed. -/
theorem exists_return_functions {n : ℕ∞ω} (hn : n ≠ 0) (hW : IsPotential W)
    (hWn : ContDiff ℝ (n + 1) W) :
    ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (Phase d)) (θ : ι → Phase d → ℝ),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ n (θ i) (U i)) ∧
      ∀ z t, (flow W t z).1 = z.1 → (flow W t z).2 ≠ 0 → ∃ i, z ∈ U i ∧ θ i z = t := by
  set G : Phase d × ℝ → ℝ := fun q =>
    inner ℝ (flow W q.2 q.1).2 ((flow W q.2 q.1).1 - q.1.1) with hG
  have hF : ContDiff ℝ n fun q : Phase d × ℝ => flow W q.2 q.1 :=
    (contDiff_flow' hW hWn).comp (contDiff_snd.prodMk contDiff_fst)
  have hGc : ContDiff ℝ n G := (contDiff_snd.comp hF).inner ℝ
    ((contDiff_fst.comp hF).sub (contDiff_fst.comp contDiff_fst))
  set L : Set (Phase d × ℝ) := {q | (flow W q.2 q.1).1 = q.1.1 ∧ (flow W q.2 q.1).2 ≠ 0} with hL
  have hGd : ∀ q ∈ L, fderiv ℝ G q (0, 1) ≠ 0 := by
    rintro ⟨z, t⟩ ⟨h1, h2⟩
    have h3 : HasDerivAt (fun s => G (z, s)) (fderiv ℝ G (z, t) (0, 1)) t := by
      have := (hGc.differentiable hn (z, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
      simpa [Function.comp_def] using this
    have h4 := hW.isGlobalFlow.hasDerivAt t z
    have h5 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t h4
    have h6 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t h4
    have h7 := h6.inner ℝ (h5.sub_const z.1)
    have h8 := h3.unique h7
    simp only at h1 h2
    rw [h8]
    simp only [Function.comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hamField,
      h1, sub_self, inner_zero_right, add_zero, inner_smul_right, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 h2
    positivity
  have hex : ∀ q ∈ L, ∃ (O : Set (Phase d × ℝ)) (U : Set (Phase d)) (θ : Phase d → ℝ),
      IsOpen O ∧ q ∈ O ∧ IsOpen U ∧ ContDiffOn ℝ n θ U ∧
        ∀ p ∈ O, p.1 ∈ U ∧ (G p = 0 → θ p.1 = p.2) := fun q hq =>
    exists_implicit hn hGc (by simp [hG, hq.1]) (hGd q hq)
  choose! O U θ hO hqO hU hθ hOU using hex
  obtain ⟨T, hTL, hTc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := L) (f := O) fun q hq => mem_nhdsWithin_of_mem_nhds ((hO q hq).mem_nhds (hqO q hq))
  refine ⟨T, hTc.to_subtype, fun i => U i, fun i => θ i,
    fun i => ⟨hU i (hTL i.2), hθ i (hTL i.2)⟩, fun z t h1 h2 => ?_⟩
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hcov (show (z, t) ∈ L from ⟨h1, h2⟩))
  obtain ⟨h3, h4⟩ := hOU q (hTL hq) (z, t) hzq
  exact ⟨⟨q, hq⟩, h3, h4 (by simp [hG, h1])⟩

/-- **The derivative `P` of `shellMap W`** at `y = (x,v)`, `v ≠ 0`: it keeps the first component,
and it maps onto the kernel of `dH(z)`, `z = shellMap W y`. -/
theorem exists_hasFDerivAt_shellMap (hW : IsPotential W) {y : Phase d} (hy : y.2 ≠ 0) :
    ∃ P : Phase d →L[ℝ] Phase d, HasFDerivAt (shellMap W) P y ∧ (∀ w, (P w).1 = w.1) ∧
      (∀ w, omega (hamField W (shellMap W y)) (P w) = 0) ∧
      ∀ a : Phase d, omega (hamField W (shellMap W y)) a = 0 → ∃ w, P w = a := by
  have hn : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have hs : 0 < √(W y.1) := Real.sqrt_pos.2 (hW.pos _)
  set φ : Phase d → ℝ := fun y => √(W y.1) / ‖y.2‖ with hφ
  have hφ0 : 0 < φ y := div_pos hs hn
  have hφd : DifferentiableAt ℝ φ y := by
    have h1 : DifferentiableAt ℝ (fun y : Phase d => W y.1) y :=
      ((hW.contDiff_one.differentiable one_ne_zero).comp differentiable_fst) y
    have h2 : DifferentiableAt ℝ (fun y : Phase d => ‖y.2‖) y := differentiableAt_snd.norm ℝ hy
    have h3 : DifferentiableAt ℝ (fun y : Phase d => (‖y.2‖)⁻¹) y := h2.fun_inv hn.ne'
    exact (h1.sqrt (hW.pos _).ne').fun_mul h3
  set φ' := fderiv ℝ φ y with hφ'
  set P : Phase d →L[ℝ] Phase d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
    (φ y • ContinuousLinearMap.snd ℝ (Pos d) (Pos d) + φ'.smulRight y.2) with hP
  have hPd : HasFDerivAt (shellMap W) P y :=
    hasFDerivAt_fst.prodMk (hφd.hasFDerivAt.smul hasFDerivAt_snd)
  have hP2 : ∀ w, P w = (w.1, φ y • w.2 + φ' w • y.2) := fun w => rfl
  -- the energy is constant on the image
  have hE : ∀ w, omega (hamField W (shellMap W y)) (P w) = 0 := by
    intro w
    have h1 : HasFDerivAt (fun y => ham W (shellMap W y)) (0 : Phase d →L[ℝ] ℝ) y := by
      have h2 : (fun y => ham W (shellMap W y)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hy] with y' hy'
        exact mem_shell_iff.1 (shellMap_mem_shell hW.pos hy')
      exact (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h2
    have h3 : HasFDerivAt (fun y => ham W (shellMap W y)) _ y :=
      ((hasFDerivAt_snd.comp y hPd).norm_sq).sub
        ((hasGradientAt_of_contDiff hW.contDiff_one _).comp y (hasFDerivAt_fst.comp y hPd))
    have h4 := congrArg (fun L : Phase d →L[ℝ] ℝ => L w) (h1.unique h3)
    simp [omega, hamField, inner_smul_left] at h4 ⊢
    linarith
  refine ⟨P, hPd, fun w => rfl, hE, fun a ha => ?_⟩
  refine ⟨(a.1, (φ y)⁻¹ • a.2), ?_⟩
  set w : Phase d := (a.1, (φ y)⁻¹ • a.2) with hw
  have h1 := hE w
  have h2 : P w = a + (0, φ' w • y.2) := by
    rw [hP2]
    ext1
    · simp [hw]
    · simp [hw, smul_smul, mul_inv_cancel₀ hφ0.ne']
  rw [h2, omega_add_right, ha, zero_add] at h1
  have h3 : φ' w = 0 := by
    have h4 : (shellMap W y).2 = φ y • y.2 := rfl
    simp only [omega, hamField, h4, inner_smul_left, inner_smul_right, inner_zero_right, sub_zero,
      real_inner_self_eq_norm_sq, conj_trivial] at h1
    have h5 : (0 : ℝ) < φ y * ‖y.2‖ ^ 2 := by positivity
    nlinarith
  rw [h2, h3]
  simp

end NextOrder.Dyn
