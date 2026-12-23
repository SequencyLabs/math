module

public import NextOrder.Dynamics.ReturnMap
public import NextOrder.Dynamics.SigmaFacts

/-!
# The action

* `act W t z = ∫_0^t 2|Ξ(s,z)|² ds`; on the shell and for `t = τ` it is the action
  (`action_eq_act`).  It is `C^n` in `(t,z)` if `W` is `C^{n+1}`, also for `n = ω`, and its
  derivative is the first variation formula (4.3) (`fderiv_act`).
* The action is positive, constant along closed orbits and periodic.
* `exists_atom_of_open`: if `𝒵` contains a non-empty open subset of `Σ`, then some level set of the
  action has positive `σ`-measure (used for Corollary 9.3(a)).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

/-! ### Functions of `(t,z)` with known partial derivatives -/

section param

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {F : ℝ × E → G}

/-- The total derivative from the two partial derivatives. -/
theorem hasFDerivAt_of_partial {t : ℝ} {z : E} (hF : DifferentiableAt ℝ F (t, z)) {a : G}
    {L : E →L[ℝ] G} (h1 : HasDerivAt (fun s => F (s, z)) a t)
    (h2 : HasFDerivAt (fun w => F (t, w)) L z) :
    HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ E).smulRight a + L.comp (.snd ℝ ℝ E)) (t, z) := by
  have h3 : HasFDerivAt (fun s : ℝ => F (s, z)) ((fderiv ℝ F (t, z)).comp (.inl ℝ ℝ E)) t :=
    HasFDerivAt.comp (g := F) t hF.hasFDerivAt (hasFDerivAt_prodMk_left t z)
  have h4 : HasFDerivAt (fun w => F (t, w)) ((fderiv ℝ F (t, z)).comp (.inr ℝ ℝ E)) z :=
    HasFDerivAt.comp (g := F) z hF.hasFDerivAt (hasFDerivAt_prodMk_right t z)
  convert hF.hasFDerivAt using 1
  have h5 := h3.hasDerivAt.unique h1
  refine ContinuousLinearMap.ext fun q => ?_
  have hq : q = q.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), q.2) := by ext <;> simp
  rw [h2.unique h4]
  conv_rhs => rw [hq, map_add, map_smul]
  simp at h5 ⊢; rw [h5]

/-- `∂_t D_z F = D_z ∂_t F` for `F ∈ C²`. -/
theorem hasDerivAt_fderiv_param (hF : ContDiff ℝ 2 F) {g : ℝ → E → G}
    (hg : ∀ t z, HasDerivAt (fun s => F (s, z)) (g t z) t) (t : ℝ) (z u : E) :
    HasDerivAt (fun s => fderiv ℝ (fun w => F (s, w)) z u) (fderiv ℝ (g t) z u) t := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have e1 : ∀ s, fderiv ℝ (fun w => F (s, w)) z u = fderiv ℝ F (s, z) (0, u) := fun s => by
    have h : HasFDerivAt (fun w => F (s, w)) ((fderiv ℝ F (s, z)).comp (.inr ℝ ℝ E)) z :=
      HasFDerivAt.comp (g := F) z (hF1 (s, z)).hasFDerivAt (hasFDerivAt_prodMk_right s z)
    rw [h.fderiv]; simp
  have e2 : g t = fun w => fderiv ℝ F (t, w) (1, 0) := funext fun w => by
    have h : HasFDerivAt (fun s : ℝ => F (s, w)) ((fderiv ℝ F (t, w)).comp (.inl ℝ ℝ E)) t :=
      HasFDerivAt.comp (g := F) t (hF1 (t, w)).hasFDerivAt (hasFDerivAt_prodMk_left t w)
    have := (hg t w).unique h.hasDerivAt
    simpa using this
  have hsymm : IsSymmSndFDerivAt ℝ F (t, z) := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 : HasDerivAt (fun s => fderiv ℝ F (s, z)) (fderiv ℝ (fderiv ℝ F) (t, z) (1, 0)) t := by
    have := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ F) (f := fun s : ℝ => (s, z)) t
      (hD (t, z)).hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    simpa [Function.comp_def] using this
  have h2 := (ContinuousLinearMap.apply ℝ G ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasFDerivAt (fun w => fderiv ℝ F (t, w) (1, 0))
      ((ContinuousLinearMap.apply ℝ G ((1 : ℝ), (0 : E))).comp
        ((fderiv ℝ (fderiv ℝ F) (t, z)).comp (.inr ℝ ℝ E))) z := by
    have h5 := HasFDerivAt.comp (g := fderiv ℝ F) z (hD (t, z)).hasFDerivAt
      (hasFDerivAt_prodMk_right t z)
    exact (ContinuousLinearMap.apply ℝ G ((1 : ℝ), (0 : E))).hasFDerivAt.comp z h5
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [e1]
  · rw [e2, h3.fderiv]
    simpa using hsymm.eq (1, 0) (0, u)

end param

variable {d : ℕ} {W : Pos d → ℝ}

/-! ### The integral `act` -/

/-- The flow on `ℝ^{2d} × ℝ` that carries the integral `act` along. -/
noncomputable def extFlow (W : Pos d → ℝ) (t : ℝ) (y : Phase d × ℝ) : Phase d × ℝ :=
  (flow W t y.1, y.2 + act W t y.1)

/-- Its field `(X_H(z), 2|p|²)`. -/
noncomputable def extField (W : Pos d → ℝ) (y : Phase d × ℝ) : Phase d × ℝ :=
  (hamField W y.1, 2 * ‖y.1.2‖ ^ 2)

theorem continuous_actIntegrand (hW : IsPotential W) (z : Phase d) :
    Continuous fun s => 2 * ‖(flow W s z).2‖ ^ 2 :=
  continuous_const.mul ((continuous_snd.comp (continuous_flow_left hW z)).norm.pow 2)

theorem hasDerivAt_act (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    HasDerivAt (fun t => act W t z) (2 * ‖(flow W t z).2‖ ^ 2) t :=
  ((continuous_actIntegrand hW z).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem act_zero (W : Pos d → ℝ) (z : Phase d) : act W 0 z = 0 := by simp [act]

theorem act_add (hW : IsPotential W) (s t : ℝ) (z : Phase d) :
    act W (s + t) z = act W t z + act W s (flow W t z) := by
  have h1 := (continuous_actIntegrand hW z).intervalIntegrable (μ := volume)
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := s)
    (fun r => 2 * ‖(flow W r z).2‖ ^ 2) t
  simp only [hW.isGlobalFlow.add, zero_add] at h2
  rw [act, act, act, h2, intervalIntegral.integral_add_adjacent_intervals (h1 _ _) (h1 _ _)]

theorem isGlobalFlow_ext (hW : IsPotential W) : IsGlobalFlow (extField W) (extFlow W) where
  zero y := by simp [extFlow, hW.isGlobalFlow.zero, act_zero]
  hasDerivAt t y :=
    (hW.isGlobalFlow.hasDerivAt t y.1).prodMk ((hasDerivAt_act hW t y.1).const_add _)
  add s t y := by
    simp only [extFlow]
    rw [hW.isGlobalFlow.add, act_add hW]
    ext1
    · rfl
    · simp only; ring
  cont := by
    have h1 : Continuous fun q : ℝ × (Phase d × ℝ) => flow W q.1 q.2.1 :=
      hW.isGlobalFlow.cont.comp (by fun_prop : Continuous fun q : ℝ × (Phase d × ℝ) =>
        (q.1, q.2.1))
    refine h1.prodMk ((continuous_snd.comp continuous_snd).add ?_)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × (Phase d × ℝ)) s => 2 * ‖(flow W s q.2.1).2‖ ^ 2) ?_ continuous_fst
    have h2 : Continuous fun q : (ℝ × (Phase d × ℝ)) × ℝ => flow W q.2 q.1.2.1 :=
      hW.isGlobalFlow.cont.comp (by fun_prop : Continuous fun q : (ℝ × (Phase d × ℝ)) × ℝ =>
        (q.2, q.1.2.1))
    exact continuous_const.mul ((continuous_snd.comp h2).norm.pow 2)

theorem contDiff_extField {n : ℕ∞ω} (hWn : ContDiff ℝ (n + 1) W) : ContDiff ℝ n (extField W) :=
  ((contDiff_hamField hWn).comp contDiff_fst).prodMk
    (contDiff_const.mul ((contDiff_snd.comp contDiff_fst).norm_sq ℝ))

/-- `act` is `C^n` in `(t,z)` if `W` is `C^{n+1}`, for `n = ω` too.  No differentiation under the
integral is needed: `act` is a component of a flow. -/
theorem contDiff_act {n : ℕ∞ω} (hW : IsPotential W) (hWn : ContDiff ℝ (n + 1) W) :
    ContDiff ℝ n fun q : ℝ × Phase d => act W q.1 q.2 := by
  have h1 := contDiff_flow (isGlobalFlow_ext hW) (contDiff_extField hWn)
  have h2 : ContDiff ℝ n fun q : ℝ × Phase d => (q.1, (q.2, (0 : ℝ))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have h3 := contDiff_snd.comp (h1.comp h2)
  have e : (fun q : ℝ × Phase d => act W q.1 q.2) = Prod.snd ∘ ((fun q : ℝ × (Phase d × ℝ) =>
      extFlow W q.1 q.2) ∘ fun q : ℝ × Phase d => (q.1, (q.2, (0 : ℝ)))) := by
    funext q; simp [Function.comp, extFlow]
  rw [e]
  exact h3

theorem hasFDerivAt_act (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    HasFDerivAt (act W t) (fderiv ℝ (act W t) z) z := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × Phase d => act W q.1 q.2 :=
    contDiff_act hW (by exact_mod_cast hW.contDiffNat 2)
  exact ((h1.differentiable one_ne_zero).comp (g := fun q : ℝ × Phase d => act W q.1 q.2)
    ((differentiable_const t).prodMk differentiable_id) z).hasFDerivAt

/-- **The first variation of the action**, (4.3) of the paper:
`D_z act(t,z) u = Ξ·(Mu)₁ - p·u₁ + t dH(z)u`, `M = dΦ^t(z)`, `Ξ` the momentum at the time `t`. -/
theorem fderiv_act (hW : IsPotential W) (t : ℝ) (z u : Phase d) :
    fderiv ℝ (act W t) z u = inner ℝ (flow W t z).2 (linFlow W t z u).1 -
      inner ℝ z.2 u.1 + t * omega (hamField W z) u := by
  unfold linFlow
  have hv := hW.contDiff_field_one
  set M : ℝ → Phase d := fun t => fderiv ℝ (flow W t) z u with hM
  set Ξ : ℝ → Pos d := fun t => (flow W t z).2 with hΞ
  -- derivatives in `t`
  have hMd : ∀ t, HasDerivAt M (fderiv ℝ (hamField W) (flow W t z) (M t)) t := fun t =>
    (ContinuousLinearMap.apply ℝ (Phase d) u).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_fderiv_flow hW.isGlobalFlow (by exact_mod_cast hW.contDiff_field 2) t z)
  have hX : ∀ y a, (fderiv ℝ (hamField W) y a).1 = (2 : ℝ) • a.2 := fun y a => by
    have h1 : HasFDerivAt (fun y => (hamField W y).1)
        ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (fderiv ℝ (hamField W) y)) y :=
      hasFDerivAt_fst.comp y ((hv.differentiable one_ne_zero) y).hasFDerivAt
    have h2 : HasFDerivAt (fun y => (hamField W y).1)
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) y :=
      hasFDerivAt_snd.const_smul (2 : ℝ)
    exact congrArg (fun L : Phase d →L[ℝ] Pos d => L a) (h1.unique h2)
  have hM1 : ∀ t, HasDerivAt (fun t => (M t).1) ((2 : ℝ) • (M t).2) t := fun t => by
    have := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t (hMd t)
    rwa [ContinuousLinearMap.coe_fst', hX] at this
  have hΞd : ∀ t, HasDerivAt Ξ (gradient W (flow W t z).1) t := fun t =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t
      (hW.isGlobalFlow.hasDerivAt t z)
  -- the derivative of `act`
  have hA : ∀ t, HasDerivAt (fun t => fderiv ℝ (act W t) z u) (4 * inner ℝ (Ξ t) (M t).2) t := by
    intro t
    have h1 : ContDiff ℝ 2 fun q : ℝ × Phase d => act W q.1 q.2 :=
      contDiff_act hW (by exact_mod_cast hW.contDiffNat 3)
    refine (hasDerivAt_fderiv_param h1 (g := fun t z => 2 * ‖(flow W t z).2‖ ^ 2)
      (fun t z => hasDerivAt_act hW t z) t z u).congr_deriv ?_
    have h2 : HasFDerivAt (fun z => (flow W t z).2)
        ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp (fderiv ℝ (flow W t) z)) z :=
      (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp z
        (differentiableAt_flow hW.isGlobalFlow hv t z).hasFDerivAt
    rw [(h2.norm_sq.const_mul (2 : ℝ)).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, hM, hΞ]
    push_cast
    ring
  -- both sides have the same derivative
  have h0 : ∀ t, omega (hamField W z) u = 2 * inner ℝ (Ξ t) (M t).2 -
      inner ℝ (gradient W (flow W t z).1) (M t).1 := fun t => by
    rw [← omega_hamField_fderiv_flow hW t z u]
    simp [omega, hamField, inner_smul_left, hM, hΞ]
  have hR : ∀ t, HasDerivAt (fun t => inner ℝ (Ξ t) (M t).1 - inner ℝ z.2 u.1 +
      t * omega (hamField W z) u) (4 * inner ℝ (Ξ t) (M t).2) t := fun t => by
    refine ((((hΞd t).inner ℝ (hM1 t)).sub_const _).add
      ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
    rw [h0 t, inner_smul_right]
    ring
  have hdiff : ∀ t, HasDerivAt (fun t => fderiv ℝ (act W t) z u - (inner ℝ (Ξ t) (M t).1 -
      inner ℝ z.2 u.1 + t * omega (hamField W z) u)) 0 t := fun t => by
    have := (hA t).fun_sub (hR t)
    rwa [sub_self] at this
  have h1 := is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
    (fun t => (hdiff t).deriv) t 0
  have h2 : fderiv ℝ (act W 0) z u = 0 := by
    have : act W 0 = fun _ : Phase d => (0 : ℝ) := funext fun z => act_zero W z
    rw [this]; simp
  have h3 : M 0 = u := by
    have : flow W 0 = id := funext hW.isGlobalFlow.zero
    simp only [hM, this, fderiv_id]; rfl
  simp only [h2, h3, hΞ, hW.isGlobalFlow.zero, zero_mul, add_zero, sub_self] at h1
  linarith

/-! ### The action of a closed orbit -/

/-- On the energy surface `|Ξ|² = W`, so `act` at the time `τ` is the action. -/
theorem action_eq_act (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W) :
    action W z = act W (period W z) z := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h : ‖(flow W t z).2‖ ^ 2 = W (flow W t z).1 := (flow_mem_shell hW t z).2 hz
  simp only [h]

theorem action_pos (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) :
    0 < action W z := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable ?_ _ _)
    (fun t _ => mul_pos two_pos (hW.pos _)) (period_spec hW hz).1
  exact continuous_const.mul (hW.continuous.comp
    (continuous_fst.comp (continuous_flow_left hW z)))

/-- The action over `k` periods. -/
theorem act_nat_mul (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) (k : ℕ) :
    act W (k * period W z) z = k * action W z := by
  have hτ := (period_spec hW hz).2
  induction k with
  | zero => simp [act_zero]
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℝ) * period W z = period W z + k * period W z := by push_cast; ring
    have h := flow_int_mul hW hτ k
    rw [Int.cast_natCast] at h
    rw [e, act_add hW, h, ih, ← action_eq_act hW hz.1]
    push_cast; ring

/-- The action is constant along closed orbits. -/
theorem action_flow (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) (s : ℝ) :
    action W (flow W s z) = action W z := by
  have hτ := (period_spec hW hz).2
  have h1 : Function.Periodic (fun t => 2 * W (flow W t z).1) (period W z) := fun t => by
    simp only [hW.isGlobalFlow.add, hτ]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := period W z)
    (fun t => 2 * W (flow W t z).1) s
  simp only [hW.isGlobalFlow.add, zero_add] at h2
  rw [action, period_flow hW, h2, add_comm, h1.intervalIntegral_add_eq s 0, zero_add]
  rfl

theorem action_translate (hW : IsPotential W) {a : Pos d} (h : ∀ x, W (x + a) = W x)
    (z : Phase d) : action W (z.1 + a, z.2) = action W z := by
  simp only [action, period_translate hW h, flow_translate hW h]
  exact intervalIntegral.integral_congr fun t _ => by simp only [h]

/-- The level sets of the action in `𝒵` are periodic. -/
theorem invariant_action (hW : IsPotential W) {g : Geom} (hWg : g.Invariant W) (a : ℝ)
    (p : Pos d) :
    g.Invariant fun x => ((x, p) : Phase d) ∈ {z | z ∈ closedPts W ∧ action W z = a} := by
  cases g with
  | whole => trivial
  | periodic Λ =>
    intro k x
    refine propext (and_congr (closedPts_translate hW (hWg k) (x, p)) ?_)
    rw [show action W (x + latticeVec Λ k, p) = action W (x, p) from
      action_translate hW (hWg k) (x, p)]

/-! ### Atoms of the distribution of the actions -/

/-- **An open set of closed orbits gives an atom.**  If `𝒵` contains a non-empty open subset of `Σ`,
then some level set of the action has positive measure.  Proof: by Baire's theorem one local return
function `ϑ` is a period on an open set of parameters; by the first variation formula
`act(ϑ(z),z)` is constant there; and it is an integer multiple of the action. -/
theorem exists_atom_of_open (hd : 0 < d) (hW : IsPotential W) (h : ContainsOpen W) :
    ∃ a, 0 < liouvilleOn W univ {z | z ∈ closedPts W ∧ action W z = a} := by
  obtain ⟨O, hO, ⟨z₀, hz₀O, hz₀⟩, hsub⟩ := h
  -- the open set of parameters
  set N : Set (Phase d) := {y | y.2 ≠ 0} ∩ shellMap W ⁻¹' O with hN
  have hNo : IsOpen N := (continuousOn_shellMap hW.continuous).isOpen_inter_preimage
    (isOpen_ne.preimage continuous_snd) hO
  have hsN : ContinuousOn (shellMap W) N :=
    (continuousOn_shellMap hW.continuous).mono inter_subset_left
  have hNZ : ∀ y ∈ N, shellMap W y ∈ closedPts W := fun y hy =>
    hsub ⟨hy.2, shellMap_mem_shell hW.pos hy.1⟩
  have hz₀N : z₀ ∈ N := ⟨snd_ne_zero_of_mem_shell hW.pos hz₀, by
    rw [mem_preimage, shellMap_of_mem_shell hz₀]; exact hz₀O⟩
  have : Nonempty N := ⟨⟨z₀, hz₀N⟩⟩
  have : LocallyCompactSpace N := hNo.locallyCompactSpace
  -- closed sets on which a return function is a period
  obtain ⟨ι, _, U, θ, hU, hcov⟩ := exists_return_functions (n := ∞) (by simp) hW hW.smooth
  have hU' : ∀ i, IsOpen (U i ∩ θ i ⁻¹' Ioi 0) := fun i =>
    (hU i).2.continuousOn.isOpen_inter_preimage (hU i).1 isOpen_Ioi
  choose K hKc hKU hKe _ using fun i => (hU' i).exists_iUnion_isClosed
  set C : ι × ℕ → Set (Phase d) := fun q => {z | z ∈ K q.1 q.2 ∧ flow W (θ q.1 z) z = z} with hC
  have hCc : ∀ q, IsClosed (C q) := fun q => by
    have hθ : ContinuousOn (θ q.1) (K q.1 q.2) :=
      (hU q.1).2.continuousOn.mono fun z hz => (hKU q.1 q.2 hz).1
    have h1 : ContinuousOn (fun z => flow W (θ q.1 z) z - z) (K q.1 q.2) :=
      (hW.isGlobalFlow.cont.comp_continuousOn (hθ.prodMk continuousOn_id)).sub continuousOn_id
    have h2 := h1.preimage_isClosed_of_isClosed (hKc q.1 q.2) (isClosed_singleton (x := (0 : _)))
    convert h2 using 1
    ext z; simp [hC, sub_eq_zero]
  have hF : ∀ q, IsClosed {y : N | shellMap W y ∈ C q} := fun q =>
    (hCc q).preimage (continuousOn_iff_continuous_domRestrict.1 hsN)
  have hFU : ⋃ q, {y : N | shellMap W y ∈ C q} = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hz := hNZ y y.2
    obtain ⟨hτ0, hτ⟩ := period_spec hW hz
    obtain ⟨i, hi, hit⟩ := hcov _ (period W (shellMap W y)) (by rw [hτ])
      (by rw [hτ]; exact snd_ne_zero_of_mem_shell hW.pos hz.1)
    have h1 : shellMap W y ∈ U i ∩ θ i ⁻¹' Ioi 0 := ⟨hi, by rw [mem_preimage, hit]; exact hτ0⟩
    rw [← hKe i] at h1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨(i, n), hn, by rw [hit, hτ]⟩
  obtain ⟨⟨i, n⟩, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed hF hFU
  -- an open ball of parameters
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (isOpen_interior
    (s := {y : N | shellMap W y ∈ C (i, n)}))
  have hy₀V : (y₀ : Phase d) ∈ V ∩ N := ⟨by
    have : y₀ ∈ Subtype.val ⁻¹' V := hVe ▸ hy₀
    exact this, y₀.2⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.inter hNo) _ hy₀V
  set B := Metric.ball (y₀ : Phase d) r with hB
  have hBN : ∀ y ∈ B, y ∈ N := fun y hy => (hball hy).2
  have hBC : ∀ y ∈ B, shellMap W y ∈ C (i, n) := fun y hy => by
    have h1 : (⟨y, hBN y hy⟩ : N) ∈ Subtype.val ⁻¹' V := (hball hy).1
    rw [hVe] at h1
    have h2 : (⟨y, hBN y hy⟩ : N) ∈ {y : N | shellMap W y ∈ C (i, n)} := interior_subset h1
    exact h2
  have hBU : ∀ y ∈ B, shellMap W y ∈ U i ∧ 0 < θ i (shellMap W y) := fun y hy =>
    hKU i n (hBC y hy).1
  -- the action integral over the return time is constant on the ball
  set s : Phase d → ℝ := fun y => act W (θ i (shellMap W y)) (shellMap W y) with hs
  have hsd : ∀ y ∈ B, HasFDerivAt s (0 : Phase d →L[ℝ] ℝ) y := by
    intro y hy
    obtain ⟨P, hP, -, hPo, -⟩ := exists_hasFDerivAt_shellMap hW (hBN y hy).1
    set z := shellMap W y with hz
    have hret : flow W (θ i z) z = z := (hBC y hy).2
    have hθ : DifferentiableAt ℝ (θ i) z :=
      ((hU i).2.contDiffAt ((hU i).1.mem_nhds (hBU y hy).1)).differentiableAt (by simp)
    have hG := hasFDerivAt_returnMap hW hP hθ
    rw [← hz, hret] at hG
    -- the derivative of the equation `Φ^ϑ(z) = z`
    have h1 : HasFDerivAt (fun y => flow W (θ i (shellMap W y)) (shellMap W y)) P y :=
      hP.congr_of_eventuallyEq (by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy' using (hBC y' hy').2)
    have h2 : ∀ w, fderiv ℝ (θ i) z (P w) • hamField W z +
        fderiv ℝ (flow W (θ i z)) z (P w) = P w := fun w =>
      congrArg (fun L : Phase d →L[ℝ] Phase d => L w) (hG.unique h1)
    -- the derivative of `s`
    have h3 : ContDiff ℝ 1 fun q : ℝ × Phase d => act W q.1 q.2 :=
      contDiff_act hW (by exact_mod_cast hW.contDiffNat 2)
    have h4 := HasFDerivAt.comp (g := fun q : ℝ × Phase d => act W q.1 q.2)
      (f := fun y => (θ i (shellMap W y), shellMap W y)) y
      (hasFDerivAt_of_partial (F := fun q : ℝ × Phase d => act W q.1 q.2)
        ((h3.differentiable one_ne_zero) (θ i z, z)) (hasDerivAt_act hW (θ i z) z)
        (hasFDerivAt_act hW (θ i z) z)) ((hθ.hasFDerivAt.comp y hP).prodMk hP)
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have h5 := h2 w
    have h6 : (fderiv ℝ (flow W (θ i z)) z (P w)).1 =
        (P w).1 - (fderiv ℝ (θ i) z (P w) * 2) • z.2 := by
      have h7 := congrArg Prod.fst h5
      simp only [Prod.fst_add, Prod.smul_fst, hamField, smul_smul] at h7
      rw [← h7, add_sub_cancel_left]
    have h7 := fderiv_act hW (θ i z) z (P w)
    unfold linFlow at h7
    rw [hret, h6, hPo w, mul_zero, add_zero, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at h7
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, smul_eq_mul, hret, h7]
    ring
  have hconst : ∀ y ∈ B, s y = s y₀ := fun y hy =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball _ _).isPreconnected
      (fun y hy => (hsd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hsd y hy).fderiv) hy (Metric.mem_ball_self hr)
  -- so the action takes countably many values
  have hact : ∀ y ∈ B, ∃ k : ℕ, action W (shellMap W y) = s y₀ / (k + 1) := by
    intro y hy
    have hz := hNZ y (hBN y hy)
    obtain ⟨m, hm⟩ := (flow_eq_self_iff hW hz _).1 (hBC y hy).2
    have hτ := (period_spec hW hz).1
    have hm0 : 0 < m := by
      have h1 := (hBU y hy).2
      simp only at hm
      rw [hm] at h1
      exact_mod_cast (pos_iff_pos_of_mul_pos h1).2 hτ
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    refine ⟨k, ?_⟩
    have h1 : act W (θ i (shellMap W y)) (shellMap W y) = s y₀ := hconst y hy
    have h2 := act_nat_mul hW hz (k + 1)
    simp only at hm
    rw [hm] at h1
    push_cast at h1 h2
    rw [h2] at h1
    rw [← h1]
    field_simp
  -- an open set of phase space whose points of `Σ` come from the ball
  have hy₀2 : (y₀ : Phase d).2 ≠ 0 := y₀.2.1
  set T : Phase d → Phase d := fun z => (z.1, (‖(y₀ : Phase d).2‖ / ‖z.2‖) • z.2) with hT
  have hTc : ContinuousOn T {z : Phase d | z.2 ≠ 0} := by
    refine continuousOn_fst.prodMk ((ContinuousOn.div continuousOn_const
      continuous_snd.norm.continuousOn fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_snd)
  set O₂ : Set (Phase d) := {z | z.2 ≠ 0} ∩ T ⁻¹' B with hO₂
  have hO₂o : IsOpen O₂ := hTc.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd)
    Metric.isOpen_ball
  have hST : ∀ z ∈ O₂ ∩ shell W, shellMap W (T z) = z := by
    rintro z ⟨⟨hz1, -⟩, hz2⟩
    have h1 : 0 < ‖z.2‖ := norm_pos_iff.2 hz1
    have h2 : 0 < ‖(y₀ : Phase d).2‖ := norm_pos_iff.2 hy₀2
    have h3 : √(W z.1) = ‖z.2‖ := by
      rw [← show ‖z.2‖ ^ 2 = W z.1 from hz2, Real.sqrt_sq (norm_nonneg _)]
    ext1
    · rfl
    · simp only [shellMap, hT, norm_smul, norm_div, norm_norm, h3, smul_smul,
        div_mul_cancel₀ _ h1.ne']
      rw [div_mul_div_cancel₀ h2.ne', div_self h1.ne', one_smul]
  have hTy : T (shellMap W y₀) = y₀ := by
    have h1 : 0 < ‖(y₀ : Phase d).2‖ := norm_pos_iff.2 hy₀2
    have h2 : 0 < √(W (y₀ : Phase d).1) := Real.sqrt_pos.2 (hW.pos _)
    ext1
    · rfl
    · simp only [shellMap, hT, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos h2,
        div_mul_cancel₀ _ h1.ne', smul_smul]
      rw [div_mul_div_cancel₀ h2.ne', div_self h1.ne', one_smul]
  have hzs := shellMap_mem_shell hW.pos hy₀2
  have hpos := liouvilleOn_pos hW hd hO₂o ⟨shellMap W y₀,
    ⟨snd_ne_zero_of_mem_shell hW.pos hzs, by
      rw [mem_preimage, hTy]; exact Metric.mem_ball_self hr⟩, hzs⟩
  by_contra hcon
  push Not at hcon
  have h1 : liouvilleOn W univ (⋃ k : ℕ, {z | z ∈ closedPts W ∧
      action W z = s y₀ / (k + 1)}) = 0 :=
    measure_iUnion_null fun k => le_antisymm (hcon _) zero_le
  have h2 : liouvilleOn W univ (shell W)ᶜ = 0 :=
    ae_iff.1 (ae_mem_shell hW.continuous hW.pos univ)
  refine hpos.ne' (measure_mono_null (fun z hz => ?_) (measure_union_null h1 h2))
  by_cases hzsh : z ∈ shell W
  · refine .inl (mem_iUnion.2 ?_)
    obtain ⟨k, hk⟩ := hact (T z) hz.2
    have h3 := hNZ (T z) (hBN _ hz.2)
    rw [hST z ⟨hz, hzsh⟩] at hk h3
    exact ⟨k, h3, hk⟩
  · exact .inr hzsh

/-- The same per cell: this is the second part of Corollary 9.3(a). -/
theorem exists_atom_of_open_cell (hd : 0 < d) (hW : IsPotential W) {g : Geom}
    (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) (hWg : g.Invariant W) (h : ContainsOpen W) :
    ∃ a, 0 < liouville g W {z | z ∈ closedPts W ∧ action W z = a} := by
  obtain ⟨a, ha⟩ := exists_atom_of_open hd hW h
  refine ⟨a, pos_iff_ne_zero.2 fun h0 => ha.ne' ?_⟩
  exact liouvilleOn_null_of_liouville_null hW hg hWg (invariant_action hW hWg a) h0

end NextOrder.Dyn
