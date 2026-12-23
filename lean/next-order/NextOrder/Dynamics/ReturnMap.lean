module

public import NextOrder.Dynamics.Density

/-!
# Lemma 4.2: the return map

(1) `σ`-almost every `z ∈ 𝒵` has a smooth return time (`HasReturnTime`): countably many local return
functions, and almost every point of a set is a point of density.  (2) At such a point the equation
`Φ^{ϑ(z')}(z') = z'` can be differentiated in the directions of `ker dH(z)`; with symplecticity this
gives `dΦ^τ(z) = exp(X_Q)`, `Q = ℓ m + (c/2) ℓ²`.  (3) `Q` is determined by `dΦ^τ(z)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-! ### The flow of `Q = ℓ m + (c/2) ℓ²` -/

theorem quadField_apply (l m : Phase d) (c : ℝ) (v : Phase d) : quadField l m c v =
    pair m v • hamVec l + pair l v • hamVec m + c • pair l v • hamVec l := by
  simp only [quadField, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem pair_add (a v w : Phase d) : pair a (v + w) = pair a v + pair a w := by
  rw [← omega_hamVec, omega_add_right, omega_hamVec, omega_hamVec]

theorem pair_smul (a v : Phase d) (c : ℝ) : pair a (c • v) = c * pair a v := by
  rw [← omega_hamVec, omega_smul_right, omega_hamVec]

theorem pair_hamVec_self (a : Phase d) : pair a (hamVec a) = 0 := by
  rw [← omega_hamVec, omega_self]

theorem pair_hamVec_antisymm (a b : Phase d) : pair a (hamVec b) = -pair b (hamVec a) := by
  rw [← omega_hamVec, omega_antisymm, omega_hamVec]

/-- `X_Q² = 0` if `{ℓ,m} = 0`. -/
theorem quadField_quadField {l m : Phase d} (h : pair l (hamVec m) = 0) (c : ℝ) (v : Phase d) :
    quadField l m c (quadField l m c v) = 0 := by
  have h' : pair m (hamVec l) = 0 := by rw [pair_hamVec_antisymm, h, neg_zero]
  have h1 : pair l (quadField l m c v) = 0 := by
    rw [quadField_apply, pair_add, pair_add, pair_smul, pair_smul, pair_smul, pair_smul, h,
      pair_hamVec_self]
    ring
  have h2 : pair m (quadField l m c v) = 0 := by
    rw [quadField_apply, pair_add, pair_add, pair_smul, pair_smul, pair_smul, pair_smul, h',
      pair_hamVec_self]
    ring
  rw [quadField_apply, h1, h2]
  simp

/-- The exponential of a nilpotent element of order two. -/
theorem exp_of_sq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {x : A}
    (h : x ^ 2 = 0) : NormedSpace.exp x = 1 + x := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  simp only
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => ?_]
  · simp [Finset.sum_range_succ]
  · have h2 : 2 ≤ n := by simpa [Nat.succ_le_iff] using hn
    rw [← Nat.sub_add_cancel h2, pow_add, h, mul_zero, smul_zero]

/-- The same for linear maps. -/
theorem exp_smul_of_comp_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : E →L[ℝ] E} (h : ∀ v, x (x v) = 0) (s : ℝ) :
    NormedSpace.exp (s • x) = 1 + s • x := by
  refine exp_of_sq_zero ?_
  have h1 : x * x = 0 := ContinuousLinearMap.ext h
  rw [smul_pow, pow_two x, h1, smul_zero]

/-- `exp(s X_Q) = 1 + s X_Q` if `{ℓ,m} = 0`. -/
theorem quadFlow_eq {l m : Phase d} (h : pair l (hamVec m) = 0) (c s : ℝ) :
    quadFlow l m c s = 1 + s • quadField l m c :=
  exp_smul_of_comp_self (quadField_quadField h c) s

/-- `Ω(X_Q(v), v) = 2 Q(v)`. -/
theorem omega_quadField (l m : Phase d) (c : ℝ) (v : Phase d) :
    omega (quadField l m c v) v = 2 * (pair l v * pair m v + c / 2 * pair l v ^ 2) := by
  rw [quadField_apply, omega_add_left, omega_add_left, omega_smul_left, omega_smul_left,
    omega_smul_left, omega_smul_left, omega_hamVec, omega_hamVec]
  ring

/-- Part (3) of Lemma 4.2: `Q` is determined by the return map. -/
theorem returnForm_unique_of_isReturnForm {z m m' : Phase d} {c c' : ℝ} (h : IsReturnForm W z m c)
    (h' : IsReturnForm W z m' c') (v : Phase d) :
    pair (dH W z) v * pair m v + c / 2 * pair (dH W z) v ^ 2 =
      pair (dH W z) v * pair m' v + c' / 2 * pair (dH W z) v ^ 2 := by
  have h1 := h.monodromy.symm.trans h'.monodromy
  rw [quadFlow_eq h.commute, quadFlow_eq h'.commute, one_smul, one_smul] at h1
  have h2 : quadField (dH W z) m c v = quadField (dH W z) m' c' v :=
    congrArg (fun L : Phase d →L[ℝ] Phase d => L v) (add_left_cancel h1)
  have h3 := omega_quadField (dH W z) m c v
  rw [h2, omega_quadField] at h3
  linarith

/-! ### Part (2) -/

/-- If `Φ^{ϑ(z')}(z') = z'` holds on a set that has `σ`-density `1` at `z ∈ 𝒵`, `ϑ(z) = τ(z)`, then
`dΦ^τ(z)a = a - dϑ(z)a · X_H(z)` for all `a` in the kernel of `dH(z)`. -/
theorem monodromy_on_tangent (hd : 0 < d) (hW : IsPotential W) {z : Phase d}
    (hz : z ∈ closedPts W) {θ : Phase d → ℝ} (hθ : DifferentiableAt ℝ θ z)
    (hθz : θ z = period W z) {S : Set (Phase d)} (hSm : MeasurableSet S)
    (hS : ∀ z' ∈ S, flow W (θ z') z' = z') (hdens : IsSigmaDense W S z) (a : Phase d)
    (ha : omega (hamField W z) a = 0) :
    fderiv ℝ (flow W (period W z)) z a = a - fderiv ℝ θ z a • hamField W z := by
  have hvol : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hzz := shellMap_of_mem_shell hz.1
  obtain ⟨P, hP, -, -, hPs⟩ :=
    exists_hasFDerivAt_shellMap hW (snd_ne_zero_of_mem_shell hW.pos hz.1)
  have hG := hasFDerivAt_returnMap hW hP (θ := θ) (by rwa [hzz])
  rw [hzz] at hG hPs
  have hτ := (period_spec hW hz).2
  have h1 := fderiv_eq_zero_of_density volume (tendsto_volume_cone hd hW hSm hz.1 hdens)
    (hG.sub hP) (by simp [hzz, hθz, hτ]) (fun s hs => by
      simp only [Pi.sub_apply]
      rw [hS _ hs, sub_self])
  obtain ⟨w, rfl⟩ := hPs a ha
  have h2 := congrArg (fun L : Phase d →L[ℝ] Phase d => L w) h1
  rw [hθz, hτ] at h2
  have h3 : fderiv ℝ θ z (P w) • hamField W z + fderiv ℝ (flow W (period W z)) z (P w) - P w = 0 :=
    h2
  rw [eq_sub_iff_add_eq, add_comm]
  exact sub_eq_zero.1 h3

/-- The set of the points near `z` at which `ϑ` is a return time is Borel. -/
theorem measurableSet_return (hW : IsPotential W) {O : Set (Phase d)} (hO : IsOpen O)
    {θ : Phase d → ℝ} (hθ : ContinuousOn θ O) :
    MeasurableSet {z' | z' ∈ O ∧ flow W (θ z') z' = z'} := by
  have hc : ContinuousOn (fun z' => flow W (θ z') z' - z') O :=
    (hW.isGlobalFlow.cont.comp_continuousOn (hθ.prodMk continuousOn_id)).sub continuousOn_id
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hc {0} isClosed_singleton
  have : {z' | z' ∈ O ∧ flow W (θ z') z' = z'} =
      (fun z' => flow W (θ z') z' - z') ⁻¹' {0} ∩ O := by
    ext z'
    simp [sub_eq_zero, and_comm]
  rw [this, hu']
  exact hu.measurableSet.inter hO.measurableSet

/-- The normal form of the return map: `dΦ^τ(z)v = v + Ω(Y,v) X + Ω(X,v) Y` with `Ω(X,Y) = 0`, where
`X = (2p, ∇W(x))` is the Hamiltonian vector field at `z = (x,p)`. -/
theorem exists_normalForm (hd : 0 < d) (hW : IsPotential W) {z : Phase d}
    (hz : z ∈ closedPts W) (h : HasReturnTime W z) :
    ∃ Y : Phase d, omega (hamField W z) Y = 0 ∧ ∀ v, fderiv ℝ (flow W (period W z)) z v =
      v + omega Y v • hamField W z + omega (hamField W z) v • Y := by
  obtain ⟨O, θ, hO, hzO, hθ, hθz, hdens⟩ := h
  have hX := hamField_ne_zero hW.pos hz.1
  have hτ := (period_spec hW hz).2
  have hMX := fderiv_flow_field hW.isGlobalFlow hW.contDiff_field_one (period W z) z
  rw [hτ] at hMX
  exact normalForm (isSympl_linFlow hW (period W z) z) hX hMX (fderiv ℝ θ z)
    fun a ha => monodromy_on_tangent hd hW hz
      ((hθ.contDiffAt (hO.mem_nhds hzO)).differentiableAt (by simp)) hθz
      (measurableSet_return hW hO hθ.continuousOn) (fun z' hz' => hz'.2) hdens a ha

/-- **Part (2) of Lemma 4.2.** -/
theorem exists_isReturnForm (hd : 0 < d) (hW : IsPotential W) {z : Phase d}
    (hz : z ∈ closedPts W) (h : HasReturnTime W z) :
    ∃ (m : Phase d) (c : ℝ), IsReturnForm W z m c := by
  obtain ⟨Y, hY, hM⟩ := exists_normalForm hd hW hz h
  have hmY : hamVec ((-Y.2, Y.1) : Phase d) = Y := by simp [hamVec]
  have hc : pair (dH W z) (hamVec ((-Y.2, Y.1) : Phase d)) = 0 := by
    rw [hmY, ← omega_hamField, hY]
  refine ⟨(-Y.2, Y.1), 0, hc, ?_⟩
  rw [quadFlow_eq hc]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [hM v]
  have e1 : pair ((-Y.2, Y.1) : Phase d) v = omega Y v := by rw [← omega_hamVec, hmY]
  have e2 : (1 + (1 : ℝ) • quadField (dH W z) (-Y.2, Y.1) 0) v =
      v + quadField (dH W z) (-Y.2, Y.1) 0 v := by
    rw [one_smul]; rfl
  rw [e2, quadField_apply, e1, hmY, hamVec_dH, ← omega_hamField, zero_smul, add_zero, add_assoc]

/-! ### Part (1) -/

/-- **Part (1) of Lemma 4.2**, over all positions. -/
theorem ae_hasReturnTime (hW : IsPotential W) :
    ∀ᵐ z ∂liouvilleOn W univ, z ∈ closedPts W → HasReturnTime W z := by
  obtain ⟨ι, _, U, θ, hU, hcov⟩ := exists_return_functions (n := ∞) (by simp) hW hW.smooth
  have key : ∀ i, ∀ᵐ z ∂liouvilleOn W univ, z ∈ {z' | z' ∈ U i ∧ flow W (θ i z') z' = z'} →
      IsSigmaDense W {z' | z' ∈ U i ∧ flow W (θ i z') z' = z'} z := fun i =>
    ae_isSigmaDense hW (measurableSet_return hW (hU i).1 (hU i).2.continuousOn)
  filter_upwards [ae_all_iff.2 key] with z hz hzc
  have hτ := (period_spec hW hzc).2
  obtain ⟨i, hi, hit⟩ := hcov z (period W z) (by rw [hτ])
    (by rw [hτ]; exact snd_ne_zero_of_mem_shell hW.pos hzc.1)
  exact ⟨U i, θ i, (hU i).1, hi, (hU i).2, hit, hz i ⟨hi, by rw [hit, hτ]⟩⟩

theorem ae_liouville_of_ae (hW : IsPotential W) (g : Geom) {p : Phase d → Prop}
    (h : ∀ᵐ z ∂liouvilleOn W univ, p z) : ∀ᵐ z ∂liouville g W, p z := by
  rw [liouville, liouvilleOn_eq_restrict hW.continuous.measurable (measurableSet_cell g)]
  exact ae_restrict_of_ae h

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- **Lemma 4.2**: the proposition `ReturnMap` of the statement file. -/
theorem returnMap : ReturnMap := by
  intro d hd g ρ h
  have hW := isPotential_of_inClass h
  exact ⟨ae_liouville_of_ae hW g (ae_hasReturnTime hW),
    fun z hz hr => exists_isReturnForm (by omega) hW hz hr,
    fun z _ m m' c c' h1 h2 v => returnForm_unique_of_isReturnForm h1 h2 v⟩

end NextOrder
