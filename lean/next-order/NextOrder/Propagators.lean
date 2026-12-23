module

public import NextOrder.Propagators.Generators

/-!
# Existence of the propagators in the definition of the sign exponent

`SignExponentMetaplectic` (Section 14 of the statement file) is a statement about all propagators
`K`, `E` in the sense of `IsPropagator`.  This file proves that they exist, and that there is only
one of each:

* `existsUnique_propagator_linearised`: for every potential `W` (`IsPotential`) and every point `z`
  of phase space, the propagator of `-Δ - ½ y·W''(q_t)y`; `existsUnique_propagator_potential` is the
  case `W = potential ρ` for the densities of the class;
* `existsUnique_propagator_quantQuad`: for all `ℓ`, `m` with `{ℓ,m} = 0` and all real `c`, the
  propagator `e^{-isQ̂}` of the Weyl quantisation of `Q = ℓm + (c/2)ℓ²`;
* `signExponent_exists`: for almost every closed orbit there are `m`, `c`, `K`, `E` as in (4.6), and
  `K(τ) = (-1)^μ E(1)`.

The proof.  The Gaussians `e^{iη·y - |y|²/2}` span a dense subspace of `L²`.  The solutions with
these initial values at a time `t₀` are the explicit Gaussians along the path of symplectic maps
`s ↦ dΦ^s(Φ^{t₀}(z))`, or `s ↦ exp(sX_Q)`, with `s = t - t₀`.  The operators are symmetric on
Schwartz functions, so scalar products of solutions are constant, and `Propagators/Abstract.lean`
gives the unitary operators.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Matrix
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Propagators

/-! ## 1. The propagator of the linearised flow -/

/-- The equation of (4.5) has solutions in the Schwartz space through every Gaussian `gau0 η` at
every time `t₀`: the Gaussians along the linearised flow at the point `Φ^{t₀}(z)`. -/
theorem exists_isSolution_linearised {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) (t₀ : ℝ)
    (η : Pos d) : ∃ G : ℝ → 𝓢(Pos d, ℂ),
      IsSolution (emb d) (fun t φ => emb d (linGenS W z t φ)) G ∧ G t₀ = gau0 η := by
  have hr := Dyn.isRootAlong_linFlow hW (flow W t₀ z)
  refine ⟨_, (isSolution_linFlow hW (flow W t₀ z) hr η).shift (t₀ := t₀) fun t => ?_, ?_⟩
  · rw [linGenS, linGenS, ← (Dyn.IsPotential.isGlobalFlow hW).add, sub_add_cancel]
  · rw [sub_self]
    exact (Ret.isQuadPath_linFlow hW (flow W t₀ z) hr).zero η

/-- **The propagator of (4.5) exists and is unique**, for every potential and every point `z`. -/
theorem existsUnique_propagator_linearised {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) :
    ∃! K : ℝ → (Lp ℂ 2 (volume : Measure (Pos d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Pos d))),
      IsPropagator (linearisedGenerator W z) K := by
  obtain ⟨K, hK⟩ := exists_isPropagator (linGenS W z) (linGenS_coe hW z) (symmOn_linGenS hW z)
    (linGenS_bound hW z) (exists_isSolution_linearised hW z)
  exact ⟨K, hK, fun K' hK' => isPropagator_unique (linGenS W z) (linGenS_coe hW z)
    (exists_isSolution_linearised hW z 0) hK' hK⟩

/-- The propagator of (4.5) exists and is unique, for the densities of the class, in every
dimension. -/
theorem existsUnique_propagator_potential {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ)
    (z : Phase d) :
    ∃! K : ℝ → (Lp ℂ 2 (volume : Measure (Pos d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Pos d))),
      IsPropagator (linearisedGenerator (potential ρ) z) K :=
  existsUnique_propagator_linearised (Dyn.isPotential_of_inClass h) z

/-! ## 2. The propagator of `Q = ℓm + (c/2)ℓ²` -/

/-- The field `X_Q` is antisymmetric for the symplectic form. -/
theorem omega_quadField_left (l m : Phase d) (c : ℝ) (u v : Phase d) :
    omega (quadField l m c u) v = -omega u (quadField l m c v) := by
  have h : ∀ u v, omega (quadField l m c u) v =
      pair m u * pair l v + pair l u * pair m v + c * (pair l u * pair l v) := fun u v => by
    rw [Dyn.quadField_apply, Dyn.omega_add_left, Dyn.omega_add_left, Dyn.omega_smul_left,
      Dyn.omega_smul_left, Dyn.omega_smul_left, Dyn.omega_smul_left, Dyn.omega_hamVec,
      Dyn.omega_hamVec]
  rw [Dyn.omega_antisymm u, neg_neg, h, h]
  ring

/-- `exp(sX_Q)` is symplectic, if `{ℓ,m} = 0`. -/
theorem isSympl_quadFlow {l m : Phase d} (h : pair l (hamVec m) = 0) (c s : ℝ) :
    IsSympl (quadFlow l m c s) := fun u v => by
  have h1 : omega (quadField l m c u) (quadField l m c v) = 0 := by
    rw [omega_quadField_left, Dyn.quadField_quadField h]
    simp [omega]
  have e : ∀ u, quadFlow l m c s u = u + s • quadField l m c u := fun u => by
    rw [Dyn.quadFlow_eq h]; rfl
  rw [e, e, Dyn.omega_add_left, Dyn.omega_add_right, Dyn.omega_add_right, Dyn.omega_smul_left,
    Dyn.omega_smul_left, Dyn.omega_smul_right, Dyn.omega_smul_right, h1, omega_quadField_left]
  ring

theorem hasDerivAt_quadFlow {l m : Phase d} (h : pair l (hamVec m) = 0) (c t : ℝ) :
    HasDerivAt (quadFlow l m c) ((quadField l m c).comp (quadFlow l m c t)) t := by
  set X := quadField l m c with hX
  have e : quadFlow l m c = fun s => 1 + s • X := funext (Dyn.quadFlow_eq h c)
  have h1 : X.comp (1 + t • X) = X := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : X (X v) = 0 := Dyn.quadField_quadField h c v
    change X (v + t • X v) = X v
    rw [map_add, map_smul, h2, smul_zero, add_zero]
  have h3 := ((hasDerivAt_id t).smul_const X).const_add (1 : Phase d →L[ℝ] Phase d)
  rw [e]
  refine h3.congr_deriv ?_
  rw [h1, one_smul]

/-- The path `s ↦ exp(sX_Q)` with the quadratic form `Q`, for all `ℓ`, `m` with `{ℓ,m} = 0`. -/
theorem exists_isQuadPath_quadFlow {l m : Phase d} (h : pair l (hamVec m) = 0) (c : ℝ) :
    ∃ r, Ret.IsQuadPath (quadFlow l m c) (fun _ => quadField l m c) r
      (fun _ => Ret.quadMat l.2 m.2 l.2 m.2 c) (fun _ => Ret.quadMat l.2 m.2 l.1 m.1 c)
      (fun _ => Ret.quadMat l.1 m.1 l.1 m.1 c) := by
  have hc : Continuous (quadFlow l m c) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_quadFlow h c t).continuousAt
  have h0 : quadFlow l m c 0 = 1 := by
    rw [Dyn.quadFlow_eq h]
    exact ContinuousLinearMap.ext fun v => by simp
  obtain ⟨r, hr⟩ := Ret.exists_isRootAlong (hasDerivAt_quadFlow h c)
    (continuous_const.clm_comp hc) h0 (isSympl_quadFlow h c)
  refine ⟨r, hasDerivAt_quadFlow h c, continuous_const, h0, isSympl_quadFlow h c, hr,
    continuous_const, continuous_const, continuous_const, fun _ => Ret.quadMat_transpose _ _ _ _ _,
    fun _ => Ret.quadMat_conj _ _ _ _ _, fun _ => Ret.quadMat_conj _ _ _ _ _, fun t v => ?_,
    fun t v => ?_⟩
  · rw [Dyn.quadField_apply, Ret.quadMat_mulVec, Ret.quadMat_mulVec]
    simp only [hamVec, pair, Prod.fst_add, Prod.smul_fst, Ret.cv_add, Ret.cv_smul,
      Ret.cv_dotProduct_cv]
    push_cast
    module
  · rw [Dyn.quadField_apply, Ret.quadMat_transpose, Ret.quadMat_mulVec, Ret.quadMat_mulVec]
    simp only [hamVec, pair, Prod.snd_add, Prod.smul_snd, Ret.cv_add, Ret.cv_smul, Ret.cv_neg,
      Ret.cv_dotProduct_cv]
    push_cast
    module

/-- The Gaussians along `s ↦ exp(sX_Q)` solve `G' = -iQ̂G`. -/
theorem hasDerivAt_pathGau_quadFlow {l m : Phase d} (h : pair l (hamVec m) = 0) (c : ℝ) {r : ℝ → ℂ}
    (hp : Ret.IsQuadPath (quadFlow l m c) (fun _ => quadField l m c) r
      (fun _ => Ret.quadMat l.2 m.2 l.2 m.2 c) (fun _ => Ret.quadMat l.2 m.2 l.1 m.1 c)
      (fun _ => Ret.quadMat l.1 m.1 l.1 m.1 c)) (η : Pos d) (t : ℝ) (y : Pos d) :
    HasDerivAt (fun s => Ret.pathGau (quadFlow l m c) r η s y)
      (-I * quantQuad l m c (Ret.pathGau (quadFlow l m c) r η t) y) t := by
  refine (hp.hasDerivAt_apply η y t).congr_deriv ?_
  have hL := (hp.sympl t).isLagr
  rw [hp.coe, Ret.quantQuad_gau hL]
  set Z := cornerR (quadFlow l m c t) * (cornerP (quadFlow l m c t))⁻¹ with hZ
  have hZs : Zᵀ = Z := hL.symm_gamma
  have e1 : cv m.2 ⬝ᵥ Z *ᵥ cv l.2 = cv l.2 ⬝ᵥ Z *ᵥ cv m.2 := by
    rw [Ret.dotProduct_mulVec_comm, hZs]
  have e2 : cv m.2 ⬝ᵥ cv l.1 = cv m.1 ⬝ᵥ cv l.2 := by
    simp only [pair, hamVec, inner_neg_right] at h
    rw [Ret.cv_dotProduct_cv, Ret.cv_dotProduct_cv, real_inner_comm, real_inner_comm l.2]
    exact_mod_cast (by linarith : ⟪l.1, m.2⟫_ℝ = ⟪l.2, m.1⟫_ℝ)
  have e3 : Z *ᵥ cv y + ((1 : ℝ) : ℂ) • ((cornerP (quadFlow l m c t))⁻¹)ᵀ *ᵥ cv η =
      Ret.gvec (cornerP (quadFlow l m c t)) (cornerR (quadFlow l m c t)) η y := by
    rw [Complex.ofReal_one, one_smul, Ret.gvec]
  rw [Ret.gauQ, e3]
  set g := Ret.gvec (cornerP (quadFlow l m c t)) (cornerR (quadFlow l m c t)) η y
  rw [Matrix.trace_add, Ret.trace_quadMat, Ret.trace_quadMat_mul, Ret.quadMat_mulVec,
    Ret.quadMat_mulVec, Ret.quadMat_mulVec, e1, dotProduct_comm (cv l.1) (cv m.2), e2]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (cv y),
    add_dotProduct, smul_dotProduct, dotProduct_comm (cv _) g, Complex.ofReal_one]
  linear_combination (-((cv m.1 ⬝ᵥ cv l.2 + cv l.2 ⬝ᵥ Z *ᵥ cv m.2) +
    (c / 2) * (cv l.1 ⬝ᵥ cv l.2 + cv l.2 ⬝ᵥ Z *ᵥ cv l.2)) *
      gau (r t) (cornerP (quadFlow l m c t)) (cornerR (quadFlow l m c t)) η y) * I_sq

/-- The equation `G' = -iQ̂G` has solutions in the Schwartz space through every Gaussian `gau0 η` at
every time `t₀`. -/
theorem exists_isSolution_quantQuad {l m : Phase d} (h : pair l (hamVec m) = 0) (c t₀ : ℝ)
    (η : Pos d) : ∃ G : ℝ → 𝓢(Pos d, ℂ),
      IsSolution (emb d) (fun _ φ => emb d (quantQuadS l m c φ)) G ∧ G t₀ = gau0 η := by
  obtain ⟨r, hp⟩ := exists_isQuadPath_quadFlow h c
  have h1 := isSolution_pathGau hp η (𝒜 := fun _ φ => quantQuad l m c φ) (fun _ => quantQuadS l m c)
    (fun _ => quantQuadS_coe l m c) (hasDerivAt_pathGau_quadFlow h c hp η)
  refine ⟨_, h1.shift (t₀ := t₀) (b := fun _ => quantQuadS l m c) fun t => rfl, ?_⟩
  rw [sub_self]
  exact hp.zero η

/-- **The propagator `e^{-isQ̂}` exists and is unique**, `Q = ℓm + (c/2)ℓ²`, for all `ℓ`, `m` with
`{ℓ,m} = 0` and all real `c`. -/
theorem existsUnique_propagator_quantQuad {l m : Phase d} (h : pair l (hamVec m) = 0) (c : ℝ) :
    ∃! E : ℝ → (Lp ℂ 2 (volume : Measure (Pos d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Pos d))),
      IsPropagator (fun _ φ => quantQuad l m c φ) E := by
  obtain ⟨E, hE⟩ := exists_isPropagator (𝒜 := fun _ φ => quantQuad l m c φ)
    (fun _ => quantQuadS l m c) (fun _ => quantQuadS_coe l m c) (fun _ => symmOn_quantQuadS h c)
    (fun φ t => ⟨_, .of_forall fun _ => le_rfl⟩) (exists_isSolution_quantQuad h c)
  exact ⟨E, hE, fun E' hE' => isPropagator_unique (fun _ => quantQuadS l m c)
    (fun _ => quantQuadS_coe l m c) (exists_isSolution_quantQuad h c 0) hE' hE⟩

/-! ## 3. The sign exponent -/

/-- **(4.6), with existence.**  For `σ`-almost every `z ∈ 𝒵` there are `(m,c)` with (4.4), the
propagator `K` of (4.5) and the propagator `E(s) = e^{-isQ̂}`, and `K(τ) = (-1)^{μ(z)} E(1)`. -/
theorem signExponent_exists (hd : 2 ≤ d) {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) :
    ∀ᵐ z ∂liouville g (potential ρ), z ∈ closedPts (potential ρ) →
      ∃ (m : Phase d) (c : ℝ)
        (K E : ℝ → (Lp ℂ 2 (volume : Measure (Pos d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Pos d)))),
        IsReturnForm (potential ρ) z m c ∧
        IsPropagator (linearisedGenerator (potential ρ) z) K ∧
        IsPropagator (fun _ φ => quantQuad (dH (potential ρ) z) m c φ) E ∧
        ∀ u, K (period (potential ρ) z) u = ((-1 : ℂ) ^ signExp (potential ρ) z) • E 1 u := by
  have hW := Dyn.isPotential_of_inClass h
  filter_upwards [Dyn.ae_liouville_of_ae hW g (Dyn.goodReturn_ae hd hW),
    Dyn.signExponentMetaplectic d hd g ρ h] with z hz h1 hzc
  obtain ⟨m, c, hm⟩ := (hz hzc).isReturnForm
  obtain ⟨K, hK, -⟩ := existsUnique_propagator_linearised hW z
  obtain ⟨E, hE, -⟩ := existsUnique_propagator_quantQuad hm.commute c
  exact ⟨m, c, K, E, hm, hK, hE, h1 hzc m c hm K E hK hE⟩

end Propagators

end NextOrder
