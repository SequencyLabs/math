module

public import NextOrder.Stub.R1
public import NextOrder.Stub.R4
public import NextOrder.Stub.D1

/-!
# The sign exponent and metaplectic operators

Node META (items 1 to 3) of `notes/plan/RETURNS.md`.  The paper defines the sign exponent by (4.6),
`K₀(τ) = (-1)^μ e^{-iQ̂}`, where `K₀(t)` is the propagator of `-Δ - ½ y·W''(q_t)y` and `e^{-isQ̂}`
the one of the Weyl quantisation of `Q = ℓm + (c/2)ℓ²`.  `Dyn.signExponentMetaplectic` proves that
the elementary definition `signExp` of the statement file satisfies this for all propagators in the
sense of `IsPropagator`.  **The existence of these propagators is proved in `NextOrder/Propagators.lean`.**

1. `propagator_eq`: if Schwartz functions `G(t)` solve `G' = -i𝒜(t)G` in `L²` and `U` is a
   propagator, then `U(t)G(0) = G(t)`.  The scalar products `⟨G(t), U(t)u⟩` are constant and `U(t)`
   is unitary; the symmetry of `𝒜(t)` is not needed.
2. `IsQuadPath.propagator`: along a path of symplectic maps, the flow of real quadratic forms, the
   explicit Gaussians `gau` are such solutions.  `propagator_linearised` is the case `K₀`,
   `propagator_returnForm` the case `e^{-isQ̂}`; `quantQuad_gau` is the action of `Q̂` on a
   Gaussian.
3. `dense_span_gau0`: the Gaussians `e^{iη·y - |y|²/2}` span a dense subspace.  At the ends of the
   two paths the matrices are equal and the two square roots differ by `(-1)^μ`
   (`Dyn.signExp_roots`), so `K₀(τ) = (-1)^μ e^{-iQ̂}` on this subspace, hence on `L²`
   (`propagator_period`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology Matrix
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Ret

/-! ## 1. A strong solution determines the propagator -/

/-- The product rule for `⟨G(s), U(s)⟩`, if `G` is differentiable, `U` is only continuous, and
`⟨G(t), U(s)⟩` is differentiable in `s`. -/
theorem hasDerivAt_inner_of_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {G U : ℝ → E} {G' : E} {c : ℂ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hU : ContinuousAt U t)
    (hw : HasDerivAt (fun s => ⟪G t, U s⟫_ℂ) c t) :
    HasDerivAt (fun s => ⟪G s, U s⟫_ℂ) (⟪G', U t⟫_ℂ + c) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hG hw ⊢
  refine ((hG.inner (hU.tendsto.mono_left nhdsWithin_le_nhds)).add hw).congr fun s => ?_
  have e : ⟪slope G t s, U s⟫_ℂ = (s - t)⁻¹ • ⟪G s - G t, U s⟫_ℂ := by
    rw [slope, vsub_eq_sub, ← algebraMap_smul ℂ (s - t)⁻¹ (G s - G t), inner_smul_left,
      Complex.coe_algebraMap, Complex.conj_ofReal, Complex.real_smul]
  rw [e, slope, slope, vsub_eq_sub, vsub_eq_sub, ← smul_add, inner_sub_left, sub_add_sub_cancel]

/-- If the Schwartz functions `G(t)` solve `G' = -i𝒜(t)G` in `L²`, and `U` is a propagator of
`𝒜(t)`, then `U(t)G(0) = G(t)`: the scalar products `⟨G(t), U(t)u⟩` are constant, and `U(t)` is
unitary. -/
theorem propagator_eq {A : ℝ → 𝓢(Pos d, ℂ) → Pos d → ℂ} {U : ℝ → (L2 d ≃ₗᵢ[ℂ] L2 d)}
    (hU : IsPropagator A U) {G : ℝ → 𝓢(Pos d, ℂ)} {G' : ℝ → L2 d}
    (hG : ∀ t, HasDerivAt (fun s => (G s).toLp 2 (volume : Measure (Pos d))) (G' t) t)
    (hA : ∀ t, G' t =ᵐ[volume] fun y => -I * A t (G t) y) (t : ℝ) :
    U t ((G 0).toLp 2) = (G t).toLp 2 := by
  have h0 : ∀ (φ : 𝓢(Pos d, ℂ)) (v : L2 d),
      ⟪φ.toLp 2 (volume : Measure (Pos d)), v⟫_ℂ = ∫ y, conj (φ y) * v y := fun φ v => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp two_ne_zero volume] with y hy
    rw [hy, RCLike.inner_apply, mul_comm]
  have h1 : ∀ (u : L2 d) (t : ℝ),
      HasDerivAt (fun s => ⟪(G s).toLp 2 (volume : Measure (Pos d)), U s u⟫_ℂ) 0 t := fun u t => by
    have h2 := hU.schrodinger (G t) u t
    simp only [← h0] at h2
    have h3 := hasDerivAt_inner_of_weak (hG t) (hU.continuous u).continuousAt h2
    refine h3.congr_deriv ?_
    have e : ⟪G' t, U t u⟫_ℂ = I * ∫ y, conj (A t (G t) y) * U t u y := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hA t] with y hy
      rw [hy, RCLike.inner_apply, map_mul, map_neg, Complex.conj_I]
      ring
    rw [e]; ring
  refine ext_inner_right ℂ fun v => ?_
  obtain ⟨u, rfl⟩ := (U t).surjective v
  rw [LinearIsometryEquiv.inner_map_map]
  have h4 := is_const_of_deriv_eq_zero (fun t => (h1 u t).differentiableAt)
    (fun t => (h1 u t).deriv) 0 t
  simpa only [hU.zero] using h4

/-! ## 2. The Gaussians `e^{iη·y - |y|²/2}` span a dense subspace -/

/-- An integrable function whose Fourier transform vanishes is zero almost everywhere. -/
theorem ae_eq_zero_of_fourier_eq_zero {f : Pos d → ℂ} (hf : Integrable f)
    (h : ∀ ζ, 𝓕 f ζ = 0) : f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hg hgs => ?_
  set ψ : 𝓢(Pos d, ℂ) := (hgs.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg) with hψ
  have e : ∀ x, ψ x = (g x : ℂ) := fun x => rfl
  have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Pos d))
    Real.continuous_fourierChar continuous_inner hf
    ((𝓕⁻ ψ : 𝓢(Pos d, ℂ)).integrable (μ := volume))
  have h2 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Pos d)).flip
      ((𝓕⁻ ψ : 𝓢(Pos d, ℂ)) : Pos d → ℂ) x = ψ x := fun x => by
    have h3 : (𝓕 (𝓕⁻ ψ : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ)) x = ψ x := by
      rw [fourier_fourierInv_eq]
    rw [SchwartzMap.fourier_coe] at h3
    simpa using! h3
  have h4 : ∀ ζ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Pos d)) f ζ = 0 := h
  simp only [h2, h4, zero_smul, integral_zero, e] at h1
  rw [h1]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [Complex.real_smul, smul_eq_mul, mul_comm])

/-- The functions `e^{iη·y - |y|²/2}`, `η ∈ ℝ^d`, span a dense subspace of `L²`. -/
theorem dense_span_gau0 (d : ℕ) :
    Dense (Submodule.span ℂ (range fun η : Pos d => (gau0 η).toLp 2 (volume : Measure (Pos d))) :
      Set (L2 d)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  have h1 : ∀ η : Pos d, ⟪(gau0 η).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ = 0 := fun η =>
    (Submodule.mem_orthogonal _ _).1 hu _ (Submodule.subset_span ⟨η, rfl⟩)
  set f : Pos d → ℂ := fun y => conj (gau0 (0 : Pos d) y) * u y with hf
  have hfi : Integrable f := by
    have h2 := L2.integrable_inner (𝕜 := ℂ) ((gau0 (0 : Pos d)).toLp 2 volume) u
    refine h2.congr ?_
    filter_upwards [(gau0 (0 : Pos d)).coeFn_toLp two_ne_zero volume] with y hy
    rw [hy, RCLike.inner_apply, mul_comm]
  have h3 : ∀ ζ, 𝓕 f ζ = 0 := fun ζ => by
    rw [← h1 ((2 * Real.pi) • ζ), L2.inner_def, Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [(gau0 ((2 * Real.pi) • ζ)).coeFn_toLp two_ne_zero volume] with y hy
    rw [hy, RCLike.inner_apply, hf]
    simp only [gau0_apply, ← Complex.exp_conj, smul_eq_mul]
    rw [mul_comm (u y), ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_zero_left,
      inner_smul_left, conj_trivial, real_inner_comm y ζ]
    push_cast; ring
  have h5 := ae_eq_zero_of_fourier_eq_zero hfi h3
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [h5] with y hy
  have h6 : conj (gau0 (0 : Pos d) y) ≠ 0 := by
    rw [gau0_apply]; simp
  exact (mul_eq_zero.1 hy).resolve_left h6

/-! ## 3. The Gaussian along a path of symplectic maps, in `L²` -/

/-- The polynomial in `y` by which the Gaussian is multiplied when it is differentiated in the time
(`hasDerivAt_gau`), with `Z = RP⁻¹`, `K = P⁻¹`, made homogeneous of degree two in `(σ,y)`:
`-½σ² tr(B+AZ) - (i/2) y·Cy - i g·By - (i/2) g·Ag`, `g = Zy + σKᵀη`. -/
def gauQ (A B C Z K : CMat d) (η : Pos d) (σ : ℝ) (y : Pos d) : ℂ :=
  -(1 / 2) * (σ : ℂ) ^ 2 * (B + A * Z).trace - I / 2 * (cv y ⬝ᵥ C *ᵥ cv y)
    - I * ((Z *ᵥ cv y + (σ : ℂ) • Kᵀ *ᵥ cv η) ⬝ᵥ B *ᵥ cv y)
    - I / 2 * ((Z *ᵥ cv y + (σ : ℂ) • Kᵀ *ᵥ cv η) ⬝ᵥ A *ᵥ (Z *ᵥ cv y + (σ : ℂ) • Kᵀ *ᵥ cv η))

/-- Homogeneity. -/
theorem gauQ_smul (A B C Z K : CMat d) (η : Pos d) (a σ : ℝ) (y : Pos d) :
    gauQ A B C Z K η (a * σ) (a • y) = (a : ℂ) ^ 2 * gauQ A B C Z K η σ y := by
  have e : Z *ᵥ cv (a • y) + ((a * σ : ℝ) : ℂ) • Kᵀ *ᵥ cv η =
      (a : ℂ) • (Z *ᵥ cv y + (σ : ℂ) • Kᵀ *ᵥ cv η) := by
    rw [cv_smul, Matrix.mulVec_smul, smul_add, smul_smul, Complex.ofReal_mul]
  rw [gauQ, gauQ, e]
  simp only [cv_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast; ring

theorem continuous_gauQ {X : Type*} [TopologicalSpace X] {A B C Z K : X → CMat d}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hZ : Continuous Z)
    (hK : Continuous K) (η : Pos d) :
    Continuous fun p : X × ℝ × Pos d =>
      gauQ (A p.1) (B p.1) (C p.1) (Z p.1) (K p.1) η p.2.1 p.2.2 := by
  have h := continuous_cv (d := d)
  have h1 : Continuous fun p : X × ℝ × Pos d => cv p.2.2 := h.comp (by fun_prop)
  unfold gauQ
  fun_prop

/-- `|gauQ| ≤ C(1+|y|)²`, uniformly for the parameter in a compact interval. -/
theorem exists_gauQ_le {A B C Z K : ℝ → CMat d}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hZ : Continuous Z)
    (hK : Continuous K) (η : Pos d) (a b : ℝ) : ∃ D, 0 ≤ D ∧ ∀ t ∈ Icc a b, ∀ y,
      ‖gauQ (A t) (B t) (C t) (Z t) (K t) η 1 y‖ ≤ D * (1 + ‖y‖) ^ 2 := by
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : Pos d) 1))).exists_bound_of_continuousOn
    (continuous_gauQ hA hB hC hZ hK η).continuousOn
  refine ⟨|D|, abs_nonneg _, fun t ht y => ?_⟩
  have h0 : 0 < 1 + ‖y‖ := by positivity
  have h1 := gauQ_smul (A t) (B t) (C t) (Z t) (K t) η (1 + ‖y‖) (1 + ‖y‖)⁻¹ ((1 + ‖y‖)⁻¹ • y)
  rw [mul_inv_cancel₀ h0.ne', smul_smul, mul_inv_cancel₀ h0.ne', one_smul] at h1
  have h2 := hD (t, (1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) ⟨ht, ⟨by positivity,
    inv_le_one_of_one_le₀ (by linarith [norm_nonneg y])⟩, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ h0]
      linarith⟩
  rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le, mul_comm]
  gcongr
  exact h2.trans (le_abs_self _)

/-- `M(t)` is a `C¹` path of symplectic maps with `M(0) = 1` and `M'(t) = L(t) ∘ M(t)`, where
`L(t)(y,η) = (By + Aη, -Cy - Bᵀη)` is the Hamiltonian field of the real quadratic form
`½ y·C(t)y + η·B(t)y + ½ η·A(t)η`; `r` is the continuous square root of `det (cornerP M(t))`. -/
structure IsQuadPath (M L : ℝ → Phase d →L[ℝ] Phase d) (r : ℝ → ℂ) (A B C : ℝ → CMat d) :
    Prop where
  /-- `M' = L ∘ M`. -/
  hasDerivAt : ∀ t, HasDerivAt M ((L t).comp (M t)) t
  /-- The field is continuous in `t`. -/
  cont : Continuous L
  /-- `M(0) = 1`. -/
  start : M 0 = 1
  /-- `M(t)` is symplectic. -/
  sympl : ∀ t, IsSympl (M t)
  /-- `r² = det(A+iB)` along the path, `r(0) = 1`. -/
  root : IsRootAlong M r
  /-- The coefficients are continuous. -/
  contA : Continuous A
  /-- The coefficients are continuous. -/
  contB : Continuous B
  /-- The coefficients are continuous. -/
  contC : Continuous C
  /-- `A` is symmetric. -/
  symmA : ∀ t, (A t)ᵀ = A t
  /-- `A` is real. -/
  realA : ∀ t, (A t).map conj = A t
  /-- `B` is real. -/
  realB : ∀ t, (B t).map conj = B t
  /-- `L(y,η)₁ = By + Aη`. -/
  fst : ∀ t (v : Phase d), cv (L t v).1 = B t *ᵥ cv v.1 + A t *ᵥ cv v.2
  /-- `L(y,η)₂ = -Cy - Bᵀη`. -/
  snd : ∀ t (v : Phase d), cv (L t v).2 = -(C t *ᵥ cv v.1) - (B t)ᵀ *ᵥ cv v.2

/-- The Gaussian at the time `t`. -/
def pathGau (M : ℝ → Phase d →L[ℝ] Phase d) (r : ℝ → ℂ) (η : Pos d) (t : ℝ) : 𝓢(Pos d, ℂ) :=
  gauS (r t) (cornerP (M t)) (cornerR (M t)) η

namespace IsQuadPath

variable {M L : ℝ → Phase d →L[ℝ] Phase d} {r : ℝ → ℂ} {A B C : ℝ → CMat d}

/-- The values of the Gaussian. -/
theorem coe (h : IsQuadPath M L r A B C) (η : Pos d) (t : ℝ) :
    (pathGau M r η t : Pos d → ℂ) = gau (r t) (cornerP (M t)) (cornerR (M t)) η :=
  gauS_coe (h.sympl t).isLagr (h.root.sq t) η

/-- The Gaussian at the time `0`. -/
theorem zero (h : IsQuadPath M L r A B C) (η : Pos d) : pathGau M r η 0 = gau0 η := by
  rw [pathGau, h.start, h.root.start, cornerP_one, cornerR_one, gau0]

/-- The derivative in the time, for a fixed point `y`. -/
theorem hasDerivAt_apply (h : IsQuadPath M L r A B C) (η y : Pos d) (t : ℝ) :
    HasDerivAt (fun s => pathGau M r η s y)
      (gauQ (A t) (B t) (C t) (cornerR (M t) * (cornerP (M t))⁻¹) (cornerP (M t))⁻¹ η 1 y *
        pathGau M r η t y) t := by
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun t => (h.hasDerivAt t).continuousAt
  have h1 := hasDerivAt_gau_path h.hasDerivAt (h.cont.clm_comp hMc) h.start h.sympl h.root
    (h.symmA t) (h.realA t) (h.realB t) rfl (h.fst t) (h.snd t) (hasDerivAt_const t y) η
  simp only [h.coe]
  refine h1.congr_deriv ?_
  simp only [gauQ, gvec, cv_zero, dotProduct_zero, mul_zero, add_zero, Complex.ofReal_one, one_smul,
    one_pow, mul_one]

/-- The derivative in the time, in `L²`. -/
theorem hasDerivAt_toLp (h : IsQuadPath M L r A B C) (η : Pos d) (t : ℝ) :
    ∃ G' : L2 d, (G' =ᵐ[volume] fun y =>
      gauQ (A t) (B t) (C t) (cornerR (M t) * (cornerP (M t))⁻¹) (cornerP (M t))⁻¹ η 1 y *
        pathGau M r η t y) ∧
      HasDerivAt (fun s => (pathGau M r η s).toLp 2 (volume : Measure (Pos d))) G' t := by
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun t => (h.hasDerivAt t).continuousAt
  have hP (i j : Fin d) : Continuous fun t => cornerP (M t) i j :=
    (continuous_cornerP_apply i j).comp hMc
  have hR (i j : Fin d) : Continuous fun t => cornerR (M t) i j :=
    (continuous_cornerR_apply i j).comp hMc
  have hK : Continuous fun t => (cornerP (M t))⁻¹ :=
    continuous_matrix (continuous_inv_apply hP fun t => (h.sympl t).isLagr.isUnit)
  have hZ : Continuous fun t => cornerR (M t) * (cornerP (M t))⁻¹ :=
    (continuous_matrix hR).matrix_mul hK
  have hr : Continuous fun t => (r t)⁻¹ :=
    h.root.continuous.inv₀ (isRootAlong_ne_zero h.root h.sympl)
  obtain ⟨D, hD, hq⟩ := exists_gauQ_le h.contA h.contB h.contC hZ hK η (t - 1) (t + 1)
  -- a common bound of the parameters
  obtain ⟨E, hE⟩ : ∃ E, ∀ s ∈ Icc (t - 1) (t + 1), ‖(r s)⁻¹‖ ≤ E ∧
      (∀ i j, ‖cornerP (M s) i j‖ ≤ E) ∧ (∀ i j, ‖cornerR (M s) i j‖ ≤ E) ∧ ‖η‖ ≤ E := by
    obtain ⟨E, hE⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).exists_bound_of_continuousOn
      (f := fun s => ‖(r s)⁻¹‖ + ∑ i, ∑ j, ‖cornerP (M s) i j‖ + ∑ i, ∑ j, ‖cornerR (M s) i j‖ +
        ‖η‖) (by fun_prop)
    refine ⟨E, fun s hs => ?_⟩
    have h1 := (le_abs_self _).trans (hE s hs)
    have h2 (N : CMat d) : 0 ≤ ∑ i, ∑ j, ‖N i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h3 (N : CMat d) (i j : Fin d) : ‖N i j‖ ≤ ∑ i, ∑ j, ‖N i j‖ :=
      (Finset.single_le_sum (f := fun j => ‖N i j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖N i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    have h4 := h2 (cornerP (M s))
    have h5 := h2 (cornerR (M s))
    have h6 := norm_nonneg (r s)⁻¹
    have h7 := norm_nonneg η
    exact ⟨by linarith, fun i j => by linarith [h3 (cornerP (M s)) i j],
      fun i j => by linarith [h3 (cornerR (M s)) i j], by linarith⟩
  obtain ⟨β, hβ⟩ := gau_family d E
  obtain ⟨D', hD', hg⟩ := family_decay (d := d) β (d + 1 + 2) 0
  set F' : ℝ → Pos d → ℂ := fun s y =>
    gauQ (A s) (B s) (C s) (cornerR (M s) * (cornerP (M s))⁻¹) (cornerP (M s))⁻¹ η 1 y *
      pathGau M r η s y with hF'
  have hb : ∀ s ∈ Icc (t - 1) (t + 1), ∀ y,
      ‖F' s y‖ ≤ D * D' * ((1 + ‖y‖) ^ (d + 1))⁻¹ := fun s hs y => by
    obtain ⟨e1, e2, e3, e4⟩ := hE s hs
    have h1 := hg (pathGau M r η s) (hβ _ _ _ η (h.sympl s).isLagr (h.root.sq s) e1 e2 e3 e4) y
    rw [norm_iteratedFDeriv_zero] at h1
    rw [hF', norm_mul]
    calc _ ≤ D * (1 + ‖y‖) ^ 2 * (D' * ((1 + ‖y‖) ^ (d + 1 + 2))⁻¹) :=
          mul_le_mul (hq s hs y) h1 (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add _ (d + 1) 2]; field_simp
  have hB : MemLp (fun y : Pos d => D * D' * ((1 + ‖y‖) ^ (d + 1))⁻¹) 2 volume :=
    (memLp_weight d).const_mul _
  have ht : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hF : MemLp (F' t) 2 volume := by
    refine hB.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall (hb t ht))
    refine Continuous.mul ?_ (pathGau M r η t).continuous
    exact (continuous_gauQ (X := Unit) continuous_const continuous_const continuous_const
      continuous_const continuous_const η).comp (f := fun y : Pos d => ((), (1 : ℝ), y))
        (by fun_prop)
  refine ⟨hF.toLp, hF.coeFn_toLp, ?_⟩
  have h1 := Ret.hasDerivAt_toLp (F := fun s => pathGau M r η s) (F' := F') one_pos hB
    (fun s => (pathGau M r η s).memLp 2 two_ne_zero volume) hF
    (fun s _ y => h.hasDerivAt_apply η y s) (fun s hs y => hb s (Ioo_subset_Icc_self hs) y)
  simpa only [SchwartzMap.toLp_of_ne_zero _ two_ne_zero] using h1

/-- A propagator maps the initial Gaussians to the Gaussians along the path, if these solve the
Schrödinger equation for every fixed `y`. -/
theorem propagator (h : IsQuadPath M L r A B C) (η : Pos d) {𝒜 : ℝ → 𝓢(Pos d, ℂ) → Pos d → ℂ}
    {U : ℝ → (L2 d ≃ₗᵢ[ℂ] L2 d)} (hU : IsPropagator 𝒜 U)
    (hA : ∀ t y, HasDerivAt (fun s => pathGau M r η s y) (-I * 𝒜 t (pathGau M r η t) y) t)
    (t : ℝ) : U t ((gau0 η).toLp 2) = (pathGau M r η t).toLp 2 := by
  choose G' h1 h2 using h.hasDerivAt_toLp η
  rw [← h.zero η]
  refine propagator_eq hU h2 (fun t => (h1 t).trans (.of_forall fun y => ?_)) t
  exact (h.hasDerivAt_apply η y t).unique (hA t y)

end IsQuadPath

/-! ## 4. The propagator of the linearised flow -/

/-- The path `t ↦ dΦ^t(z)`: the quadratic form is `|η|² - ½ y·W''(q_t)y`. -/
theorem isQuadPath_linFlow {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) :
    IsQuadPath (fun t => linFlow W t z) (fun t => fderiv ℝ (hamField W) (flow W t z)) r
      (fun _ => (2 : ℂ) • 1) (fun _ => 0)
      (fun t => hessC (fderiv ℝ (gradient W) (flow W t z).1)) where
  hasDerivAt := (Dyn.isRootPath_orbPath hW z).hasDerivAt
  cont := ((Dyn.contDiff_hamField (hW.smooth.of_le (by norm_cast))).continuous_fderiv
    one_ne_zero).comp (Dyn.continuous_flow_left hW z)
  start := Dyn.orbPath_zero hW z
  sympl t := Dyn.isSympl_linFlow hW t z
  root := hr
  contA := continuous_const
  contB := continuous_const
  contC := by
    have h1 : Continuous fun t => fderiv ℝ (gradient W) (flow W t z).1 :=
      ((Dyn.contDiff_gradient (n := 1) (hW.smooth.of_le (by norm_cast))).continuous_fderiv
        one_ne_zero).comp (continuous_fst.comp (Dyn.continuous_flow_left hW z))
    refine continuous_matrix fun i j => ?_
    simp only [hessC, Matrix.of_apply]
    fun_prop
  symmA _ := by simp
  realA _ := by ext i j; by_cases h : i = j <;> simp [h, Complex.conj_ofNat]
  realB _ := by ext i j; simp
  fst t v := by
    rw [fderiv_hamField_apply hW, cv_smul, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    simp
  snd t v := by
    rw [fderiv_hamField_apply hW, hessC_mulVec, neg_neg, Matrix.transpose_zero,
      Matrix.zero_mulVec, sub_zero]

/-- META 1.  Every propagator of (4.5) maps the initial Gaussians to the explicit Gaussians along
the linearised flow. -/
theorem propagator_linearised {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) {K : ℝ → (L2 d ≃ₗᵢ[ℂ] L2 d)}
    (hK : IsPropagator (linearisedGenerator W z) K) (η : Pos d) (t : ℝ) :
    K t ((gau0 η).toLp 2) = (pathGau (fun t => linFlow W t z) r η t).toLp 2 := by
  have h := isQuadPath_linFlow hW z hr
  refine h.propagator η hK (fun t y => ?_) t
  have h1 := hasDerivAt_gau_flow hW z hr (hasDerivAt_const t y) η
    (G := pathGau (fun t => linFlow W t z) r η t) rfl
  simp only [h.coe] at h1 ⊢
  refine h1.congr_deriv ?_
  rw [map_zero, add_zero, linearisedGenerator, h.coe, SchwartzMap.laplacian_apply, h.coe,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  have e : iteratedFDeriv ℝ 2 W (flow W t z).1 ![y, y] =
      ⟪y, fderiv ℝ (gradient W) (flow W t z).1 y⟫_ℝ := by
    rw [real_inner_comm, inner_fderiv_gradient (hW.smooth.of_le (by norm_cast)),
      iteratedFDeriv_two_apply]
    rfl
  rw [e]
  push_cast
  ring

/-! ## 5. The propagator of `Q = ℓm + (c/2)ℓ²` -/

/-- `quantLinear a` maps `(k·y + κ)G` to a function of the same kind plus a multiple of `G`. -/
theorem quantLinear_gau {P R : CMat d} (hL : IsLagr P R) (r : ℂ) (η : Pos d) (a : Phase d)
    (k : Fin d → ℂ) (κ : ℂ) :
    quantLinear a (fun y => (k ⬝ᵥ cv y + κ) * gau r P R η y) = fun y =>
      ((cv a.1 ⬝ᵥ cv y + gvec P R η y ⬝ᵥ cv a.2) * (k ⬝ᵥ cv y + κ) - I * (k ⬝ᵥ cv a.2)) *
        gau r P R η y := by
  funext y
  have h := ((hasFDerivAt_dotProduct_cv k y).add_const κ).fun_mul (hasFDerivAt_gau hL r η y)
  rw [quantLinear, h.fderiv, ← cv_dotProduct_cv]
  simp only [_root_.add_apply, _root_.smul_apply, dotL_apply, smul_eq_mul]
  linear_combination (-(k ⬝ᵥ cv y + κ) * gau r P R η y * gvec P R η y ⬝ᵥ cv a.2) * I_sq

/-- The symbol of a linear form at `(y,g)` is an affine function of `y`. -/
theorem symbol_gau {P R : CMat d} (hL : IsLagr P R) (η : Pos d) (a : Phase d) (y : Pos d) :
    cv a.1 ⬝ᵥ cv y + gvec P R η y ⬝ᵥ cv a.2 =
      (cv a.1 + (R * P⁻¹) *ᵥ cv a.2) ⬝ᵥ cv y + (P⁻¹)ᵀ *ᵥ cv η ⬝ᵥ cv a.2 := by
  rw [gvec, add_dotProduct, add_dotProduct, mulVec_dotProduct_eq (cv y), hL.symm_gamma,
    dotProduct_comm (cv y)]
  ring

/-- The Weyl quantisation of `Q = ℓm + (c/2)ℓ²`, applied to the Gaussian. -/
theorem quantQuad_gau {P R : CMat d} (hL : IsLagr P R) (r : ℂ) (η : Pos d) (l m : Phase d) (c : ℝ)
    (y : Pos d) :
    quantQuad l m c (gau r P R η) y =
      ((cv l.1 ⬝ᵥ cv y + gvec P R η y ⬝ᵥ cv l.2) * (cv m.1 ⬝ᵥ cv y + gvec P R η y ⬝ᵥ cv m.2) +
        c / 2 * (cv l.1 ⬝ᵥ cv y + gvec P R η y ⬝ᵥ cv l.2) ^ 2 -
        I * (cv m.1 ⬝ᵥ cv l.2 + cv l.2 ⬝ᵥ (R * P⁻¹) *ᵥ cv m.2) -
        I * (c / 2) * (cv l.1 ⬝ᵥ cv l.2 + cv l.2 ⬝ᵥ (R * P⁻¹) *ᵥ cv l.2)) * gau r P R η y := by
  have h1 : quantLinear m (gau r P R η) = fun y =>
      ((cv m.1 + (R * P⁻¹) *ᵥ cv m.2) ⬝ᵥ cv y + (P⁻¹)ᵀ *ᵥ cv η ⬝ᵥ cv m.2) * gau r P R η y := by
    have h := quantLinear_gau hL r η m 0 1
    simp only [zero_dotProduct, zero_add, one_mul, mul_one, mul_zero, sub_zero] at h
    simp only [← symbol_gau hL η m]
    exact h
  have h2 : quantLinear l (gau r P R η) = fun y =>
      ((cv l.1 + (R * P⁻¹) *ᵥ cv l.2) ⬝ᵥ cv y + (P⁻¹)ᵀ *ᵥ cv η ⬝ᵥ cv l.2) * gau r P R η y := by
    have h := quantLinear_gau hL r η l 0 1
    simp only [zero_dotProduct, zero_add, one_mul, mul_one, mul_zero, sub_zero] at h
    simp only [← symbol_gau hL η l]
    exact h
  rw [quantQuad, h1, h2, quantLinear_gau hL, quantLinear_gau hL]
  beta_reduce
  rw [← symbol_gau hL η l y, ← symbol_gau hL η m y, add_dotProduct, add_dotProduct,
    dotProduct_comm ((R * P⁻¹) *ᵥ cv l.2), dotProduct_comm ((R * P⁻¹) *ᵥ cv m.2)]
  ring

/-- The matrix `A` of `Q = ℓm + (c/2)ℓ²`: `A = ℓ₂⊗m₂ + m₂⊗ℓ₂ + cℓ₂⊗ℓ₂`.  With `ℓ₁`, `m₁` in place
of the second factors it is `B`, and with `ℓ₁`, `m₁` everywhere it is `C`. -/
def quadMat (a b a' b' : Pos d) (c : ℝ) : CMat d :=
  Matrix.vecMulVec (cv a) (cv b') + Matrix.vecMulVec (cv b) (cv a') +
    (c : ℂ) • Matrix.vecMulVec (cv a) (cv a')

theorem quadMat_mulVec (a b a' b' : Pos d) (c : ℝ) (v : Fin d → ℂ) :
    quadMat a b a' b' c *ᵥ v =
      (cv b' ⬝ᵥ v) • cv a + (cv a' ⬝ᵥ v) • cv b + (c * (cv a' ⬝ᵥ v)) • cv a := by
  simp only [quadMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

theorem quadMat_transpose (a b a' b' : Pos d) (c : ℝ) :
    (quadMat a b a' b' c)ᵀ = quadMat a' b' a b c := by
  simp only [quadMat, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  abel

theorem quadMat_conj (a b a' b' : Pos d) (c : ℝ) :
    (quadMat a b a' b' c).map conj = quadMat a b a' b' c := by
  ext i j
  simp [quadMat, Matrix.vecMulVec_apply]

theorem trace_quadMat_mul (a b a' b' : Pos d) (c : ℝ) (Z : CMat d) :
    (quadMat a b a' b' c * Z).trace =
      cv b' ⬝ᵥ Z *ᵥ cv a + cv a' ⬝ᵥ Z *ᵥ cv b + c * (cv a' ⬝ᵥ Z *ᵥ cv a) := by
  have h (x y : Fin d → ℂ) : (Matrix.vecMulVec x y * Z).trace = y ⬝ᵥ Z *ᵥ x := by
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, Matrix.dotProduct_mulVec]
  simp only [quadMat, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, h,
    smul_eq_mul]

theorem trace_quadMat (a b a' b' : Pos d) (c : ℝ) :
    (quadMat a b a' b' c).trace = cv b' ⬝ᵥ cv a + cv a' ⬝ᵥ cv b + c * (cv a' ⬝ᵥ cv a) := by
  have h := trace_quadMat_mul a b a' b' c 1
  simpa only [Matrix.mul_one, Matrix.one_mulVec] using h

/-- The path `s ↦ exp(sX_Q) = 1 + sX_Q` with the quadratic form `Q`. -/
theorem isQuadPath_returnPath {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d}
    (hz : GoodReturn W z) {m : Phase d} {c : ℝ} (hm : IsReturnForm W z m c) {r : ℝ → ℂ}
    (hr : IsRootAlong (returnPath W z) r) :
    IsQuadPath (returnPath W z) (fun _ => quadField (dH W z) m c) r
      (fun _ => quadMat (dH W z).2 m.2 (dH W z).2 m.2 c)
      (fun _ => quadMat (dH W z).2 m.2 (dH W z).1 m.1 c)
      (fun _ => quadMat (dH W z).1 m.1 (dH W z).1 m.1 c) where
  hasDerivAt t := by
    set X := quadField (dH W z) m c with hX
    have e : returnPath W z = fun s => 1 + s • X := funext fun s => by
      rw [← hm.quadFlow_eq_returnPath, Dyn.quadFlow_eq hm.commute]
    have h1 : X.comp (1 + t • X) = X := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 : X (X v) = 0 := Dyn.quadField_quadField hm.commute c v
      change X (v + t • X v) = X v
      rw [map_add, map_smul, h2, smul_zero, add_zero]
    have h3 := ((hasDerivAt_id t).smul_const X).const_add (1 : Phase d →L[ℝ] Phase d)
    rw [e]
    refine h3.congr_deriv ?_
    rw [h1, one_smul]
  cont := continuous_const
  start := Dyn.linePath_zero _
  sympl := Dyn.isSympl_returnPath hW hz
  root := hr
  contA := continuous_const
  contB := continuous_const
  contC := continuous_const
  symmA _ := quadMat_transpose _ _ _ _ _
  realA _ := quadMat_conj _ _ _ _ _
  realB _ := quadMat_conj _ _ _ _ _
  fst t v := by
    rw [Dyn.quadField_apply, quadMat_mulVec, quadMat_mulVec]
    simp only [hamVec, pair, Prod.fst_add, Prod.smul_fst, cv_add, cv_smul, cv_dotProduct_cv]
    push_cast
    module
  snd t v := by
    rw [Dyn.quadField_apply, quadMat_transpose, quadMat_mulVec, quadMat_mulVec]
    simp only [hamVec, pair, Prod.snd_add, Prod.smul_snd, cv_add, cv_smul, cv_neg,
      cv_dotProduct_cv]
    push_cast
    module

/-- META 2.  Every propagator of `Q̂` maps the initial Gaussians to the explicit Gaussians along
the path `exp(sX_Q)`. -/
theorem propagator_returnForm {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d}
    (hz : GoodReturn W z) {m : Phase d} {c : ℝ} (hm : IsReturnForm W z m c) {r : ℝ → ℂ}
    (hr : IsRootAlong (returnPath W z) r) {E : ℝ → (L2 d ≃ₗᵢ[ℂ] L2 d)}
    (hE : IsPropagator (fun _ φ => quantQuad (dH W z) m c φ) E) (η : Pos d) (t : ℝ) :
    E t ((gau0 η).toLp 2) = (pathGau (returnPath W z) r η t).toLp 2 := by
  have h := isQuadPath_returnPath hW hz hm hr
  refine h.propagator η hE (fun t y => ?_) t
  refine (h.hasDerivAt_apply η y t).congr_deriv ?_
  have hL := (h.sympl t).isLagr
  rw [h.coe, quantQuad_gau hL]
  set l := dH W z
  set Z := cornerR (returnPath W z t) * (cornerP (returnPath W z t))⁻¹ with hZ
  have hZs : Zᵀ = Z := hL.symm_gamma
  have e1 : cv m.2 ⬝ᵥ Z *ᵥ cv l.2 = cv l.2 ⬝ᵥ Z *ᵥ cv m.2 := by
    rw [dotProduct_mulVec_comm, hZs]
  have e2 : cv m.2 ⬝ᵥ cv l.1 = cv m.1 ⬝ᵥ cv l.2 := by
    have h1 := hm.commute
    simp only [pair, hamVec, inner_neg_right] at h1
    rw [cv_dotProduct_cv, cv_dotProduct_cv, real_inner_comm, real_inner_comm l.2]
    exact_mod_cast (by linarith : ⟪l.1, m.2⟫_ℝ = ⟪l.2, m.1⟫_ℝ)
  have e3 : Z *ᵥ cv y + ((1 : ℝ) : ℂ) • ((cornerP (returnPath W z t))⁻¹)ᵀ *ᵥ cv η =
      gvec (cornerP (returnPath W z t)) (cornerR (returnPath W z t)) η y := by
    rw [Complex.ofReal_one, one_smul, gvec]
  rw [gauQ, e3]
  set g := gvec (cornerP (returnPath W z t)) (cornerR (returnPath W z t)) η y
  rw [Matrix.trace_add, trace_quadMat, trace_quadMat_mul, quadMat_mulVec, quadMat_mulVec,
    quadMat_mulVec, e1, dotProduct_comm (cv l.1) (cv m.2), e2]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (cv y),
    add_dotProduct, smul_dotProduct, dotProduct_comm (cv _) g, Complex.ofReal_one]
  linear_combination (-((cv m.1 ⬝ᵥ cv l.2 + cv l.2 ⬝ᵥ Z *ᵥ cv m.2) +
    (c / 2) * (cv l.1 ⬝ᵥ cv l.2 + cv l.2 ⬝ᵥ Z *ᵥ cv l.2)) *
      gau (r t) (cornerP (returnPath W z t)) (cornerR (returnPath W z t)) η y) * I_sq

/-! ## 6. The comparison -/

/-- `K₀(τ) = (-1)^μ e^{-iQ̂}` at a good closed orbit. -/
theorem propagator_period {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d}
    (hz : GoodReturn W z) {m : Phase d} {c : ℝ} (hm : IsReturnForm W z m c)
    {K E : ℝ → (L2 d ≃ₗᵢ[ℂ] L2 d)} (hK : IsPropagator (linearisedGenerator W z) K)
    (hE : IsPropagator (fun _ φ => quantQuad (dH W z) m c φ) E) (u : L2 d) :
    K (period W z) u = ((-1 : ℂ) ^ signExp W z) • E 1 u := by
  obtain ⟨r₁, r₂, h₁, h₂, h₃⟩ := Dyn.signExp_roots hW hz
  obtain ⟨h4, h5⟩ := h₃ 1
  rw [Int.cast_one, one_mul] at h4 h5
  rw [one_mul, zpow_natCast] at h5
  have h6 : ∀ η : Pos d, K (period W z) ((gau0 η).toLp 2) =
      ((-1 : ℂ) ^ signExp W z) • E 1 ((gau0 η).toLp 2) := fun η => by
    rw [propagator_linearised hW z h₁ hK, propagator_returnForm hW hz hm h₂ hE]
    have e : pathGau (fun t => linFlow W t z) r₁ η (period W z) =
        ((-1 : ℂ) ^ signExp W z) • pathGau (returnPath W z) r₂ η 1 := by
      ext y
      rw [smul_apply, (isQuadPath_linFlow hW z h₁).coe, (isQuadPath_returnPath hW hz hm h₂).coe,
        h4, h5, gau_eq, gau_eq, mul_inv, ← inv_pow, inv_neg_one, smul_eq_mul, mul_assoc]
    rw [e]
    exact map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _
  have h7 := ContinuousLinearMap.ext_on (dense_span_gau0 d)
    (f := (K (period W z)).toContinuousLinearEquiv.toContinuousLinearMap)
    (g := ((-1 : ℂ) ^ signExp W z) • (E 1).toContinuousLinearEquiv.toContinuousLinearMap)
    (by rintro _ ⟨η, rfl⟩; exact h6 η)
  exact congrArg (fun T : L2 d →L[ℂ] L2 d => T u) h7

end Ret

namespace Dyn

/-- META, RETURNS.  For all propagators in the sense of `IsPropagator`. -/
theorem signExponentMetaplectic : SignExponentMetaplectic := by
  intro d hd g ρ h
  have hW := h.adm hd
  refine ae_liouville_of_ae hW.toIsPotential g ?_
  filter_upwards [goodReturn_ae hd hW.toIsPotential] with z hz hzc m c hm K E hK hE u
  exact Ret.propagator_period hW.toIsPotential (hz hzc) hm hK hE u

end Dyn

end NextOrder
