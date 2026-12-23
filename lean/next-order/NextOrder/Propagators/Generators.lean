module

public import NextOrder.Propagators.Abstract

/-!
# Symmetric operators on the Schwartz space and the generators of the two propagators

* `emb`: the inclusion of the Schwartz space in `L²`; `SymmOn T`: `⟨Tφ, ψ⟩ = ⟨φ, Tψ⟩` for Schwartz
  functions.  Multiplication by a real function of temperate growth, `Δ` and `-i∂_v` are symmetric.
* `exists_isPropagator`, `isPropagator_unique`: existence and uniqueness of a propagator in the
  sense of `IsPropagator`, if the equation has Schwartz solutions through the Gaussians `gau0 η`.
* `linGenS`: the generator `-Δ - ½ y·W''(q_t)y` as an operator of the Schwartz space.
* `quantLinearS`, `quantQuadS`: the operators `â` and `Q̂ = ℓ̂m̂ + (c/2)ℓ̂²`.  If `{ℓ,m} = 0`, then
  `ℓ̂` and `m̂` commute, and `Q̂` is symmetric (`symmOn_quantQuadS`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Laplacian LineDeriv
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Propagators

/-! ## 1. Symmetric operators on the Schwartz space -/

/-- The inclusion of the Schwartz space in `L²`. -/
def emb (d : ℕ) : 𝓢(Pos d, ℂ) →L[ℂ] L2 d := SchwartzMap.toLpCLM ℂ ℂ 2 volume

theorem emb_apply (φ : 𝓢(Pos d, ℂ)) : emb d φ = φ.toLp 2 (volume : Measure (Pos d)) := rfl

theorem inner_emb (φ : 𝓢(Pos d, ℂ)) (v : L2 d) : ⟪emb d φ, v⟫_ℂ = ∫ y, conj (φ y) * v y := by
  rw [emb_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp two_ne_zero volume] with y hy
  rw [hy, RCLike.inner_apply, mul_comm]

theorem inner_emb_emb (φ ψ : 𝓢(Pos d, ℂ)) : ⟪emb d φ, emb d ψ⟫_ℂ = ∫ y, conj (φ y) * ψ y := by
  rw [inner_emb]
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp two_ne_zero volume] with y hy
  rw [emb_apply, hy]

/-- `T` is symmetric on Schwartz functions, for the scalar product of `L²`. -/
def SymmOn (T : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)) : Prop :=
  ∀ φ ψ, ⟪emb d (T φ), emb d ψ⟫_ℂ = ⟪emb d φ, emb d (T ψ)⟫_ℂ

namespace SymmOn

variable {S T : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)}

theorem add (hS : SymmOn S) (hT : SymmOn T) : SymmOn (S + T) := fun φ ψ => by
  simp only [_root_.add_apply, map_add, inner_add_left, inner_add_right, hS φ ψ, hT φ ψ]

theorem sub (hS : SymmOn S) (hT : SymmOn T) : SymmOn (S - T) := fun φ ψ => by
  simp only [_root_.sub_apply, map_sub, inner_sub_left, inner_sub_right, hS φ ψ, hT φ ψ]

theorem neg (hT : SymmOn T) : SymmOn (-T) := fun φ ψ => by
  simp only [_root_.neg_apply, map_neg, inner_neg_left, inner_neg_right, hT φ ψ]

theorem real_smul (hT : SymmOn T) (c : ℝ) : SymmOn ((c : ℂ) • T) := fun φ ψ => by
  simp only [_root_.smul_apply, map_smul, inner_smul_left, inner_smul_right, hT φ ψ,
    Complex.conj_ofReal]

/-- The product of two symmetric operators that commute. -/
theorem comp (hS : SymmOn S) (hT : SymmOn T) (h : ∀ φ, S (T φ) = T (S φ)) : SymmOn (S.comp T) :=
  fun φ ψ => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h φ, hT, hS]

end SymmOn

/-- Multiplication by a real function is symmetric. -/
theorem symmOn_mul {g : Pos d → ℝ} (hg : (fun y => (g y : ℂ)).HasTemperateGrowth) :
    SymmOn (SchwartzMap.smulLeftCLM ℂ fun y => (g y : ℂ)) := fun φ ψ => by
  rw [inner_emb_emb, inner_emb_emb]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

/-- `(x,y) ↦ x̄y` as a real bilinear map. -/
def conjMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem conjMul_apply (x y : ℂ) : conjMul x y = conj x * y := rfl

/-- The Laplacian is symmetric. -/
theorem symmOn_laplacian : SymmOn (laplacianCLM ℂ (Pos d) 𝓢(Pos d, ℂ)) := fun φ ψ => by
  rw [inner_emb_emb, inner_emb_emb, SchwartzMap.laplacianCLM_eq, SchwartzMap.laplacianCLM_eq]
  exact (SchwartzMap.integral_bilinear_laplacian_right_eq_left (μ := volume) φ ψ conjMul).symm

/-- `-i∂_v` is symmetric. -/
theorem symmOn_lineDeriv (v : Pos d) :
    SymmOn (-(I • lineDerivOpCLM ℂ 𝓢(Pos d, ℂ) v)) := fun φ ψ => by
  have h := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) φ ψ conjMul v
  simp only [conjMul_apply] at h
  simp only [_root_.neg_apply, _root_.smul_apply, lineDerivOpCLM_apply, map_neg, map_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, inner_emb_emb, h,
    Complex.conj_I]
  ring

/-! ## 2. Existence and uniqueness of propagators -/

/-- **Existence.**  Let `𝒜(t)` be symmetric operators of the Schwartz space such that `𝒜(t)φ` is
locally bounded in `L²`.  If for every time `t₀` and every `η` the equation `G' = -i𝒜(t)G` has a
solution in the Schwartz space with `G(t₀) = e^{iη·y - |y|²/2}`, then there is a propagator. -/
theorem exists_isPropagator {𝒜 : ℝ → 𝓢(Pos d, ℂ) → Pos d → ℂ}
    (a : ℝ → 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)) (ha : ∀ t φ, (a t φ : Pos d → ℂ) = 𝒜 t φ)
    (hs : ∀ t, SymmOn (a t)) (hb : ∀ φ t, ∃ C, ∀ᶠ s in 𝓝 t, ‖emb d (a s φ)‖ ≤ C)
    (hG : ∀ t₀ (η : Pos d), ∃ G : ℝ → 𝓢(Pos d, ℂ),
      IsSolution (emb d) (fun t φ => emb d (a t φ)) G ∧ G t₀ = gau0 η) :
    ∃ U, IsPropagator 𝒜 U := by
  obtain ⟨U, h0, hc, hw⟩ := exists_unitary_of_solutions (fun t => hs t) hb (Ret.dense_span_gau0 d)
    (fun t₀ η => (hG t₀ η).imp fun G h => ⟨h.1, congrArg (emb d) h.2⟩)
  refine ⟨U, h0, hc, fun φ u t => ?_⟩
  have h := hw u φ t
  simp only [inner_emb, ha] at h
  exact h

/-- **Uniqueness.**  If the equation has solutions in the Schwartz space with the initial values
`e^{iη·y - |y|²/2}` at the time `0`, there is at most one propagator. -/
theorem isPropagator_unique {𝒜 : ℝ → 𝓢(Pos d, ℂ) → Pos d → ℂ}
    (a : ℝ → 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)) (ha : ∀ t φ, (a t φ : Pos d → ℂ) = 𝒜 t φ)
    (hG : ∀ η : Pos d, ∃ G : ℝ → 𝓢(Pos d, ℂ),
      IsSolution (emb d) (fun t φ => emb d (a t φ)) G ∧ G 0 = gau0 η)
    {U U' : ℝ → (L2 d ≃ₗᵢ[ℂ] L2 d)} (hU : IsPropagator 𝒜 U) (hU' : IsPropagator 𝒜 U') : U = U' := by
  funext t
  have h1 : ∀ {V : ℝ → (L2 d ≃ₗᵢ[ℂ] L2 d)}, IsPropagator 𝒜 V → ∀ {G : ℝ → 𝓢(Pos d, ℂ)},
      IsSolution (emb d) (fun t φ => emb d (a t φ)) G →
        V t ((G 0).toLp 2) = (G t).toLp 2 := fun hV G h => by
    refine Ret.propagator_eq hV h (fun s => ?_) t
    have e : -I • emb d (a s (G s)) = emb d (-I • a s (G s)) := (map_smul _ _ _).symm
    rw [e, emb_apply]
    filter_upwards [(-I • a s (G s)).coeFn_toLp two_ne_zero volume] with y hy
    rw [hy, _root_.smul_apply, ← ha, smul_eq_mul]
  have h2 := ContinuousLinearMap.ext_on (Ret.dense_span_gau0 d)
    (f := (U t).toContinuousLinearEquiv.toContinuousLinearMap)
    (g := (U' t).toContinuousLinearEquiv.toContinuousLinearMap)
    (by
      rintro _ ⟨η, rfl⟩
      obtain ⟨G, h, e⟩ := hG η
      have h3 := (h1 hU h).trans (h1 hU' h).symm
      rw [e] at h3
      exact h3)
  exact LinearIsometryEquiv.ext fun u => congrArg (fun T : L2 d →L[ℂ] L2 d => T u) h2

/-- The Gaussians along a path of symplectic maps are a solution in the sense of `IsSolution`, if
they solve the equation for every fixed `y`. -/
theorem isSolution_pathGau {M L : ℝ → Phase d →L[ℝ] Phase d} {r : ℝ → ℂ} {A B C : ℝ → CMat d}
    (h : Ret.IsQuadPath M L r A B C) (η : Pos d) {𝒜 : ℝ → 𝓢(Pos d, ℂ) → Pos d → ℂ}
    (a : ℝ → 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)) (ha : ∀ t φ, (a t φ : Pos d → ℂ) = 𝒜 t φ)
    (hA : ∀ t y, HasDerivAt (fun s => Ret.pathGau M r η s y)
      (-I * 𝒜 t (Ret.pathGau M r η t) y) t) :
    IsSolution (emb d) (fun t φ => emb d (a t φ)) (Ret.pathGau M r η) := fun t => by
  obtain ⟨G', h1, h2⟩ := h.hasDerivAt_toLp η t
  refine h2.congr_deriv ?_
  have e : -I • emb d (a t (Ret.pathGau M r η t)) = emb d (-I • a t (Ret.pathGau M r η t)) :=
    (map_smul _ _ _).symm
  rw [e, emb_apply]
  refine Lp.ext ?_
  filter_upwards [h1, (-I • a t (Ret.pathGau M r η t)).coeFn_toLp two_ne_zero volume] with y h3 h4
  rw [h3, h4, _root_.smul_apply, ha, smul_eq_mul]
  exact (h.hasDerivAt_apply η y t).unique (hA t y)

/-- A shift of the time. -/
theorem IsSolution.shift {a b : ℝ → 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)} {G : ℝ → 𝓢(Pos d, ℂ)}
    (h : IsSolution (emb d) (fun t φ => emb d (a t φ)) G) {t₀ : ℝ} (hab : ∀ t, a (t - t₀) = b t) :
    IsSolution (emb d) (fun t φ => emb d (b t φ)) fun t => G (t - t₀) := fun t => by
  have h1 := (h (t - t₀)).comp_sub_const t t₀
  simp only [hab] at h1
  exact h1

/-! ## 3. The generator of the linearised flow -/

theorem iteratedFDeriv_two_eq {W : Pos d → ℝ} (hW : IsPotential W) (x y : Pos d) :
    iteratedFDeriv ℝ 2 W x ![y, y] = ⟪y, fderiv ℝ (gradient W) x y⟫_ℝ := by
  rw [real_inner_comm, Ret.inner_fderiv_gradient (hW.smooth.of_le (by norm_cast)),
    iteratedFDeriv_two_apply]
  rfl

theorem temperate_hess {W : Pos d → ℝ} (hW : IsPotential W) (x : Pos d) :
    (fun y : Pos d => ((iteratedFDeriv ℝ 2 W x ![y, y] / 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  have h := Ret.temperate_quad 0 (0 : Pos d) (fderiv ℝ (gradient W) x)
  refine (congrArg Function.HasTemperateGrowth (funext fun y => ?_)).mp h
  rw [iteratedFDeriv_two_eq hW, inner_zero_left]
  congr 1; ring

/-- The generator `-Δ - ½ y·W''(q_t)y` of (4.5) as an operator of the Schwartz space. -/
def linGenS (W : Pos d → ℝ) (z : Phase d) (t : ℝ) : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ) :=
  -laplacianCLM ℂ (Pos d) 𝓢(Pos d, ℂ) - SchwartzMap.smulLeftCLM ℂ
    fun y => ((iteratedFDeriv ℝ 2 W (flow W t z).1 ![y, y] / 2 : ℝ) : ℂ)

theorem linGenS_coe {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) (t : ℝ) (φ : 𝓢(Pos d, ℂ)) :
    (linGenS W z t φ : Pos d → ℂ) = linearisedGenerator W z t φ := by
  funext y
  rw [linGenS, linearisedGenerator, _root_.sub_apply, _root_.neg_apply,
    SchwartzMap.laplacianCLM_eq, _root_.sub_apply, _root_.neg_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temperate_hess hW _), SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ), smul_eq_mul]
  simp only [EuclideanSpace.basisFun_apply]

theorem symmOn_linGenS {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) (t : ℝ) :
    SymmOn (linGenS W z t) :=
  symmOn_laplacian.neg.sub (symmOn_mul (temperate_hess hW _))

/-- `𝒜(t)φ` is locally bounded in `t`. -/
theorem linGenS_bound {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) (φ : 𝓢(Pos d, ℂ)) (t : ℝ) :
    ∃ C, ∀ᶠ s in 𝓝 t, ‖emb d (linGenS W z s φ)‖ ≤ C := by
  set D : ℝ → ℝ := fun s => ‖iteratedFDeriv ℝ 2 W (flow W s z).1‖ with hD
  have hDc : Continuous D := ((hW.smooth.continuous_iteratedFDeriv (m := 2)
    (by norm_cast)).comp (continuous_fst.comp (Dyn.continuous_flow_left hW z))).norm
  have hq : (fun y : Pos d => ((‖y‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  set ψ := SchwartzMap.smulLeftCLM ℂ (fun y : Pos d => ((‖y‖ ^ 2 : ℝ) : ℂ)) φ with hψ
  refine ⟨‖emb d (Δ φ)‖ + (D t + 1) * ‖emb d ψ‖, ?_⟩
  filter_upwards [(hDc.tendsto t).eventually_lt_const (lt_add_one (D t))] with s hs
  rw [linGenS, _root_.sub_apply, _root_.neg_apply, SchwartzMap.laplacianCLM_eq, map_sub, map_neg]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  gcongr
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  rw [emb_apply, emb_apply]
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ (fun y : Pos d =>
    ((iteratedFDeriv ℝ 2 W (flow W s z).1 ![y, y] / 2 : ℝ) : ℂ)) φ).coeFn_toLp two_ne_zero volume,
    ψ.coeFn_toLp two_ne_zero volume] with y h1 h2
  rw [h1, h2, hψ, SchwartzMap.smulLeftCLM_apply_apply (temperate_hess hW _),
    SchwartzMap.smulLeftCLM_apply_apply hq, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
    ← mul_assoc, Complex.norm_real, Complex.norm_real, norm_div, Real.norm_ofNat,
    Real.norm_of_nonneg (sq_nonneg ‖y‖)]
  gcongr
  have h3 : ‖iteratedFDeriv ℝ 2 W (flow W s z).1 ![y, y]‖ ≤ D s * ‖y‖ ^ 2 := by
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    simp [hD, Fin.prod_univ_two, sq]
  have h4 : D s * ‖y‖ ^ 2 ≤ (D t + 1) * ‖y‖ ^ 2 := by gcongr
  have h5 := norm_nonneg (iteratedFDeriv ℝ 2 W (flow W s z).1 ![y, y])
  linarith

/-- The Gaussians along the linearised flow are a solution. -/
theorem isSolution_linFlow {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) (η : Pos d) :
    IsSolution (emb d) (fun t φ => emb d (linGenS W z t φ))
      (Ret.pathGau (fun t => linFlow W t z) r η) := by
  have h := Ret.isQuadPath_linFlow hW z hr
  refine isSolution_pathGau h η _ (linGenS_coe hW z) fun t y => ?_
  have h1 := Ret.hasDerivAt_gau_flow hW z hr (hasDerivAt_const t y) η
    (G := Ret.pathGau (fun t => linFlow W t z) r η t) rfl
  simp only [h.coe] at h1 ⊢
  refine h1.congr_deriv ?_
  rw [map_zero, add_zero, linearisedGenerator, h.coe, SchwartzMap.laplacian_apply, h.coe,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ), iteratedFDeriv_two_eq hW]
  simp only [EuclideanSpace.basisFun_apply]
  push_cast
  ring

/-! ## 4. The quantisations of linear and quadratic forms -/

theorem temperate_inner (v : Pos d) :
    (fun y : Pos d => ((⟪v, y⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop

/-- `â = a₁·y - i a₂·∇` as an operator of the Schwartz space. -/
def quantLinearS (a : Phase d) : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y => ((⟪a.1, y⟫_ℝ : ℝ) : ℂ)) +
    -(I • lineDerivOpCLM ℂ 𝓢(Pos d, ℂ) a.2)

theorem quantLinearS_coe (a : Phase d) (φ : 𝓢(Pos d, ℂ)) :
    (quantLinearS a φ : Pos d → ℂ) = quantLinear a φ := by
  funext y
  rw [quantLinearS, quantLinear, _root_.add_apply, _root_.neg_apply, _root_.smul_apply,
    lineDerivOpCLM_apply, _root_.add_apply, _root_.neg_apply, _root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temperate_inner a.1),
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, smul_eq_mul, sub_eq_add_neg]

theorem symmOn_quantLinearS (a : Phase d) : SymmOn (quantLinearS a) :=
  (symmOn_mul (temperate_inner a.1)).add (symmOn_lineDeriv a.2)

/-- The product of two quantised linear forms. -/
theorem quantLinear_quantLinear (l m : Phase d) (φ : 𝓢(Pos d, ℂ)) (y : Pos d) :
    quantLinear l (quantLinear m φ) y =
      (⟪l.1, y⟫_ℝ : ℝ) * (⟪m.1, y⟫_ℝ : ℝ) * φ y - I * (⟪l.1, y⟫_ℝ : ℝ) * fderiv ℝ φ y m.2 -
        I * (⟪m.1, y⟫_ℝ : ℝ) * fderiv ℝ φ y l.2 - I * (⟪m.1, l.2⟫_ℝ : ℝ) * φ y -
          fderiv ℝ (fderiv ℝ φ) y l.2 m.2 := by
  have h1 : HasFDerivAt (fun y : Pos d => ((⟪m.1, y⟫_ℝ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ m.1)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y (innerSL ℝ m.1).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((((φ.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y).hasFDerivAt
  have h3 := (h1.fun_mul (φ.hasFDerivAt y)).fun_sub
    ((h2.clm_apply (hasFDerivAt_const m.2 y)).const_mul I)
  rw [quantLinear, show quantLinear m φ = fun y => ((⟪m.1, y⟫_ℝ : ℝ) : ℂ) * φ y -
    I * fderiv ℝ φ y m.2 from rfl, h3.fderiv]
  simp
  linear_combination (fderiv ℝ (fderiv ℝ φ) y l.2 m.2) * I_sq

/-- If `{ℓ,m} = 0`, then `ℓ̂` and `m̂` commute. -/
theorem quantLinearS_comm {l m : Phase d} (h : pair l (hamVec m) = 0) (φ : 𝓢(Pos d, ℂ)) :
    quantLinearS l (quantLinearS m φ) = quantLinearS m (quantLinearS l φ) := by
  ext y
  have h1 : (⟪l.1, m.2⟫_ℝ : ℝ) = ⟪m.1, l.2⟫_ℝ := by
    simp only [pair, hamVec, inner_neg_right] at h
    rw [real_inner_comm l.2 m.1]; linarith
  have h2 : fderiv ℝ (fderiv ℝ φ) y l.2 m.2 = fderiv ℝ (fderiv ℝ φ) y m.2 l.2 :=
    ((φ.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)) l.2 m.2
  rw [quantLinearS_coe, quantLinearS_coe, quantLinearS_coe, quantLinearS_coe,
    quantLinear_quantLinear, quantLinear_quantLinear, h1, h2]
  ring

/-- `Q̂ = ℓ̂m̂ + (c/2)ℓ̂²` as an operator of the Schwartz space. -/
def quantQuadS (l m : Phase d) (c : ℝ) : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ) :=
  (quantLinearS l).comp (quantLinearS m) +
    ((c / 2 : ℝ) : ℂ) • (quantLinearS l).comp (quantLinearS l)

theorem quantQuadS_coe (l m : Phase d) (c : ℝ) (φ : 𝓢(Pos d, ℂ)) :
    (quantQuadS l m c φ : Pos d → ℂ) = quantQuad l m c φ := by
  funext y
  rw [quantQuadS, quantQuad, _root_.add_apply, _root_.smul_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    quantLinearS_coe, quantLinearS_coe, quantLinearS_coe, quantLinearS_coe, smul_eq_mul]
  push_cast
  rfl

/-- If `{ℓ,m} = 0`, then `Q̂` is symmetric. -/
theorem symmOn_quantQuadS {l m : Phase d} (h : pair l (hamVec m) = 0) (c : ℝ) :
    SymmOn (quantQuadS l m c) :=
  ((symmOn_quantLinearS l).comp (symmOn_quantLinearS m) (quantLinearS_comm h)).add
    (((symmOn_quantLinearS l).comp (symmOn_quantLinearS l) fun _ => rfl).real_smul (c / 2))

end Propagators

end NextOrder
