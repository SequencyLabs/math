module

public import NextOrder.Examples.Circles
public import NextOrder.Dynamics.SignMore

/-!
# The sign exponent of the circles is constant (node X32)

`W` has a profile with `Lm = 1` that agrees with the profile of the fish-eye for `-1 < ζ < y₁`.
Then `μ(z)` has the same value at all points `z` of the energy surface with
`(1-y₁²)^{1/2} < L(z) < 1` (`signExp_circles`).

1. *Every such point is good*, i.e. `(M-1)² = 0` for the return map `M = dΦ^τ(z)`
   (`isGood_circles`).  This holds for almost every `z`, hence on a dense set of parameters; `M` is
   continuous because `τ = π/L³` is; and the condition is closed.
2. *Rotations.*  For `g ∈ O(d)` and `G = (g,g)`: `Φ^t(Gz) = GΦ^t(z)`, so `dΦ^t(Gz) = G dΦ^t(z) G⁻¹`,
   and `det(A+iB)` does not change.  So `μ(Gz) = μ(z)` (`signExp_rot`).
3. Every point is `G z(L,α)`, where `z(L,α)`, `(1-y₁²)^{1/2} < L < 1`, `α ∈ ℝ`, is a continuous
   family of points in a fixed plane (`exists_rot_eq`).  On this connected set `μ` is constant.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open Kinetic (Pos)
open scoped InnerProductSpace ContDiff ENNReal

namespace NextOrder.Ex

variable {d : ℕ} {W : Pos d → ℝ} {U u Z : ℝ → ℝ} {y₁ : ℝ}

/-! ### Rotations -/

/-- The rotation `(x,p) ↦ (gx,gp)` of phase space. -/
def rot (g : Pos d ≃ₗᵢ[ℝ] Pos d) : Phase d ≃L[ℝ] Phase d :=
  g.toContinuousLinearEquiv.prodCongr g.toContinuousLinearEquiv

namespace Rot

variable (g : Pos d ≃ₗᵢ[ℝ] Pos d)

@[simp] theorem rot_apply (z : Phase d) : rot g z = (g z.1, g z.2) := rfl

@[simp] theorem rot_symm_apply (z : Phase d) : (rot g).symm z = (g.symm z.1, g.symm z.2) := rfl

theorem gradient_comp (hW : Differentiable ℝ W) (hg : ∀ x, W (g x) = W x) (x : Pos d) :
    gradient W (g x) = g (gradient W x) := by
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨v, rfl⟩ := g.surjective v
  have h1 : fderiv ℝ W x v = fderiv ℝ W (g x) (g v) := by
    have h2 := ((hW (g x)).hasFDerivAt.comp x g.toContinuousLinearEquiv.hasFDerivAt).fderiv
    have h3 : W ∘ g = W := funext hg
    change fderiv ℝ (W ∘ g) x = _ at h2
    rw [h3] at h2
    rw [h2]; rfl
  rw [g.inner_map_map, gradient, gradient, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, h1]

theorem flow_rot (hW : IsPotential W) (hg : ∀ x, W (g x) = W x) (t : ℝ) (z : Phase d) :
    flow W t (rot g z) = rot g (flow W t z) := by
  have h1 := Dyn.flow_equivariant hW (rot g) (rot g : Phase d →L[ℝ] Phase d) 1
    (fun z => (rot g).hasFDerivAt) (fun z => ?_) t z
  · rwa [one_mul] at h1
  · have h2 := gradient_comp g (hW.smooth.differentiable (by simp)) hg z.1
    ext1 <;> simp [hamField, h2]

/-- `dΦ^t(Gz) = G dΦ^t(z) G⁻¹`. -/
theorem fderiv_flow_rot (hW : IsPotential W) (hg : ∀ x, W (g x) = W x) (t : ℝ) (z : Phase d) :
    fderiv ℝ (flow W t) (rot g z) = ((rot g : Phase d →L[ℝ] Phase d).comp
      (fderiv ℝ (flow W t) z)).comp ((rot g).symm : Phase d →L[ℝ] Phase d) := by
  have h1 : flow W t = (rot g) ∘ flow W t ∘ (rot g).symm := funext fun y => by
    have := flow_rot g hW hg t ((rot g).symm y)
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  conv_lhs => rw [h1]
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem period_rot (hW : IsPotential W) (hg : ∀ x, W (g x) = W x) (z : Phase d) :
    period W (rot g z) = period W z := by
  simp only [period, flow_rot g hW hg, (rot g).injective.eq_iff]

/-! ### `det(A+iB)` does not change -/

/-- The matrix of a linear map of `ℝ^d`, with complex entries. -/
def cmat (A : Pos d →ₗ[ℝ] Pos d) : CMat d :=
  (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A).map Complex.ofRealHom

theorem cmat_apply (A : Pos d →ₗ[ℝ] Pos d) (i j : Fin d) : cmat A i j = ((A (eb j)) i : ℂ) := by
  simp [cmat, LinearMap.toMatrix_apply]

theorem cmat_comp (A B : Pos d →ₗ[ℝ] Pos d) : cmat (A ∘ₗ B) = cmat A * cmat B := by
  rw [cmat, LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Matrix.map_mul,
    cmat, cmat]

theorem cmat_id : cmat (LinearMap.id : Pos d →ₗ[ℝ] Pos d) = 1 := by
  rw [cmat, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The upper blocks `A`, `B` of a linear map of phase space. -/
theorem gaussDet_eq_cmat (M : Phase d →L[ℝ] Phase d) : gaussDet M =
    (cmat (LinearMap.fst ℝ _ _ ∘ₗ (M : Phase d →ₗ[ℝ] Phase d) ∘ₗ LinearMap.inl ℝ _ _) +
      Complex.I • cmat (LinearMap.fst ℝ _ _ ∘ₗ (M : Phase d →ₗ[ℝ] Phase d) ∘ₗ
        LinearMap.inr ℝ _ _)).det := by
  rw [gaussDet]
  congr 1

theorem gaussDet_conj (M : Phase d →L[ℝ] Phase d) :
    gaussDet (((rot g : Phase d →L[ℝ] Phase d).comp M).comp
      ((rot g).symm : Phase d →L[ℝ] Phase d)) = gaussDet M := by
  set P : CMat d := cmat (g.toLinearEquiv : Pos d →ₗ[ℝ] Pos d) with hP
  set Q : CMat d := cmat (g.symm.toLinearEquiv : Pos d →ₗ[ℝ] Pos d) with hQ
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, ← cmat_comp, ← cmat_id]
    congr 1
    ext1 x
    exact g.apply_symm_apply x
  set A := LinearMap.fst ℝ (Pos d) (Pos d) ∘ₗ (M : Phase d →ₗ[ℝ] Phase d) ∘ₗ
    LinearMap.inl ℝ (Pos d) (Pos d) with hA
  set B := LinearMap.fst ℝ (Pos d) (Pos d) ∘ₗ (M : Phase d →ₗ[ℝ] Phase d) ∘ₗ
    LinearMap.inr ℝ (Pos d) (Pos d) with hB
  have h1 : cmat (LinearMap.fst ℝ _ _ ∘ₗ ((((rot g : Phase d →L[ℝ] Phase d).comp M).comp
      ((rot g).symm : Phase d →L[ℝ] Phase d) : Phase d →L[ℝ] Phase d) :
        Phase d →ₗ[ℝ] Phase d) ∘ₗ LinearMap.inl ℝ _ _) = P * cmat A * Q := by
    rw [hP, hQ, ← cmat_comp, ← cmat_comp]
    congr 1
    ext1 x
    simp [hA]
  have h2 : cmat (LinearMap.fst ℝ _ _ ∘ₗ ((((rot g : Phase d →L[ℝ] Phase d).comp M).comp
      ((rot g).symm : Phase d →L[ℝ] Phase d) : Phase d →L[ℝ] Phase d) :
        Phase d →ₗ[ℝ] Phase d) ∘ₗ LinearMap.inr ℝ _ _) = P * cmat B * Q := by
    rw [hP, hQ, ← cmat_comp, ← cmat_comp]
    congr 1
    ext1 x
    simp [hB]
  rw [gaussDet_eq_cmat, gaussDet_eq_cmat, h1, h2,
    show P * cmat A * Q + Complex.I • (P * cmat B * Q) =
      P * (cmat A + Complex.I • cmat B) * Q by
        rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul],
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPQ, Matrix.det_one, one_mul]

/-- **The sign exponent is invariant under rotations.** -/
theorem signExp_rot (hW : IsPotential W) (hg : ∀ x, W (g x) = W x) (z : Phase d) :
    signExp W (rot g z) = signExp W z := by
  have h1 (t : ℝ) : gaussDet (fderiv ℝ (flow W t) (rot g z)) =
      gaussDet (fderiv ℝ (flow W t) z) := by
    rw [fderiv_flow_rot g hW hg, gaussDet_conj]
  have h2 (s : ℝ) : gaussDet (returnPath W (rot g z) s) = gaussDet (returnPath W z s) := by
    rw [← gaussDet_conj g (returnPath W z s)]
    congr 1
    rw [returnPath, period_rot g hW hg, fderiv_flow_rot g hW hg, returnPath]
    refine ContinuousLinearMap.ext fun v => ?_
    change v + s • (rot g (_) - v) = rot g ((rot g).symm v + s • (_ - (rot g).symm v))
    rw [map_add, map_smul, map_sub, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [signExp, signExp]
  rw [funext h1, funext h2, period_rot g hW hg]

/-- Any two orthonormal vectors are the images of `e_i`, `e_j`, `i ≠ j`. -/
theorem exists_map_eq {i j : Fin d} (hij : i ≠ j) {e f : Pos d} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℝ = 0) : ∃ g : Pos d ≃ₗᵢ[ℝ] Pos d, g (eb i) = e ∧ g (eb j) = f := by
  let v : Fin d → Pos d := fun k => if k = i then e else f
  have hvi : v i = e := by simp [v]
  have hvj : v j = f := by simp [v, hij.symm]
  have hfe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm, hef]
  have hv : Orthonormal ℝ (({i, j} : Set (Fin d)).domRestrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl | rfl⟩
      · change ‖v k‖ = 1; rw [hvi, he]
      · change ‖v k‖ = 1; rw [hvj, hf]
    · rintro ⟨k, rfl | rfl⟩ ⟨l, rfl | rfl⟩ hkl
      · exact absurd rfl hkl
      · change ⟪v k, v l⟫_ℝ = 0; rw [hvi, hvj, hef]
      · change ⟪v k, v l⟫_ℝ = 0; rw [hvi, hvj, hfe]
      · exact absurd rfl hkl
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, ?_, ?_⟩
  · rw [b.repr_symm_single, hb i (by simp), hvi]
  · rw [b.repr_symm_single, hb j (by simp), hvj]

/-- A potential with a radial profile is invariant under rotations. -/
theorem comp_eq {Lm : ℝ} (h : RadialProfile W Lm U u Z) (x : Pos d) : W (g x) = W x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · have h1 := h.eq x hx
    have h2 := h.eq (g x) (by simpa using hx)
    rw [g.norm_map, ← h1] at h2
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)) h2

/-- A rotation maps the curve in the plane of `(e,f)` to the one in the plane of `(ge,gf)`. -/
theorem rot_curve (L R α : ℝ) (e f : Pos d) :
    rot g (curve U u L R α e f α) = curve U u L R α (g e) (g f) α := by
  rw [Orbit.curve_self, Orbit.curve_self]
  simp

end Rot

/-! ### The points of the circles are good -/

/-- `(M-1)² = 0` is a closed condition. -/
theorem Circ.isClosed_isUnip : IsClosed {M : Phase d →L[ℝ] Phase d | Dyn.IsUnip M} := by
  simp only [Dyn.IsUnip, ofPred_forall]
  refine isClosed_iInter fun v => isClosed_eq ?_ ?_
  · exact continuous_id.clm_apply
      ((continuous_id.clm_apply continuous_const).sub continuous_const)
  · exact (continuous_id.clm_apply continuous_const).sub continuous_const

theorem Circ.continuous_angMom : Continuous (angMom (d := d)) := by unfold angMom; fun_prop

theorem isGood_circles (hd : 2 ≤ d) (hW : IsPotential W) (h : RadialProfile W 1 U u Z)
    (hy : y₁ ∈ Ioc 0 1)
    (hu : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2) ∧ U ζ = Real.artanh ζ) {z : Phase d}
    (hz : z ∈ shell W) (hL : angMom z ∈ Ioo √(1 - y₁ ^ 2) 1) : Dyn.IsGood W z := by
  have hWc : Continuous W := hW.smooth.continuous
  -- almost every parameter gives a good point
  have h1 : ∀ᵐ y : Phase d, y.2 ≠ 0 →
      (shellMap W y ∈ closedPts W → Dyn.IsGood W (shellMap W y)) := by
    refine (Dyn.ae_liouvilleOn_iff_ae (by omega) hWc.measurable hW.pos ?_).1
      (Dyn.ae_isGood (by omega) hW)
    have e : {z : Phase d | z ∈ closedPts W → Dyn.IsGood W z} =
        (closedPts W)ᶜ ∪ {z | Dyn.IsGood W z} := by
      ext y; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (Dyn.measurableSet_closedPts hW).compl.union (Dyn.measurableSet_isGood hW)
  have h2 := Measure.dense_of_ae h1
  -- the parameters of the circles
  have hs : ContinuousOn (shellMap W) {y : Phase d | y.2 ≠ 0} := by
    unfold shellMap
    have h3 : ContinuousOn (fun y : Phase d => √(W y.1) / ‖y.2‖) {y : Phase d | y.2 ≠ 0} := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (Real.continuous_sqrt.comp (hWc.comp continuous_fst)).continuousOn
      · exact continuous_snd.norm.continuousOn
      · exact fun y hy => norm_ne_zero_iff.2 hy
    exact continuousOn_fst.prodMk (h3.smul continuousOn_snd)
  have hV : IsOpen {y : Phase d | y.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  set N : Set (Phase d) := {y | y.2 ≠ 0} ∩ (angMom ∘ shellMap W) ⁻¹' Ioo √(1 - y₁ ^ 2) 1 with hN
  have hNo : IsOpen N :=
    (Circ.continuous_angMom.comp_continuousOn hs).isOpen_inter_preimage hV isOpen_Ioo
  have hz0 : z.2 ≠ 0 := fun h0 => by
    have h3 : ‖z.2‖ ^ 2 = W z.1 := hz
    rw [h0, norm_zero] at h3
    have := hW.pos z.1
    simp at h3
    linarith
  have hzs := Dyn.shellMap_of_mem_shell hz
  have hzN : z ∈ N := ⟨hz0, by simpa [hzs] using hL⟩
  let F : Phase d → Phase d →L[ℝ] Phase d := fun y =>
    Dyn.orbPath W (shellMap W y) (Real.pi / angMom (shellMap W y) ^ 3)
  have hF : ContinuousOn F N := by
    have h3 : ContinuousOn (shellMap W) N := hs.mono inter_subset_left
    have h4 : ContinuousOn (fun y => angMom (shellMap W y)) N :=
      Circ.continuous_angMom.comp_continuousOn h3
    exact (Dyn.continuous_orbPath hW).comp_continuousOn
      (h3.prodMk (continuousOn_const.div (h4.pow 3) fun y hy =>
        (pow_pos (Circ.mem_Ioo_zero hy.2).1 3).ne'))
  have h3 : z ∈ closure (N ∩ _) := h2.open_subset_closure_inter hNo hzN
  have h4 : F z ∈ closure {M : Phase d →L[ℝ] Phase d | Dyn.IsUnip M} := by
    refine ((hF z hzN).mono inter_subset_left).mem_closure h3 ?_
    rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    obtain ⟨h5, h6, -⟩ := radial_circles hW h hy hu (Dyn.shellMap_mem_shell hW.pos hy1) hy2
    have h7 := (hy3 hy1 h5).unip
    rw [Dyn.monodromy, h6] at h7
    exact h7
  rw [Circ.isClosed_isUnip.closure_eq] at h4
  obtain ⟨h5, h6, -⟩ := radial_circles hW h hy hu hz hL
  refine ⟨h5, ?_⟩
  rw [Dyn.monodromy, h6]
  have h7 : Dyn.IsUnip (F z) := h4
  simpa only [F, hzs] using h7

/-! ### The sign exponent -/

/-- **X32.**  `μ` is constant on the circles. -/
theorem signExp_circles (hd : 2 ≤ d) (hW : IsPotential W) (h : RadialProfile W 1 U u Z)
    (hy : y₁ ∈ Ioc 0 1)
    (hu : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2) ∧ U ζ = Real.artanh ζ) :
    ∃ μ₀ : ℕ, ∀ z ∈ shell W, angMom z ∈ Ioo √(1 - y₁ ^ 2) 1 → signExp W z = μ₀ := by
  set L₁ := √(1 - y₁ ^ 2) with hL₁
  have hL₁1 : L₁ < 1 := by
    rw [hL₁, Real.sqrt_lt' one_pos]; nlinarith [pow_pos hy.1 2]
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have he : ‖(eb i : Pos d)‖ = 1 := by simp
  have hf : ‖(eb j : Pos d)‖ = 1 := by simp
  have hef : ⟪(eb i : Pos d), eb j⟫_ℝ = 0 := by simp [EuclideanSpace.inner_single_left, hij]
  -- the points `z(L,α)`
  let c : ℝ × ℝ → Phase d := fun q => curve U u q.1 (rad 1 q.1) q.2 (eb i) (eb j) q.2
  let Q : Set (ℝ × ℝ) := Ioo L₁ 1 ×ˢ univ
  have hQ0 : ∀ q ∈ Q, q.1 ∈ Ioo 0 1 := fun q hq => Circ.mem_Ioo_zero hq.1
  have hc1 : ∀ q ∈ Q, c q ∈ shell W := fun q hq =>
    Orbit.curve_mem_shell h (hQ0 q hq) he hf hef _ _
  have hc2 : ∀ q ∈ Q, angMom (c q) = q.1 := fun q hq =>
    Orbit.angMom_curve he hf hef (hQ0 q hq).1.le _ _ _
  have hcc : ContinuousOn c Q := by
    have h1 : c = fun q => (Real.exp (U (rad 1 q.1 * Real.sin q.2)) • eb i,
      (Real.exp (U (rad 1 q.1 * Real.sin q.2)))⁻¹ •
        ((rad 1 q.1 * Real.cos q.2) • eb i + q.1 • eb j)) := funext fun q => Orbit.curve_self ..
    have hr : Continuous (rad 1) := by unfold rad; fun_prop
    have h2 : ContinuousOn (fun q : ℝ × ℝ => Real.exp (U (rad 1 q.1 * Real.sin q.2))) Q := by
      refine Real.continuous_exp.comp_continuousOn ((Orbit.U_cont h).comp (by fun_prop) ?_)
      intro q hq
      exact Orbit.mul_sin_mem (Orbit.rad_pos (hQ0 q hq)).le (Orbit.rad_lt (hQ0 q hq)) q.2
    rw [h1]
    refine (h2.smul continuousOn_const).prodMk ((h2.inv₀ fun q _ => (Real.exp_pos _).ne').smul ?_)
    fun_prop
  have hconst : ∀ q ∈ Q, ∀ q' ∈ Q, signExp W (c q) = signExp W (c q') := by
    intro q hq q' hq'
    refine Dyn.signExp_const_of_isGood hW (S := c '' Q) ?_ ?_ ?_ (mem_image_of_mem c hq)
      (mem_image_of_mem c hq')
    · rintro _ ⟨q, hq, rfl⟩
      exact isGood_circles hd hW h hy hu (hc1 q hq) (by rw [hc2 q hq]; exact hq.1)
    · exact (isPreconnected_Ioo.prod isPreconnected_univ).image c hcc
    · have h1 : ContinuousOn (fun z : Phase d => Real.pi / angMom z ^ 3) (c '' Q) := by
        refine continuousOn_const.div (Circ.continuous_angMom.pow 3).continuousOn ?_
        rintro _ ⟨q, hq, rfl⟩
        rw [hc2 q hq]
        exact (pow_pos (hQ0 q hq).1 3).ne'
      refine h1.congr ?_
      rintro _ ⟨q, hq, rfl⟩
      exact (radial_circles hW h hy hu (hc1 q hq) (by rw [hc2 q hq]; exact hq.1)).2.1
  obtain ⟨L₂, hL₂⟩ := exists_between hL₁1
  refine ⟨signExp W (c (L₂, 0)), fun z hz hL => ?_⟩
  obtain ⟨α, e, f, he', hf', hef', h1⟩ := Orbit.exists_curve_eq h hz (Circ.mem_Ioo_zero hL)
  obtain ⟨g, rfl, rfl⟩ := Rot.exists_map_eq hij he' hf' hef'
  rw [← Rot.rot_curve] at h1
  rw [← h1, Rot.signExp_rot g hW (Rot.comp_eq g h)]
  exact hconst (angMom z, α) ⟨hL, mem_univ _⟩ (L₂, 0) ⟨hL₂, mem_univ _⟩

end NextOrder.Ex
