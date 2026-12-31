import Results.Wall.Filters

/-! Package A49: smooth orbitals in the window are dense; Gram-Schmidt is continuous. -/

set_option autoImplicit false

open MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.DenseAux

/-- The orbitals represented by functions in `C_c^∞(U; ℂ²)`. -/
def smoothSub (U : Set E3) : Submodule ℂ Orbital where
  carrier := {φ | SmoothIn U φ}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, Lp.coeFn_zero _ _ _⟩
    simp
  add_mem' := by
    rintro a b ⟨a', ha, hac, has, hae⟩ ⟨b', hb, hbc, hbs, hbe⟩
    refine ⟨a' + b', ha.add hb, hac.add hbc,
      (tsupport_add a' b').trans (Set.union_subset has hbs), ?_⟩
    filter_upwards [Lp.coeFn_add a b, hae, hbe] with x h1 h2 h3
    rw [h1, Pi.add_apply, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro c a ⟨a', ha, hac, has, hae⟩
    refine ⟨c • a', ha.const_smul c, hac.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) a').trans has, ?_⟩
    filter_upwards [Lp.coeFn_smul c a, hae] with x h1 h2
    rw [h1, Pi.smul_apply, Pi.smul_apply, h2]

/-- Smooth orbitals in `U` are dense among the orbitals in `U`. -/
theorem mem_closure_smooth {U : Set E3} (hU : IsOpen U) {φ : Orbital} (hφ : SuppIn U φ) :
    φ ∈ (smoothSub U).topologicalClosure := by
  set N : Submodule ℂ Orbital := LinearMap.ker
    (LpToLpRestrictCLM E3 (EuclideanSpace ℂ (Fin 2)) ℂ volume 2 Uᶜ).toLinearMap with hNdef
  have hN : ∀ χ : Orbital, χ ∈ N ↔ SuppIn U χ := by
    intro χ
    have h1 := LpToLpRestrictCLM_coeFn (X := E3) (μ := volume) (p := 2) ℂ Uᶜ χ
    have h2 : χ ∈ N ↔ LpToLpRestrictCLM E3 (EuclideanSpace ℂ (Fin 2)) ℂ volume 2 Uᶜ χ = 0 :=
      Iff.rfl
    rw [h2, Lp.eq_zero_iff_ae_eq_zero]
    unfold SuppIn
    have h3 : (∀ᵐ x, x ∉ U → χ x = 0) ↔ ∀ᵐ x ∂volume.restrict Uᶜ, χ x = 0 := by
      rw [ae_restrict_iff' hU.measurableSet.compl]
      rfl
    rw [h3]
    constructor
    · intro h
      filter_upwards [h, h1] with x e1 e2
      rw [← e2, e1]
      rfl
    · intro h
      filter_upwards [h, h1] with x e1 e2
      rw [e2, e1]
      rfl
  set P := (smoothSub U).topologicalClosure with hPdef
  have hPc : IsClosed (P : Set Orbital) := (smoothSub U).isClosed_topologicalClosure
  have : CompleteSpace P := hPc.completeSpace_coe
  have hPN : P ≤ N := by
    refine Submodule.topologicalClosure_minimal _ (fun χ hχ => ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rw [hN]
    obtain ⟨χ', -, -, hs, he⟩ := hχ
    filter_upwards [he] with x hx hxU
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxU (hs h)
  set r := φ - P.starProjection φ with hr
  have hrs : SuppIn U r := (hN r).1 (N.sub_mem ((hN φ).2 hφ)
    (hPN (P.starProjection_apply_mem φ)))
  have hro : r ∈ Pᗮ := P.sub_starProjection_mem_orthogonal φ
  have hcomp : ∀ σ : Fin 2, ∀ᵐ x, x ∈ U → (r x) σ = 0 := by
    intro σ
    have hm : MemLp (fun x => (r x) σ) 2 volume :=
      (EuclideanSpace.proj σ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).comp_memLp' (Lp.memLp r)
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hm.locallyIntegrable one_le_two).locallyIntegrableOn U) fun g hg hgc hgs => ?_
    set w : E3 → EuclideanSpace ℂ (Fin 2) := fun x => g x • EuclideanSpace.single σ (1 : ℂ)
      with hw
    have hwd : ContDiff ℝ ∞ w := hg.smul contDiff_const
    have hwc : HasCompactSupport w := hgc.smul_right
    have hwm : MemLp w 2 volume := hwd.continuous.memLp_of_hasCompactSupport hwc
    have hws : hwm.toLp w ∈ smoothSub U :=
      ⟨w, hwd, hwc, (tsupport_smul_subset_left g _).trans hgs, hwm.coeFn_toLp⟩
    have h0 : (inner ℂ (hwm.toLp w) r : ℂ) = 0 :=
      Submodule.inner_right_of_mem_orthogonal ((smoothSub U).le_topologicalClosure hws) hro
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hwm.coeFn_toLp] with x hx
    rw [hx, hw]
    change g x • (r x) σ = inner ℂ (g x • EuclideanSpace.single σ (1 : ℂ)) (r x)
    rw [← Complex.coe_smul (g x) (EuclideanSpace.single σ (1 : ℂ)), inner_smul_left,
      EuclideanSpace.inner_single_left, Complex.conj_ofReal, map_one, one_mul, Complex.real_smul]
  have h0 : r = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hrs, hcomp 0, hcomp 1] with x h1 h2 h3
    by_cases hx : x ∈ U
    · refine PiLp.ext fun σ => ?_
      fin_cases σ
      · exact h2 hx
      · exact h3 hx
    · exact h1 hx
  rw [hr, sub_eq_zero] at h0
  rw [h0]
  exact P.starProjection_apply_mem φ

/-! ### Gram-Schmidt near an orthonormal family -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The projection on one vector of Gram-Schmidt in terms of the normed vector. -/
theorem starProjection_gramSchmidt {N : ℕ} (f : Fin N → E) (j : Fin N) (x : E) :
    (ℂ ∙ gramSchmidt ℂ f j).starProjection x
      = (inner ℂ (gramSchmidtNormed ℂ f j) x : ℂ) • gramSchmidtNormed ℂ f j := by
  rw [Submodule.starProjection_singleton, gramSchmidtNormed, inner_smul_left, smul_smul]
  congr 1
  rw [map_inv₀, RCLike.conj_ofReal]
  push_cast
  ring

/-- Gram-Schmidt is continuous at orthonormal families. -/
theorem tendsto_gramSchmidtNormed {N : ℕ} {u : Fin N → E} (hu : Orthonormal ℂ u)
    {w : ℕ → Fin N → E} (hw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (u i))) (i : Fin N) :
    Tendsto (fun k => gramSchmidtNormed ℂ (w k) i) atTop (𝓝 (u i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h1 : Tendsto (fun k => gramSchmidt ℂ (w k) i) atTop (𝓝 (u i)) := by
      have h2 : ∀ k, gramSchmidt ℂ (w k) i = w k i - ∑ j ∈ Finset.Iio i,
          (inner ℂ (gramSchmidtNormed ℂ (w k) j) (w k i) : ℂ) • gramSchmidtNormed ℂ (w k) j := by
        intro k
        rw [gramSchmidt_def]
        simp only [starProjection_gramSchmidt]
      have h3 : u i = u i - ∑ j ∈ Finset.Iio i, (inner ℂ (u j) (u i) : ℂ) • u j := by
        rw [Finset.sum_eq_zero, sub_zero]
        intro j hj
        rw [hu.2 (Finset.mem_Iio.1 hj).ne, zero_smul]
      simp only [h2]
      conv => arg 3; rw [h3]
      refine (hw i).sub (tendsto_finsetSum _ fun j hj => ?_)
      have h4 := ih j (Finset.mem_Iio.1 hj)
      exact (h4.inner (hw i)).smul h4
    have h5 : Tendsto (fun k => ((‖gramSchmidt ℂ (w k) i‖ : ℝ) : ℂ)⁻¹) atTop (𝓝 1) := by
      have h6 := (Complex.continuous_ofReal.tendsto _).comp h1.norm
      rw [hu.1 i] at h6
      simpa using h6.inv₀ (by norm_num)
    have h7 := h5.smul h1
    rw [one_smul] at h7
    exact h7

end

end Results.Wall.DenseAux
