module

public import NextOrder.Locality.CellEnergyUpper
public import NextOrder.Locality.Main

/-!
# The energies per cell of the statement file

The statement file defines the energy per cell with operators on `L²(ℝ^d; ℂ¹)` and the local energy
`dirichletOn` over `[0,Λ)^d`.  Here: this is `latInf (latt Λ)`, the infimum over families of
orbitals (`kineticE_periodic_eq`), and the terms `B` and `P` do not depend on the choice of the
cell. -/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

/-! ## The cell `[0,Λ)^d` -/

theorem latticeVec_eq (Λ : ℝ) (k : Fin d → ℤ) : latticeVec Λ k = latt Λ k := rfl

theorem isBounded_geomCell (Λ : ℝ) : Bornology.IsBounded (Geom.cell d (.periodic Λ)) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(∑ _j : Fin d, Λ ^ 2), fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  have h := hx j
  rw [Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ h.1 h.2.le 2

theorem isTiling_geomCell {Λ : ℝ} (hΛ : 0 < Λ) :
    IsTiling (latt (d := d) Λ) (Geom.cell d (.periodic Λ)) := by
  refine ⟨?_, fun x => ?_, (isTiling_latt hΛ).finite⟩
  · have : Geom.cell d (.periodic Λ) = ⋂ i, (fun x : Pos d => x i) ⁻¹' Ico 0 Λ := by
      ext x; simp [Geom.cell]
    rw [this]
    exact .iInter fun i => (by fun_prop : Measurable fun x : Pos d => x i) measurableSet_Ico
  · refine ⟨fun i => -⌊x i / Λ⌋, fun i => ?_, fun b hb => ?_⟩
    · have h1 := Int.floor_le (x i / Λ)
      have h2 := Int.lt_floor_add_one (x i / Λ)
      have e : x i = x i / Λ * Λ := by field_simp
      simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply, Int.cast_neg]
      constructor <;> nlinarith
    · funext i
      have h1 := hb i
      simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply] at h1
      have e : x i = x i / Λ * Λ := by field_simp
      have : ⌊x i / Λ⌋ = -b i := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> nlinarith [h1.1, h1.2]
      omega

section ChangeOfCell

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q Q' : Set (Pos d)} {ρ : Pos d → ℝ}

theorem bulkOn_change (hQ : IsTiling v Q) (hQ' : IsTiling v Q')
    (hρ : ∀ a, ∀ᵐ x, ρ (x + v a) = ρ x) : bulkOn Q ρ = bulkOn Q' ρ := by
  rw [bulkOn, bulkOn, hQ.setLIntegral_eq hQ' fun a => (hρ a).mono fun x hx => by rw [hx]]

theorem gradOn_change (hQ : IsTiling v Q) (hQ' : IsTiling v Q')
    (hρ : ∀ a, ∀ᵐ x, ρ (x + v a) = ρ x) : gradOn Q ρ = gradOn Q' ρ := by
  by_cases h : ∃ G, IsLocWeakGradient (fun x => √(ρ x)) G
  · obtain ⟨G, hG⟩ := h
    rw [gradOn_eq hG, gradOn_eq hG]
    refine Finset.sum_congr rfl fun j _ => hQ.setLIntegral_eq hQ' fun a => ?_
    filter_upwards [hG.periodic (a := v a) ((hρ a).mono fun x hx => by rw [hx]) j] with x hx
    rw [hx]
  · have e : ∀ P, gradOn P ρ = ⊤ := fun P => by_contra fun h2 => h (exists_grad_of_gradOn h2)
    rw [e, e]

theorem IsLatDensity.change (hQ : IsTiling v Q) (hQ' : IsTiling v Q') (h : IsLatDensity v Q ρ) :
    IsLatDensity v Q' ρ :=
  ⟨h.nonneg, h.periodic, gradOn_change hQ hQ' h.periodic ▸ h.grad,
    (hQ.setLIntegral_eq hQ' (f := fun x => ENNReal.ofReal (ρ x))
      fun a => (h.periodic a).mono fun x hx => by rw [hx]) ▸ h.mass⟩

/-- The two-sided bound per cell does not depend on the choice of the cell. -/
theorem TwoSidedOn.change (hQ : IsTiling v Q) (hQ' : IsTiling v Q') {C : ℝ≥0}
    (h : TwoSidedOn v Q C) : TwoSidedOn v Q' C := fun ρ hρ => by
  obtain ⟨h1, h2, h3⟩ := h ρ (hρ.change hQ' hQ)
  rw [excOn] at h3
  rw [excOn, ← bulkOn_change hQ hQ' hρ.periodic, ← gradOn_change hQ hQ' hρ.periodic]
  exact ⟨h1, h2, h3⟩

end ChangeOfCell

/-! ## One spin state -/

/-- `L²(ℝ^d; ℂ¹) = L²(ℝ^d; ℂ)`. -/
def spinOne (d : ℕ) : OneBody d 1 ≃ₗᵢ[ℂ] L2 d :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (component (0 : Fin 1) : OneBody d 1 →L[ℂ] L2 d).toLinearMap
      norm_map' := fun f => by
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        have h := sum_enorm_component f
        rw [Fin.sum_univ_one, ← ofReal_norm_sq, ← ofReal_norm_sq] at h
        exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h }
    fun g => ⟨spinEmbed (0 : Fin 1) g, Lp.ext (by
      filter_upwards [coeFn_component (0 : Fin 1) (spinEmbed (0 : Fin 1) g),
        coeFn_spinEmbed (0 : Fin 1) g] with x h1 h2
      exact h1.trans (by rw [h2]; simp))⟩

theorem spinOne_ae (f : OneBody d 1) : spinOne d f =ᵐ[volume] fun x => f x 0 := coeFn_component 0 f

theorem spinOne_shift (a : Pos d) (f : OneBody d 1) :
    spinOne d (NextOrder.shift a f) = Kinetic.shift a (spinOne d f) := by
  refine Lp.ext ?_
  have h1 : NextOrder.shift a f =ᵐ[volume] fun x => f (x - a) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)
  have h2 := (measurePreserving_sub_right (volume : Measure (Pos d))
    a).quasiMeasurePreserving.ae_eq_comp (spinOne_ae f)
  filter_upwards [spinOne_ae (NextOrder.shift a f), h1, shift_ae a (spinOne d f), h2]
    with x a1 a2 a3 a4
  rw [a1, a2, a3]
  exact a4.symm

/-- `ℂ¹ = ℂ` as real normed spaces. -/
def coordOne : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℝ] ℂ where
  toFun x := x 0
  invFun c := EuclideanSpace.single 0 c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; rw [Subsingleton.elim i 0]; simp
  right_inv c := by simp
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

theorem dirichletOn_spinOne (A : Set (Pos d)) (f : OneBody d 1) :
    dirichletOn A (spinOne d f : Pos d → ℂ) =
      dirichletOn A (f : Pos d → EuclideanSpace ℂ (Fin 1)) :=
  (dirichletOn_congr (spinOne_ae f)).trans (dirichletOn_comp_isometry coordOne A f)

theorem lintegral_spinOne (E : Set (Pos d)) (f : OneBody d 1) :
    ∫⁻ x in E, ‖spinOne d f x‖ₑ ^ 2 = ∫⁻ x in E, ‖f x‖ₑ ^ 2 := by
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [spinOne_ae f] with x hx
  rw [hx, enorm_sq_eq_sum, Fin.sum_univ_one]

/-- The operator on `L²(ℝ^d; ℂ)` that belongs to an operator on `L²(ℝ^d; ℂ¹)`. -/
def scalarOp (γ : OneBody d 1 →L[ℂ] OneBody d 1) : L2 d →L[ℂ] L2 d :=
  (spinOne d : OneBody d 1 →L[ℂ] L2 d) ∘L γ ∘L ((spinOne d).symm : L2 d →L[ℂ] OneBody d 1)

/-- The operator on `L²(ℝ^d; ℂ¹)` that belongs to an operator on `L²(ℝ^d; ℂ)`. -/
def vectorOp (γ : L2 d →L[ℂ] L2 d) : OneBody d 1 →L[ℂ] OneBody d 1 :=
  ((spinOne d).symm : L2 d →L[ℂ] OneBody d 1) ∘L γ ∘L (spinOne d : OneBody d 1 →L[ℂ] L2 d)

theorem scalarOp_vectorOp (γ : L2 d →L[ℂ] L2 d) : scalarOp (vectorOp γ) = γ := by
  ext1 f
  simp [scalarOp, vectorOp]

/-- If the density is prescribed on bounded sets, it is prescribed on all measurable sets. -/
theorem density_of_bounded {γ : L2 d →L[ℂ] L2 d} {ρ : Pos d → ℝ}
    (h : ∀ E : Set (Pos d), MeasurableSet E → Bornology.IsBounded E →
      formTrace γ (fun f => ∫⁻ x in E, ‖f x‖ₑ ^ 2) = ∫⁻ x in E, ENNReal.ofReal (ρ x))
    (E : Set (Pos d)) (hE : MeasurableSet E) :
    formTrace γ (fun f => ∫⁻ x in E, ‖f x‖ₑ ^ 2) = ∫⁻ x in E, ENNReal.ofReal (ρ x) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (L2 d)
  have tr : ∀ {E : Set (Pos d)}, MeasurableSet E →
      formTrace γ (fun f => ∫⁻ x in E, ‖f x‖ₑ ^ 2) = ∑' k, ∫⁻ x in E, ‖opSqrt γ (b k) x‖ₑ ^ 2 :=
    fun {E} hE => by
      simp_rw [← enorm_cut_sq hE]
      exact formTrace_eq_tsum γ (cut E) b
  let P : ℕ → Set (Pos d) := fun n => E ∩ {x | ‖x‖ ∈ Ico (n : ℝ) (n + 1)}
  have mP : ∀ n, MeasurableSet (P n) := fun n => hE.inter (measurable_norm measurableSet_Ico)
  have bP : ∀ n, Bornology.IsBounded (P n) := fun n =>
    Metric.isBounded_closedBall.subset (s := P n) (t := Metric.closedBall 0 (n + 1)) fun x hx =>
      mem_closedBall_zero_iff.2 hx.2.2.le
  have dP : Pairwise (Function.onFun Disjoint P) := fun m n hmn =>
    Set.disjoint_left.2 fun x h1 h2 => hmn (by
      have a1 := h1.2.1; have a2 := h1.2.2; have a3 := h2.2.1; have a4 := h2.2.2
      have b1 : (m : ℝ) < n + 1 := by linarith
      have b2 : (n : ℝ) < m + 1 := by linarith
      norm_cast at b1 b2
      omega)
  have uP : E = ⋃ n, P n := by
    ext x
    refine ⟨fun hx => mem_iUnion.2 ⟨⌊‖x‖⌋₊, hx, Nat.floor_le (norm_nonneg x),
      Nat.lt_floor_add_one _⟩, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact hn.1
  rw [tr hE, uP, lintegral_iUnion mP dP]
  simp_rw [lintegral_iUnion mP dP]
  rw [tsum_comm]
  exact tsum_congr fun n => by rw [← tr (mP n), h _ (mP n) (bP n)]

/-- **The energy per cell of the statement file is the infimum over families of orbitals.** -/
theorem kineticE_periodic_eq {Λ : ℝ} (hΛ : 0 < Λ) {ρ : Pos d → ℝ}
    (hρ : IsLatDensity (latt Λ) (Geom.cell d (.periodic Λ)) ρ) :
    kineticE (.periodic Λ) ρ = latInf (latt Λ) ρ := by
  have hQ := isTiling_geomCell (d := d) hΛ
  have hb := isBounded_geomCell (d := d) Λ
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (L2 d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (L2 d) := Lp.SecondCountableTopology
  have hw : Countable w := countable_basis b
  have tr : ∀ {γ : OneBody d 1 →L[ℂ] OneBody d 1}, 0 ≤ γ → ∀ q : L2 d → ℝ≥0∞,
      formTrace (scalarOp γ) q = formTrace γ fun f => q (spinOne d f) := fun h q =>
    formTrace_unitary (spinOne d) h q
  have en : ∀ {γ : OneBody d 1 →L[ℂ] OneBody d 1}, 0 ≤ γ → kineticPerCell Λ γ =
      formTrace (scalarOp γ) fun f => dirichletOn (Geom.cell d (.periodic Λ)) (f : Pos d → ℂ) :=
    fun h => by
      rw [tr h]; simp only [dirichletOn_spinOne]; rfl
  refine le_antisymm ?_ ?_
  · refine le_iInf fun g => le_iInf fun hg => le_iInf fun hd => ?_
    obtain ⟨γ, h0, h1, h2, h3, h4⟩ := exists_operator_of_family hQ hg hd b
    have p0 : 0 ≤ vectorOp γ := unitary_conj_nonneg (spinOne d).symm h0
    refine (iInf₂_le (vectorOp γ) ⟨p0, unitary_conj_le_one (spinOne d).symm h1,
      fun k f => ?_, fun E hE _ => ?_⟩).trans_eq ?_
    · rw [en p0, scalarOp_vectorOp, cellEnergy_eq hQ hb h0 h2 b, h4]
    · refine (spinOne d).injective ?_
      rw [spinOne_shift]
      simp only [vectorOp, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        LinearIsometryEquiv.apply_symm_apply, spinOne_shift, latticeVec_eq, h2]
    · rw [← h3 E hE]
      refine Eq.trans ?_ (congrArg (fun T => formTrace T _) (scalarOp_vectorOp γ))
      rw [tr p0]; simp only [lintegral_spinOne]; rfl
  · refine le_iInf₂ fun γ hγ => ?_
    have p0 : 0 ≤ scalarOp γ := unitary_conj_nonneg (spinOne d) hγ.nonneg
    have hc : ∀ a f, scalarOp γ (Kinetic.shift (latt Λ a) f) =
        Kinetic.shift (latt Λ a) (scalarOp γ f) := fun a f => by
      obtain ⟨f, rfl⟩ := (spinOne d).surjective f
      rw [← spinOne_shift]
      simp only [scalarOp, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        LinearIsometryEquiv.symm_apply_apply]
      rw [← spinOne_shift, ← latticeVec_eq, hγ.comm_shift]
    rw [en hγ.nonneg, cellEnergy_eq hQ hb p0 hc b]
    refine exists_family_of_operator hQ hρ p0 (unitary_conj_le_one (spinOne d) hγ.le_one) hc
      (density_of_bounded fun E hE hEb => ?_) b
    rw [← hγ.density E hE hEb, tr hγ.nonneg]
    simp only [lintegral_spinOne]; rfl

end NextOrder.Loc
