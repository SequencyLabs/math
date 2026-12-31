import Results.Wall.PolyApproxSeq.Proj
import Results.Wall.Slices
import Results.Wall.Slices.Weak

/-! Package A55: orthonormal polynomials on a cube, piecewise constants and Poincaré. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos AntisymL2)
open Results.Wall.SlicesAux (WeakD)

noncomputable section

namespace Results.Wall.PolyApx

/-- Lebesgue measure on the cube. -/
abbrev muc (s : ℝ) (q : E3) : Measure E3 := volume.restrict (cell s q)

/-- A cube as a product of intervals. -/
theorem cell_eq (s : ℝ) (q : E3) :
    cell s q = WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Ioo (q i) (q i + s) := by
  ext y
  simp [cell, Set.mem_Ioo]

/-- Cubes are measurable. -/
theorem measurableSet_cube (s : ℝ) (q : E3) : MeasurableSet (cell s q) := by
  rw [cell_eq]
  exact (WithLp.measurable_ofLp 2 _) (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

/-- The volume of a cube. -/
theorem volume_cube (s : ℝ) (q : E3) (hs : 0 ≤ s) :
    volume (cell s q) = ENNReal.ofReal (s ^ 3) := by
  rw [cell_eq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ioo, ← ENNReal.ofReal_pow hs]

instance finite_muc (s : ℝ) (q : E3) : IsFiniteMeasure (muc s q) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have h : cell s q ⊆ cell (max s 0) q := fun y hy a =>
    ⟨(hy a).1, (hy a).2.trans_le (add_le_add le_rfl (le_max_left _ _))⟩
  refine (measure_mono h).trans_lt ?_
  rw [volume_cube _ _ (le_max_right _ _)]
  exact ENNReal.ofReal_lt_top

/-- A polynomial as a function on `ℝ³`. -/
def pe (p : MvPolynomial (Fin 3) ℂ) (x : E3) : ℂ := MvPolynomial.eval (fun i => (x i : ℂ)) p

/-- Polynomials are continuous. -/
theorem continuous_pe (p : MvPolynomial (Fin 3) ℂ) : Continuous (pe p) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))

/-- Polynomials are square integrable on a cube. -/
theorem memLp_pe (p : MvPolynomial (Fin 3) ℂ) (s : ℝ) (q : E3) :
    MemLp (pe p) 2 (muc s q) := by
  have hb : Bornology.IsBounded (cell s q) := by
    refine (Metric.isBounded_closedBall (x := q) (r := Real.sqrt (3 * s ^ 2))).subset
      fun y hy => ?_
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin 3 => s ^ 2) fun i _ => ?_).trans (by simp)
    have h := hy i
    rw [Real.dist_eq, sq_abs]
    exact pow_le_pow_left₀ (by linarith [h.1]) (by linarith [h.2]) 2
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (continuous_pe p).continuousOn
  refine MemLp.of_bound (continuous_pe p).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_cube s q)] with x hx
  exact hC x (subset_closure hx)

/-- Polynomials of degree `< m`, orthonormal on the cube. -/
theorem poly_onb (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (q : E3) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 3) ℂ) (e : Fin r → Lp ℂ 2 (muc s q)),
      Orthonormal ℂ e ∧ (∀ i, (p i).totalDegree < m) ∧ (∀ i, e i =ᵐ[muc s q] pe (p i)) ∧
      ∀ q' : MvPolynomial (Fin 3) ℂ, q'.totalDegree < m → ∀ g : Lp ℂ 2 (muc s q),
        (∀ i, (inner ℂ (e i) g : ℂ) = 0) → ∫ x, conj (g x) * pe q' x ∂muc s q = 0 := by
  set V := MvPolynomial.restrictTotalDegree (Fin 3) ℂ (m - 1) with hV
  let T : V →ₗ[ℂ] Lp ℂ 2 (muc s q) :=
    { toFun := fun p => (memLp_pe p.1 s q).toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp [pe])
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _
          (Eventually.of_forall fun x => by simp [pe, MvPolynomial.smul_eval]) }
  set E := LinearMap.range T with hE
  have : FiniteDimensional ℂ E := by rw [hE]; infer_instance
  set b := stdOrthonormalBasis ℂ E with hb
  have hp : ∀ i, ∃ p : V, T p = ((b i : E) : Lp ℂ 2 (muc s q)) := fun i =>
    LinearMap.mem_range.1 (b i).2
  choose p hp using hp
  have deg : ∀ q' : MvPolynomial (Fin 3) ℂ, q' ∈ V ↔ q'.totalDegree < m := fun q' => by
    rw [hV, MvPolynomial.mem_restrictTotalDegree]; omega
  refine ⟨_, fun i => (p i).1, fun i => ((b i : E) : Lp ℂ 2 (muc s q)),
    b.orthonormal.comp_linearIsometry E.subtypeₗᵢ, fun i => (deg _).1 (p i).2, fun i => ?_,
    fun q' hq g hg => ?_⟩
  · change (b i : Lp ℂ 2 (muc s q)) =ᵐ[muc s q] pe (p i).1
    rw [← hp i]
    exact (memLp_pe (p i).1 s q).coeFn_toLp
  · set w : V := ⟨q', (deg _).2 hq⟩ with hw
    have h0 : (inner ℂ g (T w) : ℂ) = 0 := by
      have h1 : ∀ v : E, (inner ℂ (v : Lp ℂ 2 (muc s q)) g : ℂ) = 0 := by
        intro v
        rw [← b.sum_repr' v, AddSubmonoidClass.coe_finsetSum, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Submodule.coe_smul, inner_smul_left, hg i, mul_zero]
      rw [inner_eq_zero_symm]
      exact h1 ⟨T w, LinearMap.mem_range_self T w⟩
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pe q' s q).coeFn_toLp] with x hx
    have hx' : (T w) x = pe q' x := hx
    rw [RCLike.inner_apply, hx', mul_comm]

/-- There is a unit vector without electrons. -/
theorem exists_unit : ∃ e : Sec 0, ‖e‖ = 1 := by
  refine ⟨slater (fun i : Fin 0 => i.elim0), ?_⟩
  have h := inner_slater (n := 0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
  rw [Matrix.det_isEmpty, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖slater (N := 0) (fun i : Fin 0 => i.elim0)‖ ^ 2 = 1 :=
    (RCLike.ofReal_inj (K := ℂ)).1 (by rw [RCLike.ofReal_pow, RCLike.ofReal_one]; exact h)
  nlinarith [norm_nonneg (slater (N := 0) (fun i : Fin 0 => i.elim0))]

/-- Poincaré's inequality on a cube for scalar functions. -/
theorem sc_poincare : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E3 → ℂ) (g : Fin 3 → E3 → ℂ),
    MemLp v 2 volume → (∀ b, MemLp (g b) 2 volume) →
    (∀ b, WeakD volume v (g b) (EuclideanSpace.single b 1)) →
    ∀ (s : ℝ) (q : E3), 0 < s →
      ∫ x in cell s q, ‖v x - (((s ^ 3)⁻¹ : ℝ) : ℂ) * ∫ y in cell s q, v y‖ ^ 2
        ≤ C * s ^ 2 * ∑ b, ∫ x in cell s q, ‖g b x‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := poincare_cell
  obtain ⟨e, he⟩ := exists_unit
  refine ⟨C, hC, fun v g hv hg hw s q hs => ?_⟩
  set L : ℂ →L[ℂ] Sec 0 := (ContinuousLinearMap.id ℂ ℂ).smulRight e with hL
  have La : ∀ z : ℂ, L z = z • e := fun z => rfl
  have Ln : ∀ z : ℂ, ‖L z‖ = ‖z‖ := fun z => by rw [La, norm_smul, he, mul_one]
  have key := h 0 (fun x => v x • e) (fun a x => g a x • e) (L.comp_memLp' hv)
    (fun a => L.comp_memLp' (hg a)) (fun a η hη hc => by
      have hφ : ContDiff ℝ ∞ fun x => (η x : ℂ) := Complex.ofRealCLM.contDiff.comp hη
      have hφc : HasCompactSupport fun x => (η x : ℂ) := hc.comp_left Complex.ofReal_zero
      have d : ∀ x, fderiv ℝ (fun x => (η x : ℂ)) x (EuclideanSpace.single a 1)
          = ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) := fun x => by
        have h1 := Complex.ofRealCLM.hasFDerivAt.comp x
          ((hη.differentiable (by simp) x).hasFDerivAt)
        have h2 : (fun x => (η x : ℂ)) = Complex.ofRealCLM ∘ η := rfl
        rw [h2, h1.fderiv]
        rfl
      have w := hw a _ hφ hφc
      simp only [d] at w
      simp only [smul_smul]
      rw [integral_smul_const, integral_smul_const, ← neg_smul]
      congr 1
      simpa only [mul_comm] using w) s q hs
  have e1 : ∀ x, ‖v x • e - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, v y • e‖
      = ‖v x - (((s ^ 3)⁻¹ : ℝ) : ℂ) * ∫ y in cell s q, v y‖ := fun x => by
    rw [integral_smul_const, smul_smul, ← sub_smul, ← La, Ln]
  have e2 : ∀ (a : Fin 3) x, ‖g a x • e‖ = ‖g a x‖ := fun a x => by rw [← La, Ln]
  simpa only [e1, e2] using key

/-- Corner of the subcube `β`. -/
def subq (L : ℕ) (s : ℝ) (q : E3) (β : Fin 3 → Fin L) : E3 :=
  q + WithLp.toLp 2 fun i => s / L * ((β i : ℕ) : ℝ)

/-- Coordinates of the corner of a subcube. -/
theorem subq_apply (L : ℕ) (s : ℝ) (q : E3) (β : Fin 3 → Fin L) (i : Fin 3) :
    subq L s q β i = q i + s / L * ((β i : ℕ) : ℝ) := rfl

/-- Subcubes lie in the cube. -/
theorem sub_subset {L : ℕ} (hL : 0 < L) {s : ℝ} (hs : 0 < s) (q : E3) (β : Fin 3 → Fin L) :
    cell (s / L) (subq L s q β) ⊆ cell s q := by
  intro y hy a
  have h := hy a
  rw [subq_apply] at h
  have hh : (0 : ℝ) < s / L := div_pos hs (Nat.cast_pos.2 hL)
  have h1 : ((β a : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (β a).2
  have h2 : s / L * (((β a : ℕ) : ℝ) + 1) ≤ s :=
    (mul_le_mul_of_nonneg_left h1 hh.le).trans_eq
      (div_mul_cancel₀ s (Nat.cast_ne_zero.2 hL.ne'))
  have h3 : 0 ≤ s / L * ((β a : ℕ) : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
  constructor <;> linarith [h.1, h.2]

/-- Subcubes are disjoint. -/
theorem sub_disjoint {L : ℕ} (hL : 0 < L) {s : ℝ} (hs : 0 < s) (q : E3) :
    Pairwise (Function.onFun Disjoint fun β => cell (s / L) (subq L s q β)) := by
  intro β γ h
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  have hh : (0 : ℝ) < s / L := div_pos hs (Nat.cast_pos.2 hL)
  have key : ∀ (β γ : Fin 3 → Fin L) (y : E3), (β a : ℕ) < γ a →
      y ∈ cell (s / L) (subq L s q β) → y ∈ cell (s / L) (subq L s q γ) → False := by
    intro β γ y hlt h1 h2
    have u := (h1 a).2
    have v := (h2 a).1
    rw [subq_apply] at u v
    have c : ((β a : ℕ) : ℝ) + 1 ≤ ((γ a : ℕ) : ℝ) := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_left c hh.le
    linarith
  refine Set.disjoint_left.2 fun y h1 h2 => ?_
  rcases lt_or_gt_of_ne (fun e : (β a : ℕ) = γ a => ha (Fin.ext e)) with hlt | hlt
  · exact key β γ y hlt h1 h2
  · exact key γ β y hlt h2 h1

/-- The subcubes cover the cube up to a null set. -/
theorem sub_cover {L : ℕ} (hL : 0 < L) {s : ℝ} (hs : 0 < s) (q : E3) :
    muc s q = Measure.sum fun β => volume.restrict (cell (s / L) (subq L s q β)) := by
  set U := ⋃ β, cell (s / L) (subq L s q β) with hU
  have hm : MeasurableSet U := MeasurableSet.iUnion fun β => measurableSet_cube _ _
  have hsub : U ⊆ cell s q := Set.iUnion_subset fun β => sub_subset hL hs q β
  have hh : (0 : ℝ) ≤ s / L := (div_pos hs (Nat.cast_pos.2 hL)).le
  have hv : volume U = volume (cell s q) := by
    rw [hU, measure_iUnion (sub_disjoint hL hs q) fun β => measurableSet_cube _ _,
      tsum_fintype]
    simp only [volume_cube _ _ hh, volume_cube s q hs.le]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _)]
    congr 1
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    push_cast
    field_simp
  have hae : U =ᵐ[volume] cell s q := by
    refine ae_eq_of_subset_of_measure_ge hsub hv.ge hm.nullMeasurableSet ?_
    rw [volume_cube s q hs.le]
    exact ENNReal.ofReal_ne_top
  rw [muc, ← Measure.restrict_congr_set hae, hU,
    Measure.restrict_iUnion (sub_disjoint hL hs q) fun β => measurableSet_cube _ _]

/-- Piecewise constants on the `L³` subcubes and the error of the projection onto them. -/
theorem exists_sub : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ), 0 < L → ∀ (s : ℝ) (q : E3), 0 < s →
    ∃ χ : (Fin 3 → Fin L) → Lp ℂ 2 (muc s q), Orthonormal ℂ χ ∧
      ∀ (v : E3 → ℂ) (g : Fin 3 → E3 → ℂ), MemLp v 2 volume → (∀ b, MemLp (g b) 2 volume) →
        (∀ b, WeakD volume v (g b) (EuclideanSpace.single b 1)) →
          sq (muc s q) (fun x => v x - ∑ β, χ β x * ∫ x', conj (χ β x') * v x' ∂muc s q)
            ≤ C * (s / L) ^ 2 * ∑ b, sq (muc s q) (g b) := by
  obtain ⟨C, hC, hP⟩ := sc_poincare
  refine ⟨C, hC, fun L hL s q hs => ?_⟩
  set h : ℝ := s / L with hh
  have h0 : 0 < h := div_pos hs (Nat.cast_pos.2 hL)
  set c : (Fin 3 → Fin L) → Set E3 := fun β => cell h (subq L s q β) with hc
  have cm : ∀ β, MeasurableSet (c β) := fun β => measurableSet_cube _ _
  have csub : ∀ β, c β ⊆ cell s q := fun β => sub_subset hL hs q β
  have cd : Pairwise (Function.onFun Disjoint c) := sub_disjoint hL hs q
  have cv : ∀ β, volume (c β) = ENNReal.ofReal (h ^ 3) := fun β => volume_cube _ _ h0.le
  have cr : ∀ β, (muc s q).restrict (c β) = volume.restrict (c β) := fun β =>
    Measure.restrict_restrict_of_subset (csub β)
  have mc : ∀ β, muc s q (c β) = ENNReal.ofReal (h ^ 3) := fun β => by
    rw [muc, Measure.restrict_apply (cm β), Set.inter_eq_left.2 (csub β), cv]
  set a : ℝ := (Real.sqrt (h ^ 3))⁻¹ with ha
  have a2 : a * a = (h ^ 3)⁻¹ := by
    rw [ha, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  set χ : (Fin 3 → Fin L) → Lp ℂ 2 (muc s q) := fun β =>
    indicatorConstLp 2 (cm β) (by rw [mc]; exact ENNReal.ofReal_ne_top) (a : ℂ) with hχ
  have cf : ∀ β, χ β =ᵐ[muc s q] (c β).indicator fun _ => (a : ℂ) := fun β =>
    indicatorConstLp_coeFn
  have coefχ : ∀ β (v : E3 → ℂ), ∫ x, conj (χ β x) * v x ∂muc s q
      = (a : ℂ) * ∫ x in c β, v x := by
    intro β v
    have e : (fun x => conj (χ β x) * v x)
        =ᵐ[muc s q] (c β).indicator fun x => (a : ℂ) * v x := by
      filter_upwards [cf β] with x hx
      rw [hx]
      by_cases hm : x ∈ c β
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Complex.conj_ofReal]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, map_zero, zero_mul]
    rw [integral_congr_ae e, integral_indicator (cm β), cr, integral_const_mul]
  have orth : Orthonormal ℂ χ := by
    refine orthonormal_iff_ite.2 fun β γ => ?_
    have e : (inner ℂ (χ β) (χ γ) : ℂ) = ∫ x, conj (χ β x) * χ γ x ∂muc s q := by
      rw [L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [RCLike.inner_apply, mul_comm]
    have e2 : χ γ =ᵐ[volume.restrict (c β)] (c γ).indicator fun _ => (a : ℂ) := by
      rw [← cr β]
      exact ae_restrict_of_ae (cf γ)
    rw [e, coefχ]
    split_ifs with hβ
    · subst hβ
      have e3 : ∫ x in c β, χ β x = ∫ _ in c β, (a : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [e2, ae_restrict_mem (cm β)] with x h1 h2
        rw [h1, Set.indicator_of_mem h2]
      rw [e3, setIntegral_const, measureReal_def, cv, ENNReal.toReal_ofReal (by positivity),
        Complex.real_smul]
      have : (a : ℂ) * (((h ^ 3 : ℝ) : ℂ) * (a : ℂ)) = ((a * a * h ^ 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, a2, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    · have e3 : ∫ x in c β, χ γ x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [e2, ae_restrict_mem (cm β)] with x h1 h2
        rw [h1, Set.indicator_of_notMem (Set.disjoint_left.1 (cd hβ) h2), Pi.zero_apply]
      rw [e3, mul_zero]
  refine ⟨χ, orth, fun v g hv hg hw => ?_⟩
  set P : E3 → ℂ := fun x => ∑ β, χ β x * ∫ x', conj (χ β x') * v x' ∂muc s q with hPdef
  have mP : MemLp P 2 (muc s q) :=
    memLp_finsetSum _ fun β _ => (Lp.memLp (χ β)).mul_const _
  have md : MemLp (fun x => v x - P x) 2 (muc s q) := (hv.restrict _).sub mP
  have split : ∀ F : E3 → ℝ, Integrable F (muc s q) →
      ∫ x, F x ∂muc s q = ∑ β, ∫ x in c β, F x := by
    intro F hF
    have e := sub_cover hL hs q
    rw [e] at hF ⊢
    rw [integral_sum_measure hF, tsum_fintype]
  have local_eq : ∀ β, ∫ x in c β, ‖v x - P x‖ ^ 2
      = ∫ x in c β, ‖v x - (((h ^ 3)⁻¹ : ℝ) : ℂ) * ∫ y in c β, v y‖ ^ 2 := by
    intro β
    have each : ∀ᵐ x ∂volume.restrict (c β), ∀ γ, χ γ x = (c γ).indicator (fun _ => (a : ℂ)) x := by
      rw [← cr β]
      exact ae_restrict_of_ae (ae_all_iff.2 cf)
    refine integral_congr_ae ?_
    filter_upwards [each, ae_restrict_mem (cm β)] with x h1 h2
    have e : P x = (((h ^ 3)⁻¹ : ℝ) : ℂ) * ∫ y in c β, v y := by
      rw [hPdef]
      dsimp only
      rw [Finset.sum_eq_single β]
      · rw [h1 β, Set.indicator_of_mem h2, coefχ, ← mul_assoc, ← Complex.ofReal_mul, a2]
      · intro γ _ hγ
        rw [h1 γ, Set.indicator_of_notMem (Set.disjoint_right.1 (cd hγ) h2), zero_mul]
      · exact fun hn => absurd (Finset.mem_univ β) hn
    rw [e]
  have ig : ∀ b, Integrable (fun x => ‖g b x‖ ^ 2) (muc s q) := fun b =>
    int_sq ((hg b).restrict _)
  unfold sq
  rw [split _ (int_sq md)]
  have e4 : ∑ b, ∫ x, ‖g b x‖ ^ 2 ∂muc s q = ∑ β, ∑ b, ∫ x in c β, ‖g b x‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => split _ (ig b)
  rw [e4, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [local_eq β]
  exact hP v g hv hg hw h (subq L s q β) h0

attribute [local irreducible] sq proj coef

/-- The same for the first variable of a function on a product. -/
theorem sq_sub_proj_grad {C h : ℝ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [SFinite ν]
    {s : ℝ} {q : E3} {κ : Type*} [Fintype κ] {χ : κ → Lp ℂ 2 (muc s q)}
    (hχ : ∀ (v : E3 → ℂ) (g : Fin 3 → E3 → ℂ), MemLp v 2 volume → (∀ b, MemLp (g b) 2 volume) →
      (∀ b, WeakD volume v (g b) (EuclideanSpace.single b 1)) →
        sq (muc s q) (fun x => v x - ∑ β, χ β x * ∫ x', conj (χ β x') * v x' ∂muc s q)
          ≤ C * h ^ 2 * ∑ b, sq (muc s q) (g b))
    {F : E3 × W → ℂ} {G : Fin 3 → E3 × W → ℂ} (hF : MemLp F 2 ((muc s q).prod ν))
    (hG : ∀ b, MemLp (G b) 2 ((muc s q).prod ν))
    (hs : ∀ᵐ w ∂ν, MemLp (fun x => F (x, w)) 2 volume ∧
      (∀ b, MemLp (fun x => G b (x, w)) 2 volume) ∧
      ∀ b, WeakD volume (fun x => F (x, w)) (fun x => G b (x, w)) (EuclideanSpace.single b 1)) :
    sq ((muc s q).prod ν) (fun z => F z - proj χ F z)
      ≤ C * h ^ 2 * ∑ b, sq ((muc s q).prod ν) (G b) := by
  have md : MemLp (fun z => F z - proj χ F z) 2 ((muc s q).prod ν) := hF.sub (memLp_proj χ hF)
  have i1 : Integrable (fun w => sq (muc s q) (fun x => F (x, w) - proj χ F (x, w))) ν :=
    int_sq_slice (h := fun z => F z - proj χ F z) md
  have i2 : ∀ b, Integrable (fun w => sq (muc s q) (fun x => G b (x, w))) ν := fun b =>
    int_sq_slice (h := G b) (hG b)
  have e : ∑ b, sq ((muc s q).prod ν) (G b)
      = ∫ w, ∑ b, sq (muc s q) (fun x => G b (x, w)) ∂ν := by
    rw [integral_finsetSum _ fun b _ => i2 b]
    exact Finset.sum_congr rfl fun b _ => sq_prod (hG b)
  have e0 : sq ((muc s q).prod ν) (fun z => F z - proj χ F z)
      = ∫ w, sq (muc s q) (fun x => F (x, w) - proj χ F (x, w)) ∂ν :=
    sq_prod (h := fun z => F z - proj χ F z) md
  have i3 : Integrable (fun w => ∑ b, sq (muc s q) (fun x => G b (x, w))) ν :=
    integrable_finsetSum _ fun b _ => i2 b
  rw [e0, e, ← integral_const_mul]
  refine integral_mono_ae i1 (i3.const_mul _) ?_
  filter_upwards [hs] with w ⟨h1, h2, h3⟩
  have key := hχ (fun x => F (x, w)) (fun b x => G b (x, w)) h1 h2 h3
  have c : (fun x => F (x, w) - proj χ F (x, w))
      = fun x => F (x, w) - ∑ β, χ β x * ∫ x', conj (χ β x') * F (x', w) ∂muc s q := by
    funext x
    unfold proj coef
    rfl
  rw [c]
  exact key

end Results.Wall.PolyApx
