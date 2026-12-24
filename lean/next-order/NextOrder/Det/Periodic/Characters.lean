module

public import NextOrder.Locality.StatementLink
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Operators that commute with characters commute with periodic functions (Step 1, C)

`mulFn_comm_of_chr`: if a bounded operator on `L²(ℝ^d)` commutes with the multiplications by
`e^{2πi k·x/L}`, `k ∈ ℤ^d`, then it commutes with the multiplication by every bounded measurable
function of period `L`.  On the Fourier side: an operator that commutes with the translations by
`Λℤ^d` commutes with every bounded measurable function of the momentum with the period `1/Λ`
(`fourierMul_comm_of_shift` in `Coisometry.lean`).

Proof: `⟨g, (Xu - uX)f⟩ = ∫ u φ` with an integrable `φ`, and `∫ e^{2πi k·x/L} φ = 0` for all `k`.
Approximate `u` in `L¹(|φ|dx)` by a continuous periodic function, and this one uniformly by a
trigonometric polynomial.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate

namespace NextOrder.PerDet

open Loc (L2 latt)

variable {d : ℕ}

/-- `X` commutes with the translations by the lattice `Λℤ^d`. -/
def CommLatt (Λ : ℝ) (X : L2 d →L[ℂ] L2 d) : Prop :=
  ∀ a f, X (Kinetic.shift (latt Λ a) f) = Kinetic.shift (latt Λ a) (X f)

/-- The character `e^{2πi k·x/L}`. -/
def chr (L : ℝ) (k : Fin d → ℤ) (x : Pos d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * (x i / L) : ℝ) : ℂ))

theorem norm_chr (L : ℝ) (k : Fin d → ℤ) (x : Pos d) : ‖chr L k x‖ = 1 := by
  rw [chr, Complex.norm_exp]; simp

theorem continuous_chr (L : ℝ) (k : Fin d → ℤ) : Continuous (chr (d := d) L k) := by
  unfold chr; fun_prop

theorem memLp_chr (L : ℝ) (k : Fin d → ℤ) :
    MemLp (chr (d := d) L k) ∞ (volume : Measure (Pos d)) :=
  memLp_top_of_bound (continuous_chr L k).aestronglyMeasurable 1
    (.of_forall fun x => (norm_chr L k x).le)

/-- The projection to the torus `ℝ^d/Lℤ^d`, rescaled to the period `1`. -/
def toTorus (L : ℝ) (x : Pos d) : UnitAddTorus (Fin d) := fun i => ((x i / L : ℝ) : UnitAddCircle)

theorem continuous_toTorus (L : ℝ) : Continuous (toTorus (d := d) L) := by
  unfold toTorus
  exact continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (by fun_prop)

theorem mFourier_toTorus (L : ℝ) (k : Fin d → ℤ) (x : Pos d) :
    UnitAddTorus.mFourier k (toTorus L x) = chr L k x := by
  change ∏ i, AddCircle.fourier (k i) (((x i / L : ℝ) : UnitAddCircle)) = _
  simp_rw [AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, chr]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The representative in `[0,L)^d` of a point of the torus. -/
def ofTorus (L : ℝ) (y : UnitAddTorus (Fin d)) : Pos d :=
  WithLp.toLp 2 fun i => L * ((AddCircle.equivIco (1 : ℝ) 0 (y i) : Ico (0 : ℝ) (0 + 1)) : ℝ)

theorem measurable_ofTorus (L : ℝ) : Measurable (ofTorus (d := d) L) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  refine measurable_const.mul (measurable_subtypeVal.comp ?_)
  exact (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i)

theorem ofTorus_toTorus {L : ℝ} (hL : 0 < L) (x : Pos d) :
    ∃ k : Fin d → ℤ, ofTorus L (toTorus L x) = x + latt L k := by
  refine ⟨fun i => -⌊x i / L⌋, ?_⟩
  ext i
  have e : ((AddCircle.equivIco (1 : ℝ) 0 (((x i / L : ℝ) : UnitAddCircle)) :
      Ico (0 : ℝ) (0 + 1)) : ℝ) = Int.fract (x i / L) := by
    rw [AddCircle.coe_equivIco_mk_apply]; simp
  change L * ((AddCircle.equivIco (1 : ℝ) 0 (((x i / L : ℝ) : UnitAddCircle)) :
      Ico (0 : ℝ) (0 + 1)) : ℝ) = x i + L * ((-⌊x i / L⌋ : ℤ) : ℝ)
  rw [e, Int.fract]
  push_cast
  field_simp
  ring

/-- An integrable function that is orthogonal to the characters is orthogonal to the periodic
functions. -/
theorem integral_periodic_eq_zero {L : ℝ} (hL : 0 < L) {φ : Pos d → ℂ} (hφ : Integrable φ)
    (h : ∀ k, ∫ x, chr L k x * φ x = 0) {u : Pos d → ℂ} (hu : Measurable u) {C : ℝ}
    (hb : ∀ x, ‖u x‖ ≤ C) (hp : ∀ k x, u (x + latt L k) = u x) : ∫ x, u x * φ x = 0 := by
  set ν₀ : Measure (Pos d) := volume.withDensity fun x => ‖φ x‖ₑ with hν₀
  have fin₀ : IsFiniteMeasure ν₀ := isFiniteMeasure_withDensity hφ.2.ne
  set ν : Measure (UnitAddTorus (Fin d)) := ν₀.map (toTorus L) with hν
  have mT := (continuous_toTorus (d := d) L).measurable
  have finν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ν₀ _
  set w : UnitAddTorus (Fin d) → ℂ := fun y => u (ofTorus L y) with hw
  have mw : Measurable w := hu.comp (measurable_ofTorus L)
  have wT (x : Pos d) : w (toTorus L x) = u x := by
    obtain ⟨k, hk⟩ := ofTorus_toTorus hL x
    rw [hw]; simp only; rw [hk, hp]
  have hwi : Integrable w ν :=
    Integrable.of_bound mw.aestronglyMeasurable C (.of_forall fun y => hb _)
  -- it is enough to bound the integral by `ε`
  have key : ∀ ε : ℝ, 0 < ε → ‖∫ x, u x * φ x‖ ≤ ε + ε * ∫ x, ‖φ x‖ := fun ε hε => by
    obtain ⟨g, hg, hgi⟩ := hwi.exists_boundedContinuous_integral_sub_le hε
    let g' : C(UnitAddTorus (Fin d), ℂ) := g.toContinuousMap
    have hd : g' ∈ (Submodule.span ℂ (range <| UnitAddTorus.mFourier
        (d := Fin d))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
    obtain ⟨p, hp1, hp2⟩ := Metric.mem_closure_iff.1 hd ε hε
    have ptw (y) : ‖g y - p y‖ ≤ ε := by
      have := (g' - p).norm_coe_le_norm y
      rw [dist_eq_norm] at hp2
      exact this.trans hp2.le
    -- the polynomial does not contribute
    have pi (q : C(UnitAddTorus (Fin d), ℂ)) : Integrable fun x => q (toTorus L x) * φ x :=
      hφ.bdd_mul (q.continuous.comp (continuous_toTorus L)).aestronglyMeasurable
        (.of_forall fun x => q.norm_coe_le_norm _)
    have p0 : ∫ x, p (toTorus L x) * φ x = 0 := by
      refine Submodule.span_induction (p := fun q _ => ∫ x, q (toTorus L x) * φ x = 0)
        ?_ ?_ ?_ ?_ hp1
      · rintro _ ⟨k, rfl⟩
        simp_rw [mFourier_toTorus]; exact h k
      · simp
      · intro a b _ _ ha hb'
        simp only [add_apply, add_mul]
        rw [integral_add (pi a) (pi b), ha, hb', add_zero]
      · intro c a _ ha
        simp only [smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul, ha, mul_zero]
    have ui : Integrable fun x => u x * φ x :=
      hφ.bdd_mul hu.aestronglyMeasurable (.of_forall hb)
    have e1 : ∫ x, u x * φ x = ∫ x, (w (toTorus L x) - p (toTorus L x)) * φ x := by
      rw [← sub_zero (∫ x, u x * φ x), ← p0, ← integral_sub ui (pi p)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [wT]; ring
    -- the integral over the torus
    have e2 : ∫ x, ‖w (toTorus L x) - g (toTorus L x)‖ * ‖φ x‖ = ∫ y, ‖w y - g y‖ ∂ν := by
      have m1 : AEStronglyMeasurable (fun y => ‖w y - g y‖) (ν₀.map (toTorus L)) :=
        (mw.sub g.continuous.measurable).norm.aestronglyMeasurable
      rw [hν, integral_map mT.aemeasurable m1, hν₀,
        integral_withDensity_eq_integral_toReal_smul₀ hφ.1.eNorm
          (.of_forall fun x => eNorm_lt_top)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [mul_comm]
    have i1 : Integrable fun x => ‖w (toTorus L x) - g (toTorus L x)‖ * ‖φ x‖ := by
      refine hφ.norm.bdd_mul (c := C + ‖g‖) ((mw.comp mT).sub
        (g.continuous.measurable.comp mT)).norm.aestronglyMeasurable (.of_forall fun x => ?_)
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hb _) (g.norm_coe_le_norm _))
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖(w (toTorus L x) - p (toTorus L x)) * φ x‖
        ≤ ∫ x, (‖w (toTorus L x) - g (toTorus L x)‖ * ‖φ x‖ + ε * ‖φ x‖) := by
          refine integral_mono_of_nonneg (.of_forall fun x => norm_nonneg _)
            (i1.add (hφ.norm.const_mul ε)) (.of_forall fun x => ?_)
          simp only
          rw [norm_mul, ← add_mul]
          gcongr
          calc _ = ‖(w (toTorus L x) - g (toTorus L x)) + (g (toTorus L x) - p (toTorus L x))‖ := by
                rw [sub_add_sub_cancel]
            _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact ptw _)
      _ = (∫ y, ‖w y - g y‖ ∂ν) + ε * ∫ x, ‖φ x‖ := by
          rw [integral_add i1 (hφ.norm.const_mul ε), e2, integral_const_mul]
      _ ≤ _ := by gcongr
  have h0 : ‖∫ x, u x * φ x‖ ≤ 0 := by
    have ht : Tendsto (fun ε : ℝ => ε + ε * ∫ x, ‖φ x‖) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ε + ε * ∫ x, ‖φ x‖) (𝓝 0) (𝓝 (0 + 0 * ∫ x, ‖φ x‖)) :=
        (by fun_prop : Continuous fun ε : ℝ => ε + ε * ∫ x, ‖φ x‖).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  exact norm_le_zero_iff.1 h0

/-- **Operators that commute with the characters commute with the periodic functions.** -/
theorem mulFn_comm_of_chr {L : ℝ} (hL : 0 < L) {X : L2 d →L[ℂ] L2 d}
    (hX : ∀ k f, X (mulFn (chr L k) f) = mulFn (chr L k) (X f)) {u : Pos d → ℂ}
    (hu : Measurable u) {C : ℝ} (hb : ∀ x, ‖u x‖ ≤ C) (hp : ∀ k x, u (x + latt L k) = u x)
    (f : L2 d) : X (mulFn u f) = mulFn u (X f) := by
  have um : MemLp u ∞ (volume : Measure (Pos d)) :=
    memLp_top_of_bound hu.aestronglyMeasurable C (.of_forall hb)
  refine ext_inner_left ℂ fun g => ?_
  set F : L2 d := ContinuousLinearMap.adjoint X g
  set φ : Pos d → ℂ := fun x => conj (F x) * f x - conj (g x) * X f x with hφ
  have i1 : Integrable fun x => conj (F x) * f x := by
    simpa [RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℂ) F f
  have i2 : Integrable fun x => conj (g x) * X f x := by
    simpa [RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℂ) g (X f)
  have key {a : Pos d → ℂ} (ha : MemLp a ∞ (volume : Measure (Pos d))) {c : ℝ}
      (hc : ∀ x, ‖a x‖ ≤ c) : ∫ x, a x * φ x = ⟪g, X (mulFn a f)⟫_ℂ - ⟪g, mulFn a (X f)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_mulFn ha, inner_mulFn ha, ← integral_sub]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hφ, RCLike.inner_apply]; ring
    · exact integrable_mul_inner ha F f
    · exact integrable_mul_inner ha g (X f)
  rw [← sub_eq_zero, ← key um hb]
  refine integral_periodic_eq_zero hL (i1.sub i2) (fun k => ?_) hu hb hp
  refine (key (memLp_chr L k) fun x => (norm_chr L k x).le).trans ?_
  rw [hX, sub_self]

end NextOrder.PerDet
