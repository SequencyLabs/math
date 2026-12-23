module

public import NextOrder.Dynamics.Polar
public import NextOrder.Dynamics.Hamiltonian

/-!
# The measure `σ = δ(H) dx dp` on the energy surface

`liouvilleOn W A` is by definition the image of `½ W^{d/2-1} dx dζ` on `A × S^{d-1}` under the map
`shellPoint W (x,ζ) = (x, √W(x) ζ)`.  This file contains the integral formula, the image under
`(x,p) ↦ x`, the restriction to sets of positions, finiteness on compact sets, and the transfer
`ae_liouvilleOn_of_ae`: a statement about `z ∈ Σ` that holds for Lebesgue-almost every `y = (x,v)`
at `z = shellMap W y = (x, √W(x) v/|v|)` holds for `σ`-almost every `z`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- The density `½ W(x)^{d/2-1}` of `σ` in the coordinates `(x,ζ)`. -/
noncomputable def shellDens (W : Pos d → ℝ) (x : Pos d) : ℝ := W x ^ ((d : ℝ) / 2 - 1) / 2

theorem liouvilleOn_def (W : Pos d → ℝ) (A : Set (Pos d)) : liouvilleOn W A =
    (((volume.restrict A).prod (sphMeas d)).withDensity
      fun y => ENNReal.ofReal (shellDens W y.1)).map (shellPoint W) := rfl

theorem measurable_shellPoint (hW : Measurable W) : Measurable (shellPoint W) := by
  unfold shellPoint; fun_prop

theorem measurable_shellDens (hW : Measurable W) : Measurable (shellDens W) := by
  unfold shellDens; fun_prop

theorem shellDens_nonneg (hW : ∀ x, 0 < W x) (x : Pos d) : 0 ≤ shellDens W x :=
  div_nonneg (Real.rpow_nonneg (hW x).le _) zero_le_two

theorem shellDens_pos (hW : ∀ x, 0 < W x) (x : Pos d) : 0 < shellDens W x :=
  div_pos (Real.rpow_pos_of_pos (hW x) _) zero_lt_two

theorem continuous_shellDens (hW : Continuous W) (hp : ∀ x, 0 < W x) :
    Continuous (shellDens W) :=
  (hW.rpow_const fun x => .inl (hp x).ne').div_const _

theorem continuous_shellPoint (hW : Continuous W) : Continuous (shellPoint W) := by
  unfold shellPoint; fun_prop

theorem shellPoint_mem_shell (hW : ∀ x, 0 < W x) (y : Pos d × Sph d) :
    shellPoint W y ∈ shell W := by
  have h : ‖(y.2 : Pos d)‖ = 1 := by simp
  simp [shell, shellPoint, norm_smul, h, Real.sq_sqrt (hW y.1).le]

/-- The integral formula for `σ`. -/
theorem lintegral_liouvilleOn (hW : Measurable W) (A : Set (Pos d)) {F : Phase d → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ z, F z ∂liouvilleOn W A =
      ∫⁻ x in A, ENNReal.ofReal (shellDens W x) *
        ∫⁻ ζ : Sph d, F (x, √(W x) • (ζ : Pos d)) ∂sphMeas d := by
  have h1 := measurable_shellPoint hW
  have h2 := measurable_shellDens hW
  have h3 : Measurable fun y : Pos d × Sph d => F (shellPoint W y) := hF.comp h1
  rw [liouvilleOn_def, lintegral_map hF h1,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h3, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  have h4 : Measurable fun ζ : Sph d => F (shellPoint W (x, ζ)) := h3.comp measurable_prodMk_left
  rw [lintegral_const_mul _ h4]
  rfl

theorem liouvilleOn_apply (hW : Measurable W) (A : Set (Pos d)) {s : Set (Phase d)}
    (hs : MeasurableSet s) : liouvilleOn W A s =
      ∫⁻ x in A, ENNReal.ofReal (shellDens W x) *
        ∫⁻ ζ : Sph d, s.indicator 1 (x, √(W x) • (ζ : Pos d)) ∂sphMeas d := by
  rw [← lintegral_liouvilleOn hW A (measurable_one.indicator hs), lintegral_indicator_one hs]

/-- `σ` over positions in `A` is the restriction of `σ` over all positions. -/
theorem liouvilleOn_eq_restrict (hW : Measurable W) {A : Set (Pos d)} (hA : MeasurableSet A) :
    liouvilleOn W A = (liouvilleOn W univ).restrict {z | z.1 ∈ A} := by
  have hA' : MeasurableSet {z : Phase d | z.1 ∈ A} := measurable_fst hA
  ext s hs
  rw [Measure.restrict_apply hs, liouvilleOn_apply hW A hs, liouvilleOn_apply hW _ (hs.inter hA'),
    Measure.restrict_univ, ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    congr 1
    refine lintegral_congr fun ζ => ?_
    by_cases h : ((x, √(W x) • (ζ : Pos d)) : Phase d) ∈ s <;> simp [indicator, h, hx]
  · simp [indicator, hx]

theorem ae_mem_shell (hW : Continuous W) (hp : ∀ x, 0 < W x) (A : Set (Pos d)) :
    ∀ᵐ z ∂liouvilleOn W A, z ∈ shell W := by
  have hm : MeasurableSet (shell W) :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [liouvilleOn_def,
    ae_map_iff (p := (· ∈ shell W)) (measurable_shellPoint hW.measurable).aemeasurable hm]
  exact Filter.Eventually.of_forall fun y => shellPoint_mem_shell hp y

theorem ae_fst_mem (hW : Measurable W) {A : Set (Pos d)} (hA : MeasurableSet A) :
    ∀ᵐ z ∂liouvilleOn W A, z.1 ∈ A := by
  rw [liouvilleOn_eq_restrict hW hA]
  exact ae_restrict_mem (measurable_fst hA)

/-- The image of `σ` under `(x,p) ↦ x` is `(2π)^d n₀ dx`. -/
theorem map_fst_liouvilleOn (hW : Measurable W) (hp : ∀ x, 0 < W x) (A : Set (Pos d)) :
    (liouvilleOn W A).map Prod.fst = (volume.restrict A).withDensity
      fun x => ENNReal.ofReal ((2 * Real.pi) ^ d * levelDensity W x) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, liouvilleOn_apply hW A (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  have h0 : ∀ ζ : Sph d, (Prod.fst ⁻¹' s).indicator (1 : Phase d → ℝ≥0∞)
      (x, √(W x) • (ζ : Pos d)) = s.indicator 1 x := fun ζ => rfl
  simp only [h0]
  rw [lintegral_const, sphMeas_univ]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
    have hv : volume (Metric.ball (0 : Pos d) 1) =
        ENNReal.ofReal (volume.real (Metric.ball (0 : Pos d) 1)) :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [hv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (shellDens_nonneg hp x)]
    congr 1
    unfold shellDens levelDensity L0
    field_simp
  · simp [hx]

/-- `σ` of the part of `Σ` over a bounded set of positions is finite. -/
theorem liouvilleOn_lt_top (hW : Continuous W) (hp : ∀ x, 0 < W x) {K : Set (Pos d)}
    (hK : IsCompact K) (A : Set (Pos d)) : liouvilleOn W A {z | z.1 ∈ K} < ⊤ := by
  have h1 : liouvilleOn W A {z | z.1 ∈ K} = (liouvilleOn W A).map Prod.fst K := by
    rw [Measure.map_apply measurable_fst hK.measurableSet]; rfl
  rw [h1, map_fst_liouvilleOn hW.measurable hp, withDensity_apply _ hK.measurableSet]
  have h2 : Continuous (fun x => (2 * Real.pi) ^ d * levelDensity W x) := by
    unfold levelDensity
    exact continuous_const.mul (continuous_const.mul (hW.rpow_const fun x => .inl (hp x).ne'))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn h2.continuousOn
  calc _ ≤ ∫⁻ x in K, ENNReal.ofReal B ∂volume.restrict A := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x hx))
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)

theorem isFiniteMeasureOnCompacts_liouvilleOn (hW : Continuous W) (hp : ∀ x, 0 < W x)
    (A : Set (Pos d)) : IsFiniteMeasureOnCompacts (liouvilleOn W A) where
  lt_top_of_isCompact K hK := by
    refine (measure_mono ?_).trans_lt (liouvilleOn_lt_top hW hp (hK.image continuous_fst) A)
    exact fun z hz => mem_image_of_mem _ hz

/-- `(x,ζ) ↦ (x, √W(x) ζ)` is a measurable embedding. -/
theorem measurableEmbedding_shellPoint (hW : Measurable W) (hp : ∀ x, 0 < W x) :
    MeasurableEmbedding (shellPoint W) := by
  have : StandardBorelSpace (Sph d) := Metric.isClosed_sphere.measurableSet.standardBorel
  refine (measurable_shellPoint hW).measurableEmbedding fun y y' h => ?_
  have h1 : y.1 = y'.1 := (Prod.ext_iff.1 h).1
  have h2 : √(W y.1) • (y.2 : Pos d) = √(W y'.1) • (y'.2 : Pos d) := (Prod.ext_iff.1 h).2
  rw [← h1] at h2
  exact Prod.ext h1 (Subtype.ext (smul_right_injective _ (Real.sqrt_pos.2 (hp _)).ne' h2))

/-- Null sets of `σ` in the coordinates `(x,ζ)`, for every property `p`. -/
theorem ae_liouvilleOn_iff (hW : Measurable W) (hp : ∀ x, 0 < W x) {p : Phase d → Prop} :
    (∀ᵐ z ∂liouvilleOn W univ, p z) ↔
      ∀ᵐ y ∂((volume : Measure (Pos d)).prod (sphMeas d)), p (shellPoint W y) := by
  have hD : Measurable fun y : Pos d × Sph d => ENNReal.ofReal (shellDens W y.1) :=
    ((measurable_shellDens hW).comp measurable_fst).ennreal_ofReal
  rw [liouvilleOn_def, (measurableEmbedding_shellPoint hW hp).ae_map_iff, Measure.restrict_univ,
    ae_withDensity_iff hD]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun y => ?_)
  exact ⟨fun h => h (ENNReal.ofReal_pos.2 (shellDens_pos hp y.1)).ne', fun h _ => h⟩

theorem shellMap_smul (W : Pos d → ℝ) (x : Pos d) (ζ : Sph d) {r : ℝ} (hr : 0 < r) :
    shellMap W (x, r • (ζ : Pos d)) = shellPoint W (x, ζ) := by
  have h : ‖(ζ : Pos d)‖ = 1 := by simp
  simp only [shellMap, shellPoint, norm_smul, h, mul_one, smul_smul, Real.norm_eq_abs,
    abs_of_pos hr, div_mul_cancel₀ _ hr.ne']

theorem shellMap_mem_shell (hW : ∀ x, 0 < W x) {y : Phase d} (hy : y.2 ≠ 0) :
    shellMap W y ∈ shell W := by
  have h : ‖y.2‖ ≠ 0 := norm_ne_zero_iff.2 hy
  simp only [shell, shellMap, mem_ofPred_eq, norm_smul, norm_div, norm_norm]
  rw [div_mul_cancel₀ _ h, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hW _).le]

theorem shellMap_of_mem_shell {z : Phase d} (hz : z ∈ shell W) : shellMap W z = z := by
  have h : √(W z.1) = ‖z.2‖ := by
    rw [← show ‖z.2‖ ^ 2 = W z.1 from hz, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : z.2 = 0
  · ext1 <;> simp [shellMap, h0]
  · ext1
    · rfl
    · simp [shellMap, h, div_self (norm_ne_zero_iff.2 h0)]

/-- **Transfer of null sets.**  A property `p`, measurable or not, that holds at
`shellMap W y = (x, √W(x) v/|v|)` for Lebesgue-almost every `y = (x,v)`, `v ≠ 0`, holds for
`σ`-almost every point. -/
theorem ae_liouvilleOn_of_ae (hd : 0 < d) (hW : Measurable W) (hW0 : ∀ x, 0 < W x)
    (A : Set (Pos d)) {p : Phase d → Prop} (h : ∀ᵐ y : Phase d, y.2 ≠ 0 → p (shellMap W y)) :
    ∀ᵐ z ∂liouvilleOn W A, p z := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [liouvilleOn_def, (measurableEmbedding_shellPoint hW hW0).ae_map_iff]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  refine (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous.ae_le ?_
  have hP := (MeasurePreserving.id (volume : Measure (Pos d))).prod (measurePreserving_polar hd)
  have h1 := hP.quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ y ∂((volume : Measure (Pos d)).prod
      ((sphMeas d).prod (Measure.volumeIoiPow (d - 1)))), p (shellPoint W (y.1, y.2.1)) := by
    filter_upwards [h1] with y hy
    have h3 : (y.2.2 : ℝ) • (y.2.1 : Pos d) ≠ 0 :=
      smul_ne_zero y.2.2.2.out.ne' (ne_zero_of_mem_unit_sphere _)
    have h4 := hy h3
    simp only [Prod.map, id] at h4
    rwa [shellMap_smul W _ _ y.2.2.2.out] at h4
  have hA := (measurePreserving_prodAssoc (volume : Measure (Pos d)) (sphMeas d)
    (Measure.volumeIoiPow (d - 1))).quasiMeasurePreserving.ae h2
  have h5 := Measure.ae_ae_of_ae_prod hA
  have hne : (Measure.volumeIoiPow (d - 1)) ≠ 0 := by
    intro h0
    have h6 := Measure.volumeIoiPow_apply_Iio (d - 1) ⟨1, mem_Ioi.2 one_pos⟩
    rw [h0] at h6
    simp only [FunLike.coe_zero, Pi.zero_apply, one_pow] at h6
    exact absurd h6.symm (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have : (ae (Measure.volumeIoiPow (d - 1))).NeBot := ae_neBot.2 hne
  filter_upwards [h5] with y hy
  exact Filter.eventually_const.1 hy

/-- Null sets of `σ` and Lebesgue measure on the parameters `(x,v)`, in both directions. -/
theorem ae_liouvilleOn_iff_ae (hd : 0 < d) (hW : Measurable W) (hp : ∀ x, 0 < W x)
    {p : Phase d → Prop} (hpm : MeasurableSet {z | p z}) : (∀ᵐ z ∂liouvilleOn W univ, p z) ↔
      ∀ᵐ y : Phase d, y.2 ≠ 0 → p (shellMap W y) := by
  refine ⟨fun h => ?_, ae_liouvilleOn_of_ae hd hW hp univ⟩
  have h1 := (ae_liouvilleOn_iff hW hp).1 h
  have h2 : ∀ᵐ w ∂((volume : Measure (Pos d)).prod (sphMeas d)).prod (Measure.volumeIoiPow (d - 1)),
      p (shellPoint W w.1) := Measure.quasiMeasurePreserving_fst.ae h1
  have h3 : ∀ᵐ w ∂(volume : Measure (Pos d)).prod
      ((sphMeas d).prod (Measure.volumeIoiPow (d - 1))), p (shellPoint W (w.1, w.2.1)) :=
    ((measurePreserving_prodAssoc (volume : Measure (Pos d)) (sphMeas d)
      (Measure.volumeIoiPow (d - 1))).symm _).quasiMeasurePreserving.ae h2
  have hP := (MeasurePreserving.id (volume : Measure (Pos d))).prod (measurePreserving_polar hd)
  have hm : Measurable (shellMap W) := by unfold shellMap; fun_prop
  have hq : MeasurableSet {y : Phase d | y.2 ≠ 0 → p (shellMap W y)} := by
    have e : {y : Phase d | y.2 ≠ 0 → p (shellMap W y)} =
        {y | y.2 = 0} ∪ shellMap W ⁻¹' {z | p z} := by
      ext y; simp only [mem_ofPred_eq, mem_union, mem_preimage]; tauto
    rw [e]
    exact (measurableSet_eq_fun measurable_snd measurable_const).union (hm hpm)
  rw [Measure.volume_eq_prod, ← hP.map_eq, ae_map_iff hP.measurable.aemeasurable hq]
  filter_upwards [h3] with y hy _
  simp only [Prod.map, id]
  rwa [shellMap_smul W _ _ y.2.2.2.out]

end NextOrder.Dyn
