module

public import NextOrder.Dynamics.Period
public import NextOrder.Dynamics.OrbitMean

/-!
# Further facts about `σ`

* `liouvilleOn_congr`: `σ` over `A` depends on `W` on `A` only; `liouvilleOn_pos`: open sets that
  meet `Σ` have positive measure; `liouvilleOn_null_of_liouville_null`: a periodic set that is a
  null set per cell is a null set.
* `lintegral_sphere_inner_sq`: `∫_{S^{d-1}} (ζ·a)² dζ = |S^{d-1}| |a|²/d`.
* `lintegral_closed_orbitMean`: the orbit means of a periodic function over a set of closed orbits
  have the same integral as the function.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W W' : Pos d → ℝ}

/-- `σ` over positions in `A` depends only on `W` on `A`. -/
theorem liouvilleOn_congr (hW : Measurable W) (hW' : Measurable W') {A : Set (Pos d)}
    (hA : MeasurableSet A) (h : EqOn W W' A) : liouvilleOn W A = liouvilleOn W' A := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_liouvilleOn hW A hF, lintegral_liouvilleOn hW' A hF]
  refine setLIntegral_congr_fun hA fun x hx => ?_
  simp only [shellDens, h hx]

instance instSFiniteLiouville (g : Geom) (W : Pos d → ℝ) : SFinite (liouville g W) := by
  rw [liouville, liouvilleOn_def]
  have : SFinite ((volume.restrict (g.cell d)).prod (sphMeas d)) := Measure.prod.instSFinite
  infer_instance

/-- An open set that meets the energy surface has positive `σ`-measure. -/
theorem liouvilleOn_pos (hW : IsPotential W) (hd : 0 < d) {O : Set (Phase d)} (hO : IsOpen O)
    (hne : (O ∩ shell W).Nonempty) : 0 < liouvilleOn W univ O := by
  have hs := continuous_shellPoint hW.continuous
  have hm := measurable_shellPoint hW.continuous.measurable
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hopen : (volume : Measure (Pos d)).toSphere.IsOpenPosMeasure := inferInstance
  have hD : AEMeasurable (fun y : Pos d × Sph d => ENNReal.ofReal (shellDens W y.1))
      ((volume : Measure (Pos d)).prod (sphMeas d)) :=
    ((measurable_shellDens hW.continuous.measurable).comp
      measurable_fst).ennreal_ofReal.aemeasurable
  rw [liouvilleOn_def, Measure.map_apply hm hO.measurableSet, Measure.restrict_univ,
    pos_iff_ne_zero, ne_eq, withDensity_apply_eq_zero' hD]
  have h1 : {y : Pos d × Sph d | ENNReal.ofReal (shellDens W y.1) ≠ 0} = univ := by
    refine eq_univ_of_forall fun y => ?_
    exact (ENNReal.ofReal_pos.2 (shellDens_pos hW.pos _)).ne'
  rw [h1, univ_inter]
  refine (hO.preimage hs).measure_ne_zero _ ?_
  obtain ⟨z, hzO, hz⟩ := hne
  have h2 := snd_ne_zero_of_mem_shell hW.pos hz
  have h3 : 0 < ‖z.2‖ := norm_pos_iff.2 h2
  refine ⟨(z.1, ⟨‖z.2‖⁻¹ • z.2, by simp [norm_smul, inv_mul_cancel₀ h3.ne']⟩), ?_⟩
  have h4 : √(W z.1) = ‖z.2‖ := by
    rw [← show ‖z.2‖ ^ 2 = W z.1 from hz, Real.sqrt_sq (norm_nonneg _)]
  have h5 : shellPoint W
      (z.1, ⟨‖z.2‖⁻¹ • z.2, by simp [norm_smul, inv_mul_cancel₀ h3.ne']⟩) = z := by
    ext1
    · rfl
    · simp only [shellPoint, h4, smul_smul, mul_inv_cancel₀ h3.ne', one_smul]
  rw [mem_preimage, h5]
  exact hzO

/-- A lattice periodic set that has measure `0` per cell has measure `0`. -/
theorem liouvilleOn_null_of_liouville_null (hW : IsPotential W) {g : Geom}
    (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) (hWg : g.Invariant W) {S : Set (Phase d)}
    (hS : ∀ p : Pos d, g.Invariant fun x => ((x, p) : Phase d) ∈ S)
    (h : liouville g W S = 0) : liouvilleOn W univ S = 0 := by
  cases g with
  | whole => exact h
  | periodic Λ =>
    have hΛ := hg Λ rfl
    have hWm := hW.continuous.measurable
    have hc : MeasurableSet {z : Phase d | z.1 ∈ Geom.cell d (.periodic Λ)} :=
      measurable_fst (measurableSet_cell _)
    rw [liouville, liouvilleOn_eq_restrict hWm (measurableSet_cell _),
      Measure.restrict_apply' hc] at h
    have h1 : ∀ k : Fin d → ℤ, liouvilleOn W univ ((fun z : Phase d =>
        (z.1 + latticeVec Λ k, z.2)) ⁻¹' (S ∩ {z | z.1 ∈ Geom.cell d (.periodic Λ)})) = 0 :=
      fun k => (measurePreserving_translate hWm (hWg k)).quasiMeasurePreserving.preimage_null h
    refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null h1)
    obtain ⟨k, hk, -⟩ := existsUnique_translate hΛ z.1
    refine mem_iUnion.2 ⟨k, ?_, hk⟩
    have h2 : (((z.1 + latticeVec Λ k, z.2) : Phase d) ∈ S) = (z ∈ S) := hS z.2 k z.1
    exact h2.symm ▸ hz

theorem liouville_null_iff (hW : IsPotential W) {g : Geom}
    (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) (hWg : g.Invariant W) {S : Set (Phase d)}
    (hS : ∀ p : Pos d, g.Invariant fun x => ((x, p) : Phase d) ∈ S) :
    liouville g W S = 0 ↔ liouvilleOn W univ S = 0 := by
  refine ⟨liouvilleOn_null_of_liouville_null hW hg hWg hS, fun h => ?_⟩
  rw [liouville, liouvilleOn_eq_restrict hW.continuous.measurable (measurableSet_cell g)]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self h

/-! ### The second moments of the surface measure -/

theorem lintegral_ball_inner_sq (a : Pos d) :
    (d : ℝ≥0∞) * ∫⁻ p in Metric.ball (0 : Pos d) 1, ENNReal.ofReal ((inner ℝ p a : ℝ) ^ 2) =
      ENNReal.ofReal (‖a‖ ^ 2) * ∫⁻ p in Metric.ball (0 : Pos d) 1, ENNReal.ofReal (‖p‖ ^ 2) := by
  set I : Pos d → ℝ≥0∞ := fun a =>
    ∫⁻ p in Metric.ball (0 : Pos d) 1, ENNReal.ofReal ((inner ℝ p a : ℝ) ^ 2) with hI
  -- invariance under isometries
  have h1 : ∀ (R : Pos d ≃ₗᵢ[ℝ] Pos d) (a : Pos d), I (R a) = I a := fun R a => by
    have hR := R.measurePreserving
    have hpre : R ⁻¹' Metric.ball (0 : Pos d) 1 = Metric.ball 0 1 := by
      ext p; simp
    have h2 := hR.setLIntegral_comp_preimage_emb R.toHomeomorph.measurableEmbedding
      (fun p => ENNReal.ofReal ((inner ℝ p (R a) : ℝ) ^ 2)) (Metric.ball 0 1)
    rw [hpre] at h2
    simp only [LinearIsometryEquiv.inner_map_map] at h2
    exact h2.symm
  have h2 : ∀ a b : Pos d, ‖a‖ = ‖b‖ → I a = I b := fun a b hab => by
    have h3 := Submodule.reflection_sub hab
    rw [← h1 (ℝ ∙ (a - b))ᗮ.reflection a, h3]
  set e : Fin d → Pos d := fun i => EuclideanSpace.single i 1 with he
  have h3 : ∑ i, I (e i) = ∫⁻ p in Metric.ball (0 : Pos d) 1, ENNReal.ofReal (‖p‖ ^ 2) := by
    rw [hI, ← lintegral_finsetSum _ fun i _ => by fun_prop]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, EuclideanSpace.real_norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [he, EuclideanSpace.inner_single_right]
  have h4 : ∀ i, I a = ENNReal.ofReal (‖a‖ ^ 2) * I (e i) := fun i => by
    rw [h2 a (‖a‖ • e i) (by simp [he, norm_smul]), hI]
    simp only
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun p => ?_
    rw [inner_smul_right, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  have h5 : ∑ _i : Fin d, I a = ENNReal.ofReal (‖a‖ ^ 2) * ∑ i, I (e i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => h4 i
  rw [← h3, ← h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The integral over the unit ball of a function that is homogeneous of degree two. -/
theorem lintegral_ball_homogeneous (hd : 0 < d) {f : Pos d → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ (r : ℝ) (p : Pos d), 0 < r → f (r • p) = ENNReal.ofReal (r ^ 2) * f p) :
    ∫⁻ p in Metric.ball (0 : Pos d) 1, f p =
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (d - 1) * r ^ 2)) *
        ∫⁻ ζ : Sph d, f ζ ∂sphMeas d := by
  have hm : Measurable fun ζ : Sph d => f ζ := hf.comp measurable_subtypeVal
  rw [← lintegral_indicator measurableSet_ball,
    lintegral_polar hd (hf.indicator measurableSet_ball), ← lintegral_const_mul _ hm]
  refine lintegral_congr fun ζ => ?_
  have hζ : ‖(ζ : Pos d)‖ = 1 := by simp
  rw [← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    have h4 : r • (ζ : Pos d) ∈ Metric.ball (0 : Pos d) 1 ↔ r ∈ Ioo (0 : ℝ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
    by_cases h5 : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h5, indicator_of_mem (h4.2 h5), h r _ hr, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    · rw [indicator_of_notMem h5, indicator_of_notMem fun h => h5 (h4.1 h), mul_zero]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
      indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h => hr h.1)]

/-- `d ∫_{S^{d-1}} (ζ·a)² dζ = |a|² |S^{d-1}|`. -/
theorem lintegral_sphere_inner_sq (hd : 0 < d) (a : Pos d) :
    (d : ℝ≥0∞) * ∫⁻ ζ : Sph d, ENNReal.ofReal ((inner ℝ (ζ : Pos d) a : ℝ) ^ 2) ∂sphMeas d =
      ENNReal.ofReal (‖a‖ ^ 2) * sphMeas d univ := by
  have h1 := lintegral_ball_inner_sq a
  rw [lintegral_ball_homogeneous hd (f := fun p => ENNReal.ofReal ((inner ℝ p a : ℝ) ^ 2))
      (by fun_prop) (fun r p hr => by
        rw [inner_smul_left, conj_trivial, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]),
    lintegral_ball_homogeneous hd (f := fun p => ENNReal.ofReal (‖p‖ ^ 2))
      (by fun_prop) (fun r p hr => by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)])] at h1
  have h2 : ∫⁻ ζ : Sph d, ENNReal.ofReal (‖(ζ : Pos d)‖ ^ 2) ∂sphMeas d = sphMeas d univ := by
    simp
  rw [h2] at h1
  set κ := ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (d - 1) * r ^ 2) with hκ
  have hκt : κ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo (0 : ℝ) 1, 1) (by simp) ?_
    refine setLIntegral_mono measurable_const fun r hr => ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← pow_add]
    exact pow_le_one₀ hr.1.le hr.2.le
  have hκ0 : κ ≠ 0 := by
    rw [hκ, ← pos_iff_ne_zero, setLIntegral_pos_iff (by fun_prop)]
    have : Function.support (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1) * r ^ 2)) ∩ Ioo 0 1 =
        Ioo 0 1 := inter_eq_right.2 fun r hr => by
      have := hr.1
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [this]
    simp
  have h3 : κ * ((d : ℝ≥0∞) *
      ∫⁻ ζ : Sph d, ENNReal.ofReal ((inner ℝ (ζ : Pos d) a : ℝ) ^ 2) ∂sphMeas d) =
      κ * (ENNReal.ofReal (‖a‖ ^ 2) * sphMeas d univ) := by
    rw [mul_left_comm, h1, mul_left_comm]
  exact (ENNReal.mul_right_inj hκ0 hκt).1 h3

/-! ### Orbit means over closed orbits -/

/-- **Orbit means.**  Let `A ⊂ 𝒵` be Borel, invariant under the flow and under the lattice, and let
`f ≥ 0` be Borel and periodic.  Then `∫_A (1/τ) ∫_0^τ f(Φ^t z) dt dσ = ∫_A f dσ`, per cell. -/
theorem lintegral_closed_orbitMean (hd : 0 < d) (hW : IsPotential W) {g : Geom}
    (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) (hWg : g.Invariant W) {A : Set (Phase d)}
    (hA : MeasurableSet A) (hAZ : A ⊆ closedPts W) (hAinv : ∀ t z, flow W t z ∈ A ↔ z ∈ A)
    (hAg : ∀ p : Pos d, g.Invariant fun x => ((x, p) : Phase d) ∈ A) {f : Phase d → ℝ≥0∞}
    (hf : Measurable f) (hfg : ∀ p : Pos d, g.Invariant fun x => f (x, p)) :
    ∫⁻ z in A, (ENNReal.ofReal (period W z))⁻¹ *
      (∫⁻ t in Ioc 0 (period W z), f (flow W t z)) ∂liouville g W =
        ∫⁻ z in A, f z ∂liouville g W := by
  set τ := (closedPts W).indicator (period W) with hτ
  have hτe : ∀ z ∈ A, τ z = period W z := fun z hz => indicator_of_mem (hAZ hz) _
  have h1 := lintegral_orbitMean_abstract (liouville g W) (flow W) hW.isGlobalFlow.cont.measurable
    (fun F => ∀ p : Pos d, g.Invariant fun x => F (x, p))
    (fun t F hF hFg => lintegral_flow_liouville hd hW hg hWg hF hFg t) τ (measurable_period hW)
    A hA (fun z hz => by rw [hτe z hz]; exact (period_spec hW (hAZ hz)).1) hAinv
    (fun t z hz => by rw [hτe z hz, hτe _ ((hAinv t z).2 hz), period_flow hW]) f hf (by
      intro t p
      cases g with
      | whole => trivial
      | periodic Λ =>
        intro k x
        have e1 : (((x + latticeVec Λ k, p) : Phase d) ∈ A) = (((x, p) : Phase d) ∈ A) :=
          hAg p k x
        have e2 : f (x + latticeVec Λ k, p) = f (x, p) := hfg p k x
        by_cases h : ((x, p) : Phase d) ∈ A
        · have h' : ((x + latticeVec Λ k, p) : Phase d) ∈ A := e1.symm ▸ h
          have e3 : period W (x + latticeVec Λ k, p) = period W (x, p) :=
            period_translate hW (hWg k) (x, p)
          simp only
          rw [indicator_of_mem h', indicator_of_mem h, hτe _ h', hτe _ h, e3, e2]
        · have h' : ((x + latticeVec Λ k, p) : Phase d) ∉ A := e1.symm ▸ h
          simp only
          rw [indicator_of_notMem h', indicator_of_notMem h])
  rw [← h1]
  refine setLIntegral_congr_fun hA fun z hz => ?_
  simp only [hτe z hz]

end NextOrder.Dyn
