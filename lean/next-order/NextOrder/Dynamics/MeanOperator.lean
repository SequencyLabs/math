module

public import NextOrder.Dynamics.Weight
public import NextOrder.Dynamics.Sign

/-!
# The orbit mean `V ↦ V̄` on `L²(n₀ dx)`

For a trial function `V` the function `t ↦ V(X(t,z))` is in `L²(0,τ)` for `σ`-almost every
`z ∈ 𝒵`, and `(2π)^{-d} ∫_𝒵 V̄² dσ ≤ ∫ n₀ V² dx`.  Changes of `V` on null sets change `V̄` only on a
null set, and `V̄` is linear in `V`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ} {g : Geom} {V V' : Pos d → ℝ}

/-- The situation of Section 4: a potential with the periodicity of the geometry `g`, and a finite
weight of the closed orbits. -/
structure Setting (g : Geom) (W : Pos d → ℝ) : Prop where
  /-- The potential is smooth, positive and bounded. -/
  pot : IsPotential W
  /-- The lattice is not degenerate. -/
  latt : ∀ Λ, g = .periodic Λ → 0 < Λ
  /-- The potential is periodic in the periodic case. -/
  inv : g.Invariant W
  /-- `∫_𝒵 ω² dσ < ∞`. -/
  fin : ∫⁻ z in closedPts W, ENNReal.ofReal (frequency W z ^ 2) ∂liouville g W ≠ ⊤

/-- The measure `n₀ dx` on the cell. -/
noncomputable def trialMeas (g : Geom) (W : Pos d → ℝ) : Measure (Pos d) :=
  (volume.restrict (g.cell d)).withDensity fun x => ENNReal.ofReal (levelDensity W x)

theorem levelDensity_pos (hd : 0 < d) (hW : IsPotential W) (x : Pos d) : 0 < levelDensity W x := by
  have h1 := L0_pos d
  have h2 := Real.rpow_pos_of_pos (hW.pos x) ((d : ℝ) / 2 - 1)
  unfold levelDensity; positivity

theorem measurable_levelDensity (hW : IsPotential W) : Measurable (levelDensity W) := by
  have := hW.continuous.measurable
  unfold levelDensity; fun_prop

theorem ae_trialMeas_iff (hd : 0 < d) (hW : IsPotential W) {p : Pos d → Prop} :
    (∀ᵐ x ∂trialMeas g W, p x) ↔ ∀ᵐ x ∂volume.restrict (g.cell d), p x := by
  rw [trialMeas, ae_withDensity_iff (measurable_levelDensity hW).ennreal_ofReal]
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  exact ⟨fun h => h (ENNReal.ofReal_pos.2 (levelDensity_pos hd hW x)).ne', fun h _ => h⟩

theorem map_fst_liouville (hW : IsPotential W) (g : Geom) : (liouville g W).map Prod.fst =
    ENNReal.ofReal ((2 * Real.pi) ^ d) • trialMeas g W := by
  rw [liouville, map_fst_liouvilleOn hW.continuous.measurable hW.pos, trialMeas,
    ← withDensity_smul _ (measurable_levelDensity hW).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]

theorem lintegral_fst_liouville (hW : IsPotential W) (g : Geom) {F : Pos d → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ z, F z.1 ∂liouville g W =
      ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ x, F x ∂trialMeas g W := by
  rw [← lintegral_map hF measurable_fst, map_fst_liouville hW, lintegral_smul_measure, smul_eq_mul]

/-! ### Periodic representatives -/

/-- The point of the cell that is equivalent to `x`. -/
noncomputable def red : Geom → Pos d → Pos d
  | .whole, x => x
  | .periodic Λ, x => x + latticeVec Λ fun i => -⌊x i / Λ⌋

theorem measurable_red (g : Geom) : Measurable (red g : Pos d → Pos d) := by
  cases g with
  | whole => exact measurable_id
  | periodic Λ =>
    refine measurable_id.add ?_
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
    have h1 : Measurable fun x : Pos d => x i / Λ := by fun_prop
    have h2 : Measurable fun x : Pos d => ((-⌊x i / Λ⌋ : ℤ) : ℝ) :=
      (measurable_from_top (f := fun n : ℤ => ((-n : ℤ) : ℝ))).comp h1.floor
    exact h2.const_mul Λ

theorem red_of_mem (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) {x : Pos d} (hx : x ∈ g.cell d) :
    red g x = x := by
  cases g with
  | whole => rfl
  | periodic Λ =>
    have h0 : latticeVec Λ (0 : Fin d → ℤ) = 0 := by ext i; simp [latticeVec]
    have h1 := (translate_mem_cell_iff (hg Λ rfl) x 0).1 (by rwa [h0, add_zero])
    have h2 : (fun i => -⌊x i / Λ⌋) = (0 : Fin d → ℤ) := funext fun i => (h1 i).symm
    rw [red, h2, h0, add_zero]

theorem red_invariant (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) (v : Pos d → ℝ) :
    g.Invariant fun x => v (red g x) := by
  cases g with
  | whole => trivial
  | periodic Λ =>
    intro k x
    have hΛ := hg Λ rfl
    refine congrArg v (PiLp.ext fun i => ?_)
    have e1 : (x + latticeVec Λ k : Pos d) i / Λ = x i / Λ + k i := by
      simp only [latticeVec, PiLp.add_apply]; field_simp
    have e2 : ∀ y : Pos d,
        (red (.periodic Λ) y : Pos d) i = y i + Λ * ((-⌊y i / Λ⌋ : ℤ) : ℝ) := fun y => rfl
    have e3 : (x + latticeVec Λ k : Pos d) i = x i + Λ * k i := rfl
    rw [e2, e2, e1, Int.floor_add_intCast, e3]
    push_cast
    ring

/-- A periodic property that holds almost everywhere in the cell holds almost everywhere. -/
theorem ae_of_ae_cell (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) {p : Pos d → Prop} (hp : g.Invariant p)
    (h : ∀ᵐ x ∂volume.restrict (g.cell d), p x) : ∀ᵐ x, p x := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' (measurableSet_cell g)] at h
  refine volume_null_of_cell_null hg ?_ h
  cases g with
  | whole => trivial
  | periodic Λ => exact fun k x => congrArg Not (hp k x)

/-- Every function in `L²(n₀ dx)` has a Borel measurable periodic representative that is a trial
function. -/
theorem isTrial_red (hd : 0 < d) (hS : Setting g W) {v : Pos d → ℝ}
    (h2 : MemLp v 2 (trialMeas g W)) : IsTrial g W (fun x => v (red g x)) ∧
      (fun x => v (red g x)) =ᵐ[volume.restrict (g.cell d)] v := by
  have h1 : (fun x => v (red g x)) =ᵐ[volume.restrict (g.cell d)] v := by
    filter_upwards [ae_restrict_mem (measurableSet_cell g)] with x hx
    rw [red_of_mem hS.latt hx]
  refine ⟨⟨red_invariant hS.latt v, ?_⟩, h1⟩
  exact h2.ae_eq (((ae_trialMeas_iff hd hS.pot).2 h1).mono fun x hx => hx.symm)

/-- A trial function agrees almost everywhere with a Borel measurable periodic one. -/
theorem exists_measurable_rep (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) :
    ∃ V₀, Measurable V₀ ∧ IsTrial g W V₀ ∧ V₀ =ᵐ[volume] V := by
  have h1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have hm := h1.aestronglyMeasurable
  have h2 : V =ᵐ[trialMeas g W] hm.mk V := hm.ae_eq_mk
  obtain ⟨h3, h4⟩ := isTrial_red hd hS (h1.ae_eq h2)
  have h5 : V =ᵐ[volume.restrict (g.cell d)] hm.mk V := (ae_trialMeas_iff hd hS.pot).1 h2
  refine ⟨fun x => hm.mk V (red g x),
    hm.stronglyMeasurable_mk.measurable.comp (measurable_red g), h3, ?_⟩
  refine ae_of_ae_cell hS.latt ?_ (h4.trans h5.symm)
  have e1 := h3.invariant
  have e2 := hV.invariant
  cases g with
  | whole => trivial
  | periodic Λ =>
    intro k x
    have a1 := e1 k x
    have a2 := e2 k x
    simp only at a1
    simp only [a1, a2]

/-! ### Null sets along orbits -/

/-- A property that holds for almost every position holds along `σ`-almost every orbit for almost
all times. -/
theorem ae_ae_orbit (hd : 0 < d) (hW : IsPotential W) (g : Geom) {p : Pos d → Prop}
    (h : ∀ᵐ x, p x) : ∀ᵐ z ∂liouville g W, ∀ᵐ t : ℝ, p (flow W t z).1 := by
  refine ae_liouville_of_ae hW g ?_
  have hsf : SFinite (liouvilleOn W (univ : Set (Pos d))) := instSFiniteLiouville .whole W
  set T := toMeasurable volume {x | ¬ p x} with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : volume T = 0 := (measure_toMeasurable _).trans (ae_iff.1 h)
  have h1 : ∀ t : ℝ, ∀ᵐ z ∂liouvilleOn W univ, (flow W t z).1 ∉ T := fun t => by
    have h2 : liouvilleOn W univ {z : Phase d | z.1 ∈ T} = 0 := by
      have h3 : (liouvilleOn W univ).map Prod.fst T = 0 := by
        rw [map_fst_liouvilleOn hW.continuous.measurable hW.pos, Measure.restrict_univ]
        exact withDensity_absolutelyContinuous _ _ hT0
      rwa [Measure.map_apply measurable_fst hTm] at h3
    have h4 :=
      (measurePreserving_flow_liouvilleOn hd hW t).quasiMeasurePreserving.preimage_null h2
    rw [ae_iff]
    simpa using h4
  have hm : MeasurableSet {q : Phase d × ℝ | (flow W q.2 q.1).1 ∉ T} :=
    (measurable_fst.comp (hW.isGlobalFlow.cont.measurable.comp measurable_swap)) hTm.compl
  have h5 := (Measure.ae_ae_comm (μ := liouvilleOn W univ) (ν := (volume : Measure ℝ))
    (p := fun z t => (flow W t z).1 ∉ T) hm).2 (Eventually.of_forall h1)
  filter_upwards [h5] with z hz
  filter_upwards [hz] with t ht
  by_contra hcon
  exact ht (subset_toMeasurable _ _ hcon)

theorem orbitMean_congr_ae {z : Phase d} (hτ : 0 ≤ period W z)
    (h : ∀ᵐ t : ℝ, V (flow W t z).1 = V' (flow W t z).1) :
    orbitMean W V z = orbitMean W V' z := by
  unfold orbitMean
  congr 1
  rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
  exact integral_congr_ae (ae_restrict_of_ae h)

/-- Changes on null sets change the orbit mean on a null set only. -/
theorem orbitMean_ae_eq (hd : 0 < d) (hW : IsPotential W) (g : Geom) (h : V =ᵐ[volume] V') :
    ∀ᵐ z ∂liouville g W, z ∈ closedPts W → orbitMean W V z = orbitMean W V' z := by
  filter_upwards [ae_ae_orbit hd hW g h] with z hz hzc
  exact orbitMean_congr_ae (period_spec hW hzc).1.le hz

/-! ### The bound in `L²` -/

/-- `(1/T ∫_0^T f)² ≤ 1/T ∫_0^T f²`, with values in `[0,∞]`. -/
theorem ofReal_mean_sq_le {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 T))) :
    ENNReal.ofReal ((T⁻¹ * ∫ t in (0 : ℝ)..T, f t) ^ 2) ≤
      (ENNReal.ofReal T)⁻¹ * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (f t ^ 2) := by
  rcases eq_or_ne (∫⁻ t in Ioc 0 T, ENNReal.ofReal (f t ^ 2)) ⊤ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)]; exact le_top
  have hi2 : Integrable (fun t => f t ^ 2) (volume.restrict (Ioc 0 T)) := by
    refine ⟨hf.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _)]
    exact h.lt_top
  have hi1 : Integrable f (volume.restrict (Ioc 0 T)) :=
    ((memLp_two_iff_integrable_sq hf).2 hi2).integrable (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun t => sq_nonneg _),
    ← ENNReal.ofReal_inv_of_pos hT, ← ENNReal.ofReal_mul (by positivity),
    intervalIntegral.integral_of_le hT.le]
  refine ENNReal.ofReal_le_ofReal ?_
  set I := ∫ t in Ioc 0 T, f t with hI
  set m := T⁻¹ * I with hm
  have h1 : 0 ≤ ∫ t in Ioc 0 T, (f t - m) ^ 2 := integral_nonneg fun t => sq_nonneg _
  have h2 : ∫ t in Ioc 0 T, (f t - m) ^ 2 =
      (∫ t in Ioc 0 T, f t ^ 2) - 2 * m * I + T * m ^ 2 := by
    have e : ∀ t, (f t - m) ^ 2 = f t ^ 2 - 2 * m * f t + m ^ 2 := fun t => by ring
    have i3 : Integrable (fun _ : ℝ => m ^ 2) (volume.restrict (Ioc 0 T)) := integrable_const _
    have i4 : Integrable (fun t => f t ^ 2 - 2 * m * f t) (volume.restrict (Ioc 0 T)) :=
      hi2.sub (hi1.const_mul _)
    simp only [e]
    rw [integral_add i4 i3, integral_sub hi2 (hi1.const_mul _),
      integral_const_mul, integral_const, ← hI]
    simp [hT.le]
  have h3 : I = m * T := by rw [hm]; field_simp
  rw [h2, h3] at h1
  have h4 : m ^ 2 * T ≤ ∫ t in Ioc 0 T, f t ^ 2 := by nlinarith
  rw [le_inv_mul_iff₀ hT]
  linarith

theorem lintegral_orbit_sq (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V)
    (hVm : Measurable V) :
    ∫⁻ z in closedPts W, (ENNReal.ofReal (period W z))⁻¹ *
      (∫⁻ t in Ioc 0 (period W z), ENNReal.ofReal (V (flow W t z).1 ^ 2)) ∂liouville g W ≤
        ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂trialMeas g W := by
  have hZg : ∀ p : Pos d, g.Invariant fun x => ((x, p) : Phase d) ∈ closedPts W := fun p => by
    have := hS.inv
    cases g with
    | whole => trivial
    | periodic Λ => exact fun k x => propext (closedPts_translate hS.pot (this k) (x, p))
  have hm : Measurable fun x => ENNReal.ofReal (V x ^ 2) := (hVm.pow_const 2).ennreal_ofReal
  have h1 := lintegral_closed_orbitMean hd hS.pot hS.latt hS.inv (measurableSet_closedPts hS.pot)
    subset_rfl (flow_mem_closedPts hS.pot) hZg (f := fun z => ENNReal.ofReal (V z.1 ^ 2))
    (hm.comp measurable_fst) (by
      intro p
      have := hV.invariant
      cases g with
      | whole => trivial
      | periodic Λ => intro k x; simp only [this k x])
  rw [h1, ← lintegral_fst_liouville hS.pot g hm]
  exact setLIntegral_le_lintegral _ _

theorem lintegral_sq_trialMeas_ne_top (hV : IsTrial g W V) :
    ∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂trialMeas g W ≠ ⊤ := by
  have h1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have h2 := ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).1 h1).2
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _)] at h2
  exact h2.ne

/-- Along almost every closed orbit a trial function is square integrable over one period. -/
theorem ae_memLp_orbit (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) :
    ∀ᵐ z ∂liouville g W, z ∈ closedPts W →
      MemLp (fun t => V (flow W t z).1) 2 (volume.restrict (Ioc 0 (period W z))) := by
  obtain ⟨V₀, hm, hV₀, he⟩ := exists_measurable_rep hd hS hV
  have h1 := (lintegral_orbit_sq hd hS hV₀ hm).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_sq_trialMeas_ne_top hV₀).lt_top)
  have hflow : Measurable fun q : Phase d × ℝ => ENNReal.ofReal (V₀ (flow W q.2 q.1).1 ^ 2) :=
    ((hm.comp (measurable_fst.comp
      (hS.pot.isGlobalFlow.cont.measurable.comp measurable_swap))).pow_const 2).ennreal_ofReal
  set τ := (closedPts W).indicator (period W) with hτ
  have hτm := measurable_period hS.pot
  have hZ := measurableSet_closedPts hS.pot
  have hmeas : Measurable fun z => (ENNReal.ofReal (τ z))⁻¹ *
      ∫⁻ t in Ioc 0 (τ z), ENNReal.ofReal (V₀ (flow W t z).1 ^ 2) := by
    refine hτm.ennreal_ofReal.inv.mul ?_
    have hs : MeasurableSet {q : Phase d × ℝ | q.2 ∈ Ioc 0 (τ q.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hτm.comp measurable_fst))
    have h2 := (hflow.indicator hs).lintegral_prod_right' (ν := (volume : Measure ℝ))
    have e : (fun z => ∫⁻ t in Ioc 0 (τ z), ENNReal.ofReal (V₀ (flow W t z).1 ^ 2)) = fun z =>
        ∫⁻ t : ℝ, {q : Phase d × ℝ | q.2 ∈ Ioc 0 (τ q.1)}.indicator
          (fun q => ENNReal.ofReal (V₀ (flow W q.2 q.1).1 ^ 2)) (z, t) := by
      ext z
      rw [← lintegral_indicator measurableSet_Ioc]; rfl
    rw [e]; exact h2
  have h3 : ∫⁻ z in closedPts W, (ENNReal.ofReal (τ z))⁻¹ *
      (∫⁻ t in Ioc 0 (τ z), ENNReal.ofReal (V₀ (flow W t z).1 ^ 2)) ∂liouville g W < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun hZ fun z hz => ?_) h1
    simp only [hτ, indicator_of_mem hz]
  have h4 := (ae_restrict_iff' hZ).1 (ae_lt_top hmeas h3.ne)
  filter_upwards [h4, ae_ae_orbit hd hS.pot g he] with z hz hze hzc
  have h5 := hz hzc
  simp only [hτ, indicator_of_mem hzc] at h5
  have hc := continuous_flow_left hS.pot z
  have hmz : Measurable fun t => V₀ (flow W t z).1 :=
    hm.comp (continuous_fst.comp hc).measurable
  have h6 : ∫⁻ t in Ioc 0 (period W z), ENNReal.ofReal (V₀ (flow W t z).1 ^ 2) < ⊤ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)] at h5
    exact lt_irrefl _ h5
  have h7 : MemLp (fun t => V₀ (flow W t z).1) 2 (volume.restrict (Ioc 0 (period W z))) := by
    refine (memLp_two_iff_integrable_sq hmz.aestronglyMeasurable).2
      ⟨(hmz.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _)]
    exact h6
  exact h7.ae_eq (ae_restrict_of_ae hze)

/-- `V̄` is measurable on `𝒵` up to a null set. -/
theorem aestronglyMeasurable_orbitMean (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) :
    AEStronglyMeasurable (orbitMean W V) ((liouville g W).restrict (closedPts W)) := by
  obtain ⟨V₀, hm, -, he⟩ := exists_measurable_rep hd hS hV
  have hZ := measurableSet_closedPts hS.pot
  refine ⟨_, (measurable_orbitMean hS.pot hm).stronglyMeasurable, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' hZ]
  filter_upwards [orbitMean_ae_eq hd hS.pot g he] with z hz hzc
  rw [indicator_of_mem hzc, hz hzc]

theorem lintegral_orbitMean_sq_le (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) :
    ∫⁻ z in closedPts W, ENNReal.ofReal (orbitMean W V z ^ 2) ∂liouville g W ≤
      ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂trialMeas g W := by
  obtain ⟨V₀, hm, hV₀, he⟩ := exists_measurable_rep hd hS hV
  have hZ := measurableSet_closedPts hS.pot
  have h1 : ∫⁻ z in closedPts W, ENNReal.ofReal (orbitMean W V z ^ 2) ∂liouville g W =
      ∫⁻ z in closedPts W, ENNReal.ofReal (orbitMean W V₀ z ^ 2) ∂liouville g W := by
    refine lintegral_congr_ae ((ae_restrict_iff' hZ).2 ?_)
    filter_upwards [orbitMean_ae_eq hd hS.pot g he] with z hz hzc
    rw [hz hzc]
  have h2 : ∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂trialMeas g W =
      ∫⁻ x, ENNReal.ofReal (V₀ x ^ 2) ∂trialMeas g W := by
    refine lintegral_congr_ae ((ae_trialMeas_iff hd hS.pot).2 (ae_restrict_of_ae ?_))
    filter_upwards [he] with x hx
    rw [hx]
  rw [h1, h2]
  refine (setLIntegral_mono' hZ fun z hz => ?_).trans (lintegral_orbit_sq hd hS hV₀ hm)
  exact ofReal_mean_sq_le (period_spec hS.pot hz).1 (hm.comp (continuous_fst.comp
    (continuous_flow_left hS.pot z)).measurable).aestronglyMeasurable

theorem memLp_orbitMean (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) :
    MemLp (orbitMean W V) 2 ((liouville g W).restrict (closedPts W)) := by
  have hm := aestronglyMeasurable_orbitMean hd hS hV
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _)]
  exact (lintegral_orbitMean_sq_le hd hS hV).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_sq_trialMeas_ne_top hV).lt_top)

/-! ### `∫ n₀ V² dx` -/

theorem integrable_trialMeas_iff (hd : 0 < d) (hW : IsPotential W) {f : Pos d → ℝ} :
    Integrable f (trialMeas g W) ↔ IntegrableOn (fun x => levelDensity W x * f x) (g.cell d) := by
  rw [trialMeas, integrable_withDensity_iff (measurable_levelDensity hW).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (levelDensity_pos hd hW x).le, mul_comm]

theorem integral_trialMeas (hd : 0 < d) (hW : IsPotential W) (f : Pos d → ℝ) :
    ∫ x, f x ∂trialMeas g W = ∫ x in g.cell d, levelDensity W x * f x := by
  rw [trialMeas, integral_withDensity_eq_integral_toReal_smul
    (measurable_levelDensity hW).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (levelDensity_pos hd hW x).le, smul_eq_mul]

theorem quadTerm_eq (hd : 0 < d) (hW : IsPotential W) (V : Pos d → ℝ) :
    quadTerm g W V = ∫ x, V x ^ 2 ∂trialMeas g W := (integral_trialMeas hd hW _).symm

theorem cPi_pos (d : ℕ) : 0 < cPi d := by unfold cPi; positivity

/-- **The orbit mean is a contraction**: `(2π)^{-d} ∫_𝒵 V̄² dσ ≤ ∫ n₀ V² dx`. -/
theorem integral_orbitMean_sq_le (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) :
    cPi d * ∫ z in closedPts W, orbitMean W V z ^ 2 ∂liouville g W ≤ quadTerm g W V := by
  have h1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  rw [quadTerm_eq hd hS.pot, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) ((aestronglyMeasurable_orbitMean hd hS hV).pow 2),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) 
      (h1.aestronglyMeasurable.pow 2),
    cPi, inv_mul_le_iff₀ hpi]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_sq_trialMeas_ne_top hV))
    (lintegral_orbitMean_sq_le hd hS hV)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpi.le] at h2

/-! ### Linearity -/

theorem isTrial_lin (hV : IsTrial g W V) (hV' : IsTrial g W V') (a b : ℝ) :
    IsTrial g W fun x => a * V x + b * V' x where
  invariant := by
    have h1 := hV.invariant
    have h2 := hV'.invariant
    cases g with
    | whole => trivial
    | periodic Λ => intro k x; simp only [h1 k x, h2 k x]
  memLp := (hV.memLp.const_mul a).add (hV'.memLp.const_mul b)

/-- `V ↦ V̄` is linear, up to null sets. -/
theorem orbitMean_lin (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V)
    (hV' : IsTrial g W V') (a b : ℝ) : ∀ᵐ z ∂liouville g W, z ∈ closedPts W →
      orbitMean W (fun x => a * V x + b * V' x) z =
        a * orbitMean W V z + b * orbitMean W V' z := by
  filter_upwards [ae_memLp_orbit hd hS hV, ae_memLp_orbit hd hS hV'] with z h1 h2 hz
  have hτ := (period_spec hS.pot hz).1.le
  have i1 : Integrable (fun t => V (flow W t z).1) (volume.restrict (Ioc 0 (period W z))) :=
    (h1 hz).integrable (by norm_num)
  have i2 : Integrable (fun t => V' (flow W t z).1) (volume.restrict (Ioc 0 (period W z))) :=
    (h2 hz).integrable (by norm_num)
  simp only [orbitMean, intervalIntegral.integral_of_le hτ]
  rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]
  ring

end NextOrder.Dyn
