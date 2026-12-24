module

public import NextOrder.Fourth.Stub.R6
public import NextOrder.Fourth.Stub.R9
public import NextOrder.Fourth.Rods.CircleTube

/-!
# The symmetries of the averaged matrix element (second part of T8a)

`avgR C W κ S w h z` is the average over `s` and `t` of `⟨χU_zv, e^{-itK_s}χU_zv⟩`.

* `avgR_rotate`, `avgR_translate`: it is invariant under every isometry and every translation of
  space under which `W` is invariant, if the cut-offs are functions of `|p|`.  The operators
  `u ↦ u(R⁻¹x)` (`rotL`) and `u ↦ u(x-a)` commute with `m(hD)`, `χ(hD)`, `W` and map packets with a
  radial profile to packets.
* `continuous_avgR`: it is a continuous function of `z`.
* `norm_avgR_sub_le`: two potentials for which the matrix elements differ by at most `X`.
* `integral_tube_cell`: the integral of a periodic function over the tube does not depend on the
  cell.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods.R10

variable {d : ℕ}

/-! ### Isometries as operators -/

/-- `(rotL R u)(x) = u(R⁻¹x)`. -/
def rotL (R : Pos d ≃ₗᵢ[ℝ] Pos d) : L2 d →ₗᵢ[ℂ] L2 d :=
  Lp.compMeasurePreservingₗᵢ ℂ R.symm R.symm.measurePreserving

theorem rotL_ae (R : Pos d ≃ₗᵢ[ℝ] Pos d) (u : L2 d) :
    rotL R u =ᵐ[volume] fun x => u (R.symm x) :=
  Lp.coeFn_compMeasurePreserving u R.symm.measurePreserving

theorem rotL_toLp (R : Pos d ≃ₗᵢ[ℝ] Pos d) {f g : 𝓢(Pos d, ℂ)} (h : ∀ x, g x = f (R.symm x)) :
    rotL R (f.toLp 2) = g.toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [rotL_ae R (f.toLp 2), g.coeFn_toLp two_ne_zero volume,
    R.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp two_ne_zero volume)] with x h1 h2 h3
  rw [h1, h2, h]
  exact h3

/-- The Fourier transform commutes with isometries. -/
theorem fourier_rotL (R : Pos d ≃ₗᵢ[ℝ] Pos d) (u : L2 d) : 𝓕 (rotL R u) = rotL R (𝓕 u) := by
  have hc : Continuous fun u : L2 d => 𝓕 u := (Lp.fourierTransformₗᵢ (Pos d) ℂ).continuous
  have hd := SchwartzMap.denseRange_toLpCLM (E := Pos d) (F := ℂ) (p := 2)
    (μ := (volume : Measure (Pos d))) ENNReal.ofNat_ne_top
  refine congrFun (hd.equalizer (hc.comp (rotL R).continuous) ((rotL R).continuous.comp hc)
    (funext fun f => ?_)) u
  let g : 𝓢(Pos d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (R.symm.toContinuousLinearEquiv) f
  change 𝓕 (rotL R (f.toLp 2)) = rotL R (𝓕 (f.toLp 2))
  rw [rotL_toLp R (g := g) fun x => rfl, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine (rotL_toLp R fun x => ?_).symm
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact Real.fourier_comp_linearIsometry R.symm f x

theorem mulFn_rotL (R : Pos d ≃ₗᵢ[ℝ] Pos d) {b : Pos d → ℂ} (hb : ∀ x, b (R x) = b x) (u : L2 d) :
    mulFn b (rotL R u) = rotL R (mulFn b u) := by
  by_cases h : MemLp b ∞ (volume : Measure (Pos d))
  · refine Lp.ext ?_
    filter_upwards [Kinetic.mulFn_ae h (rotL R u), rotL_ae R (mulFn b u), rotL_ae R u,
      R.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Kinetic.mulFn_ae h u)]
      with x h1 h2 h3 h4
    rw [h1, h2, h3]
    refine Eq.trans ?_ h4.symm
    simp only [Function.comp_apply]
    rw [← hb (R.symm x), R.apply_symm_apply]
  · rw [Kinetic.mulFn_of_not h, zero_apply, zero_apply, map_zero]

theorem fourierMul_rotL (R : Pos d ≃ₗᵢ[ℝ] Pos d) {g : Pos d → ℂ} (hg : ∀ x, g (R x) = g x)
    (u : L2 d) : fourierMul g (rotL R u) = rotL R (fourierMul g u) := by
  refine Kinetic.fourier_injective ?_
  rw [Kinetic.fourier_fourierMul, fourier_rotL, fourier_rotL, Kinetic.fourier_fourierMul,
    mulFn_rotL R hg]

theorem mulFn_shift {b : Pos d → ℂ} {a : Pos d} (hb : ∀ x, b (x + a) = b x) (u : L2 d) :
    mulFn b (Kinetic.shift a u) = Kinetic.shift a (mulFn b u) := by
  by_cases h : MemLp b ∞ (volume : Measure (Pos d))
  · rw [Kinetic.shift_mulFn h]
    congr 2
    funext x
    rw [← hb (x - a), sub_add_cancel]
  · rw [Kinetic.mulFn_of_not h, zero_apply, zero_apply, map_zero]

/-! ### Packets -/

theorem gau0_eq {x y : Pos d} (h : ‖x‖ = ‖y‖) : gau0 (0 : Pos d) x = gau0 (0 : Pos d) y := by
  rw [Ret.gau0_apply, Ret.gau0_apply, h]; simp

theorem rotL_pk (R : Pos d ≃ₗᵢ[ℝ] Pos d) {h : ℝ} (hh : 0 < h) (z : Phase d) :
    rotL R (pk h z (gau0 0)) = pk h (R z.1, R z.2) (gau0 0) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  refine rotL_toLp R fun x => ?_
  rw [Op.pkt_apply (by exact hs), Op.pkt_apply (by exact hs)]
  have e : R (R.symm x - z.1) = x - R z.1 := by rw [map_sub, R.apply_symm_apply]
  simp only [cen]
  rw [← e, R.inner_map_map, ← map_smul]
  congr 1
  exact gau0_eq (R.norm_map _)

/-! ### Invariance of the average -/

/-- Invariance from an isometry of `L²` that commutes with the symbol and the potential. -/
theorem avgR_of_intertwine {B : ℝ} (C : Cut d B) {W : Pos d → ℝ} {h : ℝ} (T : L2 d →ₗᵢ[ℂ] L2 d)
    (h1 : ∀ u, opP h C.m (T u) = T (opP h C.m u)) (h2 : ∀ u, opX W (T u) = T (opX W u))
    {z z' : Phase d} (h3 : pkf h z' C.χS (gau0 0) = T (pkf h z C.χS (gau0 0))) (κ : ℝ → ℝ) (S : ℝ)
    (w : ℝ → ℂ) : avgR C W κ S w h z' = avgR C W κ S w h z := by
  have h4 : ∀ s t u, Ug h C.m (potS W h s) t (T u) = T (Ug h C.m (potS W h s) t u) := by
    intro s t u
    refine Kinetic.evol_apply_of_intertwine (V := T.toContinuousLinearMap) (fun f => ?_) _ u
    have e1 : opX (potS W h s) = ((1 + 2 * h * s : ℝ) : ℂ) • opX W := Op.opX_const_mul _ _
    simp only [hamh, ham, e1, smul_apply, sub_apply, LinearIsometry.coe_toContinuousLinearMap, h1,
      h2, map_smul, map_sub]
  simp only [avgR, h3, h4, T.inner_map_map]

theorem avgR_rotate {B : ℝ} (C : Cut d B) (hrad : IsRad C) {W : Pos d → ℝ}
    {R : Pos d ≃ₗᵢ[ℝ] Pos d} (hW : ∀ x, W (R x) = W x) {h : ℝ} (hh : 0 < h) (κ : ℝ → ℝ) (S : ℝ)
    (w : ℝ → ℂ) (z : Phase d) :
    avgR C W κ S w h (R z.1, R z.2) = avgR C W κ S w h z := by
  have e : ∀ x : Pos d, ‖(2 * Real.pi * h) • R x‖ = ‖(2 * Real.pi * h) • x‖ := fun x => by
    rw [norm_smul, norm_smul, R.norm_map]
  refine avgR_of_intertwine C (rotL R) (fun u => ?_) (fun u => ?_) ?_ κ S w
  · exact fourierMul_rotL R (fun x => by rw [(hrad _ _ (e x)).1]) u
  · exact mulFn_rotL R (fun x => by rw [hW]) u
  · rw [pkf, pkf, ← rotL_pk R hh]
    refine fourierMul_rotL R (fun x => ?_) _
    rw [C.χS_apply, C.χS_apply, (hrad _ _ (e x)).2]

theorem avgR_translate {B : ℝ} (C : Cut d B) {W : Pos d → ℝ} {a : Pos d}
    (hW : ∀ x, W (x + a) = W x) {h : ℝ} (hh : 0 < h) (κ : ℝ → ℝ) (S : ℝ) (w : ℝ → ℂ)
    (z : Phase d) : avgR C W κ S w h (z.1 + a, z.2) = avgR C W κ S w h z := by
  refine avgR_of_intertwine C (Kinetic.shift a).toLinearIsometry (fun u => ?_) (fun u => ?_) ?_
    κ S w
  · exact (Kinetic.shift_fourierMul _ a u).symm
  · exact mulFn_shift (fun x => by rw [hW]) u
  · exact R6.pkf_translate hh a z _ _

/-! ### Continuity, and a bound without decay -/

/-- `⟨χU_zv, e^{-itK_s}χU_zv⟩`. -/
def mel {B : ℝ} (C : Cut d B) (W : Pos d → ℝ) (h s : ℝ) (z : Phase d) (t : ℝ) : ℂ :=
  ⟪pkf h z C.χS (gau0 0), Ug h C.m (potS W h s) (-t) (pkf h z C.χS (gau0 0))⟫_ℂ

/-- `∫ w(t) ⟨χU_zv, e^{-itK_s}χU_zv⟩ dt`. -/
def tel {B : ℝ} (C : Cut d B) (W : Pos d → ℝ) (w : ℝ → ℂ) (h s : ℝ) (z : Phase d) : ℂ :=
  ∫ t, w t * mel C W h s z t

theorem avgR_eq {B : ℝ} (C : Cut d B) (W : Pos d → ℝ) (κ : ℝ → ℝ) (S : ℝ) (w : ℝ → ℂ) (h : ℝ)
    (z : Phase d) : avgR C W κ S w h z =
      ∫ s in win h, (κ s : ℂ) * cexp (-(I * S * s)) * tel C W w h s z := rfl

theorem continuous_mel {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) {h : ℝ}
    (hh : 0 < h) : Continuous fun q : (ℝ × Phase d) × ℝ => mel C W h q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (ℝ × Phase d) × ℝ => pkf h q.1.2 C.χS (gau0 0) :=
    (R6.continuous_pkf hh _ _).comp (by fun_prop)
  have h2 : Continuous fun q : (ℝ × Phase d) × ℝ => Ug h C.m (potS W h q.1.1) (-q.2) :=
    (R9.continuous_Ug_potS hW h C.m).comp (f := fun q : (ℝ × Phase d) × ℝ => (q.1.1, q.2))
      (by fun_prop)
  exact h1.inner (h2.clm_apply h1)

section bounds

variable {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) {w : ℝ → ℂ}
  (hw : Continuous w) (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h)

include hW hw hwc hh

theorem continuous_tel : Continuous fun q : ℝ × Phase d => tel C W w h q.1 q.2 := by
  have e : ∀ q : ℝ × Phase d, tel C W w h q.1 q.2 =
      ∫ t in tsupport w, w t * mel C W h q.1 q.2 t := fun q =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]).symm
  simp only [e]
  refine continuous_parametric_integral_of_continuous
    (f := fun (q : ℝ × Phase d) t => w t * mel C W h q.1 q.2 t) ?_ hwc
  exact (hw.comp continuous_snd).mul (continuous_mel C hW hh)

omit hW hw hwc hh in
theorem isCompact_win (h : ℝ) : IsCompact (win h) := by
  have e : win h = Icc (-h ^ (-(1 / 2) : ℝ)) (h ^ (-(1 / 2) : ℝ)) := by
    ext s; simp only [win, mem_ofPred_eq, mem_Icc, abs_le]
  rw [e]; exact isCompact_Icc

/-- The integrand of `avgR` is continuous. -/
theorem continuous_integrand {κ : ℝ → ℝ} (hκ : Continuous κ) (S : ℝ) :
    Continuous fun q : Phase d × ℝ =>
      (κ q.2 : ℂ) * cexp (-(I * S * q.2)) * tel C W w h q.2 q.1 :=
  Continuous.mul (by fun_prop) ((continuous_tel C hW hw hwc hh).comp
    (f := fun q : Phase d × ℝ => (q.2, q.1)) (by fun_prop))

/-- `avgR` is a continuous function of the point. -/
theorem continuous_avgR {κ : ℝ → ℝ} (hκ : Continuous κ) (S : ℝ) :
    Continuous fun z : Phase d => avgR C W κ S w h z :=
  continuous_parametric_integral_of_continuous (f := fun (z : Phase d) (s : ℝ) =>
    (κ s : ℂ) * cexp (-(I * S * s)) * tel C W w h s z)
    (continuous_integrand C hW hw hwc hh hκ S) (isCompact_win h)

/-- A difference of two averages, from the matrix elements in the support of `w`. -/
theorem norm_avgR_sub_le {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) {W' : Pos d → ℝ}
    (hW' : CbB 1 Bn W') {z : Phase d} {X : ℝ} (hX : 0 ≤ X)
    (H : ∀ s ∈ win h, ∀ t, w t ≠ 0 → ‖mel C W h s z t - mel C W' h s z t‖ ≤ X) :
    ‖avgR C W κ S w h z - avgR C W' κ S w h z‖ ≤ (∫ t, ‖w t‖) * X := by
  have hi : ∀ {W : Pos d → ℝ}, CbB 1 Bn W → IntegrableOn
      (fun s : ℝ => (κ s : ℂ) * cexp (-(I * S * s)) * tel C W w h s z) (win h) := fun hW =>
    ((continuous_integrand C hW hw hwc hh hκ.band.cont S).comp
      (f := fun s : ℝ => (z, s)) (by fun_prop)).continuousOn.integrableOn_compact (isCompact_win h)
  have hw1 : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have hj : ∀ {W : Pos d → ℝ}, CbB 1 Bn W → ∀ s, Integrable fun t => w t * mel C W h s z t :=
    fun hW s => by
      refine Continuous.integrable_of_hasCompactSupport (hw.mul ?_) hwc.mul_right
      exact (continuous_mel C hW hh).comp (f := fun t : ℝ => ((s, z), t)) (by fun_prop)
  rw [avgR_eq, avgR_eq, ← integral_sub (hi hW) (hi hW')]
  refine R9.norm_win_integral_le hκ (by positivity) fun s hs => ?_
  rw [← mul_sub, norm_mul, R9.norm_kernel_phase hκ]
  refine mul_le_mul_of_nonneg_left ?_ (hκ.nonneg s)
  rw [tel, tel, ← integral_sub (hj hW s) (hj hW' s), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw1.norm.mul_const X) (.of_forall fun t => ?_)
  rw [← mul_sub, norm_mul]
  by_cases h0 : w t = 0
  · rw [h0, norm_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (H s hs t h0) (norm_nonneg _)

end bounds

/-! ### Change of the cell -/

theorem mem_circTube_lattice {r₀ ε : ℝ} (k : Fin d → ℤ) (z : Phase d) :
    (z.1 + latticeVec 6 k, z.2) ∈ circTube d r₀ ε ↔ z ∈ circTube d r₀ ε := by
  have h : ∀ i, near ((z.1 + latticeVec 6 k) i) = near (z.1 i) := fun i => by
    rw [show (z.1 + latticeVec 6 k) i = z.1 i + 6 * k i from rfl, R12.near_add]
  simp only [circTube, planR, planX, planP, h, mem_ofPred_eq]

/-- The integral of a periodic function over the tube, for the two cells. -/
theorem integral_tube_cell {r₀ ε : ℝ} (hε : 0 < ε) {F : Phase d → ℂ} (hF : Continuous F)
    (hp : ∀ (k : Fin d → ℤ) z, F (z.1 + latticeVec 6 k, z.2) = F z) :
    ∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) ∩ circTube d r₀ ε, F z =
      ∫ z in (centredCell d 6 ×ˢ univ) ∩ circTube d r₀ ε, F z := by
  have hm := R9.measurableSet_circTube d r₀ ε
  let H : Phase d → ℂ := (circTube d r₀ ε).indicator F
  let g : Pos d → ℂ := fun x => ∫ p, H (x, p)
  have hg : ∀ a x, g (x + latt 6 a) = g x := fun a x => by
    refine integral_congr_ae (.of_forall fun p => ?_)
    have h1 := mem_circTube_lattice (r₀ := r₀) (ε := ε) a (x, p)
    by_cases h : (x, p) ∈ circTube d r₀ ε
    · exact (indicator_of_mem (h1.2 h) F).trans ((hp a (x, p)).trans (indicator_of_mem h F).symm)
    · exact (indicator_of_notMem (fun h2 => h (h1.1 h2)) F).trans (indicator_of_notMem h F).symm
  have hQ1 : IsTiling (latt (d := d) 6) (Geom.cell d (.periodic 6)) := isTiling_cell (by norm_num)
  have hQ2 : IsTiling (latt (d := d) 6) (centredCell d 6) := isTiling_centredCell (by norm_num)
  have hb1 : Bornology.IsBounded (Geom.cell d (.periodic 6)) := by
    have h : Geom.cell d (.periodic 6) ⊆
        WithLp.toLp 2 '' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 6) :=
      fun x hx => ⟨x.ofLp, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩
    exact ((isCompact_univ_pi fun _ => isCompact_Icc).image
      (PiLp.continuous_toLp 2 _)).isBounded.subset h
  -- Fubini
  have key : ∀ Q : Set (Pos d), Bornology.IsBounded Q →
      IntegrableOn g Q ∧ ∫ z in (Q ×ˢ univ) ∩ circTube d r₀ ε, F z = ∫ x in Q, g x := by
    intro Q hQ
    have h1 : IntegrableOn H (Q ×ˢ univ) (volume.prod volume) := by
      have := integrableOn_tube (r₀ := r₀) hε hF hQ
      rw [IntegrableOn, integrable_indicator_iff hm, IntegrableOn, Measure.restrict_restrict hm,
        inter_comm]
      exact this
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
      exact h1.integral_prod_left
    · rw [← setIntegral_indicator hm, Measure.volume_eq_prod, setIntegral_prod _ h1]
      simp only [setIntegral_univ, g, H]
  obtain ⟨i1, e1⟩ := key _ hb1
  obtain ⟨i2, e2⟩ := key _ (isBounded_centredCell d 6)
  rw [e1, e2]
  refine Complex.ext ?_ ?_
  · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm i1,
      ← Complex.reCLM.integral_comp_comm i2]
    exact Op.Cell.setIntegral_eq hQ1 hQ2 (fun a x => by rw [hg]) (Complex.reCLM.integrable_comp i1)
      (Complex.reCLM.integrable_comp i2)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm i1,
      ← Complex.imCLM.integral_comp_comm i2]
    exact Op.Cell.setIntegral_eq hQ1 hQ2 (fun a x => by rw [hg]) (Complex.imCLM.integrable_comp i1)
      (Complex.imCLM.integrable_comp i2)

end NextOrder.Fourth.Rods.R10
