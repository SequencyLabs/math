module

public import NextOrder.Returns.Input
public import NextOrder.Stub.D4
public import NextOrder.Stub.K1

/-!
# The sum over the returns: bounds and measurability (node SIGNM of RETURNS)

* `Ret.orbSum_bdd`: `orbSum` is bounded, uniformly in `h` and `z`.
* `Ret.aestronglyMeasurable_section`, `Ret.aestronglyMeasurable_orbSum`: measurability in the
  direction `ζ`, for almost every `x` and then for all `h` and `w`; and in `(x,ζ)`.
* `Ret.integral_D0`: the integral of the contribution of the closed orbits over one cell.

**Proof.**  The periods of the closed orbits are at least `t₂ > 0`, because `W ≥ v₀ > 0` and `∇W` is
bounded.  If `w(t) = 0` for `|t| ≥ M`, the sum over `k` has only terms with `|k| ≤ N`, where
`M ≤ t₂(N+1)`.  The sign exponent agrees with a Borel function `m` outside a null set `𝒩` which
depends on `W` only.  With `m` in the place of `signExp W` the sum is a Borel function of `z`
(`Ret.measurable_orbG`), and outside `𝒩` nothing changes, for all `h` and `w` at the same time.  By
Fubini almost every section of `𝒩` is a null set.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-- The periods of the closed orbits are bounded from below by a positive constant. -/
theorem exists_period_lower {v₀ B : ℝ} (hW : Pots W V v₀ B) :
    ∃ t₂, 0 < t₂ ∧ ∀ z ∈ closedPts W, t₂ ≤ period W z := by
  obtain ⟨L, hL⟩ := hW.W_bdd 1
  have hg (x : Pos d) : ‖gradient W x‖ ≤ |L| + 1 := by
    rw [Dyn.norm_gradient, ← norm_iteratedFDeriv_one]
    linarith [hL x, le_abs_self L]
  have hG : 0 < |L| + 1 := by positivity
  have hv := hW.v₀_pos
  exact ⟨√v₀ / (|L| + 1), by positivity, fun z hz =>
    Dyn.le_period hW.isPotential (Real.sqrt_pos.2 hv) hG
      (fun x => by rw [Real.sq_sqrt hv.le]; exact hW.lower x) hg hz⟩

/-- One term of `orbSum`, with an arbitrary function `m` in the place of the sign exponent. -/
def orbT (W V : Pos d → ℝ) (m : Phase d → ℕ) (w : ℝ → ℂ) (h : ℝ) (z : Phase d) (k : ℤ) : ℂ :=
  if k = 0 then 0 else w (k * period W z) * (-1 : ℂ) ^ (k * (m z : ℤ)) *
    cexp (-(I * k * ((action W z / h + orbInt W V z (period W z) : ℝ) : ℂ)))

open Classical in
/-- `orbSum` with an arbitrary function `m` in the place of the sign exponent. -/
def orbG (W V : Pos d → ℝ) (m : Phase d → ℕ) (w : ℝ → ℂ) (h : ℝ) (z : Phase d) : ℂ :=
  w 0 + if z ∈ closedPts W then ∑' k : ℤ, orbT W V m w h z k else 0

theorem orbSum_eq_orbG (w : ℝ → ℂ) (h : ℝ) (z : Phase d) :
    orbSum W V w h z = orbG W V (signExp W) w h z := rfl

theorem orbG_congr {m m' : Phase d → ℕ} {z : Phase d} (hz : z ∈ closedPts W → m z = m' z)
    (w : ℝ → ℂ) (h : ℝ) : orbG W V m w h z = orbG W V m' w h z := by
  unfold orbG
  split_ifs with h1
  · simp only [orbT, hz h1]
  · rfl

theorem norm_orbT_le {w : ℝ → ℂ} {C : ℝ} (hC : ∀ t, ‖w t‖ ≤ C) (m : Phase d → ℕ) (h : ℝ)
    (z : Phase d) (k : ℤ) : ‖orbT W V m w h z k‖ ≤ C := by
  unfold orbT
  split_ifs with hk
  · rw [norm_zero]; exact (norm_nonneg _).trans (hC 0)
  · have h1 : ‖cexp (-(I * k * ((action W z / h + orbInt W V z (period W z) : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul, norm_mul, h1, mul_one, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
    exact hC _

/-- Only finitely many returns contribute; the number does not depend on `h` and `z`. -/
theorem exists_orbT_eq_zero {v₀ B : ℝ} (hW : Pots W V v₀ B) {w : ℝ → ℂ}
    (hwc : HasCompactSupport w) : ∃ N : ℕ, ∀ (m : Phase d → ℕ) (h : ℝ), ∀ z ∈ closedPts W,
      ∀ k ∉ Finset.Icc (-(N : ℤ)) N, orbT W V m w h z k = 0 := by
  obtain ⟨t₂, ht₂, hper⟩ := exists_period_lower hW
  obtain ⟨M, hM⟩ := hwc.isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (M / t₂)
  refine ⟨N, fun m h z hz k hk => ?_⟩
  have h1 : (N : ℝ) ≤ |(k : ℝ)| := by
    have : (N : ℤ) ≤ |k| := by
      by_contra h2
      exact hk (Finset.mem_Icc.2 (abs_le.1 (not_le.1 h2).le))
    exact_mod_cast this
  have h2 : M < |(k : ℝ)| * period W z := calc
    M < N * t₂ := (div_lt_iff₀ ht₂).1 hN
    _ ≤ _ := mul_le_mul h1 (hper z hz) ht₂.le (abs_nonneg _)
  have h3 : w (k * period W z) = 0 := by
    by_contra h4
    have h5 := hM _ (subset_tsupport w h4)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ht₂.trans_le (hper z hz))] at h5
    linarith
  simp [orbT, h3]

/-- SIGNM (a). -/
theorem orbSum_bdd {v₀ B : ℝ} (hW : Pots W V v₀ B) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) : ∃ A, ∀ h z, ‖orbSum W V w h z‖ ≤ A := by
  obtain ⟨C, hC⟩ := hwc.exists_bound_of_continuous hw.continuous
  obtain ⟨N, hN⟩ := exists_orbT_eq_zero hW hwc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C + (Finset.Icc (-(N : ℤ)) N).card • C, fun h z => ?_⟩
  rw [orbSum_eq_orbG, orbG]
  refine (norm_add_le _ _).trans (add_le_add (hC 0) ?_)
  split_ifs with hz
  · rw [tsum_eq_sum fun k hk => hN _ h z hz k hk]
    exact norm_sum_le_of_le _ (fun k _ => norm_orbT_le hC _ h z k) |>.trans (by simp)
  · rw [norm_zero]; positivity

/-- `orbG` is a Borel function if `m` is one. -/
theorem measurable_orbG {v₀ B : ℝ} (hW : Pots W V v₀ B) {m : Phase d → ℕ} (hm : Measurable m)
    {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w) (h : ℝ) :
    Measurable (orbG W V m w h) := by
  have hP := hW.isPotential
  obtain ⟨N, hN⟩ := exists_orbT_eq_zero hW hwc
  have hZ := Dyn.measurableSet_closedPts hP
  have hτ := Dyn.measurable_period hP
  have hS := Dyn.measurable_action hP
  have hV := Dyn.measurable_orbitMean hP hW.V_smooth.continuous.measurable
  set τ := (closedPts W).indicator (period W)
  set S := (closedPts W).indicator (action W)
  set Vb := (closedPts W).indicator (orbitMean W V)
  have e : orbG W V m w h = fun z => w 0 + (closedPts W).indicator (fun z =>
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, if k = 0 then 0 else
        w (k * τ z) * (-1 : ℂ) ^ (k * (m z : ℤ)) *
          cexp (-(I * k * ((S z / h + τ z * Vb z : ℝ) : ℂ)))) z := by
    funext z
    rw [orbG]
    congr 1
    split_ifs with hz
    · rw [indicator_of_mem hz, tsum_eq_sum fun k hk => hN _ h z hz k hk]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : orbInt W V z (period W z) = period W z * orbitMean W V z := by
        rw [orbitMean, orbInt, mul_inv_cancel_left₀ (Dyn.period_spec hP hz).1.ne']
      simp only [orbT, τ, S, Vb, indicator_of_mem hz, h1]
    · rw [indicator_of_notMem hz]
  rw [e]
  refine measurable_const.add (Measurable.indicator ?_ hZ)
  refine Finset.measurable_sum _ fun k _ => ?_
  split_ifs
  · exact measurable_const
  have h1 : Measurable fun z => (-1 : ℂ) ^ (k * (m z : ℤ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (-1 : ℂ) ^ (k * (n : ℤ)))).comp hm
  have h2 : Measurable fun z => w (k * τ z) := hw.measurable.comp (hτ.const_mul _)
  have h3 : Measurable fun z => ((S z / h + τ z * Vb z : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hS.div_const _).add (hτ.mul hV))
  exact (h2.mul h1).mul (Complex.measurable_exp.comp (h3.const_mul _).neg)

/-- A Borel function that agrees with the sign exponent at almost every closed point. -/
theorem exists_measurable_signExp (hd : 2 ≤ d) (hW : IsPotential W) : ∃ m : Phase d → ℕ,
    Measurable m ∧ ∀ᵐ z ∂liouvilleOn W univ, z ∈ closedPts W → signExp W z = m z := by
  obtain ⟨m, hm, h1⟩ := Dyn.aemeasurable_signExp hd hW
  exact ⟨m, hm, (ae_restrict_iff' (Dyn.measurableSet_closedPts hW)).1 h1⟩

/-- SIGNM (b).  For almost every `x`, and then for **all** `h` and `w`. -/
theorem aestronglyMeasurable_section (hd : 2 ≤ d) {v₀ B : ℝ} (hW : Pots W V v₀ B) :
    ∀ᵐ x : Pos d, ∀ w : ℝ → ℂ, Continuous w → HasCompactSupport w → ∀ h : ℝ,
      AEStronglyMeasurable (fun ζ : Sph d => orbSum W V w h (shellPoint W (x, ζ))) (sphMeas d) := by
  have hP := hW.isPotential
  obtain ⟨m, hm, h1⟩ := exists_measurable_signExp hd hP
  filter_upwards [Measure.ae_ae_of_ae_prod ((Dyn.ae_liouvilleOn_iff hP.measurable hP.pos).1 h1)]
    with x hx w hw hwc h
  have h2 : Measurable fun ζ : Sph d => orbG W V m w h (shellPoint W (x, ζ)) :=
    (measurable_orbG hW hm hw hwc h).comp
      ((Dyn.measurable_shellPoint hP.measurable).comp measurable_prodMk_left)
  refine h2.aestronglyMeasurable.congr (hx.mono fun ζ hζ => ?_)
  exact (orbG_congr hζ w h).symm

/-- The function `orbSum` is measurable with respect to `σ`. -/
theorem aestronglyMeasurable_orbSum_liouville (hd : 2 ≤ d) {v₀ B : ℝ} (hW : Pots W V v₀ B)
    {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w) (h : ℝ) :
    AEStronglyMeasurable (orbSum W V w h) (liouvilleOn W univ) := by
  obtain ⟨m, hm, h1⟩ := exists_measurable_signExp hd hW.isPotential
  exact (measurable_orbG hW hm hw hwc h).aestronglyMeasurable.congr
    (h1.mono fun z hz => (orbG_congr hz w h).symm)

/-- SIGNM (c). -/
theorem aestronglyMeasurable_orbSum (hd : 2 ≤ d) {v₀ B : ℝ} (hW : Pots W V v₀ B) {w : ℝ → ℂ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (h : ℝ) :
    AEStronglyMeasurable (fun y : Pos d × Sph d => orbSum W V w h (shellPoint W y))
      ((volume : Measure (Pos d)).prod (sphMeas d)) := by
  have hP := hW.isPotential
  obtain ⟨m, hm, h1⟩ := exists_measurable_signExp hd hP
  exact ((measurable_orbG hW hm hw hwc h).comp
    (Dyn.measurable_shellPoint hP.measurable)).aestronglyMeasurable.congr
      (((Dyn.ae_liouvilleOn_iff hP.measurable hP.pos).1 h1).mono fun y hy =>
        (orbG_congr hy w h).symm)

/-- The cell `[0,Λ)^d` lies in a compact set. -/
theorem exists_compact_cell (d : ℕ) (Λ : ℝ) :
    ∃ K : Set (Pos d), IsCompact K ∧ Geom.cell d (.periodic Λ) ⊆ K := by
  refine ⟨(WithLp.toLp 2 : (Fin d → ℝ) → Pos d) '' Set.pi univ fun _ => Icc 0 Λ,
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _), fun x hx => ?_⟩
  exact ⟨WithLp.ofLp x, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩

theorem volume_cell_ne_top (d : ℕ) (Λ : ℝ) : volume (Geom.cell d (.periodic Λ)) ≠ ⊤ := by
  obtain ⟨K, hK, h⟩ := exists_compact_cell d Λ
  exact ((measure_mono h).trans_lt hK.measure_lt_top).ne

/-- `σ` over one cell is a finite measure. -/
theorem isFiniteMeasure_liouville (hW : IsPotential W) (Λ : ℝ) :
    IsFiniteMeasure (liouville (.periodic Λ) W) := by
  obtain ⟨K, hK, h⟩ := exists_compact_cell d Λ
  have hm := Dyn.measurableSet_cell (d := d) (.periodic Λ)
  refine ⟨?_⟩
  rw [liouville, Dyn.liouvilleOn_eq_restrict hW.measurable hm, Measure.restrict_apply_univ]
  have h1 : {z : Phase d | z.1 ∈ Geom.cell d (.periodic Λ)} ⊆ {z | z.1 ∈ K} := fun z hz => h hz
  exact (measure_mono h1).trans_lt
    (Dyn.liouvilleOn_lt_top hW.smooth.continuous hW.pos hK univ)

/-- SIGNM with `Dyn.integral_fibre`.  The integral of the contribution of the closed orbits over one
cell. -/
theorem integral_D0 (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) (hV : SmoothPer (latt Λ) V)
    {f : ℝ → ℝ} (hf : Band f) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (ksum W f h V) (closedPts W) (liouville (.periodic Λ) W) ∧
    IntegrableOn (D0 W f h V) (Geom.cell d (.periodic Λ)) ∧
    ∫ x in Geom.cell d (.periodic Λ), D0 W f h V x =
      cPi d * ∫ z in closedPts W, ksum W f h V z ∂liouville (.periodic Λ) W := by
  have hP := hW.toIsPotential
  obtain ⟨B, hB⟩ := hP.bdd
  obtain ⟨v₀, hp⟩ := exists_pots hW hB hV
  have hZ := Dyn.measurableSet_closedPts hP
  have hfin := isFiniteMeasure_liouville hP Λ
  obtain ⟨A, hA⟩ := orbSum_bdd hp hf.contDiff_hatR hf.compact
  have hm : AEStronglyMeasurable (orbSum W V (hatR f) h) (liouville (.periodic Λ) W) := by
    rw [liouville, Dyn.liouvilleOn_eq_restrict hP.measurable (Dyn.measurableSet_cell (.periodic Λ))]
    exact (aestronglyMeasurable_orbSum_liouville hd hp hf.continuous_hatR hf.compact h).restrict
  have hi : Integrable (orbSum W V (hatR f) h) (liouville (.periodic Λ) W) :=
    (integrable_const A).mono' hm (.of_forall fun z => hA h z)
  have h1 : IntegrableOn (ksum W f h V) (closedPts W) (liouville (.periodic Λ) W) := by
    refine ((hi.re.sub (integrable_const (hatR f 0).re)).integrableOn).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem hZ] with z hz
    simp only [Pi.sub_apply, RCLike.re_to_complex, orbSum_re hP f hh hz, add_sub_cancel_left]
  have h2 := Dyn.integral_fibre (d := d) (by omega) hW
    (c := (closedPts W).indicator (ksum W f h V)) (F := fun _ => 1) aestronglyMeasurable_const
    (by simpa only [mul_one] using (integrable_indicator_iff hZ).2 h1)
  simp only [mul_one, integral_indicator hZ] at h2
  exact ⟨h1, h2.1, h2.2⟩

end Ret

end NextOrder
