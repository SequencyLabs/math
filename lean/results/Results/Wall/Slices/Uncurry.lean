import Results.Wall.Fields

/-! Package A6: an `L²` function of `x` with values in `L²(Y)` is a function of `(x, y)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open Results.Wall.FieldsAux (sect coeFn_sect ae_memLp_sect memLp_sect)

noncomputable section

namespace Results.Wall.SlicesAux

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsSeparable ν]

/-- Every `L²` function with values in `L²(Y)` comes from a function on the product. -/
theorem exists_uncurry (U : X → Lp ℂ 2 ν) (hU : MemLp U 2 μ) :
    ∃ H : X × Y → ℂ, MemLp H 2 (μ.prod ν) ∧
      ∀ᵐ x ∂μ, (U x : Y → ℂ) =ᵐ[ν] fun y => H (x, y) := by
  set T : Lp ℂ 2 (μ.prod ν) → Lp (Lp ℂ 2 ν) 2 μ :=
    fun H => (memLp_sect (μ := μ) (ν := ν) (Lp.memLp H)).1.toLp _ with hT
  have Tae : ∀ H, ∀ᵐ x ∂μ, T H x = sect ν (H : X × Y → ℂ) x := fun H =>
    (memLp_sect (μ := μ) (ν := ν) (Lp.memLp H)).1.coeFn_toLp
  have Tadd : ∀ a b, T (a + b) = T a + T b := by
    intro a b
    refine Lp.ext ?_
    filter_upwards [Tae (a + b), Tae a, Tae b, Lp.coeFn_add (T a) (T b),
      ae_memLp_sect (Lp.memLp a), ae_memLp_sect (Lp.memLp b), ae_memLp_sect (Lp.memLp (a + b)),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add a b)] with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, h4, Pi.add_apply, h2, h3]
    refine Lp.ext ?_
    filter_upwards [coeFn_sect h7, coeFn_sect h5, coeFn_sect h6,
      Lp.coeFn_add (sect ν (a : X × Y → ℂ) x) (sect ν (b : X × Y → ℂ) x), h8]
      with y e1 e2 e3 e4 e5
    rw [e1, e4, Pi.add_apply, e2, e3, e5, Pi.add_apply]
  have Tnorm : ∀ a, ‖T a‖ = ‖a‖ := by
    intro a
    rw [hT]
    simp only [Lp.norm_toLp]
    rw [(memLp_sect (μ := μ) (ν := ν) (Lp.memLp a)).2, Lp.norm_def]
  have Tiso : Isometry T := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h := Tadd (a - b) b
    rw [sub_add_cancel] at h
    rw [dist_eq_norm, dist_eq_norm, h, add_sub_cancel_right, Tnorm]
  have hcl : IsClosed (Set.range T) := Tiso.isClosedEmbedding.isClosed_range
  have all : ∀ W : Lp (Lp ℂ 2 ν) 2 μ, W ∈ Set.range T := by
    intro W
    refine Lp.induction ENNReal.ofNat_ne_top (motive := fun W => W ∈ Set.range T)
      (fun c s hs hμs => ?_) (fun f g hf hg _ h1 h2 => ?_) hcl W
    · have hm : MemLp (fun z : X × Y => s.indicator (fun _ => (1 : ℂ)) z.1 * c z.2) 2
          (μ.prod ν) := by
        have m1 : MemLp (s.indicator fun _ : X => (1 : ℂ)) 2 μ :=
          memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hμs.ne)
        have m2 : MemLp (c : Y → ℂ) 2 ν := Lp.memLp c
        have hm : AEStronglyMeasurable
            (fun z : X × Y => s.indicator (fun _ => (1 : ℂ)) z.1 * c z.2) (μ.prod ν) :=
          m1.aestronglyMeasurable.comp_fst.mul m2.aestronglyMeasurable.comp_snd
        rw [memLp_two_iff_integrable_sq_norm hm]
        simp only [norm_mul, mul_pow]
        exact ((memLp_two_iff_integrable_sq_norm m1.aestronglyMeasurable).1 m1).mul_prod
          ((memLp_two_iff_integrable_sq_norm m2.aestronglyMeasurable).1 m2)
      refine ⟨hm.toLp _, Lp.ext ?_⟩
      rw [Lp.simpleFunc.coe_indicatorConst]
      filter_upwards [Tae (hm.toLp _), indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := hμs.ne) (c := c), ae_memLp_sect (Lp.memLp (hm.toLp _)),
        Measure.ae_ae_of_ae_prod hm.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2]
      refine Lp.ext ?_
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        filter_upwards [coeFn_sect h3, h4] with y e1 e2
        rw [e1, e2, Set.indicator_of_mem hx, one_mul]
      · rw [Set.indicator_of_notMem hx]
        filter_upwards [coeFn_sect h3, h4, Lp.coeFn_zero ℂ 2 ν] with y e1 e2 e3
        rw [e1, e2, Set.indicator_of_notMem hx, zero_mul, e3, Pi.zero_apply]
    · obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact ⟨a + b, by rw [Tadd, ha, hb]⟩
  obtain ⟨H, hH⟩ := all (hU.toLp U)
  refine ⟨H, Lp.memLp H, ?_⟩
  filter_upwards [hU.coeFn_toLp, Tae H, ae_memLp_sect (Lp.memLp H)] with x h1 h2 h3
  rw [← h1, ← hH, h2]
  exact coeFn_sect h3

end Results.Wall.SlicesAux
