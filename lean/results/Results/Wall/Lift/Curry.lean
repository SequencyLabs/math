import Results.Wall.Defs
import Results.Wall.Fields.Curry

/-! Package A38: the splitting `z = (p, y)` with `p = (x, c)`, and `L²(X × Y) = L²(X; L²(Y))`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.LiftAux

open FieldsAux (sect coeFn_sect memLp_sect ae_memLp_sect)

/-! ### The currying isometry -/

section Curry

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsSeparable ν]

/-- The sections of a function of `L²(X × Y)` as an element of `L²(X; L²(Y))`. -/
def curryFun (G : Lp ℂ 2 (μ.prod ν)) : Lp (Lp ℂ 2 ν) 2 μ :=
  (memLp_sect (Lp.memLp G)).1.toLp (sect ν (G : X × Y → ℂ))

/-- The curried function takes the sections as values. -/
theorem coeFn_curryFun (G : Lp ℂ 2 (μ.prod ν)) :
    (curryFun G : X → Lp ℂ 2 ν) =ᵐ[μ] sect ν (G : X × Y → ℂ) :=
  (memLp_sect (Lp.memLp G)).1.coeFn_toLp

/-- Almost every section of the curried function is the section of `G`. -/
theorem ae_curryFun (G : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (curryFun G : X → Lp ℂ 2 ν) x y = G (x, y) := by
  filter_upwards [coeFn_curryFun G, ae_memLp_sect (Lp.memLp G)] with x h1 h2
  rw [h1]
  exact coeFn_sect h2

/-- Currying is linear and isometric. -/
def curryI : Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] Lp (Lp ℂ 2 ν) 2 μ where
  toFun := curryFun
  map_add' G H := by
    refine Lp.ext ?_
    filter_upwards [coeFn_curryFun (G + H), coeFn_curryFun G, coeFn_curryFun H,
      Lp.coeFn_add (curryFun G) (curryFun H), Measure.ae_ae_of_ae_prod (Lp.coeFn_add G H),
      ae_memLp_sect (Lp.memLp G), ae_memLp_sect (Lp.memLp H),
      ae_memLp_sect (Lp.memLp (G + H))] with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, h4, Pi.add_apply, h2, h3]
    refine Lp.ext ?_
    filter_upwards [coeFn_sect h8, coeFn_sect h6, coeFn_sect h7, h5,
      Lp.coeFn_add (sect ν (G : X × Y → ℂ) x) (sect ν (H : X × Y → ℂ) x)] with y a b c d e
    rw [a, e, Pi.add_apply, b, c, d, Pi.add_apply]
  map_smul' k G := by
    refine Lp.ext ?_
    filter_upwards [coeFn_curryFun (k • G), coeFn_curryFun G,
      Lp.coeFn_smul k (curryFun G), Measure.ae_ae_of_ae_prod (Lp.coeFn_smul k G),
      ae_memLp_sect (Lp.memLp G), ae_memLp_sect (Lp.memLp (k • G))] with x h1 h2 h3 h4 h5 h6
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2]
    refine Lp.ext ?_
    filter_upwards [coeFn_sect h6, coeFn_sect h5, h4,
      Lp.coeFn_smul k (sect ν (G : X × Y → ℂ) x)] with y a b c d
    rw [a, d, Pi.smul_apply, b, c, Pi.smul_apply]
  norm_map' G := by
    change ‖curryFun G‖ = ‖G‖
    rw [curryFun, Lp.norm_toLp, (memLp_sect (Lp.memLp G)).2, Lp.norm_def]

/-- Every element of `L²(X; L²(Y))` is a curried function. -/
theorem curryI_surjective : Function.Surjective (curryI (μ := μ) (ν := ν)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  intro H
  change H ∈ Set.range (curryI (μ := μ) (ν := ν))
  induction H using Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
  | @indicatorConst c s hs hμs =>
    have hm : MemLp (fun q : X × Y => s.indicator (fun _ => (1 : ℂ)) q.1 * c q.2) 2
        (μ.prod ν) := by
      have hmeas : AEStronglyMeasurable
          (fun q : X × Y => s.indicator (fun _ => (1 : ℂ)) q.1 * c q.2) (μ.prod ν) :=
        ((aestronglyMeasurable_const.indicator hs).comp_fst).mul
          (Lp.aestronglyMeasurable c).comp_snd
      refine (FieldsAux.memLp_two_iff_lintegral hmeas).2 ?_
      have e : ∀ q : X × Y, ‖s.indicator (fun _ => (1 : ℂ)) q.1 * c q.2‖ₑ ^ 2
          = s.indicator (fun _ => (1 : ℝ≥0∞)) q.1 * ‖c q.2‖ₑ ^ 2 := fun q => by
        by_cases h : q.1 ∈ s <;> simp [h]
      simp only [e]
      rw [lintegral_prod_mul (measurable_const.indicator hs).aemeasurable
        ((Lp.aestronglyMeasurable c).eNorm.pow_const 2), lintegral_indicator hs,
        setLIntegral_const, one_mul,
        ← FieldsAux.sq_eLpNorm (Lp.aestronglyMeasurable c)]
      exact ENNReal.mul_lt_top hμs (ENNReal.pow_lt_top (Lp.memLp c).eLpNorm_lt_top)
    refine ⟨hm.toLp _, ?_⟩
    change curryFun (hm.toLp _) = _
    refine Lp.ext ?_
    filter_upwards [ae_curryFun (hm.toLp _), Measure.ae_ae_of_ae_prod hm.coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs.ne) (c := c)]
      with x h1 h2 h3
    rw [Lp.simpleFunc.coe_indicatorConst, h3]
    refine Lp.ext ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      filter_upwards [h1, h2] with y a b
      rw [a, b, Set.indicator_of_mem hx, one_mul]
    · rw [Set.indicator_of_notMem hx]
      filter_upwards [h1, h2, Lp.coeFn_zero ℂ 2 ν] with y a b d
      rw [a, b, Set.indicator_of_notMem hx, zero_mul, d, Pi.zero_apply]
  | @add f g hf hg _ h1 h2 =>
    obtain ⟨F, hF⟩ := h1
    obtain ⟨G, hG⟩ := h2
    exact ⟨F + G, by rw [map_add, hF, hG]⟩
  | isClosed => exact (curryI (μ := μ) (ν := ν)).isometry.isClosedEmbedding.isClosed_range

/-- Currying as a unitary map. -/
def curryE : Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp (Lp ℂ 2 ν) 2 μ :=
  LinearIsometryEquiv.ofSurjective curryI curryI_surjective

/-- `curryE` is `curryFun`. -/
theorem curryE_apply (G : Lp ℂ 2 (μ.prod ν)) : curryE G = curryFun G := rfl

end Curry

/-! ### The splitting of the variables -/

/-- `((x, c), y) ↦ z = (x, c, y)`. -/
def splitE (n : ℕ) : (E3 × E3) × Pos n ≃ᵐ Pos (n + 2) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl E3)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => E3) 0).symm)

/-- The splitting as a `Fin.cons`. -/
theorem splitE_apply (n : ℕ) (q : (E3 × E3) × Pos n) :
    splitE n q = Fin.cons q.1.1 (Fin.cons q.1.2 q.2) := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => E3) 0).symm
    (q.1.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm (q.1.2, q.2)) = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

/-- The splitting preserves the volume. -/
theorem measurePreserving_splitE (n : ℕ) : MeasurePreserving (splitE n) volume volume := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => E3) 0).symm
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have h3 := (MeasurePreserving.id (volume : Measure E3)).prod h2
  exact h1.comp (h3.comp (volume_preserving_prodAssoc (α₁ := E3) (β₁ := E3) (γ₁ := Pos n)))

/-- Almost everywhere in `z` follows from almost everywhere in `p` and then in `y`, for two
measurable functions. -/
theorem ae_eq_of_split {n : ℕ} {f g : Pos (n + 2) → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (h : ∀ᵐ p : E3 × E3, ∀ᵐ y : Pos n, f (splitE n (p, y)) = g (splitE n (p, y))) :
    f =ᵐ[volume] g := by
  have mp := measurePreserving_splitE n
  obtain ⟨f', hf', ef⟩ := hf
  obtain ⟨g', hg', eg⟩ := hg
  have e1 := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae ef)
  have e2 := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae eg)
  have h' : ∀ᵐ p : E3 × E3, ∀ᵐ y : Pos n, f' (splitE n (p, y)) = g' (splitE n (p, y)) := by
    filter_upwards [h, e1, e2] with p a b c
    filter_upwards [a, b, c] with y u v w
    rw [← v, ← w, u]
  have h'' : ∀ᵐ q : (E3 × E3) × Pos n, f' (splitE n q) = g' (splitE n q) := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 h'
    exact measurableSet_eq_fun (hf'.measurable.comp (splitE n).measurable)
      (hg'.measurable.comp (splitE n).measurable)
  have h3 : ∀ᵐ z : Pos (n + 2), f' z = g' z := by
    have := (mp.symm (splitE n)).quasiMeasurePreserving.ae h''
    simpa using this
  filter_upwards [ef, eg, h3] with z a b c
  rw [a, b, c]

/-- A property almost everywhere in `z` holds for almost every `p` and then almost every `y`. -/
theorem ae_split {n : ℕ} {P : Pos (n + 2) → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ p : E3 × E3, ∀ᵐ y : Pos n, P (splitE n (p, y)) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_splitE n).quasiMeasurePreserving.ae h)

/-! ### `L²(ℝ^{3(n+2)}) = L²(dx dc; L²(dy))` -/

/-- The unitary map `L²(x, c, y) → L²(dx dc; L²(dy))`. -/
def curryZ (n : ℕ) : Lp ℂ 2 (volume : Measure (Pos (n + 2))) ≃ₗᵢ[ℂ]
    Lp (Lp ℂ 2 (volume : Measure (Pos n))) 2 (volume : Measure (E3 × E3)) :=
  have mp := measurePreserving_splitE n
  have mp' := mp.symm (splitE n)
  have c : Lp ℂ 2 (volume : Measure (Pos (n + 2))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ((E3 × E3) × Pos n)) :=
    LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ (splitE n) mp) (by
      intro g
      refine ⟨Lp.compMeasurePreserving (splitE n).symm mp' g, ?_⟩
      change Lp.compMeasurePreserving (splitE n) mp
        (Lp.compMeasurePreserving (splitE n).symm mp' g) = g
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (splitE n).symm mp' g) mp,
        mp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g mp')] with q a b
      rw [a, Function.comp_apply, b, Function.comp_apply, MeasurableEquiv.symm_apply_apply])
  c.trans (curryE (μ := (volume : Measure (E3 × E3))) (ν := (volume : Measure (Pos n))))

/-- Almost every value of `curryZ G` is the section of `G`. -/
theorem ae_curryZ {n : ℕ} (G : Lp ℂ 2 (volume : Measure (Pos (n + 2)))) :
    ∀ᵐ p : E3 × E3, ∀ᵐ y : Pos n,
      (curryZ n G : E3 × E3 → Lp ℂ 2 (volume : Measure (Pos n))) p y = G (splitE n (p, y)) := by
  have mp := measurePreserving_splitE n
  set H := Lp.compMeasurePreserving (splitE n) mp G with hH
  have h1 : curryZ n G = curryFun H := rfl
  rw [h1]
  filter_upwards [ae_curryFun H,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving G mp)] with p a b
  filter_upwards [a, b] with y c d
  rw [c, hH, d, Function.comp_apply]

end Results.Wall.LiftAux
