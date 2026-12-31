import Results.Wall.Fields.Car

/-! Package A1: the isometry between the sector `n` over `X = ℝ³ × {±1/2}` and `L²_a`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal
open D69N (E3 Pos Spin AntisymL2 L2Spin measurePreserving_comp_perm)

noncomputable section

namespace Results.Wall.FieldsAux

/-- One electron: position and spin. -/
abbrev X1 : Type := E3 × Fin 2

/-- Lebesgue measure times counting measure. -/
abbrev mu1 : Measure X1 := (volume : Measure E3).prod Measure.count

variable {n : ℕ}

/-- The configuration with positions `x` and spins `s`. -/
def emb (s : Spin n) (x : Pos n) : Fin n → X1 := fun j => (x j, s j)

/-- `emb s` is a measurable embedding. -/
theorem measurableEmbedding_emb (s : Spin n) : MeasurableEmbedding (emb s) := by
  have hm : Measurable (emb s) :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply j).prodMk measurable_const
  have hp : Measurable fun z : Fin n → X1 => fun j => (z j).1 :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply j).fst
  refine ⟨fun x y h => funext fun j => congrArg Prod.fst (congrFun h j), hm, fun {A} hA => ?_⟩
  have e : emb s '' A = (fun z : Fin n → X1 => fun j => (z j).1) ⁻¹' A
      ∩ ⋂ j, (fun z : Fin n → X1 => (z j).2) ⁻¹' {s j} := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, fun _ => rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, funext fun j => Prod.ext rfl (h2 j).symm⟩
  rw [e]
  exact (hp hA).inter (MeasurableSet.iInter fun j =>
    (measurable_pi_apply j).snd (measurableSet_singleton _))

/-- The measure of a set of positions and spins. -/
theorem mu1_apply {A : Set X1} (hA : MeasurableSet A) :
    mu1 A = ∑ t : Fin 2, volume ((fun y : E3 => (y, t)) ⁻¹' A) := by
  rw [Measure.prod_apply_symm hA, lintegral_count, tsum_fintype]

/-- The product measure on `n` electrons is the sum over the spins of Lebesgue measures. -/
theorem pw_mu1 (n : ℕ) :
    pw mu1 n = ∑ s : Spin n, Measure.map (emb s) volume := by
  refine Measure.pi_eq fun A hA => ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [mu1_apply (hA _)]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(measurableEmbedding_emb s).map_apply]
  have e : emb s ⁻¹' Set.univ.pi A
      = Set.univ.pi fun i => (fun y : E3 => (y, s i)) ⁻¹' A i := by
    ext x
    simp [emb, Set.mem_pi]
  rw [e, volume_pi, Measure.pi_pi]

/-- Each spin configuration carries a part of the product measure. -/
theorem map_emb_le (s : Spin n) : Measure.map (emb s) volume ≤ pw mu1 n := by
  rw [pw_mu1]
  exact Finset.single_le_sum (f := fun s => Measure.map (emb s) (volume : Measure (Pos n)))
    (fun _ _ => bot_le) (Finset.mem_univ s)

/-- `emb s` preserves null sets. -/
theorem qmp_emb (s : Spin n) : QuasiMeasurePreserving (emb s) volume (pw mu1 n) :=
  ⟨(measurableEmbedding_emb s).measurable.aemeasurable, (map_emb_le s).absolutelyContinuous⟩

/-- A property holding for all spins a.e. holds a.e. for the product measure. -/
theorem ae_pw {p : (Fin n → X1) → Prop} (h : ∀ s : Spin n, ∀ᵐ x, p (emb s x)) :
    ∀ᵐ z ∂pw mu1 n, p z := by
  have h' : ∀ᵐ z ∂Measure.sum (fun s : Spin n => Measure.map (emb s) volume), p z :=
    Measure.ae_sum_iff.2 fun s => (measurableEmbedding_emb s).ae_map_iff.2 (h s)
  rwa [Measure.sum_fintype, ← pw_mu1] at h'

/-- The component with spins `s` is square integrable. -/
theorem memLp_emb {F : (Fin n → X1) → ℂ} (hF : MemLp F 2 (pw mu1 n)) (s : Spin n) :
    MemLp (fun x => F (emb s x)) 2 volume :=
  (hF.mono_measure (map_emb_le s)).comp_measurePreserving
    ⟨(measurableEmbedding_emb s).measurable, rfl⟩

/-- The integral over configurations is the sum over the spins. -/
theorem integral_pw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin n → X1) → E} (hF : Integrable F (pw mu1 n)) :
    ∫ z, F z ∂pw mu1 n = ∑ s : Spin n, ∫ x, F (emb s x) := by
  have h : ∀ s : Spin n, Integrable F (Measure.map (emb s) volume) := fun s =>
    hF.mono_measure (map_emb_le s)
  rw [pw_mu1, integral_finsetSum_measure fun s _ => h s]
  exact Finset.sum_congr rfl fun s _ => (measurableEmbedding_emb s).integral_map F

/-- A function of positions and spins as a function of the configuration. -/
def glue (h : Spin n → Pos n → ℂ) (z : Fin n → X1) : ℂ := h (fun j => (z j).2) (fun j => (z j).1)

/-- `glue h` at `emb s x` is `h s x`. -/
theorem glue_emb (h : Spin n → Pos n → ℂ) (s : Spin n) (x : Pos n) : glue h (emb s x) = h s x :=
  rfl

/-- `glue h` is measurable. -/
theorem stronglyMeasurable_glue {h : Spin n → Pos n → ℂ} (hh : ∀ s, Measurable (h s)) :
    StronglyMeasurable (glue h) := by
  have h1 : Measurable (Function.uncurry h) := measurable_from_prod_countable_right hh
  have h2 : Measurable fun z : Fin n → X1 => ((fun j => (z j).2 : Spin n), (fun j => (z j).1)) :=
    (measurable_pi_iff.2 fun j => (measurable_pi_apply j).snd).prodMk
      (measurable_pi_iff.2 fun j => (measurable_pi_apply j).fst)
  exact (h1.comp h2).stronglyMeasurable

/-- `glue h` is square integrable. -/
theorem memLp_glue {h : Spin n → Pos n → ℂ} (hh : ∀ s, Measurable (h s))
    (hL : ∀ s, MemLp (h s) 2 volume) : MemLp (glue h) 2 (pw mu1 n) := by
  have hm : StronglyMeasurable (glue h) := stronglyMeasurable_glue hh
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, pw_mu1]
  refine integrable_finsetSum_measure.2 fun s _ => ?_
  rw [(measurableEmbedding_emb s).integrable_map_iff]
  exact (memLp_two_iff_integrable_sq_norm (hL s).aestronglyMeasurable).1 (hL s)

/-- Permuting spins and positions together. -/
theorem emb_comp_perm (π : Equiv.Perm (Fin n)) (s : Spin n) (x : Pos n) :
    emb (s ∘ π) (x ∘ π) = emb s x ∘ π := rfl

/-- The components of a sector vector are square integrable. -/
theorem memLp_coe (ψ : Ferm mu1 n) (s : Spin n) :
    MemLp (fun x => (ψ : Lp ℂ 2 (pw mu1 n)) (emb s x)) 2 volume :=
  memLp_emb (Lp.memLp _) s

/-- The components of a vector of the sector. -/
def toL2S (ψ : Ferm mu1 n) : L2Spin n := WithLp.toLp 2 fun s => (memLp_coe ψ s).toLp _

/-- The components of `toL2S` as functions. -/
theorem toL2S_ae (ψ : Ferm mu1 n) (s : Spin n) :
    (toL2S ψ s : Pos n → ℂ) =ᵐ[volume] fun x => (ψ : Lp ℂ 2 (pw mu1 n)) (emb s x) :=
  (memLp_coe ψ s).coeFn_toLp

/-- `toL2S` is antisymmetric. -/
theorem toL2S_mem (ψ : Ferm mu1 n) : toL2S ψ ∈ AntisymL2 n := fun π s => by
  filter_upwards [toL2S_ae ψ s,
    (measurePreserving_comp_perm π).quasiMeasurePreserving.ae (toL2S_ae ψ (s ∘ π)),
    (qmp_emb s).ae (ψ.2 π)] with x h1 h2 h3
  rw [h1, h2, emb_comp_perm, h3]
  rfl

/-- The function of an element of `L²_a` is square integrable. -/
theorem memLp_ofSec (a : ↥(AntisymL2 n)) :
    MemLp (glue fun s => ((a : L2Spin n) s : Pos n → ℂ)) 2 (pw mu1 n) :=
  memLp_glue (fun _ => (Lp.stronglyMeasurable _).measurable) fun _ => Lp.memLp _

/-- A vector of `L²_a` as a vector of the sector. -/
def ofSec (a : ↥(AntisymL2 n)) : Ferm mu1 n :=
  ⟨(memLp_ofSec a).toLp _, fun π => by
    have h := (memLp_ofSec a).coeFn_toLp
    filter_upwards [h, (mp_perm mu1 π).quasiMeasurePreserving.ae h,
      ae_pw (p := fun z => glue (fun s => ((a : L2Spin n) s : Pos n → ℂ)) (z ∘ π)
          = sg π * glue (fun s => ((a : L2Spin n) s : Pos n → ℂ)) z) fun s => by
        filter_upwards [a.2 π s] with x hx
        rw [← emb_comp_perm, glue_emb, glue_emb]
        exact hx] with z h1 h2 h3
    rw [h1, h2, h3]⟩

/-- `ofSec` as a function. -/
theorem ofSec_ae (a : ↥(AntisymL2 n)) :
    ((ofSec a : Lp ℂ 2 (pw mu1 n)) : (Fin n → X1) → ℂ)
      =ᵐ[pw mu1 n] glue fun s => ((a : L2Spin n) s : Pos n → ℂ) :=
  (memLp_ofSec a).coeFn_toLp

/-- The square of an `L²` norm as an integral. -/
theorem norm_sq_eq_integral {Z E : Type*} [MeasurableSpace Z] {κ : Measure Z}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 κ) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂κ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun z => inner_self_eq_norm_sq (𝕜 := ℂ) (f z))

/-- `toL2S` preserves the norm. -/
theorem norm_toL2S (ψ : Ferm mu1 n) : ‖toL2S ψ‖ = ‖ψ‖ := by
  have hF : Integrable (fun z => ‖(ψ : Lp ℂ 2 (pw mu1 n)) z‖ ^ 2) (pw mu1 n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  have e : ‖toL2S ψ‖ ^ 2 = ‖(ψ : Lp ℂ 2 (pw mu1 n))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_eq_integral, integral_pw hF]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (by filter_upwards [toL2S_ae ψ s] with x hx; rw [hx])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

/-- `toL2S` is additive. -/
theorem toL2S_add (ψ φ : Ferm mu1 n) : toL2S (ψ + φ) = toL2S ψ + toL2S φ := by
  refine PiLp.ext fun s => Lp.ext ?_
  rw [PiLp.add_apply]
  filter_upwards [toL2S_ae (ψ + φ) s, toL2S_ae ψ s, toL2S_ae φ s,
    Lp.coeFn_add (toL2S ψ s) (toL2S φ s),
    (qmp_emb s).ae (Lp.coeFn_add (ψ : Lp ℂ 2 (pw mu1 n)) φ)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, Submodule.coe_add, h5, Pi.add_apply]

/-- `toL2S` is homogeneous. -/
theorem toL2S_smul (c : ℂ) (ψ : Ferm mu1 n) : toL2S (c • ψ) = c • toL2S ψ := by
  refine PiLp.ext fun s => Lp.ext ?_
  rw [PiLp.smul_apply]
  filter_upwards [toL2S_ae (c • ψ) s, toL2S_ae ψ s, Lp.coeFn_smul c (toL2S ψ s),
    (qmp_emb s).ae (Lp.coeFn_smul c (ψ : Lp ℂ 2 (pw mu1 n)))] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, Submodule.coe_smul, h4, Pi.smul_apply]

/-- `toL2S` is a left inverse of `ofSec`. -/
theorem toL2S_ofSec (a : ↥(AntisymL2 n)) : toL2S (ofSec a) = (a : L2Spin n) := by
  refine PiLp.ext fun s => Lp.ext ?_
  filter_upwards [toL2S_ae (ofSec a) s, (qmp_emb s).ae (ofSec_ae a)] with x h1 h2
  rw [h1, h2, glue_emb]

/-- The isometry from the sector over `ℝ³ × {±1/2}` to `L²_a`. -/
def isoU (n : ℕ) : Ferm mu1 n ≃ₗᵢ[ℂ] Sec n :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun ψ => (⟨toL2S ψ, toL2S_mem ψ⟩ : Sec n)
      map_add' := fun ψ φ => Subtype.ext (toL2S_add ψ φ)
      map_smul' := fun c ψ => Subtype.ext (toL2S_smul c ψ)
      norm_map' := fun ψ => norm_toL2S ψ }
    fun a => ⟨ofSec a, Subtype.ext (toL2S_ofSec a)⟩

/-- `isoU` is `toL2S`. -/
theorem isoU_coe (ψ : Ferm mu1 n) : (isoU n ψ : L2Spin n) = toL2S ψ := rfl

/-- The components of `isoU ψ` as functions. -/
theorem isoU_ae (ψ : Ferm mu1 n) (s : Spin n) :
    ((isoU n ψ : L2Spin n) s : Pos n → ℂ)
      =ᵐ[volume] fun x => (ψ : Lp ℂ 2 (pw mu1 n)) (emb s x) :=
  toL2S_ae ψ s

end Results.Wall.FieldsAux
