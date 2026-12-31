import Results.Wall.PolyApproxSeq.Hilbert

/-! Package A55: finite rank projections in the first variable of `L²` of a product. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal

noncomputable section

namespace Results.Wall.PolyApx

/-- `∫ ‖f‖²`. -/
def sq {Z : Type*} [MeasurableSpace Z] (κ : Measure Z) (f : Z → ℂ) : ℝ := ∫ z, ‖f z‖ ^ 2 ∂κ

section Sq

variable {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} {f g : Z → ℂ}

/-- The squared norm is not negative. -/
theorem sq_nonneg' (f : Z → ℂ) : 0 ≤ sq κ f := integral_nonneg fun _ => by positivity

/-- The square of an `L²` function is integrable. -/
theorem int_sq (hf : MemLp f 2 κ) : Integrable (fun z => ‖f z‖ ^ 2) κ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- The squared norm depends on the class only. -/
theorem sq_congr (h : f =ᵐ[κ] g) : sq κ f = sq κ g :=
  integral_congr_ae (by filter_upwards [h] with z hz; rw [hz])

/-- The squared norm of `-f`. -/
theorem sq_neg (f : Z → ℂ) : sq κ (fun z => -f z) = sq κ f := by simp [sq]

/-- `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
theorem sq_add_le (hf : MemLp f 2 κ) (hg : MemLp g 2 κ) :
    sq κ (fun z => f z + g z) ≤ 2 * sq κ f + 2 * sq κ g := by
  unfold sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int_sq hf).const_mul _) ((int_sq hg).const_mul _)]
  refine integral_mono (int_sq (hf.add hg))
    (((int_sq hf).const_mul _).add ((int_sq hg).const_mul _)) fun z => ?_
  have h := norm_add_le (f z) (g z)
  nlinarith [norm_nonneg (f z + g z), sq_nonneg (‖f z‖ - ‖g z‖)]

/-- The norm in `L²` as an integral. -/
theorem norm_sq_toLp (hf : MemLp f 2 κ) : ‖hf.toLp f‖ ^ 2 = sq κ f := by
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    L2.inner_def]
  unfold sq
  rw [← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

end Sq

section Prod

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {μ : Measure X} {ν : Measure W}
  [SFinite μ] [SFinite ν] {ι : Type*} [Fintype ι]

/-- `∫ conj e(x) F(x, w) dx`. -/
def coef (μ : Measure X) (e : Lp ℂ 2 μ) (F : X × W → ℂ) (w : W) : ℂ :=
  ∫ x, conj (e x) * F (x, w) ∂μ

/-- The projection onto the span of the `e i`, in the first variable. -/
def proj (e : ι → Lp ℂ 2 μ) (F : X × W → ℂ) (z : X × W) : ℂ :=
  ∑ i, e i z.1 * coef μ (e i) F z.2

/-- Almost every slice of an `L²` function is in `L²`. -/
theorem ae_slice_memLp {F : X × W → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ w ∂ν, MemLp (fun x => F (x, w)) 2 μ := by
  have h := int_sq hF
  filter_upwards [h.prod_left_ae, hF.aestronglyMeasurable.prod_swap.prodMk_left] with w h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

/-- A coefficient is an inner product. -/
theorem coef_eq (e : Lp ℂ 2 μ) {F : X × W → ℂ} {w : W} (h : MemLp (fun x => F (x, w)) 2 μ) :
    coef μ e F w = inner ℂ e (h.toLp _) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- Fubini for the squared norm. -/
theorem sq_prod {h : X × W → ℂ} (hh : MemLp h 2 (μ.prod ν)) :
    sq (μ.prod ν) h = ∫ w, sq μ (fun x => h (x, w)) ∂ν :=
  integral_prod_symm _ (int_sq hh)

/-- The squared norms of the slices are integrable. -/
theorem int_sq_slice {h : X × W → ℂ} (hh : MemLp h 2 (μ.prod ν)) :
    Integrable (fun w => sq μ (fun x => h (x, w))) ν :=
  (int_sq hh).integral_prod_right

/-- The coefficients are square integrable. -/
theorem memLp_coef (e : Lp ℂ 2 μ) {F : X × W → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (coef μ e F) 2 ν := by
  have hm : AEStronglyMeasurable (coef μ e F) ν := by
    have h : AEStronglyMeasurable (fun z : X × W => conj (e z.1) * F z) (μ.prod ν) :=
      ((RCLike.continuous_conj.comp_stronglyMeasurable
        (Lp.stronglyMeasurable e)).comp_measurable measurable_fst).aestronglyMeasurable.mul
        hF.aestronglyMeasurable
    exact h.prod_swap.integral_prod_right' 
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((int_sq_slice hF).const_mul (‖e‖ ^ 2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_slice_memLp hF] with w hw
  rw [Real.norm_of_nonneg (by positivity), coef_eq e hw, ← norm_sq_toLp hw, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- A product of `L²` functions of separate variables. -/
theorem memLp_tensor {f : X → ℂ} {g : W → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun z : X × W => f z.1 * g z.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : X × W => f z.1 * g z.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((int_sq hf).mul_prod (int_sq hg)).congr (Eventually.of_forall fun z => ?_)
  simp only [norm_mul, mul_pow]

/-- The projection preserves `L²`. -/
theorem memLp_proj (e : ι → Lp ℂ 2 μ) {F : X × W → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (proj e F) 2 (μ.prod ν) :=
  memLp_finsetSum _ fun i _ => memLp_tensor (Lp.memLp (e i)) (memLp_coef (e i) hF)

/-- In each slice `proj` is the orthogonal projection. -/
theorem ae_proj_slice (e : ι → Lp ℂ 2 μ) {F : X × W → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ w ∂ν, ∃ h : MemLp (fun x => F (x, w)) 2 μ,
      sq μ (fun x => F (x, w) - proj e F (x, w))
          = ‖h.toLp _ - ∑ i, (inner ℂ (e i) (h.toLp _) : ℂ) • e i‖ ^ 2 ∧
        sq μ (fun x => proj e F (x, w))
          = ‖∑ i, (inner ℂ (e i) (h.toLp _) : ℂ) • e i‖ ^ 2 := by
  filter_upwards [ae_slice_memLp hF] with w hw
  refine ⟨hw, ?_⟩
  set v := hw.toLp _ with hv
  have h2 : (fun x => proj e F (x, w))
      =ᵐ[μ] ((∑ i, (inner ℂ (e i) v : ℂ) • e i : Lp ℂ 2 μ) : X → ℂ) := by
    have h3 : ∀ᵐ x ∂μ, ∀ i, ((inner ℂ (e i) v : ℂ) • e i : Lp ℂ 2 μ) x
        = (inner ℂ (e i) v : ℂ) * e i x := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [Lp.coeFn_smul (inner ℂ (e i) v : ℂ) (e i)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => (inner ℂ (e i) v : ℂ) • e i, h3]
      with x h4 h5
    rw [h4, Finset.sum_apply]
    unfold proj
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h5, coef_eq (e i) hw, mul_comm]
  have key : ∀ (u : Lp ℂ 2 μ) (g : X → ℂ), g =ᵐ[μ] u → sq μ g = ‖u‖ ^ 2 := by
    intro u g hg
    rw [sq_congr hg, ← norm_sq_toLp (Lp.memLp u), Lp.toLp_coeFn]
  refine ⟨key _ _ ?_, key _ _ h2⟩
  filter_upwards [h2, hw.coeFn_toLp, Lp.coeFn_sub v (∑ i, (inner ℂ (e i) v : ℂ) • e i)]
    with x h3 h4 h5
  rw [h5, Pi.sub_apply, h3, h4]

attribute [local irreducible] proj coef sq

/-- The projection is a contraction. -/
theorem sq_proj_le {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) {F : X × W → ℂ}
    (hF : MemLp F 2 (μ.prod ν)) : sq (μ.prod ν) (proj e F) ≤ sq (μ.prod ν) F := by
  rw [sq_prod (memLp_proj e hF), sq_prod hF]
  refine integral_mono_ae (int_sq_slice (memLp_proj e hF)) (int_sq_slice hF) ?_
  filter_upwards [ae_proj_slice e hF] with w ⟨h, _, h2⟩
  show sq μ (fun x => proj e F (x, w)) ≤ sq μ (fun x => F (x, w))
  rw [h2, ← norm_sq_toLp h, norm_sq_sum he]
  exact he.sum_inner_products_le _

/-- The complementary projection is a contraction. -/
theorem sq_sub_proj_le {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) {F : X × W → ℂ}
    (hF : MemLp F 2 (μ.prod ν)) :
    sq (μ.prod ν) (fun z => F z - proj e F z) ≤ sq (μ.prod ν) F := by
  have hd : MemLp (fun z => F z - proj e F z) 2 (μ.prod ν) := hF.sub (memLp_proj e hF)
  rw [sq_prod hd, sq_prod hF]
  refine integral_mono_ae (int_sq_slice hd) (int_sq_slice hF) ?_
  filter_upwards [ae_proj_slice e hF] with w ⟨h, h1, _⟩
  show sq μ (fun x => F (x, w) - proj e F (x, w)) ≤ sq μ (fun x => F (x, w))
  rw [h1, ← norm_sq_toLp h]
  have : (Submodule.span ℂ (Set.range e)).HasOrthogonalProjection :=
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
    inferInstance
  have h3 := (Submodule.span ℂ (Set.range e))ᗮ.norm_starProjection_apply_le (h.toLp _)
  rw [Submodule.starProjection_orthogonal_val, starProjection_span he] at h3
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- The projection depends on the class only. -/
theorem proj_congr (e : ι → Lp ℂ 2 μ) {F G : X × W → ℂ} (h : F =ᵐ[μ.prod ν] G) :
    proj e F =ᵐ[μ.prod ν] proj e G := by
  have h1 : ∀ᵐ w ∂ν, ∀ᵐ x ∂μ, F (x, w) = G (x, w) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have h2 : ∀ᵐ w ∂ν, ∀ i, coef μ (e i) F w = coef μ (e i) G w := by
    filter_upwards [h1] with w hw i
    unfold coef
    exact integral_congr_ae (by filter_upwards [hw] with x hx; rw [hx])
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h2] with z hz
  unfold proj
  exact Finset.sum_congr rfl fun i _ => by rw [hz i]

/-- The projection of `-F`. -/
theorem proj_neg (e : ι → Lp ℂ 2 μ) (F : X × W → ℂ) (z : X × W) :
    proj e (fun z => -F z) z = -proj e F z := by
  simp [proj, coef, mul_neg, integral_neg, Finset.sum_neg_distrib]

/-- The projection is linear. -/
theorem proj_sub (e : ι → Lp ℂ 2 μ) {F G : X × W → ℂ} (hF : MemLp F 2 (μ.prod ν))
    (hG : MemLp G 2 (μ.prod ν)) :
    proj e (fun z => F z - G z) =ᵐ[μ.prod ν] fun z => proj e F z - proj e G z := by
  have h : ∀ᵐ w ∂ν, ∀ i,
      coef μ (e i) (fun z => F z - G z) w = coef μ (e i) F w - coef μ (e i) G w := by
    filter_upwards [ae_slice_memLp hF, ae_slice_memLp hG] with w h1 h2 i
    rw [coef_eq (e i) h1, coef_eq (e i) h2, ← inner_sub_right, ← MemLp.toLp_sub h1 h2]
    exact coef_eq (e i) (h1.sub h2)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
  unfold proj
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hz i, mul_sub]

/-- The Hilbert space inequality `fam_bound`, integrated over the second variable. -/
theorem sq_sub_proj_fam {κ J : Type*} [Fintype κ] [Fintype J] {e : ι → Lp ℂ 2 μ}
    {χ : κ → Lp ℂ 2 μ} {f : J → Lp ℂ 2 μ}
    (h : ∀ v : Lp ℂ 2 μ, ‖v - ∑ i, (inner ℂ (e i) v : ℂ) • e i‖ ^ 2
      ≤ 2 * ∑ j, ‖(inner ℂ (f j) v : ℂ)‖ ^ 2
        + 8 * ‖v - ∑ k, (inner ℂ (χ k) v : ℂ) • χ k‖ ^ 2)
    {G : X × W → ℂ} (hG : MemLp G 2 (μ.prod ν)) :
    sq (μ.prod ν) (fun z => G z - proj e G z)
      ≤ 2 * ∑ j, sq ν (coef μ (f j) G) + 8 * sq (μ.prod ν) (fun z => G z - proj χ G z) := by
  have h1 : MemLp (fun z => G z - proj e G z) 2 (μ.prod ν) := hG.sub (memLp_proj e hG)
  have h2 : MemLp (fun z => G z - proj χ G z) 2 (μ.prod ν) := hG.sub (memLp_proj χ hG)
  have i1 : ∀ j, Integrable (fun w => ‖coef μ (f j) G w‖ ^ 2) ν := fun j =>
    int_sq (memLp_coef (f j) hG)
  have i2 : Integrable (fun w => ∑ j, ‖coef μ (f j) G w‖ ^ 2) ν :=
    integrable_finsetSum _ fun j _ => i1 j
  have e1 : ∑ j, sq ν (coef μ (f j) G) = ∫ w, ∑ j, ‖coef μ (f j) G w‖ ^ 2 ∂ν := by
    unfold sq
    exact (integral_finsetSum _ fun j _ => i1 j).symm
  rw [sq_prod h1, sq_prod h2, e1, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i2.const_mul _) ((int_sq_slice h2).const_mul _)]
  refine integral_mono_ae (int_sq_slice h1)
    ((i2.const_mul _).add ((int_sq_slice h2).const_mul _)) ?_
  filter_upwards [ae_proj_slice e hG, ae_proj_slice χ hG] with w ⟨hw, a1, _⟩ ⟨_, a2, _⟩
  show sq μ (fun x => G (x, w) - proj e G (x, w))
    ≤ 2 * ∑ j, ‖coef μ (f j) G w‖ ^ 2 + 8 * sq μ (fun x => G (x, w) - proj χ G (x, w))
  have a3 : ∀ j, coef μ (f j) G w = inner ℂ (f j) (hw.toLp _) := fun j => coef_eq (f j) hw
  rw [a1, a2]
  simp only [a3]
  exact h _

end Prod

end Results.Wall.PolyApx
