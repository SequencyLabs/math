import Results.Exchange.Defs
import Results.Exchange.Imports

/-! Package B17, "Lower": the calculus of "Lipschitz near a point", and linearity of `Hcl`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Low

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- `f` is Lipschitz on a neighbourhood of `x`. -/
def LipAt (f : X → Y) (x : X) : Prop := ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t

/-- A `C¹` function is Lipschitz near the point. -/
theorem LipAt.of_contDiffAt {f : X → Y} {x : X} (h : ContDiffAt ℝ 1 f x) : LipAt f x :=
  h.exists_lipschitzOnWith

/-- A Lipschitz function is Lipschitz near every point. -/
theorem LipAt.of_lipschitz {f : X → Y} {K : NNReal} (h : LipschitzWith K f) (x : X) : LipAt f x :=
  ⟨K, Set.univ, univ_mem, h.lipschitzOnWith⟩

/-- Continuity. -/
theorem LipAt.continuousAt {f : X → Y} {x : X} (h : LipAt f x) : ContinuousAt f x := by
  obtain ⟨K, t, ht, hf⟩ := h
  exact hf.continuousOn.continuousAt ht

/-- Composition. -/
theorem LipAt.comp {g : Y → Z} {f : X → Y} {x : X} (hg : LipAt g (f x)) (hf : LipAt f x) :
    LipAt (fun y => g (f y)) x := by
  have hc := hf.continuousAt
  obtain ⟨K, t, ht, hg⟩ := hg
  obtain ⟨L, s, hs, hf⟩ := hf
  refine ⟨K * L, s ∩ f ⁻¹' t, inter_mem hs (hc.preimage_mem_nhds ht), ?_⟩
  exact hg.comp (hf.mono Set.inter_subset_left) fun y hy => hy.2

/-- Composition with a `C¹` function. -/
theorem LipAt.comp₁ {g : Y → Z} {f : X → Y} {x : X} (hg : ContDiffAt ℝ 1 g (f x))
    (hf : LipAt f x) : LipAt (fun y => g (f y)) x :=
  (LipAt.of_contDiffAt hg).comp hf

/-- Pairs. -/
theorem LipAt.prodMk {f : X → Y} {g : X → Z} {x : X} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y => (f y, g y)) x := by
  obtain ⟨K, t, ht, hf⟩ := hf
  obtain ⟨L, s, hs, hg⟩ := hg
  exact ⟨max K L, t ∩ s, inter_mem ht hs,
    (hf.mono Set.inter_subset_left).prodMk (hg.mono Set.inter_subset_right)⟩

/-- A `C¹` function of two Lipschitz functions. -/
theorem LipAt.comp₂ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Y × Z → W} {f : X → Y} {g : X → Z} {x : X} (hF : ContDiffAt ℝ 1 F (f x, g x))
    (hf : LipAt f x) (hg : LipAt g x) : LipAt (fun y => F (f y, g y)) x :=
  LipAt.comp₁ (g := F) hF (hf.prodMk hg)

/-- Sums. -/
theorem LipAt.add {f g : X → Y} {x : X} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y => f y + g y) x :=
  LipAt.comp₂ (F := fun p : Y × Y => p.1 + p.2) (contDiffAt_fst.add contDiffAt_snd) hf hg

/-- Differences. -/
theorem LipAt.sub {f g : X → Y} {x : X} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y => f y - g y) x :=
  LipAt.comp₂ (F := fun p : Y × Y => p.1 - p.2) (contDiffAt_fst.sub contDiffAt_snd) hf hg

/-- Products. -/
theorem LipAt.mul {f g : X → ℝ} {x : X} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y => f y * g y) x :=
  LipAt.comp₂ (F := fun p : ℝ × ℝ => p.1 * p.2) (contDiffAt_fst.mul contDiffAt_snd) hf hg

/-- Scalar multiples. -/
theorem LipAt.smul {f : X → ℝ} {g : X → Y} {x : X} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y => f y • g y) x :=
  LipAt.comp₂ (F := fun p : ℝ × Y => p.1 • p.2) (contDiffAt_fst.smul contDiffAt_snd) hf hg

/-- Constants. -/
theorem LipAt.const (c : Y) (x : X) : LipAt (fun _ : X => c) x :=
  LipAt.of_lipschitz (LipschitzWith.const c) x

/-- Negation. -/
theorem LipAt.neg {f : X → Y} {x : X} (hf : LipAt f x) : LipAt (fun y => -f y) x :=
  LipAt.comp₁ (g := fun v : Y => -v) contDiff_neg.contDiffAt hf

/-- The norm. -/
theorem LipAt.norm {f : X → Y} {x : X} (hf : LipAt f x) : LipAt (fun y => ‖f y‖) x :=
  (LipAt.of_lipschitz lipschitzWith_one_norm _).comp hf

/-- The exponential. -/
theorem LipAt.exp {f : X → ℝ} {x : X} (hf : LipAt f x) : LipAt (fun y => Real.exp (f y)) x :=
  LipAt.comp₁ (g := Real.exp) Real.contDiff_exp.contDiffAt hf

/-- Finite sums. -/
theorem LipAt.sum {ι : Type*} (s : Finset ι) {f : ι → X → Y} {x : X}
    (h : ∀ i ∈ s, LipAt (f i) x) : LipAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LipAt.const (0 : Y) x
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Finite products. -/
theorem LipAt.prod {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} {x : X}
    (h : ∀ i ∈ s, LipAt (f i) x) : LipAt (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LipAt.const (1 : ℝ) x
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Lipschitz near every point of `W` gives locally Lipschitz on `W`. -/
theorem locallyLipschitzOn_of_lipAt {f : X → Y} {W : Set X} (h : ∀ x ∈ W, LipAt f x) :
    LocallyLipschitzOn W f := by
  intro x hx
  obtain ⟨K, t, ht, hf⟩ := h x hx
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hf⟩

/-- A locally Lipschitz function is Lipschitz near every point. -/
theorem lipAt_of_locallyLipschitz {f : X → Y} (h : LocallyLipschitzOn Set.univ f) (x : X) :
    LipAt f x := by
  obtain ⟨K, t, ht, hf⟩ := h (Set.mem_univ x)
  rw [nhdsWithin_univ] at ht
  exact ⟨K, t, ht, hf⟩

/-- A primitive of a function that is continuous on an open interval is `C¹` there. -/
theorem contDiffAt_primitive {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (hf : ContinuousOn f s) {c t : ℝ} (h0 : c ∈ s) (ht : t ∈ s) :
    ContDiffAt ℝ 1 (fun t => ∫ u in c..t, f u) t := by
  have key : ∀ u ∈ s, HasDerivAt (fun t => ∫ u in c..t, f u) (f u) u := by
    intro u hu
    have hsub : Set.uIcc c u ⊆ s := by
      rw [← segment_eq_uIcc]; exact hc.segment_subset h0 hu
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf.mono hsub).intervalIntegrable) (hf.stronglyMeasurableAtFilter hs u hu)
      (hf.continuousAt (hs.mem_nhds hu))
  have h1 : ContDiffOn ℝ 1 (fun t => ∫ u in c..t, f u) s := by
    have : ContDiffOn ℝ (0 + 1) (fun t => ∫ u in c..t, f u) s := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨fun u hu => (key u hu).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hf.congr fun u hu => (key u hu).deriv
    simpa using this
  exact h1.contDiffAt (hs.mem_nhds ht)

/-! ### Linearity of `Hcl` -/

variable {n : ℕ}

/-- `Hcl V` is additive on `C²` functions. -/
theorem Hcl_add (V : Pos n → ℝ) {f g : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Hcl V (fun y => f y + g y) x = Hcl V f x + Hcl V g x := by
  have h : lapR (fun y => f y + g y) x = lapR f x + lapR g x := by
    unfold lapR
    have := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := 2) (f := f) (g := g) (x := x) hf hg
    change (∑ j, ∑ a, iteratedFDeriv ℝ 2 (f + g) x _) = _
    rw [this]
    simp only [ContinuousMultilinearMap.add_apply, Finset.sum_add_distrib]
  unfold Hcl
  rw [h]; ring

/-- `Hcl V` commutes with constants. -/
theorem Hcl_const_mul (V : Pos n → ℝ) (c : ℝ) {f : Pos n → ℝ} {x : Pos n}
    (hf : ContDiffAt ℝ 2 f x) : Hcl V (fun y => c * f y) x = c * Hcl V f x := by
  have h : lapR (fun y => c * f y) x = c * lapR f x := by
    unfold lapR
    have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := 2) (a := c) (f := f) (x := x) hf
    change (∑ j, ∑ a, iteratedFDeriv ℝ 2 (c • f) x _) = _
    rw [this]
    simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  unfold Hcl
  rw [h]; ring

/-- `Hcl V` of a difference. -/
theorem Hcl_sub (V : Pos n → ℝ) {f g : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Hcl V (fun y => f y - g y) x = Hcl V f x - Hcl V g x := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := by funext y; ring
  rw [e, Hcl_add V hf (contDiffAt_const.mul hg), Hcl_const_mul V (-1) hg]
  ring

/-- `Hcl V` of a finite sum. -/
theorem Hcl_sum (V : Pos n → ℝ) {ι : Type*} (s : Finset ι) {f : ι → Pos n → ℝ} {x : Pos n}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Hcl V (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, Hcl V (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := Hcl_const_mul V 0 (f := fun _ : Pos n => (0 : ℝ)) (x := x) contDiffAt_const
    simpa using this
  | insert i s hi ih =>
    have h1 : ContDiffAt ℝ 2 (f i) x := hf i (Finset.mem_insert_self _ _)
    have h2 : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [Hcl_add V h1 (ContDiffAt.sum h2), ih h2]

end Results.Exchange.Low
