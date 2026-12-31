import Results.Wall.PolyApproxSeq.Proj

/-! Package A55: the estimate of Lemma 12.2 for functions of `(x₁, x₂, y)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal

noncomputable section

namespace Results.Wall.PolyApx

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν] {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]

/-- `(x₁, x₂, y) ↦ (x₂, x₁, y)`. -/
def swpE : X × X × Y ≃ᵐ X × X × Y where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  measurable_invFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)

/-- The exchange preserves the product measure. -/
theorem mp_swp :
    MeasurePreserving (swpE (X := X) (Y := Y)) (μ.prod (μ.prod ν)) (μ.prod (μ.prod ν)) := by
  have h1 := measurePreserving_prodAssoc μ μ ν
  have h2 : MeasurePreserving (Prod.map Prod.swap (id : Y → Y)) ((μ.prod μ).prod ν)
      ((μ.prod μ).prod ν) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id ν)
  exact h1.comp (h2.comp h1.symm)

/-- The exchange preserves the `L²` norm. -/
theorem sq_swp (f : X × X × Y → ℂ) :
    sq (μ.prod (μ.prod ν)) (fun z => f (swpE z)) = sq (μ.prod (μ.prod ν)) f := by
  unfold sq
  exact mp_swp.integral_comp' (fun z => ‖f z‖ ^ 2)

/-- The exchange preserves `L²`. -/
theorem memLp_swp {f : X × X × Y → ℂ} (hf : MemLp f 2 (μ.prod (μ.prod ν))) :
    MemLp (fun z => f (swpE z)) 2 (μ.prod (μ.prod ν)) :=
  hf.comp_measurePreserving mp_swp

/-- The projection in the second variable. -/
def two2 (e : ι → Lp ℂ 2 μ) (F : X × X × Y → ℂ) (z : X × X × Y) : ℂ :=
  proj e (fun w => F (swpE w)) (swpE z)

/-- `∫∫ conj e(x₁) conj e'(x₂) F(x₁, x₂, y)`. -/
def dcoef (μ : Measure X) (e e' : Lp ℂ 2 μ) (F : X × X × Y → ℂ) (y : Y) : ℂ :=
  coef μ e (coef μ e' (fun w => F (swpE w))) y

/-- `two2` written out. -/
theorem two2_apply (e : ι → Lp ℂ 2 μ) (F : X × X × Y → ℂ) (x₁ x₂ : X) (y : Y) :
    two2 e F (x₁, x₂, y) = ∑ i, e i x₂ * coef μ (e i) (fun w => F (swpE w)) (x₁, y) := rfl

/-- `two2` preserves `L²`. -/
theorem memLp_two2 (e : ι → Lp ℂ 2 μ) {F : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) : MemLp (two2 e F) 2 (μ.prod (μ.prod ν)) :=
  memLp_swp (memLp_proj e (memLp_swp hF))

/-- The double coefficients are square integrable. -/
theorem memLp_dcoef (e e' : Lp ℂ 2 μ) {F : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) : MemLp (dcoef μ e e' F) 2 ν :=
  memLp_coef e (memLp_coef e' (memLp_swp hF))

/-- A coefficient in the first variable of a projection in the second. -/
theorem coef_two2 (f : Lp ℂ 2 μ) (χ : κ → Lp ℂ 2 μ) {F : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) :
    coef μ f (two2 χ F) =ᵐ[μ.prod ν] fun p => ∑ k, χ k p.1 * dcoef μ f (χ k) F p.2 := by
  have h : ∀ᵐ y ∂ν, ∀ k, MemLp (fun x₁ => coef μ (χ k) (fun w => F (swpE w)) (x₁, y)) 2 μ :=
    ae_all_iff.2 fun k => ae_slice_memLp (memLp_coef (χ k) (memLp_swp hF))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
  have i1 : ∀ k, Integrable (fun x₁ => conj (f x₁)
      * coef μ (χ k) (fun w => F (swpE w)) (x₁, p.2)) μ := fun k =>
    (Lp.memLp f).star.integrable_mul (hp k)
  have e1 : ∀ x₁, conj (f x₁) * two2 χ F (x₁, p)
      = ∑ k, χ k p.1 * (conj (f x₁) * coef μ (χ k) (fun w => F (swpE w)) (x₁, p.2)) := fun x₁ => by
    rw [show (x₁, p) = (x₁, p.1, p.2) from rfl, two2_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∫ x₁, conj (f x₁) * two2 χ F (x₁, p) ∂μ = _
  simp only [e1]
  rw [integral_finsetSum _ fun k _ => (i1 k).const_mul _]
  simp only [integral_const_mul]
  rfl

/-- Both projections, first variable outside. -/
theorem proj_two2 (e : ι → Lp ℂ 2 μ) (χ : κ → Lp ℂ 2 μ) {F : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) :
    proj e (two2 χ F) =ᵐ[μ.prod (μ.prod ν)] fun z =>
      ∑ i, ∑ k, e i z.1 * χ k z.2.1 * dcoef μ (e i) (χ k) F z.2.2 := by
  have h := ae_all_iff.2 fun i => coef_two2 (ν := ν) (e i) χ hF
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
  unfold proj
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Almost every slice in `(x₁, x₂)` is square integrable. -/
theorem ae_slice_pair {F : X × X × Y → ℂ} (hF : MemLp F 2 (μ.prod (μ.prod ν))) :
    ∀ᵐ y ∂ν, MemLp (fun p : X × X => F (p.1, p.2, y)) 2 (μ.prod μ) := by
  have h : MemLp (fun q : (X × X) × Y => F (MeasurableEquiv.prodAssoc q)) 2
      ((μ.prod μ).prod ν) :=
    hF.comp_measurePreserving (measurePreserving_prodAssoc μ μ ν)
  exact ae_slice_memLp h

/-- Fubini for a double coefficient. -/
theorem integral_integral_conj (e e' : Lp ℂ 2 μ) {G : X × X → ℂ} (hG : MemLp G 2 (μ.prod μ)) :
    ∫ x₂, conj (e' x₂) * (∫ x₁, conj (e x₁) * G (x₁, x₂) ∂μ) ∂μ
      = ∫ x₁, conj (e x₁) * (∫ x₂, conj (e' x₂) * G (x₁, x₂) ∂μ) ∂μ := by
  have t : MemLp (fun p : X × X => conj (e p.1) * conj (e' p.2)) 2 (μ.prod μ) :=
    memLp_tensor (f := fun x => conj (e x)) (g := fun x => conj (e' x))
      (Lp.memLp e).star (Lp.memLp e').star
  have i : Integrable (Function.uncurry fun x₁ x₂ =>
      conj (e x₁) * conj (e' x₂) * G (x₁, x₂)) (μ.prod μ) := by
    exact MemLp.integrable_mul (p := 2) (q := 2) t hG
  have s := integral_integral_swap i
  have a : ∀ x₂, conj (e' x₂) * (∫ x₁, conj (e x₁) * G (x₁, x₂) ∂μ)
      = ∫ x₁, conj (e x₁) * conj (e' x₂) * G (x₁, x₂) ∂μ := fun x₂ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x₁ => by ring)
  have b : ∀ x₁, conj (e x₁) * (∫ x₂, conj (e' x₂) * G (x₁, x₂) ∂μ)
      = ∫ x₂, conj (e x₁) * conj (e' x₂) * G (x₁, x₂) ∂μ := fun x₁ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x₂ => by ring)
  simp only [a, b]
  exact s.symm

/-- Fubini for the two integrals. -/
theorem ae_coef_coef (e e' : Lp ℂ 2 μ) {F : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) :
    ∀ᵐ y ∂ν, coef μ e' (coef μ e F) y = dcoef μ e e' F y := by
  filter_upwards [ae_slice_pair hF] with y hy
  exact integral_integral_conj e e' (G := fun p => F (p.1, p.2, y)) hy

/-- Both projections, second variable outside: they commute. -/
theorem two2_proj (e : ι → Lp ℂ 2 μ) (χ : κ → Lp ℂ 2 μ) {F : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) :
    two2 χ (proj e F) =ᵐ[μ.prod (μ.prod ν)] fun z =>
      ∑ i, ∑ k, e i z.1 * χ k z.2.1 * dcoef μ (e i) (χ k) F z.2.2 := by
  have h1 : ∀ᵐ y ∂ν, ∀ i, MemLp (fun x => coef μ (e i) F (x, y)) 2 μ :=
    ae_all_iff.2 fun i => ae_slice_memLp (memLp_coef (e i) hF)
  have h2 : ∀ᵐ y ∂ν, ∀ i k,
      coef μ (χ k) (coef μ (e i) F) y = dcoef μ (e i) (χ k) F y :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_coef_coef (e i) (χ k) hF
  have q : QuasiMeasurePreserving (fun z : X × X × Y => z.2.2)
      (μ.prod (μ.prod ν)) ν :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  filter_upwards [q.ae h1, q.ae h2] with z z1 z2
  obtain ⟨x₁, x₂, y⟩ := z
  have c : ∀ k, coef μ (χ k) (fun w => proj e F (swpE w)) (x₁, y)
      = ∑ i, e i x₁ * dcoef μ (e i) (χ k) F y := by
    intro k
    have i1 : ∀ i, Integrable (fun x => conj (χ k x) * coef μ (e i) F (x, y)) μ := fun i =>
      (Lp.memLp (χ k)).star.integrable_mul (z1 i)
    have e1 : ∀ x, conj (χ k x) * proj e F (x₁, x, y)
        = ∑ i, e i x₁ * (conj (χ k x) * coef μ (e i) F (x, y)) := fun x => by
      unfold proj
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    show ∫ x, conj (χ k x) * proj e F (x₁, x, y) ∂μ = _
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => (i1 i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, ← z2 i k]
    rfl
  rw [two2_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [c k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `two2` is linear. -/
theorem two2_sub (e : ι → Lp ℂ 2 μ) {F G : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) (hG : MemLp G 2 (μ.prod (μ.prod ν))) :
    two2 e (fun z => F z - G z) =ᵐ[μ.prod (μ.prod ν)] fun z => two2 e F z - two2 e G z :=
  mp_swp.quasiMeasurePreserving.ae (proj_sub e (memLp_swp hF) (memLp_swp hG))

/-- The complement of `two2` is the complement of `proj` for the swapped function. -/
theorem sq_sub_two2 (e : ι → Lp ℂ 2 μ) {F F' : X × X × Y → ℂ}
    (h : F' =ᵐ[μ.prod (μ.prod ν)] fun z => -F (swpE z)) :
    sq (μ.prod (μ.prod ν)) (fun z => F z - two2 e F z)
      = sq (μ.prod (μ.prod ν)) (fun z => F' z - proj e F' z) := by
  have h1 : (fun z => F (swpE z)) =ᵐ[μ.prod (μ.prod ν)] fun z => -F' z := by
    filter_upwards [h] with z hz
    rw [hz, neg_neg]
  rw [← sq_swp, ← sq_neg (fun z => F' z - proj e F' z)]
  refine sq_congr ?_
  filter_upwards [h1, proj_congr e h1] with z a b
  have c : two2 e F (swpE z) = proj e (fun w => F (swpE w)) z := rfl
  rw [c, b, proj_neg, a]
  ring

/-- `two2` is a contraction. -/
theorem sq_sub_two2_le {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) {F : X × X × Y → ℂ}
    (hF : MemLp F 2 (μ.prod (μ.prod ν))) :
    sq (μ.prod (μ.prod ν)) (two2 e F) ≤ sq (μ.prod (μ.prod ν)) F := by
  have h := sq_proj_le he (memLp_swp hF)
  rw [sq_swp] at h
  exact (sq_swp (proj e fun w => F (swpE w))).le.trans h

/-- The norm of a coefficient of `two2` by orthonormality. -/
theorem sq_coef_two2 (f : Lp ℂ 2 μ) {χ : κ → Lp ℂ 2 μ} (hχ : Orthonormal ℂ χ)
    {F : X × X × Y → ℂ} (hF : MemLp F 2 (μ.prod (μ.prod ν))) :
    sq (μ.prod ν) (coef μ f (two2 χ F)) = ∑ k, sq ν (dcoef μ f (χ k) F) := by
  have hm : MemLp (fun p : X × Y => ∑ k, χ k p.1 * dcoef μ f (χ k) F p.2) 2 (μ.prod ν) :=
    memLp_finsetSum _ fun k _ => memLp_tensor (Lp.memLp (χ k)) (memLp_dcoef f (χ k) hF)
  rw [sq_congr (coef_two2 f χ hF), sq_prod hm]
  have e : ∀ y, sq μ (fun x => ∑ k, χ k x * dcoef μ f (χ k) F y)
      = ∑ k, ‖dcoef μ f (χ k) F y‖ ^ 2 := by
    intro y
    set c : κ → ℂ := fun k => dcoef μ f (χ k) F y with hc
    have a : (fun x => ∑ k, χ k x * c k)
        =ᵐ[μ] ((∑ k, c k • χ k : Lp ℂ 2 μ) : X → ℂ) := by
      have b : ∀ᵐ x ∂μ, ∀ k, (c k • χ k : Lp ℂ 2 μ) x = c k * χ k x := by
        refine ae_all_iff.2 fun k => ?_
        filter_upwards [Lp.coeFn_smul (c k) (χ k)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => c k • χ k, b] with x h1 h2
      rw [h1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [h2, mul_comm]
    rw [sq_congr a, ← norm_sq_sum hχ c, ← norm_sq_toLp (Lp.memLp _), Lp.toLp_coeFn]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => by exact int_sq (memLp_dcoef f (χ k) hF)]
  rfl

/-- The estimate of Lemma 12.2 for a family of functions closed under exchange of `x₁, x₂`. -/
theorem tensor_bound {L : Type*} [Fintype L] (τ : Equiv.Perm L) {F : L → X × X × Y → ℂ}
    (hF : ∀ l, MemLp (F l) 2 (μ.prod (μ.prod ν)))
    (hanti : ∀ l, F (τ l) =ᵐ[μ.prod (μ.prod ν)] fun z => -F l (swpE z))
    {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) {χ : κ → Lp ℂ 2 μ} (hχ : Orthonormal ℂ χ)
    {f : J → Lp ℂ 2 μ}
    (hfam : ∀ v : Lp ℂ 2 μ, ‖v - ∑ i, (inner ℂ (e i) v : ℂ) • e i‖ ^ 2
      ≤ 2 * ∑ j, ‖(inner ℂ (f j) v : ℂ)‖ ^ 2
        + 8 * ‖v - ∑ k, (inner ℂ (χ k) v : ℂ) • χ k‖ ^ 2) :
    ∑ l, sq (μ.prod (μ.prod ν)) (fun z => F l z - proj e (two2 e (F l)) z)
      ≤ 72 * ∑ l, sq (μ.prod (μ.prod ν)) (fun z => F l z - proj χ (F l) z)
        + 16 * ∑ l, ∑ j, ∑ k, sq ν (dcoef μ (f j) (χ k) (F l)) := by
  set ρ := μ.prod (μ.prod ν) with hρ
  -- the first variable alone
  have c1 : ∀ l, sq ρ (fun z => F l z - proj e (F l) z)
      ≤ 2 * sq ρ (fun z => F (τ l) z - proj χ (F (τ l)) z)
        + 16 * sq ρ (fun z => F l z - proj χ (F l) z)
        + 4 * ∑ j, ∑ k, sq ν (dcoef μ (f j) (χ k) (F l)) := by
    intro l
    set G := two2 χ (F l) with hG
    have mG : MemLp G 2 ρ := memLp_two2 χ (hF l)
    set H : X × X × Y → ℂ := fun z => F l z - G z with hH
    have mH : MemLp H 2 ρ := (hF l).sub mG
    have a1 : sq ρ (fun z => F l z - proj e (F l) z)
        ≤ 2 * sq ρ (fun z => H z - proj e H z) + 2 * sq ρ (fun z => G z - proj e G z) := by
      have q : (fun z => F l z - proj e (F l) z)
          =ᵐ[ρ] fun z => (H z - proj e H z) + (G z - proj e G z) := by
        filter_upwards [proj_sub e (hF l) mG] with z hz
        have : proj e H z = proj e (F l) z - proj e G z := hz
        rw [this, hH]
        ring
      rw [sq_congr q]
      exact sq_add_le (mH.sub (memLp_proj e mH)) (mG.sub (memLp_proj e mG))
    have a2 : sq ρ (fun z => H z - proj e H z) ≤ sq ρ H := sq_sub_proj_le he mH
    have a3 : sq ρ H = sq ρ (fun z => F (τ l) z - proj χ (F (τ l)) z) :=
      sq_sub_two2 χ (hanti l)
    have a4 := sq_sub_proj_fam (ν := μ.prod ν) hfam mG
    have a5 : sq ρ (fun z => G z - proj χ G z) ≤ sq ρ (fun z => F l z - proj χ (F l) z) := by
      have mK : MemLp (fun z => F l z - proj χ (F l) z) 2 ρ := (hF l).sub (memLp_proj χ (hF l))
      have q : (fun z => G z - proj χ G z)
          =ᵐ[ρ] two2 χ (fun z => F l z - proj χ (F l) z) := by
        filter_upwards [two2_sub χ (hF l) (memLp_proj χ (hF l)), proj_two2 χ χ (hF l),
          two2_proj χ χ (hF l)] with z z1 z2 z3
        rw [z1, hG, z2, z3]
      rw [sq_congr q]
      exact sq_sub_two2_le hχ mK
    have a6 : ∑ j, sq (μ.prod ν) (coef μ (f j) G)
        = ∑ j, ∑ k, sq ν (dcoef μ (f j) (χ k) (F l)) :=
      Finset.sum_congr rfl fun j _ => sq_coef_two2 (f j) hχ (hF l)
    rw [a6] at a4
    linarith
  -- both variables
  have c2 : ∀ l, sq ρ (fun z => F l z - proj e (two2 e (F l)) z)
      ≤ 2 * sq ρ (fun z => F l z - proj e (F l) z)
        + 2 * sq ρ (fun z => F (τ l) z - proj e (F (τ l)) z) := by
    intro l
    have mG : MemLp (two2 e (F l)) 2 ρ := memLp_two2 e (hF l)
    have mK : MemLp (fun z => F l z - two2 e (F l) z) 2 ρ := (hF l).sub mG
    have q : (fun z => F l z - proj e (two2 e (F l)) z) =ᵐ[ρ] fun z =>
        (F l z - proj e (F l) z) + proj e (fun w => F l w - two2 e (F l) w) z := by
      filter_upwards [proj_sub e (hF l) mG] with z hz
      rw [hz]
      ring
    rw [sq_congr q]
    refine (sq_add_le ((hF l).sub (memLp_proj e (hF l))) (memLp_proj e mK)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    exact (sq_proj_le he mK).trans (sq_sub_two2 e (hanti l)).le
  have s1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => c1 l
  have s2 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => c2 l
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s1 s2
  rw [Equiv.sum_comp τ (fun l => sq ρ (fun z => F l z - proj χ (F l) z))] at s1
  rw [Equiv.sum_comp τ (fun l => sq ρ (fun z => F l z - proj e (F l) z))] at s2
  linarith

end Results.Wall.PolyApx
