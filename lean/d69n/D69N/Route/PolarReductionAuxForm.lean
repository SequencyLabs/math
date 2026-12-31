/-
D69N formalization, node C9 (`C9_PolarReduction`), first part: the unperturbed problem of a dimer
and a distant hydrogen atom.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.ComponentEquation
public import D69N.Route.ResponseGap
public import D69N.Route.SecondOrder
public import D69N.Route.StatementsStage2

/-!
# C9, first part: the form `T` of dimer plus atom

`T = (H_D - E_D(2)) + (h + ½)` acts on scalar `H¹((ℝ³)³)`: electrons `0`, `1` belong to the dimer
`D = {0, L e₃}`, electron `2` to the atom.  Its potential is `polPot L`.

* `mulB`: multiplication by a bounded real function, a bounded self-adjoint operator on `L²`.
* `dimForm`, `polForm`: the forms of `H_D - E_D(2)` and of `T`; `gs f = f ⊗ φ` is `u₀`.
* `polForm_gs`: `T u₀ = 0`; `polForm_gap`: `T ≥ min(g, ⅜) (1 - |u₀⟩⟨u₀|)` (F6, with the gap of the
  dimer unit and H4).
* `residual_le`: the local equation in the form in which F2 uses it.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C9

variable {N : ℕ}

/-! ## Multiplication by a bounded real function -/

theorem memLp_mulB {V : Pos N → ℝ} (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M)
    {f : Pos N → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x => (V x : ℂ) * f x) 2 volume :=
  hf.of_le_mul (c := M)
    ((Complex.measurable_ofReal.comp hV).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-- Multiplication by the real function `V`, `|V| ≤ M`, on `L²`. -/
noncomputable def mulB {V : Pos N → ℝ} (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M) :
    Lp ℂ 2 (volume : Measure (Pos N)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos N)) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulB hV hM (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring } M
    fun f => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(memLp_mulB hV hM (Lp.memLp f)).coeFn_toLp] with x hx
      change ‖(memLp_mulB hV hM (Lp.memLp f)).toLp _ x‖ ≤ _
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

theorem mulB_toLp {V : Pos N → ℝ} (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M)
    {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    mulB hV hM (hf.toLp f) = (memLp_mulB hV hM hf).toLp _ := by
  refine MemLp.toLp_congr (memLp_mulB hV hM (Lp.memLp _)) _ ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem norm_mulB_le {V : Pos N → ℝ} (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M) :
    ‖mulB hV hM‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ ((abs_nonneg _).trans (hM 0)) _

theorem isSelfAdjoint_mulB {V : Pos N → ℝ} (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M) :
    IsSelfAdjoint (mulB hV hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hf := Lp.memLp f
  have hg := Lp.memLp g
  have ef : f = hf.toLp f := (Lp.toLp_coeFn f hf).symm
  have eg : g = hg.toLp g := (Lp.toLp_coeFn g hg).symm
  change inner ℂ (mulB hV hM f) g = inner ℂ f (mulB hV hM g)
  rw [ef, eg, mulB_toLp hV hM hf, mulB_toLp hV hM hg, inner_toLp _ hg, inner_toLp hf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-! ## The potentials -/

/-- The electrons of the dimer and the electron of the atom as two blocks. -/
def blk : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv

theorem resL_blk (x : Pos 3) : resL blk x = ![x 0, x 1] := by
  funext j
  fin_cases j <;> rfl

theorem resR_blk (x : Pos 3) (j : Fin 1) : resR blk x j = x 2 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- The constant `nucRep D - E_D(2)`. -/
noncomputable def cD (L : ℝ) : ℝ := nucRep (dimer L) - gsE 2 (dimer L)

/-- `H_D - E_D(2)` has the labelled Coulomb potential `labPot (fun _ => D) (allPairs 2) (cD L)`. -/
theorem dimPot_eq (L : ℝ) (y : Pos 2) : labPot (fun _ => dimer L) (allPairs 2) (cD L) y
    = coulOn (dimer L) Finset.univ y - gsE 2 (dimer L) := by
  rw [A8.coulOn_univ_eq_labPot]
  simp only [labPot, cD]
  ring

/-- The charges seen by the three electrons. -/
noncomputable def cP (L : ℝ) : Fin 3 → Finset E3 := ![dimer L, dimer L, {0}]

theorem labPot_blk (L : ℝ) (x : Pos 3) :
    labPot (fun _ => dimer L) (allPairs 2) (cD L) (resL blk x)
      + labPot (fun _ => {0}) ∅ (1 / 2) (resR blk x)
      = labPot (cP L) {(0, 1)} (cD L + 1 / 2) x := by
  have h : allPairs 2 = {(0, 1)} := by decide
  simp only [labPot, h, resL_blk, resR_blk, cP, Fin.sum_univ_two, Fin.sum_univ_three,
    Finset.sum_singleton, Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.sum_univ_one, Fin.isValue]
  ring

/-- `polPot` is a labelled Coulomb potential. -/
theorem polPot_eq (L : ℝ) : polPot L = labPot (cP L) {(0, 1)} (cD L + 1 / 2) := by
  funext x
  rw [← labPot_blk, dimPot_eq, HydrogenGap.labPot_atom, resL_blk, polPot, atomPot, resR_blk]
  ring

/-! ## The forms -/

/-- The form of `H_D - E_D(2)`. -/
noncomputable def dimForm (L : ℝ) : ScalarSpace 2 →L⋆[ℂ] ScalarSpace 2 →L[ℂ] ℂ :=
  ScalarSpace.labForm (fun _ => dimer L) (allPairs 2) (cD L)

/-- The form of `T = (H_D - E_D(2)) + (h + ½)`. -/
noncomputable def polForm (L : ℝ) : ScalarSpace 3 →L⋆[ℂ] ScalarSpace 3 →L[ℂ] ℂ :=
  ScalarSpace.labForm (cP L) {(0, 1)} (cD L + 1 / 2)

/-- `u₀ = f ⊗ φ` as an element of `H¹`. -/
noncomputable def gs (f : H1Fun 2) : H1Fun 3 := H1Fun.tens blk f HydrogenGap.hydFun

theorem gs_ψ (f : H1Fun 2) (x : Pos 3) : (gs f).ψ x = polGs f x := by
  change f.ψ (resL blk x) * HydrogenGap.hydFun.ψ (resR blk x) = _
  rw [HydrogenGap.hydFun_ψ, resL_blk, resR_blk, polGs]

section

variable {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}

theorem gs_nSq (hD : IsDimerUnit L g c u f) : (gs f).nSq = 1 := by
  have h := integral_norm_sq_tens blk f.ψ HydrogenGap.hydFun.ψ
  have h1 : ∫ y, ‖HydrogenGap.hydFun.ψ y‖ ^ 2 = 1 := HydrogenGap.hydFun_nSq
  have h2 : ∫ y, ‖f.ψ y‖ ^ 2 = 1 := hD.norm
  rw [h1, h2, one_mul] at h
  exact h

theorem norm_gs (hD : IsDimerUnit L g c u f) : ‖scalarIncl 3 (gs f).toS‖ = 1 := by
  have h := ScalarSpace.norm_incl_toS_sq (gs f)
  rw [gs_nSq hD] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- `(H_D - E_D(2)) f = 0` weakly, written with a labelled potential. -/
theorem weakEq_dim (hD : IsDimerUnit L g c u f) :
    WeakEq (labPot (fun _ => dimer L) (allPairs 2) (cD L)) f fun _ => 0 := by
  intro φ hφ
  have h := hD.eqn φ hφ
  have i1 : Integrable fun x : Pos 2 => (coulOn (dimer L) Finset.univ x : ℂ)
      * (conj (φ x) * f.ψ x) := by
    simp only [A8.coulOn_univ_eq_labPot]
    exact integrable_labPot_mul _ _ _ hφ f
  have i2 : Integrable fun x : Pos 2 => conj (φ x) * f.ψ x :=
    integrable_conj_mul hφ.memLp_two f.ψ_memLp
  have e : ∀ x : Pos 2, (labPot (fun _ => dimer L) (allPairs 2) (cD L) x : ℂ)
      * (conj (φ x) * f.ψ x) = (coulOn (dimer L) Finset.univ x : ℂ) * (conj (φ x) * f.ψ x)
        - (gsE 2 (dimer L) : ℂ) * (conj (φ x) * f.ψ x) := fun x => by
    rw [dimPot_eq]
    push_cast
    ring
  have e2 : ∀ x : Pos 2, conj (φ x) * ((gsE 2 (dimer L) : ℂ) * f.ψ x)
      = (gsE 2 (dimer L) : ℂ) * (conj (φ x) * f.ψ x) := fun x => by ring
  simp only [e2] at h
  simp only [e, mul_zero, integral_zero]
  rw [integral_sub i1 (i2.const_mul _), ← h]
  ring

/-- `T u₀ = 0` weakly. -/
theorem weakEq_gs (hD : IsDimerUnit L g c u f) : WeakEq (polPot L) (gs f) fun _ => 0 := by
  have h := weakEq_tens blk (MemLp.zero' (p := 2)) (MemLp.zero' (p := 2)) (weakEq_dim hD)
    PairGap.weakEq_hydFun
  simp only [labPot_blk, tens, zero_mul, mul_zero, add_zero] at h
  rw [polPot_eq]
  exact h

theorem polForm_hermitian (v w : ScalarSpace 3) : polForm L v w = conj (polForm L w v) :=
  ScalarSpace.labForm_hermitian _ _ _ v w

/-- `T w = G` in terms of the form. -/
theorem weakEq_polPot_iff (w : H1Fun 3) {G : Pos 3 → ℂ} (hG : MemLp G 2 volume) :
    WeakEq (polPot L) w G ↔
      ∀ v : ScalarSpace 3, polForm L w.toS v = inner ℂ (hG.toLp G) (scalarIncl 3 v) := by
  rw [polPot_eq]
  exact weakEq_iff_labForm _ _ _ w hG

theorem polForm_gs (hD : IsDimerUnit L g c u f) (v : ScalarSpace 3) :
    polForm L v (gs f).toS = 0 := by
  rw [polForm_hermitian, (weakEq_polPot_iff (gs f) (MemLp.zero' (p := 2))).1 (weakEq_gs hD) v,
    toLp_zero_fun, inner_zero_left, map_zero]

/-- The gap of the dimer for the form of `H_D - E_D(2)`. -/
theorem dim_gap (hD : IsDimerUnit L g c u f) (h : H1Fun 2) :
    0 * h.nSq + g * (h.nSq - ‖f.ovl h‖ ^ 2)
      ≤ sform (labPot (fun _ => dimer L) (allPairs 2) (cD L)) h := by
  have h1 := hD.gap h
  have i1 : Integrable fun x : Pos 2 => coulOn (dimer L) Finset.univ x * ‖h.ψ x‖ ^ 2 := by
    simp only [A8.coulOn_univ_eq_labPot]
    exact integrable_labPot_sq _ _ _ id h
  have i2 := (memLp_two_iff_integrable_sq_norm h.ψ_memLp.aestronglyMeasurable).1 h.ψ_memLp
  have h2 : sform (labPot (fun _ => dimer L) (allPairs 2) (cD L)) h
      = sform (coulOn (dimer L) Finset.univ) h - gsE 2 (dimer L) * h.nSq := by
    simp only [sform, dimPot_eq, sub_mul]
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, H1Fun.nSq]
    ring
  rw [h2]
  linarith

/-- `T ≥ min(g, ⅜) (1 - |u₀⟩⟨u₀|)`. -/
theorem pol_gap (hD : IsDimerUnit L g c u f) (h : H1Fun 3) :
    min g (3 / 8) * (h.nSq - ‖(gs f).ovl h‖ ^ 2) ≤ sform (polPot L) h := by
  have h1 := claim_one blk hD.norm HydrogenGap.hydFun_nSq _ _ _ _ _ _ (dim_gap hD)
    PairGap.hydrogen_gap _ _ _ (labPot_blk L) h
  simp only [labPot_blk] at h1
  obtain ⟨h2, h3, h4⟩ := claim_two blk hD.norm HydrogenGap.hydFun_nSq h
  have hB : ∫ x, conj (tens blk f.ψ HydrogenGap.hydFun.ψ x) * h.ψ x = (gs f).ovl h := rfl
  rw [hB] at h2
  have hg := hD.good.gap_pos
  have k1 := mul_nonneg (sub_nonneg.2 (min_le_left g (3 / 8))) (sub_nonneg.2 h3)
  have k2 := mul_nonneg (sub_nonneg.2 (min_le_right g (3 / 8))) (sub_nonneg.2 h4)
  have k3 := mul_nonneg (le_min hg.le (by norm_num : (0 : ℝ) ≤ 3 / 8)) (sub_nonneg.2 h2)
  rw [polPot_eq]
  linarith

theorem polForm_self (h : H1Fun 3) : (polForm L h.toS h.toS).re = sform (polPot L) h := by
  rw [polForm, ScalarSpace.labForm_self, Complex.ofReal_re, polPot_eq]

/-- `‖x - ⟨u, x⟩ u‖² = ‖x‖² - |⟨u, x⟩|²` for `‖u‖ = 1`. -/
theorem norm_sub_proj_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : H}
    (he : ‖e‖ = 1) (x : H) :
    ‖x - (inner ℂ e x : ℂ) • e‖ ^ 2 = ‖x‖ ^ 2 - ‖(inner ℂ e x : ℂ)‖ ^ 2 := by
  have h1 : inner ℂ ((inner ℂ e x : ℂ) • e) (x - (inner ℂ e x : ℂ) • e) = 0 := by
    rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, he]
    simp
  have h2 := norm_add_sq (𝕜 := ℂ) ((inner ℂ e x : ℂ) • e) (x - (inner ℂ e x : ℂ) • e)
  rw [h1, add_sub_cancel, norm_smul, he] at h2
  simp only [map_zero, mul_zero, add_zero, mul_one] at h2
  linarith

/-- The gap in the form in which F2 uses it. -/
theorem polForm_gap (hD : IsDimerUnit L g c u f) (v : ScalarSpace 3) :
    min g (3 / 8) * ‖scalarIncl 3 v - (inner ℂ (scalarIncl 3 (gs f).toS) (scalarIncl 3 v) : ℂ)
      • scalarIncl 3 (gs f).toS‖ ^ 2 ≤ (polForm L v v).re := by
  obtain ⟨h, rfl⟩ := ScalarSpace.exists_h1Fun v
  rw [norm_sub_proj_sq (norm_gs hD), ScalarSpace.norm_incl_toS_sq, ScalarSpace.inner_incl_toS,
    polForm_self]
  exact pol_gap hD h

theorem gap_pos (hD : IsDimerUnit L g c u f) : 0 < min g (3 / 8) :=
  lt_min hD.good.gap_pos (by norm_num)

theorem polForm_nonneg (hD : IsDimerUnit L g c u f) (v : ScalarSpace 3) :
    0 ≤ (polForm L v v).re :=
  (mul_nonneg (gap_pos hD).le (sq_nonneg _)).trans (polForm_gap hD v)

/-! ## The norms of `H¹` and of `T` -/

/-- The constant in `‖h‖_{H¹} ≤ K ‖h‖_T`. -/
noncomputable def kT (L : ℝ) : ℝ :=
  2 * (1 + (1 / 4 + (∑ j, ((cP L j).card : ℝ) ^ 2 + |cD L + 1 / 2|)))

theorem kT_ge_two (L : ℝ) : 2 ≤ kT L := by
  have h : 0 ≤ ∑ j, ((cP L j).card : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := abs_nonneg (cD L + 1 / 2)
  rw [kT]
  linarith

theorem norm_le_tNorm (hD : IsDimerUnit L g c u f) (v : ScalarSpace 3) :
    ‖v‖ ≤ kT L * tNorm (scalarIncl 3) (polForm L) v := by
  have h1 : 1 / 4 * ‖v‖ ^ 2 ≤ _ := ScalarSpace.labForm_garding (cP L) {(0, 1)} (cD L + 1 / 2) v
  have h0 := polForm_nonneg hD v
  rw [polForm] at h0
  set G : ℝ := 1 / 4 + (∑ j, ((cP L j).card : ℝ) ^ 2 + |cD L + 1 / 2|) with hG
  have hG0 : 0 ≤ G := by
    have h : 0 ≤ ∑ j, ((cP L j).card : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := abs_nonneg (cD L + 1 / 2)
    linarith
  have hK : kT L = 2 * (1 + G) := rfl
  have ht : 0 ≤ tNorm (scalarIncl 3) (polForm L) v := Real.sqrt_nonneg _
  have hts : tNorm (scalarIncl 3) (polForm L) v ^ 2
      = (polForm L v v).re + ‖scalarIncl 3 v‖ ^ 2 := by
    rw [tNorm, Real.sq_sqrt (add_nonneg (polForm_nonneg hD v) (sq_nonneg _))]
  rw [polForm] at hts ht
  have hK0 : 0 ≤ kT L := by linarith [kT_ge_two L]
  refine le_of_sq_le_sq ?_ (mul_nonneg hK0 ht)
  rw [polForm, mul_pow, hts, hK]
  nlinarith [sq_nonneg ‖scalarIncl 3 v‖, mul_nonneg hG0 (sq_nonneg ‖scalarIncl 3 v‖),
    mul_nonneg hG0 h0, mul_nonneg (mul_nonneg hG0 hG0) h0,
    mul_nonneg (mul_nonneg hG0 hG0) (sq_nonneg ‖scalarIncl 3 v‖)]

theorem norm_toS (h : H1Fun N) : ‖h.toS‖ = h.h1N := by
  rw [H1Fun.h1N, ← Real.sqrt_sq (norm_nonneg h.toS), ScalarSpace.norm_toS_sq]
  rfl

theorem norm_incl_le_tNorm (hD : IsDimerUnit L g c u f) (v : ScalarSpace 3) :
    ‖scalarIncl 3 v‖ ≤ tNorm (scalarIncl 3) (polForm L) v :=
  Real.le_sqrt_of_sq_le (by linarith [polForm_nonneg hD v])

/-! ## The local equation -/

/-- `⟨h, (T + V - δ) ψ⟩` as a value of the form. -/
theorem bform_eq (h ψ : H1Fun 3) {V : Pos 3 → ℝ} (hV : Measurable V) {M : ℝ}
    (hM : ∀ x, |V x| ≤ M) (δ : ℝ) :
    bform (fun x => polPot L x + V x - δ) h ψ = polForm L h.toS ψ.toS
      + inner ℂ (scalarIncl 3 h.toS)
        (mulB hV hM (scalarIncl 3 ψ.toS) - (δ : ℂ) • scalarIncl 3 ψ.toS) := by
  have i1 : Integrable fun x : Pos 3 => (labPot (cP L) {(0, 1)} (cD L + 1 / 2) x : ℂ)
      * (conj (h.ψ x) * ψ.ψ x) := integrable_labPot_comp _ _ _ id h ψ
  have i2 : Integrable fun x : Pos 3 => conj (h.ψ x) * ((V x : ℂ) * ψ.ψ x) :=
    integrable_conj_mul h.ψ_memLp (memLp_mulB hV hM ψ.ψ_memLp)
  have i3 : Integrable fun x : Pos 3 => (δ : ℂ) * (conj (h.ψ x) * ψ.ψ x) :=
    (integrable_conj_mul h.ψ_memLp ψ.ψ_memLp).const_mul _
  have e : ∀ x : Pos 3, ((polPot L x + V x - δ : ℝ) : ℂ) * (conj (h.ψ x) * ψ.ψ x)
      = (labPot (cP L) {(0, 1)} (cD L + 1 / 2) x : ℂ) * (conj (h.ψ x) * ψ.ψ x)
        + (conj (h.ψ x) * ((V x : ℂ) * ψ.ψ x) - (δ : ℂ) * (conj (h.ψ x) * ψ.ψ x)) := fun x => by
    rw [polPot_eq]
    push_cast
    ring
  rw [inner_sub_right, inner_smul_right, ScalarSpace.inner_incl_toS, ScalarSpace.incl_toS ψ,
    mulB_toLp hV hM ψ.ψ_memLp, ScalarSpace.incl_toS h, inner_toLp h.ψ_memLp, polForm,
    ScalarSpace.labForm_toS, bform]
  simp only [e]
  have i4 : Integrable fun x : Pos 3 => conj (h.ψ x) * ((V x : ℂ) * ψ.ψ x)
      - (δ : ℂ) * (conj (h.ψ x) * ψ.ψ x) := i2.sub i3
  rw [integral_add i1 i4, integral_sub i2 i3, integral_const_mul, H1Fun.ovl]
  ring

/-- The local equation in the form in which F2 uses it. -/
theorem residual_le (hD : IsDimerUnit L g c u f) {ψ : H1Fun 3} {V : Pos 3 → ℝ}
    (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M) {δ E : ℝ} (hE : 0 ≤ E)
    (h : ∀ h : H1Fun 3, ‖bform (fun x => polPot L x + V x - δ) h ψ‖ ≤ E * h.h1N)
    (v : ScalarSpace 3) : ‖polForm L v ψ.toS + inner ℂ (scalarIncl 3 v)
        (mulB hV hM (scalarIncl 3 ψ.toS) - (δ : ℂ) • scalarIncl 3 ψ.toS)‖
      ≤ E * kT L * tNorm (scalarIncl 3) (polForm L) v := by
  obtain ⟨h', rfl⟩ := ScalarSpace.exists_h1Fun v
  have h1 := h h'
  rw [bform_eq h' ψ hV hM δ, ← norm_toS] at h1
  calc _ ≤ E * ‖h'.toS‖ := h1
    _ ≤ E * (kT L * tNorm (scalarIncl 3) (polForm L) h'.toS) := by
      gcongr
      exact norm_le_tNorm hD _
    _ = _ := by ring

/-- `ψ = κ u₀ + ξ` in the Hilbert space. -/
theorem toS_eq_add {f : H1Fun 2} {ψ ξ : H1Fun 3} {κ : ℂ}
    (h : ∀ x, ψ.ψ x = κ * polGs f x + ξ.ψ x) : ψ.toS = κ • (gs f).toS + ξ.toS := by
  refine scalarIncl_injective 3 ?_
  rw [map_add, map_smul, ScalarSpace.incl_toS, ScalarSpace.incl_toS, ScalarSpace.incl_toS,
    ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  rw [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gs_ψ]

end

end C9

end D69N
