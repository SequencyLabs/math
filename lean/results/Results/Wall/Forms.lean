import Results.Wall.Defs

/-! Package A5: forms and almost-eigenvectors. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-! ### The molecular Hamiltonian -/

/-- The form of `H + B` is the energy form plus the form of `B`. -/
theorem molHam_form (mol : Molecule) (n : ℕ) (B : Sec n →L[ℂ] Sec n) (Φ Ψ : H1State n) :
    (molHam mol n B).form Φ Ψ
      = energyForm (1 / 2) 1 n mol Φ.toForm Ψ.toForm + inner ℂ Φ.toL2 (B Ψ.toL2) := by
  rw [D69N.energyForm_toForm_eq]
  simp only [Ham.form, molHam, integral_const_mul, ← Finset.mul_sum, Complex.ofReal_one, one_mul]

/-- The energy of `H + B` is the molecular energy plus the expectation of `B`. -/
theorem molHam_en (mol : Molecule) (n : ℕ) (B : Sec n →L[ℂ] Sec n) (Φ : H1State n) :
    (molHam mol n B).en Φ = energy (1 / 2) 1 mol Φ + (inner ℂ Φ.toL2 (B Φ.toL2) : ℂ).re := by
  rw [Ham.en, molHam_form, D69N.energyForm_self, Complex.add_re, Complex.ofReal_re]

/-- `H + B` with `B` self-adjoint satisfies the hypotheses of closedness. -/
theorem molHam_nice (mol : Molecule) {n : ℕ} {B : Sec n →L[ℂ] Sec n} (hB : IsSelfAdjoint B) :
    (molHam mol n B).Nice where
  α_meas := measurable_const
  α_ge := fun _ => by norm_num [molHam]
  α_le := fun _ => by norm_num [molHam]
  split := ⟨D69N.repulsionWeight mol n, D69N.attractionWeight mol n,
    D69N.isFormWeight_repulsionWeight mol n, D69N.isFormWeight_attractionWeight mol n,
    Eventually.of_forall fun x => D69N.coulomb_eq_sub mol n x⟩
  garding := by
    refine ⟨(n : ℝ) * (1 * (mol.totalCharge : ℝ)) ^ 2 / (4 * (1 / 4)) + ‖B‖, fun Φ => ?_⟩
    have h1 := D69N.energy_lower_bound (κ := 1 / 4) (g := 1) (by norm_num) zero_le_one mol Φ
    have h2 : energy (1 / 2) 1 mol Φ = 1 / 4 * Φ.kinetic + energy (1 / 4) 1 mol Φ := by
      simp only [energy]
      ring
    have h3 : |(inner ℂ Φ.toL2 (B Φ.toL2) : ℂ).re| ≤ ‖B‖ * Φ.normSq := by
      rw [← Φ.norm_toL2_sq]
      calc |(inner ℂ Φ.toL2 (B Φ.toL2) : ℂ).re|
          ≤ ‖(inner ℂ Φ.toL2 (B Φ.toL2) : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Φ.toL2‖ * ‖B Φ.toL2‖ := norm_inner_le_norm _ _
        _ ≤ ‖Φ.toL2‖ * (‖B‖ * ‖Φ.toL2‖) :=
            mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
        _ = ‖B‖ * ‖Φ.toL2‖ ^ 2 := by ring
    have h4 := Φ.kinetic_nonneg
    rw [molHam_en, h2]
    have h5 := (abs_le.1 h3).1
    linarith
  sa := hB

/-- The infimum of the form of `H` is the ground state energy. -/
theorem molHam_inf_zero (mol : Molecule) (n : ℕ) : (molHam mol n 0).inf = E_hartree n mol := by
  have h : ∀ Φ : H1State n, (molHam mol n 0).en Φ = energy (1 / 2) 1 mol Φ := fun Φ => by
    rw [molHam_en, zero_apply, inner_zero_right, Complex.zero_re, add_zero]
  simp only [Ham.inf, h]
  rfl

/-! ### The form on `H¹_a` -/

namespace Forms

variable {n : ℕ}

/-- Multiplication by a bounded function on `L²`. -/
def mulL (c : Pos n → ℂ) (hc : MemLp c ∞ volume) :
    Lp ℂ 2 (volume : Measure (Pos n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos n)) :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 (hc.toLp c)

/-- `mulL c` is multiplication by `c`. -/
theorem coeFn_mulL (c : Pos n → ℂ) (hc : MemLp c ∞ volume)
    (f : Lp ℂ 2 (volume : Measure (Pos n))) :
    (mulL c hc f : Pos n → ℂ) =ᵐ[volume] fun x => c x * f x := by
  have h : (mulL c hc f : Pos n → ℂ) =ᵐ[volume]
      fun x => (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (hc.toLp c x) (f x) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hc.toLp c) f
  filter_upwards [h, hc.coeFn_toLp] with x h1 h2
  rw [h1, h2, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- The weight `√(α(x_j)/2)` of the kinetic term is bounded. -/
theorem memLp_kinWeight {h : Ham n} (hh : h.Nice) (j : Fin n) :
    MemLp (fun x : Pos n => (Real.sqrt (h.α (x j) / 2) : ℂ)) ∞ volume := by
  have hm : Measurable fun x : Pos n => h.α (x j) := hh.α_meas.comp (measurable_pi_apply j)
  refine memLp_top_of_bound
    (Complex.measurable_ofReal.comp (hm.div_const 2).sqrt).aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.2 (by linarith [hh.α_le (x j)])

/-- `u ↦ √(α(x_j)/2) ∂_{j,a} u(·,s)` on `H¹_a`. -/
def kinOp {h : Ham n} (hh : h.Nice) (j : Fin n) (a : Fin 3) (s : Spin n) :
    FormSpace n →L[ℂ] Lp ℂ 2 (volume : Measure (Pos n)) :=
  (mulL _ (memLp_kinWeight hh j)).comp
    ((PiLp.proj 2 (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s).comp
      ((PiLp.proj 2 (fun _ : Fin n × Fin 3 => L2Spin n) (j, a)).comp (D69N.formGrad n)))

/-- The kinetic form of one derivative, on states. -/
theorem inner_kinOp {h : Ham n} (hh : h.Nice) (j : Fin n) (a : Fin 3) (s : Spin n)
    (Φ Ψ : H1State n) :
    inner ℂ (kinOp hh j a s Φ.toForm) (kinOp hh j a s Ψ.toForm)
      = ∫ x, ((h.α (x j) / 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x) := by
  have key : ∀ Χ : H1State n, (kinOp hh j a s Χ.toForm : Pos n → ℂ) =ᵐ[volume]
      fun x => (Real.sqrt (h.α (x j) / 2) : ℂ) * Χ.grad j a s x := fun Χ => by
    refine (coeFn_mulL _ (memLp_kinWeight hh j) _).trans ?_
    filter_upwards [Χ.coeFn_toForm_snd j a s] with x hx
    exact congrArg _ hx
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [key Φ, key Ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  exact D69N.conj_sqrt_mul_mul (by linarith [hh.α_ge (x j)]) _ _

/-- The bounded form on `H¹_a` of a nice Hamiltonian, given a splitting of the potential. -/
def hamForm {h : Ham n} (hh : h.Nice) {w₁ w₂ : Pos n → ℝ} (hw₁ : IsFormWeight w₁)
    (hw₂ : IsFormWeight w₂) : FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ :=
  (∑ s : Spin n, ∑ j : Fin n, ∑ a : Fin 3, D69N.gramForm (kinOp hh j a s))
    + (D69N.gramForm (V := FormSpace n) (D69N.weightMul hw₁)
      - D69N.gramForm (V := FormSpace n) (D69N.weightMul hw₂))
    + (innerSL ℂ).bilinearComp (formIncl n) (h.B.comp (formIncl n))

/-- `hamForm` in terms of inner products. -/
theorem hamForm_apply {h : Ham n} (hh : h.Nice) {w₁ w₂ : Pos n → ℝ} (hw₁ : IsFormWeight w₁)
    (hw₂ : IsFormWeight w₂) (u v : FormSpace n) :
    hamForm hh hw₁ hw₂ u v
      = (∑ s : Spin n, ∑ j : Fin n, ∑ a : Fin 3,
            inner ℂ (kinOp hh j a s u) (kinOp hh j a s v))
        + (inner ℂ (D69N.weightMul hw₁ u) (D69N.weightMul hw₁ v)
          - inner ℂ (D69N.weightMul hw₂ u) (D69N.weightMul hw₂ v))
        + inner ℂ (formIncl n u) (h.B (formIncl n v)) := by
  have hs : ∀ f : Spin n → Fin n → Fin 3 → (FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ),
      (∑ s, ∑ j, ∑ b, f s j b) u v = ∑ s, ∑ j, ∑ b, f s j b u v := fun f => by
    simp only [sum_apply]
  unfold hamForm
  rw [add_apply, add_apply,
    add_apply, add_apply, hs]
  rfl

/-- On states `hamForm` is the form of the Hamiltonian. -/
theorem hamForm_toForm {h : Ham n} (hh : h.Nice) {w₁ w₂ : Pos n → ℝ} (hw₁ : IsFormWeight w₁)
    (hw₂ : IsFormWeight w₂) (hV : ∀ᵐ x, h.V x = w₁ x - w₂ x) (Φ Ψ : H1State n) :
    hamForm hh hw₁ hw₂ Φ.toForm Ψ.toForm = h.form Φ Ψ := by
  have hpot : ∀ s : Spin n, ∫ x, (h.V x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x)
      = (∫ x, (w₁ x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x))
        - ∫ x, (w₂ x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := fun s => by
    rw [← integral_sub (hw₁.integrable_conj_mul Φ Ψ s) (hw₂.integrable_conj_mul Φ Ψ s)]
    refine integral_congr_ae ?_
    filter_upwards [hV] with x hx
    rw [hx, Complex.ofReal_sub, sub_mul]
  rw [hamForm_apply, D69N.inner_weightMul_toForm, D69N.inner_weightMul_toForm,
    ← Finset.sum_sub_distrib]
  simp only [inner_kinOp, ← hpot]
  rfl

/-- `hamForm` is Hermitian. -/
theorem hamForm_hermitian {h : Ham n} (hh : h.Nice) {w₁ w₂ : Pos n → ℝ} (hw₁ : IsFormWeight w₁)
    (hw₂ : IsFormWeight w₂) (u v : FormSpace n) :
    hamForm hh hw₁ hw₂ u v = starRingEnd ℂ (hamForm hh hw₁ hw₂ v u) := by
  simp only [hamForm_apply, map_add, map_sub, map_sum, inner_conj_symm]
  exact congrArg _ (hh.sa.isSymmetric (formIncl n u) (formIncl n v)).symm

end Forms

/-- The form of a nice Hamiltonian is a closed form with domain `H¹_a`. -/
theorem Ham.Nice.exists_form {n : ℕ} {h : Ham n} (hh : h.Nice) :
    ∃ a : FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ,
      (∀ Φ Ψ : H1State n, a Φ.toForm Ψ.toForm = h.form Φ Ψ) ∧
        D69N.IsClosedForm (V := FormSpace n) (formIncl n) a := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hV⟩ := hh.split
  have hform := Forms.hamForm_toForm hh hw₁ hw₂ hV
  refine ⟨Forms.hamForm hh hw₁ hw₂, hform,
    ⟨D69N.formIncl_injective n, D69N.formIncl_denseRange n,
      Forms.hamForm_hermitian hh hw₁ hw₂, ?_⟩⟩
  obtain ⟨C, hC⟩ := hh.garding
  refine ⟨1 / 8, by norm_num, C + 1 / 8, fun u => ?_⟩
  obtain ⟨Φ, rfl⟩ := D69N.FormSpace.exists_state u
  rw [hform, Φ.formIncl_toForm, Φ.norm_toL2_sq, Φ.norm_toForm_sq]
  have h1 := hC Φ
  rw [Ham.en] at h1
  linarith

namespace Forms

variable {n : ℕ}

/-- The energies of unit states are the values of the form on the unit sphere. -/
theorem values_eq {h : Ham n} {a : FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ}
    (ha : ∀ Φ Ψ : H1State n, a Φ.toForm Ψ.toForm = h.form Φ Ψ) :
    {e | ∃ Φ : H1State n, Φ.normSq = 1 ∧ h.en Φ = e}
      = {e : ℝ | ∃ u : FormSpace n, ‖formIncl n u‖ = 1 ∧ (a u u).re = e} := by
  have hn : ∀ Φ : H1State n, ‖formIncl n Φ.toForm‖ = 1 ↔ Φ.normSq = 1 := fun Φ => by
    rw [Φ.formIncl_toForm, ← Φ.norm_toL2_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  ext e
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    exact ⟨Φ.toForm, (hn Φ).2 hΦ, by rw [ha, Ham.en]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨Φ, rfl⟩ := D69N.FormSpace.exists_state u
    exact ⟨Φ, (hn Φ).1 hu, by rw [ha, Ham.en]⟩

/-- The energies of the unit states are bounded below. -/
theorem bddBelow_values {h : Ham n} (hh : h.Nice) :
    BddBelow {e | ∃ Φ : H1State n, Φ.normSq = 1 ∧ h.en Φ = e} := by
  obtain ⟨C, hC⟩ := hh.garding
  refine ⟨-C, ?_⟩
  rintro _ ⟨Φ, hΦ, rfl⟩
  have h1 := hC Φ
  rw [hΦ, mul_one] at h1
  linarith [Φ.kinetic_nonneg]

/-- The lower bound `inf h ‖ι u‖² ≤ a(u, u)`. -/
theorem inf_mul_le {h : Ham n} (hh : h.Nice) {a : FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ}
    (ha : ∀ Φ Ψ : H1State n, a Φ.toForm Ψ.toForm = h.form Φ Ψ) (u : FormSpace n) :
    h.inf * ‖formIncl n u‖ ^ 2 ≤ (a u u).re := by
  refine D69N.mul_norm_sq_le_form (D69N.formIncl_injective n) ?_ u
  rw [← values_eq ha]
  exact fun e he => csInf_le (bddBelow_values hh) he

end Forms

/-- The variational principle for unnormalized states. -/
theorem Ham.Nice.inf_le {n : ℕ} {h : Ham n} (hh : h.Nice) (Φ : H1State n) :
    h.inf * Φ.normSq ≤ h.en Φ := by
  obtain ⟨a, ha, -⟩ := hh.exists_form
  have h1 := Forms.inf_mul_le hh ha Φ.toForm
  rwa [Φ.formIncl_toForm, Φ.norm_toL2_sq, ha] at h1

/-- There are unit states with energy close to the infimum. -/
theorem Ham.Nice.exists_near {n : ℕ} {h : Ham n} (hh : h.Nice) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : H1State n, Φ.normSq = 1 ∧ h.en Φ ≤ h.inf + ε := by
  -- `hh` is not needed: only that the set of energies is not empty
  have _ := hh
  have hne : {e | ∃ Φ : H1State n, Φ.normSq = 1 ∧ h.en Φ = e}.Nonempty := by
    obtain ⟨Φ, hΦ⟩ := D69N.S1_holds n
    exact ⟨_, Φ, hΦ, rfl⟩
  obtain ⟨_, ⟨Φ, hΦ, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
  exact ⟨Φ, hΦ, hlt.le⟩

/-! ### Almost-eigenvectors -/

namespace Forms

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ} {m : ℝ}

/-- The resolvent at `m - 1` of a closed form bounded below by `m`, applied to a vector. -/
theorem exists_resolvent (hc : D69N.IsClosedForm ι a)
    (hlow : ∀ u, m * ‖ι u‖ ^ 2 ≤ (a u u).re) (g : H) :
    ∃ u : V, ∀ v : V, a u v - (m : ℂ) * inner ℂ (ι u) (ι v) = inner ℂ (g - ι u) (ι v) := by
  obtain ⟨c, hc0, C, hC⟩ := hc.garding
  set K : ℝ := max 1 (C + m) with hK
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hcoer : ∀ u, c / K * ‖u‖ ^ 2 ≤ (a u u).re + (1 - m) * ‖ι u‖ ^ 2 := by
    intro u
    have h1 := hC u
    have h2 := hlow u
    have h3 : (C + m) * ‖ι u‖ ^ 2 ≤ K * ‖ι u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have h4 : (a u u).re - m * ‖ι u‖ ^ 2 ≤ K * ((a u u).re - m * ‖ι u‖ ^ 2) :=
      le_mul_of_one_le_left (by linarith) hK1
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    nlinarith
  obtain ⟨u, hu⟩ := D69N.exists_forall_form_add_eq_inner ι a (div_pos hc0 hK0) hcoer g
  refine ⟨u, fun v => ?_⟩
  have h := hu v
  push_cast at h
  rw [inner_sub_left]
  linear_combination h

/-- Two steps of the resolvent applied to `p` give an almost-eigenvector `z` near `p`, with
remainder `w`; all errors are bounded by the excess energy of `p`. -/
theorem exists_two_steps (hc : D69N.IsClosedForm ι a)
    (hlow : ∀ u, m * ‖ι u‖ ^ 2 ≤ (a u u).re) (p : V) :
    ∃ z w : V, (∀ v : V, a z v - (m : ℂ) * inner ℂ (ι z) (ι v) = inner ℂ (ι w) (ι v)) ∧
      ‖ι w‖ ^ 2 ≤ (a p p).re - m * ‖ι p‖ ^ 2 ∧
      (a w w).re - m * ‖ι w‖ ^ 2 ≤ (a p p).re - m * ‖ι p‖ ^ 2 ∧
      ‖ι z - ι p‖ ^ 2 ≤ 4 * ((a p p).re - m * ‖ι p‖ ^ 2) := by
  set b : V →L⋆[ℂ] V →L[ℂ] ℂ := a - (m : ℂ) • (innerSL ℂ).bilinearComp ι ι with hb
  have hbv : ∀ u v, b u v = a u v - (m : ℂ) * inner ℂ (ι u) (ι v) := fun u v => rfl
  have hself : ∀ x : H, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hbre : ∀ u, (b u u).re = (a u u).re - m * ‖ι u‖ ^ 2 := fun u => by
    rw [hbv, Complex.sub_re, Complex.re_ofReal_mul, hself]
  have hb0 : ∀ u, 0 ≤ (b u u).re := fun u => by
    rw [hbre]
    linarith [hlow u]
  have hbh : ∀ u v, b u v = starRingEnd ℂ (b v u) := fun u v => by
    rw [hbv, hbv, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, ← hc.hermitian]
  obtain ⟨y, hy⟩ := exists_resolvent hc hlow (ι p)
  obtain ⟨z, hz⟩ := exists_resolvent hc hlow (ι y)
  simp only [← hbv] at hy hz
  -- first step
  obtain ⟨d, rfl⟩ : ∃ d, p = y + d := ⟨p - y, (add_sub_cancel _ _).symm⟩
  have hyd : b y d = inner ℂ (ι d) (ι d) := by rw [hy, map_add, add_sub_cancel_left]
  have hdy : b d y = inner ℂ (ι d) (ι d) := by rw [hbh, hyd, inner_conj_symm]
  have he : (b (y + d) (y + d)).re = (b y y).re + 2 * ‖ι d‖ ^ 2 + (b d d).re := by
    have : b (y + d) (y + d) = b y y + b y d + (b d y + b d d) := by
      simp only [map_add, add_apply]
      ring
    rw [this, hyd, hdy]
    simp only [Complex.add_re, hself]
    ring
  have hd : ‖ι d‖ ^ 2 ≤ (b (y + d) (y + d)).re := by
    linarith [hb0 y, hb0 d, sq_nonneg ‖ι d‖]
  -- second step
  obtain ⟨w, rfl⟩ : ∃ w, y = z + w := ⟨y - z, (add_sub_cancel _ _).symm⟩
  have hzw : ∀ v, b z v = inner ℂ (ι w) (ι v) := fun v => by
    rw [hz, map_add, add_sub_cancel_left]
  have hww : b w w = inner ℂ (ι d - ι w) (ι w) := by
    have h1 := hy w
    rw [map_add b z w, add_apply, hzw, map_add ι (z + w) d, add_sub_cancel_left] at h1
    rw [inner_sub_left]
    linear_combination h1
  have hwre : (b w w).re ≤ ‖ι d‖ * ‖ι w‖ - ‖ι w‖ ^ 2 := by
    rw [hww, inner_sub_left, Complex.sub_re, hself]
    have := (Complex.re_le_norm (inner ℂ (ι d) (ι w))).trans (norm_inner_le_norm (ι d) (ι w))
    linarith
  have hwd : ‖ι w‖ ≤ ‖ι d‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := mul_lt_mul_of_pos_right hlt ((norm_nonneg (ι d)).trans_lt hlt)
    nlinarith [hb0 w]
  have hwd2 : ‖ι w‖ ^ 2 ≤ ‖ι d‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwd 2
  refine ⟨z, w, fun v => by rw [← hbv]; exact hzw v, ?_⟩
  rw [← hbre, ← hbre]
  refine ⟨hwd2.trans hd, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hwd (norm_nonneg (ι d))
    nlinarith [sq_nonneg ‖ι w‖]
  · have h1 : ‖ι z - ι (z + w + d)‖ ≤ 2 * ‖ι d‖ := by
      have : ι z - ι (z + w + d) = -(ι w + ι d) := by
        simp only [map_add]
        abel
      rw [this, norm_neg]
      linarith [norm_add_le (ι w) (ι d)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith

end Forms

/-- From an almost minimizer to an almost-eigenvector, with a finite memory. -/
theorem Ham.Nice.purify {n : ℕ} {h : Ham n} (hh : h.Nice) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ε > 0, ∀ (r : ℕ) (ψ₀ : Fin r → H1State n), ∑ a, (ψ₀ a).normSq = 1 →
      ∑ a, h.en (ψ₀ a) ≤ h.inf + ε → ∃ ψ ζ : Fin r → H1State n, ∑ a, (ψ a).normSq = 1 ∧
        (∀ a (v : H1State n), h.form v (ψ a) - (h.inf : ℂ) * inner ℂ v.toL2 (ψ a).toL2
          = inner ℂ v.toL2 (ζ a).toL2) ∧
        ∑ a, (ζ a).normSq ≤ ξ ^ 2 ∧ ∑ a, (h.en (ζ a) - h.inf * (ζ a).normSq) ≤ ξ ^ 2 ∧
        ∑ a, ‖(ψ a).toL2 - (ψ₀ a).toL2‖ ^ 2 ≤ ξ ^ 2 := by
  obtain ⟨a, ha, hc⟩ := hh.exists_form
  have hlow := Forms.inf_mul_le hh ha
  refine ⟨min (1 / 16) (ξ ^ 2 / 16), lt_min (by norm_num) (by positivity), ?_⟩
  intro r ψ₀ hunit hen
  set ε : ℝ := min (1 / 16) (ξ ^ 2 / 16) with hε
  have hε1 : ε ≤ 1 / 16 := min_le_left _ _
  have hε2 : ε ≤ ξ ^ 2 / 16 := min_le_right _ _
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hnorm : ∀ Φ : H1State n, ‖formIncl n Φ.toForm‖ ^ 2 = Φ.normSq := fun Φ => by
    rw [Φ.formIncl_toForm, Φ.norm_toL2_sq]
  set p : Fin r → FormSpace n := fun i => (ψ₀ i).toForm with hp
  set e : Fin r → ℝ := fun i => (a (p i) (p i)).re - h.inf * ‖formIncl n (p i)‖ ^ 2 with he
  have hesum : ∑ i, e i ≤ ε := by
    have : ∑ i, e i = (∑ i, h.en (ψ₀ i)) - h.inf := by
      simp only [he, hp, ha, hnorm, ← Ham.en.eq_1, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hunit, mul_one]
    rw [this]
    linarith
  choose z w hzw hw1 hw2 hzp using fun i => Forms.exists_two_steps hc hlow (p i)
  -- the two families as vectors of the direct sum
  set P : PiLp 2 (fun _ : Fin r => AntisymL2 n) := WithLp.toLp 2 fun i => formIncl n (p i)
    with hP
  set Z : PiLp 2 (fun _ : Fin r => AntisymL2 n) := WithLp.toLp 2 fun i => formIncl n (z i)
    with hZ
  have hPn : ‖P‖ = 1 := by
    have : ‖P‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, ← hunit]
      exact Finset.sum_congr rfl fun i _ => hnorm (ψ₀ i)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  set δ : ℝ := Real.sqrt ε with hδ
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ2 : δ ^ 2 = ε := Real.sq_sqrt hε0.le
  have hδ4 : δ ≤ 1 / 4 := by
    rw [hδ, Real.sqrt_le_left (by norm_num)]
    linarith
  have hZP : ‖Z - P‖ ≤ 2 * δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, hδ2]
    calc ∑ i, ‖(Z - P) i‖ ^ 2 ≤ ∑ i, 4 * e i := Finset.sum_le_sum fun i _ => hzp i
      _ ≤ 2 ^ 2 * ε := by
          rw [← Finset.mul_sum]
          linarith
  set N : ℝ := ‖Z‖ with hN
  have hN1 : |N - 1| ≤ 2 * δ := by
    rw [hN, ← hPn]
    exact (abs_norm_sub_norm_le Z P).trans hZP
  have hN2 : 1 / 2 ≤ N := by linarith [(abs_le.1 hN1).1]
  have hN0 : 0 < N := by linarith
  have hNi : N⁻¹ ^ 2 ≤ 4 := by
    have h1 : N⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hN0 two_pos]
      linarith
    nlinarith [inv_nonneg.2 hN0.le]
  set k : ℂ := ((N⁻¹ : ℝ) : ℂ) with hk
  have hkn : ‖k‖ = N⁻¹ := by
    rw [hk, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
  choose ψ hψ using fun i => D69N.FormSpace.exists_state (k • z i)
  choose ζ hζ using fun i => D69N.FormSpace.exists_state (k • w i)
  have hsc : ∀ (Φ : H1State n) (u : FormSpace n), Φ.toForm = k • u →
      Φ.normSq = N⁻¹ ^ 2 * ‖formIncl n u‖ ^ 2 := fun Φ u hu => by
    rw [← hnorm, hu, map_smul, norm_smul, hkn, mul_pow]
  have hψL : ∀ i, (ψ i).toL2 = k • formIncl n (z i) := fun i => by
    rw [← (ψ i).formIncl_toForm, hψ, map_smul]
  have hζL : ∀ i, (ζ i).toL2 = k • formIncl n (w i) := fun i => by
    rw [← (ζ i).formIncl_toForm, hζ, map_smul]
  have hsmall : ∀ f : Fin r → ℝ, (∀ i, f i ≤ e i) → ∑ i, N⁻¹ ^ 2 * f i ≤ ξ ^ 2 := by
    intro f hf
    rw [← Finset.mul_sum]
    have h1 : ∑ i, f i ≤ ε := (Finset.sum_le_sum fun i _ => hf i).trans hesum
    calc N⁻¹ ^ 2 * ∑ i, f i ≤ N⁻¹ ^ 2 * ε := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ 4 * ε := mul_le_mul_of_nonneg_right hNi hε0.le
      _ ≤ ξ ^ 2 := by linarith [sq_nonneg ξ]
  refine ⟨ψ, ζ, ?_, fun i v => ?_, ?_, ?_, ?_⟩
  · have hZ2 : ∑ i, ‖formIncl n (z i)‖ ^ 2 = N ^ 2 := by
      rw [hN, PiLp.norm_sq_eq_of_L2]
    simp only [fun i => hsc (ψ i) (z i) (hψ i), ← Finset.mul_sum, hZ2]
    rw [← mul_pow, inv_mul_cancel₀ hN0.ne', one_pow]
  · have h1 : a (z i) v.toForm - (h.inf : ℂ) * inner ℂ (formIncl n (z i)) v.toL2
        = inner ℂ (formIncl n (w i)) v.toL2 := hzw i v.toForm
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm,
      ← hc.hermitian] at h2
    rw [← ha, hψ, hψL, hζL, map_smul, inner_smul_right, inner_smul_right, ← h2]
    ring
  · simp only [fun i => hsc (ζ i) (w i) (hζ i)]
    exact hsmall _ hw1
  · have h1 : ∀ i, h.en (ζ i) - h.inf * (ζ i).normSq
        = N⁻¹ ^ 2 * ((a (w i) (w i)).re - h.inf * ‖formIncl n (w i)‖ ^ 2) := fun i => by
      rw [Ham.en, ← ha, hζ, hsc (ζ i) (w i) (hζ i), map_smul, map_smulₛₗ,
        smul_apply, smul_eq_mul, smul_eq_mul, hk, Complex.conj_ofReal,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
    simp only [h1]
    exact hsmall _ hw2
  · have h1 : ∑ i, ‖(ψ i).toL2 - (ψ₀ i).toL2‖ ^ 2 = ‖k • Z - P‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hψL]
      rfl
    have h2 : ‖k • Z - Z‖ = |N - 1| := by
      have : k • Z - Z = (((N⁻¹ - 1 : ℝ)) : ℂ) • Z := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← hN]
      nth_rewrite 2 [← abs_of_pos hN0]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ hN0.ne', one_mul, abs_sub_comm]
    have h3 : ‖k • Z - P‖ ≤ 4 * δ := by
      have := norm_sub_le_norm_sub_add_norm_sub (k • Z) Z P
      linarith
    rw [h1]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_pow, hδ2] at h4
    linarith

end Results.Wall
