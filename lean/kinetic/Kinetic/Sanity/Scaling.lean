/-
Kinetic energy at prescribed density: representatives, dilations and copies.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Constants
public import Kinetic.Sanity.Operators

/-!
# Representatives, dilations and copies

1. `T`, `B` and `P` depend on the density only up to null sets.
2. **Dilations.**  For `ρ_s(x) = s^d ρ(s x)`, which has the same mass, `T`, `B` and `P` are all
   multiplied by `s²` (`kineticInf_dilation`, `bulk_dilation`, `gradCost_dilation`).  A wrong
   exponent, or the gradient term without its square as printed in F, p. 7, would fail this.
3. **Copies.**  `B_q(q ρ) = q B_1(ρ)` and `P(c ρ) = c P(ρ)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Kinetic

/-! ## Representatives -/

section Congr

variable {d q : ℕ} {ρ ρ' : Pos d → ℝ}

theorem gradCost_congr (h : ρ =ᵐ[volume] ρ') : gradCost ρ = gradCost ρ' :=
  dirichlet_congr (h.fun_comp Real.sqrt)

theorem bulk_congr (h : ρ =ᵐ[volume] ρ') : bulk q ρ = bulk q ρ' := by
  rw [bulk, bulk]
  congr 1
  exact lintegral_congr_ae (h.mono fun x hx => by simp only [hx])

theorem kineticInf_congr (h : ρ =ᵐ[volume] ρ') : kineticInf q ρ = kineticInf q ρ' := by
  unfold kineticInf
  exact iInf_congr fun γ => iInf_congr_Prop ⟨fun H => H.congr h, fun H => H.congr h.symm⟩
    fun _ => rfl

end Congr

/-! ## The gradient term and the semiclassical term -/

section Symmetries

variable {d : ℕ}

/-- `P` is linear in the density. -/
theorem gradCost_const_mul {c : ℝ} (hc : 0 ≤ c) (ρ : Pos d → ℝ) :
    gradCost (fun x => c * ρ x) = ENNReal.ofReal c * gradCost ρ := by
  have h := dirichlet_const_smul (fun x => √(ρ x)) (√c)
  simp only [smul_eq_mul, ← Real.sqrt_mul hc] at h
  rw [gradCost, h, gradCost, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      sq_abs,
    Real.sq_sqrt hc]

/-- **`q` copies.** `B` for `q` spin states at density `q ρ` is `q` times
`B` for one spin state at density `ρ`. -/
theorem bulk_copies {q : ℕ} (hq : 1 ≤ q) (ρ : Pos d → ℝ) : bulk q (fun x => q * ρ x) = q * bulk 1 ρ
    := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (0 : ℝ) ≤ 1 + 2 / d := by positivity
  have hball := ball_pos d
  have ht : 0 ≤ tfConst d := by unfold tfConst; positivity
  simp only [bulk, Nat.cast_one, Real.one_rpow, mul_one]
  simp_rw [ENNReal.ofReal_mul hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_const_mul' _ _ (by finiteness), ← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul ht,
      mul_comm (q : ℝ≥0∞),
    mul_assoc (ENNReal.ofReal _)]
  congr 2
  rw [ENNReal.ofReal_rpow_of_pos hq0, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hq0]
  simp

/-- **Dilations.** `P` of `s^d ρ(s·)` is `s² P`. -/
theorem gradCost_dilation (ρ : Pos d → ℝ) {s : ℝ} (hs : 0 < s) :
    gradCost (fun x => s ^ d * ρ (s • x)) = ENNReal.ofReal (s ^ 2) * gradCost ρ := by
  rw [gradCost_const_mul (by positivity) fun x => ρ (s • x)]
  exact dirichlet_dilation (fun x => √(ρ x)) hs

/-- **Dilations.** `B` of `s^d ρ(s·)` is `s² B`. -/
theorem bulk_dilation (hd : 1 ≤ d) (q : ℕ) (ρ : Pos d → ℝ) {s : ℝ} (hs : 0 < s) :
    bulk q (fun x => s ^ d * ρ (s • x)) = ENNReal.ofReal (s ^ 2) * bulk q ρ := by
  have hsd : 0 < s ^ d := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hp : (0 : ℝ) ≤ 1 + 2 / d := by positivity
  simp only [bulk]
  simp_rw [ENNReal.ofReal_mul hsd.le, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_comp_dilation (fun x => ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ)) hs, mul_left_comm]
  have : (s ^ d) ^ (1 + 2 / d : ℝ) * (s ^ d)⁻¹ = s ^ 2 := by
    rw [Real.rpow_add hsd, Real.rpow_one, mul_comm (s ^ d), mul_assoc, mul_inv_cancel₀ hsd.ne',
        mul_one,
      ← Real.rpow_natCast s d, ← Real.rpow_mul hs.le, mul_div_cancel₀ _ hd0]
    norm_cast
  rw [← this, ENNReal.ofReal_mul (p := (s ^ d) ^ (1 + 2 / d : ℝ)) (by positivity),
      ENNReal.ofReal_rpow_of_pos hsd]
  ring

end Symmetries

/-! ## The lowest kinetic energy -/

section Dilation

variable {d q : ℕ}

theorem map_dilation {s : ℝ} (hs : 0 < s) :
    Measure.map (fun x : Pos d => s • x) volume = ENNReal.ofReal (s ^ d)⁻¹ • volume := by
  have := Measure.map_addHaar_smul (volume : Measure (Pos d)) hs.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at this
  exact this

theorem memLp_comp_dilation {F : Type*} [NormedAddCommGroup F] {g : Pos d → F}
    (hg : MemLp g 2 volume) {s : ℝ} (hs : 0 < s) : MemLp (fun x => g (s • x)) 2 volume := by
  refine MemLp.comp_of_map (g := g) ?_ (measurable_const_smul s).aemeasurable
  rw [map_dilation hs]
  exact hg.smul_measure ENNReal.ofReal_ne_top

/-- A property that holds almost everywhere holds almost everywhere after a dilation. -/
theorem ae_comp_dilation {p : Pos d → Prop} (h : ∀ᵐ x, p x) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ x : Pos d, p (s • x) := by
  refine ae_of_ae_map (measurable_const_smul s).aemeasurable ?_
  rw [map_dilation hs]
  exact Measure.ae_smul_measure h _

/-- The orbital `x ↦ s^{d/2} f(s x)`. -/
noncomputable def dilateFun (s : ℝ) (hs : 0 < s) (f : OneBody d q) : OneBody d q :=
  ((memLp_comp_dilation (Lp.memLp f) hs).const_smul √(s ^ d)).toLp

theorem coeFn_dilateFun (s : ℝ) (hs : 0 < s) (f : OneBody d q) :
    dilateFun s hs f =ᵐ[volume] fun x => √(s ^ d) • f (s • x) :=
  MemLp.coeFn_toLp _

theorem enorm_sqrt_pow_sq {s : ℝ} (hs : 0 < s) : ‖√(s ^ d)‖ₑ ^ 2 = ENNReal.ofReal (s ^ d) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

theorem setLIntegral_dilateFun {s : ℝ} (hs : 0 < s) (f : OneBody d q) {A : Set (Pos d)}
    (hA : MeasurableSet A) : ∫⁻ x in A, ‖dilateFun s hs f x‖ₑ ^ 2 =
      ∫⁻ x in (fun x => s⁻¹ • x) ⁻¹' A, ‖f x‖ₑ ^ 2 := by
  have hA' : MeasurableSet ((fun x : Pos d => s⁻¹ • x) ⁻¹' A) := measurable_const_smul s⁻¹ hA
  have h1 : ∫⁻ x in A, ‖dilateFun s hs f x‖ₑ ^ 2 =
      ∫⁻ x, ENNReal.ofReal (s ^ d) *
        ((fun x => s⁻¹ • x) ⁻¹' A).indicator (fun x => ‖f x‖ₑ ^ 2) (s • x) := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_dilateFun s hs f] with x hx
    by_cases hxA : x ∈ A
    · have : s • x ∈ (fun x : Pos d => s⁻¹ • x) ⁻¹' A := by simpa [smul_smul, hs.ne'] using hxA
      rw [Set.indicator_of_mem hxA, Set.indicator_of_mem this, hx, eNorm_smul, mul_pow,
        enorm_sqrt_pow_sq hs]
    · have : s • x ∉ (fun x : Pos d => s⁻¹ • x) ⁻¹' A := by simpa [smul_smul, hs.ne'] using hxA
      rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem this, mul_zero]
  have hsd : 0 < s ^ d := by positivity
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_dilation _ hs,
    ← mul_assoc, ← ENNReal.ofReal_mul hsd.le, mul_inv_cancel₀ hsd.ne', ENNReal.ofReal_one,
    one_mul, lintegral_indicator hA']

theorem dilateFun_dilateFun {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : t * s = 1)
    (f : OneBody d q) : dilateFun s hs (dilateFun t ht f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilateFun s hs (dilateFun t ht f),
    ae_comp_dilation (coeFn_dilateFun t ht f) hs] with x h1 h2
  rw [h1, h2, smul_smul, smul_smul, hst, one_smul, ← Real.sqrt_mul (by positivity), ← mul_pow,
    mul_comm s t, hst, one_pow, Real.sqrt_one, one_smul]

/-- The unitary dilation `(U f)(x) = s^{d/2} f(s x)` of `L²(ℝ^d; ℂ^q)`. -/
noncomputable def dilation (s : ℝ) (hs : 0 < s) : OneBody d q ≃ₗᵢ[ℂ] OneBody d q where
  toFun := dilateFun s hs
  invFun := dilateFun s⁻¹ (inv_pos.2 hs)
  left_inv f := dilateFun_dilateFun (inv_pos.2 hs) hs (mul_inv_cancel₀ hs.ne') f
  right_inv f := dilateFun_dilateFun hs (inv_pos.2 hs) (inv_mul_cancel₀ hs.ne') f
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_dilateFun s hs (f + g), coeFn_dilateFun s hs f, coeFn_dilateFun s hs g,
      Lp.coeFn_add (dilateFun s hs f) (dilateFun s hs g),
      ae_comp_dilation (Lp.coeFn_add f g) hs] with x h1 h2 h3 h4 h5
    rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, smul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_dilateFun s hs (c • f), coeFn_dilateFun s hs f,
      Lp.coeFn_smul c (dilateFun s hs f), ae_comp_dilation (Lp.coeFn_smul c f) hs]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_comm]
  norm_map' f := by
    have h : ‖dilateFun s hs f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
      rw [enorm_sq_eq_lintegral, enorm_sq_eq_lintegral]
      simpa using setLIntegral_dilateFun hs f MeasurableSet.univ
    have h2 := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_pow, toReal_eNorm] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem dilation_apply {s : ℝ} (hs : 0 < s) (f : OneBody d q) :
    dilation s hs f = dilateFun s hs f := rfl

theorem dirichlet_dilateFun {s : ℝ} (hs : 0 < s) (f : OneBody d q) :
    dirichlet (dilateFun s hs f) = ENNReal.ofReal (s ^ 2) * dirichlet f := by
  rw [dirichlet_congr (coeFn_dilateFun s hs f), dirichlet_const_smul (fun x => f (s • x)),
    enorm_sqrt_pow_sq hs, dirichlet_dilation _ hs]

/-- The dilated operator `U γ U*` is admissible for the dilated density. -/
theorem Admissible.dilation {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ}
    (h : Admissible γ ρ) {s : ℝ} (hs : 0 < s) :
    Admissible ((Kinetic.dilation (d := d) (q := q) s hs : OneBody d q →L[ℂ] OneBody d q) ∘L γ ∘L
      ((Kinetic.dilation (d := d) (q := q) s hs).symm : OneBody d q →L[ℂ] OneBody d q))
        fun x => s ^ d * ρ (s • x) where
  nonneg := unitary_conj_nonneg _ h.nonneg
  le_one := unitary_conj_le_one _ h.le_one
  traceClass := by
    rw [trace, formTrace_unitary _ h.nonneg]
    simpa [trace] using h.traceClass
  density A hA := by
    have hsd : 0 < s ^ d := by positivity
    have hA' : MeasurableSet ((fun x : Pos d => s⁻¹ • x) ⁻¹' A) := measurable_const_smul s⁻¹ hA
    rw [massIn, formTrace_unitary _ h.nonneg]
    simp_rw [dilation_apply, setLIntegral_dilateFun hs _ hA]
    refine (h.density _ hA').trans ?_
    simp_rw [ENNReal.ofReal_mul hsd.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hA,
      ← lintegral_indicator hA']
    have h1 : (A.indicator fun x => ENNReal.ofReal (ρ (s • x))) = fun x =>
        ((fun x => s⁻¹ • x) ⁻¹' A).indicator (fun x => ENNReal.ofReal (ρ x)) (s • x) := by
      funext x
      by_cases hxA : x ∈ A
      · have : s • x ∈ (fun x : Pos d => s⁻¹ • x) ⁻¹' A := by simpa [smul_smul, hs.ne'] using hxA
        rw [Set.indicator_of_mem hxA, Set.indicator_of_mem this]
      · have : s • x ∉ (fun x : Pos d => s⁻¹ • x) ⁻¹' A := by simpa [smul_smul, hs.ne'] using hxA
        rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem this]
    rw [h1, lintegral_comp_dilation _ hs, ← mul_assoc, ← ENNReal.ofReal_mul hsd.le,
      mul_inv_cancel₀ hsd.ne', ENNReal.ofReal_one, one_mul]

theorem kinetic_dilation {γ : OneBody d q →L[ℂ] OneBody d q} (hγ : 0 ≤ γ) {s : ℝ} (hs : 0 < s) :
    kinetic ((dilation (d := d) (q := q) s hs : OneBody d q →L[ℂ] OneBody d q) ∘L γ ∘L
      ((dilation (d := d) (q := q) s hs).symm : OneBody d q →L[ℂ] OneBody d q)) =
        ENNReal.ofReal (s ^ 2) * kinetic γ := by
  rw [kinetic, formTrace_unitary _ hγ]
  simp_rw [dilation_apply, dirichlet_dilateFun]
  exact formTrace_const_mul γ _ _

theorem kineticInf_dilation_le (ρ : Pos d → ℝ) {s : ℝ} (hs : 0 < s) :
    kineticInf q (fun x => s ^ d * ρ (s • x)) ≤ ENNReal.ofReal (s ^ 2) * kineticInf q ρ := by
  have h0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl h0) (.inl ENNReal.ofReal_ne_top)]
  refine le_iInf₂ fun γ hγ => ?_
  rw [ENNReal.div_le_iff_le_mul (.inl h0) (.inl ENNReal.ofReal_ne_top), mul_comm,
    ← kinetic_dilation hγ.nonneg hs]
  exact iInf₂_le (f := fun (γ : OneBody d q →L[ℂ] OneBody d q)
    (_ : Admissible γ fun x => s ^ d * ρ (s • x)) => kinetic γ) _ (hγ.dilation hs)

/-- **Dilations.** `T` of `s^d ρ(s·)` is `s² T`, like `B` and `P`. -/
theorem kineticInf_dilation (q : ℕ) (ρ : Pos d → ℝ) {s : ℝ} (hs : 0 < s) :
    kineticInf q (fun x => s ^ d * ρ (s • x)) = ENNReal.ofReal (s ^ 2) * kineticInf q ρ := by
  refine le_antisymm (kineticInf_dilation_le ρ hs) ?_
  have h := kineticInf_dilation_le (q := q) (fun x => s ^ d * ρ (s • x)) (inv_pos.2 hs)
  have h1 : (fun x : Pos d => s⁻¹ ^ d * (s ^ d * ρ (s • s⁻¹ • x))) = ρ := by
    funext x
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hs.ne', one_pow, one_mul]
  rw [h1] at h
  calc ENNReal.ofReal (s ^ 2) * kineticInf q ρ
      ≤ ENNReal.ofReal (s ^ 2) *
          (ENNReal.ofReal (s⁻¹ ^ 2) * kineticInf q fun x => s ^ d * ρ (s • x)) := by gcongr
    _ = kineticInf q fun x => s ^ d * ρ (s • x) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hs.ne',
        one_pow, ENNReal.ofReal_one, one_mul]

end Dilation

end Kinetic
