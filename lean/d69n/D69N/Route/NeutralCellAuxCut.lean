/-
D69N formalization, the route to `WitnessHartree`: node M2a, third part: the cut-off, the energy and
the first moments of the cut-off state.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Commutator
public import D69N.Route.ComponentEquation
public import D69N.Route.NeutralCellAuxFrame
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# M2a, third part: what the cut-off removes

`M2a.mass v R` is the mass of `v` on the configurations with some electron outside the ball of
radius `R` about `0`.  Everything that a cut-off of radius `R` changes is bounded by it.

* `M2a.wt κ R = κ^{-1/2} χ_R`, `χ_R` the smooth symmetric cut-off of `D69N/Foundations/Cutoff.lean`
  (`1` if all `|x_j| ≤ R`, `0` if some `|x_j| > 2R`); bounds for it and its gradient.
* `M2a.exists_cut_state` (A7, A8): the energy of the cut-off ground state.
* `M2a.abs_mean_sub_mulW_le`: the first moments of the cut-off state.
* `M2a.integrable_sumNorm_sq`: `∑_j |x_j|` has a second moment if the mass decays exponentially.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N.M2a

open A9

variable {N k : ℕ}

/-! ## The mass outside a ball -/

/-- The configurations with some electron outside the ball of radius `R` about `0`. -/
def out (k : ℕ) (R : ℝ) : Set (Pos k) := {x | ∃ j, R < ‖x j‖}

theorem measurableSet_out (k : ℕ) (R : ℝ) : MeasurableSet (out k R) := by
  have h : out k R = ⋃ j, {x : Pos k | R < ‖x j‖} := by ext x; simp [out]
  rw [h]
  exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (by fun_prop)

/-- The mass of `v` on `out k R`. -/
noncomputable def mass (v : Wavefn k) (R : ℝ) : ℝ := ∑ s, ∫ x in out k R, ‖v s x‖ ^ 2

/-! ## The weight -/

/-- The normalised cut-off `κ^{-1/2} χ_R`. -/
noncomputable def wt (N : ℕ) (κ R : ℝ) (x : Pos N) : ℝ := (Real.sqrt κ)⁻¹ * cutoff N R x

theorem contDiff_wt (κ R : ℝ) : ContDiff ℝ ∞ (wt N κ R) :=
  contDiff_const.mul (cutoff_contDiff' N R)

theorem wt_comp_perm (κ R : ℝ) (π : Equiv.Perm (Fin N)) (x : Pos N) :
    wt N κ R (x ∘ π) = wt N κ R x := by rw [wt, wt, cutoff_comp_perm]

theorem wt_sq {κ : ℝ} (hκ : 0 < κ) (R : ℝ) (x : Pos N) :
    wt N κ R x ^ 2 = κ⁻¹ * cutoff N R x ^ 2 := by
  rw [wt, mul_pow, inv_pow, Real.sq_sqrt hκ.le]

theorem abs_wt_le (κ R : ℝ) (x : Pos N) : |wt N κ R x| ≤ (Real.sqrt κ)⁻¹ := by
  have h := cutoff_mem_Icc' N R x
  have h0 : 0 ≤ (Real.sqrt κ)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg κ)
  rw [wt, abs_of_nonneg (mul_nonneg h0 h.1)]
  exact mul_le_of_le_one_right h0 h.2

/-- `κ (χ_R/√κ)² ≤ χ_R/√κ` for `κ ≤ 1`. -/
theorem mul_wt_sq_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (R : ℝ) (x : Pos N) :
    κ * wt N κ R x ^ 2 ≤ wt N κ R x := by
  have h := cutoff_mem_Icc' N R x
  rw [wt_sq hκ, mul_inv_cancel_left₀ hκ.ne', wt]
  have h1 : 1 ≤ (Real.sqrt κ)⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.2 hκ)).2 (Real.sqrt_le_one.2 hκ1)
  nlinarith [h.1, h.2, mul_nonneg (sub_nonneg.2 h1) h.1]

theorem wt_eq_zero {κ R : ℝ} (hR : 0 < R) {x : Pos N} (h : wt N κ R x ≠ 0) (j : Fin N) :
    ‖x j‖ ≤ 2 * R := by
  by_contra hj
  exact h (by rw [wt, cutoff_eq_zero N hR x j (not_le.1 hj), mul_zero])

/-- The gradient of the weight vanishes if all `|x_j| ≤ R`, and is at most `κ^{-1/2} L/R`. -/
theorem norm_partialDeriv_wt {L : ℝ} (hL : ∀ (N : ℕ) (R : ℝ), 0 < R →
    ∀ (x : Pos N) (j : Fin N) (a : Fin 3),
      ‖partialDeriv (fun x => (cutoff N R x : ℂ)) j a x‖ ≤ L / R)
    (κ : ℝ) {R : ℝ} (hR : 0 < R) (x : Pos N) (j : Fin N) (a : Fin 3) :
    ‖partialDeriv (fun x => (wt N κ R x : ℂ)) j a x‖ ≤ (Real.sqrt κ)⁻¹ * (L / R) ∧
    (x ∉ out N R → partialDeriv (fun x => (wt N κ R x : ℂ)) j a x = 0) := by
  have hd : Differentiable ℝ (cutoff N R) := (cutoff_contDiff' N R).differentiable (by simp)
  have hd' : DifferentiableAt ℝ (fun x => (cutoff N R x : ℂ)) x :=
    (isTestFunction_cutoff N hR).1.differentiable (by simp) x
  have e : partialDeriv (fun x => (wt N κ R x : ℂ)) j a x
      = ((Real.sqrt κ)⁻¹ : ℝ) * partialDeriv (fun x => (cutoff N R x : ℂ)) j a x := by
    have e1 : (fun x => (wt N κ R x : ℂ))
        = fun x => (((Real.sqrt κ)⁻¹ : ℝ) : ℂ) * (cutoff N R x : ℂ) := by
      funext x; rw [wt, Complex.ofReal_mul]
    rw [e1, partialDeriv, fderiv_const_mul hd']
    rfl
  refine ⟨?_, fun hx => ?_⟩
  · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg κ))]
    exact mul_le_mul_of_nonneg_left (hL N R hR x j a) (inv_nonneg.2 (Real.sqrt_nonneg κ))
  · have h1 : cutoff N R x = 1 := cutoff_eq_one N hR x fun j => by
      by_contra hj
      exact hx ⟨j, not_le.1 hj⟩
    have h : fderiv ℝ (cutoff N R) x = 0 := IsLocalMax.fderiv_eq_zero (.of_forall fun u => by
      rw [h1]; exact (cutoff_mem_Icc' N R u).2)
    rw [e, partialDeriv_ofReal hd, h, zero_apply, Complex.ofReal_zero, mul_zero]

/-! ## The norm of the cut-off state -/

/-- `1 - mass ≤ ⟨χ_R²⟩ ≤ 1` for a normalised state. -/
theorem mean_cutoff_sq {v : Wavefn k} (hv : L2 v) (h1 : nSq v = 1) {R : ℝ} (hR : 0 < R) :
    1 - mass v R ≤ (mean v fun x => cutoff k R x ^ 2) ∧ (mean v fun x => cutoff k R x ^ 2) ≤ 1 := by
  have hm : Measurable fun x : Pos k => cutoff k R x ^ 2 :=
    (cutoff_contDiff' k R).continuous.measurable.pow_const 2
  have hb : ∀ x : Pos k, |cutoff k R x ^ 2| ≤ 1 := fun x => by
    have h := cutoff_mem_Icc' k R x
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h.1 h.2
  refine ⟨?_, ?_⟩
  · rw [← h1, nSq, mass, mean, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have hi := integrable_sq hv s
    rw [← integral_indicator (measurableSet_out k R),
      ← integral_sub hi (hi.indicator (measurableSet_out k R))]
    refine integral_mono (hi.sub (hi.indicator (measurableSet_out k R)))
      (integrable_mul_sq hm ⟨1, hb⟩ hv s) fun x => ?_
    by_cases hx : x ∈ out k R
    · simp only [Set.indicator_of_mem hx, sub_self]
      positivity
    · have h2 : cutoff k R x = 1 := cutoff_eq_one k hR x fun j => by
        by_contra hj
        exact hx ⟨j, not_le.1 hj⟩
      simp [Set.indicator_of_notMem hx, h2]
  · have h := (le_abs_self _).trans (abs_mean_le hv hb)
    rwa [h1, mul_one] at h

/-! ## The energy of the cut-off state -/

/-- **Energy of a cut-off ground state** (A7, A8).  Let `Φ` attain the ground state energy, `F`
smooth and bounded with `|∂F| ≤ B`, and `∂F = 0` outside `A`.  Then
`form_Y(F Φ) ≤ E_Y(N) ‖F Φ‖² + (3/2) N B² ∑_s ∫_A |Φ_s|²`. -/
theorem exists_cut_state (Y : Finset E3) (Φ : H1State N)
    (hΦ : energy (1 / 2) 1 (ofFinset Y) Φ = gsE N Y * Φ.normSq) {F : Pos N → ℝ}
    (hF : ContDiff ℝ ∞ F) {M B : ℝ} (hM : ∀ x, |F x| ≤ M) {A : Set (Pos N)} (hA : MeasurableSet A)
    (hB : ∀ x j a, ‖partialDeriv (fun x => (F x : ℂ)) j a x‖ ≤ B ∧
      (x ∉ A → partialDeriv (fun x => (F x : ℂ)) j a x = 0)) :
    ∃ J : Spin N → H1Fun N, (∀ s, (J s).ψ = mulW F Φ.ψ s) ∧
      ∑ s, sform (coulOn Y Finset.univ) (J s) ≤ gsE N Y * nSq (mulW F Φ.ψ)
        + 3 / 2 * N * B ^ 2 * ∑ s, ∫ x in A, ‖Φ.ψ s x‖ ^ 2 := by
  have hV : (coulOn Y Finset.univ : Pos N → ℝ) = labPot (fun _ => Y) (allPairs N) (nucRep Y) :=
    funext (A8_ComponentEquation_holds N Y).1
  have key : ∀ s, ∃ g : H1Fun N, g.ψ = mulW F Φ.ψ s ∧
      sform (coulOn Y Finset.univ) g ≤ gsE N Y * (∫ x, ‖mulW F Φ.ψ s x‖ ^ 2)
        + 3 / 2 * N * B ^ 2 * ∫ x in A, ‖Φ.ψ s x‖ ^ 2 := fun s => by
    obtain ⟨f, hf, -, hw⟩ := (A8_ComponentEquation_holds N Y).2 Φ hΦ s
    rw [hV] at hw ⊢
    obtain ⟨g, hg, he, -⟩ := A7_Commutator_holds N _ _ _ _ f hw F hF
      ⟨max M B, fun x => ⟨(hM x).trans (le_max_left _ _),
        fun j a => (hB x j a).1.trans (le_max_right _ _)⟩⟩
    have hg' : g.ψ = mulW F Φ.ψ s := by
      funext x
      rw [hg, hf, mulW]
    refine ⟨g, hg', ?_⟩
    have hi := Φ.integrable_norm_sq s
    have hD : ∀ j a, ∫ x, ‖partialDeriv (fun x => (F x : ℂ)) j a x‖ ^ 2 * ‖f.ψ x‖ ^ 2
        ≤ B ^ 2 * ∫ x in A, ‖Φ.ψ s x‖ ^ 2 := fun j a => by
      rw [← integral_indicator hA, ← integral_const_mul, hf]
      refine integral_mono_of_nonneg (.of_forall fun x => by positivity)
        ((hi.indicator hA).const_mul _) (.of_forall fun x => ?_)
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx]
        have := (hB x j a).1
        gcongr
      · simp [Set.indicator_of_notMem hx, (hB x j a).2 hx]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hD j a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    rw [H1Fun.nSq, hg'] at he
    linarith
  choose J hJ he using key
  refine ⟨J, hJ, (Finset.sum_le_sum fun s _ => he s).trans (le_of_eq ?_)⟩
  rw [nSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-! ## First moments -/

/-- **Moments of the cut-off state.**  Let `v` be normalised, `|X| ≤ W` with `W² |v|²` integrable,
`|1 - F²| ≤ 2` everywhere, `|1 - F²| ≤ 2 τ` outside `A`, and let `v` have mass `≤ τ` on `A`.  Then
for all `δ > 0`: `|⟨X⟩_{F v} - ⟨X⟩_v| ≤ 2 τ (1 + ⟨W²⟩_v) + δ ⟨W²⟩_v + τ/δ`. -/
theorem abs_mean_sub_mulW_le {v : Wavefn k} (hv : L2 v) (h1 : nSq v = 1) {F X W : Pos k → ℝ}
    (hF : Measurable F) (hX : Measurable X) (hXW : ∀ x, |X x| ≤ W x)
    (hWi : ∀ s, Integrable fun x => W x ^ 2 * ‖v s x‖ ^ 2) {A : Set (Pos k)} (hA : MeasurableSet A)
    {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 < δ) (h2 : ∀ x, |1 - F x ^ 2| ≤ 2)
    (h3 : ∀ x, x ∉ A → |1 - F x ^ 2| ≤ 2 * τ) (hm : ∑ s, ∫ x in A, ‖v s x‖ ^ 2 ≤ τ) :
    |mean (mulW F v) X - mean v X|
      ≤ 2 * τ * (1 + mean v fun x => W x ^ 2) + δ * (mean v fun x => W x ^ 2) + τ / δ := by
  have i0 := integrable_sq hv
  have hW0 : ∀ x, 0 ≤ W x := fun x => (abs_nonneg _).trans (hXW x)
  have hF3 : ∀ x, |F x ^ 2| ≤ 3 := fun x => by
    have := abs_le.1 (h2 x)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have iX : ∀ s, Integrable fun x => X x * ‖v s x‖ ^ 2 := fun s => by
    refine ((i0 s).add (hWi s)).mono' (hX.aestronglyMeasurable.mul (i0 s).1)
      (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖v s x‖), Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right (hXW x) (sq_nonneg ‖v s x‖),
      mul_nonneg (sq_nonneg (W x - 1)) (sq_nonneg ‖v s x‖), hW0 x, sq_nonneg ‖v s x‖,
      mul_nonneg (hW0 x) (sq_nonneg ‖v s x‖)]
  have iXF : ∀ s, Integrable fun x => X x * F x ^ 2 * ‖v s x‖ ^ 2 := fun s => by
    refine ((iX s).bdd_mul (hF.pow_const 2).aestronglyMeasurable (.of_forall hF3)).congr
      (.of_forall fun x => ?_)
    ring
  have hs : ∀ s, |(∫ x, X x * F x ^ 2 * ‖v s x‖ ^ 2) - ∫ x, X x * ‖v s x‖ ^ 2|
      ≤ 2 * τ * (∫ x, ‖v s x‖ ^ 2) + (2 * τ + δ) * (∫ x, W x ^ 2 * ‖v s x‖ ^ 2)
        + 1 / δ * ∫ x in A, ‖v s x‖ ^ 2 := fun s => by
    have i1 : Integrable fun x => 2 * τ * ‖v s x‖ ^ 2 + (2 * τ + δ) * (W x ^ 2 * ‖v s x‖ ^ 2) :=
      ((i0 s).const_mul _).add ((hWi s).const_mul _)
    have i2 := ((i0 s).indicator hA).const_mul (1 / δ)
    rw [← integral_sub (iXF s) (iX s), ← integral_indicator hA, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i0 s).const_mul _) ((hWi s).const_mul _), ← integral_add i1 i2,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i1.add i2) (.of_forall fun x => ?_)
    have e : X x * F x ^ 2 * ‖v s x‖ ^ 2 - X x * ‖v s x‖ ^ 2
        = -(X x * (1 - F x ^ 2)) * ‖v s x‖ ^ 2 := by ring
    rw [e, norm_mul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (sq_nonneg ‖v s x‖)]
    have hp := sq_nonneg ‖v s x‖
    set p := ‖v s x‖ ^ 2
    have hw := hW0 x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      have h4 : |X x| * |1 - F x ^ 2| ≤ W x * 2 :=
        mul_le_mul (hXW x) (h2 x) (abs_nonneg _) hw
      have h5 : W x * 2 ≤ δ * W x ^ 2 + 1 / δ := by
        have : δ * W x ^ 2 + 1 / δ - W x * 2 = (δ * W x - 1) ^ 2 / δ := by
          field_simp
          ring
        have := div_nonneg (sq_nonneg (δ * W x - 1)) hδ.le
        linarith
      have h6 := mul_le_mul_of_nonneg_right (h4.trans h5) hp
      have h7 : 0 ≤ 2 * τ * p + 2 * τ * (W x ^ 2 * p) := by positivity
      nlinarith
    · simp only [Set.indicator_of_notMem hx]
      have h4 : |X x| * |1 - F x ^ 2| ≤ W x * (2 * τ) :=
        mul_le_mul (hXW x) (h3 x hx) (abs_nonneg _) hw
      have h5 : W x * (2 * τ) ≤ 2 * τ * (1 + W x ^ 2) := by nlinarith [sq_nonneg (W x - 1)]
      have h6 := mul_le_mul_of_nonneg_right (h4.trans h5) hp
      have h7 : 0 ≤ δ * (W x ^ 2 * p) := by positivity
      nlinarith
  rw [mean_mulW, mean, mean, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => hs s).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  change 2 * τ * nSq v + (2 * τ + δ) * (mean v fun x => W x ^ 2) + _ ≤ _
  have h8 := mul_le_mul_of_nonneg_left hm (one_div_nonneg.2 hδ.le)
  rw [h1]
  have h9 : 1 / δ * τ = τ / δ := by ring
  linarith

/-! ## Second moments from exponential tails -/

/-- If `ρ ≥ 0` has integral `≤ C e^{-a/C}` over `{g > a}` for all `a ≥ 0`, then `g² ρ` is
integrable (layer cake formula). -/
theorem integrable_sq_mul_of_tail {ρ g : Pos k → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : 0 < C)
    (h : ∀ a : ℝ, 0 ≤ a → ∫ x in {x | a < g x}, ρ x ≤ C * Real.exp (-a / C)) :
    Integrable fun x => g x ^ 2 * ρ x := by
  have hρm : AEMeasurable fun x => ENNReal.ofReal (ρ x) := hρ.1.aemeasurable.ennreal_ofReal
  set ν : Measure (Pos k) := volume.withDensity fun x => ENNReal.ofReal (ρ x) with hν
  have hset : ∀ t : ℝ, MeasurableSet {x | t < g x} := fun t => measurableSet_lt measurable_const hg
  have hfin : ∫⁻ x, ENNReal.ofReal (g x ^ (2 : ℝ)) ∂ν < ⊤ := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ hg0) hg.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hI : IntegrableOn (fun t : ℝ => C * (t * Real.exp (-(1 / C) * t))) (Set.Ioi 0) := by
      have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos
        (by positivity : 0 < 1 / C)
      simp only [Real.rpow_one] at h1
      exact h1.const_mul C
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) hI.lintegral_lt_top
    have ht0 : (0 : ℝ) < t := ht
    have h1 : ν {x | t < g x} ≤ ENNReal.ofReal (C * Real.exp (-t / C)) := by
      rw [hν, withDensity_apply _ (hset t),
        ← ofReal_integral_eq_lintegral_ofReal hρ.integrableOn (ae_of_all _ hρ0)]
      exact ENNReal.ofReal_le_ofReal (h t ht0.le)
    refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, show -t / C = -(1 / C) * t by ring]
    ring
  rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hρm
    (hg.pow_const _).ennreal_ofReal.aemeasurable] at hfin
  refine ⟨(hg.pow_const _).aestronglyMeasurable.mul hρ.1, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hρ0 x), Real.rpow_two,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ0 x)), mul_comm]

/-- `∑_j |x_j|`. -/
noncomputable def sumNorm (x : Pos k) : ℝ := ∑ j, ‖x j‖

/-- **Second moment.**  If the mass of `v` outside the ball of radius `a + r₀` is at most
`C e^{-a/C}` for all `a ≥ 0`, then `(∑_j |x_j|)² |v|²` is integrable. -/
theorem integrable_sumNorm_sq {v : Wavefn k} (hv : L2 v) {C r₀ : ℝ} (hC : 0 < C) (hr : 0 ≤ r₀)
    (h : ∀ a : ℝ, 0 ≤ a → mass v (a + r₀) ≤ C * Real.exp (-a / C)) (s : Spin k) :
    Integrable fun x => sumNorm x ^ 2 * ‖v s x‖ ^ 2 := by
  have hi := integrable_sq hv
  have hm : Measurable (sumNorm : Pos k → ℝ) := by unfold sumNorm; fun_prop
  have hg : Measurable fun x : Pos k => max 0 (sumNorm x / k - r₀) := by fun_prop
  have h1 := integrable_sq_mul_of_tail (hi s) (fun x => sq_nonneg _) hg
    (fun x => le_max_left _ _) hC fun a ha => by
      refine (setIntegral_mono_set (hi s).integrableOn (ae_of_all _ fun x => sq_nonneg _)
        (ae_of_all _ fun x hx => ?_)).trans ((Finset.single_le_sum
          (f := fun s => ∫ x in out k (a + r₀), ‖v s x‖ ^ 2)
          (fun s _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ s)).trans (h a ha))
      have hx1 : a < sumNorm x / k - r₀ :=
        (lt_max_iff.1 (show a < max 0 (sumNorm x / k - r₀) from hx)).resolve_left ha.not_gt
      by_contra hj
      have hj' : ∀ j, ‖x j‖ ≤ a + r₀ := fun j => not_lt.1 fun h => hj ⟨j, h⟩
      have h2 : sumNorm x ≤ k * (a + r₀) := by
        rw [← nsmul_eq_mul]
        exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hj' j).trans (by simp)
      have h3 : sumNorm x / k ≤ a + r₀ :=
        div_le_of_le_mul₀ (Nat.cast_nonneg k) (by positivity) (by linarith)
      linarith
  refine ((h1.const_mul (2 * k ^ 2)).add ((hi s).const_mul (2 * k ^ 2 * r₀ ^ 2))).mono'
    ((hm.pow_const 2).aestronglyMeasurable.mul (hi s).1) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  set G : ℝ := max 0 (sumNorm x / k - r₀) with hG
  have hG0 : 0 ≤ G := le_max_left _ _
  have hW0 : 0 ≤ sumNorm x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : sumNorm x ≤ k * (G + r₀) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [sumNorm]
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [mul_comm, ← div_le_iff₀ hk']
      linarith [le_max_right 0 (sumNorm x / k - r₀)]
  have h3 : sumNorm x ^ 2 ≤ 2 * k ^ 2 * G ^ 2 + 2 * k ^ 2 * r₀ ^ 2 := by
    refine (pow_le_pow_left₀ hW0 h2 2).trans ?_
    nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (G - r₀))]
  refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v s x‖)).trans (le_of_eq ?_)
  ring

end D69N.M2a
