/-
D69N formalization, the route to `WitnessHartree`: node M8 of `BLUEPRINT.md`, the branch inequality
for the pieces of `H¹` states.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.ArrayLower
public import D69N.Route.BranchInequality
public import D69N.Route.CoreDensity
public import D69N.Route.CoreEnergy
public import D69N.Route.FieldTerms
public import D69N.Route.NeutralPairs
public import D69N.Route.StatementsStage2

/-!
# Node M8: the branch inequality for pieces of `H¹` states

`M8_BranchH1_holds`: the inequality M5 holds for the piece `Φ_lab = ∏_j χ_{lab j}(x_j) Φ` of every
state `Φ ∈ H¹`, not only of smooth ones.

## Proof

* Let `Ψ_m ∈ C_c^∞` be antisymmetric with `Ψ_m → Φ` and `∂Ψ_m → ∂Φ` in `L²`
  (`exists_core_approx_eLpNorm`).  Their pieces `(Ψ_m)_lab` are branch functions with the exact
  supports (`isBranch_branch`), so M5 applies to them.  The piece `Φ_lab` is not mollified.
* The cut-off `X_lab` and its derivatives are bounded: `|X_lab| ≤ 1`, `|∂X_lab|² ≤ A₀/b²`
  (`M8.abs_wt_le`, `M8.abs_dwt_le`).  Hence `(Ψ_m)_lab → Φ_lab` and
  `∂(Ψ_m)_lab = X_lab ∂Ψ_m + ∂X_lab Ψ_m → X_lab ∂Φ + ∂X_lab Φ = ∂Φ_lab` in `L²`
  (`M8.tendsto_branch`, `M8.tendsto_partialDeriv_branch`).
* Both sides of M5 are continuous: the energy in `H¹` (`A10.tendsto_formOn`); the norm, the mean of
  the bounded debit and the excited mass in `L²` (`M8.tendsto_nSq`, `M8.tendsto_mean`,
  `M8.tendsto_excOn`).

## Lemmas for other files

* `M8.tendsto_mean`: `⟨F⟩_{J_m} → ⟨F⟩_J` for `0 ≤ F ≤ M` measurable and `J_m → J` in `L²`;
* `M8.tendsto_excOn`: `excOn u S` is continuous in `L²`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {n k r m : ℕ}

namespace M8

/-! ## Convergence in `L²` -/

/-- The product of a bounded measurable function and an `L²` function is in `L²`. -/
theorem memLp_mul {c : Pos n → ℂ} (hc : AEStronglyMeasurable c volume) {M : ℝ}
    (hM : ∀ x, ‖c x‖ ≤ M) {f : Pos n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x => c x * f x) 2 volume :=
  hf.of_le_mul (hc.mul hf.aestronglyMeasurable) (.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-- Multiplication by a bounded measurable function is continuous in `L²`. -/
theorem tendsto_mul {c : Pos n → ℂ} (hc : AEStronglyMeasurable c volume) {M : ℝ}
    (hM : ∀ x, ‖c x‖ ≤ M) {fm : ℕ → Pos n → ℂ} {f : Pos n → ℂ}
    (hfm : ∀ i, MemLp (fm i) 2 volume) (hf : MemLp f 2 volume)
    (h : Filter.Tendsto (fun i => eLpNorm (fm i - f) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i => eLpNorm ((fun x => c x * fm i x) - fun x => c x * f x) 2 volume)
      Filter.atTop (nhds 0) := by
  have h1 := ENNReal.Tendsto.const_mul h (a := ENNReal.ofReal M) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun i => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((memLp_mul hc hM (hfm i)).sub (memLp_mul hc hM hf)).aestronglyMeasurable
      (.of_forall fun x => ?_) 2
  simp only [Pi.sub_apply, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

variable {Jm : ℕ → Wavefn n} {J : Wavefn n}

/-- `J_m → J` in `L²` gives `‖J_m‖² → ‖J‖²`. -/
theorem tendsto_nSq (hs : ∀ i, L2 (Jm i)) (hJ : L2 J)
    (h : ∀ s, Filter.Tendsto (fun i => eLpNorm (Jm i s - J s) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i => nSq (Jm i)) Filter.atTop (nhds (nSq J)) :=
  tendsto_finsetSum _ fun s _ =>
    tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (fun i => hs i s) (hJ s) (h s)

/-- `J_m → J` in `L²` gives `‖J_m - J‖² → 0`. -/
theorem tendsto_nSq_sub (hs : ∀ i, L2 (Jm i)) (hJ : L2 J)
    (h : ∀ s, Filter.Tendsto (fun i => eLpNorm (Jm i s - J s) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i => nSq (fun s => Jm i s - J s)) Filter.atTop (nhds 0) := by
  have h1 := tendsto_nSq (J := fun _ => 0) (fun i s => (hs i s).sub (hJ s)) (fun _ => MemLp.zero)
    (fun s => by simpa only [sub_zero] using h s)
  simpa [nSq] using h1

/-- **Means of bounded functions are continuous in `L²`:** `⟨F⟩_{J_m} → ⟨F⟩_J` if `J_m → J` in
`L²` and `0 ≤ F ≤ M`. -/
theorem tendsto_mean (hs : ∀ i, L2 (Jm i)) (hJ : L2 J)
    (h : ∀ s, Filter.Tendsto (fun i => eLpNorm (Jm i s - J s) 2 volume) Filter.atTop (nhds 0))
    {F : Pos n → ℝ} (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x) {M : ℝ} (hM : ∀ x, F x ≤ M) :
    Filter.Tendsto (fun i => mean (Jm i) F) Filter.atTop (nhds (mean J F)) := by
  have hc : AEStronglyMeasurable (fun x => ((Real.sqrt (F x) : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp hF.sqrt).aestronglyMeasurable
  have hb : ∀ x, ‖((Real.sqrt (F x) : ℝ) : ℂ)‖ ≤ Real.sqrt M := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hM x)
  have he : ∀ f : Pos n → ℂ, ∫ x, F x * ‖f x‖ ^ 2
      = ∫ x, ‖((Real.sqrt (F x) : ℝ) : ℂ) * f x‖ ^ 2 := fun f => by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h0 x)]
  simp only [mean, he]
  exact tendsto_finsetSum _ fun s _ => tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    (fun i => memLp_mul hc hb (hs i s)) (memLp_mul hc hb (hJ s))
    (tendsto_mul hc hb (fun i => hs i s) (hJ s) (h s))

/-! ## Continuity of the excited mass -/

/-- `⟨u, f - g⟩ = ⟨u, f⟩ - ⟨u, g⟩` in `L²`. -/
theorem ovl_sub {u f g : Wavefn k} (hu : L2 u) (hf : L2 f) (hg : L2 g) :
    ovl u (fun s => f s - g s) = ovl u f - ovl u g := by
  have hi : ∀ {v : Wavefn k}, L2 v → ∀ s, Integrable fun x => conj (u s x) * v s x :=
    fun hv s => (hu s).star.integrable_mul (hv s)
  simp only [ovl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_sub (hi hf s) (hi hg s)]
  simp only [Pi.sub_apply, mul_sub]

/-- `z ↦ ⟨u, fibre⟩` is in `L²` for `u, J ∈ L²`. -/
theorem memLp_ovl_fibre (S : Finset (Fin n)) (h : S.card = k) {u : Wavefn k} (hu : L2 u)
    (hJ : L2 J) (t' : {j // j ∉ S} → Fin 2) :
    MemLp (fun z => ovl u (fibre S h J t' z)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_ovl_fibre S h hu hJ t')).2
    (integrable_norm_ovl_fibre_sq S h hu hJ t')

/-- `∫ dz |⟨u, fibre⟩|² ≤ ‖u‖² ‖J‖²`. -/
theorem integral_norm_ovl_fibre_sq_le (S : Finset (Fin n)) (h : S.card = k) {u : Wavefn k}
    (hu : L2 u) (hJ : L2 J) (t' : {j // j ∉ S} → Fin 2) :
    ∫ z, ‖ovl u (fibre S h J t' z)‖ ^ 2 ≤ nSq u * nSq J := by
  have h0 : ∀ v : Wavefn k, 0 ≤ nSq v := fun v =>
    Finset.sum_nonneg fun s _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨h1, h2⟩ := nSq_fibre S h hJ
  calc ∫ z, ‖ovl u (fibre S h J t' z)‖ ^ 2
      ≤ ∫ z, nSq u * nSq (fibre S h J t' z) := by
        refine integral_mono_ae (integrable_norm_ovl_fibre_sq S h hu hJ t')
          ((h1 t').const_mul _) ?_
        filter_upwards [ae_l2_fibre S h hJ t'] with z hz
        exact norm_ovl_sq_le hu hz
    _ = nSq u * ∫ z, nSq (fibre S h J t' z) := integral_const_mul _ _
    _ ≤ nSq u * nSq J := by
        refine mul_le_mul_of_nonneg_left ?_ (h0 u)
        rw [h2]
        exact Finset.single_le_sum (f := fun t' => ∫ z, nSq (fibre S h J t' z))
          (fun _ _ => integral_nonneg fun _ => h0 _) (Finset.mem_univ t')

/-- The coefficients `z ↦ ⟨u, fibre⟩` converge in `L²` if `J_m → J` in `L²`. -/
theorem tendsto_ovl_fibre (S : Finset (Fin n)) (h : S.card = k) {u : Wavefn k} (hu : L2 u)
    (hs : ∀ i, L2 (Jm i)) (hJ : L2 J)
    (hc : ∀ s, Filter.Tendsto (fun i => eLpNorm (Jm i s - J s) 2 volume) Filter.atTop (nhds 0))
    (t' : {j // j ∉ S} → Fin 2) :
    Filter.Tendsto (fun i => ∫ z, ‖ovl u (fibre S h (Jm i) t' z)‖ ^ 2) Filter.atTop
      (nhds (∫ z, ‖ovl u (fibre S h J t' z)‖ ^ 2)) := by
  have hd : ∀ i, L2 (fun s => Jm i s - J s) := fun i s => (hs i s).sub (hJ s)
  have h1 : Filter.Tendsto (fun i => ENNReal.ofReal (Real.sqrt
      (nSq u * nSq (fun s => Jm i s - J s)))) Filter.atTop (nhds 0) := by
    have := ((tendsto_nSq_sub hs hJ hc).const_mul (nSq u)).sqrt
    rw [mul_zero, Real.sqrt_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    (fun i => memLp_ovl_fibre S h hu (hs i) t') (memLp_ovl_fibre S h hu hJ t')
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun i => ?_)
  have h2 : (fun z => ovl u (fibre S h (Jm i) t' z)) - (fun z => ovl u (fibre S h J t' z))
      =ᵐ[volume] fun z => ovl u (fibre S h (fun s => Jm i s - J s) t' z) := by
    filter_upwards [ae_l2_fibre S h (hs i) t', ae_l2_fibre S h hJ t'] with z h3 h4
    exact (ovl_sub hu h3 h4).symm
  have h5 := memLp_ovl_fibre S h hu (hd i) t'
  change eLpNorm _ 2 volume ≤ _
  rw [eLpNorm_congr_ae h2, ← ENNReal.ofReal_toReal h5.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rw [toReal_eLpNorm_two_sq h5]
  exact integral_norm_ovl_fibre_sq_le S h hu (hd i) t'

/-- **The excited mass is continuous in `L²`:** `excOn u S J_m → excOn u S J` if `J_m → J` in `L²`,
for functions `u_i ∈ L²` (no orthonormality is used). -/
theorem tendsto_excOn (S : Finset (Fin n)) (h : S.card = k) {u : Fin r → Wavefn k}
    (hu : ∀ i, L2 (u i)) (hs : ∀ i, L2 (Jm i)) (hJ : L2 J)
    (hc : ∀ s, Filter.Tendsto (fun i => eLpNorm (Jm i s - J s) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i => excOn u S h (Jm i)) Filter.atTop (nhds (excOn u S h J)) := by
  simp only [excOn_eq S h hu hJ, fun i => excOn_eq S h hu (hs i)]
  exact (tendsto_nSq hs hJ hc).sub (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun t' _ =>
    tendsto_ovl_fibre S h (hu i) hs hJ hc t')

/-! ## The pieces converge in `H¹` -/

section Pieces

variable {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}

/-- `|X_lab| ≤ 1`. -/
theorem abs_wt_le (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (x : Pos n) :
    |A4.wt χ lab x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← A4.sum_wt_sq hχ x]
  exact Finset.single_le_sum (f := fun lab => A4.wt χ lab x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ lab)

/-- `|∂X_lab| ≤ (A₀/b²)^{1/2}`. -/
theorem abs_dwt_le (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) (x : Pos n) : |A4.dwt χ lab j a x| ≤ Real.sqrt (A₀ / b ^ 2) := by
  refine Real.abs_le_sqrt ?_
  calc A4.dwt χ lab j a x ^ 2 ≤ ∑ lab : Fin n → Option (Fin m), A4.dwt χ lab j a x ^ 2 :=
        Finset.single_le_sum (f := fun lab => A4.dwt χ lab j a x ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ lab)
    _ = ∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2 := A4.sum_dwt_sq hχ j a x
    _ ≤ ∑ o, ‖fderiv ℝ (χ o) (x j)‖ ^ 2 := Finset.sum_le_sum fun o _ => by
        rw [← A4.sum_apply_sq]
        exact Finset.single_le_sum
          (f := fun a => fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    _ ≤ A₀ / b ^ 2 := hχ.grad_le (x j)

/-- `∂X_lab` is continuous. -/
theorem continuous_dwt (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) : Continuous (A4.dwt χ lab j a) := by
  refine continuous_finsetProd _ fun l _ => ?_
  split_ifs
  · exact (((hχ.smooth (lab l)).continuous_fderiv (by simp)).comp (continuous_apply l)).clm_apply
      continuous_const
  · exact (hχ.smooth (lab l)).continuous.comp (continuous_apply l)

/-- `X_lab` as a complex function: measurable. -/
theorem aesm_wt (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) :
    AEStronglyMeasurable (fun x : Pos n => (A4.wt χ lab x : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (A4.contDiff_wt hχ.smooth lab).continuous).aestronglyMeasurable

/-- `∂X_lab` as a complex function: measurable. -/
theorem aesm_dwt (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) : AEStronglyMeasurable (fun x : Pos n => (A4.dwt χ lab j a x : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (continuous_dwt hχ lab j a)).aestronglyMeasurable

theorem norm_wt_le (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (x : Pos n) :
    ‖(A4.wt χ lab x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact abs_wt_le hχ lab x

theorem norm_dwt_le (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) (x : Pos n) : ‖(A4.dwt χ lab j a x : ℂ)‖ ≤ Real.sqrt (A₀ / b ^ 2) := by
  rw [Complex.norm_real]
  exact abs_dwt_le hχ lab j a x

/-- The pieces converge in `L²` if the functions do. -/
theorem tendsto_branch (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m))
    (hs : ∀ i, L2 (Jm i)) (hJ : L2 J)
    (h : ∀ s, Filter.Tendsto (fun i => eLpNorm (Jm i s - J s) 2 volume) Filter.atTop (nhds 0))
    (s : Spin n) :
    Filter.Tendsto (fun i => eLpNorm (branch χ lab (Jm i) s - branch χ lab J s) 2 volume)
      Filter.atTop (nhds 0) :=
  tendsto_mul (aesm_wt hχ lab) (norm_wt_le hχ lab) (fun i => hs i s) (hJ s) (h s)

/-- **The weak gradient of a piece:** `∂Φ_lab = X_lab ∂Φ + ∂X_lab Φ`, for every weak gradient of
`Φ_lab` in `L²`. -/
theorem grad_ae_eq (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (Φ : H1State n)
    {s : Spin n} {f : H1Fun n} (hf : f.ψ = branch χ lab Φ.ψ s) (j : Fin n) (a : Fin 3) :
    f.grad j a =ᵐ[volume] fun x =>
      (A4.wt χ lab x : ℂ) * Φ.grad j a s x + (A4.dwt χ lab j a x : ℂ) * Φ.ψ s x := by
  have h1 := (Φ.weak j a s).smooth_mul (fun x => (A4.wt χ lab x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (A4.contDiff_wt hχ.smooth lab))
    ((Φ.ψ_memLp s).locallyIntegrable one_le_two) ((Φ.grad_memLp j a s).locallyIntegrable one_le_two)
  simp only [A4.partialDeriv_wt hχ.smooth] at h1
  have h2 := f.weak j a
  rw [hf] at h2
  exact h2.ae_eq h1 ((f.grad_memLp j a).locallyIntegrable one_le_two)
    (((memLp_mul (aesm_wt hχ lab) (norm_wt_le hχ lab) (Φ.grad_memLp j a s)).add
      (memLp_mul (aesm_dwt hχ lab j a) (norm_dwt_le hχ lab j a)
        (Φ.ψ_memLp s))).locallyIntegrable one_le_two)

/-- The gradients of the pieces converge in `L²` if `Ψ_m → Φ` in `H¹`. -/
theorem tendsto_partialDeriv_branch (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m))
    (Φ : H1State n) (hs : ∀ i, Smooth (Jm i))
    (h : ∀ s, Filter.Tendsto (fun i => eLpNorm (Jm i s - Φ.ψ s) 2 volume) Filter.atTop (nhds 0))
    (hg : ∀ j a s, Filter.Tendsto (fun i => eLpNorm (partialDeriv (Jm i s) j a - Φ.grad j a s) 2
      volume) Filter.atTop (nhds 0))
    {s : Spin n} {f : H1Fun n} (hf : f.ψ = branch χ lab Φ.ψ s) (j : Fin n) (a : Fin 3) :
    Filter.Tendsto (fun i => eLpNorm (partialDeriv (branch χ lab (Jm i) s) j a - f.grad j a) 2
      volume) Filter.atTop (nhds 0) := by
  have h1 := tendsto_mul (aesm_wt hχ lab) (norm_wt_le hχ lab)
    (fun i => ((hs i s).partialDeriv j a).memLp_two) (Φ.grad_memLp j a s) (hg j a s)
  have h2 := tendsto_mul (aesm_dwt hχ lab j a) (norm_dwt_le hχ lab j a)
    (fun i => (hs i s).memLp_two) (Φ.ψ_memLp s) (h s)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun i => ?_
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le one_le_two)
  filter_upwards [grad_ae_eq hχ lab Φ hf j a] with x hx
  simp only [Pi.sub_apply, Pi.add_apply, hx, partialDeriv_branch hχ lab (hs i)]
  ring

/-- The debit of all electrons is measurable, nonnegative and bounded. -/
theorem sum_debit_bounds (hχ : IsPartition A₀ b y χ) :
    (Measurable fun x : Pos n => ∑ j, debit χ (x j)) ∧
      (∀ x : Pos n, 0 ≤ ∑ j, debit χ (x j)) ∧
      ∀ x : Pos n, ∑ j, debit χ (x j) ≤ ∑ _j : Fin n, 1 / 2 * (A₀ / b ^ 2) := by
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · exact (continuous_finsetSum _ fun j _ =>
      (A4.continuous_debit hχ).comp (continuous_apply j)).measurable
  · refine Finset.sum_nonneg fun j _ => ?_
    unfold debit
    positivity
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hχ.grad_le (x j)) (by norm_num)

end Pieces

/-! ## The node, from M5 -/

/-- **M8 from M5.**  Both sides of the branch inequality for the pieces of the core approximants
converge to the two sides for the piece of the `H¹` state. -/
theorem of_M5 (h5 : M5_BranchInequality) : M8_BranchH1 := by
  intro q hq
  obtain ⟨C, c₁, hC, hc, h5⟩ := h5 q hq
  refine ⟨C, c₁, hC, hc, fun A b η d row μ w χ h n lab Φ J hJ => ?_⟩
  obtain ⟨Ψ, hs, ha, hΨ, hg⟩ := exists_core_approx_eLpNorm Φ
  have hs' : ∀ i, Smooth (branch χ lab (Ψ i)) := fun i => smooth_branch h.part (hs i) lab
  have hJ' : ∀ s, (J s).ψ = branch χ lab Φ.ψ s := fun s => funext (hJ s)
  have hL : L2 (branch χ lab Φ.ψ) := fun s => hJ' s ▸ (J s).ψ_memLp
  have t0 := tendsto_branch h.part lab (fun i => Smooth.l2 (hs i)) Φ.ψ_memLp hΨ
  have t1 := tendsto_nSq (fun i => (hs' i).l2) hL t0
  obtain ⟨d1, d2, d3⟩ := sum_debit_bounds (n := n) h.part
  have t2 := tendsto_mean (fun i => (hs' i).l2) hL t0 d1 d2 d3
  have t3 : Filter.Tendsto (fun i => A.excBr lab (branch χ lab (Ψ i))) Filter.atTop
      (nhds (A.excBr lab (branch χ lab Φ.ψ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · exact tendsto_excOn _ hi (h.ok.cell i).frame.1 (fun i => (hs' i).l2) hL t0
    · exact tendsto_const_nhds
  have t4 := A10.tendsto_formOn (J := J) hs' (fun s => by simpa only [hJ' s] using t0 s)
    (fun s j a => tendsto_partialDeriv_branch h.part lab Φ hs hΨ hg (hJ' s) j a) A.tot Finset.univ
  have e4 : 1 / 2 * (∑ s, ∑ j, ∑ a, ∫ x, ‖(J s).grad j a x‖ ^ 2)
      + ∑ s, ∫ x, coulOn A.tot Finset.univ x * ‖(J s).ψ x‖ ^ 2
      = ∑ s, sform (coulOn A.tot Finset.univ) (J s) := by
    simp only [sform, Finset.sum_add_distrib, Finset.mul_sum]
  rw [e4] at t4
  refine le_of_tendsto_of_tendsto
    ((t1.const_mul _).add ((t3.add (t1.const_mul _)).const_mul c₁))
    ((t4.sub t2).add (t1.const_mul _)) (.of_forall fun i => ?_)
  exact h5 A b η d row μ w χ h n lab _
    (isBranch_branch h.part (hs i) (antisymm_iff_forall_perm.2 (ha i)) lab)

end M8

/-- **Node M8, the branch inequality for pieces of `H¹` states.**  For every admissible `Quality`
there are `C ≥ 1` and `c₁ > 0` such that under `ArrayHyp`, for every antisymmetric state `Φ ∈ H¹` of
`n` electrons and every labelling, the piece `Φ_lab = ∏_j χ_{lab j}(x_j) Φ` satisfies
`form_{tot}(Φ_lab) - ⟨∑_j debit⟩ + μ (n - Z) ‖Φ_lab‖²
  ≥ (W - C m (b⁴ row² + η)) ‖Φ_lab‖² + c₁ (∑ exc_i + M_lab ‖Φ_lab‖²)`. -/
theorem M8_BranchH1_holds : M8_BranchH1 :=
  M8.of_M5 (M5_BranchInequality_of M3_NeutralPairs_holds M4_FieldTerms_holds)

end D69N
