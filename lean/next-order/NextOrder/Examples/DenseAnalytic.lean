module

public import NextOrder.Defs
public import NextOrder.Locality.StatementLink

/-!
# Real analytic periodic densities are dense (node X19)

`dense_analytic`: in the space `PeriodicDensity d Λ` of all smooth positive `Λℤ^d`-periodic
functions, with the topology of the seminorms `sup_x |D^k ρ(x)|`, the real analytic functions are
dense.

*Proof.*  Let `c(y) = ∏_i (1 + cos(2π y_i/Λ))/2` and let `ν_m` be the probability measure on the
cell `Q = [-Λ/2,Λ/2)^d` with the density `c^{m+1}/∫_Q c^{m+1}`.  Put `ρ_m(x) = ∫ ρ(x+y) dν_m(y)`.

* `ρ_m` is positive and periodic.
* `ρ_m` is analytic: by periodicity `ρ_m(x)` is a multiple of `∫_Q ρ(u) c(u-x)^{m+1} du`, and
  `cos(a-b) = cos a cos b + sin a sin b` (`analytic_integral_kernel`).
* `sup_x |D^k(ρ_m-ρ)(x)| ≤ C_k ∫ |y| dν_m(y)` (`exists_bound_average`), because the average commutes
  with derivatives.
* `∫ |y| dν_m(y) → 0`, since `c` has its only maximum in the closed cell at `0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Ex

namespace PeriodicAverage

variable {d : ℕ}

/-! ## Averages of periodic functions -/

section Average

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous periodic function is bounded. -/
theorem exists_bound_of_periodic {Λ : ℝ} (hΛ : 0 < Λ) {g : Pos d → E} (hg : Continuous g)
    (hp : ∀ (k : Fin d → ℤ) x, g (x + latticeVec Λ k) = g x) : ∃ C, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Loc.isBounded_geomCell (d := d)
    Λ).isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have h1 : ∀ x, ‖g x‖ ≤ C := fun x => by
    obtain ⟨k, hk, -⟩ := (Loc.isTiling_geomCell (d := d) hΛ).existsUnique x
    rw [← hp k x]
    exact hC _ (subset_closure hk)
  exact ⟨C, (norm_nonneg _).trans (h1 0), h1⟩

/-- The derivative of a periodic function is periodic. -/
theorem fderiv_periodic {Λ : ℝ} {g : Pos d → E}
    (hp : ∀ (k : Fin d → ℤ) x, g (x + latticeVec Λ k) = g x) (k : Fin d → ℤ) (x : Pos d) :
    fderiv ℝ g (x + latticeVec Λ k) = fderiv ℝ g x := by
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext (hp k)

/-- Averages may be differentiated under the integral. -/
theorem hasFDerivAt_average {ν : Measure (Pos d)} [IsProbabilityMeasure ν] {g : Pos d → E}
    (hg : ContDiff ℝ 1 g) {C C' : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (hC' : ∀ x, ‖fderiv ℝ g x‖ ≤ C')
    (x : Pos d) :
    HasFDerivAt (fun x => ∫ y, g (x + y) ∂ν) (∫ y, fderiv ℝ g (x + y) ∂ν) x := by
  have hc := hg.continuous
  have hc' := hg.continuous_fderiv one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x y => g (x + y))
    (F' := fun x y => fderiv ℝ g (x + y)) (bound := fun _ => C') (s := univ) univ_mem ?_ ?_ ?_ ?_
    (integrable_const _) ?_
  · exact .of_forall fun x => (by fun_prop : Continuous fun y => g (x + y)).aestronglyMeasurable
  · exact .of_bound (by fun_prop : Continuous fun y => g (x + y)).aestronglyMeasurable C
      (.of_forall fun y => hC _)
  · exact (by fun_prop : Continuous fun y => fderiv ℝ g (x + y)).aestronglyMeasurable
  · exact .of_forall fun y x _ => hC' _
  · refine .of_forall fun y x _ => ?_
    have h := (hg.differentiable one_ne_zero (x + y)).hasFDerivAt
    exact (hasFDerivAt_comp_add_right y).2 h

/-- The average over small translations is close to the function, with all derivatives. -/
theorem exists_bound_average {Λ : ℝ} (hΛ : 0 < Λ) (k : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : Pos d → E},
      ContDiff ℝ ∞ g → (∀ (k : Fin d → ℤ) x, g (x + latticeVec Λ k) = g x) →
      ∃ C, 0 ≤ C ∧ ∀ (ν : Measure (Pos d)) [IsProbabilityMeasure ν],
        Integrable (fun y : Pos d => ‖y‖) ν → ∀ x,
          ‖iteratedFDeriv ℝ k (fun x => ∫ y, g (x + y) ∂ν - g x) x‖ ≤ C * ∫ y, ‖y‖ ∂ν := by
  induction k with
  | zero =>
    intro E _ _ _ g hg hp
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    obtain ⟨C, h0, hC⟩ := exists_bound_of_periodic hΛ (hg1.continuous_fderiv one_ne_zero)
      (fderiv_periodic hp)
    obtain ⟨B, -, hB⟩ := exists_bound_of_periodic hΛ hg.continuous hp
    refine ⟨C, h0, fun ν _ hν x => ?_⟩
    have hc := hg.continuous
    have hi : Integrable (fun y => g (x + y)) ν :=
      .of_bound (by fun_prop : Continuous fun y => g (x + y)).aestronglyMeasurable B
        (.of_forall fun y => hB _)
    rw [norm_iteratedFDeriv_zero]
    have e : ∫ y, g (x + y) ∂ν - g x = ∫ y, (g (x + y) - g x) ∂ν := by
      rw [integral_sub hi (integrable_const _)]
      simp
    rw [e, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hν.const_mul C) (.of_forall fun y => ?_)
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := g) (C := C) (x := x)
      (y := x + y) (fun z _ => hg1.differentiable one_ne_zero z) (fun z _ => hC z) (mem_univ _)
      (mem_univ _)
    simpa using h
  | succ k ih =>
    intro E _ _ _ g hg hp
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    obtain ⟨C', -, hC'⟩ := exists_bound_of_periodic hΛ (hg1.continuous_fderiv one_ne_zero)
      (fderiv_periodic hp)
    obtain ⟨B, -, hB⟩ := exists_bound_of_periodic hΛ hg.continuous hp
    obtain ⟨C, h0, hC⟩ := ih (g := fderiv ℝ g) (hg.fderiv_right (by simp)) (fderiv_periodic hp)
    refine ⟨C, h0, fun ν _ hν x => ?_⟩
    have e : fderiv ℝ (fun x => ∫ y, g (x + y) ∂ν - g x) =
        fun x => ∫ y, fderiv ℝ g (x + y) ∂ν - fderiv ℝ g x := funext fun x =>
      ((hasFDerivAt_average hg1 hB hC' x).sub
        (hg1.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [← norm_iteratedFDeriv_fderiv, e]
    exact hC ν hν x

end Average

/-! ## The kernel -/

/-- `(1 + cos(2πt/Λ))/2`. -/
def bump (Λ t : ℝ) : ℝ := (1 + Real.cos (2 * Real.pi / Λ * t)) / 2

/-- `∏_i (1 + cos(2π y_i/Λ))/2`. -/
def kernel (Λ : ℝ) (y : Pos d) : ℝ := ∏ i, bump Λ (y i)

theorem continuous_bump (Λ : ℝ) : Continuous (bump Λ) := by unfold bump; fun_prop

theorem continuous_kernel (Λ : ℝ) : Continuous (kernel (d := d) Λ) := by
  have := continuous_bump Λ
  unfold kernel
  fun_prop

theorem bump_nonneg (Λ t : ℝ) : 0 ≤ bump Λ t := by
  have := Real.neg_one_le_cos (2 * Real.pi / Λ * t)
  unfold bump; linarith

theorem bump_le_one (Λ t : ℝ) : bump Λ t ≤ 1 := by
  have := Real.cos_le_one (2 * Real.pi / Λ * t)
  unfold bump; linarith

theorem kernel_nonneg (Λ : ℝ) (y : Pos d) : 0 ≤ kernel Λ y :=
  Finset.prod_nonneg fun _ _ => bump_nonneg _ _

theorem kernel_zero (Λ : ℝ) : kernel Λ (0 : Pos d) = 1 := by simp [kernel, bump]

theorem bump_add {Λ : ℝ} (hΛ : 0 < Λ) (t : ℝ) (n : ℤ) : bump Λ (t + Λ * n) = bump Λ t := by
  have e : 2 * Real.pi / Λ * (t + Λ * n) = 2 * Real.pi / Λ * t + n * (2 * Real.pi) := by
    field_simp
  rw [bump, e, Real.cos_add_int_mul_two_pi, bump]

theorem kernel_add {Λ : ℝ} (hΛ : 0 < Λ) (y : Pos d) (k : Fin d → ℤ) :
    kernel Λ (y + latticeVec Λ k) = kernel Λ y :=
  Finset.prod_congr rfl fun i _ => bump_add hΛ (y i) (k i)

/-- The closed cell `[-Λ/2,Λ/2]^d`. -/
def closedCell (d : ℕ) (Λ : ℝ) : Set (Pos d) := {x | ∀ i, x i ∈ Icc (-Λ / 2) (Λ / 2)}

theorem cell_subset_closedCell (Λ : ℝ) : Loc.cell d Λ ⊆ closedCell d Λ :=
  fun _ hx i => Ico_subset_Icc_self (hx i)

theorem isCompact_closedCell (Λ : ℝ) : IsCompact (closedCell d Λ) := by
  have e : closedCell d Λ = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
      (Set.pi univ fun _ => Icc (-Λ / 2) (Λ / 2)) := by
    ext x; simp only [closedCell, mem_ofPred_eq, mem_preimage, mem_univ_pi]; rfl
  rw [e]
  exact ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage).2
    (isCompact_univ_pi fun _ => isCompact_Icc)

theorem ball_subset_cell' {Λ : ℝ} : Metric.ball (0 : Pos d) (Λ / 2) ⊆ Loc.cell d Λ := by
  intro x hx i
  have h1 := abs_lt.1 ((PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.1 hx))
  constructor <;> linarith [h1.1, h1.2]

/-- The kernel vanishes at the points of the closed cell that are not in the cell. -/
theorem kernel_eq_zero {Λ : ℝ} (hΛ : 0 < Λ) {y : Pos d} (hy : y ∈ closedCell d Λ \ Loc.cell d Λ) :
    kernel Λ y = 0 := by
  obtain ⟨h1, h2⟩ := hy
  simp only [Loc.cell, mem_ofPred_eq, not_forall] at h2
  obtain ⟨i, hi⟩ := h2
  have h3 : y i = Λ / 2 := by
    have := h1 i
    by_contra h
    exact hi ⟨this.1, lt_of_le_of_ne this.2 h⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have e : 2 * Real.pi / Λ * (Λ / 2) = Real.pi := by field_simp
  rw [h3, bump, e, Real.cos_pi]
  norm_num

/-- The only maximum of the kernel in the closed cell is at `0`. -/
theorem kernel_lt_one {Λ : ℝ} (hΛ : 0 < Λ) {y : Pos d} (hy : y ∈ closedCell d Λ) (h0 : y ≠ 0) :
    kernel Λ y < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by ext i; simpa using h i)
  have h1 : bump Λ (y i) < 1 := by
    have h2 := hy i
    have hp := Real.pi_pos
    have e : 2 * Real.pi / Λ * (Λ / 2) = Real.pi := by field_simp
    have hq : 0 < 2 * Real.pi / Λ := by positivity
    have h3 : 2 * Real.pi / Λ * y i ≤ Real.pi := by
      exact (mul_le_mul_of_nonneg_left h2.2 hq.le).trans_eq e
    have h4 : -Real.pi ≤ 2 * Real.pi / Λ * y i := by
      have := mul_le_mul_of_nonneg_left h2.1 hq.le
      have e' : 2 * Real.pi / Λ * (-Λ / 2) = -Real.pi := by field_simp
      linarith
    have h5 : Real.cos (2 * Real.pi / Λ * y i) ≠ 1 := fun h => by
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)] at h
      exact (mul_ne_zero hq.ne' hi) h
    have h6 := lt_of_le_of_ne (Real.cos_le_one _) h5
    unfold bump; linarith
  rw [kernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc bump Λ (y i) * ∏ j ∈ Finset.univ.erase i, bump Λ (y j) ≤ bump Λ (y i) * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => bump_nonneg _ _)
          fun _ _ => bump_le_one _ _) (bump_nonneg _ _)
    _ < 1 := by rwa [mul_one]

/-! ## Analyticity -/

/-- `x ↦ ∫_Q g(u) F(x,u) du` is analytic for every continuous `g`. -/
def IsAnalyticKernel (Q : Set (Pos d)) (F : Pos d → Pos d → ℝ) : Prop :=
  (∀ x, Continuous (F x)) ∧ ∀ g : Pos d → ℝ, Continuous g →
    AnalyticOnNhd ℝ (fun x => ∫ u in Q, g u * F x u) univ

/-- A coordinate is an analytic function. -/
theorem analyticAt_coord (i : Fin d) (x : Pos d) : AnalyticAt ℝ (fun x : Pos d => x i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt x

variable {Q : Set (Pos d)} {F : Pos d → Pos d → ℝ}

theorem isAnalyticKernel_one : IsAnalyticKernel Q fun _ _ => 1 :=
  ⟨fun _ => continuous_const, fun _ _ => analyticOnNhd_const⟩

theorem IsAnalyticKernel.mul_bump (hQ : Bornology.IsBounded Q) (hF : IsAnalyticKernel Q F) (Λ : ℝ)
    (i : Fin d) : IsAnalyticKernel Q fun x u => F x u * bump Λ (u i - x i) := by
  have hb := continuous_bump Λ
  refine ⟨fun x => (hF.1 x).mul (by fun_prop), fun g hg => ?_⟩
  set q := 2 * Real.pi / Λ
  have hi : ∀ f : Pos d → ℝ, Continuous f → IntegrableOn f Q := fun f hf =>
    (hf.continuousOn.integrableOn_compact hQ.isCompact_closure).mono_set subset_closure
  have e : (fun x => ∫ u in Q, g u * (F x u * bump Λ (u i - x i))) = fun x =>
      (∫ u in Q, g u * F x u) * (1 / 2) +
      ((∫ u in Q, (g u * Real.cos (q * u i)) * F x u) * (Real.cos (q * x i) / 2) +
      (∫ u in Q, (g u * Real.sin (q * u i)) * F x u) * (Real.sin (q * x i) / 2)) := by
    funext x
    have hx := hF.1 x
    rw [← integral_mul_const, ← integral_mul_const, ← integral_mul_const,
      ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have : Real.cos (q * (u i - x i)) =
        Real.cos (q * u i) * Real.cos (q * x i) + Real.sin (q * u i) * Real.sin (q * x i) := by
      rw [mul_sub, Real.cos_sub]
    simp only [bump]
    rw [this]
    ring
  rw [e]
  intro x _
  have hl : AnalyticAt ℝ (fun x : Pos d => q * x i) x := analyticAt_const.mul (analyticAt_coord i x)
  have h0 := hF.2 g hg x (mem_univ _)
  have h1 := hF.2 (fun u => g u * Real.cos (q * u i)) (by fun_prop) x (mem_univ _)
  have h2 := hF.2 (fun u => g u * Real.sin (q * u i)) (by fun_prop) x (mem_univ _)
  have hcos : AnalyticAt ℝ (fun x : Pos d => Real.cos (q * x i)) x :=
    AnalyticAt.comp (g := Real.cos) Real.analyticAt_cos hl
  have hsin : AnalyticAt ℝ (fun x : Pos d => Real.sin (q * x i)) x :=
    AnalyticAt.comp (g := Real.sin) Real.analyticAt_sin hl
  exact (h0.mul analyticAt_const).add ((h1.mul (hcos.div_const)).add (h2.mul (hsin.div_const)))

theorem IsAnalyticKernel.mul_kernel (hQ : Bornology.IsBounded Q) (hF : IsAnalyticKernel Q F)
    (Λ : ℝ) : IsAnalyticKernel Q fun x u => F x u * kernel Λ (u - x) := by
  have h : ∀ s : Finset (Fin d),
      IsAnalyticKernel Q fun x u => F x u * ∏ i ∈ s, bump Λ (u i - x i) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hF
    | insert i s hi ih =>
      have := ih.mul_bump hQ Λ i
      convert this using 3
      rw [Finset.prod_insert hi]
      ring
  exact h Finset.univ

theorem isAnalyticKernel_pow (hQ : Bornology.IsBounded Q) (Λ : ℝ) (n : ℕ) :
    IsAnalyticKernel Q fun x u => kernel Λ (u - x) ^ n := by
  induction n with
  | zero => simpa using isAnalyticKernel_one
  | succ n ih => simpa only [pow_succ] using ih.mul_kernel hQ Λ

theorem isBounded_cell (Λ : ℝ) : Bornology.IsBounded (Loc.cell d Λ) :=
  (isCompact_closedCell Λ).isBounded.subset (cell_subset_closedCell Λ)

/-- `x ↦ ∫_Q f(x+y) c(y)^n dy` is analytic, for a continuous periodic function `f ≥ 0`. -/
theorem analytic_integral_kernel {Λ : ℝ} (hΛ : 0 < Λ) {f : Pos d → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (hp : ∀ (k : Fin d → ℤ) x, f (x + latticeVec Λ k) = f x) (n : ℕ) :
    AnalyticOnNhd ℝ (fun x => ∫ y in Loc.cell d Λ, f (x + y) * kernel Λ y ^ n) univ := by
  have hk := continuous_kernel (d := d) Λ
  have e : (fun x => ∫ y in Loc.cell d Λ, f (x + y) * kernel Λ y ^ n) = fun x =>
      ∫ u in Loc.cell d Λ, f u * kernel Λ (u - x) ^ n := by
    funext x
    have hT := Loc.isTiling_latt (d := d) hΛ
    have hT' : Loc.IsTiling (Loc.latt (d := d) Λ) ((fun u => u - x) ⁻¹' Loc.cell d Λ) := by
      refine ⟨(measurable_sub_const x) hT.measurableSet, fun z => ?_, hT.finite⟩
      have h := hT.existsUnique (z - x)
      simpa only [mem_preimage, sub_add_eq_add_sub] using h
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => mul_nonneg (h0 _)
        (pow_nonneg (kernel_nonneg _ _) _)) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => mul_nonneg (h0 _)
        (pow_nonneg (kernel_nonneg _ _) _)) (by fun_prop)]
    congr 1
    rw [hT.setLIntegral_eq hT' (f := fun u => ENNReal.ofReal (f u * kernel Λ (u - x) ^ n))
      fun a => .of_forall fun u => ?_]
    · have h := (measurePreserving_sub_right (volume : Measure (Pos d))
        x).setLIntegral_comp_preimage_emb (measurableEmbedding_subRight x)
        (fun y => ENNReal.ofReal (f (x + y) * kernel Λ y ^ n)) (Loc.cell d Λ)
      simpa only [add_sub_cancel] using h.symm
    · simp only [← Loc.latticeVec_eq]
      rw [hp, add_sub_right_comm, kernel_add hΛ]
  rw [e]
  exact (isAnalyticKernel_pow (isBounded_cell Λ) Λ n).2 f hf

/-! ## The measures `ν_m` -/

/-- `∫_Q c^n`. -/
def kernelMass (d : ℕ) (Λ : ℝ) (n : ℕ) : ℝ := ∫ y in Loc.cell d Λ, kernel Λ y ^ n

theorem integrableOn_cell {f : Pos d → ℝ} (hf : Continuous f) (Λ : ℝ) :
    IntegrableOn f (Loc.cell d Λ) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedCell Λ)).mono_set
    (cell_subset_closedCell Λ)

theorem kernelMass_pos {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) : 0 < kernelMass d Λ n := by
  have hk := continuous_kernel (d := d) Λ
  have hc : Continuous fun y : Pos d => kernel Λ y ^ n := by fun_prop
  rw [kernelMass, setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun y => pow_nonneg (kernel_nonneg _ _) _) (integrableOn_cell hc Λ)]
  have ho : IsOpen (Function.support (fun y : Pos d => kernel Λ y ^ n) ∩
      Metric.ball (0 : Pos d) (Λ / 2)) := hc.isOpen_support.inter Metric.isOpen_ball
  refine (ho.measure_pos volume ⟨0, ?_, Metric.mem_ball_self (by positivity)⟩).trans_le
    (measure_mono (inter_subset_inter_right _ ball_subset_cell'))
  simp [kernel_zero]

/-- The probability measure on the cell with the density `c^n/∫_Q c^n`. -/
def kernelMeasure (d : ℕ) (Λ : ℝ) (n : ℕ) : Measure (Pos d) :=
  (volume.restrict (Loc.cell d Λ)).withDensity fun y =>
    ENNReal.ofReal ((kernelMass d Λ n)⁻¹ * kernel Λ y ^ n)

theorem integral_kernelMeasure {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) (g : Pos d → ℝ) :
    ∫ y, g y ∂kernelMeasure d Λ n =
      (kernelMass d Λ n)⁻¹ * ∫ y in Loc.cell d Λ, g y * kernel Λ y ^ n := by
  have hk := continuous_kernel (d := d) Λ
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (kernelMass_pos hΛ n).le)
    (pow_nonneg (kernel_nonneg _ _) _))]
  ring

theorem isProbabilityMeasure_kernelMeasure {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) :
    IsProbabilityMeasure (kernelMeasure d Λ n) := by
  have hk := continuous_kernel (d := d) Λ
  have hc : Continuous fun y : Pos d => (kernelMass d Λ n)⁻¹ * kernel Λ y ^ n := by fun_prop
  refine ⟨?_⟩
  rw [kernelMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_cell hc Λ)
      (.of_forall fun y => mul_nonneg (inv_nonneg.2 (kernelMass_pos hΛ n).le)
        (pow_nonneg (kernel_nonneg _ _) _)), integral_const_mul, ← kernelMass,
    inv_mul_cancel₀ (kernelMass_pos hΛ n).ne', ENNReal.ofReal_one]

theorem ae_kernelMeasure (Λ : ℝ) (n : ℕ) : ∀ᵐ y ∂kernelMeasure d Λ n, y ∈ Loc.cell d Λ :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (Loc.measurableSet_cell Λ))

theorem integrable_kernelMeasure {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) {g : Pos d → ℝ}
    (hg : Continuous g) : Integrable g (kernelMeasure d Λ n) := by
  have := isProbabilityMeasure_kernelMeasure (d := d) hΛ n
  obtain ⟨C, hC⟩ := (isCompact_closedCell (d := d) Λ).exists_bound_of_continuousOn hg.continuousOn
  exact .of_bound hg.aestronglyMeasurable C ((ae_kernelMeasure Λ n).mono fun y hy =>
    hC y (cell_subset_closedCell Λ hy))

/-- The measures concentrate at `0`. -/
theorem tendsto_kernelMeasure {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun m : ℕ => ∫ y, ‖y‖ ∂kernelMeasure d Λ (m + 1)) atTop (𝓝 0) := by
  have hk := continuous_kernel (d := d) Λ
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := (volume : Measure (Pos d))) (x₀ := 0) (g := fun y : Pos d => ‖y‖)
    (isCompact_closedCell Λ) hk.continuousOn
    (fun y hy h0 => by rw [kernel_zero]; exact kernel_lt_one hΛ hy h0)
    (fun y _ => kernel_nonneg _ _) (by rw [kernel_zero]; exact one_pos)
    (subset_closure ((Metric.isOpen_ball.subset_interior_iff.2
      (ball_subset_cell'.trans (cell_subset_closedCell Λ)))
        (Metric.mem_ball_self (half_pos hΛ)))) continuous_norm.continuousOn
  simp only [norm_zero] at h
  refine (h.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
  have hz : ∀ y ∈ closedCell d Λ \ Loc.cell d Λ, kernel Λ y ^ (m + 1) = 0 := fun y hy => by
    rw [kernel_eq_zero hΛ hy, zero_pow (Nat.succ_ne_zero m)]
  have hm : MeasurableSet (closedCell d Λ) := (isCompact_closedCell Λ).measurableSet
  simp only [Function.comp_apply]
  rw [integral_kernelMeasure hΛ, kernelMass, smul_eq_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm (cell_subset_closedCell Λ) hz,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm (cell_subset_closedCell Λ)
      (fun y hy => by rw [hz y hy]; exact zero_mul _)]
  congr 1
  exact integral_congr_ae (.of_forall fun y => by simp [mul_comm])

/-! ## Density -/

/-- The average `ρ_m(x) = ∫ ρ(x+y) dν_m(y)`. -/
def smoothed (Λ : ℝ) (ρ : Pos d → ℝ) (m : ℕ) (x : Pos d) : ℝ :=
  ∫ y, ρ (x + y) ∂kernelMeasure d Λ (m + 1)

theorem analytic_smoothed {Λ : ℝ} {ρ : Pos d → ℝ} (hρ : InClass (.periodic Λ) ρ) (m : ℕ) :
    RealAnalytic (smoothed Λ ρ m) := by
  have hΛ : 0 < Λ := hρ.geom.1
  have e : smoothed Λ ρ m = fun x => (kernelMass d Λ (m + 1))⁻¹ *
      ∫ y in Loc.cell d Λ, ρ (x + y) * kernel Λ y ^ (m + 1) :=
    funext fun x => integral_kernelMeasure hΛ (m + 1) fun y => ρ (x + y)
  rw [RealAnalytic, e]
  exact analyticOnNhd_const.mul (analytic_integral_kernel hΛ hρ.smooth.continuous
    (fun x => (hρ.pos x).le) hρ.geom.2 (m + 1))

theorem inClass_smoothed {Λ : ℝ} {ρ : Pos d → ℝ} (hρ : InClass (.periodic Λ) ρ) (m : ℕ) :
    InClass (.periodic Λ) (smoothed Λ ρ m) := by
  have hΛ : 0 < Λ := hρ.geom.1
  have hc := hρ.smooth.continuous
  refine ⟨(analytic_smoothed hρ m).contDiff, fun x => ?_, hΛ, fun k x => ?_⟩
  · have := isProbabilityMeasure_kernelMeasure (d := d) hΛ (m + 1)
    have hx : Continuous fun y => ρ (x + y) := by fun_prop
    refine (integral_pos_iff_support_of_nonneg (fun y => (hρ.pos _).le)
      (integrable_kernelMeasure hΛ _ hx)).2 ?_
    have : Function.support (fun y => ρ (x + y)) = univ :=
      eq_univ_of_forall fun y => (hρ.pos _).ne'
    rw [this, measure_univ]
    exact one_pos
  · refine integral_congr_ae (.of_forall fun y => ?_)
    have := hρ.geom.2 k (x + y)
    simpa only [add_right_comm] using this

end PeriodicAverage

open PeriodicAverage in
set_option linter.unusedVariables false in
/-- X19.  The real analytic functions are dense in the space of all smooth positive periodic
functions, with the topology of uniform convergence of all derivatives.  The proof does not use
`hd`; the hypothesis belongs to the fixed form of the statement. -/
theorem dense_analytic {d : ℕ} (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 0 < Λ) :
    Dense {ρ : PeriodicDensity d Λ | RealAnalytic ρ.1} := by
  intro ρ
  let r : ℕ → PeriodicDensity d Λ := fun m => ⟨smoothed Λ ρ.1 m, inClass_smoothed ρ.2 m⟩
  refine mem_closure_of_tendsto (f := r) (b := atTop) ?_
    (.of_forall fun m => analytic_smoothed ρ.2 m)
  rw [nhds_iInf, tendsto_iInf]
  intro k
  rw [nhds_induced, tendsto_comap_iff]
  rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨C, -, hC⟩ := exists_bound_average hΛ k ρ.2.smooth ρ.2.geom.2
  have ht := (tendsto_kernelMeasure (d := d) hΛ).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with m hm x
  have := isProbabilityMeasure_kernelMeasure (d := d) hΛ (m + 1)
  refine lt_of_le_of_lt ?_ hm
  have h := hC (kernelMeasure d Λ (m + 1)) (integrable_kernelMeasure hΛ _ continuous_norm) x
  have e := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k) (x := x)
    ((inClass_smoothed ρ.2 m).smooth.contDiffAt.of_le (by exact_mod_cast le_top))
    (ρ.2.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [dist_comm, dist_eq_norm]
  refine le_trans (le_of_eq ?_) h
  exact congrArg norm e.symm

end NextOrder.Ex
