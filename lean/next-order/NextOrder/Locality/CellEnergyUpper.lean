module

public import NextOrder.Locality.CellEnergyLower
public import NextOrder.Locality.LocalLimit

/-!
# The energy per cell: from orbitals cut off by the cell to the integral over a cell

`S` commutes with the lattice, `(b_k)` is a basis of `L²(ℝ^d)`.  If `J = ∑_k ∫ |∇(S 1_Q b_k)|²` is
finite, then `S u` is locally in `H¹` for every `u`, and `∑_n ∫_Q |∇(S u_n)|² ≤ J` for orthonormal
`u_n`.  With `CellEnergyLower.lean` the two readings of the energy per cell agree (`cellEnergy_eq`).

The gradient of `S u` is the limit in `L²_loc` of the gradients of the functions `1(|p| ≤ 2πm) S u`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

/-! ## Momentum cutoffs -/

/-- The indicator function of the momenta `|ξ| ≤ m`. -/
def pmSymbol (d m : ℕ) : Pos d → ℂ := (Metric.closedBall (0 : Pos d) m).indicator fun _ => 1

/-- The symbol `2πi ξ_j` of `∂_j`, cut off at `|ξ| ≤ m`. -/
def dmSymbol (d m : ℕ) (j : Fin d) : Pos d → ℂ := (Metric.closedBall (0 : Pos d) m).indicator
  fun ξ => 2 * Real.pi * Complex.I * (inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ)

/-- The momentum cutoff. -/
def pm (d m : ℕ) : L2 d →L[ℂ] L2 d := fourierMul (pmSymbol d m)

/-- The bounded operator `∂_j 1(|ξ| ≤ m)`. -/
def dm (m : ℕ) (j : Fin d) : L2 d →L[ℂ] L2 d := fourierMul (dmSymbol d m j)

theorem memLp_pmSymbol (d m : ℕ) : MemLp (pmSymbol d m) ∞ (volume : Measure (Pos d)) :=
  memLp_top_indicator Metric.isClosed_closedBall.measurableSet

theorem memLp_dmSymbol (m : ℕ) (j : Fin d) :
    MemLp (dmSymbol d m j) ∞ (volume : Measure (Pos d)) := by
  refine memLp_top_of_bound (((by fun_prop : Continuous fun ξ : Pos d =>
    (2 * Real.pi * Complex.I * (inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ) :
      ℂ)).aestronglyMeasurable).indicator Metric.isClosed_closedBall.measurableSet)
    (2 * Real.pi * m) (.of_forall fun ξ => ?_)
  by_cases h : ξ ∈ Metric.closedBall (0 : Pos d) m
  · rw [dmSymbol, indicator_of_mem h]
    have h1 := abs_real_inner_le_norm ξ (EuclideanSpace.single j (1 : ℝ))
    have h2 : ‖ξ‖ ≤ m := by simpa using h
    rw [show ‖(EuclideanSpace.single j (1 : ℝ) : Pos d)‖ = 1 by simp, mul_one] at h1
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    gcongr
    exact h1.trans h2
  · rw [dmSymbol, indicator_of_notMem h, norm_zero]; positivity

theorem dm_shift (m : ℕ) (j : Fin d) (a : Pos d) (f : L2 d) :
    dm m j (Kinetic.shift a f) = Kinetic.shift a (dm m j f) := (shift_fourierMul _ _ _).symm

/-- `∂_j 1(|ξ| ≤ m) f` is the weak derivative of `1(|ξ| ≤ m) f`. -/
theorem hasWeakDeriv_dm (m : ℕ) (j : Fin d) (f : L2 d) :
    HasWeakDeriv (pm d m f : Pos d → ℂ) (dm m j f) (EuclideanSpace.single j 1) := by
  rw [hasWeakDeriv_iff_fourier]
  filter_upwards [fourier_fourierMul_ae (memLp_pmSymbol d m) f,
    fourier_fourierMul_ae (memLp_dmSymbol m j) f] with ξ h1 h2
  rw [pm, dm, h1, h2]
  by_cases h : ξ ∈ Metric.closedBall (0 : Pos d) m
  · simp [pmSymbol, dmSymbol, indicator_of_mem h]
  · simp [pmSymbol, dmSymbol, indicator_of_notMem h]

/-- On `H¹` the operator `∂_j 1(|ξ| ≤ m)` is the momentum cutoff of the weak derivative. -/
theorem dm_eq_pm {f g : L2 d} {j : Fin d}
    (h : HasWeakDeriv (f : Pos d → ℂ) g (EuclideanSpace.single j 1)) (m : ℕ) :
    dm m j f = pm d m g := by
  refine fourier_injective (Lp.ext ?_)
  filter_upwards [fourier_fourierMul_ae (memLp_pmSymbol d m) g,
    fourier_fourierMul_ae (memLp_dmSymbol m j) f, (hasWeakDeriv_iff_fourier f g _).1 h]
    with ξ h1 h2 h3
  rw [pm, dm, h1, h2, h3]
  by_cases h : ξ ∈ Metric.closedBall (0 : Pos d) m
  · simp [pmSymbol, dmSymbol, indicator_of_mem h]
  · simp [pmSymbol, dmSymbol, indicator_of_notMem h]

theorem norm_pm_le (m : ℕ) : ‖pm d m‖ ≤ 1 :=
  norm_fourierMul_le zero_le_one (.of_forall fun ξ => by
    by_cases h : ξ ∈ Metric.closedBall (0 : Pos d) m
    · simp [pmSymbol, indicator_of_mem h]
    · simp [pmSymbol, indicator_of_notMem h])

theorem enorm_pm_le (m : ℕ) (f : L2 d) : ‖pm d m f‖ₑ ≤ ‖f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (((pm d m).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_pm_le m)))

theorem enorm_pm_sub (m : ℕ) (f : L2 d) : ‖pm d m f - f‖ₑ ^ 2 =
    ∫⁻ ξ, (Metric.closedBall (0 : Pos d) m)ᶜ.indicator (fun ξ => ‖(𝓕 f : L2 d) ξ‖ₑ ^ 2) ξ := by
  have h1 : ‖pm d m f - f‖ₑ = ‖(𝓕 (pm d m f - f) : L2 d)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [h1, FourierTransform.fourier_sub, lp_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_fourierMul_ae (memLp_pmSymbol d m) f,
    Lp.coeFn_sub (𝓕 (pm d m f) : L2 d) (𝓕 f)] with ξ h2 h3
  rw [h3, Pi.sub_apply, pm, h2]
  by_cases h : ξ ∈ Metric.closedBall (0 : Pos d) m
  · rw [indicator_of_notMem (not_not.2 h)]; simp [pmSymbol, indicator_of_mem h]
  · rw [indicator_of_mem (show ξ ∈ (Metric.closedBall (0 : Pos d) m)ᶜ from h)]
    simp [pmSymbol, indicator_of_notMem h]

/-- The momentum cutoffs converge to the identity, uniformly in square summable families. -/
theorem tendsto_tsum_pm_sub {κ : Type} [Countable κ] {g : κ → L2 d} (hg : ∑' k, ‖g k‖ₑ ^ 2 ≠ ⊤) :
    Tendsto (fun m => ∑' k, ‖pm d m (g k) - g k‖ₑ ^ 2) atTop (𝓝 0) := by
  set F : Pos d → ℝ≥0∞ := fun ξ => ∑' k, ‖(𝓕 (g k) : L2 d) ξ‖ₑ ^ 2 with hF
  have mk : ∀ k, AEMeasurable fun ξ => ‖(𝓕 (g k) : L2 d) ξ‖ₑ ^ 2 := fun k => aemeasurable_enorm_sq _
  have hFm : AEMeasurable F := AEMeasurable.tsum mk
  have hFi : ∫⁻ ξ, F ξ ≠ ⊤ := by
    rw [hF, lintegral_tsum mk]
    simp_rw [← lp_enorm_sq]
    convert hg using 4 with k
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  have e : ∀ m : ℕ, ∑' k, ‖pm d m (g k) - g k‖ₑ ^ 2 =
      ∫⁻ ξ, (Metric.closedBall (0 : Pos d) m)ᶜ.indicator F ξ := fun m => by
    simp_rw [enorm_pm_sub]
    rw [← lintegral_tsum fun k => (mk k).indicator Metric.isClosed_closedBall.measurableSet.compl]
    refine lintegral_congr fun ξ => ?_
    by_cases h : ξ ∈ (Metric.closedBall (0 : Pos d) m)ᶜ
    · simp only [indicator_of_mem h, hF]
    · simp only [indicator_of_notMem h, tsum_zero]
  simp_rw [e]
  rw [← lintegral_zero (α := Pos d) (μ := volume)]
  refine tendsto_lintegral_of_dominated_convergence' F
    (fun m => hFm.indicator Metric.isClosed_closedBall.measurableSet.compl)
    (fun m => .of_forall fun ξ => indicator_le_self _ _ _) hFi (.of_forall fun ξ => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [indicator_of_notMem]
  simpa using hn.trans (by exact_mod_cast hm)

/-! ## The second half -/

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

/-- For an operator that commutes with the lattice, the Hilbert-Schmidt norm in any translate of the
cell is the Hilbert-Schmidt norm of `X 1_Q`. -/
theorem tsum_cell_le (hQ : IsTiling v Q) (X : L2 d →L[ℂ] L2 d)
    (hX : ∀ a f, X (Kinetic.shift (v a) f) = Kinetic.shift (v a) (X f)) {κ ι : Type}
    (b : HilbertBasis κ ℂ (L2 d)) {u : ι → L2 d} (hu : Orthonormal ℂ u) (a : A) :
    ∑' n, ∫⁻ x in (fun x => x + v a) ⁻¹' Q, ‖X (u n) x‖ₑ ^ 2 ≤ ∑' k, ‖X (cut Q (b k))‖ₑ ^ 2 := by
  have hm := hQ.measurableSet
  let Z : L2 d →L[ℂ] L2 d :=
    cut Q ∘L (Kinetic.shift (K := ℂ) (v a)).toLinearIsometry.toContinuousLinearMap ∘L X
  have hZ : ∀ f, ‖Z f‖ₑ ^ 2 = ∫⁻ x in (fun x => x + v a) ⁻¹' Q, ‖X f x‖ₑ ^ 2 := fun f => by
    change ‖cut Q (Kinetic.shift (v a) (X f))‖ₑ ^ 2 = _
    rw [enorm_cut_sq hm]
    have h2 := (measurePreserving_add_right (volume : Measure (Pos d))
      (v a)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (v a))
        (fun x => ‖X f (x - v a)‖ₑ ^ 2) Q
    simp only [add_sub_cancel_right] at h2
    rw [h2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [shift_ae (v a) (X f)] with x hx
    rw [hx]
  have hZ' : ∀ f, ContinuousLinearMap.adjoint Z f =
      Kinetic.shift (v (-a)) (ContinuousLinearMap.adjoint X (cut Q f)) := fun f => by
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_shift_left, map_neg, neg_neg,
      ContinuousLinearMap.adjoint_inner_left, inner_cut_left, hX]
    rfl
  simp_rw [← hZ]
  refine (tsum_sq_le_basis Z hu b).trans (le_of_eq ?_)
  rw [tsum_sq_eq_adjoint Z b b, tsum_cut_adjoint hQ X hX b]
  refine tsum_congr fun k => ?_
  rw [hZ', ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]

/-- **Second half.**  The energy over the cell of an orthonormal family is at most the energy of the
orbitals `S 1_Q b_k`. -/
theorem sum_dirichletOn_le (hQ : IsTiling v Q) (hb : Bornology.IsBounded Q) (S : L2 d →L[ℂ] L2 d)
    (hS : ∀ a f, S (Kinetic.shift (v a) f) = Kinetic.shift (v a) (S f)) {κ : Type} [Countable κ]
    (b : HilbertBasis κ ℂ (L2 d)) {N : ℕ} {u : Fin N → L2 d} (hu : Orthonormal ℂ u) :
    ∑ n, dirichletOn Q (S (u n) : Pos d → ℂ) ≤ ∑' k, dirichlet (S (cut Q (b k)) : Pos d → ℂ) := by
  set J := ∑' k, dirichlet (S (cut Q (b k)) : Pos d → ℂ) with hJ
  rcases eq_or_ne J ⊤ with hJt | hJt
  · rw [hJt]; exact le_top
  have hH : ∀ k, MemH1 (S (cut Q (b k)) : Pos d → ℂ) := fun k =>
    dirichlet_lt_top_iff.1 (lt_top_iff_ne_top.2 (ne_top_of_tsum_ne_top hJt k))
  choose g hg using fun k => (hH k).exists_grad
  have hgJ : ∑ j, ∑' k, ‖g k j‖ₑ ^ 2 = J := by
    rw [hJ, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun k => ?_
    rw [dirichlet_eq (hg k)]
    exact Finset.sum_congr rfl fun j _ => lp_enorm_sq _
  have hgj : ∀ j, ∑' k, ‖g k j‖ₑ ^ 2 ≠ ⊤ := fun j => ne_top_of_le_ne_top hJt
    (hgJ ▸ Finset.single_le_sum (f := fun j => ∑' k, ‖g k j‖ₑ ^ 2) (fun _ _ => bot_le)
      (Finset.mem_univ j))
  have hw : ∀ k j m, dm m j (S (cut Q (b k))) = pm d m (g k j) := fun k j m =>
    dm_eq_pm (isWeakGradient_iff_hasWeakDeriv.1 (hg k) j) m
  -- the errors
  let e : Fin d → ℕ → ℝ≥0∞ := fun j m => 2 * ∑' k, ‖pm d m (g k j) - g k j‖ₑ ^ 2
  have he : ∀ j, Tendsto (e j) atTop (𝓝 0) := fun j => by
    simpa using ENNReal.Tendsto.const_mul (a := 2) (tendsto_tsum_pm_sub (hgj j)) (Or.inr (by simp))
  have para : ∀ x y : L2 d, ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := fun x y => by
    have h1 : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      nlinarith [norm_sub_le x y, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - y), norm_nonneg x,
        norm_nonneg y]
    have h2 := ENNReal.ofReal_le_ofReal h1
    rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ofReal_norm_sq, ofReal_norm_sq, ofReal_norm_sq,
      ENNReal.ofReal_ofNat] at h2
  have cauchy : ∀ n j m m' a, ∫⁻ x in (fun x => x + v a) ⁻¹' Q,
      ‖dm m j (S (u n)) x - dm m' j (S (u n)) x‖ₑ ^ 2 ≤ e j m + e j m' := fun n j m m' a => by
    let X : L2 d →L[ℂ] L2 d := (dm m j - dm m' j) ∘L S
    have hX : ∀ a f, X (Kinetic.shift (v a) f) = Kinetic.shift (v a) (X f) := fun a f => by
      simp only [X, ContinuousLinearMap.comp_apply, sub_apply, hS, dm_shift, map_sub]
    have h1 := (le_tsum (fun n => ∫⁻ x in (fun x => x + v a) ⁻¹' Q, ‖X (u n) x‖ₑ ^ 2)
      n).trans (tsum_cell_le hQ X hX b hu a)
    have h2 : ∫⁻ x in (fun x => x + v a) ⁻¹' Q,
        ‖dm m j (S (u n)) x - dm m' j (S (u n)) x‖ₑ ^ 2 =
        ∫⁻ x in (fun x => x + v a) ⁻¹' Q, ‖X (u n) x‖ₑ ^ 2 := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [Lp.coeFn_sub (dm m j (S (u n))) (dm m' j (S (u n)))] with x hx
      rw [← Pi.sub_apply, ← hx]; rfl
    rw [h2]
    refine h1.trans ?_
    simp only [e]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun k => ?_
    have h3 : X (cut Q (b k)) = (pm d m (g k j) - g k j) - (pm d m' (g k j) - g k j) := by
      simp only [X, ContinuousLinearMap.comp_apply, sub_apply, hw]; abel
    rw [h3]
    exact para _ _
  choose G hG1 hG2 using fun n j => exists_local_limit hQ hb (fun m => dm m j (S (u n)))
    (he j) (cauchy n j)
  have isG : ∀ n, IsLocalWeakGradient (S (u n) : Pos d → ℂ) (G n) := fun n => by
    refine ⟨fun K _ => (Lp.memLp _).restrict K, hG1 n, fun j φ hφ hc => ?_⟩
    have t1 := tendsto_integral_test hφ.continuous hc
      (fun m K _ => (Lp.memLp (dm m j (S (u n)))).restrict K) (hG1 n j) (hG2 n j)
    have t2 := tendsto_integral_test (continuous_testDeriv hφ j) (hc.fderiv_apply ℝ _)
      (h := fun m => pm d m (S (u n))) (H := S (u n))
      (fun m K _ => (Lp.memLp _).restrict K) (fun K _ => (Lp.memLp _).restrict K) fun K _ => by
        have h1 := tendsto_tsum_pm_sub (κ := Unit) (g := fun _ => S (u n)) (by simp)
        simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
          fun m => ?_
        simp only []
        rw [lp_enorm_sq]
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr_ae ?_))
        filter_upwards [Lp.coeFn_sub (pm d m (S (u n))) (S (u n))] with x hx
        rw [hx]; rfl
    refine tendsto_nhds_unique t2 (t1.neg.congr fun m => ?_)
    exact (hasWeakDeriv_dm m j (S (u n)) φ hφ hc).symm
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have lim : ∀ n j, Tendsto (fun m => ∫⁻ x in Q, ‖dm m j (S (u n)) x‖ₑ ^ 2) atTop
      (𝓝 (∫⁻ x in Q, ‖G n j x‖ₑ ^ 2)) := fun n j => by
    have hK := isCompact_closedBall (0 : Pos d) r
    refine tendsto_lintegral_sq (fun m => (Lp.memLp _).restrict Q)
      ((hG1 n j _ hK).mono_measure (Measure.restrict_mono hr le_rfl)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hG2 n j _ hK)
      (fun _ => bot_le) fun m => lintegral_mono_set hr
  have lim2 := tendsto_finsetSum Finset.univ fun n _ =>
    tendsto_finsetSum Finset.univ fun j _ => lim n j
  have e0 : ∑ n, dirichletOn Q (S (u n) : Pos d → ℂ) = ∑ n, ∑ j, ∫⁻ x in Q, ‖G n j x‖ₑ ^ 2 :=
    Finset.sum_congr rfl fun n _ => dirichletOn_eq (isG n)
  rw [e0]
  refine le_of_tendsto lim2 (.of_forall fun m => ?_)
  rw [Finset.sum_comm, ← hgJ]
  refine Finset.sum_le_sum fun j _ => ?_
  let X : L2 d →L[ℂ] L2 d := dm m j ∘L S
  have hX : ∀ a f, X (Kinetic.shift (v a) f) = Kinetic.shift (v a) (X f) := fun a f => by
    simp only [X, ContinuousLinearMap.comp_apply, hS, dm_shift]
  have h1 := tsum_cell_le hQ X hX b hu 0
  have h2 : (fun x : Pos d => x + v 0) ⁻¹' Q = Q := by simp
  rw [h2, tsum_fintype] at h1
  refine h1.trans (tsum_le_tsum fun k => ?_)
  have h3 : X (cut Q (b k)) = pm d m (g k j) := hw k j m
  rw [h3]
  gcongr
  exact enorm_pm_le m _

/-- **The two readings of the energy per cell agree.** -/
theorem cellEnergy_eq (hQ : IsTiling v Q) (hb : Bornology.IsBounded Q) {γ : L2 d →L[ℂ] L2 d}
    (h0 : 0 ≤ γ) (hc : ∀ a f, γ (Kinetic.shift (v a) f) = Kinetic.shift (v a) (γ f)) {κ : Type}
    [Countable κ] (b : HilbertBasis κ ℂ (L2 d)) :
    formTrace γ (fun f => dirichletOn Q (f : Pos d → ℂ)) =
      ∑' k, dirichlet (opSqrt γ (cut Q (b k)) : Pos d → ℂ) := by
  have cS : ∀ a f, opSqrt γ (Kinetic.shift (v a) f) = Kinetic.shift (v a) (opSqrt γ f) := fun a =>
    opSqrt_shift h0 (hc a)
  refine le_antisymm (iSup_le fun N => iSup₂_le fun u hu => sum_dirichletOn_le hQ hb _ cS b hu) ?_
  refine tsum_dirichlet_le_of_cell hQ _ cS b (fun u hu => ?_)
    (sum_le_formTrace γ (fun f => dirichletOn Q (f : Pos d → ℂ)) b.orthonormal)
  have h1 : Orthonormal ℂ fun _ : Fin 1 => u := ⟨fun _ => hu, fun i j hij =>
    absurd (Subsingleton.elim i j) hij⟩
  have h2 := sum_le_formTrace γ (fun f => dirichletOn Q (f : Pos d → ℂ)) h1
  simpa using h2

end NextOrder.Loc
