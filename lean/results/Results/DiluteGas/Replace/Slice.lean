import Results.DiluteGas.Defs

/-! Separating the position of one particle `i`: Fubini, slices and product functions. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Replace

variable {m : ℕ}

/-! ## Fubini -/

/-- `(t, y) ↦ i.insertNth t y` preserves the Lebesgue measure. -/
theorem measurePreserving_ins (i : Fin (m + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) i).symm
      volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) i).symm _

/-- Integrability in the variables `(x_i, others)`. -/
theorem integrable_ins_iff (i : Fin (m + 1)) {K : Pos (m + 1) → ℝ} :
    Integrable (fun p : E3 × Pos m => K (i.insertNth p.1 p.2)) (volume.prod volume)
      ↔ Integrable K := by
  rw [← Measure.volume_eq_prod]
  exact (measurePreserving_ins i).integrable_comp_emb (g := K)
    (MeasurableEquiv.measurableEmbedding _)

/-- The integral in the variables `(x_i, others)`. -/
theorem integral_ins_prod (i : Fin (m + 1)) (K : Pos (m + 1) → ℝ) :
    ∫ x, K x = ∫ p : E3 × Pos m, K (i.insertNth p.1 p.2) ∂(volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact ((measurePreserving_ins i).integral_comp' K).symm

/-- Fubini with the position of particle `i` outside. -/
theorem integral_ins (i : Fin (m + 1)) {K : Pos (m + 1) → ℝ} (hK : Integrable K) :
    ∫ x, K x = ∫ t, ∫ y, K (i.insertNth t y) := by
  rw [integral_ins_prod i]
  exact integral_prod _ ((integrable_ins_iff i).2 hK)

/-- The integral over the other particles is integrable in the position of particle `i`. -/
theorem integrable_slice (i : Fin (m + 1)) {K : Pos (m + 1) → ℝ} (hK : Integrable K) :
    Integrable fun t => ∫ y, K (i.insertNth t y) :=
  ((integrable_ins_iff i).2 hK).integral_prod_left

/-- The integral of a product of a function of the others and a function of particle `i`. -/
theorem integral_removeNth_mul (i : Fin (m + 1)) (f : Pos m → ℝ) (g : E3 → ℝ) :
    ∫ x : Pos (m + 1), f (i.removeNth x) * g (x i) = (∫ y, f y) * ∫ t, g t := by
  rw [integral_ins_prod i]
  simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  rw [mul_comm, ← integral_prod_mul g f]
  simp only [mul_comm]

/-! ## Smoothness -/

/-- Inserting particle `i` at `t` is smooth in the others. -/
theorem contDiff_insertNth (i : Fin (m + 1)) (t : E3) :
    ContDiff ℝ ∞ fun y : Pos m => (i.insertNth t y : Pos (m + 1)) := by
  refine contDiff_pi.2 fun k => ?_
  induction k using i.succAboveCases with
  | x => simpa using contDiff_const
  | p j => simpa using contDiff_apply ℝ (fun _ => E3) j

/-- Inserting particle `i` is continuous. -/
theorem continuous_insertNth (i : Fin (m + 1)) :
    Continuous fun p : E3 × Pos m => (i.insertNth p.1 p.2 : Pos (m + 1)) := by
  refine continuous_pi fun k => ?_
  induction k using i.succAboveCases with
  | x => simpa using continuous_fst
  | p j =>
    simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply j).comp continuous_snd

/-- Removing particle `i` is smooth. -/
theorem contDiff_removeNth (i : Fin (m + 1)) :
    ContDiff ℝ ∞ fun x : Pos (m + 1) => (i.removeNth x : Pos m) :=
  contDiff_pi.2 fun j => contDiff_apply ℝ (fun _ => E3) (i.succAbove j)

/-- Removing particle `i` is continuous. -/
theorem continuous_removeNth (i : Fin (m + 1)) :
    Continuous fun x : Pos (m + 1) => (i.removeNth x : Pos m) :=
  (contDiff_removeNth i).continuous

/-! ## Slices -/

/-- The slice of a test function is a test function. -/
theorem isTestFunction_slice (i : Fin (m + 1)) {ψ : Pos (m + 1) → ℂ} (hψ : IsTestFunction ψ)
    (t : E3) : IsTestFunction fun y : Pos m => ψ (i.insertNth t y) := by
  refine ⟨hψ.1.comp (contDiff_insertNth i t), ?_⟩
  refine HasCompactSupport.intro (hψ.2.isCompact.image (continuous_removeNth i)) fun y hy => ?_
  by_contra h
  exact hy ⟨i.insertNth t y, subset_tsupport _ h, Fin.removeNth_insertNth ..⟩

/-- Derivatives of a slice. -/
theorem partialDeriv_slice (i : Fin (m + 1)) {ψ : Pos (m + 1) → ℂ} (hψ : IsTestFunction ψ)
    (t : E3) (j : Fin m) (a : Fin 3) (y : Pos m) :
    partialDeriv (fun y => ψ (i.insertNth t y)) j a y
      = partialDeriv ψ (i.succAbove j) a (i.insertNth t y) := by
  let L : Pos m →L[ℝ] Pos (m + 1) := ContinuousLinearMap.pi
    (i.insertNth (α := fun _ => Pos m →L[ℝ] E3) 0
      fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) j)
  have h1 : HasFDerivAt (fun y : Pos m => (i.insertNth t y : Pos (m + 1))) L y := by
    refine hasFDerivAt_pi.2 fun k => ?_
    induction k using i.succAboveCases with
    | x => simpa using hasFDerivAt_const t y
    | p j => simpa using hasFDerivAt_apply j y
  have h2 := ((hψ.1.differentiable (by simp) (i.insertNth t y)).hasFDerivAt).comp y h1
  have h3 : ∀ v : E3, L (Pi.single j v) = Pi.single (i.succAbove j) v := by
    intro v
    funext k
    induction k using i.succAboveCases with
    | x => simp [L]
    | p l =>
      by_cases h : l = j
      · subst h
        simp [L]
      · simp [L, h]
  change fderiv ℝ (ψ ∘ fun y : Pos m => (i.insertNth t y : Pos (m + 1))) y _ = _
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, h3]
  rfl

/-! ## Product of a function of the others and a function of particle `i` -/

/-- `χ(others) p(x_i)`. -/
def prodFn (i : Fin (m + 1)) (χ : Pos m → ℂ) (p : E3 → ℂ) (x : Pos (m + 1)) : ℂ :=
  χ (i.removeNth x) * p (x i)

/-- The product is a test function. -/
theorem isTestFunction_prodFn (i : Fin (m + 1)) {χ : Pos m → ℂ} {p : E3 → ℂ}
    (hχ : IsTestFunction χ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) :
    IsTestFunction (prodFn i χ p) := by
  refine ⟨(hχ.1.comp (contDiff_removeNth i)).mul (hp.comp (contDiff_apply ℝ (fun _ => E3) i)), ?_⟩
  refine HasCompactSupport.intro ((hpc.isCompact.prod hχ.2.isCompact).image
    (continuous_insertNth i)) fun x hx => ?_
  by_contra h
  refine hx ⟨(x i, i.removeNth x), ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩,
    Fin.insertNth_self_removeNth ..⟩
  · exact right_ne_zero_of_mul h
  · exact left_ne_zero_of_mul h

/-- Derivatives of the product in particle `i`. -/
theorem partialDeriv_prodFn_same (i : Fin (m + 1)) {χ : Pos m → ℂ} {p : E3 → ℂ}
    (hχ : IsTestFunction χ) (hp : ContDiff ℝ ∞ p) (a : Fin 3) (x : Pos (m + 1)) :
    partialDeriv (prodFn i χ p) i a x
      = χ (i.removeNth x) * fderiv ℝ p (x i) (EuclideanSpace.single a 1) := by
  have h1 := ((hχ.1.comp (contDiff_removeNth i)).differentiable (by simp) x).hasFDerivAt
  have h2 := (hp.differentiable (by simp) (x i)).hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (m + 1) => E3) i x)
  have h3 : HasFDerivAt (prodFn i χ p) _ x := h1.mul h2
  have h4 : fderiv ℝ (χ ∘ fun x : Pos (m + 1) => (i.removeNth x : Pos m)) x
      (Pi.single i (EuclideanSpace.single a 1)) = 0 := by
    let R : Pos (m + 1) →L[ℝ] Pos m := ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => E3) (i.succAbove j)
    have hR : HasFDerivAt (fun x : Pos (m + 1) => (i.removeNth x : Pos m)) R x := R.hasFDerivAt
    have h5 := (hχ.1.differentiable (by simp) (i.removeNth x)).hasFDerivAt.comp x hR
    have h6 : R (Pi.single i (EuclideanSpace.single a 1)) = 0 := by
      funext j
      simp [R, Fin.succAbove_ne i j]
    rw [h5.fderiv, ContinuousLinearMap.comp_apply, h6, map_zero]
  rw [partialDeriv, h3.fderiv]
  simp [h4]

/-- Derivatives of the product in the other particles. -/
theorem partialDeriv_prodFn_other (i : Fin (m + 1)) {χ : Pos m → ℂ} {p : E3 → ℂ}
    (hχ : IsTestFunction χ) (hp : ContDiff ℝ ∞ p) (j : Fin m) (a : Fin 3) (x : Pos (m + 1)) :
    partialDeriv (prodFn i χ p) (i.succAbove j) a x
      = partialDeriv χ j a (i.removeNth x) * p (x i) := by
  let R : Pos (m + 1) →L[ℝ] Pos m := ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => E3) (i.succAbove j)
  have hR : HasFDerivAt (fun x : Pos (m + 1) => (i.removeNth x : Pos m)) R x := R.hasFDerivAt
  have h1 := (hχ.1.differentiable (by simp) (i.removeNth x)).hasFDerivAt.comp x hR
  have h2 := (hp.differentiable (by simp) (x i)).hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (m + 1) => E3) i x)
  have h3 : HasFDerivAt (prodFn i χ p) _ x := h1.mul h2
  have h4 : R (Pi.single (i.succAbove j) (EuclideanSpace.single a 1))
      = Pi.single j (EuclideanSpace.single a 1) := by
    funext l
    by_cases h : l = j
    · subst h
      simp [R]
    · simp [R, h]
  rw [partialDeriv, h3.fderiv]
  simp [h4, Ne.symm (Fin.succAbove_ne i j), partialDeriv, mul_comm]

/-! ## The repulsion -/

/-- The sum over pairs is half the double sum. -/
theorem coul_eq_half {N : ℕ} (x : Pos N) :
    coul x = (∑ i : Fin N, ∑ j : Fin N, 1 / ‖x i - x j‖) / 2 := by
  have key : ∀ i j : Fin N, 1 / ‖x i - x j‖
      = (if i < j then 1 / ‖x i - x j‖ else 0) + (if j < i then 1 / ‖x j - x i‖ else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.asymm]
    · simp [h]
    · simp [h, h.asymm, norm_sub_rev]
  have h2 : ∑ i : Fin N, ∑ j : Fin N, 1 / ‖x i - x j‖ = coul x + coul x := by
    conv_lhs => enter [2, i, 2, j]; rw [key i j]
    simp only [Finset.sum_add_distrib]
    congr 1
    · simp only [coul, Finset.sum_filter]
    · rw [Finset.sum_comm]
      simp only [coul, Finset.sum_filter]
  rw [h2]
  ring

/-- The repulsion split at particle `i`. -/
theorem coul_insertNth (i : Fin (m + 1)) (t : E3) (y : Pos m) :
    coul (i.insertNth t y : Pos (m + 1)) = coul y + ∑ j, 1 / ‖t - y j‖ := by
  rw [coul_eq_half, coul_eq_half]
  simp only [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Finset.sum_add_distrib, sub_self, norm_zero, div_zero, zero_add]
  simp only [norm_sub_rev t]
  ring

end Results.DiluteGas.Replace
