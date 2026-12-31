import Results.Wall.Hole.Cut

/-! Package A27, part 1: a state times the sum of a one-electron weight; exchange of electrons. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State measurePreserving_comp_perm)

noncomputable section

namespace Results.Wall.SliceE

variable {n : ℕ}

/-- `Σ_i χ(x_i)²`. -/
def msum (χ : E3 → ℝ) (x : Pos n) : ℝ := ∑ i, χ (x i) ^ 2

/-- The derivative of `χ²` in the direction `a`. -/
def dsq (χ : E3 → ℝ) (a : Fin 3) (y : E3) : ℝ :=
  2 * χ y * fderiv ℝ χ y (EuclideanSpace.single a 1)

/-- A bounded measurable multiple of an integrable function is integrable. -/
theorem integrable_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {w u : α → ℝ}
    (hu : Integrable u μ) (hw : Measurable w) {c : ℝ} (hc : ∀ x, |w x| ≤ c) :
    Integrable (fun x => w x * u x) μ :=
  hu.bdd_mul (c := c) hw.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hc x))

/-- The derivative of `χ²` is continuous. -/
theorem continuous_dsq {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (a : Fin 3) : Continuous (dsq χ a) :=
  (continuous_const.mul hχ.continuous).mul
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- The sum is smooth. -/
theorem msum_smooth {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (msum χ : Pos n → ℝ) :=
  ContDiff.sum fun i _ => (hχ.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i).contDiff).pow 2

/-- The derivative of the sum in the coordinate `(j, a)`. -/
theorem fderiv_msum {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (x : Pos n) (j : Fin n) (a : Fin 3) :
    fderiv ℝ (msum χ) x (Pi.single j (EuclideanSpace.single a 1)) = dsq χ a (x j) := by
  have hd : ∀ i : Fin n, HasFDerivAt (fun x : Pos n => χ (x i) ^ 2)
      ((2 * χ (x i)) • (fderiv ℝ χ (x i)).comp (ContinuousLinearMap.proj i)) x := by
    intro i
    have h1 : HasFDerivAt (fun x : Pos n => χ (x i))
        ((fderiv ℝ χ (x i)).comp (ContinuousLinearMap.proj i)) x :=
      ((hχ.differentiable (by simp) (x i)).hasFDerivAt).comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i).hasFDerivAt
    have h2 := h1.pow 2
    simpa using h2
  have h : HasFDerivAt (msum χ : Pos n → ℝ)
      (∑ i, (2 * χ (x i)) • (fderiv ℝ χ (x i)).comp (ContinuousLinearMap.proj i)) x := by
    have h3 := HasFDerivAt.sum (u := Finset.univ) fun i _ => hd i
    refine h3.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [msum]
  rw [h.fderiv, sum_apply, Finset.sum_eq_single j]
  · simp [dsq]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- The bound `|χ| ≤ C` gives `χ² ≤ C²`. -/
theorem sq_le_of {χ : E3 → ℝ} {C : ℝ} (hC : ∀ x, |χ x| ≤ C ∧ ‖fderiv ℝ χ x‖ ≤ C) (y : E3) :
    χ y ^ 2 ≤ C ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC y).1 2

/-- The derivative of `χ²` is bounded. -/
theorem abs_dsq_le {χ : E3 → ℝ} {C : ℝ} (hC : ∀ x, |χ x| ≤ C ∧ ‖fderiv ℝ χ x‖ ≤ C)
    (a : Fin 3) (y : E3) : |dsq χ a y| ≤ 2 * C * C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC y).1
  have h1 : |fderiv ℝ χ y (EuclideanSpace.single a 1)| ≤ C := by
    have h := (fderiv ℝ χ y).le_opNorm (EuclideanSpace.single a (1 : ℝ))
    rw [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] at h
    exact h.trans (hC y).2
  unfold dsq
  rw [abs_mul, abs_mul, abs_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC y).1 zero_le_two) h1 (abs_nonneg _)
    (by positivity)

/-- The state `(Σ_i χ(x_i)²) Φ` exists, with the expected gradient. -/
theorem exists_cut {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ x, |χ x| ≤ C ∧ ‖fderiv ℝ χ x‖ ≤ C) (Φ : H1State n) :
    ∃ Φ' : H1State n, (∀ s x, Φ'.ψ s x = (msum χ x : ℂ) * Φ.ψ s x) ∧
      ∀ j a s x, Φ'.grad j a s x
        = (msum χ x : ℂ) * Φ.grad j a s x + (dsq χ a (x j) : ℂ) * Φ.ψ s x := by
  set K : ℝ := n * C ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  set f : Pos n → ℝ := fun x => K⁻¹ * msum χ x with hf
  have hdf : ∀ x j a, fderiv ℝ f x (Pi.single j (EuclideanSpace.single a 1))
      = K⁻¹ * dsq χ a (x j) := by
    intro x j a
    have h := ((msum_smooth (n := n) hχ).differentiable (by simp) x).hasFDerivAt.const_mul K⁻¹
    rw [hf, h.fderiv, smul_apply, fderiv_msum hχ, smul_eq_mul]
  have hM : Hole.Mult f := by
    refine ⟨contDiff_const.mul (msum_smooth hχ), fun x => ?_, fun x => ?_, fun π x => ?_, ?_⟩
    · exact mul_nonneg (inv_nonneg.2 hK0.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [hf]
      simp only
      rw [inv_mul_le_iff₀ hK0, mul_one]
      have h1 : msum χ x ≤ ∑ _i : Fin n, C ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_le_of hC (x i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    · have e : msum χ (x ∘ π) = msum χ x := Equiv.sum_comp π fun i => χ (x i) ^ 2
      simp only [hf, e]
    · refine ⟨K⁻¹ * (2 * C * C), fun j a x => ?_⟩
      rw [hdf, abs_mul, abs_of_pos (inv_pos.2 hK0)]
      exact mul_le_mul_of_nonneg_left (abs_dsq_le hC a (x j)) (inv_nonneg.2 hK0.le)
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  refine ⟨(Hole.cutState hM Φ).smul (K : ℂ), fun s x => ?_, fun j a s x => ?_⟩
  · rw [D69N.H1State.smul_ψ, Hole.cutState_ψ]
    simp only [hf]
    push_cast
    field_simp
  · rw [D69N.H1State.smul_grad, Hole.cutState_grad]
    unfold Hole.df
    rw [hdf]
    simp only [hf]
    push_cast
    field_simp

/-- Exchange of electrons in a weighted integral of an exchange covariant quantity. -/
theorem sum_int_perm (π : Equiv.Perm (Fin n)) (W : Pos n → ℝ) {H₁ H₂ : Spin n → Pos n → ℝ}
    (h : ∀ s, ∀ᵐ x, H₁ (s ∘ π) (x ∘ π) = H₂ s x) :
    ∑ s, ∫ x, W x * H₁ s x = ∑ s, ∫ x, W (x ∘ π) * H₂ s x := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) π).symm
      (volume : Measure (Pos n)) volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) π).symm _
  have e : ∀ s : Spin n, ∫ x, W x * H₁ (s ∘ π) x = ∫ x, W (x ∘ π) * H₂ s x := by
    intro s
    have e1 : ∫ x : Pos n, W (x ∘ π) * H₁ (s ∘ π) (x ∘ π) = ∫ x, W x * H₁ (s ∘ π) x :=
      hmp.integral_comp' (fun x => W x * H₁ (s ∘ π) x)
    rw [← e1]
    refine integral_congr_ae ?_
    filter_upwards [h s] with x hx
    rw [hx]
  rw [← Finset.sum_congr rfl fun s _ => e s]
  exact (Fintype.sum_equiv
    { toFun := fun s : Spin n => s ∘ π
      invFun := fun s => s ∘ π.symm
      left_inv := fun s => funext fun k => by simp
      right_inv := fun s => funext fun k => by simp }
    (fun s => ∫ x, W x * H₁ (s ∘ π) x) (fun s => ∫ x, W x * H₁ s x) fun _ => rfl).symm

/-- The sign of a permutation has norm one. -/
theorem norm_sign (π : Equiv.Perm (Fin n)) : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- Twice the sum over pairs is the sum over ordered pairs of different indices. -/
theorem two_mul_sum_lt (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  have h1 : ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j, if i < j then f i j else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
  have h2 : ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf]
  rw [two_mul]
  nth_rw 1 [h1]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- A sum over pairs of a symmetric function does not change under a permutation. -/
theorem sum_lt_perm (f : E3 → E3 → ℝ) (hf : ∀ a b, f a b = f b a) (x : Pos n)
    (π : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j with i < j, f ((x ∘ π) i) ((x ∘ π) j) = ∑ i, ∑ j with i < j, f (x i) (x j) := by
  have h1 := two_mul_sum_lt (fun i j => f ((x ∘ π) i) ((x ∘ π) j)) fun i j => hf _ _
  have h2 := two_mul_sum_lt (fun i j => f (x i) (x j)) fun i j => hf _ _
  have e : (∑ i, ∑ j, if i ≠ j then f ((x ∘ π) i) ((x ∘ π) j) else 0)
      = ∑ i, ∑ j, if i ≠ j then f (x i) (x j) else 0 := by
    rw [← Equiv.sum_comp π (fun i => ∑ j, if i ≠ j then f (x i) (x j) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp π (fun j => if π i ≠ j then f (x (π i)) (x j) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, ne_eq, π.injective.eq_iff]
  linarith

/-- The pairs of `n + 1` electrons: those with electron `0`, and the others. -/
theorem sum_lt_succ (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ i, ∑ j with i < j, f i j
      = (∑ j : Fin n, f 0 j.succ) + ∑ i : Fin n, ∑ j with i < j, f i.succ j.succ := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp

end Results.Wall.SliceE
