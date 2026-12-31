/-
D69N formalization, the route to `WitnessHartree`: the product of two states, for node A5.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.CoreEnergy
public import D69N.Route.SliceTransfer
public import D69N.Route.Tensor

/-!
# The product of two states (for node A5)

`prd f₁ f₂` is the state `f₁(x₁, …, x_{n₁}) f₂(x_{n₁+1}, …, x_{n₁+n₂})`, spins included, of
`n₁ + n₂` electrons; it is not antisymmetric.  For smooth `f₁`, `f₂`:

* `smooth_prd`: `prd f₁ f₂` is smooth;
* `mean_prd_left`, `mean_prd_right`: means of functions of one block;
* `mean_prd_cross`: the mean of the repulsion between the blocks is `cross f₁ f₂`;
* `kinOn_prd`: the kinetic form;
* `formOn_prd`: the energy form, for normalised states.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N.A5

/-! ## Test functions of two blocks -/

section Tens

variable {m k n : ℕ}

theorem isTestFunction_tens (e : Fin m ⊕ Fin k ≃ Fin n) {f : Pos m → ℂ} {g : Pos k → ℂ}
    (hf : IsTestFunction f) (hg : IsTestFunction g) : IsTestFunction (tens e f g) := by
  constructor
  · have h1 : ContDiff ℝ ∞ (resL e) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin n => E3) (e (Sum.inl i))
    have h2 : ContDiff ℝ ∞ (resR e) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin n => E3) (e (Sum.inr i))
    exact (hf.1.comp h1).mul (hg.1.comp h2)
  · have hc : Continuous fun p : Pos m × Pos k => join e p.1 p.2 := by
      refine continuous_pi fun i => ?_
      simp only [join]
      cases e.symm i with
      | inl j => exact (continuous_apply j).comp continuous_fst
      | inr j => exact (continuous_apply j).comp continuous_snd
    refine HasCompactSupport.intro ((hf.2.isCompact.prod hg.2.isCompact).image hc) fun x hx => ?_
    by_contra h
    refine hx ⟨(resL e x, resR e x), ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩, join_res e x⟩
    · exact left_ne_zero_of_mul h
    · exact right_ne_zero_of_mul h

/-- `∂_{j,a}(f ⊗ g) = (∂_{j,a} f) ⊗ g` for `j` in the first block. -/
theorem partialDeriv_tens_left (e : Fin m ⊕ Fin k ≃ Fin n) {f : Pos m → ℂ} {g : Pos k → ℂ}
    (hf : IsTestFunction f) (hg : IsTestFunction g) (j : Fin m) (a : Fin 3) :
    partialDeriv (tens e f g) (e (Sum.inl j)) a = tens e (partialDeriv f j a) g := by
  funext x
  have h1 := partialDeriv_join e (isTestFunction_tens e hf hg) (resR e x) j a (resL e x)
  rw [join_res] at h1
  rw [← h1]
  simp only [tens_join, partialDeriv]
  rw [fderiv_mul_const (hf.1.differentiable (by simp) _)]
  simp [tens, partialDeriv, mul_comm]

/-- `∂_{j,a}(f ⊗ g) = f ⊗ ∂_{j,a} g` for `j` in the second block. -/
theorem partialDeriv_tens_right (e : Fin m ⊕ Fin k ≃ Fin n) {f : Pos m → ℂ} {g : Pos k → ℂ}
    (hf : IsTestFunction f) (hg : IsTestFunction g) (j : Fin k) (a : Fin 3) :
    partialDeriv (tens e f g) (e (Sum.inr j)) a = tens e f (partialDeriv g j a) := by
  have h := partialDeriv_tens_left (swapB e) hg hf j a
  rwa [tens_swapB, tens_swapB] at h

end Tens

/-! ## The product state -/

variable {n₁ n₂ : ℕ}

/-- `f₁(x₁, …, x_{n₁}) f₂(x_{n₁+1}, …, x_{n₁+n₂})`, spins included. -/
def prd (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) : Wavefn (n₁ + n₂) := fun s =>
  tens finSumFinEquiv (f₁ fun i => s (Fin.castAdd n₂ i)) (f₂ fun i => s (Fin.natAdd n₁ i))

theorem smooth_prd {f₁ : Wavefn n₁} {f₂ : Wavefn n₂} (h₁ : Smooth f₁) (h₂ : Smooth f₂) :
    Smooth (prd f₁ f₂) := fun _ => isTestFunction_tens _ (h₁ _) (h₂ _)

/-- A sum over the spins of all electrons is a sum over the spins of the two blocks. -/
theorem sum_spin_append {M : Type*} [AddCommMonoid M] (F : Spin (n₁ + n₂) → M) :
    ∑ s, F s = ∑ t₁ : Spin n₁, ∑ t₂ : Spin n₂, F (Fin.append t₁ t₂) := by
  rw [← (Fin.appendEquiv n₁ n₂).sum_comp F, Fintype.sum_prod_type]
  rfl

theorem prd_append (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) (t₁ : Spin n₁) (t₂ : Spin n₂) :
    prd f₁ f₂ (Fin.append t₁ t₂) = tens finSumFinEquiv (f₁ t₁) (f₂ t₂) := by
  simp [prd]

/-- Fubini for means in the product state, for every function `W`. -/
theorem mean_prd (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) (W : Pos (n₁ + n₂) → ℝ) :
    mean (prd f₁ f₂) W = ∑ t₁, ∑ t₂, ∫ p : Pos n₁ × Pos n₂,
      W (join finSumFinEquiv p.1 p.2) * (‖f₁ t₁ p.1‖ ^ 2 * ‖f₂ t₂ p.2‖ ^ 2)
        ∂(volume.prod volume) := by
  rw [mean, sum_spin_append]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  rw [integral_join_prod finSumFinEquiv]
  simp only [prd_append, tens_join, norm_mul, mul_pow]

/-- The mean of a function of the first block. -/
theorem mean_prd_left (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) (B : Pos n₁ → ℝ) :
    mean (prd f₁ f₂) (fun x => B (resL finSumFinEquiv x)) = mean f₁ B * nSq f₂ := by
  rw [mean_prd, mean, nSq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  simp only [resL_join, ← mul_assoc]
  exact integral_prod_mul (fun y => B y * ‖f₁ t₁ y‖ ^ 2) fun z => ‖f₂ t₂ z‖ ^ 2

/-- The mean of a function of the second block. -/
theorem mean_prd_right (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) (B : Pos n₂ → ℝ) :
    mean (prd f₁ f₂) (fun x => B (resR finSumFinEquiv x)) = nSq f₁ * mean f₂ B := by
  rw [mean_prd, mean, nSq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  simp only [resR_join, mul_left_comm (B _)]
  exact integral_prod_mul (fun y => ‖f₁ t₁ y‖ ^ 2) fun z => B z * ‖f₂ t₂ z‖ ^ 2

theorem nSq_eq_mean {n : ℕ} (f : Wavefn n) : nSq f = mean f fun _ => 1 := by
  simp [nSq, mean]

/-- `‖f₁ ⊗ f₂‖² = ‖f₁‖² ‖f₂‖²`. -/
theorem nSq_prd (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) : nSq (prd f₁ f₂) = nSq f₁ * nSq f₂ := by
  rw [nSq_eq_mean, mean_prd_left f₁ f₂ fun _ => 1, ← nSq_eq_mean]

theorem integrable_prd_left {f₁ : Wavefn n₁} {f₂ : Wavefn n₂} {B : Pos n₁ → ℝ}
    (hB : ∀ t, Integrable fun y => B y * ‖f₁ t y‖ ^ 2) (h₂ : L2 f₂) (s : Spin (n₁ + n₂)) :
    Integrable fun x => B (resL finSumFinEquiv x) * ‖prd f₁ f₂ s x‖ ^ 2 := by
  refine (integrable_join_iff finSumFinEquiv).1 ?_
  simp only [prd, tens_join, resL_join, norm_mul, mul_pow, ← mul_assoc]
  exact (hB _).mul_prod ((memLp_two_iff _).1 (h₂ _)).2

theorem integrable_prd_right {f₁ : Wavefn n₁} {f₂ : Wavefn n₂} {B : Pos n₂ → ℝ}
    (h₁ : L2 f₁) (hB : ∀ t, Integrable fun y => B y * ‖f₂ t y‖ ^ 2) (s : Spin (n₁ + n₂)) :
    Integrable fun x => B (resR finSumFinEquiv x) * ‖prd f₁ f₂ s x‖ ^ 2 := by
  refine (integrable_join_iff finSumFinEquiv).1 ?_
  simp only [prd, tens_join, resR_join, norm_mul, mul_pow, mul_left_comm (B _)]
  exact ((memLp_two_iff _).1 (h₁ _)).2.mul_prod (hB _)

/-- Repulsion between the two blocks. -/
noncomputable def crossPot (x : Pos (n₁ + n₂)) : ℝ :=
  ∑ j : Fin n₁, ∑ l : Fin n₂, 1 / ‖x (Fin.castAdd n₂ j) - x (Fin.natAdd n₁ l)‖

theorem crossPot_join (y : Pos n₁) (z : Pos n₂) :
    crossPot (join finSumFinEquiv y z) = ∑ j, ∑ l, 1 / ‖y j - z l‖ := by
  have h1 : ∀ j, join finSumFinEquiv y z (Fin.castAdd n₂ j) = y j := congrFun (resL_join _ y z)
  have h2 : ∀ j, join finSumFinEquiv y z (Fin.natAdd n₁ j) = z j := congrFun (resR_join _ y z)
  simp only [crossPot, h1, h2]

theorem integrable_crossPot {Φ : Wavefn (n₁ + n₂)} (hΦ : Smooth Φ) (s : Spin (n₁ + n₂)) :
    Integrable fun x => crossPot x * ‖Φ s x‖ ^ 2 :=
  (ScalarSpace.IsWeight.sum Finset.univ fun j => ScalarSpace.IsWeight.sum Finset.univ fun l =>
    ScalarSpace.isWeight_repulsion (Fin.castAdd n₂ j) (Fin.natAdd n₁ l)).integrable
      (.ofTest _ (hΦ s))

/-- The mean of the repulsion between the blocks is `cross f₁ f₂`. -/
theorem mean_prd_cross {f₁ : Wavefn n₁} {f₂ : Wavefn n₂} (h₁ : Smooth f₁) (h₂ : Smooth f₂) :
    mean (prd f₁ f₂) crossPot = cross f₁ f₂ := by
  have h3 : ∀ t₁ t₂, Integrable (fun p : Pos n₁ × Pos n₂ =>
      (∑ j, ∑ l, 1 / ‖p.1 j - p.2 l‖) * (‖f₁ t₁ p.1‖ ^ 2 * ‖f₂ t₂ p.2‖ ^ 2))
      (volume.prod volume) := fun t₁ t₂ => by
    have h4 := (integrable_join_iff finSumFinEquiv).2
      (integrable_crossPot (smooth_prd h₁ h₂) (Fin.append t₁ t₂))
    simpa only [prd_append, tens_join, norm_mul, mul_pow, crossPot_join] using h4
  rw [mean_prd, cross, mean]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  simp only [crossPot_join]
  simp only [integral_prod _ (h3 t₁ _)]
  rw [← integral_finsetSum _ fun t₂ _ => (h3 t₁ t₂).integral_prod_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [mean]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [← integral_mul_const]
  congr 1
  funext z
  ring

/-- The kinetic form of the product. -/
theorem kinOn_prd {f₁ : Wavefn n₁} {f₂ : Wavefn n₂} (h₁ : Smooth f₁) (h₂ : Smooth f₂) :
    kinOn Finset.univ (prd f₁ f₂)
      = kinOn Finset.univ f₁ * nSq f₂ + nSq f₁ * kinOn Finset.univ f₂ := by
  have h3 : ∀ t₁ t₂ j a x, partialDeriv (tens finSumFinEquiv (f₁ t₁) (f₂ t₂)) (Fin.castAdd n₂ j) a x
      = tens finSumFinEquiv (partialDeriv (f₁ t₁) j a) (f₂ t₂) x := fun t₁ t₂ j a x =>
    congrFun (partialDeriv_tens_left finSumFinEquiv (h₁ t₁) (h₂ t₂) j a) x
  have h4 : ∀ t₁ t₂ j a x, partialDeriv (tens finSumFinEquiv (f₁ t₁) (f₂ t₂)) (Fin.natAdd n₁ j) a x
      = tens finSumFinEquiv (f₁ t₁) (partialDeriv (f₂ t₂) j a) x := fun t₁ t₂ j a x =>
    congrFun (partialDeriv_tens_right finSumFinEquiv (h₁ t₁) (h₂ t₂) j a) x
  rw [kinOn, sum_spin_append, kinOn, kinOn, nSq, nSq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  simp only [prd_append, Fin.sum_univ_add, h3, h4, integral_norm_sq_tens, Finset.sum_mul,
    Finset.mul_sum]

/-- The Coulomb energy splits into the two blocks and the repulsion between them. -/
theorem coulOn_blocks (Y : Finset E3) (x : Pos (n₁ + n₂)) :
    coulOn Y Finset.univ x = coulOn Y Finset.univ (resL finSumFinEquiv x)
      + coulOn Y Finset.univ (resR finSumFinEquiv x) - nucRep Y + crossPot x := by
  have h1 : ∀ j, resL finSumFinEquiv x j = x (Fin.castAdd n₂ j) := fun _ => rfl
  have h2 : ∀ j, resR finSumFinEquiv x j = x (Fin.natAdd n₁ j) := fun _ => rfl
  have h3 : ∀ (i : Fin n₁) (j : Fin n₂), (Fin.castAdd n₂ i < Fin.natAdd n₁ j) = True :=
    fun i j => eq_true (by rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
  have h4 : ∀ (i : Fin n₁) (j : Fin n₂), (Fin.natAdd n₁ j < Fin.castAdd n₂ i) = False :=
    fun i j => eq_false (by rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
  have h5 : ∀ i j : Fin n₁, (Fin.castAdd n₂ i < Fin.castAdd n₂ j) = (i < j) := fun _ _ => rfl
  have h6 : ∀ i j : Fin n₂, (Fin.natAdd n₁ i < Fin.natAdd n₁ j) = (i < j) := fun i j =>
    propext (by rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]; omega)
  simp only [coulOn, h1, h2, Finset.sum_filter, Fin.sum_univ_add, crossPot, h3, h4, h5, h6,
    Finset.sum_add_distrib, ite_true, ite_false, Finset.sum_const_zero]
  ring

theorem mean_add {n : ℕ} {f : Wavefn n} {F G : Pos n → ℝ}
    (hF : ∀ s, Integrable fun x => F x * ‖f s x‖ ^ 2)
    (hG : ∀ s, Integrable fun x => G x * ‖f s x‖ ^ 2) :
    (mean f fun x => F x + G x) = mean f F + mean f G := by
  simp only [mean, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (hF s) (hG s)]
  simp only [add_mul]

/-- The energy form of the product of normalised states. -/
theorem formOn_prd {f₁ : Wavefn n₁} {f₂ : Wavefn n₂} (h₁ : Smooth f₁) (h₂ : Smooth f₂)
    (e₁ : nSq f₁ = 1) (e₂ : nSq f₂ = 1) (Y : Finset E3) :
    formOn Y Finset.univ (prd f₁ f₂) = formOn Y Finset.univ f₁ + formOn Y Finset.univ f₂
      - nucRep Y + cross f₁ f₂ := by
  have i₁ := integrable_prd_left (integrable_coulOn_mul_sq Y Finset.univ h₁) h₂.l2
  have i₂ := integrable_prd_right h₁.l2 (integrable_coulOn_mul_sq Y Finset.univ h₂)
  have i₃ : ∀ s, Integrable fun x => -nucRep Y * ‖prd f₁ f₂ s x‖ ^ 2 := fun s =>
    ((memLp_two_iff _).1 ((smooth_prd h₁ h₂) s).memLp_two).2.const_mul _
  have i₄ := integrable_crossPot (smooth_prd h₁ h₂)
  have h3 : (coulOn Y Finset.univ : Pos (n₁ + n₂) → ℝ) = fun x =>
      ((coulOn Y Finset.univ (resL finSumFinEquiv x)
        + coulOn Y Finset.univ (resR finSumFinEquiv x)) + -nucRep Y) + crossPot x :=
    funext fun x => by rw [coulOn_blocks, sub_eq_add_neg]
  have h5 : (mean (prd f₁ f₂) fun _ => -nucRep Y) = -nucRep Y := by
    rw [mean_prd_left f₁ f₂ fun _ => -nucRep Y, e₂, mul_one]
    simp only [mean, integral_const_mul, ← Finset.mul_sum]
    rw [← nSq, e₁, mul_one]
  have h4 : mean (prd f₁ f₂) (coulOn Y Finset.univ) = mean f₁ (coulOn Y Finset.univ)
      + mean f₂ (coulOn Y Finset.univ) - nucRep Y + cross f₁ f₂ := by
    rw [h3, mean_add (fun s => ?_) i₄, mean_add (fun s => ?_) i₃, mean_add i₁ i₂, mean_prd_left,
      mean_prd_right, mean_prd_cross h₁ h₂, h5, e₁, e₂]
    · ring
    · simp only [add_mul]
      exact (i₁ s).add (i₂ s)
    · simp only [add_mul]
      exact ((i₁ s).add (i₂ s)).add (i₃ s)
  rw [formOn, formOn, formOn, kinOn_prd h₁ h₂, h4, e₁, e₂]
  ring

end D69N.A5
