import Results.Exchange.Defs
import Results.Exchange.RealSobolev.PosPart
import Results.Exchange.RealSobolev.Lip

/-! Real functions in `H¹` (package B2 of `notes/B/PLAN.md`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- The positive part of a real function in `H¹`. -/
theorem exists_posPart (u : H1Fun n) (f : Pos n → ℝ) (hf : ∀ x, u.ψ x = f x) :
    ∃ v : H1Fun n, (∀ x, v.ψ x = (max (f x) 0 : ℝ)) ∧
      ∀ j b, ∀ᵐ x, v.grad j b x = if 0 < f x then u.grad j b x else 0 := by
  have H := fun j b => RealSob.posPart_weak u f hf j b
  have h2 : MemLp (fun x => ((max (f x) 0 : ℝ) : ℂ)) 2 volume := by
    have hfe : f = fun x => (u.ψ x).re := funext fun x => by rw [hf, Complex.ofReal_re]
    have hfm : AEStronglyMeasurable f volume := by
      rw [hfe]
      exact Complex.continuous_re.comp_aestronglyMeasurable u.ψ_memLp.aestronglyMeasurable
    refine u.ψ_memLp.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hfm))
      (.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, hf, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  exact ⟨{ ψ := fun x => ((max (f x) 0 : ℝ) : ℂ)
           grad := fun j b x => if 0 < f x then u.grad j b x else 0
           ψ_memLp := h2
           grad_memLp := fun j b => (H j b).2.1
           weak := fun j b => (H j b).2.2 },
    fun _ => rfl, fun _ _ => .of_forall fun _ => rfl⟩

/-- A locally Lipschitz function in `L²` with classical gradient in `L²` is in `H¹`. -/
theorem exists_ofLip {S : Pos n → ℝ} (hS : LocallyLipschitz S) (h2 : MemLp S 2 volume)
    (hd : MemLp (fun x => ‖fderiv ℝ S x‖) 2 volume) :
    ∃ v : H1Fun n, (∀ x, v.ψ x = S x) ∧
      ∀ j b x, v.grad j b x = fderiv ℝ S x (Pi.single j (EuclideanSpace.single b 1)) := by
  have hg : ∀ (j : Fin n) (b : Fin 3), MemLp
      (fun x => ((fderiv ℝ S x (Pi.single j (EuclideanSpace.single b 1)) : ℝ) : ℂ)) 2 volume := by
    intro j b
    refine hd.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_fderiv_apply_const ℝ S _).aestronglyMeasurable) (.of_forall fun x => ?_)
    have h1 : ‖(Pi.single j (EuclideanSpace.single b 1) : Pos n)‖ = 1 := by
      rw [Pi.norm_single, PiLp.norm_single, norm_one]
    rw [Complex.norm_real, norm_norm]
    have h := (fderiv ℝ S x).le_opNorm (Pi.single j (EuclideanSpace.single b 1))
    rwa [h1, mul_one] at h
  exact ⟨{ ψ := fun x => (S x : ℂ)
           grad := fun j b x => (fderiv ℝ S x (Pi.single j (EuclideanSpace.single b 1)) : ℝ)
           ψ_memLp := h2.ofReal
           grad_memLp := hg
           weak := fun j b => RealSob.hasWeakPartial_of_locallyLipschitz hS
             ((hg j b).locallyIntegrable one_le_two) },
    fun _ => rfl, fun _ _ _ => rfl⟩

/-- The penalty is measurable. -/
theorem RealSob.measurable_pen (C : Fin n → E3) (a : ℝ) : Measurable (pen C a) := by
  unfold pen
  refine Measurable.ite ?_ measurable_const measurable_const
  have e : {x : Pos n | ∃ q : Equiv.Perm (Fin n), q ≠ 1 ∧ InN C a q x}
      = ⋃ q : Equiv.Perm (Fin n), ⋃ _ : q ≠ 1, ⋂ i, {x : Pos n | ‖x i - C (q i)‖ < a / 8} := by
    ext x
    simp [InN]
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => ?_
  exact (isOpen_lt ((continuous_apply i).sub continuous_const).norm
    continuous_const).measurableSet

/-- The form of `H₁` is the form of `H` plus the penalty. -/
theorem sform_pot1 (C : Fin n → E3) (a : ℝ) (f : H1Fun n) :
    sform (pot1 C a) f = sform (pot C a) f + ∫ x, pen C a x * ‖f.ψ x‖ ^ 2 := by
  have h1 : Integrable fun x => pot C a x * ‖f.ψ x‖ ^ 2 := by
    unfold pot
    exact F5.integrable_labPot _ _ _ f
  have hf := (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp
  have h2 : Integrable fun x => pen C a x * ‖f.ψ x‖ ^ 2 := by
    refine hf.bdd_mul (c := 1 / 4) (RealSob.measurable_pen C a).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [pen]
    split_ifs <;> norm_num
  simp only [sform, pot1, add_mul]
  rw [integral_add h1 h2, add_assoc]

/-- A lower bound of the form with constants that depend on `n` only. -/
theorem sform_pot_ge (n : ℕ) : ∃ A : ℝ, ∀ a : ℝ, 1 ≤ a → ∀ (C : Fin n → E3) (f : H1Fun n),
    1 / 4 * (∑ j, ∑ b, ∫ x, ‖f.grad j b x‖ ^ 2) - A * f.nSq ≤ sform (pot C a) f := by
  refine ⟨(n : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2, fun a ha C f => ?_⟩
  have h := ScalarSpace.sform_labPot_ge (fun _ : Fin n => Finset.univ.image C) (allPairs n)
    (n * (n - 1) / (2 * a)) f
  refine le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right ?_ (ScalarSpace.nSq_nonneg f)) _) h
  have h1 : ∑ _j : Fin n, ((Finset.univ.image C).card : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
    have hc : (Finset.univ.image C).card ≤ n :=
      Finset.card_image_le.trans_eq (by simp)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
  have h2 : |(n : ℝ) * (n - 1) / (2 * a)| ≤ (n : ℝ) ^ 2 := by
    have h3 : 0 ≤ (n : ℝ) * (n - 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        exact mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonneg (div_nonneg h3 (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (n : ℝ)),
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact add_le_add h1 h2

end Results.Exchange
