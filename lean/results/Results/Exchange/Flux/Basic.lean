import Results.Exchange.Defs
import D69N.Route.TwoElectron

/-! Tools for package B19: `C¹` multipliers and relabelling in `H¹`, the real weak equation. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Flux

variable {n : ℕ}

/-- A real `C¹` function, bounded with bounded first derivatives. -/
structure IsC1Mult (ρ : Pos n → ℝ) : Prop where
  /-- `ρ` is `C¹`. -/
  smooth : ContDiff ℝ 1 ρ
  /-- `ρ` is bounded. -/
  bdd : ∃ M, ∀ x, |ρ x| ≤ M
  /-- The derivatives of `ρ` are bounded. -/
  bdd' : ∃ M, ∀ j b x, |rd ρ j b x| ≤ M

/-- The derivatives of a `C¹` multiplier are continuous. -/
theorem IsC1Mult.continuous_rd {ρ : Pos n → ℝ} (h : IsC1Mult ρ) (j : Fin n) (b : Fin 3) :
    Continuous (rd ρ j b) :=
  (h.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The product of two multipliers is a multiplier. -/
theorem IsC1Mult.mul {ρ τ : Pos n → ℝ} (hρ : IsC1Mult ρ) (hτ : IsC1Mult τ) :
    IsC1Mult fun x => ρ x * τ x := by
  obtain ⟨A, hA⟩ := hρ.bdd
  obtain ⟨A', hA'⟩ := hρ.bdd'
  obtain ⟨B, hB⟩ := hτ.bdd
  obtain ⟨B', hB'⟩ := hτ.bdd'
  refine ⟨hρ.smooth.mul hτ.smooth, ⟨A * B, fun x => ?_⟩, ⟨A * B' + B * A', fun j b x => ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))
  · rw [rd_mul (hρ.smooth.differentiable one_ne_zero) (hτ.smooth.differentiable one_ne_zero)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hA x) (hB' j b x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))
    · rw [abs_mul]
      exact mul_le_mul (hB x) (hA' j b x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

/-- The product `ρ f` in `H¹` for a `C¹` multiplier `ρ`. -/
def mulC1 {ρ : Pos n → ℝ} (hρ : IsC1Mult ρ) (f : H1Fun n) : H1Fun n where
  ψ := fun x => (ρ x : ℂ) * f.ψ x
  grad := fun j b x => (ρ x : ℂ) * f.grad j b x + (rd ρ j b x : ℂ) * f.ψ x
  ψ_memLp := memLp_bdd_mul hρ.smooth.continuous hρ.bdd f.ψ_memLp
  grad_memLp := fun j b => (memLp_bdd_mul hρ.smooth.continuous hρ.bdd (f.grad_memLp j b)).add
    (memLp_bdd_mul (hρ.continuous_rd j b) (hρ.bdd'.imp fun _ h => h j b) f.ψ_memLp)
  weak := fun j b => by
    intro φ hφ
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_cast)
    have hr : ContDiff ℝ 1 fun x => (ρ x : ℂ) := Complex.ofRealCLM.contDiff.comp hρ.smooth
    have hc : HasCompactSupport fun x => (ρ x : ℂ) * φ x := hφ.2.mul_left
    have h := F5.integral_mul_grad (F5.ofC1 (fun x => (ρ x : ℂ) * φ x) (hr.mul hφ1) hc) f j b
    have e : ∀ x, partialDeriv (fun x => (ρ x : ℂ) * φ x) j b x
        = (ρ x : ℂ) * partialDeriv φ j b x + φ x * (rd ρ j b x : ℂ) := fun x => by
      have e0 := ResponseProps.partialDeriv_ofReal (hρ.smooth.differentiable one_ne_zero) j b x
      simp only [partialDeriv] at e0 ⊢
      rw [fderiv_fun_mul ((hr.differentiable one_ne_zero) x) ((hφ1.differentiable one_ne_zero) x)]
      simp [e0, rd]
    change ∫ x, f.grad j b x * ((ρ x : ℂ) * φ x)
      = -∫ x, f.ψ x * partialDeriv (fun x => (ρ x : ℂ) * φ x) j b x at h
    simp only [e] at h
    have hdφ : Continuous (partialDeriv φ j b) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdc : HasCompactSupport (partialDeriv φ j b) := hφ.2.fderiv_apply ℝ _
    have i1 : Integrable fun x => (ρ x : ℂ) * f.ψ x * partialDeriv φ j b x :=
      (memLp_bdd_mul hρ.smooth.continuous hρ.bdd f.ψ_memLp).integrable_mul
        (hdφ.memLp_of_hasCompactSupport (p := 2) hdc)
    have i2 : Integrable fun x => (rd ρ j b x : ℂ) * f.ψ x * φ x :=
      (memLp_bdd_mul (hρ.continuous_rd j b) (hρ.bdd'.imp fun _ h => h j b)
        f.ψ_memLp).integrable_mul hφ.memLp_two
    have i3 : Integrable fun x => (ρ x : ℂ) * f.grad j b x * φ x :=
      (memLp_bdd_mul hρ.smooth.continuous hρ.bdd (f.grad_memLp j b)).integrable_mul hφ.memLp_two
    have s1 : ∫ x, f.grad j b x * ((ρ x : ℂ) * φ x) = ∫ x, (ρ x : ℂ) * f.grad j b x * φ x :=
      integral_congr_ae (.of_forall fun x => by ring)
    have s2 : ∫ x, f.ψ x * ((ρ x : ℂ) * partialDeriv φ j b x + φ x * (rd ρ j b x : ℂ))
        = (∫ x, (ρ x : ℂ) * f.ψ x * partialDeriv φ j b x)
          + ∫ x, (rd ρ j b x : ℂ) * f.ψ x * φ x := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (.of_forall fun x => by ring)
    have s3 : ∫ x, ((ρ x : ℂ) * f.grad j b x + (rd ρ j b x : ℂ) * f.ψ x) * φ x
        = (∫ x, (ρ x : ℂ) * f.grad j b x * φ x) + ∫ x, (rd ρ j b x : ℂ) * f.ψ x * φ x := by
      rw [← integral_add i3 i2]
      exact integral_congr_ae (.of_forall fun x => by ring)
    rw [s1, s2] at h
    rw [s3, h]
    ring

/-- `f` with the electrons relabelled, as an element of `H¹`. -/
def permH (σ : Equiv.Perm (Fin n)) (f : H1Fun n) : H1Fun n where
  ψ := fun x => f.ψ (x ∘ σ)
  grad := fun j b x => f.grad (σ.symm j) b (x ∘ σ)
  ψ_memLp := f.ψ_memLp.comp_measurePreserving (measurePreserving_comp_perm σ)
  grad_memLp := fun j b =>
    (f.grad_memLp (σ.symm j) b).comp_measurePreserving (measurePreserving_comp_perm σ)
  weak := fun j b => (f.weak (σ.symm j) b).comp_perm_symm σ

/-- Relabelling the electrons does not change integrals of real functions. -/
theorem integral_perm (σ : Equiv.Perm (Fin n)) (F : Pos n → ℝ) :
    ∫ x, F (x ∘ σ) = ∫ x, F x :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) σ).symm.integral_comp' F

/-! ### The ground state as a real function -/

variable {C : Fin n → E3} {a : ℝ} (G : Ground C a)

/-- The ground state is in `L²`. -/
theorem memLp_phi : MemLp G.φ 2 volume := by
  have h := G.u.ψ_memLp.re
  simpa only [G.u_eq, RCLike.ofReal_re_ax, Complex.ofReal_re, RCLike.re_to_complex] using h

/-- The gradient of the ground state is in `L²`. -/
theorem memLp_dphi (j : Fin n) (b : Fin 3) : MemLp (G.dφ j b) 2 volume := by
  have h := (G.u.grad_memLp j b).re
  simpa only [G.grad_eq, Complex.ofReal_re, RCLike.re_to_complex] using h

/-- The penalty is measurable. -/
theorem measurable_pen (C : Fin n → E3) (a : ℝ) : Measurable (pen C a) := by
  classical
  have h : MeasurableSet {x : Pos n | ∃ q : Equiv.Perm (Fin n), q ≠ 1 ∧ InN C a q x} := by
    have e : {x : Pos n | ∃ q : Equiv.Perm (Fin n), q ≠ 1 ∧ InN C a q x}
        = ⋃ q : Equiv.Perm (Fin n), ⋃ _ : q ≠ 1, ⋂ i, {x : Pos n | ‖x i - C (q i)‖ < a / 8} := by
      ext x
      simp [InN]
    rw [e]
    exact .iUnion fun q => .iUnion fun _ => .iInter fun i =>
      measurableSet_lt ((measurable_pi_apply i).sub measurable_const).norm measurable_const
  exact Measurable.ite h measurable_const measurable_const

/-- The penalty lies between `0` and `1/4`. -/
theorem abs_pen_le (C : Fin n → E3) (a : ℝ) (x : Pos n) : |pen C a x| ≤ 1 / 4 := by
  unfold pen
  split_ifs <;> norm_num

/-- `V w φ` is integrable for the potential of `H₁`, if `w` is in `H¹`. -/
theorem integrable_pot1_mul {w : Pos n → ℝ} (v : H1Fun n) (hv : ∀ x, v.ψ x = w x) :
    Integrable fun x => pot1 C a x * (w x * G.φ x) := by
  have h1 : Integrable fun x => pot C a x * (w x * G.φ x) := by
    have h := (integrable_labPot_comp (fun _ => Finset.univ.image C) (allPairs n)
      (n * (n - 1) / (2 * a)) id v G.u).re
    refine h.congr (.of_forall fun x => ?_)
    simp only [hv, G.u_eq, Complex.conj_ofReal, id_eq, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
    rfl
  have h2 : Integrable fun x => w x * G.φ x := by
    have h : MemLp w 2 volume := by
      simpa only [hv, Complex.ofReal_re, RCLike.re_to_complex] using v.ψ_memLp.re
    exact h.integrable_mul (memLp_phi G)
  have h3 : Integrable fun x => pen C a x * (w x * G.φ x) :=
    h2.bdd_mul (c := 1 / 4) (measurable_pen C a).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_pen_le C a x)
  refine (h1.add h3).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, pot1]
  ring

/-- The weak equation of the ground state against a real function in `H¹`. -/
theorem real_eq {w : Pos n → ℝ} {dw : Fin n → Fin 3 → Pos n → ℝ} (v : H1Fun n)
    (hv : ∀ x, v.ψ x = w x) (hg : ∀ j b x, v.grad j b x = dw j b x) :
    1 / 2 * (∑ j, ∑ b, ∫ x, dw j b x * G.dφ j b x) + ∫ x, pot1 C a x * (w x * G.φ x)
      = E1 C a * ∫ x, w x * G.φ x := by
  have h := G.eq v
  simp only [bform, H1Fun.ovl, hv, hg, G.u_eq, G.grad_eq, Complex.conj_ofReal,
    ← Complex.ofReal_mul, integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  push_cast at h
  exact h

end Results.Exchange.Flux
