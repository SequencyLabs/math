/-
D69N formalization, Phase 0: first sanity checks of the statement file.
Everything in this file is proved; nothing here is used by `D69N/Statement.lean`.
-/
module

public import D69N.Statement
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sanity checks for `D69N.Statement`, part 0

These theorems check that the definitions of `D69N/Statement.lean` are the intended objects.
Everything here is proved in full from the definitions and Mathlib.

1. **Conventions.**  The conjecture `Prop`s are literally statements about `E_AL` and `E_AOZ α`;
   `volume` on `Pos N` is the product of the Lebesgue measures of `ℝ³`; `∞` means `C^n` for all
   `n`; `MemLp f 2` means measurable with integrable square; the nuclear repulsion is a sum over
   pairs.
2. **Integrability.**  Every integral in `normSq`, `kinetic` and `potential` is the integral of an
   integrable function, for every state and every molecule.
3. **Weak derivatives.**  A classical derivative is a weak derivative in the sense of
   `HasWeakPartial` (so the sign and normalization are the usual ones); nonzero test functions
   exist; complex and real test functions give the same notion; the weak gradient is unique
   almost everywhere.
4. **Almost everywhere invariance.**  `normSq`, `kinetic`, `potential` and `energy` depend only on
   the almost everywhere class of the wavefunction, and requiring antisymmetry at every point
   instead of almost everywhere loses no state.
5. **Zero electrons.**  `Pos 0` has volume `1` and `E_0(Y,Z)` is `g` times the nuclear repulsion.
6. **Logic.**  How the conventions of `sInf` enter upper and lower bounds; a non-neutral
   allocation between two fragments with at least one nucleus each that is at least as good as
   the neutral one refutes `NeutralityConjecture`; `WitnessHartree` refutes
   `NeutralityConjecture (1/2) 1`.
7. **Concrete instances.**  The nuclear repulsion of two nuclei, the Coulomb potential of
   hydrogen-like and helium-like atoms (every pair is counted once), and satisfiability of the
   hypotheses of the conjecture.
8. **Division by zero.**  The configurations at which a denominator of `coulomb` vanishes form a
   Lebesgue null set.

Proved elsewhere: `energySet` is nonempty for every `N` (`S1_holds`, `D69N/Foundations/Slater.lean`)
and bounded below for `0 < κ`, `0 ≤ g` (`S2_holds`, `D69N/Foundations/BoundedBelow.lean`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-! ## 1. Conventions -/

/-- `ALConjecture` is literally the neutrality statement for the energies `E_AL` and all pairs
of valid systems of nuclei with at least one nucleus each. -/
theorem alConjecture_iff :
    ALConjecture ↔ ∀ A B : Molecule, A.Valid → B.Valid → 0 < A.M → 0 < B.M → ∀ N₁ N₂ : ℕ,
      N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge →
        E_AL A.totalCharge A + E_AL B.totalCharge B < E_AL N₁ A + E_AL N₂ B :=
  Iff.rfl

/-- `AOZNeutrConjecture α` is literally the neutrality statement for the energies `E_AOZ α` and
all pairs of valid systems of nuclei with at least one nucleus each. -/
theorem aozNeutrConjecture_iff (α : ℝ) :
    AOZNeutrConjecture α ↔ ∀ A B : Molecule, A.Valid → B.Valid → 0 < A.M → 0 < B.M →
      ∀ N₁ N₂ : ℕ, N₁ + N₂ = A.totalCharge + B.totalCharge → N₁ ≠ A.totalCharge →
        E_AOZ α A.totalCharge A + E_AOZ α B.totalCharge B < E_AOZ α N₁ A + E_AOZ α N₂ B :=
  Iff.rfl

/-- The measure on `Pos N` is the product of `N` copies of the measure of `E3`. -/
theorem volume_pos_eq_pi (N : ℕ) :
    (volume : Measure (Pos N)) = Measure.pi fun _ : Fin N => (volume : Measure E3) :=
  rfl

/-- The measure on `E3` is the Lebesgue measure: the coordinate map to `Fin 3 → ℝ` is measure
preserving onto the product of three copies of the Lebesgue measure of `ℝ`. -/
theorem measurePreserving_ofLp_E3 :
    MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) (volume : Measure E3)
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) :=
  PiLp.volume_preserving_ofLp (Fin 3)

/-- A test function is a function that is `C^n` for every natural number `n` and has compact
support. -/
theorem isTestFunction_iff {N : ℕ} (φ : Pos N → ℂ) :
    IsTestFunction φ ↔ (∀ n : ℕ, ContDiff ℝ n φ) ∧ HasCompactSupport φ := by
  rw [IsTestFunction, contDiff_infty]

/-- The meaning of `MemLp f 2 volume` in the fields of `H1State`: `f` is almost everywhere
strongly measurable and `‖f‖²` is integrable. -/
theorem memLp_two_iff {N : ℕ} (f : Pos N → ℂ) :
    MemLp f 2 volume ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun x : Pos N => ‖f x‖ ^ 2) :=
  ⟨fun h => ⟨h.aestronglyMeasurable,
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h⟩,
    fun h => (memLp_two_iff_integrable_sq_norm h.1).2 h.2⟩

/-- The nuclear repulsion as a single sum over the pairs `(l, m)` with `l < m`. -/
theorem nuclearRepulsion_eq_sum_pairs (mol : Molecule) :
    nuclearRepulsion mol = ∑ p : Fin mol.M × Fin mol.M with p.1 < p.2,
      ((mol.charge p.1 : ℝ) * (mol.charge p.2 : ℝ)) / ‖mol.pos p.1 - mol.pos p.2‖ := by
  simp only [nuclearRepulsion, Finset.sum_filter, Fintype.sum_prod_type]

/-! ## 2. Integrability of the integrands -/

/-- The integrand of `normSq` is integrable. -/
theorem H1State.integrable_norm_sq {N : ℕ} (Φ : H1State N) (s : Spin N) :
    Integrable (fun x : Pos N => ‖Φ.ψ s x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Φ.ψ_memLp s).aestronglyMeasurable).1 (Φ.ψ_memLp s)

/-- The integrands of `kinetic` are integrable. -/
theorem H1State.integrable_grad_norm_sq {N : ℕ} (Φ : H1State N) (j : Fin N) (a : Fin 3)
    (s : Spin N) : Integrable (fun x : Pos N => ‖Φ.grad j a s x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Φ.grad_memLp j a s).aestronglyMeasurable).1
    (Φ.grad_memLp j a s)

/-- The integrand of `potential` is integrable, for every molecule (valid or not). -/
theorem H1State.integrable_coulomb_mul {N : ℕ} (mol : Molecule) (Φ : H1State N) (s : Spin N) :
    Integrable (fun x : Pos N => coulomb mol N x * ‖Φ.ψ s x‖ ^ 2) := by
  have h2 := Φ.integrable_norm_sq s
  obtain ⟨hn, he⟩ := Φ.coulomb_integrable s
  have h : (fun x : Pos N => coulomb mol N x * ‖Φ.ψ s x‖ ^ 2) =
      fun x => -(∑ j : Fin N, ∑ m : Fin mol.M,
          (mol.charge m : ℝ) * (‖Φ.ψ s x‖ ^ 2 / ‖x j - mol.pos m‖))
        + (∑ j : Fin N, ∑ k : Fin N with j < k, ‖Φ.ψ s x‖ ^ 2 / ‖x j - x k‖)
        + nuclearRepulsion mol * ‖Φ.ψ s x‖ ^ 2 := by
    funext x
    simp only [coulomb, add_mul, neg_mul, Finset.sum_mul]
    congr 2
    · congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
  rw [h]
  refine ((Integrable.neg ?_).add ?_).add (h2.const_mul _)
  · exact integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun m _ => (hn j _).const_mul _
  · exact integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k hk => he j k (ne_of_lt (Finset.mem_filter.1 hk).2)

/-- The squared norm is nonnegative. -/
theorem H1State.normSq_nonneg {N : ℕ} (Φ : H1State N) : 0 ≤ Φ.normSq :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- The kinetic energy is nonnegative. -/
theorem H1State.kinetic_nonneg {N : ℕ} (Φ : H1State N) : 0 ≤ Φ.kinetic :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity

/-! ## 3. Weak derivatives -/

/-- A classical derivative is a weak derivative: for a `C¹` function `f`, the classical partial
derivative `∂f/∂x_{j,a}` satisfies `HasWeakPartial`.  This fixes the sign and the normalization of
`HasWeakPartial`. -/
theorem hasWeakPartial_of_contDiff {N : ℕ} {f : Pos N → ℂ} (hf : ContDiff ℝ 1 f)
    (j : Fin N) (a : Fin 3) : HasWeakPartial f (partialDeriv f j a) j a := by
  intro φ hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_cast)
  have hfc : Continuous f := hf.continuous
  have hφc : Continuous φ := hφ1.continuous
  have hf' : Continuous fun x => fderiv ℝ f x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ' : Continuous fun x => fderiv ℝ φ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp : HasCompactSupport
      fun x => fderiv ℝ φ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) :=
    hφ.2.fderiv_apply ℝ _
  simp only [partialDeriv]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact (hf'.mul hφc).integrable_of_hasCompactSupport hφ.2.mul_left
  · exact (hfc.mul hφ').integrable_of_hasCompactSupport hsupp.mul_left
  · exact (hfc.mul hφc).integrable_of_hasCompactSupport hφ.2.mul_left
  · exact fun x _ => (hf.differentiable one_ne_zero).differentiableAt
  · exact fun x _ => (hφ1.differentiable one_ne_zero).differentiableAt

/-- A real-valued test function, viewed as complex-valued, is a test function. -/
theorem isTestFunction_ofReal {N : ℕ} {φ : Pos N → ℝ} (h : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : IsTestFunction (fun x => (φ x : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp h, hc.comp_left Complex.ofReal_zero⟩

/-- There are nonzero test functions (a smooth bump equal to `1` at the origin): the quantifier
over test functions in `HasWeakPartial` is not vacuous. -/
theorem exists_isTestFunction_eq_one (N : ℕ) :
    ∃ φ : Pos N → ℂ, IsTestFunction φ ∧ φ 0 = 1 := by
  let b : ContDiffBump (0 : Pos N) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun x => ((b x : ℝ) : ℂ), isTestFunction_ofReal b.contDiff b.hasCompactSupport, ?_⟩
  have h : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  simp [h]

/-- The weak derivative condition tested against real-valued test functions only. -/
def HasWeakPartialReal {N : ℕ} (f g : Pos N → ℂ) (j : Fin N) (a : Fin 3) : Prop :=
  ∀ φ : Pos N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, f x * ((fderiv ℝ φ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℝ) : ℂ)
      = -∫ x, g x * (φ x : ℂ)

/-- The partial derivative of a real-valued function viewed as complex-valued. -/
theorem partialDeriv_ofReal {N : ℕ} {φ : Pos N → ℝ} (hφ : Differentiable ℝ φ) (j : Fin N)
    (a : Fin 3) (x : Pos N) :
    partialDeriv (fun x => (φ x : ℂ)) j a x
      = ((fderiv ℝ φ x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun x => (φ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hφ x).hasFDerivAt
  simp [partialDeriv, h.fderiv]

/-- Complex test functions include the real ones. -/
theorem HasWeakPartial.real {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h : HasWeakPartial f g j a) : HasWeakPartialReal f g j a := by
  intro φ hφ hφc
  have := h _ (isTestFunction_ofReal hφ hφc)
  simpa only [partialDeriv_ofReal (hφ.differentiable (by simp))] using this

/-- For locally integrable `f` and `g`, real test functions suffice. -/
theorem HasWeakPartialReal.complex {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (h : HasWeakPartialReal f g j a) : HasWeakPartial f g j a := by
  intro φ hφ
  set v : Pos N := Pi.single j (EuclideanSpace.single a (1 : ℝ)) with hv
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hu : ContDiff ℝ ∞ fun x => (φ x).re := Complex.reCLM.contDiff.comp hφ.1
  have hw : ContDiff ℝ ∞ fun x => (φ x).im := Complex.imCLM.contDiff.comp hφ.1
  have huc : HasCompactSupport fun x => (φ x).re := hφ.2.comp_left Complex.zero_re
  have hwc : HasCompactSupport fun x => (φ x).im := hφ.2.comp_left Complex.zero_im
  have dre : ∀ x, fderiv ℝ (fun x => (φ x).re) x v = (fderiv ℝ φ x v).re := fun x => by
    have : HasFDerivAt (fun x => (φ x).re) (Complex.reCLM.comp (fderiv ℝ φ x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hd x).hasFDerivAt
    simp [this.fderiv]
  have dim : ∀ x, fderiv ℝ (fun x => (φ x).im) x v = (fderiv ℝ φ x v).im := fun x => by
    have : HasFDerivAt (fun x => (φ x).im) (Complex.imCLM.comp (fderiv ℝ φ x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hd x).hasFDerivAt
    simp [this.fderiv]
  have key : ∀ {F : Pos N → ℂ} {c : Pos N → ℝ}, LocallyIntegrable F → Continuous c →
      HasCompactSupport c → Integrable fun x => F x * (c x : ℂ) := by
    intro F c hF hc hcc
    have := hF.integrable_smul_left_of_hasCompactSupport hc hcc
    simpa only [Complex.real_smul, mul_comm] using this
  have cu' : Continuous fun x => fderiv ℝ (fun x => (φ x).re) x v :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have cw' : Continuous fun x => fderiv ℝ (fun x => (φ x).im) x v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 := key hf cu' (huc.fderiv_apply ℝ v)
  have i2 := key hf cw' (hwc.fderiv_apply ℝ v)
  have i3 := key hg hu.continuous huc
  have i4 := key hg hw.continuous hwc
  have e1 := h _ hu huc
  have e2 := h _ hw hwc
  rw [← hv] at e1 e2
  have L : ∫ x, f x * partialDeriv φ j a x
      = (∫ x, f x * ((fderiv ℝ (fun x => (φ x).re) x v : ℝ) : ℂ))
        + (∫ x, f x * ((fderiv ℝ (fun x => (φ x).im) x v : ℝ) : ℂ)) * Complex.I := by
    rw [← integral_mul_const, ← integral_add i1 (i2.mul_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [partialDeriv, ← hv, dre, dim]
    rw [mul_assoc, ← mul_add, Complex.re_add_im]
  have R : ∫ x, g x * φ x
      = (∫ x, g x * ((φ x).re : ℂ)) + (∫ x, g x * ((φ x).im : ℂ)) * Complex.I := by
    rw [← integral_mul_const, ← integral_add i3 (i4.mul_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_assoc, ← mul_add, Complex.re_add_im]
  rw [L, R, e1, e2]
  ring

/-- For locally integrable functions, `HasWeakPartial` (complex test functions, no conjugation)
is the usual weak derivative defined with real test functions. -/
theorem hasWeakPartial_iff_real {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) :
    HasWeakPartial f g j a ↔ HasWeakPartialReal f g j a :=
  ⟨HasWeakPartial.real, HasWeakPartialReal.complex hf hg⟩

/-- `HasWeakPartial` only depends on the almost everywhere classes of the two functions. -/
theorem HasWeakPartial.congr_ae {N : ℕ} {f f' g g' : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h : HasWeakPartial f g j a) (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    HasWeakPartial f' g' j a := by
  intro φ hφ
  have e₁ : ∫ x, f' x * partialDeriv φ j a x = ∫ x, f x * partialDeriv φ j a x :=
    integral_congr_ae (by filter_upwards [hf] with x hx; rw [hx])
  have e₂ : ∫ x, g' x * φ x = ∫ x, g x * φ x :=
    integral_congr_ae (by filter_upwards [hg] with x hx; rw [hx])
  rw [e₁, e₂]
  exact h φ hφ

/-- The weak partial derivative is unique almost everywhere (among locally integrable
functions). -/
theorem HasWeakPartial.ae_eq {N : ℕ} {f g₁ g₂ : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h₁ : HasWeakPartial f g₁ j a) (h₂ : HasWeakPartial f g₂ j a)
    (hg₁ : LocallyIntegrable g₁) (hg₂ : LocallyIntegrable g₂) : g₁ =ᵐ[volume] g₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq hg₁ hg₂ fun φ hφ hφc => ?_
  have h := isTestFunction_ofReal hφ hφc
  have e : ∫ x, g₁ x * (φ x : ℂ) = ∫ x, g₂ x * (φ x : ℂ) :=
    neg_injective ((h₁ _ h).symm.trans (h₂ _ h))
  simpa only [Complex.real_smul, mul_comm] using e

/-! ## 4. Almost everywhere invariance -/

/-- The kinetic energy is determined by the almost everywhere class of the wavefunction: the
bundled field `grad` carries no extra freedom. -/
theorem H1State.kinetic_congr {N : ℕ} {Φ Φ' : H1State N}
    (h : ∀ s, Φ.ψ s =ᵐ[volume] Φ'.ψ s) : Φ.kinetic = Φ'.kinetic := by
  simp only [H1State.kinetic]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  have e : Φ.grad j a s =ᵐ[volume] Φ'.grad j a s :=
    ((Φ.weak j a s).congr_ae (h s) (ae_eq_refl _)).ae_eq (Φ'.weak j a s)
      ((Φ.grad_memLp j a s).locallyIntegrable one_le_two)
      ((Φ'.grad_memLp j a s).locallyIntegrable one_le_two)
  filter_upwards [e] with x hx
  rw [hx]

/-- The squared norm is determined by the almost everywhere class of the wavefunction. -/
theorem H1State.normSq_congr {N : ℕ} {Φ Φ' : H1State N}
    (h : ∀ s, Φ.ψ s =ᵐ[volume] Φ'.ψ s) : Φ.normSq = Φ'.normSq := by
  simp only [H1State.normSq]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [h s] with x hx
  rw [hx]

/-- The potential energy is determined by the almost everywhere class of the wavefunction. -/
theorem H1State.potential_congr {N : ℕ} (mol : Molecule) {Φ Φ' : H1State N}
    (h : ∀ s, Φ.ψ s =ᵐ[volume] Φ'.ψ s) : Φ.potential mol = Φ'.potential mol := by
  simp only [H1State.potential]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [h s] with x hx
  rw [hx]

/-- The energy is determined by the almost everywhere class of the wavefunction. -/
theorem energy_congr {N : ℕ} (κ g : ℝ) (mol : Molecule) {Φ Φ' : H1State N}
    (h : ∀ s, Φ.ψ s =ᵐ[volume] Φ'.ψ s) : energy κ g mol Φ = energy κ g mol Φ' := by
  rw [energy, energy, H1State.kinetic_congr h, H1State.potential_congr mol h]

/-- Requiring antisymmetry at every point loses no state.  If `ψ₀`, `grad₀` satisfy all the
requirements of `H1State` except that the antisymmetry identity holds only almost everywhere (for
each permutation), then the antisymmetrization `(1/N!) Σ_π (−1)^π π·ψ₀` of AOZ (1.11) is an
`H1State` with the same weak gradient whose wavefunction is almost everywhere equal to `ψ₀`.
By `normSq_congr`, `kinetic_congr` and `potential_congr` it has the same norm and energies. -/
theorem exists_h1State_of_ae_antisymm {N : ℕ} (ψ₀ : Wavefn N) (grad₀ : Fin N → Fin 3 → Wavefn N)
    (h2 : ∀ s, MemLp (ψ₀ s) 2 volume)
    (hg : ∀ j a s, MemLp (grad₀ j a s) 2 volume)
    (hw : ∀ j a s, HasWeakPartial (ψ₀ s) (grad₀ j a s) j a)
    (ha : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N),
      ∀ᵐ x : Pos N, ψ₀ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ₀ s x)
    (hc : ∀ s,
      (∀ (j : Fin N) (y : E3), Integrable (fun x : Pos N => ‖ψ₀ s x‖ ^ 2 / ‖x j - y‖)) ∧
      (∀ j k : Fin N, j ≠ k → Integrable (fun x : Pos N => ‖ψ₀ s x‖ ^ 2 / ‖x j - x k‖))) :
    ∃ Φ : H1State N, (∀ s, Φ.ψ s =ᵐ[volume] ψ₀ s) ∧ Φ.grad = grad₀ := by
  have hsq : ∀ π : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := fun π => by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  let ψ : Wavefn N := fun s x => (N.factorial : ℂ)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ₀ (s ∘ π) (x ∘ π)
  have hae : ∀ s, ψ s =ᵐ[volume] ψ₀ s := fun s => by
    have h : ∀ᵐ x : Pos N, ∀ π : Equiv.Perm (Fin N),
        ψ₀ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ₀ s x :=
      ae_all_iff.2 fun π => ha π s
    filter_upwards [h] with x hx
    simp only [ψ, hx, ← mul_assoc, hsq, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel₀ hN, one_mul]
  refine ⟨{ ψ := ψ
            grad := grad₀
            ψ_memLp := fun s => (h2 s).ae_eq (hae s).symm
            grad_memLp := hg
            weak := fun j a s => (hw j a s).congr_ae (hae s).symm (ae_eq_refl _)
            antisymm := fun σ s x => ?_
            coulomb_integrable := fun s => ⟨fun j y => ?_, fun j k hjk => ?_⟩ }, hae, rfl⟩
  · simp only [ψ]
    rw [mul_left_comm ((Equiv.Perm.sign σ : ℤ) : ℂ)]
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    rw [← mul_assoc, ← mul_assoc, hsq, one_mul]
    rfl
  · exact ((hc s).1 j y).congr (by filter_upwards [hae s] with x hx; rw [hx])
  · exact ((hc s).2 j k hjk).congr (by filter_upwards [hae s] with x hx; rw [hx])

/-! ## 5. Zero electrons -/

/-- `Pos 0` has total volume `1`. -/
theorem volume_pos_zero_univ : (volume : Measure (Pos 0)) Set.univ = 1 :=
  Measure.pi_empty_univ _

/-- With no electrons the Coulomb potential is the nuclear repulsion. -/
theorem coulomb_zero (mol : Molecule) (x : Pos 0) : coulomb mol 0 x = nuclearRepulsion mol := by
  simp [coulomb]

/-- With no electrons there is no kinetic energy. -/
theorem H1State.kinetic_zero (Φ : H1State 0) : Φ.kinetic = 0 := by
  simp [H1State.kinetic]

/-- With no electrons the potential energy is the nuclear repulsion times the squared norm. -/
theorem H1State.potential_zero (mol : Molecule) (Φ : H1State 0) :
    Φ.potential mol = nuclearRepulsion mol * Φ.normSq := by
  simp [H1State.potential, H1State.normSq, coulomb_zero, integral_const_mul]

/-- The vacuum: the zero-electron state with wavefunction `1`. -/
noncomputable def vacuum : H1State 0 where
  ψ := fun _ _ => 1
  grad := fun _ _ _ _ => 0
  ψ_memLp := fun _ => by
    have : IsFiniteMeasure (volume : Measure (Pos 0)) := ⟨by simp [volume_pos_zero_univ]⟩
    exact memLp_const 1
  grad_memLp := fun j => j.elim0
  weak := fun j => j.elim0
  antisymm := fun π s x => by simp [Subsingleton.elim π 1]
  coulomb_integrable := fun _ => ⟨fun j => j.elim0, fun j => j.elim0⟩

/-- The vacuum is normalized. -/
theorem vacuum_normSq : vacuum.normSq = 1 := by
  simp [H1State.normSq, vacuum, integral_unique, Measure.real, volume_pos_zero_univ]

/-- With no electrons the set of energies of normalized states is a single point. -/
theorem energySet_zero (κ g : ℝ) (mol : Molecule) :
    energySet κ g 0 mol = {g * nuclearRepulsion mol} := by
  ext e
  simp only [energySet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    simp [energy, H1State.kinetic_zero, H1State.potential_zero, hΦ]
  · rintro rfl
    exact ⟨vacuum, vacuum_normSq, by
      simp [energy, H1State.kinetic_zero, H1State.potential_zero, vacuum_normSq]⟩

/-- **`E_0(Y,Z)` is the nuclear repulsion** (times the coupling constant `g`), for every
molecule. -/
theorem groundEnergy_zero (κ g : ℝ) (mol : Molecule) :
    groundEnergy κ g 0 mol = g * nuclearRepulsion mol := by
  rw [groundEnergy, energySet_zero, csInf_singleton]

/-- `E_0(Y,Z)` in the convention of AL. -/
theorem E_AL_zero (mol : Molecule) : E_AL 0 mol = nuclearRepulsion mol := by
  rw [E_AL, groundEnergy_zero, one_mul]

/-- `E_0(Y,𝒵)` in the convention of AOZ. -/
theorem E_AOZ_zero (α : ℝ) (mol : Molecule) : E_AOZ α 0 mol = α * nuclearRepulsion mol := by
  rw [E_AOZ, groundEnergy_zero]

/-- `E_0(Y,Z)` in hartree atomic units. -/
theorem E_hartree_zero (mol : Molecule) : E_hartree 0 mol = nuclearRepulsion mol := by
  rw [E_hartree, groundEnergy_zero, one_mul]

/-! ## 6. Logic of the headline -/

/-- Upper bounds on `groundEnergy` by trial states need the energy set to be bounded below
(otherwise `sInf` is `0` by convention). -/
theorem groundEnergy_le_energy {κ g : ℝ} {N : ℕ} {mol : Molecule}
    (hb : BddBelow (energySet κ g N mol)) (Φ : H1State N) (hΦ : Φ.normSq = 1) :
    groundEnergy κ g N mol ≤ energy κ g mol Φ :=
  csInf_le hb ⟨Φ, hΦ, rfl⟩

/-- Lower bounds on `groundEnergy` need the energy set to be nonempty (otherwise `sInf` is `0`
by convention). -/
theorem le_groundEnergy {κ g : ℝ} {N : ℕ} {mol : Molecule}
    (hne : (energySet κ g N mol).Nonempty) {c : ℝ}
    (h : ∀ Φ : H1State N, Φ.normSq = 1 → c ≤ energy κ g mol Φ) :
    c ≤ groundEnergy κ g N mol :=
  le_csInf hne (by rintro _ ⟨Φ, hΦ, rfl⟩; exact h Φ hΦ)

/-- A non-neutral allocation of the electrons between two valid systems of nuclei with at least
one nucleus each that is at least as good as the neutral one refutes the neutrality conjecture. -/
theorem not_neutralityConjecture_of_le {κ g : ℝ} {A B : Molecule} (hA : A.Valid) (hB : B.Valid)
    (hAM : 0 < A.M) (hBM : 0 < B.M)
    {N₁ N₂ : ℕ} (hN : N₁ + N₂ = A.totalCharge + B.totalCharge) (hne : N₁ ≠ A.totalCharge)
    (h : groundEnergy κ g N₁ A + groundEnergy κ g N₂ B
      ≤ groundEnergy κ g A.totalCharge A + groundEnergy κ g B.totalCharge B) :
    ¬ NeutralityConjecture κ g :=
  fun hconj => not_lt.2 h (hconj A B hA hB hAM hBM N₁ N₂ hN hne)

/-- `WitnessHartree` refutes the neutrality conjecture in hartree atomic units. -/
theorem WitnessHartree.not_neutralityConjecture (h : WitnessHartree) :
    ¬ NeutralityConjecture (1 / 2) 1 := by
  obtain ⟨A, B, hA, hB, hAM, hBM, -, -, N₁, N₂, h₁, h₂, hlt⟩ := h
  exact not_neutralityConjecture_of_le hA hB hAM hBM (by omega) (by omega) hlt.le

/-! ## 7. Concrete instances -/

/-- A single nucleus of charge `z` at `y`. -/
def Molecule.atom (y : E3) (z : ℕ) : Molecule := ⟨1, fun _ => y, fun _ => z⟩

/-- Two nuclei of charges `z₀`, `z₁` at `y₀`, `y₁`. -/
def Molecule.diatomic (y₀ y₁ : E3) (z₀ z₁ : ℕ) : Molecule := ⟨2, ![y₀, y₁], ![z₀, z₁]⟩

/-- A single nucleus of positive charge is a valid molecule. -/
theorem Molecule.atom_valid (y : E3) {z : ℕ} (hz : 1 ≤ z) : (Molecule.atom y z).Valid :=
  ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b, fun _ => hz⟩

/-- The total charge of a single nucleus. -/
theorem Molecule.totalCharge_atom (y : E3) (z : ℕ) : (Molecule.atom y z).totalCharge = z := by
  change ∑ _m : Fin 1, z = z
  simp

/-- The total charge of two nuclei. -/
theorem Molecule.totalCharge_diatomic (y₀ y₁ : E3) (z₀ z₁ : ℕ) :
    (Molecule.diatomic y₀ y₁ z₀ z₁).totalCharge = z₀ + z₁ := by
  change ∑ m : Fin 2, ![z₀, z₁] m = z₀ + z₁
  simp [Fin.sum_univ_two]

/-- A single nucleus has no nuclear repulsion. -/
theorem nuclearRepulsion_atom (y : E3) (z : ℕ) : nuclearRepulsion (Molecule.atom y z) = 0 := by
  change ∑ l : Fin 1, ∑ m : Fin 1 with l < m, ((z : ℝ) * (z : ℝ)) / ‖y - y‖ = 0
  simp

/-- Two nuclei repel with energy `z₀ z₁ / |y₀ − y₁|`: each pair is counted once. -/
theorem nuclearRepulsion_diatomic (y₀ y₁ : E3) (z₀ z₁ : ℕ) :
    nuclearRepulsion (Molecule.diatomic y₀ y₁ z₀ z₁) = (z₀ : ℝ) * z₁ / ‖y₀ - y₁‖ := by
  change ∑ l : Fin 2, ∑ m : Fin 2 with l < m,
    (((![z₀, z₁] l : ℕ) : ℝ) * ((![z₀, z₁] m : ℕ) : ℝ)) / ‖![y₀, y₁] l - ![y₀, y₁] m‖ = _
  simp [Finset.sum_filter, Fin.sum_univ_two]

/-- One electron and one nucleus (hydrogen-like atom): `I_1 = − z / |x − y|`. -/
theorem coulomb_atom_one (y : E3) (z : ℕ) (x : Pos 1) :
    coulomb (Molecule.atom y z) 1 x = -((z : ℝ) / ‖x 0 - y‖) := by
  change -(∑ j : Fin 1, ∑ _m : Fin 1, (z : ℝ) / ‖x j - y‖)
    + (∑ j : Fin 1, ∑ k : Fin 1 with j < k, 1 / ‖x j - x k‖)
    + nuclearRepulsion (Molecule.atom y z) = _
  simp [nuclearRepulsion_atom, Finset.sum_filter]

/-- Two electrons and one nucleus (helium-like atom):
`I_2 = − z / |x₁ − y| − z / |x₂ − y| + 1 / |x₁ − x₂|`; the electron pair is counted once. -/
theorem coulomb_atom_two (y : E3) (z : ℕ) (x : Pos 2) :
    coulomb (Molecule.atom y z) 2 x
      = -((z : ℝ) / ‖x 0 - y‖ + (z : ℝ) / ‖x 1 - y‖) + 1 / ‖x 0 - x 1‖ := by
  change -(∑ j : Fin 2, ∑ _m : Fin 1, (z : ℝ) / ‖x j - y‖)
    + (∑ j : Fin 2, ∑ k : Fin 2 with j < k, 1 / ‖x j - x k‖)
    + nuclearRepulsion (Molecule.atom y z) = _
  simp [nuclearRepulsion_atom, Finset.sum_filter, Fin.sum_univ_two]

/-- The hypotheses of `NeutralityConjecture` are satisfiable: the statement is not vacuous. -/
theorem exists_nonneutral_allocation :
    ∃ A B : Molecule, A.Valid ∧ B.Valid ∧ 0 < A.M ∧ 0 < B.M ∧ ∃ N₁ N₂ : ℕ,
      N₁ + N₂ = A.totalCharge + B.totalCharge ∧ N₁ ≠ A.totalCharge :=
  ⟨Molecule.atom 0 1, Molecule.atom 0 1, Molecule.atom_valid 0 le_rfl,
    Molecule.atom_valid 0 le_rfl, Nat.one_pos, Nat.one_pos, 0, 2,
    by simp [Molecule.totalCharge_atom], by simp [Molecule.totalCharge_atom]⟩

/-! ## 8. Division by zero in `coulomb` concerns a null set -/

/-- The configurations in which electron `j` sits at the point `y` form a Lebesgue null set. -/
theorem volume_electron_at (N : ℕ) (j : Fin N) (y : E3) :
    volume {x : Pos N | x j = y} = 0 :=
  Measure.pi_hyperplane (fun _ : Fin N => (volume : Measure E3)) j y

/-- The configurations in which two different electrons coincide form a Lebesgue null set. -/
theorem volume_electrons_coincide (N : ℕ) {j k : Fin N} (hjk : j ≠ k) :
    volume {x : Pos N | x j = x k} = 0 := by
  let L : Pos N →ₗ[ℝ] E3 :=
    (LinearMap.proj j : (Fin N → E3) →ₗ[ℝ] E3) - (LinearMap.proj k : (Fin N → E3) →ₗ[ℝ] E3)
  have hset : {x : Pos N | x j = x k} = (LinearMap.ker L : Set (Pos N)) := by
    ext x
    simp [L, sub_eq_zero]
  rw [hset]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hmem : (Pi.single j (EuclideanSpace.single 0 (1 : ℝ)) : Pos N) ∈ LinearMap.ker L := by
    rw [htop]; trivial
  simp [L, Pi.single_eq_of_ne hjk.symm] at hmem

/-- For almost every configuration of the electrons, no denominator occurring in `coulomb`
vanishes: Lean's `a / 0 = 0` is used on a Lebesgue null set only. -/
theorem ae_coulomb_denominators_ne_zero (mol : Molecule) (N : ℕ) :
    ∀ᵐ x : Pos N, (∀ (j : Fin N) (m : Fin mol.M), ‖x j - mol.pos m‖ ≠ 0) ∧
      (∀ j k : Fin N, j ≠ k → ‖x j - x k‖ ≠ 0) := by
  have h1 : ∀ (j : Fin N) (m : Fin mol.M), ∀ᵐ x : Pos N, ‖x j - mol.pos m‖ ≠ 0 := fun j m => by
    have := volume_electron_at N j (mol.pos m)
    filter_upwards [compl_mem_ae_iff.2 this] with x hx
    simpa [sub_eq_zero] using hx
  have h2 : ∀ j k : Fin N, j ≠ k → ∀ᵐ x : Pos N, ‖x j - x k‖ ≠ 0 := fun j k hjk => by
    have := volume_electrons_coincide N hjk
    filter_upwards [compl_mem_ae_iff.2 this] with x hx
    simpa [sub_eq_zero] using hx
  have h1' := (ae_all_iff.2 fun j => ae_all_iff.2 (h1 j))
  have h2' : ∀ᵐ x : Pos N, ∀ j k : Fin N, j ≠ k → ‖x j - x k‖ ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => by
      by_cases hjk : j = k
      · exact Filter.Eventually.of_forall fun _ h => absurd hjk h
      · filter_upwards [h2 j k hjk] with x hx _ using hx
  filter_upwards [h1', h2'] with x hx1 hx2 using ⟨hx1, hx2⟩

end D69N
