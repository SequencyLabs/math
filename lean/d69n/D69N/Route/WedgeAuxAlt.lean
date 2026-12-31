/-
D69N formalization, the route to `WitnessHartree`: antisymmetrised sums, for node A5.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.Cutoff
public import D69N.Route.Statements

/-!
# Antisymmetrised sums of functions with disjoint supports (for node A5)

`alt Φ = ∑_π sign(π) Φ ∘ π` is the antisymmetrisation of a wavefunction `Φ` of `N` electrons.
Let `Φ` vanish outside a closed set `A` of configurations, and let `H` be a set of permutations with

* `Φ ∘ h = sign(h) Φ` for `h ∈ H`;
* if `x ∘ π` and `x ∘ σ` are both in `A`, then `σ⁻¹ π ∈ H`.

Then two terms `Φ ∘ π`, `Φ ∘ σ` of the sum are equal up to the sign, or have disjoint supports, so
`|alt Φ|² = |H| ∑_π |Φ ∘ π|²` pointwise, and the same holds for all first derivatives.  Hence
`mean (alt Φ) W = |H| N! mean Φ W` for symmetric `W` (`mean_alt`) and
`kinOn univ (alt Φ) = |H| N! kinOn univ Φ` (`kinOn_alt`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N.A5

variable {N : ℕ}

/-- The sign of a permutation as a complex number. -/
def sg (π : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

theorem sg_mul (π σ : Equiv.Perm (Fin N)) : sg (π * σ) = sg π * sg σ := by
  simp [sg]

theorem sg_mul_self (π : Equiv.Perm (Fin N)) : sg π * sg π = 1 := by
  rw [← sg_mul, sg, Equiv.Perm.sign_mul, Int.units_mul_self]
  simp

theorem norm_sg (π : Equiv.Perm (Fin N)) : ‖sg π‖ = 1 := by
  rw [sg]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- The antisymmetrisation `∑_π sign(π) Φ(s ∘ π, x ∘ π)`, not normalised. -/
noncomputable def alt (Φ : Wavefn N) : Wavefn N := fun s x => ∑ π, sg π * Φ (s ∘ π) (x ∘ π)

theorem antisymm_alt (Φ : Wavefn N) : Antisymm (alt Φ) := by
  intro σ _ s x
  change ∑ π, sg π * Φ (s ∘ σ ∘ π) (x ∘ σ ∘ π) = sg σ * ∑ π, sg π * Φ (s ∘ π) (x ∘ π)
  rw [← Equiv.sum_comp (Equiv.mulLeft σ) fun π : Equiv.Perm (Fin N) => sg π * Φ (s ∘ π) (x ∘ π),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Equiv.coe_mulLeft, sg_mul, mul_assoc, ← mul_assoc (sg σ), sg_mul_self, one_mul]
  rfl

theorem smooth_alt {Φ : Wavefn N} (hΦ : Smooth Φ) : Smooth (alt Φ) := fun s => by
  constructor
  · exact ContDiff.sum fun π _ => contDiff_const.mul ((hΦ (s ∘ π)).comp_perm π).1
  · have h : alt Φ s = ∑ π, fun x => sg π * Φ (s ∘ π) (x ∘ π) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [h]
    exact HasCompactSupport.finset_sum fun π _ => ((hΦ (s ∘ π)).comp_perm π).2.mul_left

/-- A signed sum over permutations whose nonzero terms belong to one coset of `H`, on which they are
equal up to the sign: `|∑_π sign(π) v_π|² = |H| ∑_π |v_π|²`. -/
theorem norm_sum_sg_sq (H : Finset (Equiv.Perm (Fin N))) (v : Equiv.Perm (Fin N) → ℂ)
    (h1 : ∀ π, ∀ h ∈ H, v (π * h) = sg h * v π)
    (h2 : ∀ π σ, v π ≠ 0 → v σ ≠ 0 → σ⁻¹ * π ∈ H) :
    ‖∑ π, sg π * v π‖ ^ 2 = H.card * ∑ π, ‖v π‖ ^ 2 := by
  classical
  by_cases h0 : ∀ π, v π = 0
  · simp [h0]
  · obtain ⟨σ, hσ⟩ := not_forall.1 h0
    have h3 : ∀ h ∉ H, v (σ * h) = 0 := fun h hh => by
      by_contra h4
      exact hh (by simpa using h2 _ _ h4 hσ)
    have h5 : ∑ π, sg π * v π = H.card * (sg σ * v σ) := by
      rw [← Equiv.sum_comp (Equiv.mulLeft σ), ← Finset.sum_subset (Finset.subset_univ H),
        Finset.sum_congr rfl (g := fun _ => sg σ * v σ), Finset.sum_const, nsmul_eq_mul]
      · intro h hh
        rw [Equiv.coe_mulLeft, h1 σ h hh, sg_mul]
        linear_combination (sg σ * v σ) * sg_mul_self h
      · intro h _ hh
        rw [Equiv.coe_mulLeft, h3 h hh, mul_zero]
    have h6 : ∑ π, ‖v π‖ ^ 2 = H.card * ‖v σ‖ ^ 2 := by
      rw [← Equiv.sum_comp (Equiv.mulLeft σ), ← Finset.sum_subset (Finset.subset_univ H),
        Finset.sum_congr rfl (g := fun _ => ‖v σ‖ ^ 2), Finset.sum_const, nsmul_eq_mul]
      · intro h hh
        rw [Equiv.coe_mulLeft, h1 σ h hh, norm_mul, norm_sg, one_mul]
      · intro h _ hh
        rw [Equiv.coe_mulLeft, h3 h hh, norm_zero, zero_pow two_ne_zero]
    rw [h5, h6, norm_mul, norm_mul, norm_sg, one_mul, Complex.norm_natCast]
    ring

/-- The two properties of `Φ` and `H` that make the terms of `alt Φ` equal or disjoint. -/
structure Coset (H : Finset (Equiv.Perm (Fin N))) (A : Set (Pos N)) (Φ : Wavefn N) : Prop where
  /-- `Φ` is antisymmetric under `H`. -/
  anti : ∀ h ∈ H, ∀ s x, Φ (s ∘ h) (x ∘ h) = sg h * Φ s x
  /-- `A` is closed. -/
  closed : IsClosed A
  /-- `Φ` vanishes outside `A`. -/
  supp : ∀ s x, Φ s x ≠ 0 → x ∈ A
  /-- `A ∘ π⁻¹` and `A ∘ σ⁻¹` are disjoint unless `σ⁻¹ π ∈ H`. -/
  sep : ∀ (π σ : Equiv.Perm (Fin N)) (x : Pos N), x ∘ π ∈ A → x ∘ σ ∈ A → σ⁻¹ * π ∈ H

variable {H : Finset (Equiv.Perm (Fin N))} {A : Set (Pos N)} {Φ : Wavefn N}

/-- `|alt Φ|² = |H| ∑_π |Φ ∘ π|²`. -/
theorem norm_alt_sq (hc : Coset H A Φ) (s : Spin N) (x : Pos N) :
    ‖alt Φ s x‖ ^ 2 = H.card * ∑ π : Equiv.Perm (Fin N), ‖Φ (s ∘ π) (x ∘ π)‖ ^ 2 :=
  norm_sum_sg_sq H (fun π => Φ (s ∘ π) (x ∘ π)) (fun π h hh => hc.anti h hh (s ∘ π) (x ∘ π))
    fun π σ h1 h2 => hc.sep π σ x (hc.supp _ _ h1) (hc.supp _ _ h2)

theorem partialDeriv_const_mul {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (c : ℂ) (j : Fin N)
    (a : Fin 3) (x : Pos N) :
    partialDeriv (fun x => c * φ x) j a x = c * partialDeriv φ j a x := by
  rw [partialDeriv, partialDeriv, fderiv_const_mul (hφ.1.differentiable (by simp) x)]
  rfl

/-- The derivatives vanish outside the closed set `A` too. -/
theorem mem_of_partialDeriv_ne_zero (hc : Coset H A Φ) {s : Spin N} {j : Fin N} {a : Fin 3}
    {x : Pos N} (h : partialDeriv (Φ s) j a x ≠ 0) : x ∈ A := by
  have h1 : x ∈ tsupport (Φ s) := support_fderiv_subset ℝ fun h2 => h (by simp [partialDeriv, h2])
  exact closure_minimal (fun y hy => hc.supp s y hy) hc.closed h1

/-- `|∂_{j,a} alt Φ|² = |H| ∑_π |(∂_{π⁻¹ j,a} Φ) ∘ π|²`. -/
theorem norm_partialDeriv_alt_sq (hc : Coset H A Φ) (hΦ : Smooth Φ) (s : Spin N) (j : Fin N)
    (a : Fin 3) (x : Pos N) : ‖partialDeriv (alt Φ s) j a x‖ ^ 2
      = H.card * ∑ π : Equiv.Perm (Fin N),
        ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a (x ∘ π)‖ ^ 2 := by
  have h0 : ∀ π : Equiv.Perm (Fin N), partialDeriv (fun x => Φ (s ∘ π) (x ∘ π)) j a x
      = partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a (x ∘ π) := fun π => by
    have h1 := partialDeriv_comp_perm π x ((hΦ (s ∘ π)).1.differentiable (by simp) (x ∘ π))
      (π⁻¹ j) a
    rwa [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
  have h2 : partialDeriv (alt Φ s) j a x
      = ∑ π, sg π * partialDeriv (fun x => Φ (s ∘ π) (x ∘ π)) j a x := by
    simp only [← partialDeriv_const_mul ((hΦ _).comp_perm _)]
    simp only [partialDeriv]
    rw [← sum_apply, ← fderiv_fun_sum]
    · rfl
    · exact fun π _ => (contDiff_const.mul ((hΦ (s ∘ π)).comp_perm π).1).differentiable
        (by simp) x
  rw [h2, norm_sum_sg_sq H]
  · simp only [h0]
  · intro π h hh
    rw [← partialDeriv_const_mul ((hΦ _).comp_perm _)]
    congr 1
    funext y
    exact hc.anti h hh (s ∘ π) (y ∘ π)
  · intro π σ h3 h4
    rw [h0] at h3 h4
    exact hc.sep π σ x (mem_of_partialDeriv_ne_zero hc h3) (mem_of_partialDeriv_ne_zero hc h4)

/-- `∫ F(x ∘ σ) dx = ∫ F(x) dx`. -/
theorem integral_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin N)) (F : Pos N → E) : ∫ x, F (x ∘ σ) = ∫ x, F x :=
  (measurePreserving_comp_perm σ).integral_comp (permHomeomorph σ).measurableEmbedding F

theorem integrable_perm {E : Type*} [NormedAddCommGroup E]
    (σ : Equiv.Perm (Fin N)) {F : Pos N → E} (hF : Integrable F) :
    Integrable fun x : Pos N => F (x ∘ σ) :=
  (measurePreserving_comp_perm σ).integrable_comp_of_integrable hF

/-- `∑_s f(s ∘ π) = ∑_s f(s)`. -/
theorem sum_spin_perm {M : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin N)) (f : Spin N → M) :
    ∑ s : Spin N, f (s ∘ π) = ∑ s, f s :=
  (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))).sum_comp f

/-- Means of symmetric functions: `⟨W⟩_{alt Φ} = |H| N! ⟨W⟩_Φ`. -/
theorem mean_alt (hc : Coset H A Φ) {W : Pos N → ℝ}
    (hW : ∀ (π : Equiv.Perm (Fin N)) x, W (x ∘ π) = W x)
    (hi : ∀ s, Integrable fun x => W x * ‖Φ s x‖ ^ 2) :
    mean (alt Φ) W = H.card * N.factorial * mean Φ W := by
  have h1 : ∀ s, ∫ x, W x * ‖alt Φ s x‖ ^ 2
      = H.card * ∑ π : Equiv.Perm (Fin N), ∫ x, W x * ‖Φ (s ∘ π) x‖ ^ 2 := fun s => by
    have h2 : ∀ x, W x * ‖alt Φ s x‖ ^ 2 = H.card * ∑ π : Equiv.Perm (Fin N),
        W (x ∘ π) * ‖Φ (s ∘ π) (x ∘ π)‖ ^ 2 := fun x => by
      rw [norm_alt_sq hc, mul_left_comm, Finset.mul_sum]
      simp only [hW]
    simp only [h2]
    rw [integral_const_mul, integral_finsetSum _ fun π _ => integrable_perm π (hi (s ∘ π))]
    simp only [fun π : Equiv.Perm (Fin N) => integral_perm π fun x => W x * ‖Φ (s ∘ π) x‖ ^ 2]
  simp only [mean, h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [sum_spin_perm _ fun s => ∫ x, W x * ‖Φ s x‖ ^ 2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

/-- `∑_{s,j,a} ∫ |∂_{j,a} alt Φ|² = |H| N! ∑_{s,j,a} ∫ |∂_{j,a} Φ|²`. -/
theorem kinOn_alt (hc : Coset H A Φ) (hΦ : Smooth Φ) :
    kinOn Finset.univ (alt Φ) = H.card * N.factorial * kinOn Finset.univ Φ := by
  have hi : ∀ s j a, Integrable fun x => ‖partialDeriv (Φ s) j a x‖ ^ 2 := fun s j a =>
    ((memLp_two_iff _).1 ((hΦ s).partialDeriv j a).memLp_two).2
  have h1 : ∀ s j a, ∫ x, ‖partialDeriv (alt Φ s) j a x‖ ^ 2
      = H.card * ∑ π : Equiv.Perm (Fin N), ∫ x, ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2 :=
    fun s j a => by
      simp only [norm_partialDeriv_alt_sq hc hΦ]
      rw [integral_const_mul, integral_finsetSum _ fun π _ =>
        integrable_perm π (hi (s ∘ π) (π⁻¹ j) a)]
      simp only [fun π : Equiv.Perm (Fin N) =>
        integral_perm π fun x => ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2]
  have h2 : ∀ π : Equiv.Perm (Fin N), ∑ s : Spin N, ∑ j, ∑ a,
      ∫ x, ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2 = kinOn Finset.univ Φ := fun π => by
    rw [sum_spin_perm π fun s => ∑ j, ∑ a, ∫ x, ‖partialDeriv (Φ s) (π⁻¹ j) a x‖ ^ 2]
    exact Finset.sum_congr rfl fun s _ =>
      Equiv.sum_comp π⁻¹ fun j => ∑ a, ∫ x, ‖partialDeriv (Φ s) j a x‖ ^ 2
  calc kinOn Finset.univ (alt Φ) = H.card * ∑ π : Equiv.Perm (Fin N), ∑ s : Spin N, ∑ j, ∑ a,
        ∫ x, ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2 := by
        simp only [kinOn, h1, ← Finset.mul_sum]
        congr 1
        refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) Finset.sum_comm
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm
        exact Finset.sum_comm
    _ = _ := by
        simp only [h2]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc]

end D69N.A5
