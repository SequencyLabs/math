import Results.DiluteGas.Defs
import D69N.Route.Wedge

/-! Antisymmetrised sums for `q` spin states (helpers of package C6).  A port of
`D69N/Route/WedgeAuxAlt.lean`, where the number of spin states is two. -/

set_option autoImplicit false

open MeasureTheory
open D69N (E3 Pos IsTestFunction partialDeriv)
open D69N.A5 (sg)

noncomputable section

namespace Results.DiluteGas.Spins

variable {q N : ℕ}

/-- The antisymmetrisation `∑_π sign(π) Φ(s ∘ π, x ∘ π)`, not normalised. -/
def alt (Φ : (Fin N → Fin q) → Pos N → ℂ) : (Fin N → Fin q) → Pos N → ℂ :=
  fun s x => ∑ π : Equiv.Perm (Fin N), sg π * Φ (s ∘ π) (x ∘ π)

/-- The properties of `Φ` and `H` that make the terms of `alt Φ` equal or disjoint. -/
structure Coset (H : Finset (Equiv.Perm (Fin N))) (A : Set (Pos N))
    (Φ : (Fin N → Fin q) → Pos N → ℂ) : Prop where
  anti : ∀ h ∈ H, ∀ s x, Φ (s ∘ h) (x ∘ h) = sg h * Φ s x
  closed : IsClosed A
  supp : ∀ s x, Φ s x ≠ 0 → x ∈ A
  sep : ∀ (π σ : Equiv.Perm (Fin N)) (x : Pos N), x ∘ π ∈ A → x ∘ σ ∈ A → σ⁻¹ * π ∈ H

variable {H : Finset (Equiv.Perm (Fin N))} {A : Set (Pos N)} {Φ : (Fin N → Fin q) → Pos N → ℂ}

/-- A sum over the spins does not change when the particles are relabelled. -/
theorem sum_spin_perm {M : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin N))
    (f : (Fin N → Fin q) → M) : ∑ s : Fin N → Fin q, f (s ∘ π) = ∑ s, f s :=
  (Equiv.arrowCongr π.symm (Equiv.refl (Fin q))).sum_comp f

/-- `alt Φ` is antisymmetric. -/
theorem antisymm_alt (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin q) (x : Pos N) :
    alt Φ (s ∘ σ) (x ∘ σ) = sg σ * alt Φ s x := by
  change ∑ π : Equiv.Perm (Fin N), sg π * Φ (s ∘ σ ∘ π) (x ∘ σ ∘ π)
    = sg σ * ∑ π : Equiv.Perm (Fin N), sg π * Φ (s ∘ π) (x ∘ π)
  rw [← Equiv.sum_comp (Equiv.mulLeft σ) fun π : Equiv.Perm (Fin N) => sg π * Φ (s ∘ π) (x ∘ π),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Equiv.coe_mulLeft, D69N.A5.sg_mul, mul_assoc, ← mul_assoc (sg σ), D69N.A5.sg_mul_self,
    one_mul]
  rfl

/-- `alt Φ` is a test function. -/
theorem test_alt (hΦ : ∀ s, IsTestFunction (Φ s)) (s : Fin N → Fin q) :
    IsTestFunction (alt Φ s) := by
  constructor
  · exact ContDiff.sum fun π _ => contDiff_const.mul ((hΦ (s ∘ π)).comp_perm π).1
  · have h : alt Φ s = ∑ π : Equiv.Perm (Fin N), fun x => sg π * Φ (s ∘ π) (x ∘ π) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [h]
    exact HasCompactSupport.finset_sum fun π _ => ((hΦ (s ∘ π)).comp_perm π).2.mul_left

/-- `|alt Φ|² = |H| ∑_π |Φ ∘ π|²`. -/
theorem norm_alt_sq (hc : Coset H A Φ) (s : Fin N → Fin q) (x : Pos N) :
    ‖alt Φ s x‖ ^ 2 = H.card * ∑ π : Equiv.Perm (Fin N), ‖Φ (s ∘ π) (x ∘ π)‖ ^ 2 :=
  D69N.A5.norm_sum_sg_sq H (fun π => Φ (s ∘ π) (x ∘ π))
    (fun π h hh => hc.anti h hh (s ∘ π) (x ∘ π))
    fun π σ h1 h2 => hc.sep π σ x (hc.supp _ _ h1) (hc.supp _ _ h2)

/-- The derivatives vanish outside the closed set `A` too. -/
theorem mem_of_partialDeriv_ne_zero (hc : Coset H A Φ) {s : Fin N → Fin q} {j : Fin N}
    {a : Fin 3} {x : Pos N} (h : partialDeriv (Φ s) j a x ≠ 0) : x ∈ A := by
  have h1 : x ∈ tsupport (Φ s) := support_fderiv_subset ℝ fun h2 => h (by simp [partialDeriv, h2])
  exact closure_minimal (fun y hy => hc.supp s y hy) hc.closed h1

/-- `|∂_{j,a} alt Φ|² = |H| ∑_π |(∂_{π⁻¹ j,a} Φ) ∘ π|²`. -/
theorem norm_partialDeriv_alt_sq (hc : Coset H A Φ) (hΦ : ∀ s, IsTestFunction (Φ s))
    (s : Fin N → Fin q) (j : Fin N) (a : Fin 3) (x : Pos N) :
    ‖partialDeriv (alt Φ s) j a x‖ ^ 2 = H.card * ∑ π : Equiv.Perm (Fin N),
      ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a (x ∘ π)‖ ^ 2 := by
  have h0 : ∀ π : Equiv.Perm (Fin N), partialDeriv (fun x => Φ (s ∘ π) (x ∘ π)) j a x
      = partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a (x ∘ π) := fun π => by
    have h1 := D69N.partialDeriv_comp_perm π x ((hΦ (s ∘ π)).1.differentiable (by simp) (x ∘ π))
      (π⁻¹ j) a
    rwa [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
  have h2 : partialDeriv (alt Φ s) j a x
      = ∑ π : Equiv.Perm (Fin N), sg π * partialDeriv (fun x => Φ (s ∘ π) (x ∘ π)) j a x := by
    simp only [← D69N.A5.partialDeriv_const_mul ((hΦ _).comp_perm _)]
    simp only [partialDeriv]
    rw [← sum_apply, ← fderiv_fun_sum]
    · rfl
    · exact fun π _ => (contDiff_const.mul ((hΦ (s ∘ π)).comp_perm π).1).differentiable
        (by simp) x
  rw [h2, D69N.A5.norm_sum_sg_sq H]
  · simp only [h0]
  · intro π h hh
    rw [← D69N.A5.partialDeriv_const_mul ((hΦ _).comp_perm _)]
    congr 1
    funext y
    exact hc.anti h hh (s ∘ π) (y ∘ π)
  · intro π σ h3 h4
    rw [h0] at h3 h4
    exact hc.sep π σ x (mem_of_partialDeriv_ne_zero hc h3) (mem_of_partialDeriv_ne_zero hc h4)

/-- `∑_s ∫ W |alt Φ|² = |H| N! ∑_s ∫ W |Φ|²` for symmetric `W`. -/
theorem pot_alt (hc : Coset H A Φ) {W : Pos N → ℝ}
    (hW : ∀ (π : Equiv.Perm (Fin N)) x, W (x ∘ π) = W x)
    (hi : ∀ s, Integrable fun x => W x * ‖Φ s x‖ ^ 2) :
    ∑ s, ∫ x, W x * ‖alt Φ s x‖ ^ 2
      = H.card * N.factorial * ∑ s, ∫ x, W x * ‖Φ s x‖ ^ 2 := by
  have h1 : ∀ s, ∫ x, W x * ‖alt Φ s x‖ ^ 2
      = H.card * ∑ π : Equiv.Perm (Fin N), ∫ x, W x * ‖Φ (s ∘ π) x‖ ^ 2 := fun s => by
    have h2 : ∀ x, W x * ‖alt Φ s x‖ ^ 2 = H.card * ∑ π : Equiv.Perm (Fin N),
        W (x ∘ π) * ‖Φ (s ∘ π) (x ∘ π)‖ ^ 2 := fun x => by
      rw [norm_alt_sq hc, mul_left_comm, Finset.mul_sum]
      simp only [hW]
    simp only [h2]
    rw [integral_const_mul,
      integral_finsetSum _ fun π _ => D69N.A5.integrable_perm π (hi (s ∘ π))]
    simp only [fun π : Equiv.Perm (Fin N) =>
      D69N.A5.integral_perm π fun x => W x * ‖Φ (s ∘ π) x‖ ^ 2]
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [sum_spin_perm _ fun s => ∫ x, W x * ‖Φ s x‖ ^ 2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

/-- The kinetic energy of `alt Φ` is `|H| N!` times that of `Φ`. -/
theorem kin_alt (hc : Coset H A Φ) (hΦ : ∀ s, IsTestFunction (Φ s)) :
    ∑ s, kinS Finset.univ (alt Φ s)
      = H.card * N.factorial * ∑ s, kinS Finset.univ (Φ s) := by
  have hi : ∀ s j a, Integrable fun x => ‖partialDeriv (Φ s) j a x‖ ^ 2 := fun s j a =>
    ((D69N.memLp_two_iff _).1 ((hΦ s).partialDeriv j a).memLp_two).2
  have h1 : ∀ s j a, ∫ x, ‖partialDeriv (alt Φ s) j a x‖ ^ 2
      = H.card * ∑ π : Equiv.Perm (Fin N), ∫ x, ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2 :=
    fun s j a => by
      simp only [norm_partialDeriv_alt_sq hc hΦ]
      rw [integral_const_mul, integral_finsetSum _ fun π _ =>
        D69N.A5.integrable_perm π (hi (s ∘ π) (π⁻¹ j) a)]
      simp only [fun π : Equiv.Perm (Fin N) =>
        D69N.A5.integral_perm π fun x => ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2]
  have h2 : ∀ π : Equiv.Perm (Fin N), ∑ s : Fin N → Fin q, ∑ j, ∑ a,
      ∫ x, ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2 = ∑ s, kinS Finset.univ (Φ s) := fun π => by
    rw [sum_spin_perm π fun s => ∑ j, ∑ a, ∫ x, ‖partialDeriv (Φ s) (π⁻¹ j) a x‖ ^ 2]
    exact Finset.sum_congr rfl fun s _ =>
      Equiv.sum_comp π⁻¹ fun j => ∑ a, ∫ x, ‖partialDeriv (Φ s) j a x‖ ^ 2
  calc ∑ s, kinS Finset.univ (alt Φ s)
      = H.card * ∑ π : Equiv.Perm (Fin N), ∑ s : Fin N → Fin q, ∑ j, ∑ a,
        ∫ x, ‖partialDeriv (Φ (s ∘ π)) (π⁻¹ j) a x‖ ^ 2 := by
        simp only [kinS, h1, ← Finset.mul_sum]
        congr 1
        refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) Finset.sum_comm
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm
        exact Finset.sum_comm
    _ = _ := by
        simp only [h2]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc]

/-- The normalised antisymmetrisation of a normalised family with disjoint or equal terms. -/
theorem exists_alt (hc : Coset H A Φ) (hH : H.Nonempty) (hΦ : ∀ s, IsTestFunction (Φ s))
    (hm : ∑ s, ∫ x, ‖Φ s x‖ ^ 2 = 1) :
    ∃ Ψ : (Fin N → Fin q) → Pos N → ℂ, QState Ψ ∧
      (∀ T : Set E3, (∀ x ∈ A, ∀ j, x j ∈ T) → InSet T Ψ) ∧
      ∀ (h : ℝ) (W : Pos N → ℝ), (∀ (π : Equiv.Perm (Fin N)) x, W (x ∘ π) = W x) →
        (∀ s, Integrable fun x => W x * ‖Φ s x‖ ^ 2) →
        enS h W Ψ = h ^ 2 * (∑ s, kinS Finset.univ (Φ s)) + ∑ s, ∫ x, W x * ‖Φ s x‖ ^ 2 := by
  set c : ℝ := (Real.sqrt (H.card * N.factorial))⁻¹ with hcdef
  have hpos : (0 : ℝ) < H.card * N.factorial := by
    have := hH.card_pos
    positivity
  have hc1 : c ^ 2 * (H.card * N.factorial) = 1 := by
    rw [hcdef, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hn : ∀ z : ℂ, ‖(c : ℂ) * z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := fun z => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set Ψ : (Fin N → Fin q) → Pos N → ℂ := fun s x => (c : ℂ) * alt Φ s x with hΨ
  have htest : ∀ s, IsTestFunction (Ψ s) := fun s =>
    ⟨contDiff_const.mul (test_alt hΦ s).1, (test_alt hΦ s).2.mul_left⟩
  have hpot : ∀ W : Pos N → ℝ, (∀ (π : Equiv.Perm (Fin N)) x, W (x ∘ π) = W x) →
      (∀ s, Integrable fun x => W x * ‖Φ s x‖ ^ 2) →
      ∑ s, ∫ x, W x * ‖Ψ s x‖ ^ 2 = ∑ s, ∫ x, W x * ‖Φ s x‖ ^ 2 := fun W hW hi => by
    simp only [hΨ, hn, mul_left_comm (W _), integral_const_mul, ← Finset.mul_sum]
    rw [pot_alt hc hW hi, ← mul_assoc, hc1, one_mul]
  have hkin : ∑ s, kinS Finset.univ (Ψ s) = ∑ s, kinS Finset.univ (Φ s) := by
    have h1 : ∀ s, kinS Finset.univ (Ψ s) = c ^ 2 * kinS Finset.univ (alt Φ s) := fun s => by
      have h2 : ∀ j a x, partialDeriv (Ψ s) j a x = (c : ℂ) * partialDeriv (alt Φ s) j a x :=
        fun j a x => D69N.A5.partialDeriv_const_mul (test_alt hΦ s) _ j a x
      simp only [kinS, h2, hn, integral_const_mul, ← Finset.mul_sum]
    simp only [h1, ← Finset.mul_sum]
    rw [kin_alt hc hΦ, ← mul_assoc, hc1, one_mul]
  refine ⟨Ψ, ⟨htest, fun π s x => ?_, ?_⟩, fun T hT s x hx j => ?_, fun h W hW hi => ?_⟩
  · change (c : ℂ) * alt Φ (s ∘ π) (x ∘ π) = sg π * ((c : ℂ) * alt Φ s x)
    rw [antisymm_alt, mul_left_comm]
  · have h1 := hpot (fun _ => 1) (fun _ _ => rfl) fun s => by
      simp only [one_mul]
      exact ((D69N.memLp_two_iff _).1 (hΦ s).memLp_two).2
    simp only [one_mul] at h1
    rw [h1, hm]
  · obtain ⟨π, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
    have h2 := hT _ (hc.supp _ _ (right_ne_zero_of_mul h1)) (π⁻¹ j)
    rwa [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h2
  · rw [enS]
    simp only [en]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hkin, hpot W hW hi]

end Results.DiluteGas.Spins
