module

public import NextOrder.Fourth.DefsGauss

/-!
# The number of spherical harmonics (A3d)

A homogeneous harmonic polynomial `p` of degree `l` is determined by the coefficients of the
monomials `x^α` with `α₀ ≤ 1`: the equation `Δp = 0` gives the others by recursion.  So the
dimension is at most `C(l+d-1,d-1) - C(l+d-3,d-1) = mult d l`.

The first section has the rules for the integral `sph` over the unit sphere.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology MvPolynomial
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

namespace G12

variable {d : ℕ}

/-! ### Rules for `sph` -/

theorem integrable_sph {f : Pos d → ℝ} (hf : Continuous f) :
    Integrable (fun e : Metric.sphere (0 : Pos d) 1 => f e)
      (volume : Measure (Pos d)).toSphere :=
  (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem sph_congr {f g : Pos d → ℝ} (h : ∀ x : Pos d, ‖x‖ = 1 → f x = g x) : sph f = sph g :=
  integral_congr_ae (.of_forall fun e => h e (by simp))

theorem sph_const_mul (c : ℝ) (f : Pos d → ℝ) : sph (fun x => c * f x) = c * sph f :=
  integral_const_mul _ _

theorem sph_add {f g : Pos d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sph (fun x => f x + g x) = sph f + sph g :=
  integral_add (integrable_sph hf) (integrable_sph hg)

theorem sph_sub {f g : Pos d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sph (fun x => f x - g x) = sph f - sph g :=
  integral_sub (integrable_sph hf) (integrable_sph hg)

theorem sph_sum {ι : Type*} (s : Finset ι) {f : ι → Pos d → ℝ} (hf : ∀ i, Continuous (f i)) :
    sph (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, sph (f i) :=
  integral_finsetSum s fun i _ => integrable_sph (hf i)

theorem sph_nonneg {f : Pos d → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ sph f :=
  integral_nonneg fun e => h e

theorem continuous_ev (p : MvPolynomial (Fin d) ℝ) : Continuous (ev p) :=
  p.continuous_eval.comp (by fun_prop)

/-! ### The recursion for the coefficients -/

theorem eq_zero_of_coeff {p : MvPolynomial (Fin d) ℝ} (i₀ : Fin d)
    (hp : ∑ j, pderiv j (pderiv j p) = 0) (h0 : ∀ α : Fin d →₀ ℕ, α i₀ ≤ 1 → p.coeff α = 0) :
    p = 0 := by
  have key (n : ℕ) : ∀ α : Fin d →₀ ℕ, α i₀ = n → p.coeff α = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro α hα
      by_cases hn : n ≤ 1
      · exact h0 α (hα ▸ hn)
      · set β : Fin d →₀ ℕ := α - Finsupp.single i₀ 2 with hβ
        have hα2 : β + Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = α := by
          ext j
          by_cases hj : i₀ = j
          · subst hj; simp [hβ]; omega
          · simp [hβ, Finsupp.single_eq_of_ne' hj]
        have h1 := congrArg (MvPolynomial.lcoeff ℝ β) hp
        rw [map_sum, map_zero, Finset.sum_eq_single i₀] at h1
        · rw [MvPolynomial.lcoeff_apply, coeff_pderiv, coeff_pderiv, hα2] at h1
          have h2 : (0 : ℝ) < ((β + Finsupp.single i₀ 1 : Fin d →₀ ℕ) i₀ : ℕ) + 1 := by positivity
          have h3 : (0 : ℝ) < (β i₀ : ℕ) + 1 := by positivity
          exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h3.ne')).resolve_right h2.ne'
        · intro j _ hj
          rw [MvPolynomial.lcoeff_apply, coeff_pderiv, coeff_pderiv, ih (n - 2) (by omega),
            zero_mul, zero_mul]
          simp [hβ, Finsupp.single_eq_of_ne' hj, hα]
        · intro h; exact absurd (Finset.mem_univ _) h
  exact MvPolynomial.ext _ _ fun α => key _ α rfl

/-- The exponents of degree `l` with `α₀ ≤ 1`. -/
noncomputable def lowExp (i₀ : Fin d) (l : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Finset.univ : Finset (Fin d)).finsuppAntidiag l).filter fun α => α i₀ ≤ 1

theorem card_lowExp_le (hd : 2 ≤ d) (i₀ : Fin d) (l : ℕ) :
    ((lowExp i₀ l).card : ℝ) ≤ mult d l := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d)).finsuppAntidiag l) (fun α => α i₀ ≤ 1)
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (d + l - 1).choose l = (l + d - 1).choose (d - 1) := by
    rw [show d + l - 1 = l + d - 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [h2] at h1
  unfold mult
  split_ifs with hl
  · have h3 : ((Finset.univ : Finset (Fin d)).finsuppAntidiag (l - 2)).card ≤
        (((Finset.univ : Finset (Fin d)).finsuppAntidiag l).filter fun α => ¬ α i₀ ≤ 1).card := by
      refine Finset.card_le_card_of_injOn (fun β => β + Finsupp.single i₀ 2) (fun β hβ => ?_)
        fun β _ γ _ h => add_right_cancel h
      have hβ' : ∑ j, β j = l - 2 := by simpa using hβ
      simp only [Finset.coe_filter, Finset.mem_finsuppAntidiag', Set.mem_ofPred_eq]
      refine ⟨⟨?_, Finset.subset_univ _⟩, by simp⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [add_apply, Finset.sum_add_distrib, hβ', Finsupp.univ_sum_single_apply]
      omega
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
      show d + (l - 2) - 1 = l + d - 3 by omega,
      Nat.choose_symm_of_eq_add (show l + d - 3 = (l - 2) + (d - 1) by omega)] at h3
    have h4 : (lowExp i₀ l).card + (l + d - 3).choose (d - 1) ≤ (l + d - 1).choose (d - 1) := by
      rw [← h1]; exact Nat.add_le_add_left h3 _
    have h5 : ((lowExp i₀ l).card : ℝ) + ((l + d - 3).choose (d - 1) : ℕ) ≤
      ((l + d - 1).choose (d - 1) : ℕ) := by exact_mod_cast h4
    linarith
  · have h4 : (lowExp i₀ l).card ≤ (l + d - 1).choose (d - 1) := by
      rw [← h1]; exact Nat.le_add_right _ _
    rw [sub_zero]; exact_mod_cast h4

end G12

open G12

/-- **A3d.**  The number of harmonics of degree `l` is at most `mult d l`. -/
theorem Harmonics.D_le {d : ℕ} (hd : 2 ≤ d) (H : Harmonics d) (l : ℕ) :
    (H.D l : ℝ) ≤ mult d l := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let comb : (Fin (H.D l) → ℝ) →ₗ[ℝ] MvPolynomial (Fin d) ℝ := Fintype.linearCombination ℝ (H.P l)
  have hcomb (c) : comb c = ∑ i, c i • H.P l i := Fintype.linearCombination_apply ℝ (H.P l) c
  let T : (Fin (H.D l) → ℝ) →ₗ[ℝ] (lowExp i₀ l → ℝ) :=
    LinearMap.pi fun α => (MvPolynomial.lcoeff ℝ α.1).comp comb
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : comb c = 0 := by
      refine eq_zero_of_coeff i₀ ?_ fun α hα => ?_
      · rw [hcomb]
        simp only [map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Derivation.map_smul]
        rw [← Finset.smul_sum, H.harm, smul_zero]
      · by_cases hα2 : α ∈ lowExp i₀ l
        · exact congrFun hc ⟨α, hα2⟩
        · have hh : (comb c).IsHomogeneous l := by
            rw [hcomb]
            exact (homogeneousSubmodule (Fin d) ℝ l).sum_mem fun i _ =>
              (homogeneousSubmodule (Fin d) ℝ l).smul_mem _ (H.homog l i)
          refine hh.coeff_eq_zero fun h => hα2 ?_
          refine Finset.mem_filter.2 ⟨?_, hα⟩
          rw [Finset.mem_finsuppAntidiag']
          exact ⟨h, Finset.subset_univ _⟩
    funext j
    have h2 : sph (fun x => ev (comb c) x * ev (H.P l j) x) = c j := by
      have e (x : Pos d) : ev (comb c) x * ev (H.P l j) x =
          ∑ i, c i * (ev (H.P l i) x * ev (H.P l j) x) := by
        rw [hcomb]; simp [ev, Finset.sum_mul, smul_eval, mul_assoc]
      simp_rw [e]
      rw [sph_sum (f := fun i x => c i * (ev (H.P l i) x * ev (H.P l j) x)) _
        fun i => continuous_const.mul ((continuous_ev _).mul (continuous_ev _))]
      simp_rw [sph_const_mul, H.orth ⟨l, _⟩ ⟨l, _⟩]
      simp
    rw [← h2, h1]
    simp [ev, sph]
  have h := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact (Nat.cast_le.2 h).trans (card_lowExp_le hd i₀ l)

end NextOrder.Fourth.Gauss
