/-
A real field with Gram matrix at most one as a Bessel family.
-/
module

public import Determinant.Energy.Basic

/-!
# Real fields as Bessel families

Let `W : ℝ^d → ℝⁿ` be in `L²` with `∫ ⟪W, u⟫² ≤ |u|²` for all `u`.  Its components, with complex
values, form a Bessel family `fieldFam hW` in `L²(ℝ^d; ℂ)` (`isBessel_fieldFam`) with the density
`|W|²` (`tsum_fieldFam`) and the energy of `W` (`tsum_dirichlet_fieldFam`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate
open Kinetic.Textbook (Rd)

namespace Determinant

variable {d n : ℕ} {W : Rd d → Vec n}

/-- **Bessel's inequality for a real field**: if `∫ ⟪W, u⟫² ≤ |u|²` for all `u`, then
`∑_j (∫ W_j f)² ≤ ∫ f²`. -/
theorem sum_sq_integral_le (hW : MemLp W 2 volume)
    (hG : ∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) {f : Rd d → ℝ} (hf : MemLp f 2 volume) :
    ∑ j, (∫ x, W x j * f x) ^ 2 ≤ ∫ x, f x ^ 2 := by
  set u : Vec n := WithLp.toLp 2 fun j => ∫ x, W x j * f x with hu
  have h1 : ‖u‖ ^ 2 = ∑ j, (∫ x, W x j * f x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hi (j : Fin n) : Integrable fun x => W x j * f x := (memLp_component hW j).integrable_mul hf
  have hWu : MemLp (fun x => ⟪W x, u⟫_ℝ) 2 volume := hW.inner_const (𝕜 := ℝ) u
  have h2 : ∫ x, ⟪W x, u⟫_ℝ * f x = ‖u‖ ^ 2 := by
    have e (x : Rd d) : ⟪W x, u⟫_ℝ * f x = ∑ j, u j * (W x j * f x) := by
      rw [PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ => (hi j).const_mul _, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, sq]
  have h3 : 2 * ∫ x, ⟪W x, u⟫_ℝ * f x ≤ (∫ x, ⟪W x, u⟫_ℝ ^ 2) + ∫ x, f x ^ 2 := by
    rw [← integral_const_mul, ← integral_add hWu.integrable_sq hf.integrable_sq]
    refine integral_mono ((hWu.integrable_mul hf).const_mul 2)
      (hWu.integrable_sq.add hf.integrable_sq) fun x => ?_
    simp only
    nlinarith [sq_nonneg (⟪W x, u⟫_ℝ - f x)]
  have h4 := hG u
  rw [h2] at h3
  rw [← h1]
  linarith

/-- The component `W_j` with complex values is in `L²`. -/
theorem memLp_ofReal_component (hW : MemLp W 2 volume) (j : Fin n) :
    MemLp (fun x => (W x j : ℂ)) 2 volume := (memLp_component hW j).ofReal

/-- The components of a real field as elements of `L²(ℝ^d; ℂ)`. -/
def fieldFam (hW : MemLp W 2 volume) (j : Fin n) : Lp ℂ 2 (volume : Measure (Rd d)) :=
  (memLp_ofReal_component hW j).toLp

/-- The members of the family are the components of `W`. -/
theorem coeFn_fieldFam (hW : MemLp W 2 volume) (j : Fin n) :
    fieldFam hW j =ᵐ[volume] fun x => (W x j : ℂ) := (memLp_ofReal_component hW j).coeFn_toLp

/-- **The components of a real field with Gram matrix at most one form a Bessel family.** -/
theorem isBessel_fieldFam (hW : MemLp W 2 volume)
    (hG : ∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) : Kinetic.IsBessel (fieldFam hW) := by
  refine Kinetic.isBessel_iff_sum_le.2 fun s h => ?_
  have hh : MemLp h 2 volume := Lp.memLp h
  have hre : MemLp (fun x => (h x).re) 2 volume := hh.re
  have him : MemLp (fun x => (h x).im) 2 volume := hh.im
  have e1 (j : Fin n) : ⟪fieldFam hW j, h⟫_ℂ = ∫ x, (W x j : ℂ) * h x := by
    rw [L2.inner_def]
    refine integral_congr_ae ((coeFn_fieldFam hW j).mono fun x hx => ?_)
    simp only
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hi (j : Fin n) : Integrable fun x => (W x j : ℂ) * h x :=
    (memLp_ofReal_component hW j).integrable_mul hh
  have e2 (j : Fin n) : ‖⟪fieldFam hW j, h⟫_ℂ‖ ^ 2 =
      (∫ x, W x j * (h x).re) ^ 2 + (∫ x, W x j * (h x).im) ^ 2 := by
    have r1 : (∫ x, (W x j : ℂ) * h x).re = ∫ x, W x j * (h x).re := by
      refine (integral_re (hi j)).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    have r2 : (∫ x, (W x j : ℂ) * h x).im = ∫ x, W x j * (h x).im := by
      refine (integral_im (hi j)).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
      simp only [RCLike.im_to_complex, Complex.im_ofReal_mul]
    rw [e1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, r1, r2]
    ring
  have e3 : ‖h‖ ^ 2 = (∫ x, (h x).re ^ 2) + ∫ x, (h x).im ^ 2 := by
    rw [← integral_add hre.integrable_sq him.integrable_sq]
    have h5 : ((‖h‖ : ℝ) : ℂ) ^ 2 = ∫ x, ⟪h x, h x⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h).symm.trans (L2.inner_def h h)
    have h6 : ∫ x, ⟪h x, h x⟫_ℂ = ((∫ x, ((h x).re ^ 2 + (h x).im ^ 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have h7 : ((‖h x‖ : ℝ) : ℂ) ^ 2 = (((h x).re ^ 2 + (h x).im ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (h x)).trans h7
    rw [h6] at h5
    exact_mod_cast h5
  refine (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _).trans ?_
  simp_rw [e2]
  rw [Finset.sum_add_distrib, e3]
  exact add_le_add (sum_sq_integral_le hW hG hre) (sum_sq_integral_le hW hG him)

/-- The density of the family is `|W|²`. -/
theorem tsum_fieldFam (hW : MemLp W 2 volume) :
    ∀ᵐ x, ∑' j, ‖fieldFam hW j x‖ₑ ^ 2 = ENNReal.ofReal (‖W x‖ ^ 2) := by
  filter_upwards [ae_all_iff.2 (coeFn_fieldFam hW)] with x hx
  rw [tsum_fintype, Kinetic.ofReal_norm_sq, enorm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx, ← ofReal_norm, Complex.norm_real, ofReal_norm]

/-- The energy of the family is the energy of `W`. -/
theorem tsum_dirichlet_fieldFam (hW : MemLp W 2 volume) :
    ∑' j, Kinetic.dirichlet (fieldFam hW j : Rd d → ℂ) = energy W := by
  rw [tsum_fintype, energy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Kinetic.Textbook.dirichlet_eq (memLp_component hW j),
    Kinetic.dirichlet_congr (coeFn_fieldFam hW j)]
  exact Kinetic.dirichlet_ofReal fun x => W x j

end Determinant
