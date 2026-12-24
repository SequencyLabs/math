/-
A Slater determinant from two real fields.
-/
module

public import Determinant.Energy

/-!
# Two real fields give a Slater determinant

If `V`, `Y : ℝ^d → ℝ^N` are real square integrable fields with
`s² ∫ V_j V_k + t² ∫ Y_j Y_k = δ_{jk}` and `∫ V_j Y_k = ∫ Y_j V_k`, then the functions
`s V_k + i t Y_k` are orthonormal, their density is `s² |V|² + t² |Y|²` and their kinetic energy is
at most `s² energy V + t² energy Y`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N : ℕ}

/-- The `k`-th orbital `s V_k + i t Y_k`, a function with values in `ℂ¹`. -/
def orbital (V Y : Rd d → Vec N) (s t : ℝ) (k : Fin N) (x : Rd d) : Cq 1 :=
  EuclideanSpace.single 0 ((s * V x k : ℂ) + Complex.I * (t * Y x k : ℂ))

theorem memLp_apply {V : Rd d → Vec N} (hV : MemLp V 2 volume) (k : Fin N) :
    MemLp (fun x => V x k) 2 volume := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hV
  exact h

theorem memLp_combine {f g : Rd d → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (s t : ℝ) :
    MemLp (fun x => (s * f x : ℂ) + Complex.I * (t * g x : ℂ)) 2 volume := by
  have h1 : MemLp (fun x => (f x : ℂ)) 2 volume := hf.ofReal
  have h2 : MemLp (fun x => (g x : ℂ)) 2 volume := hg.ofReal
  exact (h1.const_mul (s : ℂ)).add ((h2.const_mul (t : ℂ)).const_mul Complex.I)

theorem memLp_orbital {V Y : Rd d → Vec N} (hV : MemLp V 2 volume) (hY : MemLp Y 2 volume)
    (s t : ℝ) (k : Fin N) : MemLp (orbital V Y s t k) 2 volume := by
  have h := memLp_combine (memLp_apply hV k) (memLp_apply hY k) s t
  refine h.of_le_mul (c := 1) ?_ (.of_forall fun x => by simp [orbital])
  have h3 : Continuous fun z : ℂ => (EuclideanSpace.single 0 z : Cq 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℂ).symm.continuous).comp
      (continuous_single (A := fun _ : Fin 1 => ℂ) 0)
  exact h3.comp_aestronglyMeasurable h.aestronglyMeasurable

theorem norm_orbital_sq (V Y : Rd d → Vec N) (s t : ℝ) (k : Fin N) (x : Rd d) :
    ‖orbital V Y s t k x‖ ^ 2 = s ^ 2 * V x k ^ 2 + t ^ 2 * Y x k ^ 2 := by
  rw [orbital, PiLp.norm_single, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- **A Slater determinant from two real fields.** -/
theorem exists_slater_of_fields {V Y : Rd d → Vec N} (hV : MemLp V 2 volume)
    (hY : MemLp Y 2 volume) {s t : ℝ} {ρ : Rd d → ℝ}
    (hρ : ∀ᵐ x, s ^ 2 * ‖V x‖ ^ 2 + t ^ 2 * ‖Y x‖ ^ 2 = ρ x)
    (hgram : ∀ j k, s ^ 2 * (∫ x, V x j * V x k) + t ^ 2 * (∫ x, Y x j * Y x k) =
      if j = k then 1 else 0)
    (hcross : ∀ j k, ∫ x, V x j * Y x k = ∫ x, Y x j * V x k) :
    ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ ENNReal.ofReal (s ^ 2) * energy V + ENNReal.ofReal (t ^ 2) * energy Y := by
  have hm := memLp_orbital hV hY s t
  refine ⟨fun k => (hm k).toLp, ⟨?_, ?_⟩, ?_⟩
  · rw [orthonormal_iff_ite]
    intro j k
    have hi (f g : Rd d → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
        Integrable (fun x => ((f x * g x : ℝ) : ℂ)) volume :=
      (hf.integrable_mul hg).ofReal
    have h1 : ⟪(hm j).toLp, (hm k).toLp⟫_ℂ = ∫ x,
        (((s ^ 2 : ℝ) : ℂ) * ((V x j * V x k : ℝ) : ℂ) +
          ((t ^ 2 : ℝ) : ℂ) * ((Y x j * Y x k : ℝ) : ℂ)) +
        Complex.I * ((s * t : ℝ) : ℂ) * (((V x j * Y x k : ℝ) : ℂ) -
          ((Y x j * V x k : ℝ) : ℂ)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hm j).coeFn_toLp, (hm k).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, orbital, orbital, EuclideanSpace.inner_single_left]
      simp only [PiLp.single_apply, ite_true, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast
      linear_combination ((t : ℂ) ^ 2 * Y x j * Y x k) * (-Complex.I_sq)
    have a1 := memLp_apply hV
    have a2 := memLp_apply hY
    have h5 := integral_add (μ := (volume : Measure (Rd d)))
      (((hi _ _ (a1 j) (a1 k)).const_mul ((s ^ 2 : ℝ) : ℂ)).add
      ((hi _ _ (a2 j) (a2 k)).const_mul ((t ^ 2 : ℝ) : ℂ)))
      (((hi _ _ (a1 j) (a2 k)).sub (hi _ _ (a2 j) (a1 k))).const_mul
        (Complex.I * ((s * t : ℝ) : ℂ)))
    simp only [Pi.add_apply, Pi.sub_apply] at h5
    rw [h1, h5,
      integral_add ((hi _ _ (a1 j) (a1 k)).const_mul _) ((hi _ _ (a2 j) (a2 k)).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hi _ _ (a1 j) (a2 k)) (hi _ _ (a2 j) (a1 k))]
    simp only [integral_complex_ofReal]
    rw [hcross j k, sub_self, mul_zero, add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, hgram j k]
    split_ifs <;> simp
  · have h2 : ∀ᵐ x, ∀ k, (hm k).toLp (orbital V Y s t k) x = orbital V Y s t k x :=
      ae_all_iff.2 fun k => (hm k).coeFn_toLp
    filter_upwards [h2, hρ] with x hx hx2
    simp_rw [hx, norm_orbital_sq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hx2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  · rw [slaterKinetic, energy, energy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h3 : dirichlet ((hm k).toLp (orbital V Y s t k) : Rd d → Cq 1) =
        dirichlet (orbital V Y s t k) := by
      rw [dirichlet_eq (Lp.memLp _), dirichlet_eq (hm k)]
      exact Kinetic.dirichlet_congr (hm k).coeFn_toLp
    rw [h3]
    exact (dirichlet_single (memLp_combine (memLp_apply hV k) (memLp_apply hY k) s t)).trans
      (dirichlet_combine_le (memLp_apply hV k) (memLp_apply hY k) s t)

end Determinant
