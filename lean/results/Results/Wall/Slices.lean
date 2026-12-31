import Results.Wall.Slices.Grad
import Results.Wall.Slices.PoincareWeak

/-! Package A6: fixing one electron of an `H¹` state. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open SlicesAux

/-- `Ξ` is the slice `√(n+1) Φ((x,σ),·)`. -/
structure IsSlice {n : ℕ} (Φ : H1State (n + 1)) (x : E3) (σ : Fin 2) (Ξ : H1State n) : Prop where
  ψ_eq : ∀ s, ∀ᵐ y, Ξ.ψ s y
    = (Real.sqrt ((n : ℝ) + 1) : ℂ) * Φ.ψ (Fin.cons σ s) (Fin.cons x y)
  grad_eq : ∀ j a s, ∀ᵐ y, Ξ.grad j a s y
    = (Real.sqrt ((n : ℝ) + 1) : ℂ) * Φ.grad j.succ a (Fin.cons σ s) (Fin.cons x y)

/-- Almost every slice of an `H¹` state is an `H¹` state. -/
theorem exists_slice {n : ℕ} (Φ : H1State (n + 1)) :
    ∃ Ξ : E3 → Fin 2 → H1State n, ∀ σ, ∀ᵐ x, IsSlice Φ x σ (Ξ x σ) := by
  classical
  have h : ∀ (x : E3) (σ : Fin 2), ∃ Ξ : H1State n,
      (∃ Ξ' : H1State n, IsSlice Φ x σ Ξ') → IsSlice Φ x σ Ξ := by
    intro x σ
    by_cases h : ∃ Ξ' : H1State n, IsSlice Φ x σ Ξ'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨zeroState n, fun h' => absurd h' h⟩
  choose Ξ hΞ using h
  refine ⟨Ξ, fun σ => ?_⟩
  filter_upwards [ae_slice Φ] with x hx
  obtain ⟨Ξ', h1, h2⟩ := hx σ
  exact hΞ x σ ⟨Ξ', fun s => Eventually.of_forall (h1 s),
    fun j a s => Eventually.of_forall (h2 j a s)⟩

/-- The class of the slice is the field. -/
theorem slice_toL2 {n : ℕ} {Φ : H1State (n + 1)} {Ξ : E3 → Fin 2 → H1State n}
    (h : ∀ σ, ∀ᵐ x, IsSlice Φ x σ (Ξ x σ)) (σ : Fin 2) :
    ∀ᵐ x, (Ξ x σ).toL2 = fld Φ.toL2 x σ := by
  have h1 : ∀ᵐ x : E3, ∀ s : Spin n, ∀ᵐ y : Pos n, wf (fld Φ.toL2 x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf Φ.toL2 (Fin.cons σ s) (Fin.cons x y) :=
    ae_all_iff.2 fun s => fld_ae Φ.toL2 σ s
  have h2 : ∀ᵐ x : E3, ∀ s : Spin n, ∀ᵐ y : Pos n,
      wf Φ.toL2 (Fin.cons σ s) (Fin.cons x y) = Φ.ψ (Fin.cons σ s) (Fin.cons x y) :=
    ae_all_iff.2 fun s => by
      have c : ∀ᵐ z, wf Φ.toL2 (Fin.cons σ s) z = Φ.ψ (Fin.cons σ s) z :=
        Φ.coeFn_toL2 (Fin.cons σ s)
      exact ae_ae_cons (p := fun z => wf Φ.toL2 (Fin.cons σ s) z = Φ.ψ (Fin.cons σ s) z) c
  filter_upwards [h σ, h1, h2] with x hx e1 e2
  refine Subtype.ext (PiLp.ext fun s => Lp.ext ?_)
  filter_upwards [(Ξ x σ).coeFn_toL2 s, hx.ψ_eq s, e1 s, e2 s] with y a b c d
  change _ = wf (fld Φ.toL2 x σ) s y
  rw [a, b, c, d]

/-- `Σ_σ ∫ ⟨F(x,·)⟩_{Ξ(x,σ)} dx = (n+1) ⟨F⟩_Φ`. -/
theorem avg_slice {n : ℕ} {Φ : H1State (n + 1)} {Ξ : E3 → Fin 2 → H1State n}
    (h : ∀ σ, ∀ᵐ x, IsSlice Φ x σ (Ξ x σ)) {F : Pos (n + 1) → ℝ} (hm : Measurable F)
    (hF : ∀ s, Integrable fun x => F x * ‖Φ.ψ s x‖ ^ 2) :
    (∀ σ, Integrable fun x => avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ) ∧
      ∑ σ, ∫ x, avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ = ((n : ℝ) + 1) * avg F Φ.ψ := by
  have _ := hm
  set G : Spin (n + 1) → Pos (n + 1) → ℝ := fun t z => F z * ‖Φ.ψ t z‖ ^ 2 with hG
  have key : ∀ σ, ∀ᵐ x : E3, avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ y, G (Fin.cons σ s) (Fin.cons x y) := by
    intro σ
    filter_upwards [h σ] with x hx
    rw [avg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hx.ψ_eq s] with y hy
    rw [hy, ← rt, norm_rt_mul_sq, hG]
    ring
  have hi : ∀ t, Integrable fun x : E3 => ∫ y : Pos n, G t (Fin.cons x y) :=
    fun t => (fubini_cons (hF t)).2.1
  have hs : ∀ σ : Fin 2, Integrable fun x : E3 =>
      ((n : ℝ) + 1) * ∑ s : Spin n, ∫ y : Pos n, G (Fin.cons σ s) (Fin.cons x y) :=
    fun σ => (integrable_finsetSum _ fun s _ => hi (Fin.cons σ s)).const_mul _
  refine ⟨fun σ => (hs σ).congr ((key σ).mono fun x hx => hx.symm), ?_⟩
  have e : ∀ σ, ∫ x, avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ z, G (Fin.cons σ s) z := by
    intro σ
    rw [integral_congr_ae (key σ), integral_const_mul,
      integral_finsetSum _ fun s _ => hi (Fin.cons σ s)]
    exact congrArg _ (Finset.sum_congr rfl fun s _ => (fubini_cons (hF (Fin.cons σ s))).2.2)
  simp only [e]
  rw [← Finset.mul_sum, avg, sum_spin_cons]

/-- The same for the kinetic energy of the other electrons, with a bounded weight `F j` for each
electron `j`. -/
theorem kin_slice {n : ℕ} {Φ : H1State (n + 1)} {Ξ : E3 → Fin 2 → H1State n}
    (h : ∀ σ, ∀ᵐ x, IsSlice Φ x σ (Ξ x σ)) {F : Fin n → Pos (n + 1) → ℝ}
    (hm : ∀ j, Measurable (F j)) {C : ℝ} (hC : ∀ j x, |F j x| ≤ C) :
    (∀ σ, Integrable fun x =>
      ∑ s, ∑ j, ∑ a, ∫ y, F j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2) ∧
    ∑ σ, ∫ x, ∑ s, ∑ j, ∑ a, ∫ y, F j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s, ∑ j : Fin n, ∑ a, ∫ x, F j x * ‖Φ.grad j.succ a s x‖ ^ 2 := by
  set G : Fin n → Fin 3 → Spin (n + 1) → Pos (n + 1) → ℝ :=
    fun j a t z => F j z * ‖Φ.grad j.succ a t z‖ ^ 2 with hG
  have hGi : ∀ j a t, Integrable (G j a t) := fun j a t =>
    ((memLp_two_iff_integrable_sq_norm (Φ.grad_memLp j.succ a t).aestronglyMeasurable).1
      (Φ.grad_memLp j.succ a t)).bdd_mul (c := C) (hm j).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC j x))
  have key : ∀ σ, ∀ᵐ x : E3,
      (∑ s, ∑ j, ∑ a, ∫ y, F j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2)
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∑ j, ∑ a, ∫ y, G j a (Fin.cons σ s) (Fin.cons x y) := by
    intro σ
    filter_upwards [h σ] with x hx
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hx.grad_eq j a s] with y hy
    rw [hy, ← rt, norm_rt_mul_sq, hG]
    ring
  have hi : ∀ j a t, Integrable fun x : E3 => ∫ y : Pos n, G j a t (Fin.cons x y) :=
    fun j a t => (fubini_cons (hGi j a t)).2.1
  have hi1 : ∀ j t, Integrable fun x : E3 => ∑ a, ∫ y : Pos n, G j a t (Fin.cons x y) :=
    fun j t => integrable_finsetSum _ fun a _ => hi j a t
  have hi2 : ∀ t, Integrable fun x : E3 => ∑ j, ∑ a, ∫ y : Pos n, G j a t (Fin.cons x y) :=
    fun t => integrable_finsetSum _ fun j _ => hi1 j t
  have hs : ∀ σ : Fin 2, Integrable fun x : E3 =>
      ((n : ℝ) + 1) * ∑ s : Spin n, ∑ j, ∑ a, ∫ y : Pos n, G j a (Fin.cons σ s) (Fin.cons x y) :=
    fun σ => (integrable_finsetSum _ fun s _ => hi2 (Fin.cons σ s)).const_mul _
  refine ⟨fun σ => (hs σ).congr ((key σ).mono fun x hx => hx.symm), ?_⟩
  have e : ∀ σ, ∫ x, ∑ s, ∑ j, ∑ a, ∫ y, F j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∑ j, ∑ a, ∫ z, G j a (Fin.cons σ s) z := by
    intro σ
    rw [integral_congr_ae (key σ), integral_const_mul,
      integral_finsetSum _ fun s _ => hi2 (Fin.cons σ s)]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    rw [integral_finsetSum _ fun j _ => hi1 j (Fin.cons σ s)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => hi j a (Fin.cons σ s)]
    exact Finset.sum_congr rfl fun a _ => (fubini_cons (hGi j a (Fin.cons σ s))).2.2
  simp only [e]
  rw [← Finset.mul_sum, sum_spin_cons (fun t => ∑ j, ∑ a, ∫ z, G j a t z)]

/-- All electrons have the same kinetic energy in a region. -/
theorem kinOn_eq_first {n : ℕ} (Φ : H1State (n + 1)) {U : Set E3} (hU : MeasurableSet U) :
    kinOn U Φ = ((n : ℝ) + 1) *
      ∑ s, ∑ a, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x 0) * ‖Φ.grad 0 a s x‖ ^ 2 := by
  have _ := hU
  rw [kinOn, Finset.sum_comm, Finset.sum_congr rfl fun j _ => kin_region_eq Φ j 0,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- The gradient in the first electron as a field with values in `Sec n`. -/
theorem exists_grad_fld {n : ℕ} (Φ : H1State (n + 1)) : ∃ G : Fin 3 → E3 → Fin 2 → Sec n,
    (∀ a σ, MemLp (fun x => G a x σ) 2 volume) ∧
    (∀ a σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (G a x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y)) ∧
    ∀ a σ (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • fld Φ.toL2 x σ
        = -∫ x, ((η x : ℝ) : ℂ) • G a x σ := by
  choose G hG hGe using fun (a : Fin 3) (σ : Fin 2) => exists_grad_field Φ a σ
  refine ⟨fun a x σ => G a σ x, hG, fun a σ s => ?_,
    fun a σ η h1 h2 => weak_grad_field Φ a σ (hG a σ) (hGe a σ) η h1 h2⟩
  exact (hGe a σ).mono fun x hx => hx s

/-- A vector whose field has a weak gradient in `L²` is an `H¹` state. -/
theorem h1_of_grad_fld {n : ℕ} (Ψ : Sec (n + 1)) (G : Fin 3 → E3 → Fin 2 → Sec n)
    (h1 : ∀ a σ, MemLp (fun x => G a x σ) 2 volume)
    (h2 : ∀ a σ (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • fld Ψ x σ
        = -∫ x, ((η x : ℝ) : ℂ) • G a x σ) :
    ∃ Φ : H1State (n + 1), Φ.toL2 = Ψ ∧ ∀ a σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (G a x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y) :=
  h1_of_grad Ψ G h1 h2

/-- Poincaré's inequality on a cube of side `s`, with a constant that does not depend on `n`. -/
theorem poincare_cell : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : E3 → Sec n) (G : Fin 3 → E3 → Sec n),
    MemLp u 2 volume → (∀ a, MemLp (G a) 2 volume) →
    (∀ a (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • u x
        = -∫ x, ((η x : ℝ) : ℂ) • G a x) →
    ∀ (s : ℝ) (q : E3), 0 < s →
      ∫ x in cell s q, ‖u x - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, u y‖ ^ 2
        ≤ C * s ^ 2 * ∑ a, ∫ x in cell s q, ‖G a x‖ ^ 2 :=
  ⟨24, by norm_num, fun _ _ _ hu hG weak _ q s0 => poincare_weak hu hG weak s0 q⟩

end Results.Wall
