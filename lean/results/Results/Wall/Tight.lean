import Results.Wall.Tight.Core
import Results.Wall.Tight.Kinetic

/-! Package A50: few modes carry almost all electrons of the window. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open TightAux

/-- Moving an orbital by `0` does nothing. -/
theorem TightAux.shiftOrb_zero (φ : Orbital) : shiftOrb 0 φ = φ := by
  refine Lp.ext ((shiftOrb_ae 0 φ).mono fun x hx => ?_)
  rw [hx, sub_zero]

/-- A function of a test vanishes outside the window. -/
theorem TightAux.suppIn_of_smoothIn {U : Set E3} {φ : Orbital} (h : SmoothIn U φ) :
    SuppIn U φ := by
  obtain ⟨φ', _, _, hts, hae⟩ := h
  refine hae.mono fun x hx hxU => ?_
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport fun hc => hxU (hts hc)

/-- The sum over the modes of a test at `0` is the sum over its functions. -/
theorem TightAux.sum_modes {ρ : ℝ} (T : Test ρ) (F : Orbital → ℝ) :
    ((T.modes 0).map F).sum = ∑ i, F (Sum.elim (Sum.elim T.f T.g) T.h i) := by
  have h : shiftOrb (0 : E3) = id := funext fun φ => TightAux.shiftOrb_zero φ
  rw [Test.modes, h, List.map_id]
  simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

/-- Few orbitals of the window carry almost all electrons of the window, up to the kinetic energy
in the ball of radius `5ρ`. -/
theorem tests_tight {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (v : Fin m → Orbital) (ε₁ : ℝ), (∀ i, SuppIn (win ρ 0) (v i)) ∧ 0 < ε₁ ∧
      ∀ T : Test ρ, (∀ i, ∃ v' ∈ Submodule.span ℂ
          (Set.range (Sum.elim (Sum.elim T.f T.g) T.h)), ‖v i - v'‖ ≤ ε₁) →
        ∀ (n : ℕ) (φ : H1State (n + 1)), avg (cnt (win ρ 0)) φ.ψ
            - ((T.modes 0).map fun w => ‖ann w φ.toL2‖ ^ 2).sum
          ≤ ε * (kinOn (Metric.ball 0 (5 * ρ)) φ + avg (cnt (win ρ 0)) φ.ψ) := by
  obtain ⟨CP, hCP, hP⟩ := poincare_cell
  obtain ⟨m, v, ε₁, hv, hε₁, h⟩ := core hρ hε hCP
  refine ⟨m, v, ε₁, hv, hε₁, fun T hT n φ => ?_⟩
  obtain ⟨G, hGm, hGae, hGw⟩ := exists_grad_fld φ
  have hsupp : ∀ i, SuppIn (Metric.ball (0 : E3) (4 * ρ)) (Sum.elim (Sum.elim T.f T.g) T.h i) :=
    fun i => TightAux.suppIn_of_smoothIn (T.smooth i)
  have hF : ∀ σ, MemLp (fun x => fld φ.toL2 x σ) 2 volume := (isFld_fld φ.toL2).memLp
  have main := h _ (Sum.elim (Sum.elim T.f T.g) T.h) T.orth hsupp hT (Sec n)
    (fun σ x => fld φ.toL2 x σ) (fun a σ x => G a x σ) hF hGm
    (fun σ s q hs => hP n (fun x => fld φ.toL2 x σ) (fun a x => G a x σ) (hF σ)
      (fun a => hGm a σ) (fun a η hη hc => hGw a σ η hη hc) s q hs)
  -- the number of electrons in the window
  have hn : avg (cnt (win ρ 0)) φ.ψ = ∑ σ, ∫ x,
      (Metric.ball (0 : E3) (4 * ρ)).indicator (fun _ => (1 : ℝ)) x * ‖fld φ.toL2 x σ‖ ^ 2 := by
    have h1 : avg (cnt (win ρ 0)) φ.ψ = avg (cnt (win ρ 0)) (wf φ.toL2) := by
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
      have c : ∀ᵐ x, wf φ.toL2 s x = φ.ψ s x := φ.coeFn_toL2 s
      filter_upwards [c] with x hx
      rw [hx]
    have hm : Measurable ((Metric.ball (0 : E3) (4 * ρ)).indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator measurableSet_ball
    have hb : ∀ x, |(Metric.ball (0 : E3) (4 * ρ)).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      intro x
      rw [← Real.norm_eq_abs]
      refine (norm_indicator_le_norm_self _ _).trans ?_
      simp
    exact h1.trans (integral_fld_sq φ.toL2 hm hb).symm
  -- the annihilation operators of the modes
  have ha : ((T.modes 0).map fun w => ‖ann w φ.toL2‖ ^ 2).sum
      = ∑ i, ‖∑ σ, ∫ x, conj ((Sum.elim (Sum.elim T.f T.g) T.h i x) σ) • fld φ.toL2 x σ‖ ^ 2 := by
    rw [sum_modes T fun w => ‖ann w φ.toL2‖ ^ 2]
    exact Finset.sum_congr rfl fun i _ => by rw [(isFld_fld φ.toL2).ann_eq]
  -- the kinetic energy
  have hk := sum_integral_grad_eq_kinOn φ G hGm hGae
    (U := Metric.ball (0 : E3) (5 * ρ)) measurableSet_ball
  rw [hn, ha, ← hk]
  exact main

end Results.Wall
