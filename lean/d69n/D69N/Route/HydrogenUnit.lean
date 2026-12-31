/-
D69N formalization, the route to `WitnessHartree`: node H9 of `BLUEPRINT.md`, the hydrogen atom as
a good unit.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.AllCounts
public import D69N.Route.CoreEnergy
public import D69N.Route.HydrogenGap
public import D69N.Route.StatementsStage1

/-!
# Node H9: the hydrogen unit

`H9_HydrogenUnit_holds`: one proton at `0` is a good unit with one electron on the window
`[.13, .47]`, with the frame `φ⊗↑`, `φ⊗↓` (`H9.spinState`), the gap `3/8` and the margin `1/200`,
and its dipole moment is `0`.

## Proof

A state of one electron is a pair of functions `Φ_σ ∈ H¹(ℝ³)` (`H9.part`), without any symmetry.

* Norm, energy and the overlaps with the frame are sums over `σ`, or components: `⟨Φ, H Φ⟩ =
  ∑_σ sform(Φ_σ)` (`H9.energy_eq_sum`), `⟨φ⊗σ, Φ⟩ = ⟨φ, Φ_σ⟩` (`H9.ovl_spinState`).
* Gap: H4 for `Φ_↑` and `Φ_↓`, added (`H9.gap`); `E(1) = -1/2`.
* A bounded function `F` acts on the span of the frame as the number `∫ F φ²` (`H9.scalar`).
* Margins: for `k = 0` they read `½ - t ≥ .03`; for `k ≥ 1` H8 gives
  `E(k) - E(1) + t (k - 1) ≥ (t - ⅛)(k - 1) ≥ (k - 1)/200` (`H9.margin`).
* The dipole integral `∫ x_a φ²` is odd (`H9.dip_spinState`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

open HydrogenGap

namespace H9

/-! ## One-electron states as pairs of functions -/

/-- The spin configurations of one electron are the two values of the spin. -/
theorem sum_spin_one {M : Type*} [AddCommMonoid M] (F : Spin 1 → M) :
    ∑ s, F s = ∑ σ : Fin 2, F fun _ => σ :=
  ((Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp F).symm

/-- The component of a one-electron state for the value `σ` of the spin. -/
noncomputable def part (Φ : H1State 1) (σ : Fin 2) : H1Fun 1 where
  ψ := Φ.ψ fun _ => σ
  grad := fun j a => Φ.grad j a fun _ => σ
  ψ_memLp := Φ.ψ_memLp _
  grad_memLp := fun j a => Φ.grad_memLp j a _
  weak := fun j a => Φ.weak j a _

theorem normSq_eq_sum (Φ : H1State 1) : Φ.normSq = ∑ σ, (part Φ σ).nSq := by
  rw [H1State.normSq, sum_spin_one]
  rfl

/-- With one electron and one proton at `0` the Coulomb energy is `-1/|x|`. -/
theorem coulOn_one (x : Pos 1) : coulOn {0} Finset.univ x = atomPot x := by
  simp only [coulOn, nucRep, atomPot, Fin.sum_univ_one, Finset.sum_singleton, Finset.sum_filter,
    lt_irrefl, ne_eq, not_true_eq_false, ite_false, sub_zero, zero_div, add_zero]

/-- `⟨Φ, H Φ⟩` is the sum of the scalar energies of the two components. -/
theorem energy_eq_sum (Φ : H1State 1) :
    energy (1 / 2) 1 (ofFinset {0}) Φ = ∑ σ, sform atomPot (part Φ σ) := by
  rw [energy_ofFinset, H1State.kinetic, mean, sum_spin_one, sum_spin_one, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [coulOn_one]
  rfl

/-! ## The frame -/

/-- The ground state `φ ⊗ σ` of hydrogen: `φ` for the value `σ` of the spin, `0` for the other. -/
noncomputable def spinState (σ : Fin 2) : H1State 1 :=
  H1State.mk' (fun s x => if s 0 = σ then hydFun.ψ x else 0)
    (fun j a s x => if s 0 = σ then hydFun.grad j a x else 0)
    (fun s => by
      by_cases h : s 0 = σ
      · simpa only [h, ite_true] using hydFun.ψ_memLp
      · simp only [h, ite_false, MemLp.zero'])
    (fun j a s => by
      by_cases h : s 0 = σ
      · simpa only [h, ite_true] using hydFun.grad_memLp j a
      · simp only [h, ite_false, MemLp.zero'])
    (fun j a s => by
      by_cases h : s 0 = σ
      · simpa only [h, ite_true] using hydFun.weak j a
      · simp only [h, ite_false]
        exact fun φ _ => by simp)
    fun π s x => by
      obtain rfl : π = 1 := Subsingleton.elim _ _
      simp

theorem spinState_ψ (σ : Fin 2) (s : Spin 1) (x : Pos 1) :
    (spinState σ).ψ s x = if s 0 = σ then hydFun.ψ x else 0 := rfl

theorem sform_hydFun : sform atomPot hydFun = -(1 / 2) := by
  have h := atomForm_hydFun
  rw [atomForm_self, hydFun_nSq] at h
  linarith

/-- The components of `φ ⊗ σ` have the energies `-1/2` and `0`. -/
theorem sform_part_spinState (σ τ : Fin 2) :
    sform atomPot (part (spinState σ) τ) = if τ = σ then -(1 / 2) else 0 := by
  by_cases h : τ = σ
  · rw [ite_eq_left h, ← sform_hydFun]
    simp only [sform, part, spinState, H1State.mk', h, ite_true]
  · simp [sform, part, spinState, H1State.mk', h]

/-- `φ ⊗ σ` is a ground state. -/
theorem energy_spinState (σ : Fin 2) :
    energy (1 / 2) 1 (ofFinset {0}) (spinState σ) = gsE 1 {0} := by
  rw [energy_eq_sum, gsE_one_singleton]
  simp only [sform_part_spinState, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `⟨φ ⊗ σ, Φ⟩ = ⟨φ, Φ_σ⟩`. -/
theorem ovl_spinState (σ : Fin 2) (Φ : H1State 1) :
    ovl (spinState σ).ψ Φ.ψ = hydFun.ovl (part Φ σ) := by
  rw [ovl, sum_spin_one, Finset.sum_eq_single σ]
  · simp only [spinState_ψ, ite_true]
    rfl
  · intro τ _ h
    simp [spinState_ψ, h]
  · simp

/-- `∑_s ∫ conj(φ⊗σ) F (φ⊗τ) = δ_{στ} ∫ F φ²` for every real function `F`. -/
theorem sum_integral_spinState (F : Pos 1 → ℝ) (σ τ : Fin 2) :
    ∑ s, ∫ x, conj ((spinState σ).ψ s x) * (F x : ℂ) * (spinState τ).ψ s x
      = if σ = τ then ((∫ x : Pos 1, F x * hyd (x 0) ^ 2 : ℝ) : ℂ) else 0 := by
  rw [sum_spin_one, Finset.sum_eq_single σ]
  · by_cases h : σ = τ
    · simp only [spinState_ψ, h, ite_true, hydFun_ψ, Complex.conj_ofReal]
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x => ?_)
      push_cast
      ring
    · simp [spinState_ψ, h]
  · intro ρ _ h
    simp [spinState_ψ, h]
  · simp

/-- `φ⊗↑`, `φ⊗↓` are orthonormal. -/
theorem frame : Frame fun σ => (spinState σ).ψ := by
  refine ⟨fun σ => (spinState σ).ψ_memLp, fun σ τ => ?_⟩
  have h := sum_integral_spinState (fun _ => 1) σ τ
  have h1 : ∫ x : Pos 1, hyd (x 0) ^ 2 = 1 :=
    (integral_pos_one fun z : E3 => hyd z ^ 2).trans integral_hyd_sq
  simp only [Complex.ofReal_one, mul_one, one_mul, h1] at h
  exact h

/-- Functions of the position are scalars on the span of `φ⊗↑`, `φ⊗↓`. -/
theorem scalar : ScalarOn fun σ => (spinState σ).ψ :=
  fun F _ _ _ => ⟨_, sum_integral_spinState F⟩

/-! ## Gap, margins, dipole moment -/

/-- **The gap of hydrogen for states with spin**, by H4 in both components:
`⟨Φ, H Φ⟩ ≥ -½ ‖Φ‖² + ⅜ (‖Φ‖² - ∑_σ |⟨φ⊗σ, Φ⟩|²)`. -/
theorem gap (Φ : H1State 1) :
    gsE 1 {0} * Φ.normSq + 3 / 8 * defect (fun σ => (spinState σ).ψ) Φ.ψ
      ≤ energy (1 / 2) 1 (ofFinset {0}) Φ := by
  have h : ∀ σ, -(1 / 8) * (part Φ σ).nSq - 3 / 8 * ‖hydFun.ovl (part Φ σ)‖ ^ 2
      ≤ sform atomPot (part Φ σ) := fun σ => by
    have h1 := H4_HydrogenGap_holds (part Φ σ)
    have h2 : hydFun.ovl (part Φ σ) = ∫ x : Pos 1, (hyd (x 0) : ℂ) * (part Φ σ).ψ x := by
      simp only [H1Fun.ovl, hydFun_ψ, Complex.conj_ofReal]
    rwa [h2]
  have h3 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h σ
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← normSq_eq_sum,
    ← energy_eq_sum] at h3
  rw [gsE_one_singleton, defect, nSq_state]
  simp only [ovl_spinState]
  linarith

/-- **The charge margins of hydrogen**, by H8:
`E(k) - E(1) + t (k - 1) ≥ |k - 1|/200` for all `k` and `t ∈ [.13, .47]`. -/
theorem margin (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (13 / 100 : ℝ) (47 / 100)) :
    1 / 200 * |(k : ℝ) - (1 : ℕ)| ≤ gsE k {0} - gsE 1 {0} + t * ((k : ℝ) - (1 : ℕ)) := by
  obtain ⟨h1, h2⟩ := ht
  rw [gsE_one_singleton]
  rcases k with _ | k
  · rw [gsE_zero_singleton]
    norm_num
    linarith
  · have h := H8_AllCounts_holds (k + 1) (by omega)
    push_cast at h ⊢
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [add_sub_cancel_right] at h
    rw [add_sub_cancel_right, abs_of_nonneg hk]
    nlinarith

/-- `∫ x_a φ(x)² dx = 0`, because the integrand is odd. -/
theorem integral_coord_mul_hyd_sq (a : Fin 3) : ∫ z : E3, z a * hyd z ^ 2 = 0 := by
  have h := integral_neg_eq_self (fun z : E3 => z a * hyd z ^ 2) volume
  simp only [PiLp.neg_apply, hyd, norm_neg, neg_mul, integral_neg] at h
  simp only [hyd]
  linarith

/-- The dipole moment of `φ ⊗ σ` is `0`. -/
theorem dip_spinState (σ : Fin 2) (a : Fin 3) : dip {0} (spinState σ).ψ a = 0 := by
  have h : ∀ (s : Spin 1) (x : Pos 1), (∑ j, x j a) * ‖(spinState σ).ψ s x‖ ^ 2
      = (if s 0 = σ then 1 else 0) * (x 0 a * hyd (x 0) ^ 2) := fun s x => by
    by_cases hs : s 0 = σ
    · simp [spinState_ψ, hs, hydFun_ψ]
    · simp [spinState_ψ, hs]
  have h1 : ∫ x : Pos 1, x 0 a * hyd (x 0) ^ 2 = 0 :=
    (integral_pos_one fun z : E3 => z a * hyd z ^ 2).trans (integral_coord_mul_hyd_sq a)
  simp only [dip, mean, h, integral_const_mul, h1, mul_zero, Finset.sum_const_zero, sub_zero,
    Finset.sum_singleton, PiLp.zero_apply]

/-- One proton at `0` is a good unit with the frame `φ⊗↑`, `φ⊗↓`, the gap `3/8` and the margin
`1/200` on the window `[.13, .47]`. -/
theorem goodUnit :
    GoodUnit (r := 1) {0} 1 spinState (3 / 8) (1 / 200) (13 / 100) (47 / 100) where
  card_eq := Finset.card_singleton _
  pos := one_pos
  gap_pos := by norm_num
  margin_pos := by norm_num
  frame := frame
  ground := energy_spinState
  gap := gap
  scalar := scalar
  margin := margin

end H9

/-- **H9, the hydrogen unit.**  One proton at `0` with one electron is a good unit on the window
`[.13, .47]`: the ground states `φ⊗↑`, `φ⊗↓`, with `φ(x) = π^{-1/2} e^{-|x|}`, are an orthonormal
frame of the ground space, `⟨Φ, H Φ⟩ ≥ -½ ‖Φ‖² + ⅜ ‖Φ - P Φ‖²` for every state `Φ`, and
`E(k) - E(1) + t (k - 1) ≥ |k - 1|/200` for every number `k` of electrons and `t ∈ [.13, .47]`.  The
dipole moment is `0`. -/
theorem H9_HydrogenUnit_holds : H9_HydrogenUnit :=
  ⟨H9.spinState, 3 / 8, 1 / 200, H9.goodUnit, H9.dip_spinState 0⟩

end D69N
