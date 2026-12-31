/-
D69N formalization, the route to `WitnessHartree`: tools for node C6a, first part: the local
equation of the piece of the dimer in relative coordinates, from node C4 (a hypothesis).
-/
module

public import D69N.Route.HydrogenUnit
public import D69N.Route.StatementsStage2
public import D69N.Route.Tensor
public import D69N.Route.Transport

/-!
# The local equation of the localised dimer

C4 is stated for the electrons at the points `x₀`, `x₁` of `ℝ³`; C5, C6a, C6b use the relative
coordinates `(X, Y)`, `x₀ = X`, `x₁ = L e₃ + Y`.

* `C6a.exists_shift`, `C6a.bform_shift`, `C6a.h1N_shift`: `H¹`, the sesquilinear form and the norm
  of `H¹` are transported by a shift of the configuration space; `C6a.local_shift`: so is a local
  equation `|⟨h, (-½Δ + V) f⟩| ≤ K ‖h‖_{H¹}`.
* `C6a.dimPiece_eq`: `dimPiece` is twice the `(↑,↓)` component of the neutral piece of the ground
  state `u 0` of the dimer.
* `C6a.local_of_C4`: C4, applied to two hydrogen units (H9), gives the piece `ψ ∈ H¹`, its local
  equation and `|‖ψ‖² - 1| ≤ C e^{-b/C}`, with `C` depending on `A₀` only.

The proofs of this file are those of the independent check of the stage 2 statements.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C6a

variable {N : ℕ}

/-! ## Shifts of the configuration space -/

/-- The shifted function `f(· + v)` is in `H¹`, with the shifted gradient. -/
theorem exists_shift (f : H1Fun N) (v : Pos N) : ∃ g : H1Fun N,
    (∀ x, g.ψ x = f.ψ (x + v)) ∧ ∀ j a x, g.grad j a x = f.grad j a (x + v) := by
  obtain ⟨g, h1, h2, -⟩ :=
    (A6_TransportEach_holds N (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun j => -v j) 1).2 f
  have hp : ∀ x, pull (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun j => -v j) 1 x = x + v :=
    fun x => by
      funext j
      change x j - -v j = x j + v j
      rw [sub_neg_eq_add]
  refine ⟨g, fun x => by rw [h1, hp], fun j a x => ?_⟩
  have h3 := h2 j a x
  rw [hp] at h3
  rw [Equiv.Perm.one_apply] at h3
  rw [h3, Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [hc.symm]
  · simp

/-- The sesquilinear form is invariant if the potential is shifted too. -/
theorem bform_shift (V : Pos N → ℝ) (v : Pos N) {h f h' f' : H1Fun N}
    (e1 : ∀ x, h'.ψ x = h.ψ (x + v)) (e2 : ∀ j a x, h'.grad j a x = h.grad j a (x + v))
    (e3 : ∀ x, f'.ψ x = f.ψ (x + v)) (e4 : ∀ j a x, f'.grad j a x = f.grad j a (x + v)) :
    bform (fun x => V (x + v)) h' f' = bform V h f := by
  simp only [bform, e1, e2, e3, e4]
  rw [integral_add_right_eq_self (fun x => (V x : ℂ) * (conj (h.ψ x) * f.ψ x)) v]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  exact integral_add_right_eq_self (fun x => conj (h.grad j a x) * f.grad j a x) v

/-- The norm of `H¹` is invariant. -/
theorem h1N_shift (v : Pos N) {h h' : H1Fun N}
    (e1 : ∀ x, h'.ψ x = h.ψ (x + v)) (e2 : ∀ j a x, h'.grad j a x = h.grad j a (x + v)) :
    h'.h1N = h.h1N := by
  simp only [H1Fun.h1N, H1Fun.nSq, e1, e2]
  rw [integral_add_right_eq_self (fun x => ‖h.ψ x‖ ^ 2) v]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  exact integral_add_right_eq_self (fun x => ‖h.grad j a x‖ ^ 2) v

/-- A local equation `|⟨h, (-½Δ + V) f⟩| ≤ K ‖h‖_{H¹}` is transported by a shift. -/
theorem local_shift {V : Pos N → ℝ} {K : ℝ} (v : Pos N) {f : H1Fun N}
    (h : ∀ h : H1Fun N, ‖bform V h f‖ ≤ K * h.h1N) : ∃ f' : H1Fun N,
      (∀ x, f'.ψ x = f.ψ (x + v)) ∧
      ∀ h : H1Fun N, ‖bform (fun x => V (x + v)) h f'‖ ≤ K * h.h1N := by
  obtain ⟨f', e3, e4⟩ := exists_shift f v
  refine ⟨f', e3, fun h' => ?_⟩
  obtain ⟨h₀, e1, e2⟩ := exists_shift h' (-v)
  have a1 : ∀ x, h'.ψ x = h₀.ψ (x + v) := fun x => by rw [e1, add_neg_cancel_right]
  have a2 : ∀ j a x, h'.grad j a x = h₀.grad j a (x + v) := fun j a x => by
    rw [e2, add_neg_cancel_right]
  rw [bform_shift V v a1 a2 e3 e4, h1N_shift v a1 a2]
  exact h h₀

theorem bform_smul (V : Pos N → ℝ) (c : ℂ) (h : H1Fun N) {f g : H1Fun N}
    (e1 : ∀ x, g.ψ x = c * f.ψ x) (e2 : ∀ j a x, g.grad j a x = c * f.grad j a x) :
    bform V h g = c * bform V h f := by
  simp only [bform, e1, e2]
  have h1 : ∀ x, (V x : ℂ) * (conj (h.ψ x) * (c * f.ψ x))
      = c * ((V x : ℂ) * (conj (h.ψ x) * f.ψ x)) := fun x => by ring
  have h2 : ∀ j a x, conj (h.grad j a x) * (c * f.grad j a x)
      = c * (conj (h.grad j a x) * f.grad j a x) := fun j a x => by ring
  simp only [h1, h2, integral_const_mul, ← Finset.mul_sum]
  ring

/-! ## The piece of the dimer -/

/-- The state `u 0` of a dimer unit is a normalised ground state. -/
theorem isGround {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}
    (h : IsDimerUnit L g c u f) : IsGround (dimer L) (u 0) := by
  refine ⟨?_, h.good.ground 0⟩
  have h2 := h.good.frame.2 0 0
  rw [ovl_self, ite_eq_left rfl] at h2
  exact_mod_cast h2

/-- `dimPiece` is twice the component `(↑,↓)` of the neutral piece of the ground state. -/
theorem dimPiece_eq {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}
    (h : IsDimerUnit L g c u f) (χ : Option (Fin 2) → E3 → ℝ) (x : Pos 2) :
    dimPiece χ L f x = 2 * branch χ labD (u 0).ψ ![1, 0] ![x 0, ax L + x 1] := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le]
    norm_num
  simp only [dimPiece, h.comp, branch, labD, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  linear_combination ((χ (some 0) (x 0) : ℂ) * (χ (some 1) (ax L + x 1) : ℂ)
    * (u 0).ψ ![1, 0] ![x 0, ax L + x 1]) * h2

/-- The change to relative coordinates is a shift. -/
theorem add_shift (L : ℝ) (x : Pos 2) : x + ![0, ax L] = ![x 0, ax L + x 1] := by
  funext j
  fin_cases j
  · simp
  · simp [add_comm]

theorem h1N_nonneg (h : H1Fun N) : 0 ≤ h.h1N := Real.sqrt_nonneg _

/-- **C4 in relative coordinates.**  For the dimer at distance `L = b⁸` and every partition of unity
the piece `ψ = dimPiece χ L f` is in `H¹`, `|T(h, ψ) + ⟨h, (𝒱 - δ) ψ⟩| ≤ C e^{-b/C} ‖h‖_{H¹}`,
`T = h_X + h_Y + 1`, `𝒱 = dimInt b L`, `δ = E_D(2) + 1`, and `|‖ψ‖² - 1| ≤ C e^{-b/C}`.  The
constant depends on `A₀` only. -/
theorem local_of_C4 (h4 : C4_LocalEquation) (A₀ : ℝ) (hA : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b → ∀ (g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2)
      (χ : Option (Fin 2) → E3 → ℝ), IsDimerUnit ((b : ℝ) ^ 8) g c u f →
      IsPartition A₀ b (sites2 ((b : ℝ) ^ 8)) χ →
      ∃ ψ : H1Fun 2, (∀ x, ψ.ψ x = dimPiece χ ((b : ℝ) ^ 8) f x) ∧
        (∀ h : H1Fun 2, ‖bform (fun x => pairPot x + dimInt b ((b : ℝ) ^ 8) x
          - (gsE 2 (dimer ((b : ℝ) ^ 8)) + 1)) h ψ‖ ≤ C * Real.exp (-(b : ℝ) / C) * h.h1N) ∧
        |(∫ x, ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2) - 1| ≤ C * Real.exp (-(b : ℝ) / C) := by
  obtain ⟨uH, gH, cH, hU, -⟩ := H9_HydrogenUnit_holds
  obtain ⟨C, hC, H⟩ := h4 {0} {0} 1 1 1 1 uH uH gH gH cH cH _ _ A₀ hU hU (by norm_num)
    (by norm_num) hA
  refine ⟨2 * C, by positivity, fun b hb g c u f χ hD hχ => ?_⟩
  have hCb : C ≤ b := by linarith
  have hb0 : (0 : ℝ) ≤ b := hC.le.trans hCb
  set L : ℝ := (b : ℝ) ^ 8 with hL
  have hL0 : 0 < L := hD.pos
  have hexp : Real.exp (-(b : ℝ) / C) ≤ Real.exp (-(b : ℝ) / (2 * C)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hb0 hC (by linarith)
  obtain ⟨-, H⟩ := H b hCb
  have hg : IsGround (pairY {0} {0} L) (u 0) := by
    rw [pairY_dimer]
    exact isGround hD
  obtain ⟨-, H⟩ := H χ hχ (u 0) hg
  obtain ⟨Hn, H⟩ := H labD (by decide)
  obtain ⟨ψ₀, e0, Hloc⟩ := H ![1, 0]
  obtain ⟨ψ₁, e1, Hloc⟩ := local_shift ![0, ax L] Hloc
  refine ⟨H1Fun.comb 2 0 ψ₁ ψ₁, fun x => ?_, fun h => ?_, ?_⟩
  · change 2 * ψ₁.ψ x + 0 * ψ₁.ψ x = _
    rw [zero_mul, add_zero, e1, e0, add_shift, dimPiece_eq hD]
  · have hV : (fun x : Pos 2 => pairPot x + dimInt b L x - (gsE 2 (dimer L) + 1))
        = fun x : Pos 2 => coulOn {0} (grp labD (some 0)) (x + ![0, ax L])
          + coulOn (shiftY L {0}) (grp labD (some 1)) (x + ![0, ax L])
          + cutInt {0} {0} b L labD (x + ![0, ax L]) - gsE (1 + 1) (pairY {0} {0} L) := by
      funext x
      have h1 := coulOn_labD (L := L) x
      have h2 := cutInt_dimer (b := b) hL0 x
      rw [add_shift, h2, pairY_dimer]
      linear_combination -h1
    rw [hV, bform_smul _ 2 h (f := ψ₁) (fun x => by simp [H1Fun.comb])
      (fun j a x => by simp [H1Fun.comb]), norm_mul]
    have h3 := Hloc h
    have h4 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h4]
    have h5 := h1N_nonneg h
    calc _ ≤ 2 * (C * Real.exp (-(b : ℝ) / C) * h.h1N) := by gcongr
      _ = 2 * C * Real.exp (-(b : ℝ) / C) * h.h1N := by ring
      _ ≤ _ := by gcongr
  · have hb1 : nSq (branch χ labD (u 0).ψ)
        = mean (u 0).ψ fun x => (χ (some 0) (x 0) * χ (some 1) (x 1)) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Filter.Eventually.of_forall
        fun x => ?_)
      simp only [branch, labD, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hb2 : (∫ x, ‖dimPiece χ L f x‖ ^ 2) = 2 * nSq (branch χ labD (u 0).ψ) := by
      rw [hb1, hD.mean_eq, ← integral_const_mul,
        ← integral_add_right_eq_self (fun x : Pos 2 => 2 * ((χ (some 0) (x 0)
          * χ (some 1) (x 1)) ^ 2 * ‖f.ψ x‖ ^ 2)) ![0, ax L]]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [add_shift, dimPiece, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt two_pos.le, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hb2]
    have h6 : (((1 + 1 : ℕ).choose 1 : ℕ) : ℝ) = 2 := by norm_num [Nat.choose]
    rw [h6] at Hn
    refine Hn.trans ?_
    have := Real.exp_pos (-(b : ℝ) / (2 * C))
    nlinarith [Real.exp_pos (-(b : ℝ) / C)]

end C6a

end D69N
