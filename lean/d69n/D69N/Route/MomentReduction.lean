/-
D69N formalization, node C5 (`C5_MomentReduction`): the quadrupole moment of the stretched dimer in
terms of moments of one electron in the localised relative wavefunction.  Visible hypothesis: C4.
Used and proved: T1, H9.
-/
module

public import D69N.Route.MomentReductionAux
public import D69N.Route.HydrogenUnit

/-!
# C5, reduction of the quadrupole moment to one atom

Let `P = |f|²`, `L = b⁸`, `A(x) = (χ₀(x₁) χ₁(x₂))²` and `A'(x) = A(x₂, x₁)`.  With
`Q(x) = L ((x₁)₃ + (x₂)₃) - 𝒯(x₁) - 𝒯(x₂)` one has `q(L) = ∫ Q P`.

* The exchange `x ↦ (x₂, x₁)` preserves `P` and `Q`, so `∫ Q A' P = ∫ Q A P`.
* The exchange followed by the reflection that exchanges the protons preserves `P` and `A`
  (one radial profile) and maps `H(x) = L (x₁)₃ - 𝒯(x₁)` to `Q - H`, so `∫ Q A P = 2 ∫ H A P`.
* A shift of the second electron gives `2 ∫ H A P = ∫ H |ψ|²`, `ψ` the localised piece.
* The rest `W = 1 - A - A'` has `0 ≤ W ≤ 1` and `∫ W P = 1 - ‖ψ‖² = O(e^{-b/C})` by C4; with
  `|Q| ≤ L (1 + sd)²` and the uniform fourth moment, `∫ Q W P = O(b⁸ e^{-b/2C})`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace D69N

namespace C5

/-! ## Weights and symmetries -/

/-- The weight `(χ₀(x₁) χ₁(x₂))²` of the labelling `labD`. -/
noncomputable def wA (χ : Option (Fin 2) → E3 → ℝ) (x : Pos 2) : ℝ :=
  (χ (some 0) (x 0) * χ (some 1) (x 1)) ^ 2

/-- The exchange of the two electrons. -/
def sw (x : Pos 2) : Pos 2 := x ∘ Equiv.swap 0 1

theorem sw_zero (x : Pos 2) : sw x 0 = x 1 := by simp [sw]

theorem sw_one (x : Pos 2) : sw x 1 = x 0 := by simp [sw]

theorem sw_sw (x : Pos 2) : sw (sw x) = x := by
  funext j
  simp [sw]

theorem measurePreserving_sw : MeasurePreserving sw := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => E3) (Equiv.swap 0 1)).symm
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => E3) (Equiv.swap 0 1)).symm = sw := by
    funext x j
    rfl
  rwa [e] at h

/-- The exchange does not change integrals. -/
theorem integral_sw (F : Pos 2 → ℝ) : ∫ x, F (sw x) = ∫ x, F x :=
  measurePreserving_sw.integral_comp
    (MeasurableEquiv.ofInvolutive sw sw_sw measurePreserving_sw.measurable).measurableEmbedding F

/-- The reflection of the dimer does not change integrals. -/
theorem integral_flip (L : ℝ) (F : Pos 2 → ℝ) : ∫ x, F (C10.flip L x) = ∫ x, F x :=
  (C10.measurePreserving_flip L).integral_comp (MeasurableEquiv.ofInvolutive (C10.flip L)
    (C10.flip_flip L) (C10.measurePreserving_flip L).measurable).measurableEmbedding F

variable {A₀ b L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2} {ζ : ℝ → ℝ}
  {χ : Option (Fin 2) → E3 → ℝ}

/-- Moments of `|f|²` are invariant under the exchange. -/
theorem integral_sw_mul (hD : IsDimerUnit L g c u f) (F : Pos 2 → ℝ) :
    ∫ x, F (sw x) * ‖f.ψ x‖ ^ 2 = ∫ x, F x * ‖f.ψ x‖ ^ 2 := by
  rw [← integral_sw fun x => F x * ‖f.ψ x‖ ^ 2]
  refine integral_congr_ae ?_
  filter_upwards [hD.symm] with x hx
  rw [show f.ψ (sw x) = f.ψ x from hx]

/-- Moments of `|f|²` are invariant under the reflection of the dimer. -/
theorem integral_flip_mul (hD : IsDimerUnit L g c u f) (F : Pos 2 → ℝ) :
    ∫ x, F (C10.flip L x) * ‖f.ψ x‖ ^ 2 = ∫ x, F x * ‖f.ψ x‖ ^ 2 := by
  rw [← integral_flip L fun x => F x * ‖f.ψ x‖ ^ 2]
  refine integral_congr_ae ?_
  filter_upwards [C10.flip_invariant hD] with x hx
  rw [hx]

theorem norm_flip (L : ℝ) (z : E3) :
    ‖ax L + OddCoulomb.reflIsom 2 z‖ = ‖z - ax L‖ ∧
      ‖ax L + OddCoulomb.reflIsom 2 z - ax L‖ = ‖z‖ := by
  have h : ax L + OddCoulomb.reflIsom 2 z = OddCoulomb.reflIsom 2 (z - ax L) := by
    rw [OddCoulomb.reflIsom_apply, OddCoulomb.reflIsom_apply]
    ext i
    fin_cases i <;> simp [ax]
    ring
  exact ⟨by rw [h, LinearIsometryEquiv.norm_map],
    by rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]⟩

/-- **The one radial profile**: `A` is invariant under the exchange followed by the reflection. -/
theorem wA_flip_sw (hχ : IsTwoCut A₀ b L ζ χ) (x : Pos 2) :
    wA χ (C10.flip L (sw x)) = wA χ x := by
  have h0 : ∀ z, χ (some 0) z = ζ (‖z‖ / b) := fun z => by
    rw [hχ.radial]
    simp [sites2]
  have h1 : ∀ z, χ (some 1) z = ζ (‖z - ax L‖ / b) := fun z => by
    rw [hχ.radial]
    simp [sites2]
  rw [wA, wA, h0, h1, h0, h1, C10.flip, C10.flip, sw_zero, sw_one, (norm_flip L (x 1)).1,
    (norm_flip L (x 0)).2]
  ring

/-- The weights of the two neutral labellings add up to at most `1`. -/
theorem wA_add_le (hχ : IsPartition A₀ b (sites2 L) χ) (x : Pos 2) :
    0 ≤ wA χ x ∧ 0 ≤ wA χ (sw x) ∧ wA χ x + wA χ (sw x) ≤ 1 := by
  refine ⟨sq_nonneg _, sq_nonneg _, ?_⟩
  have h0 := hχ.sum_sq (x 0)
  have h1 := hχ.sum_sq (x 1)
  rw [Fintype.sum_option, Fin.sum_univ_two] at h0 h1
  rw [wA, wA, sw_zero, sw_one, mul_pow, mul_pow]
  set p := χ (some 0) (x 0) ^ 2
  set q := χ (some 1) (x 0) ^ 2
  set p' := χ (some 0) (x 1) ^ 2
  set q' := χ (some 1) (x 1) ^ 2
  have hp : 0 ≤ p := sq_nonneg _
  have hq : 0 ≤ q := sq_nonneg _
  have hp' : 0 ≤ p' := sq_nonneg _
  have hq' : 0 ≤ q' := sq_nonneg _
  have e0 : p + q ≤ 1 := by linarith [sq_nonneg (χ none (x 0))]
  have e1 : p' + q' ≤ 1 := by linarith [sq_nonneg (χ none (x 1))]
  nlinarith [mul_nonneg hp hp', mul_nonneg hq hq',
    mul_nonneg (sub_nonneg.2 e0) (add_nonneg hp' hq')]

theorem continuous_wA (hχ : IsPartition A₀ b (sites2 L) χ) : Continuous (wA χ) := by
  have h0 := (hχ.smooth (some 0)).continuous
  have h1 := (hχ.smooth (some 1)).continuous
  unfold wA
  fun_prop

theorem continuous_sw : Continuous sw := by
  unfold sw
  fun_prop

/-! ## The localised piece -/

/-- Moments of the localised piece, in absolute coordinates: `∫ F(X, L e₃ + Y) |ψ|² = 2 ∫ F A P`. -/
theorem integral_dimPiece (χ : Option (Fin 2) → E3 → ℝ) (L : ℝ) (f : H1Fun 2) (F : E3 → ℝ) :
    ∫ x, F (x 0) * ‖dimPiece χ L f x‖ ^ 2 = 2 * ∫ x : Pos 2, F (x 0) * wA χ x * ‖f.ψ x‖ ^ 2 := by
  have hv : ∀ x : Pos 2, x + ![0, ax L] = ![x 0, ax L + x 1] := fun x => by
    funext j
    fin_cases j
    · simp
    · simp [add_comm]
  rw [← integral_const_mul, ← integral_add_right_eq_self
    (fun x : Pos 2 => 2 * (F (x 0) * wA χ x * ‖f.ψ x‖ ^ 2)) ![0, ax L]]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hv, wA, dimPiece, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt two_pos.le, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The norm of the localised piece. -/
theorem integral_dimPiece_sq (χ : Option (Fin 2) → E3 → ℝ) (L : ℝ) (f : H1Fun 2) :
    ∫ x, ‖dimPiece χ L f x‖ ^ 2 = 2 * ∫ x : Pos 2, wA χ x * ‖f.ψ x‖ ^ 2 := by
  have h := integral_dimPiece χ L f fun _ => 1
  simpa only [one_mul] using h

/-- **First clause of C5**, from C4 for two hydrogen atoms: `|‖ψ‖² - 1| ≤ C e^{-b/C}`. -/
theorem norm_piece (h4 : C4_LocalEquation) (hA : 0 < A₀) : ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
    ∀ (g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2) (χ : Option (Fin 2) → E3 → ℝ),
    IsDimerUnit ((b : ℝ) ^ 8) g c u f → IsPartition A₀ b (sites2 ((b : ℝ) ^ 8)) χ →
      |(∫ x, ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2) - 1| ≤ C * Real.exp (-(b : ℝ) / C) := by
  obtain ⟨uH, gH, cH, hU, -⟩ := H9_HydrogenUnit_holds
  obtain ⟨C, hC, H⟩ := h4 {0} {0} 1 1 1 1 uH uH gH gH cH cH _ _ A₀ hU hU (by norm_num)
    (by norm_num) hA
  refine ⟨C, hC, fun b hb g c u f χ hD hχ => ?_⟩
  obtain ⟨-, H⟩ := H b hb
  obtain ⟨-, H⟩ := H χ hχ (u 0) (by rw [pairY_dimer]; exact isGround hD)
  obtain ⟨Hn, -⟩ := H labD (by decide)
  have hb1 : nSq (branch χ labD (u 0).ψ) = mean (u 0).ψ (wA χ) := by
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [branch, labD, wA, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h6 : (((1 + 1 : ℕ).choose 1 : ℕ) : ℝ) = 2 := by norm_num [Nat.choose]
  rw [h6, hb1, hD.mean_eq, ← integral_dimPiece_sq χ ((b : ℝ) ^ 8) f] at Hn
  exact Hn

/-! ## The quadrupole moment -/

/-- `H(x) = L (x₁)₃ - 𝒯(x₁)`. -/
noncomputable def oneQ (L : ℝ) (z : E3) : ℝ := L * z 2 - quad z

/-- `Q(x) = H(x₁) + H(x₂)`: protons minus electrons, about the midpoint of the dimer. -/
noncomputable def twoQ (L : ℝ) (x : Pos 2) : ℝ := oneQ L (x 0) + oneQ L (x 1)

theorem continuous_oneQ (L : ℝ) : Continuous (oneQ L) := by
  unfold oneQ quad
  fun_prop

theorem continuous_twoQ (L : ℝ) : Continuous (twoQ L) := by
  have := continuous_oneQ L
  unfold twoQ
  fun_prop

theorem oneQ_flip (L : ℝ) (z : E3) : oneQ L (ax L + OddCoulomb.reflIsom 2 z) = oneQ L z := by
  rw [OddCoulomb.reflIsom_apply]
  simp [oneQ, quad, ax]
  ring

theorem abs_quad_le (z : E3) : |quad z| ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, quad, abs_le]
  constructor <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

theorem abs_oneQ_le_norm (hL : 0 ≤ L) (z : E3) : |oneQ L z| ≤ L * ‖z‖ + ‖z‖ ^ 2 := by
  have h1 : |z 2| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z 2
  rw [oneQ]
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_quad_le z))
  rw [abs_mul, abs_of_nonneg hL]
  gcongr

/-- `|L z₃ - 𝒯(z)| ≤ L m + m²`, `m` the distance of `z` to the nearest proton. -/
theorem abs_oneQ_le (hL : 0 ≤ L) (z : E3) :
    |oneQ L z| ≤ L * min ‖z‖ ‖z - ax L‖ + min ‖z‖ ‖z - ax L‖ ^ 2 := by
  rcases min_choice ‖z‖ ‖z - ax L‖ with h | h
  · rw [h]
    exact abs_oneQ_le_norm hL z
  · rw [h, ← oneQ_flip, ← (norm_flip L z).1]
    exact abs_oneQ_le_norm hL _

theorem abs_twoQ_le (hL : 1 ≤ L) (x : Pos 2) : |twoQ L x| ≤ L * (1 + sd L x) ^ 2 := by
  have h0 := abs_oneQ_le (zero_le_one.trans hL) (x 0)
  have h1 := abs_oneQ_le (zero_le_one.trans hL) (x 1)
  rw [twoQ, sd]
  set m := min ‖x 0‖ ‖x 0 - ax L‖
  set m' := min ‖x 1‖ ‖x 1 - ax L‖
  have hm : 0 ≤ m := le_min (norm_nonneg _) (norm_nonneg _)
  have hm' : 0 ≤ m' := le_min (norm_nonneg _) (norm_nonneg _)
  have h2 : m ^ 2 + m' ^ 2 ≤ L * (m + m') ^ 2 := by
    nlinarith [mul_nonneg hm hm', mul_nonneg (sub_nonneg.2 hL) (sq_nonneg (m + m'))]
  refine (abs_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  nlinarith [mul_nonneg (zero_le_one.trans hL) (add_nonneg hm hm')]

theorem abs_twoQ_le_wt2 (hL : 1 ≤ L) (x : Pos 2) : |twoQ L x| ≤ L * C10.wt2 x ^ 2 := by
  refine (abs_twoQ_le hL x).trans ?_
  have h0 : min ‖x 0‖ ‖x 0 - ax L‖ ≤ ‖x 0‖ := min_le_left _ _
  have h1 : min ‖x 1‖ ‖x 1 - ax L‖ ≤ ‖x 1‖ := min_le_left _ _
  have h2 := sd_nonneg L x
  have h3 : 1 + sd L x ≤ C10.wt2 x := by
    rw [sd, C10.wt2]
    linarith
  gcongr

/-- `q(L) = ∫ Q |f|²`. -/
theorem qDim_eq (hD : IsDimerUnit L g c u f) (hL : 1 ≤ L) :
    qDim L (u 0).ψ = ∫ x, twoQ L x * ‖f.ψ x‖ ^ 2 := by
  have h : (0 : E3) ≠ ax L := fun h => hD.pos.ne' (by
    simpa [ax] using congrArg (fun v : E3 => v 2) h.symm)
  have hsq := C10.integrable_sq f
  have i1 : Integrable fun x => twoQ L x * ‖f.ψ x‖ ^ 2 :=
    C10.integrable_growth T1_Tails_holds hD (continuous_twoQ L) (abs_twoQ_le_wt2 hL)
  have hn : ∫ x, ‖f.ψ x‖ ^ 2 = 1 := hD.norm
  have e : ∀ x : Pos 2, (∑ j, quad (x j - ax (L / 2))) * ‖f.ψ x‖ ^ 2
      = L ^ 2 / 2 * ‖f.ψ x‖ ^ 2 - twoQ L x * ‖f.ψ x‖ ^ 2 := fun x => by
    rw [Fin.sum_univ_two]
    simp [quad, twoQ, oneQ, ax]
    ring
  rw [qDim, quadMoment, hD.mean_eq, dimer, Finset.sum_pair h]
  simp only [e]
  rw [integral_sub (hsq.const_mul _) i1, integral_const_mul, hn]
  simp [quad, ax]
  ring

/-- Bounded continuous weights keep integrability. -/
theorem integrable_weight (hD : IsDimerUnit L g c u f) {F B : Pos 2 → ℝ} (hF : Continuous F)
    {K : ℝ} (hK : ∀ x, |F x| ≤ K * C10.wt2 x ^ 2) (hB : Continuous B)
    (hB1 : ∀ x, |B x| ≤ 1) : Integrable fun x => F x * B x * ‖f.ψ x‖ ^ 2 :=
  C10.integrable_growth T1_Tails_holds hD (hF.mul hB) (K := K) (n := 2) fun x => by
    rw [abs_mul]
    calc |F x| * |B x| ≤ |F x| * 1 := by gcongr; exact hB1 x
      _ ≤ _ := by rw [mul_one]; exact hK x

theorem abs_oneQ_le_wt2 (hL : 1 ≤ L) (x : Pos 2) (j : Fin 2) :
    |oneQ L (x j)| ≤ 2 * L * C10.wt2 x ^ 2 := by
  have h0 := abs_oneQ_le_norm (zero_le_one.trans hL) (x j)
  have hw := C10.one_le_wt2 x
  have h1 : ‖x j‖ ≤ C10.wt2 x := by
    have a0 := norm_nonneg (x 0)
    have a1 := norm_nonneg (x 1)
    rw [C10.wt2]
    fin_cases j
    · change ‖x 0‖ ≤ _
      linarith
    · change ‖x 1‖ ≤ _
      linarith
  have h2 : ‖x j‖ ^ 2 ≤ C10.wt2 x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ‖x j‖ ≤ C10.wt2 x ^ 2 := h1.trans (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hL),
    mul_nonneg (sub_nonneg.2 hL) (sq_nonneg (C10.wt2 x))]

/-- **The exact part of the reduction**: with `W = 1 - A - A'`,
`q(L) = 2 L ⟨X₃⟩_ψ - 2 ⟨𝒯(X)⟩_ψ + ∫ Q W |f|²`. -/
theorem qDim_exact (hD : IsDimerUnit L g c u f) (hL : 1 ≤ L) (hχ : IsTwoCut A₀ b L ζ χ) :
    qDim L (u 0).ψ - 2 * L * (∫ x, x 0 2 * ‖dimPiece χ L f x‖ ^ 2)
        + 2 * ∫ x, quad (x 0) * ‖dimPiece χ L f x‖ ^ 2
      = ∫ x, twoQ L x * (1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2 := by
  have hA := continuous_wA hχ.part
  have hA' : Continuous fun x => wA χ (sw x) := hA.comp continuous_sw
  have hb := wA_add_le hχ.part
  have hA1 : ∀ x, |wA χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hb x).1]
    linarith [(hb x).2.1, (hb x).2.2]
  have hA1' : ∀ x, |wA χ (sw x)| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hb x).2.1]
    linarith [(hb x).1, (hb x).2.2]
  have hQ := continuous_twoQ L
  have hQb := abs_twoQ_le_wt2 hL
  have i0 : Integrable fun x => twoQ L x * ‖f.ψ x‖ ^ 2 :=
    C10.integrable_growth T1_Tails_holds hD hQ hQb
  have i1 := integrable_weight hD hQ hQb hA hA1
  have i2 := integrable_weight hD hQ hQb hA' hA1'
  have hH : ∀ j : Fin 2, Continuous fun x : Pos 2 => oneQ L (x j) := fun j =>
    (continuous_oneQ L).comp (continuous_apply j)
  have i3 := integrable_weight hD (hH 0) (fun x => abs_oneQ_le_wt2 hL x 0) hA hA1
  have i4 := integrable_weight hD (hH 1) (fun x => abs_oneQ_le_wt2 hL x 1) hA hA1
  -- the exchange
  have e1 : ∫ x, twoQ L x * wA χ (sw x) * ‖f.ψ x‖ ^ 2 = ∫ x, twoQ L x * wA χ x * ‖f.ψ x‖ ^ 2 := by
    rw [← integral_sw_mul hD fun x => twoQ L x * wA χ x]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [twoQ, sw_zero, sw_one]
    ring
  -- the exchange with the reflection
  have e2 : ∫ x : Pos 2, oneQ L (x 1) * wA χ x * ‖f.ψ x‖ ^ 2
      = ∫ x : Pos 2, oneQ L (x 0) * wA χ x * ‖f.ψ x‖ ^ 2 := by
    rw [← integral_flip_mul hD fun x => oneQ L (x 0) * wA χ x,
      ← integral_sw_mul hD fun x => oneQ L (C10.flip L x 0) * wA χ (C10.flip L x)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [wA_flip_sw hχ, C10.flip, sw_zero, oneQ_flip]
  have e3 : ∫ x, twoQ L x * wA χ x * ‖f.ψ x‖ ^ 2
      = 2 * ∫ x : Pos 2, oneQ L (x 0) * wA χ x * ‖f.ψ x‖ ^ 2 := by
    rw [two_mul]
    nth_rw 2 [← e2]
    rw [← integral_add i3 i4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [twoQ]
    ring
  -- relative coordinates
  have hwt : ∀ x : Pos 2, 1 ≤ C10.wt2 x := C10.one_le_wt2
  have i5 : Integrable fun x : Pos 2 => x 0 2 * wA χ x * ‖f.ψ x‖ ^ 2 :=
    integrable_weight hD (by fun_prop) (K := 1) (fun x => by
      nlinarith [C10.abs_coord_le x 0 2, hwt x]) hA hA1
  have i6 : Integrable fun x : Pos 2 => quad (x 0) * wA χ x * ‖f.ψ x‖ ^ 2 := by
    refine ((i5.const_mul L).sub i3).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, oneQ]
    ring
  have e4 : ∫ x : Pos 2, oneQ L (x 0) * wA χ x * ‖f.ψ x‖ ^ 2
      = L * (∫ x : Pos 2, x 0 2 * wA χ x * ‖f.ψ x‖ ^ 2)
        - ∫ x : Pos 2, quad (x 0) * wA χ x * ‖f.ψ x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_sub (i5.const_mul L) i6]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [oneQ]
    ring
  have i01 : Integrable fun x => twoQ L x * ‖f.ψ x‖ ^ 2 - twoQ L x * wA χ x * ‖f.ψ x‖ ^ 2 :=
    i0.sub i1
  have e5 : ∫ x, twoQ L x * (1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2
      = (∫ x, twoQ L x * ‖f.ψ x‖ ^ 2) - (∫ x, twoQ L x * wA χ x * ‖f.ψ x‖ ^ 2)
        - ∫ x, twoQ L x * wA χ (sw x) * ‖f.ψ x‖ ^ 2 := by
    rw [← integral_sub i0 i1, ← integral_sub i01 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [e5, e1, e3, e4, qDim_eq hD hL, integral_dimPiece χ L f fun z => z 2,
    integral_dimPiece χ L f quad]
  ring

/-- The mass outside the neutral pieces: `∫ W |f|² = 1 - ‖ψ‖²`. -/
theorem integral_rest (hD : IsDimerUnit L g c u f) (hχ : IsPartition A₀ b (sites2 L) χ) :
    Integrable (fun x => (1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2) ∧
      ∫ x, (1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2 = 1 - ∫ x, ‖dimPiece χ L f x‖ ^ 2 := by
  have hA := continuous_wA hχ
  have hb := wA_add_le hχ
  have hsq := C10.integrable_sq f
  have i1 : Integrable fun x => wA χ x * ‖f.ψ x‖ ^ 2 :=
    C10.integrable_growth T1_Tails_holds hD hA (K := 1) (n := 0) fun x => by
      rw [abs_of_nonneg (hb x).1]
      linarith [(hb x).2.1, (hb x).2.2, pow_zero (C10.wt2 x)]
  have i2 : Integrable fun x => wA χ (sw x) * ‖f.ψ x‖ ^ 2 :=
    C10.integrable_growth T1_Tails_holds hD (hA.comp continuous_sw) (K := 1) (n := 0) fun x => by
      rw [abs_of_nonneg (hb x).2.1]
      linarith [(hb x).1, (hb x).2.2, pow_zero (C10.wt2 x)]
  have e : (fun x => (1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2)
      = fun x => ‖f.ψ x‖ ^ 2 - wA χ x * ‖f.ψ x‖ ^ 2 - wA χ (sw x) * ‖f.ψ x‖ ^ 2 := by
    funext x
    ring
  have hn : ∫ x, ‖f.ψ x‖ ^ 2 = 1 := hD.norm
  have i01 : Integrable fun x => ‖f.ψ x‖ ^ 2 - wA χ x * ‖f.ψ x‖ ^ 2 := hsq.sub i1
  rw [e]
  refine ⟨i01.sub i2, ?_⟩
  rw [integral_sub i01 i2, integral_sub hsq i1, integral_sw_mul hD (wA χ), hn,
    integral_dimPiece_sq]
  ring

/-- **The rest is small**: for every `t > 0`, `|∫ Q W |f|²| ≤ L (t M + t⁻¹ (1 - ‖ψ‖²))`, `M` the
uniform fourth moment. -/
theorem abs_rest_le {M t : ℝ} (hD : IsDimerUnit L g c u f) (hL : 1 ≤ L)
    (hχ : IsPartition A₀ b (sites2 L) χ) (ht : 0 < t)
    (hi : Integrable fun x => (1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2)
    (hM : ∫ x, (1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2 ≤ M) :
    |∫ x, twoQ L x * (1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2|
      ≤ L * (t * M + t⁻¹ * (1 - ∫ x, ‖dimPiece χ L f x‖ ^ 2)) := by
  obtain ⟨iW, eW⟩ := integral_rest hD hχ
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hb := wA_add_le hχ
  have hdom : Integrable fun x => L * (t * ((1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2)
      + t⁻¹ * ((1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2)) :=
    ((hi.const_mul t).add (iW.const_mul t⁻¹)).const_mul L
  have hle : ∀ x, ‖twoQ L x * (1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2‖
      ≤ L * (t * ((1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2)
        + t⁻¹ * ((1 - wA χ x - wA χ (sw x)) * ‖f.ψ x‖ ^ 2)) := fun x => by
    obtain ⟨h1, h2, h3⟩ := hb x
    set W := 1 - wA χ x - wA χ (sw x) with hW
    have hW0 : 0 ≤ W := by rw [hW]; linarith
    have hW1 : W ≤ 1 := by rw [hW]; linarith
    set S := (1 + sd L x) ^ 2 with hS
    have hS4 : (1 + sd L x) ^ 4 = S ^ 2 := by rw [hS]; ring
    have hAG : S * W ≤ t * S ^ 2 + t⁻¹ * W := by
      have h4 : 0 ≤ t⁻¹ * (t * S - W) ^ 2 := by positivity
      have h5 : t⁻¹ * (t * S - W) ^ 2 = t * S ^ 2 - 2 * (S * W) + t⁻¹ * W ^ 2 := by
        field_simp
        ring
      have h6 : t⁻¹ * W ^ 2 ≤ t⁻¹ * W := by
        have : W ^ 2 ≤ W := by nlinarith
        gcongr
      have h7 : 0 ≤ S * W := by positivity
      linarith
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hW0,
      Real.norm_of_nonneg (sq_nonneg ‖f.ψ x‖), hS4]
    calc |twoQ L x| * W * ‖f.ψ x‖ ^ 2 ≤ L * S * W * ‖f.ψ x‖ ^ 2 := by
          gcongr
          exact abs_twoQ_le hL x
      _ = L * (S * W) * ‖f.ψ x‖ ^ 2 := by ring
      _ ≤ L * (t * S ^ 2 + t⁻¹ * W) * ‖f.ψ x‖ ^ 2 := by gcongr
      _ = _ := by ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall hle)).trans ?_
  rw [integral_const_mul, integral_add (hi.const_mul t) (iW.const_mul t⁻¹), integral_const_mul,
    integral_const_mul, eW]
  gcongr

/-- Powers of `b` are absorbed by the exponential. -/
theorem pow_mul_exp_le {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : ∃ C' : ℝ, 0 < C' ∧
    ∀ b : ℝ, 0 ≤ b → b ^ 8 * (K * Real.exp (-b / C)) ≤ C' * Real.exp (-b / C') := by
  set D : ℝ := (2 * C) ^ 8 * (Nat.factorial 8 : ℝ) * K with hDdef
  have hD : 0 < D := by positivity
  refine ⟨max (2 * C) D, lt_max_of_lt_right hD, fun b hb => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (b / (2 * C)) (by positivity) 8
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp (-b / C) = Real.exp (-b / (2 * C)) * Real.exp (-b / (2 * C)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have h3 : Real.exp (b / (2 * C)) * Real.exp (-b / (2 * C)) = 1 := by
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  have hE := Real.exp_pos (-b / (2 * C))
  have h4 : b ^ 8 * (K * Real.exp (-b / C)) ≤ D * Real.exp (-b / (2 * C)) := by
    rw [h2]
    calc b ^ 8 * (K * (Real.exp (-b / (2 * C)) * Real.exp (-b / (2 * C))))
        ≤ Real.exp (b / (2 * C)) * (Nat.factorial 8 : ℝ) * (2 * C) ^ 8
          * (K * (Real.exp (-b / (2 * C)) * Real.exp (-b / (2 * C)))) := by gcongr
      _ = D * (Real.exp (b / (2 * C)) * Real.exp (-b / (2 * C))) * Real.exp (-b / (2 * C)) := by
          rw [hDdef]
          ring
      _ = _ := by rw [h3, mul_one]
  refine h4.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) hE.le
    (hD.le.trans (le_max_right _ _)))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hb (by positivity) (le_max_left _ _)

end C5

/-! ## The node -/

/-- **Node C5, reduction of the quadrupole moment to one atom**, from C4.  Let `A₀ > 0`.  There is
`C`, depending on `A₀` only, such that for all natural `b ≥ C`, `L = b⁸`, every dimer unit at
distance `L` with scalar ground state `f`, and every partition of unity with one radial profile, the
localised piece `ψ(X, Y) = √2 χ₀(X) χ₁(L e₃ + Y) f(X, L e₃ + Y)` satisfies `|‖ψ‖² - 1| ≤ C e^{-b/C}`
and `|q(L) - 2 L ∫ X₃ |ψ|² + 2 ∫ 𝒯(X) |ψ|²| ≤ C e^{-b/C}`. -/
theorem C5_of (h4 : C4_LocalEquation) : C5_MomentReduction := by
  intro A₀ hA₀
  obtain ⟨C₁, hC₁, hN⟩ := C5.norm_piece h4 hA₀
  obtain ⟨M, hM, hmom⟩ := C5.moment_uniform
  obtain ⟨C₂, hC₂, hexp⟩ := C5.pow_mul_exp_le (C := 2 * C₁) (K := M + C₁) (by positivity)
    (by positivity)
  refine ⟨max 1 (max C₁ C₂), lt_max_of_lt_left one_pos, fun b hb g c u f ζ χ hD hχ => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := (le_max_left _ _).trans hb
  have hbC : C₁ ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb0 : (0 : ℝ) ≤ b := zero_le_one.trans hb1
  have hL : (1 : ℝ) ≤ (b : ℝ) ^ 8 := one_le_pow₀ hb1
  have h1 := hN b hbC g c u f χ hD hχ.part
  refine ⟨h1.trans (C5.exp_mul_mono hC₁ ((le_max_left _ _).trans (le_max_right _ _)) hb0), ?_⟩
  rw [C5.qDim_exact hD hL hχ]
  obtain ⟨hi, hm⟩ := hmom _ g c u f hD
  set t : ℝ := Real.exp (-(b : ℝ) / (2 * C₁)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have htt : Real.exp (-(b : ℝ) / C₁) = t * t := by
    rw [ht, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h2 : t⁻¹ * (1 - ∫ x, ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2) ≤ C₁ * t := by
    have h3 := (abs_le.1 h1).1
    rw [htt] at h3
    calc t⁻¹ * (1 - ∫ x, ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2) ≤ t⁻¹ * (C₁ * (t * t)) := by
          gcongr
          linarith
      _ = C₁ * t := by field_simp
  refine (C5.abs_rest_le hD hL hχ.part ht0 hi hm).trans ?_
  calc (b : ℝ) ^ 8 * (t * M + t⁻¹ * (1 - ∫ x, ‖dimPiece χ ((b : ℝ) ^ 8) f x‖ ^ 2))
      ≤ (b : ℝ) ^ 8 * (t * M + C₁ * t) := by gcongr
    _ = (b : ℝ) ^ 8 * ((M + C₁) * t) := by ring
    _ ≤ C₂ * Real.exp (-(b : ℝ) / C₂) := hexp b hb0
    _ ≤ _ := C5.exp_mul_mono hC₂ ((le_max_right _ _).trans (le_max_right _ _)) hb0

end D69N
