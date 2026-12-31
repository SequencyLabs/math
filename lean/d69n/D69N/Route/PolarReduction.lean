/-
D69N formalization, the route to `WitnessHartree`: node C9, the reduction of the dipole of the
trimer to scalar functions.  Inputs: C1 and C4, as visible hypotheses.
-/
module

public import D69N.Route.PolarReductionAuxDipole

/-!
# C9, the reduction of the dipole of the trimer

`C9_PolarReduction_of` proves `C9_PolarReduction` (`D69N/Route/StatementsStage2.lean`) from C1 and
C4; the other inputs (A4, A6, F2, F3, F6, F7, H4, H6, H9, M0, T1) are proved nodes.  Part (a) is in
`PolarReductionAuxPieces.lean`.  Here is part (b).

Let `T` be the form of `(H_D - E_D(2)) + (h + ½)`, `u₀ = f ⊗ φ`, `W = (x₁)₃ + (x₂)₃ - L + X₃`, and
`k = k_X + k_D ⊗ φ` with `T k = W u₀` (`exists_response`).  Let `ψ = κ u₀ + ξ` be a piece.

* `inner_response`: `⟨W u₀, ξ⟩ = -κ ⟨k, 𝒱 u₀⟩ + small`, the local equation tested with `k` (F2 (d)).
* `integral_obs_piece`: `∫ W |ψ|² = 2 Re(conj(κ) ⟨W u₀, ξ⟩) + ∫ W |ξ|²`, because `∫ W |u₀|² = 0`.
* `obs_mul_le`: `|W| |ξ|² ≤ (3 + L) b |ξ|² + (1 + L) |κ|² b⁻⁴⁶ (1 + S)⁴⁷ |u₀|²`: in the balls of
  radius `b` the function `W` is bounded, and outside of them `ψ = 0`.
* `piece_moment`: hence `∫ W |ψ|² = -2 |κ|² Re ⟨k, 𝒱 u₀⟩ + O(b² R⁻⁶)`.
* The sum over the spins, `exists_dipole` and `3 ∑_s |κ_s|² = 1 + O(R⁻⁶)` give the theorem.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C9

section

variable {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}

theorem norm_incl_le_h1N {N : ℕ} (h : H1Fun N) : ‖scalarIncl N h.toS‖ ≤ h.h1N := by
  refine (sq_le_sq₀ (norm_nonneg _) (h1N_nonneg h)).1 ?_
  rw [ScalarSpace.norm_incl_toS_sq]
  exact nSq_le_h1N_sq h

/-- **F2 (d) for a piece**: `⟨W u₀, ξ⟩ = -κ ⟨k, V u₀⟩ + O((M + |δ|) ‖k‖ ‖ξ‖ + E ‖k‖_T)`. -/
theorem inner_response (hD : IsDimerUnit L g c u f) {k : H1Fun 3}
    (hk0 : ∫ x, conj (polGs f x) * k.ψ x = 0)
    (hk : WeakEq (polPot L) k fun x => (obs L x : ℂ) * polGs f x) {V : Pos 3 → ℝ}
    (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M) {δ E : ℝ} (hE : 0 ≤ E)
    (hs : M + |δ| ≤ min g (3 / 8) / 8) {ψ ξ : H1Fun 3} {κ : ℂ}
    (hψ : ∀ h : H1Fun 3, ‖bform (fun x => polPot L x + V x - δ) h ψ‖ ≤ E * h.h1N)
    (e1 : ∀ x, ψ.ψ x = κ * polGs f x + ξ.ψ x) (e2 : ∫ x, conj (polGs f x) * ξ.ψ x = 0) :
    ‖(∫ x, conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x)
        + κ * ∫ x, conj (k.ψ x) * ((V x : ℂ) * polGs f x)‖
      ≤ (M + |δ|) * k.h1N * ξ.h1N
        + E * kT L * tNorm (scalarIncl 3) (polForm L) k.toS := by
  obtain ⟨C, -, H⟩ := perturb_core hD
  have hK : 0 ≤ kT L := by linarith [kT_ge_two L]
  have hres := residual_le hD hV hM hE hψ
  rw [toS_eq_add e1] at hres
  have o1 : ∀ h : H1Fun 3, ∫ x, conj (polGs f x) * h.ψ x = 0 →
      inner ℂ (scalarIncl 3 (gs f).toS) (scalarIncl 3 h.toS) = 0 := fun h h0 => by
    rw [ScalarSpace.inner_incl_toS, H1Fun.ovl]
    simp only [gs_ψ]
    exact h0
  have hG := memLp_obs hD
  obtain ⟨-, -, H4⟩ := H (mulB hV hM) M δ (E * kT L) κ ξ.toS (isSelfAdjoint_mulB hV hM)
    (norm_mulB_le hV hM) hs (by positivity) (o1 ξ e2) hres
  have H5 := H4 k.toS (hG.toLp _) (o1 k hk0) fun v => by
    rw [polForm_hermitian, (weakEq_polPot_iff k hG).1 hk v, inner_conj_symm]
  have a1 : inner ℂ (hG.toLp _) (scalarIncl 3 ξ.toS)
      = ∫ x, conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x := by
    rw [ScalarSpace.incl_toS, inner_toLp hG ξ.ψ_memLp]
  have a2 : inner ℂ (scalarIncl 3 k.toS) (mulB hV hM (scalarIncl 3 (gs f).toS))
      = ∫ x, conj (k.ψ x) * ((V x : ℂ) * polGs f x) := by
    rw [ScalarSpace.incl_toS, ScalarSpace.incl_toS, mulB_toLp hV hM (gs f).ψ_memLp,
      inner_toLp k.ψ_memLp]
    simp only [gs_ψ]
  rw [a1, a2] at H5
  set A : ℂ := (∫ x, conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x)
    + κ * ∫ x, conj (k.ψ x) * ((V x : ℂ) * polGs f x)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have b1 : ‖(inner ℂ (mulB hV hM (scalarIncl 3 k.toS)) (scalarIncl 3 ξ.toS) : ℂ)‖
      ≤ M * k.h1N * ξ.h1N := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul ?_ (norm_incl_le_h1N ξ) (norm_nonneg _) (mul_nonneg hM0 (h1N_nonneg k))
    refine ((mulB hV hM).le_opNorm _).trans ?_
    exact mul_le_mul (norm_mulB_le hV hM) (norm_incl_le_h1N k) (norm_nonneg _) hM0
  have b2 : ‖(δ : ℂ) * inner ℂ (scalarIncl 3 k.toS) (scalarIncl 3 ξ.toS)‖
      ≤ |δ| * k.h1N * ξ.h1N := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul (norm_incl_le_h1N k) (norm_incl_le_h1N ξ) (norm_nonneg _) (h1N_nonneg k)
  set P : ℂ := inner ℂ (mulB hV hM (scalarIncl 3 k.toS)) (scalarIncl 3 ξ.toS)
  set Q : ℂ := (δ : ℂ) * inner ℂ (scalarIncl 3 k.toS) (scalarIncl 3 ξ.toS)
  have e : A = (A + P - Q) - P + Q := by ring
  calc ‖A‖ ≤ ‖A + P - Q‖ + ‖P‖ + ‖Q‖ := by
        nth_rw 1 [e]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ E * kT L * tNorm (scalarIncl 3) (polForm L) k.toS + M * k.h1N * ξ.h1N
        + |δ| * k.h1N * ξ.h1N := add_le_add (add_le_add H5 b1) b2
    _ = _ := by ring

/-! ## The second moment of the remainder -/

/-- `m₄₇ = ∫ (1 + S)⁴⁷ |u₀|²`. -/
noncomputable def m47 (f : H1Fun 2) : ℝ := ∫ x, C10.wt x ^ 47 * ‖polGs f x‖ ^ 2

/-- The pieces vanish outside the balls of radius `b`. -/
theorem polPiece_eq_zero {A₀ b R : ℝ} {χ : Option (Fin 2) → E3 → ℝ}
    (hχ : IsPartition A₀ b (sites2 R) χ) (Φ : Wavefn 3) (s : Spin 3) {x : Pos 3}
    (h : ¬(‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b)) : polPiece χ R Φ s x = 0 := by
  have h0 : ∀ z : E3, b ≤ ‖z‖ → χ (some 0) z = 0 := fun z hz =>
    hχ.supp 0 z (by simpa [sites2] using hz)
  have h1 : ∀ z : E3, b ≤ ‖z‖ → χ (some 1) (ax R + z) = 0 := fun z hz =>
    hχ.supp 1 (ax R + z) (by simpa [sites2] using hz)
  have hp : ∏ j, χ (labP j) ((![x 0, x 1, ax R + x 2] : Pos 3) j)
      = χ (some 0) (x 0) * χ (some 0) (x 1) * χ (some 1) (ax R + x 2) := by
    rw [Fin.prod_univ_three]
    rfl
  rw [polPiece, branch, hp]
  have h2 : χ (some 0) (x 0) * χ (some 0) (x 1) * χ (some 1) (ax R + x 2) = 0 := by
    by_cases a0 : ‖x 0‖ ≤ b
    · by_cases a1 : ‖x 1‖ ≤ b
      · have a2 : ¬‖x 2‖ ≤ b := fun a2 => h ⟨a0, a1, a2⟩
        rw [h1 _ (not_le.1 a2).le, mul_zero]
      · rw [h0 _ (not_le.1 a1).le, mul_zero, zero_mul]
    · rw [h0 _ (not_le.1 a0).le, zero_mul, zero_mul]
  rw [h2, Complex.ofReal_zero, zero_mul]

/-- `|W| |ξ|² ≤ (3 + L) b |ξ|² + (1 + L) |κ|² b⁻⁴⁶ (1 + S)⁴⁷ |u₀|²`. -/
theorem obs_mul_le {b : ℝ} (hL : 0 < L) (hb : 1 ≤ b) {κ z w v : ℂ} {x : Pos 3}
    (e : v = κ * z + w) (hv : ¬(‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b) → v = 0) :
    |obs L x| * ‖w‖ ^ 2 ≤ (3 + L) * b * ‖w‖ ^ 2
      + (1 + L) * ‖κ‖ ^ 2 / b ^ 46 * (C10.wt x ^ 47 * ‖z‖ ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hw := C10.one_le_wt x
  by_cases h : ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b
  · have h1 : |obs L x| ≤ (3 + L) * b := by
      have := abs_obs_le hL x
      nlinarith [h.1, h.2.1, h.2.2]
    have h2 : 0 ≤ (1 + L) * ‖κ‖ ^ 2 / b ^ 46 * (C10.wt x ^ 47 * ‖z‖ ^ 2) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖)]
  · have h1 : w = -(κ * z) := by
      have := e.symm.trans (hv h)
      exact eq_neg_of_add_eq_zero_right this
    have h2 : ‖w‖ ^ 2 = ‖κ‖ ^ 2 * ‖z‖ ^ 2 := by rw [h1, norm_neg, norm_mul, mul_pow]
    have h3 : b ≤ C10.wt x := by
      have n0 := norm_nonneg (x 0)
      have n1 := norm_nonneg (x 1)
      have n2 := norm_nonneg (x 2)
      by_contra hc
      have hc := not_le.1 hc
      rw [C10.wt] at hc
      exact h ⟨by linarith, by linarith, by linarith⟩
    have h4 : b ^ 46 ≤ C10.wt x ^ 46 := pow_le_pow_left₀ hb0.le h3 46
    have h5 : C10.wt x ≤ C10.wt x ^ 47 / b ^ 46 := by
      rw [le_div_iff₀ (by positivity), pow_succ' (C10.wt x) 46]
      exact mul_le_mul_of_nonneg_left h4 (by linarith)
    have h6 : 0 ≤ (3 + L) * b * ‖w‖ ^ 2 := by positivity
    have h7 : |obs L x| * ‖w‖ ^ 2 ≤ (1 + L) * (C10.wt x ^ 47 / b ^ 46) * (‖κ‖ ^ 2 * ‖z‖ ^ 2) := by
      rw [h2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (abs_obs_le_wt hL x).trans (mul_le_mul_of_nonneg_left h5 (by linarith))
    have h8 : (1 + L) * (C10.wt x ^ 47 / b ^ 46) * (‖κ‖ ^ 2 * ‖z‖ ^ 2)
        = (1 + L) * ‖κ‖ ^ 2 / b ^ 46 * (C10.wt x ^ 47 * ‖z‖ ^ 2) := by ring
    linarith

/-- `∫ W |ψ|² = 2 Re(conj(κ) ⟨W u₀, ξ⟩) + O(b ‖ξ‖² + |κ|² b⁻⁴⁶)`. -/
theorem integral_obs_piece (hD : IsDimerUnit L g c u f) {b : ℝ} (hb : 1 ≤ b) {ψ ξ : H1Fun 3}
    {κ : ℂ} (e1 : ∀ x, ψ.ψ x = κ * polGs f x + ξ.ψ x)
    (hv : ∀ x : Pos 3, ¬(‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b) → ψ.ψ x = 0) :
    |(∫ x, obs L x * ‖ψ.ψ x‖ ^ 2)
        - 2 * (conj κ * ∫ x, conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x).re|
      ≤ (3 + L) * b * ξ.nSq + (1 + L) * ‖κ‖ ^ 2 / b ^ 46 * m47 f := by
  have hL := hD.pos
  have hξ := (memLp_two_iff_integrable_sq_norm ξ.ψ_memLp.aestronglyMeasurable).1 ξ.ψ_memLp
  have hmaj : Integrable fun x => (3 + L) * b * ‖ξ.ψ x‖ ^ 2
      + (1 + L) * ‖κ‖ ^ 2 / b ^ 46 * (C10.wt x ^ 47 * ‖polGs f x‖ ^ 2) :=
    (hξ.const_mul _).add ((integrable_wt_gs hD 47).const_mul _)
  have hpt : ∀ x, |obs L x| * ‖ξ.ψ x‖ ^ 2 ≤ (3 + L) * b * ‖ξ.ψ x‖ ^ 2
      + (1 + L) * ‖κ‖ ^ 2 / b ^ 46 * (C10.wt x ^ 47 * ‖polGs f x‖ ^ 2) := fun x =>
    obs_mul_le hL hb (e1 x) (hv x)
  have i3 : Integrable fun x => obs L x * ‖ξ.ψ x‖ ^ 2 := by
    refine hmaj.mono' ((continuous_obs L).aestronglyMeasurable.mul hξ.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    exact hpt x
  have i1 : Integrable fun x => ‖κ‖ ^ 2 * (obs L x * ‖polGs f x‖ ^ 2) := by
    refine Integrable.const_mul ?_ _
    refine ((integrable_wt_gs hD 1).const_mul (1 + L)).mono'
      ((continuous_obs L).aestronglyMeasurable.mul ?_) (ae_of_all _ fun x => ?_)
    · have h := integrable_wt_gs hD 0
      simp only [pow_zero, one_mul] at h
      exact h.1
    · rw [Real.norm_eq_abs, abs_mul, abs_sq, ← mul_assoc, pow_one]
      exact mul_le_mul_of_nonneg_right (abs_obs_le_wt hL x) (sq_nonneg _)
  have i2c : Integrable fun x => conj κ * (conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x) :=
    (integrable_conj_mul (memLp_obs hD) ξ.ψ_memLp).const_mul _
  have i2 : Integrable fun x => 2 * (conj κ * (conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x)).re :=
    i2c.re.const_mul 2
  have e : ∀ x, obs L x * ‖ψ.ψ x‖ ^ 2 = ‖κ‖ ^ 2 * (obs L x * ‖polGs f x‖ ^ 2)
      + 2 * (conj κ * (conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x)).re
      + obs L x * ‖ξ.ψ x‖ ^ 2 := fun x => by
    have h1 : ‖ψ.ψ x‖ ^ 2 = ‖κ‖ ^ 2 * ‖polGs f x‖ ^ 2
        + 2 * (conj κ * (conj (polGs f x) * ξ.ψ x)).re + ‖ξ.ψ x‖ ^ 2 := by
      rw [e1 x, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
      have h2 : (κ * polGs f x * conj (ξ.ψ x)).re
          = (conj κ * (conj (polGs f x) * ξ.ψ x)).re := by
        rw [← Complex.conj_re (κ * polGs f x * conj (ξ.ψ x))]
        simp only [map_mul, Complex.conj_conj, mul_assoc]
      rw [h2]
      ring
    have h3 : (conj κ * (conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x)).re
        = obs L x * (conj κ * (conj (polGs f x) * ξ.ψ x)).re := by
      rw [← Complex.re_ofReal_mul, map_mul, Complex.conj_ofReal]
      congr 1
      ring
    rw [h1, h3]
    ring
  have i12 : Integrable fun x => ‖κ‖ ^ 2 * (obs L x * ‖polGs f x‖ ^ 2)
      + 2 * (conj κ * (conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x)).re := i1.add i2
  have h2 : ∫ x, (conj κ * (conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x)).re
      = (conj κ * ∫ x, conj ((obs L x : ℂ) * polGs f x) * ξ.ψ x).re := by
    rw [← integral_const_mul]
    exact integral_re i2c
  simp only [e]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_obs_gs hD, mul_zero,
    zero_add, integral_const_mul, h2, add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x, |obs L x * ‖ξ.ψ x‖ ^ 2|
      ≤ ∫ x, ((3 + L) * b * ‖ξ.ψ x‖ ^ 2
        + (1 + L) * ‖κ‖ ^ 2 / b ^ 46 * (C10.wt x ^ 47 * ‖polGs f x‖ ^ 2)) :=
        integral_mono i3.abs hmaj fun x => by
          change |obs L x * ‖ξ.ψ x‖ ^ 2| ≤ _
          rw [abs_mul, abs_sq]
          exact hpt x
    _ = _ := by
        rw [integral_add (hξ.const_mul _) ((integrable_wt_gs hD 47).const_mul _),
          integral_const_mul, integral_const_mul]
        rfl

/-- **The moment of a piece**: `∫ W |ψ|² = -2 |κ|² Re ⟨k, 𝒱 u₀⟩` up to the errors of
`inner_response` and `integral_obs_piece`. -/
theorem piece_moment {κ G J : ℂ} {I e₁ e₂ : ℝ} (hκ : ‖κ‖ ≤ 1) (h1 : ‖G + κ * J‖ ≤ e₁)
    (h2 : |I - 2 * (conj κ * G).re| ≤ e₂) : |I + ‖κ‖ ^ 2 * (2 * J.re)| ≤ 2 * e₁ + e₂ := by
  have h3 : (conj κ * G).re = (conj κ * (G + κ * J)).re - ‖κ‖ ^ 2 * J.re := by
    rw [mul_add, Complex.add_re, ← mul_assoc, conj_mul_self_eq, Complex.re_ofReal_mul]
    ring
  have h4 : |(conj κ * (G + κ * J)).re| ≤ e₁ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hκ).trans h1
  rw [h3] at h2
  have h5 := abs_le.1 h2
  have h6 := abs_le.1 h4
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-- `|⟨k, V u₀⟩| ≤ ‖k‖ ‖V u₀‖`. -/
theorem norm_response_le (k : H1Fun 3) {V : Pos 3 → ℝ} (hV : Measurable V) {M : ℝ}
    (hM : ∀ x, |V x| ≤ M) {β : ℝ} (hβ : ‖mulB hV hM (scalarIncl 3 (gs f).toS)‖ ≤ β) :
    ‖∫ x, conj (k.ψ x) * ((V x : ℂ) * polGs f x)‖ ≤ k.h1N * β := by
  have h : inner ℂ (scalarIncl 3 k.toS) (mulB hV hM (scalarIncl 3 (gs f).toS))
      = ∫ x, conj (k.ψ x) * ((V x : ℂ) * polGs f x) := by
    rw [ScalarSpace.incl_toS, ScalarSpace.incl_toS, mulB_toLp hV hM (gs f).ψ_memLp,
      inner_toLp k.ψ_memLp]
    simp only [gs_ψ]
  rw [← h]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (norm_incl_le_h1N k) hβ (norm_nonneg _) (h1N_nonneg k))

/-- The constant of one piece. -/
noncomputable def cQ (K₁ K₂ D n t L m : ℝ) : ℝ :=
  2 * (K₁ * n * K₂ + D * t) + ((3 + L) * K₂ ^ 2 + (1 + L) * m)

/-- The arithmetic of one piece: `z = b² s²`, `s = R⁻³`. -/
theorem piece_arith {K₁ K₂ D n t L m b s N x E y κ : ℝ} (hK₁ : 0 ≤ K₁) (hD : 0 ≤ D)
    (hn : 0 ≤ n) (ht : 0 ≤ t) (hL : 0 ≤ L) (hm : 0 ≤ m) (hb : 1 ≤ b) (hs : 0 ≤ s)
    (hs46 : 1 / b ^ 46 = b ^ 2 * s ^ 2) (hN : N ≤ K₁ * (b ^ 2 * s)) (hx0 : 0 ≤ x)
    (hx : x ≤ K₂ * s) (hE : E ≤ D * s ^ 2) (hy : y ≤ x ^ 2) (hy0 : 0 ≤ y) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1) : 2 * (N * n * x + E * t) + ((3 + L) * b * y + (1 + L) * κ ^ 2 / b ^ 46 * m)
      ≤ cQ K₁ K₂ D n t L m * (b ^ 2 * s ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hbb : b ≤ b ^ 2 := by nlinarith
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have q1 : N * n * x ≤ K₁ * n * K₂ * (b ^ 2 * s ^ 2) := by
    calc N * n * x ≤ K₁ * (b ^ 2 * s) * n * (K₂ * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hN hn) hx hx0 (by positivity)
      _ = _ := by ring
  have q2 : E * t ≤ D * t * (b ^ 2 * s ^ 2) := by
    calc E * t ≤ D * s ^ 2 * t := mul_le_mul_of_nonneg_right hE ht
      _ ≤ D * (b ^ 2 * s ^ 2) * t := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hD) ht
          exact le_mul_of_one_le_left (sq_nonneg _) hb2
      _ = _ := by ring
  have q3 : (3 + L) * b * y ≤ (3 + L) * K₂ ^ 2 * (b ^ 2 * s ^ 2) := by
    calc (3 + L) * b * y ≤ (3 + L) * b ^ 2 * (K₂ * s) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hbb (by positivity)) ?_ hy0 (by positivity)
          exact hy.trans (pow_le_pow_left₀ hx0 hx 2)
      _ = _ := by ring
  have q4 : (1 + L) * κ ^ 2 / b ^ 46 * m ≤ (1 + L) * m * (b ^ 2 * s ^ 2) := by
    rw [← hs46]
    calc (1 + L) * κ ^ 2 / b ^ 46 * m = κ ^ 2 * ((1 + L) * m * (1 / b ^ 46)) := by ring
      _ ≤ 1 * ((1 + L) * m * (1 / b ^ 46)) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hκ0 hκ) (by positivity)
      _ = _ := by ring
  have q5 : cQ K₁ K₂ D n t L m * (b ^ 2 * s ^ 2)
      = 2 * (K₁ * n * K₂ * (b ^ 2 * s ^ 2) + D * t * (b ^ 2 * s ^ 2))
        + ((3 + L) * K₂ ^ 2 * (b ^ 2 * s ^ 2) + (1 + L) * m * (b ^ 2 * s ^ 2)) := by
    rw [cQ]
    ring
  rw [q5]
  linarith

/-- The sum over the eight spin configurations. -/
theorem sum_spins {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 8) {I κ : ι → ℝ}
    {p J q d t : ℝ} (hI : ∀ i, |I i + κ i ^ 2 * J| ≤ q) (hp : |p + 3 * ∑ i, I i| ≤ d)
    (hκ : |3 * ∑ i, κ i ^ 2 - 1| * |J| ≤ t) : |p - J| ≤ d + 24 * q + t := by
  have h1 : |∑ i, (I i + κ i ^ 2 * J)| ≤ 8 * q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hI i).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul]
    norm_num
  rw [← abs_mul] at hκ
  have e : p - J = (p + 3 * ∑ i, I i) - 3 * ∑ i, (I i + κ i ^ 2 * J)
      + (3 * ∑ i, κ i ^ 2 - 1) * J := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have h2 := abs_le.1 h1
  have h3 := abs_le.1 hp
  have h4 := abs_le.1 hκ
  rw [e, abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ## Part (b) -/

/-- **C9, part (b)**, from C1 and C4. -/
theorem C9b_of (h1 : C1_UnionMargins) (h4 : C4_LocalEquation) : C9b_PolarDipole := by
  intro L g c u f hD
  obtain ⟨kD, k0, k1⟩ := exists_kD hD
  obtain ⟨k, hkψ, hk0, hk⟩ := exists_response hD k0 k1
  refine ⟨kD, k0, weakEq_kD k1, ?_⟩
  obtain ⟨A₀, ζ, hA, hcut⟩ := exists_isTwoCut A4_Localisation_holds
  obtain ⟨C₁, hC₁, H1⟩ := C9a_of h1 h4 L g c u f A₀ hD hA
  obtain ⟨C₂, hC₂, H2⟩ := exists_dipole h1 h4 hD hA
  obtain ⟨C₄, hC₄, H4⟩ := local_of h4 hD hA
  obtain ⟨D, hDpos, HD⟩ := exp_small hC₁ 48
  have hL := hD.pos
  have hγ := gap_pos hD
  set γ : ℝ := min g (3 / 8) with hγdef
  -- the constants
  set n : ℝ := k.h1N with hn
  have hn0 : 0 ≤ n := h1N_nonneg k
  set t : ℝ := kT L * tNorm (scalarIncl 3) (polForm L) k.toS with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith [kT_ge_two L]) (Real.sqrt_nonneg _)
  have hm47 : 0 ≤ m47 f := integral_nonneg fun x => by
    have := C10.one_le_wt x
    positivity
  set β₁ : ℝ := C₄ * Real.sqrt (m4 f) with hβ₁
  have hβ₁0 : 0 ≤ β₁ := by positivity
  set Q : ℝ := cQ (16 * C₄ + C₁) (C₁ + D) D n t L (m47 f) with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ, cQ]
    positivity
  have hx : 0 < 16 * (16 * C₄ + C₁) / γ := by positivity
  have hy : 0 ≤ C₁ * (2 * (n * β₁)) := by positivity
  refine ⟨4 + C₁ + C₂ + C₄ + D + 16 * (16 * C₄ + C₁) / γ + 24 * Q + C₁ * (2 * (n * β₁)),
    by positivity, fun b hb Φ hΦ => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hbR : 4 * (b : ℝ) ≤ (b : ℝ) ^ 8 := by
    have h5 : (4 : ℝ) ≤ (b : ℝ) ^ 7 := by
      have h6 : (b : ℝ) ≤ (b : ℝ) ^ 7 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc 4 * (b : ℝ) ≤ (b : ℝ) ^ 7 * b := by gcongr
      _ = _ := by ring
  obtain ⟨χ, hχ⟩ := hcut b ((b : ℝ) ^ 8) hb0 hbR
  have hχ := hχ.part
  have H2 := H2 b (by linarith) χ hχ Φ hΦ
  obtain ⟨HV, -⟩ := H4 b (by linarith)
  obtain ⟨d1, κ, ψ, ξ, e1, e2, e3, e4, e5, e6⟩ := H1 b (by linarith) χ hχ Φ hΦ
  -- `s = R⁻³`
  set R : ℝ := (b : ℝ) ^ 8 with hR
  have hR0 : 0 < R := by positivity
  set s : ℝ := 1 / R ^ 3 with hs
  have hs0 : 0 < s := by positivity
  have hsb : s ≤ 1 / b := by
    rw [hs, hR, ← pow_mul]
    exact one_div_le_one_div_of_le hb0 (le_self_pow₀ hb1 (by norm_num))
  have hbs : b * s ≤ 1 := by
    rw [le_div_iff₀ hb0] at hsb
    linarith
  have hs1 : s ≤ 1 := hsb.trans ((div_le_one hb0).2 hb1)
  have hs2 : 1 / R ^ 6 = s ^ 2 := by
    rw [hs]
    ring
  have hs46 : 1 / (b : ℝ) ^ 46 = (b : ℝ) ^ 2 * s ^ 2 := by
    rw [hs, hR]
    field_simp
  have hss : s ^ 2 ≤ s := by nlinarith
  have hb2 : 1 ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
  set E : ℝ := C₁ * Real.exp (-(b : ℝ) / C₁) with hE
  have hE0 : 0 ≤ E := by positivity
  have hED : E ≤ D * s ^ 2 := by
    refine (HD b hb1).trans (le_of_eq ?_)
    rw [hs, hR]
    field_simp
  set δ : ℝ := gsE 3 (trimer L R) - gsE 2 (dimer L) + 1 / 2 with hδ
  have hδ1 : |δ| ≤ C₁ * s := by
    refine d1.trans (le_of_eq ?_)
    rw [hs]
    ring
  -- the interaction
  have hVM := abs_polInt_le hC₄.le hb1 hR0 HV
  set M : ℝ := 16 * C₄ * (b : ℝ) ^ 2 / R ^ 3 with hM
  have hMs : M = 16 * C₄ * ((b : ℝ) ^ 2 * s) := by
    rw [hM, hs]
    ring
  have hMδ' : M + |δ| ≤ (16 * C₄ + C₁) * ((b : ℝ) ^ 2 * s) := by
    have h5 : C₁ * s ≤ C₁ * ((b : ℝ) ^ 2 * s) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs0.le hb2) hC₁.le
    linarith
  have hMδ : M + |δ| ≤ γ / 8 := by
    refine hMδ'.trans ?_
    have h5 : (b : ℝ) ^ 2 * s = 1 / (b : ℝ) ^ 22 := by
      rw [hs, hR]
      field_simp
    have h7 : (b : ℝ) ≤ (b : ℝ) ^ 22 := le_self_pow₀ hb1 (by norm_num)
    have h8 : 16 * (16 * C₄ + C₁) / γ ≤ b := by linarith
    rw [h5, mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hγ] at h8
    nlinarith
  -- the function `J = ⟨k, 𝒱 u₀⟩`
  have hJeq : (fun x : Pos 3 => conj (polResp f x + kD.ψ ![x 0, x 1] * (hyd (x 2) : ℂ))
      * ((polInt b L R x : ℂ) * polGs f x))
      = fun x => conj (k.ψ x) * ((polInt b L R x : ℂ) * polGs f x) := by
    funext x
    rw [hkψ]
  rw [hJeq]
  set J : ℂ := ∫ x, conj (k.ψ x) * ((polInt b L R x : ℂ) * polGs f x) with hJ
  have hJle : ‖J‖ ≤ n * (β₁ * s) := by
    have hβ : ‖mulB (measurable_polInt b L R) hVM (scalarIncl 3 (gs f).toS)‖ ≤ β₁ * s := by
      refine (norm_mulB_gs_le hD _ _ (t := C₄ * s) (by positivity) fun x => ?_).trans
        (le_of_eq ?_)
      · refine (HV x).trans (le_of_eq ?_)
        rw [hs]
        ring
      · rw [hβ₁]
        ring
    exact norm_response_le k _ hVM hβ
  -- `|κ_s| ≤ 1`
  have hκ1 : ∀ σ, ‖κ σ‖ ≤ 1 := fun σ => by
    have h5 := (abs_le.1 e6).2
    have h6 : ‖κ σ‖ ^ 2 ≤ ∑ σ, ‖κ σ‖ ^ 2 :=
      Finset.single_le_sum (f := fun σ => ‖κ σ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
    have h7 : C₁ / R ^ 6 ≤ 1 := by
      rw [div_eq_mul_one_div, hs2]
      calc C₁ * s ^ 2 ≤ b * s := mul_le_mul (by linarith) hss (sq_nonneg _) hb0.le
        _ ≤ 1 := hbs
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    linarith
  -- the remainder
  have hξ : ∀ σ, (ξ σ).h1N ≤ (C₁ + D) * s := fun σ => by
    refine (e5 σ).trans ?_
    have h5 : ‖κ σ‖ / R ^ 3 ≤ s := by
      rw [hs]
      exact div_le_div_of_nonneg_right (hκ1 σ) (by positivity)
    have h6 : D * s ^ 2 ≤ D * s := mul_le_mul_of_nonneg_left hss hDpos.le
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_left h5 hC₁.le]
  -- one piece
  have hpiece : ∀ σ, |(∫ x, obs L x * ‖polPiece χ R Φ.ψ σ x‖ ^ 2) + ‖κ σ‖ ^ 2 * (2 * J.re)|
      ≤ Q * ((b : ℝ) ^ 2 * s ^ 2) := fun σ => by
    have p1 := inner_response hD hk0 hk (measurable_polInt b L R) hVM hE0 hMδ (e4 σ) (e2 σ) (e3 σ)
    have p2 := integral_obs_piece hD hb1 (e2 σ) fun x hx => by
      rw [e1]
      exact polPiece_eq_zero hχ Φ.ψ σ hx
    simp only [e1] at p2
    refine (piece_moment (hκ1 σ) p1 p2).trans ?_
    rw [mul_assoc E]
    exact piece_arith (by positivity) hDpos.le hn0 ht0 hL.le hm47 hb1 hs0.le hs46
      hMδ' (h1N_nonneg (ξ σ)) (hξ σ) hED (nSq_le_h1N_sq _) (ScalarSpace.nSq_nonneg _)
      (norm_nonneg _) (hκ1 σ)
  -- the sum
  have hcard : Fintype.card (Spin 3) = 8 := by simp [Spin]
  have hlast : |3 * ∑ σ, ‖κ σ‖ ^ 2 - 1| * |2 * J.re|
      ≤ C₁ * (2 * (n * β₁)) * ((b : ℝ) ^ 2 * s ^ 2) := by
    have h5 : |2 * J.re| ≤ 2 * (n * β₁) := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h6 := (Complex.abs_re_le_norm J).trans hJle
      have h7 : n * (β₁ * s) ≤ n * β₁ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hs1
      linarith
    have h6 : |3 * ∑ σ, ‖κ σ‖ ^ 2 - 1| ≤ C₁ * ((b : ℝ) ^ 2 * s ^ 2) := by
      refine e6.trans ?_
      rw [div_eq_mul_one_div, hs2]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hb2) hC₁.le
    calc _ ≤ C₁ * ((b : ℝ) ^ 2 * s ^ 2) * (2 * (n * β₁)) :=
          mul_le_mul h6 h5 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (sum_spins hcard (κ := fun σ => ‖κ σ‖) hpiece H2 hlast).trans ?_
  have hz : 0 ≤ (b : ℝ) ^ 2 * s ^ 2 := by positivity
  have hfin : ∀ x : ℝ, x * (b : ℝ) ^ 2 / R ^ 6 = x * ((b : ℝ) ^ 2 * s ^ 2) := fun x => by
    rw [← hs2]
    ring
  rw [hfin, hfin]
  have : 0 ≤ (4 + C₁ + C₄ + D + 16 * (16 * C₄ + C₁) / γ) * ((b : ℝ) ^ 2 * s ^ 2) := by positivity
  linarith

end

end C9

/-- **C9, reduction of the dipole of the trimer to scalar functions**, from C1 and C4.

Let `D = {0, L e₃}` be a dimer unit with ground state `f`, `P = D ∪ {R e₃}`, `R = b⁸`, `u₀ = f ⊗ φ`,
`T` the form of `(H_D - E_D(2)) + (h + ½)` and `𝒱` the cut-off interaction of `D` with the atom.

(a) For large `b` every piece `ψ_s` of a normalised ground state of `P` is `κ_s u₀ + ξ_s`,
`ξ_s ⟂ u₀`, `‖ξ_s‖_{H¹} ≤ C (|κ_s| R⁻³ + e^{-b/C})`, `|3 ∑_s |κ_s|² - 1| ≤ C R⁻⁶`, and it satisfies
`(T + 𝒱 - δ) ψ_s = O(e^{-b/C})` with `δ = E_P(3) - E_D(2) + ½ = O(R⁻³)`.

(b) There is `k_D ⟂ f` with `(H_D - E_D(2)) k_D = ((x₁)₃ + (x₂)₃ - L) f`, and the third component of
the dipole of every normalised ground state of `P` is `2 Re ⟨k_X + k_D ⊗ φ, 𝒱 u₀⟩ + O(b² R⁻⁶)`,
`k_X = f (1 + |X|/2) X₃ φ`. -/
theorem C9_PolarReduction_of (h1 : C1_UnionMargins) (h4 : C4_LocalEquation) : C9_PolarReduction :=
  ⟨C9.C9a_of h1 h4, C9.C9b_of h1 h4⟩

end D69N
