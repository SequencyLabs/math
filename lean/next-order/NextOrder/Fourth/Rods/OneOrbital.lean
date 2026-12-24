module

public import NextOrder.Fourth.Rods.LocalisationMul

/-!
# The lower bound for one orbital with the exact negative part (node D2, package R1)

`U` is a potential with `0 ≤ U ≤ B + 1/2` and `|D^n U| ≤ M` for `n ≤ 2`, `H = m(hD) - U`, and
`N = h (H/h)₋` with `(ε)₋ = max(-ε,0)`.

* `R1.outer_bound`: `⟨y, N y⟩ ≤ D h⁴ ‖y‖²` for `y = (1-χ)(hD) f`;
* `R1.one_orbital_of_bound`: for small `h` and every `f ∈ L²(ℝ^d)`
  `∫ U|f|² ≤ h² ∫ |∇f|² + (1+Ah⁴) ⟨χ(hD)f, N χ(hD)f⟩` in `[0,∞]`; `A` and the bound for `h` depend
  on `B`, `C`, `M` only;
* `one_orbital_neg`: the case `U = aW`, `|a-1| ≤ a₀`.

**Proof.**  As `Asm.exists_one_orbital`.  `h (E/h)₋ ≤ u Θ(E)²` for `E ≥ -u`, because the left side
is `0` for `E > 0` and `Θ = 1` for `E ≤ 0`.  With D1 this gives the first bound.  Then the
Cauchy–Schwarz inequality with the weight `Ah⁴`, `A = 2D/c₀`: the part with `1-χ` costs
`(1 + 1/(Ah⁴)) D h⁴ = D h⁴ + c₀/2`, and this is at most `c₀` for small `h`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex
open Kinetic (Pos dirichlet form_nonneg)
open scoped ENNReal ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

theorem R1.continuous_negP : Continuous negP := continuous_neg.max continuous_const

theorem R1.negP_nonneg (ε : ℝ) : 0 ≤ negP ε := le_max_right _ _

/-- `h (ε)₋ ≤ u Θ(hε)²` for `ε ≥ -u/h`. -/
theorem R1.mul_negP_le {u h : ℝ} (hu : 0 ≤ u) (hh : 0 < h) {ε : ℝ} (hε : -(u / h) ≤ ε) :
    h * negP ε ≤ u * (Asm.thetaCut (h * ε) * Asm.thetaCut (h * ε)) + 0 := by
  rw [add_zero]
  rcases le_total ε 0 with h0 | h0
  · have h1 : h * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le h0
    rw [negP, max_eq_left (by linarith), Asm.thetaCut_eq_one (by linarith)]
    rw [← neg_div, div_le_iff₀ hh] at hε
    linarith
  · rw [negP, max_eq_right (by linarith), mul_zero]
    exact mul_nonneg hu (mul_self_nonneg _)

/-- `⟨y, h (H/h)₋ y⟩ ≤ D h⁴ ‖y‖²` for `y = (1-χ)(hD) f`, uniformly in the potential. -/
theorem R1.outer_bound {B : ℝ} (hB : 0 ≤ B) (C : Cut d B) (M : ℝ) : ∃ D, 0 ≤ D ∧
    ∀ U : Pos d → ℝ, ContDiff ℝ 2 U → (∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n U x‖ ≤ M) →
    (∀ x, 0 ≤ U x) → (∀ x, U x ≤ B + 1 / 2) → ∀ h, 0 < h → ∀ f : L2 d,
      (⟪(opP h fun p => 1 - C.χ p) f, fcal (fun ε => h * negP ε)
        (hamh h C.m U) ((opP h fun p => 1 - C.χ p) f)⟫_ℂ).re ≤
          D * h ^ 4 * ‖(opP h fun p => 1 - C.χ p) f‖ ^ 2 := by
  obtain ⟨ℓ, hℓ, hloc⟩ := R1.localisation_of_bound hB C M
  refine ⟨(B + 1 / 2) * ℓ ^ 2, by positivity, fun U hU hUb hU0 hu h hh f => ?_⟩
  set y := (opP h fun p => 1 - C.χ p) f with hy
  have hA := Op.isSelfAdjoint_hamh h C.m U
  have hθ : Continuous fun ε : ℝ => Asm.thetaCut (h * ε) :=
    Asm.continuous_thetaCut.comp (continuous_const.mul continuous_id)
  have h1 := Asm.form_fcal_le_add hA (continuous_const.mul R1.continuous_negP) hθ
    (F := fun ε => h * negP ε) (a := B + 1 / 2) (c := 0) (fun e he =>
      R1.mul_negP_le (by linarith) hh (Asm.le_of_mem_spectrum_hamh C hU0 hu hh e he)) y
  -- `Θ(H) y = Θ(H) ψ_0(hD) y`
  have h2 : opP h (Asm.psiCut C.K 0) y = y := by
    rw [hy]
    exact congrArg (fun S : L2 d →L[ℂ] L2 d => S f) (Asm.opP_psiCut_mul_one_sub_chi C h 0)
  have h3 : ‖fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U) y‖ ≤ ℓ * h ^ 2 * ‖y‖ := by
    have h4 : ‖fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U) *
        opP h (Asm.psiCut C.K 0)‖ ≤ ℓ * h ^ 2 := by
      rw [← norm_star, star_mul, (Asm.isSelfAdjoint_fcal _ _).star_eq,
        (Op.isSelfAdjoint_opP _ _).star_eq]
      exact hloc U hU hUb hU0 hu h hh
    have h5 := (fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U) *
      opP h (Asm.psiCut C.K 0)).le_of_opNorm_le h4 y
    change ‖fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U)
      (opP h (Asm.psiCut C.K 0) y)‖ ≤ _ at h5
    rwa [h2] at h5
  have h4 : ‖fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U) y‖ ^ 2 ≤
      (ℓ * h ^ 2 * ‖y‖) ^ 2 := by gcongr
  calc _ ≤ (B + 1 / 2) * ‖fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U) y‖ ^ 2 +
        0 * ‖y‖ ^ 2 := h1
    _ ≤ (B + 1 / 2) * (ℓ * h ^ 2 * ‖y‖) ^ 2 + 0 * ‖y‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **One orbital**, uniformly in the potential:
`∫ U|f|² ≤ h² ∫ |∇f|² + (1+Ah⁴) ⟨χ(hD)f, h (H/h)₋ χ(hD)f⟩` in `[0,∞]`. -/
theorem R1.one_orbital_of_bound {B : ℝ} (hB : 0 ≤ B) (C : Cut d B) (M : ℝ) :
    ∃ A h₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧
    ∀ U : Pos d → ℝ, ContDiff ℝ 2 U → (∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n U x‖ ≤ M) →
    (∀ x, 0 ≤ U x) → (∀ x, U x ≤ B + 1 / 2) → ∀ h, 0 < h → h ≤ h₀ → ∀ f : L2 d,
      ∫⁻ x, ENNReal.ofReal (U x) * ‖f x‖ₑ ^ 2 ≤
        ENNReal.ofReal (h ^ 2) * dirichlet (f : Pos d → ℂ) + ENNReal.ofReal (1 + A * h ^ 4) *
          ENNReal.ofReal (⟪opP h C.χ f, fcal (fun ε => h * negP ε)
            (hamh h C.m U) (opP h C.χ f)⟫_ℂ).re := by
  obtain ⟨D₀, hD₀, hout⟩ := R1.outer_bound hB C M
  have hc₀ := C.c₀_pos
  set D := D₀ + 1 with hDdef
  have hD : 0 < D := by positivity
  refine ⟨2 * D / C.c₀, min 1 (C.c₀ / (2 * D)), by positivity, lt_min one_pos (by positivity),
    fun U hU hUb hU0 hu h hh hle f => ?_⟩
  have hh1 := hle.trans (min_le_left _ _)
  have hle3 := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  by_cases hf : dirichlet (f : Pos d → ℂ) = ⊤
  · rw [hf, ENNReal.mul_top (by simpa using hh.ne'), top_add]
    exact le_top
  have hA := Op.isSelfAdjoint_hamh h C.m U
  have hN : 0 ≤ fcal (fun ε => h * negP ε) (hamh h C.m U) :=
    Asm.fcal_nonneg (fun ε => mul_nonneg hh.le (R1.negP_nonneg ε)) _
  -- `-⟨f,Hf⟩ ≤ ⟨f,Nf⟩`
  have hNH : ∀ f : L2 d, -(⟪f, (opP h C.m - opX U) f⟫_ℂ).re ≤
      (⟪f, fcal (fun ε => h * negP ε) (hamh h C.m U) f⟫_ℂ).re := fun f => by
    have h1 := Asm.neg_form_le_fcal hA R1.continuous_negP (fun e => le_max_left _ _) f
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    rw [Asm.fcal_const_mul_apply R1.continuous_negP h hA, inner_smul_right, re_ofReal_mul]
    refine le_trans (le_of_eq ?_) h2
    rw [show opP h C.m - opX U = ham h C.m U from rfl, ← Asm.ham_eq_smul_hamh hh]
    change -(⟪f, (h : ℂ) • hamh h C.m U f⟫_ℂ).re = _
    rw [inner_smul_right, re_ofReal_mul, mul_neg]
  -- the part with large momentum
  have hout' : ∀ f : L2 d, (⟪(opP h fun p => 1 - C.χ p) f, fcal (fun ε => h * negP ε)
      (hamh h C.m U) ((opP h fun p => 1 - C.χ p) f)⟫_ℂ).re ≤
        D * h ^ 4 * ‖(opP h fun p => 1 - C.χ p) f‖ ^ 2 := fun f => by
    refine (hout U hU hUb hU0 hu h hh f).trans ?_
    gcongr
    linarith
  have hsmall : (1 + (2 * D / C.c₀ * h ^ 4)⁻¹) * (D * h ^ 4) ≤ C.c₀ := by
    have h1 : (1 + (2 * D / C.c₀ * h ^ 4)⁻¹) * (D * h ^ 4) = D * h ^ 4 + C.c₀ / 2 := by
      field_simp
    have h2 : h ^ 4 ≤ h := by
      calc h ^ 4 ≤ h ^ 1 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
        _ = h := pow_one h
    have h3 : D * h ^ 4 ≤ D * h := by gcongr
    rw [h1]
    linarith
  have key := Asm.orbital_ineq (M := opP h C.m) (U := opX U) hN hNH (Asm.opP_chi_add C h)
    (by positivity : 0 < 2 * D / C.c₀ * h ^ 4) hout' hsmall (Asm.form_m_add_le_dirichlet C hh f hf)
  -- back to `[0,∞]`
  obtain ⟨h1, h2⟩ := Kinetic.inner_mulFn_self (Asm.memLp_potential hU.continuous hU0 hu) f
  have h3 : ∫⁻ x, ENNReal.ofReal (U x) * ‖f x‖ₑ ^ 2 = ENNReal.ofReal (⟪f, opX U f⟫_ℂ).re := by
    rw [show opX U f = Kinetic.mulFn (fun x => (U x : ℂ)) f from rfl, h2, ofReal_re,
      ofReal_integral_eq_lintegral_ofReal h1
        (.of_forall fun x => mul_nonneg (hU0 x) (sq_nonneg _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hU0 x), Kinetic.ofReal_norm_sq]
  have h4 := form_nonneg hN (opP h C.χ f)
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal key).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hf]

/-- **D2.**  One orbital, for the potentials `aW`, `|a-1| ≤ a₀`, with the exact negative part:
`∫ aW|f|² ≤ h² ∫ |∇f|² + (1+Ah⁴) ⟨χ(hD)f, h (H_a/h)₋ χ(hD)f⟩`, `H_a = m(hD) - aW`. -/
theorem one_orbital_neg {Λ B : ℝ} {W : Pos d → ℝ} (hW : Adm (.periodic Λ) W)
    (hB : ∀ x, W x + 1 ≤ B) (C : Cut d B) : ∃ A h₀ a₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧ 0 < a₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ a, |a - 1| ≤ a₀ → ∀ f : L2 d,
      ∫⁻ x, ENNReal.ofReal (a * W x) * ‖f x‖ₑ ^ 2 ≤
        ENNReal.ofReal (h ^ 2) * dirichlet (f : Pos d → ℂ) + ENNReal.ofReal (1 + A * h ^ 4) *
          ENNReal.ofReal (⟪opP h C.χ f, fcal (fun ε => h * negP ε)
            (hamh h C.m fun x => a * W x) (opP h C.χ f)⟫_ℂ).re := by
  obtain ⟨M, a₀, ha₀, H⟩ := R1.exists_mul_bounds hW hB
  obtain ⟨A, h₀, hA, hh₀, h1⟩ := R1.one_orbital_of_bound (by linarith [hW.pos 0, hB 0]) C M
  refine ⟨A, h₀, a₀, hA, hh₀, ha₀, fun h hh hle a ha => ?_⟩
  obtain ⟨-, h2, h3, h4, h5⟩ := H a ha
  exact h1 _ h2 h3 h4 h5 h hh hle

end NextOrder.Fourth.Rods
