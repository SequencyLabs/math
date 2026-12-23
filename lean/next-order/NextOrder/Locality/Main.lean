module

public import NextOrder.Locality.Compare
public import NextOrder.Locality.PerCell

/-!
# The locality theorem in the whole space and per cell
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Final

theorem IsLocWeakGradient.sqrt_const_mul {ρ : Pos d → ℝ} {G : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient (fun x => √(ρ x)) G) {N : ℝ} (hN : 0 < N) :
    IsLocWeakGradient (fun x => √(N * ρ x)) fun j x => √N * G j x := by
  have h1 := h.mul (η := fun _ => √N) contDiff_const
  have h2 : ∀ j x, pd (fun _ : Pos d => √N) j x = 0 := fun j x => by simp [pd]
  simp_rw [h2, zero_mul, add_zero] at h1
  exact h1.congr (.of_forall fun x => (Real.sqrt_mul hN.le _).symm)

theorem exists_sqrt_const_mul_iff {ρ : Pos d → ℝ} {N : ℝ} (hN : 0 < N)
    (h : ∃ G, IsLocWeakGradient (fun x => √(N * ρ x)) G) :
    ∃ G, IsLocWeakGradient (fun x => √(ρ x)) G := by
  obtain ⟨G, hG⟩ := h
  have := hG.sqrt_const_mul (inv_pos.2 hN)
  simp_rw [inv_mul_cancel_left₀ hN.ne'] at this
  exact ⟨_, this⟩

theorem enorm_sqrt_mul_sq {N : ℝ} (hN : 0 < N) (y : ℝ) :
    ‖√N * y‖ₑ ^ 2 = ENNReal.ofReal N * ‖y‖ₑ ^ 2 := by
  rw [eNorm_mul, mul_pow, ← ofReal_norm_sq (√N), Real.norm_eq_abs, sq_abs, Real.sq_sqrt hN.le]

theorem gradOn_const_mul {Q : Set (Pos d)} {ρ : Pos d → ℝ} {N : ℝ} (hN : 0 < N) :
    gradOn Q (fun x => N * ρ x) = ENNReal.ofReal N * gradOn Q ρ := by
  have hN' : ENNReal.ofReal N ≠ 0 := by simpa using hN
  by_cases h : ∃ G, IsLocWeakGradient (fun x => √(ρ x)) G
  · obtain ⟨G, hG⟩ := h
    rw [gradOn_eq hG, gradOn_eq (hG.sqrt_const_mul hN), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [enorm_sqrt_mul_sq hN]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · have h1 : gradOn Q ρ = ⊤ := by_contra fun h2 => h (exists_grad_of_gradOn h2)
    have h2 : gradOn Q (fun x => N * ρ x) = ⊤ := by_contra fun h2 =>
      h (exists_sqrt_const_mul_iff hN (exists_grad_of_gradOn h2))
    rw [h1, h2, ENNReal.mul_top hN']

theorem tailOn_const_mul {Q : Set (Pos d)} {R : ℝ} {ρ : Pos d → ℝ} {N : ℝ} (hN : 0 < N) :
    tailOn Q R (fun x => N * ρ x) = ENNReal.ofReal N * tailOn Q R ρ := by
  have hN' : ENNReal.ofReal N ≠ 0 := by simpa using hN
  have e : ∀ {σ : Pos d → ℝ}, tailOn Q R σ ≠ ⊤ → ∃ G, IsLocWeakGradient (fun x => √(σ x)) G := by
    intro σ h
    by_contra hn
    exact h (by simp only [tailOn, iInf_eq_top]; exact fun G hG => absurd ⟨G, hG⟩ hn)
  by_cases h : ∃ G, IsLocWeakGradient (fun x => √(ρ x)) G
  · obtain ⟨G, hG⟩ := h
    rw [tailOn_eq hG, tailOn_eq (hG.sqrt_const_mul hN), mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [enorm_sqrt_mul_sq hN]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x => by rw [← ENNReal.ofReal_mul hN.le, mul_div_assoc]
  · have h1 : tailOn Q R ρ = ⊤ := by_contra fun h2 => h (e h2)
    have h2 : tailOn Q R (fun x => N * ρ x) = ⊤ := by_contra fun h2 =>
      h (exists_sqrt_const_mul_iff hN (e h2))
    rw [h1, h2, ENNReal.mul_top hN']

theorem IsLatDensity.const_mul {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    {ρ : Pos d → ℝ} (h : IsLatDensity v Q ρ) {N : ℝ} (hN : 0 < N) :
    IsLatDensity v Q fun x => N * ρ x := by
  refine ⟨h.nonneg.mono fun x hx => mul_nonneg hN.le hx, fun a => ?_, ?_, ?_⟩
  · filter_upwards [h.periodic a] with x hx using by rw [hx]
  · rw [gradOn_const_mul hN]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.grad
  · simp_rw [ENNReal.ofReal_mul hN.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.mass

/-- `tail_R(ρ)` of the paper. -/
def tail (R : ℝ) (ρ : Pos d → ℝ) : ℝ := (tailOn univ R ρ).toReal

/-- `tail_R^per(ρ)` of the paper: the tail in one cell. -/
def tailPer (Λ R : ℝ) (ρ : Pos d → ℝ) : ℝ := (tailOn (cell d Λ) R ρ).toReal

/-- **Theorem `thm:locality` (3.3).**  Two densities that agree for `|x| < 2R` have almost the same
next-order energies; the constant is `8C + 5/2`. -/
theorem locality {C : ℝ≥0} (hC : TwoSidedWith d C) {ρ ρ' : Pos d → ℝ} (hρ : IsH1Density ρ)
    (hρ' : IsH1Density ρ') {R : ℝ} (hR : 0 < R) (heq : ∀ᵐ x, ‖x‖ < 2 * R → ρ x = ρ' x) {N : ℝ}
    (hN : 0 < N) : 1 / N * |exc (fun x => N * ρ x) - exc (fun x => N * ρ' x)| ≤
      (8 * C + 5 / 2) * (tail R ρ + tail R ρ') := by
  have h0 : ∀ a : PUnit, a ≠ 0 → 4 * R ≤ ‖triv d a‖ := fun a ha => absurd (Subsingleton.elim _ _) ha
  have h := exc_compare isTiling_univ isTiling_univ hC.triv hC.triv hR h0 h0 (subset_univ _)
    (subset_univ _) ((isLatDensity_triv hρ).1.const_mul hN) ((isLatDensity_triv hρ').1.const_mul hN)
    (heq.mono fun x hx h1 => by rw [hx h1])
  rw [excOn_triv (hρ.const_mul hN.le), excOn_triv (hρ'.const_mul hN.le), tailOn_const_mul hN,
    tailOn_const_mul hN, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN.le] at h
  rw [one_div, inv_mul_le_iff₀ hN]
  refine h.trans (le_of_eq ?_)
  simp only [tail]; ring

/-- **Proposition 7.1.**  The same for a periodic density `ρ'` with a cell of side `Λ ≥ 4R` and a
density `ρ` on the whole space, if they agree for `|x| < 2R`.  The energy per cell is `latInf`. -/
theorem locality_periodic (hd : 1 ≤ d) {C : ℝ≥0} (hC : TwoSidedWith d C) {Λ : ℝ} {R : ℝ}
    (hR : 0 < R) (hΛ : 4 * R ≤ Λ) {ρ ρ' : Pos d → ℝ}
    (hρ : IsH1Density ρ) (hρ' : IsLatDensity (latt Λ) (cell d Λ) ρ')
    (heq : ∀ᵐ x, ‖x‖ < 2 * R → ρ' x = ρ x) {N : ℝ} (hN : 0 < N) :
    1 / N * |excOn (latt Λ) (cell d Λ) (fun x => N * ρ' x) - exc (fun x => N * ρ x)| ≤
      (8 * C + 5 / 2) * (tailPer Λ R ρ' + tail R ρ) := by
  have hΛ0 : 0 < Λ := by linarith
  have hP := twoSidedOn_latt hd hC hΛ0
  have h0 : ∀ a : PUnit, a ≠ 0 → 4 * R ≤ ‖triv d a‖ := fun a ha => absurd (Subsingleton.elim _ _) ha
  have h := exc_compare (isTiling_latt hΛ0) isTiling_univ hP hC.triv hR
    (fun a ha => hΛ.trans (le_norm_latt hΛ0 ha)) h0 (ball_subset_cell hΛ) (subset_univ _)
    (hρ'.const_mul hN) ((isLatDensity_triv hρ).1.const_mul hN)
    (heq.mono fun x hx h1 => by rw [hx h1])
  rw [excOn_triv (hρ.const_mul hN.le), tailOn_const_mul hN,
    tailOn_const_mul hN, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN.le] at h
  rw [one_div, inv_mul_le_iff₀ hN]
  refine h.trans (le_of_eq ?_)
  simp only [tail, tailPer]; ring

end Final

end NextOrder.Loc
