import Results.Wall.SmoothStep.Smooth

/-! The cut-offs `ζ_i` of Section 13.3, and the estimates of their derivatives. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- `λ₂ = χ₀'(c) + Σ_a χ'(y_a)` of Section 13.3. -/
def lam2 (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  Real.smoothTransition ((‖z 1‖ ^ 2 - 484 / 100 * ρ ^ 2) / (141 / 100 * ρ ^ 2))
    + ∑ a, Real.smoothTransition ((25 * ρ ^ 2 - ‖spec z a‖ ^ 2) / (9 * ρ ^ 2))

/-- The cut-off `ζ_i`, `i = 0, …, I`. -/
def zet (ρ : ℝ) (I i : ℕ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  Real.smoothTransition ((i : ℝ) + 1 - ((I : ℝ) + 2) * lam2 ρ z)

namespace SS

/-- `χ₀'`. -/
def cc (ρ : ℝ) (c : E3) : ℝ :=
  Real.smoothTransition ((‖c‖ ^ 2 - 484 / 100 * ρ ^ 2) / (141 / 100 * ρ ^ 2))

/-- `χ'`. -/
def cy (ρ : ℝ) (y : E3) : ℝ :=
  Real.smoothTransition ((25 * ρ ^ 2 - ‖y‖ ^ 2) / (9 * ρ ^ 2))

/-- The first derivative of `g` in the direction `a`. -/
def d1 (g : E3 → ℝ) (a : Fin 3) (y : E3) : ℝ := fderiv ℝ g y (EuclideanSpace.single a 1)

/-- The second derivative of `g` in the direction `a`. -/
def d2 (g : E3 → ℝ) (a : Fin 3) (y : E3) : ℝ := d1 (d1 g a) a y

/-- `χ₀'` for `j = 0`, `χ'` else. -/
def gf (ρ : ℝ) {n : ℕ} (j : Fin (n + 1)) : E3 → ℝ := Fin.cases (cc ρ) (fun _ => cy ρ) j

/-- `lam2` as a sum over the particles other than `x`. -/
theorem lam2_eq (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) :
    lam2 ρ z = ∑ j : Fin (n + 1), gf ρ j (z j.succ) := by
  rw [Fin.sum_univ_succ]
  rfl

/-- The centre cut-off is smooth. -/
theorem cc_smooth (ρ : ℝ) : ContDiff ℝ ∞ (cc ρ) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- The spectator cut-off is smooth. -/
theorem cy_smooth (ρ : ℝ) : ContDiff ℝ ∞ (cy ρ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- The spectator cut-off vanishes beyond `5ρ`. -/
theorem cy_zero {ρ : ℝ} (hρ : 0 < ρ) {y : E3} (h : 5 * ρ ≤ ‖y‖) : cy ρ y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  have := pow_le_pow_left₀ (by linarith) h 2
  nlinarith

/-- The centre cut-off is 1 beyond `5ρ/2`. -/
theorem cc_one {ρ : ℝ} (hρ : 0 < ρ) {c : E3} (h : 5 / 2 * ρ ≤ ‖c‖) : cc ρ c = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (by linarith) h 2
  nlinarith

/-- The spectator cut-off has compact support. -/
theorem cy_compact {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (cy ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (5 * ρ))
    fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hy (cy_zero hρ (le_of_lt (not_le.1 h)))

/-- The centre cut-off is 1 outside a compact set. -/
theorem cc_compact {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport fun c => cc ρ c - 1 := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (5 / 2 * ρ))
    fun c hc => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hc (by simp [cc_one hρ (le_of_lt (not_le.1 h))])

/-- Each term of `lam2` has bounded derivatives. -/
theorem gf_bddDer {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (j : Fin (n + 1)) : BddDer (gf ρ j) := by
  induction j using Fin.cases with
  | zero => exact bddDer_of_compact (cc_smooth ρ) 1 (cc_compact hρ)
  | succ j =>
    change BddDer (cy ρ)
    exact bddDer_of_compact (cy_smooth ρ) 0 (by simpa only [sub_zero] using cy_compact hρ)

/-- `lam2` has bounded derivatives, for each `n`. -/
theorem lam2_bddDer {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : BddDer (lam2 ρ : Pos (n + 2) → ℝ) := by
  have e : (lam2 ρ : Pos (n + 2) → ℝ) = fun z => ∑ j : Fin (n + 1),
      gf ρ j (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) j.succ z) := by
    funext z
    rw [lam2_eq]
    rfl
  rw [e]
  exact BddDer.sum _ fun j _ => (gf_bddDer hρ j).comp_clm _

/-- The general cut-off `φ(c₀ - c₁ λ₂)`. -/
def cut (ρ : ℝ) (φ : ℝ → ℝ) (c₀ c₁ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  φ (c₀ - c₁ * lam2 ρ z)

/-- The cut-off `cut` is smooth and bounded with its derivatives. -/
theorem cut_smoothBdd {ρ : ℝ} (hρ : 0 < ρ) {φ : ℝ → ℝ} (hφ : Flat φ) (c₀ c₁ : ℝ) (n : ℕ) :
    SmoothBdd (cut ρ φ c₀ c₁ : Pos (n + 2) → ℝ) :=
  hφ.smoothBdd ((lam2_bddDer hρ n).const_sub_mul c₀ c₁)

/-- `lam2` is symmetric in the spectators. -/
theorem lam2_perm (ρ : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)) :
    lam2 ρ (z ∘ liftP π) = lam2 ρ z := by
  unfold lam2
  have h1 : (z ∘ liftP π) 1 = z 1 := rfl
  have h2 : ∀ a, spec (z ∘ liftP π) a = spec z (π a) := fun a => rfl
  simp only [h1, h2]
  congr 1
  exact Equiv.sum_comp π
    (fun a => Real.smoothTransition ((25 * ρ ^ 2 - ‖spec z a‖ ^ 2) / (9 * ρ ^ 2)))

/-- `lam2` sees only the nearby spectators. -/
theorem lam2_near {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {z z' : Pos (n + 2)} (h : NearEq ρ z z') :
    lam2 ρ z = lam2 ρ z' := by
  obtain ⟨_, h1, h2⟩ := h
  unfold lam2
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ‖spec z a‖ < 6 * ρ ∨ ‖spec z' a‖ < 6 * ρ
  · rw [h2 a ha]
  · rw [not_or] at ha
    have e1 := cy_zero hρ (y := spec z a) (by linarith [not_lt.1 ha.1])
    have e2 := cy_zero hρ (y := spec z' a) (by linarith [not_lt.1 ha.2])
    unfold cy at e1 e2
    rw [e1, e2]

/-- `cut` is blind to the remote spectators. -/
theorem cut_blind {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ → ℝ) (c₀ c₁ : ℝ) (n : ℕ) :
    Blind ρ (cut ρ φ c₀ c₁ : Pos (n + 2) → ℝ) :=
  ⟨fun π z => by simp only [cut, lam2_perm], fun z z' h => by simp only [cut, lam2_near hρ h]⟩

/-- Each term of `lam2` is nonnegative. -/
theorem gf_nonneg (ρ : ℝ) {n : ℕ} (j : Fin (n + 1)) (y : E3) : 0 ≤ gf ρ j y := by
  induction j using Fin.cases with
  | zero => exact Real.smoothTransition.nonneg _
  | succ j => exact Real.smoothTransition.nonneg _

/-- `lam2` is nonnegative. -/
theorem lam2_nonneg (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : 0 ≤ lam2 ρ z := by
  rw [lam2_eq]
  exact Finset.sum_nonneg fun j _ => gf_nonneg ρ j _

/-- The centre term is at most `lam2`. -/
theorem cc_le_lam2 (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : cc ρ (z 1) ≤ lam2 ρ z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.smoothTransition.nonneg _)

/-- A spectator term is at most `lam2`. -/
theorem cy_le_lam2 (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) (a : Fin n) :
    cy ρ (spec z a) ≤ lam2 ρ z := by
  refine le_trans ?_ (le_add_of_nonneg_left (Real.smoothTransition.nonneg _))
  exact Finset.single_le_sum (f := fun a => cy ρ (spec z a))
    (fun _ _ => Real.smoothTransition.nonneg _) (Finset.mem_univ a)

/-- Where `λ₂ < 1`, the pair and the spectators are in their places. -/
theorem of_lam2_lt {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {z : Pos (n + 2)} (h : lam2 ρ z < 1) :
    ‖z 1‖ < 5 / 2 * ρ ∧ ∀ a, 4 * ρ < ‖spec z a‖ := by
  constructor
  · by_contra hc
    have := cc_le_lam2 ρ z
    rw [cc_one hρ (not_lt.1 hc)] at this
    linarith
  · intro a
    by_contra hc
    have h1 : cy ρ (spec z a) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hc) 2
      nlinarith
    have := cy_le_lam2 ρ z a
    linarith

/-- The derivative of a smooth function is smooth. -/
theorem d1_smooth {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (a : Fin 3) : ContDiff ℝ ∞ (d1 g a) :=
  (hg.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The derivative of a constant vanishes. -/
theorem d1_const (c : ℝ) (a : Fin 3) : d1 (fun _ => c) a = fun _ => 0 := by
  funext y
  simp [d1]

/-- A constant does not change the derivative. -/
theorem d1_sub_const (g : E3 → ℝ) (c : ℝ) (a : Fin 3) : d1 (fun x => g x - c) a = d1 g a := by
  funext y
  simp only [d1, fderiv_sub_const]

/-- The derivative of a function constant at infinity has compact support. -/
theorem d1_compact {g : E3 → ℝ} (c : ℝ) (hc : HasCompactSupport fun x => g x - c) (a : Fin 3) :
    HasCompactSupport (d1 g a) := by
  rw [← d1_sub_const g c]
  exact hc.fderiv_apply ℝ _

/-- A derivative vanishes where the function is locally constant. -/
theorem d_eq_zero {g : E3 → ℝ} {s : Set E3} (hs : IsOpen s) (c : ℝ) (h : ∀ x ∈ s, g x = c)
    (a : Fin 3) {y : E3} (hy : y ∈ s) : d1 g a y = 0 ∧ d2 g a y = 0 := by
  have h1 : ∀ x ∈ s, d1 g a x = 0 := by
    intro x hx
    have : g =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [hs.mem_nhds hx] with z hz
      exact h z hz
    simp [d1, this.fderiv_eq]
  refine ⟨h1 y hy, ?_⟩
  have : d1 g a =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hs.mem_nhds hy] with z hz
    exact h1 z hz
  simp [d2, d1, this.fderiv_eq]

/-- The derivative of the spectator cut-off vanishes beyond `6ρ`. -/
theorem cy_d_zero {ρ : ℝ} (hρ : 0 < ρ) {y : E3} (h : 6 * ρ ≤ ‖y‖) (a : Fin 3) :
    d1 (cy ρ) a y = 0 ∧ d2 (cy ρ) a y = 0 := by
  refine d_eq_zero (s := {x : E3 | 5 * ρ < ‖x‖}) (isOpen_lt continuous_const continuous_norm) 0
    (fun x hx => cy_zero hρ (le_of_lt hx)) a ?_
  show 5 * ρ < ‖y‖
  linarith

/-- Bounds for the derivatives of the one-electron functions. -/
theorem g_bounds {ρ : ℝ} (hρ : 0 < ρ) : ∃ B₁ B₂ By : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ By ∧
    (∀ (a : Fin 3) (y : E3), |d1 (cc ρ) a y| ≤ B₁) ∧
    (∀ (a : Fin 3) (y : E3), |d2 (cc ρ) a y| ≤ B₂) ∧
    (∀ (a : Fin 3) (y : E3), |d2 (cy ρ) a y| ≤ B₂) ∧
    ∀ (a : Fin 3) (y : E3), d1 (cy ρ) a y ^ 2 ≤ By * cy ρ y := by
  have bd : ∀ (g : E3 → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → ∃ C, 0 ≤ C ∧ ∀ y, |g y| ≤ C := by
    intro g hg hc
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg.continuous
    exact ⟨C, (norm_nonneg _).trans (hC 0), fun y => by simpa using hC y⟩
  have c1 : ∀ a, HasCompactSupport (d1 (cc ρ) a) := fun a => d1_compact 1 (cc_compact hρ) a
  have y1 : ∀ a, HasCompactSupport (d1 (cy ρ) a) := fun a =>
    d1_compact 0 (by simpa only [sub_zero] using cy_compact hρ) a
  have c2 : ∀ a, HasCompactSupport (d2 (cc ρ) a) := fun a => by
    exact (c1 a).fderiv_apply ℝ _
  have y2 : ∀ a, HasCompactSupport (d2 (cy ρ) a) := fun a => by
    exact (y1 a).fderiv_apply ℝ _
  choose A hA0 hA using fun a => bd _ (d1_smooth (cc_smooth ρ) a) (c1 a)
  choose B hB0 hB using fun a => bd _ (d1_smooth (d1_smooth (cc_smooth ρ) a) a) (c2 a)
  choose C hC0 hC using fun a => bd _ (d1_smooth (d1_smooth (cy_smooth ρ) a) a) (y2 a)
  have hB2 : 0 ≤ ∑ a, B a + ∑ a, C a :=
    add_nonneg (Finset.sum_nonneg fun a _ => hB0 a) (Finset.sum_nonneg fun a _ => hC0 a)
  set B₂ := ∑ a, B a + ∑ a, C a + 1 with hB₂
  have leB : ∀ a, B a ≤ B₂ := fun a => by
    have := Finset.single_le_sum (fun b _ => hB0 b) (Finset.mem_univ a)
    have := Finset.sum_nonneg (s := Finset.univ) fun a _ => hC0 a
    linarith
  have leC : ∀ a, C a ≤ B₂ := fun a => by
    have := Finset.single_le_sum (fun b _ => hC0 b) (Finset.mem_univ a)
    have := Finset.sum_nonneg (s := Finset.univ) fun a _ => hB0 a
    linarith
  refine ⟨∑ a, A a, B₂, 2 * B₂, Finset.sum_nonneg fun a _ => hA0 a, by linarith, by linarith,
    fun a y => (hA a y).trans (Finset.single_le_sum (fun b _ => hA0 b) (Finset.mem_univ a)),
    fun a y => (hB a y).trans (leB a), fun a y => (hC a y).trans (leC a), fun a y => ?_⟩
  set e : E3 := EuclideanSpace.single a 1 with he
  have line : ∀ (g : E3 → ℝ), ContDiff ℝ ∞ g → ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => g (y + t • e)) (d1 g a (y + t • e)) t := by
    intro g hg t
    have h1 : HasDerivAt (fun t : ℝ => y + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add y
    exact ((hg.differentiable (by simp)) (y + t • e)).hasFDerivAt.comp_hasDerivAt t h1
  have h := sq_deriv_le (f := fun t : ℝ => cy ρ (y + t • e))
    (f' := fun t : ℝ => d1 (cy ρ) a (y + t • e))
    (f'' := fun t : ℝ => d2 (cy ρ) a (y + t • e)) (M := B₂) (by linarith)
    (line _ (cy_smooth ρ)) (line _ (d1_smooth (cy_smooth ρ) a))
    (fun t => (le_abs_self _).trans ((hC a _).trans (leC a)))
    (fun t => Real.smoothTransition.nonneg _)
  simpa using h

end SS

end Results.Wall
