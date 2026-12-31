import Results.Wall.PairDeriv.Push

/-! The fields `-¼∇χ₀` and `-½∇χ`: derivatives of the cut-offs, bounds, supports. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PD

variable {ρ : ℝ}

/-- `χ₀` is smooth. -/
theorem smooth_chi0 (ρ : ℝ) : ContDiff ℝ ∞ (chi0 ρ) := by
  unfold chi0
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- `χ` is smooth. -/
theorem smooth_chi (ρ : ℝ) : ContDiff ℝ ∞ (chi ρ) := by
  unfold chi
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- `0 ≤ χ₀`. -/
theorem chi0_nonneg (ρ : ℝ) (c : E3) : 0 ≤ chi0 ρ c := Real.smoothTransition.nonneg _

/-- `0 ≤ χ`. -/
theorem chi_nonneg (ρ : ℝ) (y : E3) : 0 ≤ chi ρ y := Real.smoothTransition.nonneg _

/-- `χ₀ = 1` for `|c| ≥ 2ρ`. -/
theorem chi0_one (hρ : 0 < ρ) {c : E3} (h : 2 * ρ ≤ ‖c‖) : chi0 ρ c = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity)]
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-- `χ = 1` for `|y| ≤ 5ρ`. -/
theorem chi_one (hρ : 0 < ρ) {y : E3} (h : ‖y‖ ≤ 5 * ρ) : chi ρ y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith

/-- `χ = 0` for `|y| ≥ 6ρ`. -/
theorem chi_zero (hρ : 0 < ρ) {y : E3} (h : 6 * ρ ≤ ‖y‖) : chi ρ y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-- `∇χ₀ = 0` far out. -/
theorem fderiv_chi0_zero (hρ : 0 < ρ) {c : E3} (h : 6 * ρ ≤ ‖c‖) : fderiv ℝ (chi0 ρ) c = 0 := by
  have he : chi0 ρ =ᶠ[𝓝 c] fun _ => (1 : ℝ) := by
    have ho : IsOpen {x : E3 | 2 * ρ < ‖x‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds (show 2 * ρ < ‖c‖ by linarith)] with x hx
    exact chi0_one hρ (le_of_lt hx)
  rw [he.fderiv_eq]; simp

/-- `∇χ = 0` for `|y| ≥ 6ρ`, the sphere included. -/
theorem fderiv_chi_zero (hρ : 0 < ρ) {y : E3} (h : 6 * ρ ≤ ‖y‖) : fderiv ℝ (chi ρ) y = 0 := by
  refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun x => ?_)
  rw [chi_zero hρ h]
  exact chi_nonneg ρ x

/-- A component of the field on `c`. -/
def F0 (ρ : ℝ) (i : Fin 3) (c : E3) : ℝ :=
  -(1 / 4) * fderiv ℝ (chi0 ρ) c (EuclideanSpace.single i 1)

/-- A component of the field on a spectator. -/
def F1 (ρ : ℝ) (i : Fin 3) (y : E3) : ℝ :=
  -(1 / 2) * fderiv ℝ (chi ρ) y (EuclideanSpace.single i 1)

/-- The field on `c` is smooth. -/
theorem smooth_F0 (ρ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (F0 ρ i) :=
  contDiff_const.mul
    (((contDiff_infty_iff_fderiv.1 (smooth_chi0 ρ)).2).clm_apply contDiff_const)

/-- The field on a spectator is smooth. -/
theorem smooth_F1 (ρ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (F1 ρ i) :=
  contDiff_const.mul
    (((contDiff_infty_iff_fderiv.1 (smooth_chi ρ)).2).clm_apply contDiff_const)

/-- The field on `c` vanishes far out. -/
theorem F0_zero (hρ : 0 < ρ) (i : Fin 3) {c : E3} (h : 6 * ρ ≤ ‖c‖) : F0 ρ i c = 0 := by
  simp [F0, fderiv_chi0_zero hρ h]

/-- The field on a spectator vanishes far out. -/
theorem F1_zero (hρ : 0 < ρ) (i : Fin 3) {y : E3} (h : 6 * ρ ≤ ‖y‖) : F1 ρ i y = 0 := by
  simp [F1, fderiv_chi_zero hρ h]

/-- A smooth function that vanishes far out has bounded derivatives up to order two. -/
theorem bdd_two {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ} (h0 : ∀ x, R ≤ ‖x‖ → f x = 0) :
    ∃ B : ℝ, ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun x hx => h0 x ?_
    exact le_of_lt (by simpa using hx)
  have h : ∀ k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := fun k =>
    (hs.iteratedFDeriv k).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose B hB using h
  refine ⟨max (B 0) (max (B 1) (B 2)), fun k hk x => (hB k x).trans ?_⟩
  interval_cases k
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- One bound for all the fields. -/
theorem exists_K (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧
    (∀ i, ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (F0 ρ i) x‖ ≤ K) ∧
    ∀ i, ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (F1 ρ i) x‖ ≤ K := by
  have h0 := fun i => bdd_two (smooth_F0 ρ i) fun x hx => F0_zero hρ i hx
  have h1 := fun i => bdd_two (smooth_F1 ρ i) fun x hx => F1_zero hρ i hx
  choose B0 hB0 using h0
  choose B1 hB1 using h1
  refine ⟨1 + ∑ i, (|B0 i| + |B1 i|), by positivity, fun i k hk x => ?_, fun i k hk x => ?_⟩
  all_goals
    have hs : |B0 i| + |B1 i| ≤ ∑ j, (|B0 j| + |B1 j|) :=
      Finset.single_le_sum (f := fun j => |B0 j| + |B1 j|) (fun _ _ => by positivity)
        (Finset.mem_univ i)
  · linarith [hB0 i k hk x, le_abs_self (B0 i), abs_nonneg (B1 i)]
  · linarith [hB1 i k hk x, le_abs_self (B1 i), abs_nonneg (B0 i)]

/-- The bound and the Lipschitz bound of a field. -/
theorem val_lip {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) {K : ℝ}
    (hK : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ K) :
    (∀ x, |f x| ≤ K) ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖ := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have h := hK 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero] at h
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := K)
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => by
      have h := hK 1 (by norm_num) z
      rwa [norm_iteratedFDeriv_one] at h) (Set.mem_univ y) (Set.mem_univ x)
  simpa using h

/-- A field divided by its bound is a displacement function. -/
def bmp (f : E3 → ℝ) (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, 6 * ρ ≤ ‖x‖ → f x = 0) {K : ℝ}
    (hK : 0 < K) (hb : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ K) : Bmp ρ where
  w x := K⁻¹ * f x
  smooth := contDiff_const.mul hf
  zero x hx := by rw [h0 x hx, mul_zero]
  small k hk x := by
    have e : (fun x => K⁻¹ * f x) = K⁻¹ • f := rfl
    have h2 : ContDiffAt ℝ (k : ℕ) f x := (hf.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [e, iteratedFDeriv_const_smul_apply h2, norm_smul, norm_inv, Real.norm_of_nonneg hK.le,
      inv_mul_le_iff₀ hK, mul_one]
    exact hb k hk x

/-- The motion parameter for the shift `τ`. -/
def par3 (K : ℝ) (hK : 0 < K) (τ : E3) (h : K * ‖τ‖ ≤ 1 / 2) : Par3 where
  e := if τ = 0 then EuclideanSpace.single 0 1 else ‖τ‖⁻¹ • τ
  unit := by
    split_ifs with h0
    · simp
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  t := K * ‖τ‖
  small := by rwa [abs_of_nonneg (mul_nonneg hK.le (norm_nonneg _))]

/-- The motion of a normalised field with this parameter is the shift by `f τ`. -/
theorem push_par3 (f : E3 → ℝ) (K : ℝ) (hK : 0 < K) (τ : E3) (h : K * ‖τ‖ ≤ 1 / 2) (y : E3) :
    push (fun x => K⁻¹ * f x) (par3 K hK τ h).e (par3 K hK τ h).t y = y + f y • τ := by
  unfold push par3
  dsimp only
  congr 1
  rcases eq_or_ne τ 0 with h0 | h0
  · simp [h0]
  have hn : ‖τ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hK' := hK.ne'
  rw [if_neg h0, smul_smul]
  congr 1
  field_simp

end Results.Wall.PD
