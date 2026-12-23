module

public import NextOrder.Op.MediumPiece
public import NextOrder.Stub.K2

/-!
# Medium times: the sum over the dyadic scales

`medium_sum`: with a smoother `k` for `t₀` and a fixed cut-off `wc`, the contribution of the times
`S ≤ |s| ≤ t₀/h` to `∫ k(hs) s^{l-1} ⟨β₁(hD)δ_x, e^{isH} H^r β₂(hD)δ_x⟩ ds` is at most
`A h^{-d} S^{-N}`.

The function `1 - wc(s/S)` is a telescoping sum of the functions `θ(s/(2^jS))`, where
`θ(τ) = wc(τ/2) - wc(τ)` lives in `1 ≤ |τ| ≤ 4` (`dyadic_sum`).  The powers of `H` are derivatives
in time and are moved to the amplitude (`time_ibp_power`).  Each term is bounded by `medium_piece`
(`dyadic_piece`), and the sum over `j` is a geometric series.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op

variable {d : ℕ}

/-! ## Amplitudes -/

/-- All derivatives of a smooth function of compact support are bounded. -/
theorem exists_bound_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ ∀ n x, ‖iteratedDeriv n f x‖ ≤ M n := by
  choose M hM using fun n => (hc.toSchwartzMap hf).decay' 0 n
  have h1 : ∀ n x, ‖iteratedDeriv n f x‖ ≤ M n := fun n x => by
    have := hM n x
    rw [pow_zero, one_mul] at this
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact this
  exact ⟨M, fun n => (norm_nonneg _).trans (h1 n 0), h1⟩

/-- The amplitudes `f(τ) g(Tτ)`, `0 ≤ T ≤ 1`, are in a bounded set. -/
theorem exists_amplitude_le {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) : ∃ M : ℕ → ℝ, ∀ T : ℝ, 0 ≤ T → T ≤ 1 →
    ∀ n τ, ‖iteratedDeriv n (fun τ => f τ * g (T * τ)) τ‖ ≤ M n := by
  obtain ⟨F, hF0, hF⟩ := exists_bound_iteratedDeriv hf hfc
  obtain ⟨G, hG0, hG⟩ := exists_bound_iteratedDeriv hg hgc
  refine ⟨fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i),
    fun T hT0 hT1 n τ => ?_⟩
  have h1 : ContDiff ℝ ∞ fun τ => g (T * τ) := hg.comp (contDiff_const.mul contDiff_id)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le hf h1 τ (n := n) (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h2 : ∀ j, ‖iteratedDeriv j (fun τ => g (T * τ)) τ‖ ≤ G j := fun j => by
    rw [iteratedDeriv_comp_const_smul (hg.of_le (by exact_mod_cast le_top)) T, norm_smul]
    calc _ ≤ 1 * G j := by
          refine mul_le_mul ?_ (hG _ _) (norm_nonneg _) zero_le_one
          rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hT0]
          exact pow_le_one₀ hT0 hT1
      _ = _ := one_mul _
  have h3 := hF i τ
  have h4 := hF0 i
  have h5 := h2 (n - i)
  gcongr

/-- The derivatives live in the same closed set. -/
theorem iteratedDeriv_support {η : ℝ → ℂ} (h : ∀ τ, η τ ≠ 0 → 1 ≤ |τ| ∧ |τ| ≤ 4) (r : ℕ) (τ : ℝ)
    (hτ : iteratedDeriv r η τ ≠ 0) : 1 ≤ |τ| ∧ |τ| ≤ 4 := by
  by_contra hc
  have h1 : IsClosed {y : ℝ | 1 ≤ |y| ∧ |y| ≤ 4} :=
    (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  have h2 : η =ᶠ[𝓝 τ] fun _ => 0 := by
    filter_upwards [h1.isOpen_compl.mem_nhds hc] with y hy
    by_contra h3
    exact hy (h y h3)
  rw [h2.iteratedDeriv_eq] at hτ
  simp at hτ

/-! ## Powers of the Hamiltonian -/

/-- `∫ η(τ) ⟨v, e^{iTτH/h}H^r w⟩ dτ = (ih/T)^r ∫ η^{(r)}(τ) ⟨v, e^{iTτH/h}w⟩ dτ`. -/
theorem time_ibp_power {h T : ℝ} (hh : 0 < h) (hT : 0 < T) (m U : Pos d → ℝ) (v w : L2 d) (r : ℕ) :
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ τ, η τ * ⟪v, Ug h m U (T * τ) ((ham h m U ^ r) w)⟫_ℂ =
        (I * (h / T : ℝ)) ^ r * ∫ τ, iteratedDeriv r η τ * ⟪v, Ug h m U (T * τ) w⟫_ℂ := by
  induction r with
  | zero => intro η _ _; simp
  | succ r ih =>
    intro η hη hc
    set y : L2 d := (ham h m U ^ r) w with hy
    have e1 : (ham h m U ^ (r + 1)) w = ham h m U y := by rw [pow_succ']; rfl
    have hF : ∀ x : L2 d, Continuous fun τ : ℝ => ⟪v, Ug h m U (T * τ) x⟫_ℂ := fun x =>
      continuous_const.inner ((continuous_Ug_apply h m U x).comp (by fun_prop))
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => ⟪v, Ug h m U (T * τ) y⟫_ℂ)
        ((I * (T / h : ℝ)) * ⟪v, Ug h m U (T * τ) (ham h m U y)⟫_ℂ) τ := fun τ => by
      have h1 : HasDerivAt (fun τ : ℝ => T * τ) T τ := by
        simpa using (hasDerivAt_id' τ).const_mul T
      have h2 : HasDerivAt (fun τ : ℝ => Ug h m U (T * τ) y)
          (T • (I • hamh h m U (Ug h m U (T * τ) y))) τ :=
        (hasDerivAt_prop_apply (hamh h m U) y (T * τ)).scomp τ h1
      have h3 := (hasDerivAt_const τ v).inner ℂ h2
      refine h3.congr_deriv ?_
      have h4 : hamh h m U (Ug h m U (T * τ) y) =
          ((h⁻¹ : ℝ) : ℂ) • Ug h m U (T * τ) (ham h m U y) := by
        rw [Ug, apply_prop_apply]
        exact map_smul (prop (hamh h m U) (T * τ)) _ _
      rw [inner_zero_left, add_zero, h4, inner_smul_right_eq_smul, inner_smul_right,
        inner_smul_right, Complex.real_smul]
      push_cast
      ring
    have hη' : ContDiff ℝ ∞ (deriv η) := by
      have : ContDiff ℝ (∞ + 1) η := by simpa using hη
      exact (contDiff_succ_iff_deriv.1 this).2.2
    have h1 : ∫ τ, η τ * ((I * (T / h : ℝ)) * ⟪v, Ug h m U (T * τ) (ham h m U y)⟫_ℂ) =
        -∫ τ, deriv η τ * ⟪v, Ug h m U (T * τ) y⟫_ℂ := by
      refine integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun τ _ => (hη.differentiable (by simp) τ).hasDerivAt) (fun τ _ => hd τ) ?_ ?_ ?_
      · exact (hη.continuous.mul (continuous_const.mul (hF _))).integrable_of_hasCompactSupport
          hc.mul_right
      · exact (hη'.continuous.mul (hF _)).integrable_of_hasCompactSupport hc.deriv.mul_right
      · exact (hη.continuous.mul (hF _)).integrable_of_hasCompactSupport hc.mul_right
    have h2 := ih (deriv η) hη' hc.deriv
    rw [e1, iteratedDeriv_succ', pow_succ', mul_assoc, ← h2]
    have h3 : (I * (h / T : ℝ)) * (I * (T / h : ℝ)) = -1 := by
      have := hh.ne'
      have := hT.ne'
      push_cast
      field_simp
      simp
    have h4 : ∫ τ, η τ * ((I * (T / h : ℝ)) * ⟪v, Ug h m U (T * τ) (ham h m U y)⟫_ℂ) =
        (I * (T / h : ℝ)) * ∫ τ, η τ * ⟪v, Ug h m U (T * τ) (ham h m U y)⟫_ℂ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun τ => by ring)
    rw [h4] at h1
    linear_combination -(I * (h / T : ℝ)) * h1 +
      (∫ τ, η τ * ⟪v, Ug h m U (T * τ) (ham h m U y)⟫_ℂ) * h3

/-- Powers of `H` cost nothing: `(h/T)^r ≤ 1`. -/
theorem norm_time_ibp_power_le {h T : ℝ} (hh : 0 < h) (hT : h ≤ T) (m U : Pos d → ℝ) (v w : L2 d)
    (r : ℕ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ‖∫ τ, η τ * ⟪v, Ug h m U (T * τ) ((ham h m U ^ r) w)⟫_ℂ‖ ≤
      ‖∫ τ, iteratedDeriv r η τ * ⟪v, Ug h m U (T * τ) w⟫_ℂ‖ := by
  have hT0 := hh.trans_le hT
  rw [time_ibp_power hh hT0 m U v w r η hη hc, norm_mul, norm_pow, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hh hT0)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (div_pos hh hT0).le ((div_le_one hT0).2 hT))

/-! ## The dyadic partition -/

section Dyadic

variable {wc : ℝ → ℝ}

/-- `θ(τ) = wc(τ/2) - wc(τ)`. -/
def thetaC (wc : ℝ → ℝ) (τ : ℝ) : ℝ := wc (τ / 2) - wc τ

theorem thetaC_support (hwc1 : ∀ t, |t| ≤ 1 → wc t = 1) (hwc2 : ∀ t, 2 ≤ |t| → wc t = 0) {τ : ℝ}
    (h : thetaC wc τ ≠ 0) : 1 ≤ |τ| ∧ |τ| ≤ 4 := by
  have e : |τ / 2| = |τ| / 2 := by rw [abs_div, abs_two]
  constructor
  · by_contra hc
    refine h ?_
    rw [thetaC, hwc1 τ (not_le.1 hc).le, hwc1 (τ / 2) (by rw [e]; linarith [abs_nonneg τ]),
      sub_self]
  · by_contra hc
    refine h ?_
    rw [thetaC, hwc2 τ (by linarith), hwc2 (τ / 2) (by rw [e]; linarith), sub_self]

/-- The amplitude `θ(τ)τ^{l-1}` is smooth, also for `l = 0`, because `θ = 0` near `0`. -/
theorem contDiff_thetaC_zpow (hwc : ContDiff ℝ ∞ wc) (hwc1 : ∀ t, |t| ≤ 1 → wc t = 1)
    (hwc2 : ∀ t, 2 ≤ |t| → wc t = 0) (l : ℕ) :
    ContDiff ℝ ∞ fun τ => thetaC wc τ * τ ^ (l - 1 : ℤ) := by
  have h1 : ContDiff ℝ ∞ (thetaC wc) :=
    (hwc.comp (contDiff_id.div_const 2)).sub hwc
  rw [contDiff_iff_contDiffAt]
  intro τ
  by_cases hτ : τ = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h2 : {y : ℝ | |y| < 1} ∈ 𝓝 τ :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp [hτ])
    filter_upwards [h2] with y hy
    by_contra hc
    exact absurd (thetaC_support hwc1 hwc2 (left_ne_zero_of_mul hc)).1 (not_le.2 hy)
  · refine h1.contDiffAt.mul ?_
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ l * y⁻¹) τ :=
      (contDiff_id.pow l).contDiffAt.mul (contDiffAt_inv ℝ hτ)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hτ] with y hy
    rw [zpow_sub_one₀ hy, zpow_natCast]

/-- The telescoping sum `Σ_{j<J} θ(s/(2^jS)) = wc(s/(2^JS)) - wc(s/S)`. -/
theorem dyadic_sum (wc : ℝ → ℝ) (s S : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, thetaC wc (s / (2 ^ j * S)) = wc (s / (2 ^ J * S)) - wc (s / S) := by
  have h1 : ∀ j : ℕ, thetaC wc (s / (2 ^ j * S)) =
      wc (s / (2 ^ (j + 1) * S)) - wc (s / (2 ^ j * S)) := fun j => by
    rw [thetaC, div_div, pow_succ]; ring_nf
  rw [Finset.sum_congr rfl fun j _ => h1 j,
    Finset.sum_range_sub (fun j => wc (s / (2 ^ j * S)))]
  simp

end Dyadic

/-- One scale `T = λh` of the sum. -/
theorem dyadic_piece {B : ℕ → ℝ} {K v₀ t₀ : ℝ} (hv : 0 < v₀) (hK : 0 < K) (ht₀ : 0 < t₀)
    (ht₀' : 4 * t₀ ≤ 1) (h1 : B 1 * (4 * t₀) ≤ min (3 / (8 * K)) (√v₀ / 2)) {m : Pos d → ℝ}
    (hm : IsSymbol B K m) {k : ℝ → ℝ} (hk : IsSmoother t₀ k) {wc : ℝ → ℝ}
    (hwc : ContDiff ℝ ∞ wc) (hwc1 : ∀ t, |t| ≤ 1 → wc t = 1) (hwc2 : ∀ t, 2 ≤ |t| → wc t = 0)
    (β₁ β₂ : 𝓢(Pos d, ℂ)) (l r N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ (x : Pos d) (h Λ : ℝ), 0 < h → 1 ≤ Λ → Λ * h ≤ t₀ →
      ‖∫ s : ℝ, ((k (h * s) * thetaC wc (s / Λ) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) *
        ⟪pt h x β₁, prop (ham h m U) s ((ham h m U ^ r) (pt h x β₂))⟫_ℂ‖ ≤
          A * (h ^ d)⁻¹ * (Λ ^ N)⁻¹ := by
  set G : ℝ → ℂ := fun τ => ((thetaC wc τ * τ ^ (l - 1 : ℤ) : ℝ) : ℂ) with hG
  have hG1 : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp
    (contDiff_thetaC_zpow hwc hwc1 hwc2 l)
  have hG2 : ∀ τ, G τ ≠ 0 → 1 ≤ |τ| ∧ |τ| ≤ 4 := fun τ hτ =>
    thetaC_support hwc1 hwc2 (left_ne_zero_of_mul (Complex.ofReal_ne_zero.1 hτ))
  have hG3 : HasCompactSupport G := hasCompactSupport_of_eight fun τ hτ => by
    by_contra hc
    exact absurd (hG2 τ hc).2 (not_le.2 hτ)
  obtain ⟨M, hM⟩ := exists_amplitude_le hG1 hG3 hk.contDiff_ofReal hk.hasCompactSupport_ofReal
  obtain ⟨A, hA, H⟩ := medium_piece hv hK (by positivity : 0 < 4 * t₀) ht₀' h1 hm β₁ β₂
    (fun n => M (n + r)) (N + l)
  refine ⟨A, hA, fun U hU x h Λ hh hΛ hT => ?_⟩
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  set T : ℝ := Λ * h with hTdef
  have hT0 : 0 < T := mul_pos hΛ0 hh
  have hT1 : T ≤ 1 := by linarith
  have hhT : h ≤ T := le_mul_of_one_le_left hh.le hΛ
  set η : ℝ → ℂ := fun τ => G τ * (k (T * τ) : ℂ) with hη
  have hη1 : ContDiff ℝ ∞ η := hG1.mul (hk.contDiff_ofReal.comp (contDiff_const.mul contDiff_id))
  have hη2 : HasCompactSupport η := hG3.mul_right
  set w : L2 d := (ham h m U ^ r) (pt h x β₂) with hw
  -- the substitution `s = Λτ`
  have e1 : ∫ s : ℝ, ((k (h * s) * thetaC wc (s / Λ) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) *
        ⟪pt h x β₁, prop (ham h m U) s w⟫_ℂ =
      ((Λ ^ l : ℝ) : ℂ) * ∫ τ, η τ * ⟪pt h x β₁, Ug h m U (T * τ) w⟫_ℂ := by
    have h2 := Measure.integral_comp_mul_left (fun s : ℝ =>
      ((k (h * s) * thetaC wc (s / Λ) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) *
        ⟪pt h x β₁, prop (ham h m U) s w⟫_ℂ) Λ
    have h3 : ∀ τ : ℝ, ((k (h * (Λ * τ)) * thetaC wc (Λ * τ / Λ) * (Λ * τ) ^ (l - 1 : ℤ) : ℝ) : ℂ) *
        ⟪pt h x β₁, prop (ham h m U) (Λ * τ) w⟫_ℂ =
        ((Λ ^ (l - 1 : ℤ) : ℝ) : ℂ) * (η τ * ⟪pt h x β₁, Ug h m U (T * τ) w⟫_ℂ) := fun τ => by
      have a1 : h * (Λ * τ) = T * τ := by rw [hTdef]; ring
      have a2 : h⁻¹ * (T * τ) = Λ * τ := by rw [hTdef]; field_simp
      rw [Ug_eq_prop, a2, a1, mul_div_cancel_left₀ _ hΛ0.ne', mul_zpow]
      simp only [hη, hG]
      push_cast
      ring
    simp only [h3] at h2
    rw [integral_const_mul, abs_of_pos (inv_pos.2 hΛ0), Complex.real_smul,
      zpow_sub_one₀ hΛ0.ne', zpow_natCast, ofReal_mul, mul_comm ((Λ ^ l : ℝ) : ℂ), mul_assoc] at h2
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero hΛ0.ne')) h2).symm
  have h4 := norm_time_ibp_power_le hh hhT m U (pt h x β₁) (pt h x β₂) r hη1 hη2
  have h5 := H U hU x h T hh hhT (by linarith) (iteratedDeriv r η)
    (by rw [iteratedDeriv_eq_iterate]; exact hη1.iterate_deriv r)
    (iteratedDeriv_support (fun τ hτ => hG2 τ (left_ne_zero_of_mul hτ)) r) (fun n τ => by
      have := hM T hT0.le hT1 (n + r) τ
      rwa [iteratedDeriv_eq_iterate, Function.iterate_add_apply, ← iteratedDeriv_eq_iterate,
        ← iteratedDeriv_eq_iterate] at this)
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have e2 : h / T = Λ⁻¹ := by rw [hTdef]; field_simp
  calc _ ≤ Λ ^ l * (A * (h ^ d)⁻¹ * (h / T) ^ (N + l)) := by gcongr; exact h4.trans h5
    _ = _ := by rw [e2, pow_add, inv_pow, inv_pow]; field_simp

/-- P13.  Medium times, summed over the dyadic scales; `wc` is a fixed cut-off, `s = t/h`. -/
theorem medium_sum {B : ℕ → ℝ} {K v₀ t₀ : ℝ} (hv : 0 < v₀) (hK : 0 < K) (ht₀ : 0 < t₀)
    (ht₀' : 4 * t₀ ≤ 1) (h1 : B 1 * (4 * t₀) ≤ min (3 / (8 * K)) (√v₀ / 2)) {m : Pos d → ℝ}
    (hm : IsSymbol B K m) {k : ℝ → ℝ} (hk : IsSmoother t₀ k) {wc : ℝ → ℝ}
    (hwc : ContDiff ℝ ∞ wc) (hwc1 : ∀ t, |t| ≤ 1 → wc t = 1) (hwc2 : ∀ t, 2 ≤ |t| → wc t = 0)
    (β₁ β₂ : 𝓢(Pos d, ℂ)) (l r N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ (x : Pos d) (h S : ℝ), 0 < h → h ≤ 1 → 1 ≤ S →
      ‖∫ s : ℝ, ((k (h * s) * (1 - wc (s / S)) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) *
        ⟪pt h x β₁, prop (ham h m U) s ((ham h m U ^ r) (pt h x β₂))⟫_ℂ‖ ≤
          A * (h ^ d)⁻¹ * (S ^ N)⁻¹ := by
  obtain ⟨A, hA, H⟩ := dyadic_piece hv hK ht₀ ht₀' h1 hm hk hwc hwc1 hwc2 β₁ β₂ l r (N + 1)
  refine ⟨A * 2, by positivity, fun U hU x h S hh _ hS => ?_⟩
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  set F : ℝ → ℂ := fun s => ⟪pt h x β₁, prop (ham h m U) s ((ham h m U ^ r) (pt h x β₂))⟫_ℂ with hF
  have hFc : Continuous F := continuous_const.inner (continuous_prop_apply _ _)
  -- the number of scales
  have hex : ∃ J : ℕ, t₀ ≤ 2 ^ J * S * h := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (t₀ / (S * h)) (one_lt_two (α := ℝ))
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hJ
    rw [mul_assoc]; exact hJ.le
  classical
  set J := Nat.find hex with hJdef
  have hJ : t₀ ≤ 2 ^ J * S * h := Nat.find_spec hex
  have hlt : ∀ j < J, 2 ^ j * S * h ≤ t₀ := fun j hj => (not_le.1 (Nat.find_min hex hj)).le
  -- the partition
  have e1 : ∀ s : ℝ, ((k (h * s) * (1 - wc (s / S)) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) * F s =
      ∑ j ∈ Finset.range J,
        ((k (h * s) * thetaC wc (s / (2 ^ j * S)) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) * F s := fun s => by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.mul_sum, dyadic_sum]
    by_cases hs : t₀ ≤ |h * s|
    · rw [hk.supp _ hs]; simp
    · have h2 : wc (s / (2 ^ J * S)) = 1 := by
        refine hwc1 _ ?_
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 ^ J * S), div_le_one (by positivity)]
        rw [abs_mul, abs_of_pos hh] at hs
        nlinarith
      rw [h2]
  have hint : ∀ j : ℕ, Integrable fun s : ℝ =>
      ((k (h * s) * thetaC wc (s / (2 ^ j * S)) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) * F s := fun j => by
    have hL : (0 : ℝ) < 2 ^ j * S := by positivity
    have c1 : Continuous fun s : ℝ =>
        k (h * s) * thetaC wc (s / (2 ^ j * S)) * s ^ (l - 1 : ℤ) := by
      have c2 := (contDiff_thetaC_zpow hwc hwc1 hwc2 l).continuous.comp
        (continuous_id.div_const (2 ^ j * S))
      have c3 : Continuous fun s : ℝ => k (h * s) := hk.continuous.comp (by fun_prop)
      refine (c3.mul (c2.mul_const ((2 ^ j * S) ^ (l - 1 : ℤ)))).congr fun s => ?_
      simp only [Pi.mul_apply, Function.comp_apply, id]
      rw [div_zpow, mul_assoc (thetaC _ _), div_mul_cancel₀ _ (zpow_ne_zero _ hL.ne'), mul_assoc]
    refine ((Complex.continuous_ofReal.comp c1).mul hFc).integrable_of_hasCompactSupport ?_
    refine .intro (isCompact_Icc (a := -(t₀ / h)) (b := t₀ / h)) fun s hs => ?_
    rw [mem_Icc, ← abs_le, not_le, div_lt_iff₀ hh] at hs
    have : k (h * s) = 0 := hk.supp _ (by rw [abs_mul, abs_of_pos hh]; linarith)
    simp [this]
  refine (congrArg norm (integral_congr_ae (μ := volume) (.of_forall e1))).trans_le ?_
  rw [integral_finsetSum _ fun j _ => hint j]
  have h3 : ∀ j ∈ Finset.range J, ‖∫ s : ℝ,
      ((k (h * s) * thetaC wc (s / (2 ^ j * S)) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) * F s‖ ≤
        A * (h ^ d)⁻¹ * (S ^ N)⁻¹ * (1 / 2) ^ j := fun j hj => by
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    refine (H U hU x h (2 ^ j * S) hh (one_le_mul_of_one_le_of_one_le h2j hS)
      (hlt j (Finset.mem_range.1 hj))).trans ?_
    rw [mul_assoc _ (S ^ N)⁻¹]
    have h4 : S ^ N * 2 ^ j ≤ (2 ^ j * S) ^ (N + 1) := by
      rw [mul_pow, mul_comm (S ^ N)]
      exact mul_le_mul (le_self_pow₀ h2j (by omega)) (pow_le_pow_right₀ hS (by omega))
        (by positivity) (by positivity)
    have h5 : ((2 ^ j * S) ^ (N + 1))⁻¹ ≤ (S ^ N)⁻¹ * (1 / 2) ^ j := by
      rw [one_div, inv_pow, ← mul_inv]
      gcongr
    gcongr
  calc _ ≤ ∑ j ∈ Finset.range J, A * (h ^ d)⁻¹ * (S ^ N)⁻¹ * (1 / 2) ^ j :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum h3)
    _ = A * (h ^ d)⁻¹ * (S ^ N)⁻¹ * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ A * (h ^ d)⁻¹ * (S ^ N)⁻¹ * 2 := by
        gcongr
        exact sum_geometric_two_le J
    _ = _ := by ring

end NextOrder.Op
