module

public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Stub.B2

/-!
# Sums of derivatives of eigenfunctions with weights (package B8)

`(e, φ)` is an eigenbasis in the setting `LocalAt`, `w_i ≥ 0` are weights, bounded for `e_i ≤ 1/2`,
and `O((k/(1+|e_i|))^N)` for `e_i > 1/2` (`Wt`).  If `k^d ∑ w_i |φ_i(x)|² ≤ S` for all `x` with
`|x - z| ≤ 1/16`, then for `|y - z| ≤ 1/32`

* `sum_deriv_le`: `k^d ∑ w_i |k^p D^pφ_i(y)|² ≤ C S + A k²`,
* `dens_deriv_le`: `k^d |k^p D^p (∑ a_i |φ_i|²)(y)| ≤ C S + A k²` if `|a_i| ≤ w_i`,

where `C` does not depend on the bounds `B` of the potential.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.B8

open NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-! ## Weights -/

/-- Weights that are bounded, and small for energies above `1/2`. -/
structure Wt (M : ℕ → ℝ) (k : ℝ) (e w : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  le : ∀ i, w i ≤ M 0
  high : ∀ i N, 1 / 2 < e i → w i * (1 + |e i|) ^ N ≤ M N * k ^ N

/-- `s ↦ lam(s)` rapidly decreasing gives weights `lam(e_i/k)`. -/
theorem exists_wt_rapid {lam : ℝ → ℝ} (hR : Rapid lam) (h0 : ∀ s, 0 ≤ lam s) :
    ∃ M : ℕ → ℝ, ∀ (k : ℝ) (e : ℕ → ℝ), 0 < k → Wt M k e fun i => lam (e i / k) := by
  choose C hC using hR
  refine ⟨fun N => 3 ^ N * C N, fun k e hk => ⟨fun i => h0 _, fun i => ?_, fun i N hi => ?_⟩⟩
  · have := hC 0 (e i / k)
    simpa [abs_of_nonneg (h0 _)] using this
  · have h1 := hC N (e i / k)
    rw [abs_of_nonneg (h0 _)] at h1
    have h2 : 1 + |e i| ≤ 3 * k * (1 + |e i / k|) := by
      rw [abs_div, abs_of_pos hk, abs_of_pos (by linarith)]
      have : 3 * k * (1 + e i / k) = 3 * k + 3 * e i := by field_simp
      rw [this]
      linarith
    calc lam (e i / k) * (1 + |e i|) ^ N
        ≤ lam (e i / k) * (3 * k * (1 + |e i / k|)) ^ N := by
          gcongr
          exact h0 _
      _ = 3 ^ N * k ^ N * ((1 + |e i / k|) ^ N * lam (e i / k)) := by rw [mul_pow, mul_pow]; ring
      _ ≤ 3 ^ N * k ^ N * C N := by gcongr
      _ = _ := by ring

theorem Wt.rapid {M : ℕ → ℝ} {k E : ℝ} {e w : ℕ → ℝ} (hw : Wt M k e w) (he : ∀ i, -E ≤ e i)
    {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ w i) (N : ℕ) : ∃ C, ∀ i, (1 + |e i|) ^ N * |a i| ≤ C := by
  refine ⟨max ((2 + |E|) ^ N * M 0) (M N * k ^ N), fun i => ?_⟩
  refine (mul_le_mul_of_nonneg_left (ha i) (by positivity)).trans ?_
  rcases le_or_gt (e i) (1 / 2) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : |e i| ≤ 1 + |E| := by
      rw [abs_le]
      constructor
      · linarith [he i, le_abs_self E]
      · linarith [abs_nonneg E]
    have h2 : 0 ≤ M 0 := (hw.nonneg i).trans (hw.le i)
    have h3 : 1 + |e i| ≤ 2 + |E| := by linarith
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h3 N) (hw.le i) (hw.nonneg i)
      (by positivity)
  · refine le_trans ?_ (le_max_right _ _)
    rw [mul_comm]
    exact hw.high i N h

/-! ## The weight `(1+|x-y|/k)^{-(d+1)}` -/

/-- The integral of `(1+|x-y|/k)^{-(d+1)}` over `ℝ^d` is `J k^d`. -/
theorem exists_weight_integral (d : ℕ) : ∃ J : ℝ, 0 ≤ J ∧ ∀ (y : Pos d) (k : ℝ), 0 < k →
    Integrable (fun x : Pos d => ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹) ∧
    ∫ x : Pos d, ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ = J * k ^ d := by
  set f : Pos d → ℝ := fun y => ((1 + ‖y‖) ^ (d + 1))⁻¹ with hf
  have h1 : Integrable f := by
    have := integrable_one_add_norm (E := Pos d) (μ := volume) (r := (d + 1 : ℕ))
      (by simp)
    refine this.congr (.of_forall fun y => ?_)
    simp only [hf]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ⟨∫ y, f y, integral_nonneg fun y => by positivity, fun y k hk => ?_⟩
  have e : (fun x : Pos d => ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹) = fun x => f (k⁻¹ • (x - y)) := by
    funext x
    simp only [hf]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk, inv_mul_eq_div]
  rw [e]
  refine ⟨(h1.comp_smul (inv_ne_zero hk.ne')).comp_sub_right y, ?_⟩
  rw [integral_sub_right_eq_self (fun x => f (k⁻¹ • x)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume f hk.le]
  simp [mul_comm]

/-! ## The crude count in local units -/

theorem exists_count (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℕ → ℝ) (K v₀ : ℝ) (q n : ℕ)
    (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
    LocalAt B K v₀ q ℓ k z u u' e φ → ∀ s : Finset ℕ,
      k ^ ((2 * q + 1) * d + n) * ∑ i ∈ s, ((1 + |e i|) ^ (d + 1))⁻¹ ≤ C * k ^ n := by
  obtain ⟨C, hC, h⟩ := eig_weight d hd
  refine ⟨C * 2 ^ d, by positivity, fun B K v₀ q n ℓ k z u u' e φ hk hk1 hL s => ?_⟩
  have hℓ : 0 < ℓ := by linarith [hL.side]
  have hkq : k ^ q ≤ 1 := pow_le_one₀ hk.le hk1
  have h1 : 1 ≤ (k ^ q)⁻¹ := (one_le_inv₀ (by positivity)).2 hkq
  obtain ⟨h2, h3⟩ := h ℓ k _ u e φ hℓ hk h1 hL.up hL.smooth hL.per hL.eig
  have h4 : 1 + ℓ / k ≤ 2 * (k ^ (q + 1))⁻¹ := by
    have h5 : ℓ / k ≤ (k ^ (q + 1))⁻¹ := by
      rw [pow_succ, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hL.side_le (by positivity)
    have h6 : 1 ≤ (k ^ (q + 1))⁻¹ :=
      (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hk.le hk1)
    linarith
  have h7 : ∑ i ∈ s, ((1 + |e i|) ^ (d + 1))⁻¹ ≤ C * (2 * (k ^ (q + 1))⁻¹) ^ d * ((k ^ q)⁻¹) ^ d :=
    (h2.sum_le_tsum s fun i _ => by positivity).trans (h3.trans (by gcongr))
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
  have h8 : k ^ ((2 * q + 1) * d + n) = (k ^ (q + 1)) ^ d * (k ^ q) ^ d * k ^ n := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [h8, mul_pow, inv_pow, inv_pow]
  field_simp

/-! ## Sums of squares of derivatives -/

/-- **Derivatives of eigenfunctions, summed with weights.** -/
theorem sum_deriv_le (hd : 1 ≤ d) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ)
    (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ (q : ℕ) (M : ℕ → ℝ),
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ),
      0 < k → k ≤ 1 → LocalAt B K v₀ q ℓ k z u u' e φ → ∀ w, Wt M k e w → ∀ S : ℝ,
      (∀ x, ‖x - z‖ ≤ 1 / 16 → k ^ d * ∑' i, w i * ‖φ i x‖ ^ 2 ≤ S) → ∀ y, ‖y - z‖ ≤ 1 / 32 →
        Summable (fun i => w i * (k ^ p * ‖iteratedFDeriv ℝ p (φ i) y‖) ^ 2) ∧
        k ^ d * ∑' i, w i * (k ^ p * ‖iteratedFDeriv ℝ p (φ i) y‖) ^ 2 ≤ C * S + A * k ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := deriv_le_avg K v₀ t₀ m χ κ p
  obtain ⟨J, hJ, hJ'⟩ := exists_weight_integral d
  obtain ⟨C₃, hC₃, h₃⟩ := exists_count d hd
  refine ⟨C₁ * J, by positivity, fun B hF q M => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (2 * q + 1) * d + 2 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁, h₁⟩ := h₁ B hF q n
  obtain ⟨N, A₂, hA₂, h₂⟩ := deriv_crude hF q p
  set A₀ := |M 0| * A₁ + A₂ ^ 2 * |M (2 * N + (d + 1) + n)| with hA₀
  have hA0 : 0 ≤ A₀ := by positivity
  refine ⟨A₀ * C₃, by positivity, fun ℓ k z u u' e φ hk hk1 hL w hw S hS y hy => ?_⟩
  have hℓ : 0 < ℓ := by linarith [hL.side]
  have hy' : ‖y - z‖ ≤ 1 / 16 := by linarith
  -- the densities are summable
  have hrap := hw.rapid (E := (k ^ q)⁻¹) (fun i => hL.eig.neg_le hℓ hL.smooth hL.per hL.up i)
    (a := w) (fun i => (abs_of_nonneg (hw.nonneg i)).le)
  obtain ⟨-, hsum, -⟩ := hL.eig.contDiff_dens hd hℓ hk hL.smooth hL.per hrap
  set X : ℕ → ℝ := fun i => (k ^ p * ‖iteratedFDeriv ℝ p (φ i) y‖) ^ 2 with hX
  set ζ : Pos d → ℝ := fun x => ((1 + ‖x - y‖ / k) ^ (d + 1))⁻¹ with hζ
  have hζ0 : ∀ x, 0 ≤ ζ x := fun x => by positivity
  set E : ℕ → ℝ := fun i => ((1 + |e i|) ^ (d + 1))⁻¹ with hE
  set Jn : ℕ → ℝ := fun i => (k ^ d)⁻¹ * ∫ x in Metric.ball y (1 / 32), ζ x * ‖φ i x‖ ^ 2 with hJn
  have hJ0 : ∀ i, 0 ≤ Jn i := fun i => by
    have : 0 ≤ ∫ x in Metric.ball y (1 / 32), ζ x * ‖φ i x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (hζ0 x) (sq_nonneg _)
    positivity
  -- one eigenfunction
  have hone : ∀ i, w i * X i ≤ C₁ * (w i * Jn i) + A₀ * (k ^ n * E i) := fun i => by
    have hw0 := hw.nonneg i
    rcases le_or_gt (e i) (1 / 2) with hi | hi
    · have a1 := h₁ ℓ k z u u' e φ hk hk1 hL i hi y hy'
      have a2 : w i * X i ≤ w i * (C₁ * Jn i + A₁ * k ^ n * E i) :=
        mul_le_mul_of_nonneg_left a1 hw0
      refine a2.trans ?_
      have a3 : w i * (A₁ * k ^ n * E i) ≤ |M 0| * (A₁ * k ^ n * E i) :=
        mul_le_mul_of_nonneg_right ((hw.le i).trans (le_abs_self _)) (by positivity)
      have a4 : |M 0| * (A₁ * k ^ n * E i) ≤ A₀ * (k ^ n * E i) := by
        rw [show |M 0| * (A₁ * k ^ n * E i) = |M 0| * A₁ * (k ^ n * E i) by ring]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hA₀]
        exact le_add_of_nonneg_right (by positivity)
      linarith [show w i * (C₁ * Jn i + A₁ * k ^ n * E i) =
        C₁ * (w i * Jn i) + w i * (A₁ * k ^ n * E i) by ring]
    · have a1 := h₂ ℓ k z u u' e φ hk hk1 hL i y hy'
      set b := 1 + |e i| with hb
      have hb1 : 1 ≤ b := by rw [hb]; linarith [abs_nonneg (e i)]
      have a2 : X i ≤ (A₂ * (k ^ N)⁻¹ * b ^ N) ^ 2 := by
        simp only [hX]
        have : k ^ p * ‖iteratedFDeriv ℝ p (φ i) y‖ ≤ 1 * (A₂ * (k ^ N)⁻¹ * b ^ N) :=
          mul_le_mul (pow_le_one₀ hk.le hk1) a1 (norm_nonneg _) zero_le_one
        rw [one_mul] at this
        exact pow_le_pow_left₀ (by positivity) this 2
      have a3 := hw.high i (2 * N + (d + 1) + n) hi
      have a4 : w i * X i ≤ A₂ ^ 2 * |M (2 * N + (d + 1) + n)| * (k ^ n * E i) := by
        calc w i * X i ≤ w i * (A₂ * (k ^ N)⁻¹ * b ^ N) ^ 2 := by gcongr
          _ = A₂ ^ 2 * (k ^ (2 * N))⁻¹ * (w i * (b ^ (2 * N) * b ^ (d + 1) * 1)) * E i := by
            simp only [hE]
            have : b ^ (d + 1) ≠ 0 := by positivity
            field_simp
            ring
          _ ≤ A₂ ^ 2 * (k ^ (2 * N))⁻¹ * (w i * (b ^ (2 * N) * b ^ (d + 1) * b ^ n)) * E i := by
            gcongr
            exact one_le_pow₀ hb1
          _ = A₂ ^ 2 * (k ^ (2 * N))⁻¹ * (w i * b ^ (2 * N + (d + 1) + n)) * E i := by
            rw [pow_add b (2 * N + (d + 1)) n, pow_add b (2 * N) (d + 1)]
          _ ≤ A₂ ^ 2 * (k ^ (2 * N))⁻¹ * (|M (2 * N + (d + 1) + n)| *
              k ^ (2 * N + (d + 1) + n)) * E i := by
            have a5 : w i * b ^ (2 * N + (d + 1) + n) ≤ |M (2 * N + (d + 1) + n)| *
                k ^ (2 * N + (d + 1) + n) :=
              a3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a5 (by positivity))
              (by positivity)
          _ = A₂ ^ 2 * |M (2 * N + (d + 1) + n)| * (k ^ n * E i) * k ^ (d + 1) := by
            rw [pow_add k (2 * N + (d + 1)) n, pow_add k (2 * N) (d + 1)]
            field_simp
          _ ≤ A₂ ^ 2 * |M (2 * N + (d + 1) + n)| * (k ^ n * E i) * 1 := by
            gcongr
            exact pow_le_one₀ hk.le hk1
          _ = _ := by ring
      refine a4.trans (le_trans ?_ (le_add_of_nonneg_left
        (mul_nonneg hC₁ (mul_nonneg hw0 (hJ0 i)))))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hA₀]
      exact le_add_of_nonneg_left (by positivity)
  -- the averages
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (by positivity)
    (tsum_nonneg fun i => mul_nonneg (hw.nonneg i) (sq_nonneg _))) (hS z (by simp))
  obtain ⟨i1, i2⟩ := hJ' y k hk
  have havg : ∀ s : Finset ℕ, k ^ d * ∑ i ∈ s, w i * Jn i ≤ J * S := fun s => by
    have hcont : ∀ i, Continuous fun x => ζ x * ‖φ i x‖ ^ 2 := fun i => by
      have c1 : Continuous ζ := by
        simp only [hζ]
        exact Continuous.inv₀ (by fun_prop) fun x => by positivity
      exact c1.mul (((hL.eig.smooth i).continuous.norm).pow 2)
    have hint : ∀ i, IntegrableOn (fun x => ζ x * ‖φ i x‖ ^ 2) (Metric.ball y (1 / 32)) :=
      fun i => ((hcont i).continuousOn.integrableOn_compact (isCompact_closedBall y _)).mono_set
        Metric.ball_subset_closedBall
    have e1 : k ^ d * ∑ i ∈ s, w i * Jn i =
        ∫ x in Metric.ball y (1 / 32), ζ x * ∑ i ∈ s, w i * ‖φ i x‖ ^ 2 := by
      have : ∀ x, ζ x * ∑ i ∈ s, w i * ‖φ i x‖ ^ 2 = ∑ i ∈ s, w i * (ζ x * ‖φ i x‖ ^ 2) :=
        fun x => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [this]
      rw [integral_finsetSum _ fun i _ => (hint i).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      simp only [hJn]
      field_simp
    rw [e1]
    have hb : ∀ x ∈ Metric.ball y (1 / 32), ζ x * ∑ i ∈ s, w i * ‖φ i x‖ ^ 2 ≤
        ζ x * (S * (k ^ d)⁻¹) := fun x hx => by
      have hx' : ‖x - z‖ ≤ 1 / 16 := by
        have a1 : ‖x - y‖ < 1 / 32 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        have a2 := norm_add_le (x - y) (y - z)
        rw [sub_add_sub_cancel] at a2
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (hζ0 x)
      have a3 : ∑ i ∈ s, w i * ‖φ i x‖ ^ 2 ≤ ∑' i, w i * ‖φ i x‖ ^ 2 := by
        refine Summable.sum_le_tsum s (fun i _ => mul_nonneg (hw.nonneg i) (sq_nonneg _)) ?_
        refine (hsum x).congr fun i => ?_
        rw [abs_of_nonneg (hw.nonneg i)]
      rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_left a3 (by positivity)).trans (hS x hx')
    calc ∫ x in Metric.ball y (1 / 32), ζ x * ∑ i ∈ s, w i * ‖φ i x‖ ^ 2
        ≤ ∫ x in Metric.ball y (1 / 32), ζ x * (S * (k ^ d)⁻¹) := by
          refine setIntegral_mono_on ?_ (i1.integrableOn.mul_const _) measurableSet_ball hb
          have : (fun x => ζ x * ∑ i ∈ s, w i * ‖φ i x‖ ^ 2) =
              fun x => ∑ i ∈ s, w i * (ζ x * ‖φ i x‖ ^ 2) := funext fun x => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]
          exact integrable_finsetSum _ fun i _ => (hint i).const_mul _
      _ = (∫ x in Metric.ball y (1 / 32), ζ x) * (S * (k ^ d)⁻¹) := integral_mul_const _ _
      _ ≤ (∫ x, ζ x) * (S * (k ^ d)⁻¹) := by
          exact mul_le_mul_of_nonneg_right (setIntegral_le_integral i1 (.of_forall hζ0))
            (by positivity)
      _ = J * S := by
          rw [i2]
          field_simp
  -- finite sums
  have hfin : ∀ s : Finset ℕ, k ^ d * ∑ i ∈ s, w i * X i ≤ C₁ * J * S + A₀ * C₃ * k ^ 2 :=
    fun s => by
    have b1 := h₃ B K v₀ q 2 ℓ k z u u' e φ hk hk1 hL s
    rw [← hn] at b1
    have b2 : 0 ≤ k ^ n * ∑ i ∈ s, E i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
    calc k ^ d * ∑ i ∈ s, w i * X i
        ≤ k ^ d * ∑ i ∈ s, (C₁ * (w i * Jn i) + A₀ * (k ^ n * E i)) := by
          gcongr with i _
          exact hone i
      _ = C₁ * (k ^ d * ∑ i ∈ s, w i * Jn i) + k ^ d * (A₀ * (k ^ n * ∑ i ∈ s, E i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ C₁ * (J * S) + 1 * (A₀ * (C₃ * k ^ 2)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (havg s) hC₁) ?_
          exact mul_le_mul (pow_le_one₀ hk.le hk1) (mul_le_mul_of_nonneg_left b1 hA0)
            (mul_nonneg hA0 b2) zero_le_one
      _ = _ := by ring
  have hX0 : ∀ i, 0 ≤ w i * X i := fun i => mul_nonneg (hw.nonneg i) (sq_nonneg _)
  have hfin' : ∀ s : Finset ℕ, ∑ i ∈ s, w i * X i ≤
      (C₁ * J * S + A₀ * C₃ * k ^ 2) / k ^ d := fun s => by
    rw [le_div_iff₀' (by positivity)]
    exact hfin s
  refine ⟨summable_of_sum_le hX0 hfin', ?_⟩
  rw [← le_div_iff₀' (by positivity)]
  exact Real.tsum_le_of_sum_le hX0 hfin'

/-! ## Derivatives of densities -/

/-- Leibniz' rule for `|f|²`, with the factors `k^j`. -/
theorem norm_iteratedFDeriv_sq_le {f : Pos d → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℕ) {k : ℝ}
    (hk : 0 < k) (y : Pos d) :
    k ^ p * ‖iteratedFDeriv ℝ p (fun x => ‖f x‖ ^ 2) y‖ ≤ ∑ j ∈ Finset.range (p + 1),
      (p.choose j : ℝ) * ((k ^ j * ‖iteratedFDeriv ℝ j f y‖) ^ 2 +
        (k ^ (p - j) * ‖iteratedFDeriv ℝ (p - j) f y‖) ^ 2) := by
  have e : (fun x => ‖f x‖ ^ 2) = fun x => innerSL ℝ (f x) (f x) := funext fun x => by simp
  have h1 := (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    hf hf y (n := p) (by exact_mod_cast le_top) (norm_innerSL_le ℝ)
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  set b := ‖iteratedFDeriv ℝ j f y‖
  set c := ‖iteratedFDeriv ℝ (p - j) f y‖
  have h2 : k ^ p = k ^ j * k ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [h2, show k ^ j * k ^ (p - j) * ((p.choose j : ℝ) * b * c) =
    (p.choose j : ℝ) * ((k ^ j * b) * (k ^ (p - j) * c)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (k ^ j * b - k ^ (p - j) * c), sq_nonneg (k ^ j * b),
    sq_nonneg (k ^ (p - j) * c)]

/-- **Derivatives of densities.** -/
theorem dens_deriv_le (hd : 1 ≤ d) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ)
    (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ (q : ℕ) (M : ℕ → ℝ),
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ),
      0 < k → k ≤ 1 → LocalAt B K v₀ q ℓ k z u u' e φ → ∀ w, Wt M k e w → ∀ S : ℝ,
      (∀ x, ‖x - z‖ ≤ 1 / 16 → k ^ d * ∑' i, w i * ‖φ i x‖ ^ 2 ≤ S) → ∀ a : ℕ → ℝ,
      (∀ i, |a i| ≤ w i) → ∀ y, ‖y - z‖ ≤ 1 / 32 →
        k ^ d * (k ^ p * ‖iteratedFDeriv ℝ p (rhoT φ a) y‖) ≤ C * S + A * k ^ 2 := by
  choose C hC h using sum_deriv_le hd K v₀ t₀ m χ κ
  refine ⟨∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (C j + C (p - j)),
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (add_nonneg (hC _) (hC _)),
    fun B hF q M => ?_⟩
  choose A hA h using fun p => h p B hF q M
  refine ⟨∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (A j + A (p - j)),
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (add_nonneg (hA _) (hA _)),
    fun ℓ k z u u' e φ hk hk1 hL w hw S hS a ha y hy => ?_⟩
  have hℓ : 0 < ℓ := by linarith [hL.side]
  have hrap := hw.rapid (E := (k ^ q)⁻¹)
    (fun i => hL.eig.neg_le hℓ hL.smooth hL.per hL.up i) ha
  obtain ⟨-, -, -, hs, ht, -⟩ := hL.eig.contDiff_dens hd hℓ hk hL.smooth hL.per hrap
  have h1 := fun p => h p ℓ k z u u' e φ hk hk1 hL w hw S hS y hy
  -- the majorant
  set X : ℕ → ℕ → ℝ := fun j i => w i * (k ^ j * ‖iteratedFDeriv ℝ j (φ i) y‖) ^ 2 with hX
  have hXs : ∀ j, Summable (X j) := fun j => (h1 j).1
  have hXb : ∀ j, k ^ d * ∑' i, X j i ≤ C j * S + A j * k ^ 2 := fun j => (h1 j).2
  have hsum : Summable fun i => ∑ j ∈ Finset.range (p + 1),
      (p.choose j : ℝ) * (X j i + X (p - j) i) :=
    summable_sum fun j _ => ((hXs j).add (hXs (p - j))).mul_left _
  have h2 : ∀ i, k ^ p * (|a i| * ‖iteratedFDeriv ℝ p (fun x => ‖φ i x‖ ^ 2) y‖) ≤
      ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (X j i + X (p - j) i) := fun i => by
    have h3 := norm_iteratedFDeriv_sq_le (hL.eig.smooth i) p hk y
    calc k ^ p * (|a i| * ‖iteratedFDeriv ℝ p (fun x => ‖φ i x‖ ^ 2) y‖)
        = |a i| * (k ^ p * ‖iteratedFDeriv ℝ p (fun x => ‖φ i x‖ ^ 2) y‖) := by ring
      _ ≤ w i * _ := mul_le_mul (ha i) h3 (by positivity) (hw.nonneg i)
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hX]
        ring
  have h4 : ‖iteratedFDeriv ℝ p (rhoT φ a) y‖ ≤
      ∑' i, |a i| * ‖iteratedFDeriv ℝ p (fun x => ‖φ i x‖ ^ 2) y‖ := by
    have e := ht y p
    change iteratedFDeriv ℝ p (rhoT φ a) y = _ at e
    rw [e]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · refine (hs y p).congr fun i => ?_
      rw [norm_smul, Real.norm_eq_abs]
    · exact tsum_congr fun i => by rw [norm_smul, Real.norm_eq_abs]
  calc k ^ d * (k ^ p * ‖iteratedFDeriv ℝ p (rhoT φ a) y‖)
      ≤ k ^ d * (k ^ p * ∑' i, |a i| * ‖iteratedFDeriv ℝ p (fun x => ‖φ i x‖ ^ 2) y‖) := by
        gcongr
    _ = k ^ d * ∑' i, k ^ p * (|a i| * ‖iteratedFDeriv ℝ p (fun x => ‖φ i x‖ ^ 2) y‖) := by
        rw [tsum_mul_left]
    _ ≤ k ^ d * ∑' i, ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (X j i + X (p - j) i) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Summable.tsum_le_tsum h2 ((hs y p).mul_left _) hsum
    _ = ∑ j ∈ Finset.range (p + 1),
          (p.choose j : ℝ) * (k ^ d * ∑' i, X j i + k ^ d * ∑' i, X (p - j) i) := by
        rw [Summable.tsum_finsetSum fun j _ => ((hXs j).add (hXs (p - j))).mul_left _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tsum_mul_left, (hXs j).tsum_add (hXs (p - j))]
        ring
    _ ≤ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) *
          ((C j * S + A j * k ^ 2) + (C (p - j) * S + A (p - j) * k ^ 2)) := by
        gcongr with j _
        · exact hXb j
        · exact hXb (p - j)
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring

end NextOrder.OneTheorem.B8
