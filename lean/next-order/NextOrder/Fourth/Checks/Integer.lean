module

public import NextOrder.Fourth.Checks.Order

/-!
# Convexity of `s ↦ T(sρ)` and integer particle numbers

In the statements `h ↓ 0`, that is `N = h^{-d} → ∞`, through all real numbers.  For densities on the
whole space a positive limit superior along the real numbers implies one along the numbers `N` for
which the number of particles `N ∫ρ` is an integer.  The reason is that `s ↦ T(sρ)` is convex.  So
between two neighbouring values of `N` the error is at most the larger one of the two errors, up to
a constant (`rest_le_max`), while the error in question grows with `N`, if `κ < d + 2`.

* `kineticInf_convex`, `energyT_convex`: convexity;
* `chord_le`: the chord of a power;
* `pos_limsup_nat`: the result for integers `N`;
* `integersSuffice`: the result for `N ∈ ℕ/M`, `M > 0`;
* `rest_const_mul`, `pos_limsupOrder_mult`: a factor in the density changes only the scale of `h`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

namespace NextOrder.Fourth.Checks

open Kinetic (Pos IsH1Density kineticInf kinetic Admissible OneBody dirichlet)

variable {d q : ℕ} {ρ : Pos d → ℝ}

theorem enorm_sqrt_sq {c : ℝ} (hc : 0 ≤ c) : ‖((√c : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal c := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc]

/-- **Convexity along a line**: `T(cuρ + dvρ) ≤ c T(uρ) + d T(vρ)` for `c + d = 1`. -/
theorem kineticInf_convex (hρ : IsH1Density ρ) {u v c e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc' : 0 < c) (he' : 0 < e) (h1 : c + e = 1) :
    kineticInf q (mult (c * u + e * v) ρ) ≤ ENNReal.ofReal c * kineticInf q (mult u ρ) +
      ENNReal.ofReal e * kineticInf q (mult v ρ) := by
  have hc := hc'.le
  have he := he'.le
  have hU : IsH1Density (mult u ρ) := hρ.const_mul hu
  have hV : IsH1Density (mult v ρ) := hρ.const_mul hv
  have hm : IsH1Density (mult (c * u + e * v) ρ) := hρ.const_mul (by positivity)
  have key : ∀ γ₁ γ₂ : OneBody d q →L[ℂ] OneBody d q, Admissible γ₁ (mult u ρ) →
      Admissible γ₂ (mult v ρ) → kineticInf q (mult (c * u + e * v) ρ) ≤
        ENNReal.ofReal c * kinetic γ₁ + ENNReal.ofReal e * kinetic γ₂ := by
    intro γ₁ γ₂ h₁ h₂
    obtain ⟨w₁, ψ₁, c₁, b₁, r₁, k₁⟩ := h₁.exists_bessel hU
    obtain ⟨w₂, ψ₂, c₂, b₂, r₂, k₂⟩ := h₂.exists_bessel hV
    have := c₁.to_subtype
    have := c₂.to_subtype
    let ψ : w₁ ⊕ w₂ → OneBody d q :=
      Sum.elim (fun n => ((√c : ℝ) : ℂ) • ψ₁ n) fun n => ((√e : ℝ) : ℂ) • ψ₂ n
    have hs (f : w₁ ⊕ w₂ → ℝ≥0∞) : ∑' n, f n = ∑' n, f (.inl n) + ∑' n, f (.inr n) :=
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable
    have hB (f : OneBody d q) : ∑' n, ‖⟪ψ n, f⟫_ℂ‖ₑ ^ 2 ≤ ‖f‖ₑ ^ 2 := by
      rw [hs]
      simp only [ψ, Sum.elim_inl, Sum.elim_inr, inner_smul_left, eNorm_mul, mul_pow,
        RCLike.eNorm_conj, enorm_sqrt_sq hc, enorm_sqrt_sq he, ENNReal.tsum_mul_left]
      refine (add_le_add (mul_le_mul_right (b₁ f) _) (mul_le_mul_right (b₂ f) _)).trans_eq ?_
      rw [← add_mul, ← ENNReal.ofReal_add hc he, h1, ENNReal.ofReal_one, one_mul]
    have hR : ∀ᵐ x, ∑' n, ‖ψ n x‖ₑ ^ 2 = ENNReal.ofReal (mult (c * u + e * v) ρ x) := by
      have a₁ : ∀ᵐ x, ∀ n, ψ (.inl n) x = ((√c : ℝ) : ℂ) • ψ₁ n x :=
        ae_all_iff.2 fun n => Lp.coeFn_smul _ _
      have a₂ : ∀ᵐ x, ∀ n, ψ (.inr n) x = ((√e : ℝ) : ℂ) • ψ₂ n x :=
        ae_all_iff.2 fun n => Lp.coeFn_smul _ _
      filter_upwards [a₁, a₂, r₁, r₂, hρ.nonneg] with x h₃ h₄ h₅ h₆ h₇
      rw [hs]
      simp only [h₃, h₄, eNorm_smul, mul_pow, enorm_sqrt_sq hc, enorm_sqrt_sq he,
        ENNReal.tsum_mul_left, h₅, h₆]
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add]
      · congr 1; simp only [mult]; ring
      · simp only [mult]; positivity
      · simp only [mult]; positivity
    obtain ⟨γ, hγ, hk⟩ := Kinetic.exists_admissible_of_bessel hB hm hR
    refine (Kinetic.kineticInf_le hγ).trans_eq ?_
    rw [hk, hs, k₁, k₂, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    simp only [ψ, Sum.elim_inl, Sum.elim_inr, Kinetic.dirichlet_smul_coe, enorm_sqrt_sq hc,
      enorm_sqrt_sq he]
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc'
  have he0 : ENNReal.ofReal e ≠ 0 := by simpa using he'
  have e₁ : kineticInf q (mult u ρ) = ⨅ (γ : OneBody d q →L[ℂ] OneBody d q)
      (_ : Admissible γ (mult u ρ)), kinetic γ := rfl
  have e₂ : kineticInf q (mult v ρ) = ⨅ (γ : OneBody d q →L[ℂ] OneBody d q)
      (_ : Admissible γ (mult v ρ)), kinetic γ := rfl
  rw [e₁, e₂]
  simp_rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne he0 ENNReal.ofReal_ne_top, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf₂ fun γ₁ h₁ => le_iInf₂ fun γ₂ h₂ => key γ₁ γ₂ h₁ h₂

/-- Convexity of `s ↦ T(sρ)`, real values. -/
theorem energyT_convex (hd : 1 ≤ d) (hρ : IsH1Density ρ) {u v c e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : 0 ≤ c) (he : 0 ≤ e) (h1 : c + e = 1) :
    energyT .whole (mult (c * u + e * v) ρ) ≤
      c * energyT .whole (mult u ρ) + e * energyT .whole (mult v ρ) := by
  rcases hc.eq_or_lt with rfl | hc'
  · obtain rfl : e = 1 := by linarith
    simp
  rcases he.eq_or_lt with rfl | he'
  · obtain rfl : c = 1 := by linarith
    simp
  have hU : IsH1Density (mult u ρ) := hρ.const_mul hu
  have hV : IsH1Density (mult v ρ) := hρ.const_mul hv
  have f1 := Kinetic.kineticInf_ne_top (q := 1) hd le_rfl hU
  have f2 := Kinetic.kineticInf_ne_top (q := 1) hd le_rfl hV
  have h2 := ENNReal.toReal_mono (by finiteness) (kineticInf_convex (q := 1) hρ hu hv hc' he' h1)
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal he] at h2

/-! ### The chord of a power -/

/-- The tangent of `s^q` lies below the function. -/
theorem tangent_le_rpow {a b q : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    a ^ q + q * a ^ (q - 1) * (b - a) ≤ b ^ q := by
  have h := one_add_mul_self_le_rpow_one_add (s := b / a - 1)
    (by linarith [div_nonneg hb ha.le]) hq
  have h1 : 1 + (b / a - 1) = b / a := by ring
  rw [h1, Real.div_rpow hb ha.le, le_div_iff₀ (Real.rpow_pos_of_pos ha _)] at h
  refine le_trans (le_of_eq ?_) h
  rw [Real.rpow_sub_one ha.ne']
  field_simp

/-- The chord of `s^q`, `1 ≤ q ≤ 2`, over `[n,n+1]` is at most `q` above the function. -/
theorem chord_le {n t q : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : 1 ≤ q) (hq2 : q ≤ 2) :
    (1 - t) * n ^ q + t * (n + 1) ^ q ≤ (n + t) ^ q + q := by
  have h1 := tangent_le_rpow (a := n) (b := n + t) hn (by linarith) hq
  have h2 := tangent_le_rpow (a := n + 1) (b := n) (by linarith) hn.le hq
  have h3 := Real.rpow_add_le_add_rpow hn.le zero_le_one (p := q - 1) (by linarith) (by linarith)
  rw [Real.one_rpow] at h3
  have h4 : t * q * (n + 1) ^ (q - 1) ≤ t * q * (n ^ (q - 1) + 1) := by gcongr
  have h5 : t * ((n + 1) ^ q) ≤ t * (n ^ q + q * (n + 1) ^ (q - 1)) := by gcongr; linarith
  have h6 : t * q ≤ 1 * q := by gcongr
  nlinarith

/-! ### From real to integer `N` -/

/-- `N^{1+2/d} · rest` at `h = N^{-1/d}` is `T(Nρ) - N^{1+2/d} B - N β_d P`. -/
theorem rest_mult (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) :
    N ^ (1 + 2 / d : ℝ) * rest .whole ρ (N ^ (-(1 / d) : ℝ)) =
      energyT .whole (mult N ρ) - N ^ (1 + 2 / d : ℝ) * energyB .whole ρ -
        N * (expectedCoeff d * energyP .whole ρ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have e1 : (N ^ (-(1 / d) : ℝ)) ^ d = N⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_neg_one]
    congr 1; field_simp
  have e2 : N ^ (1 + 2 / d : ℝ) * (N ^ (-(1 / d) : ℝ)) ^ (d + 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    rw [show (1 + 2 / d + -(1 / d) * ((d + 2 : ℕ) : ℝ) : ℝ) = 0 by push_cast; field_simp; ring,
      Real.rpow_zero]
  have e3 : N ^ (1 + 2 / d : ℝ) * (N ^ (-(1 / d) : ℝ)) ^ 2 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    rw [show (1 + 2 / d + -(1 / d) * ((2 : ℕ) : ℝ) : ℝ) = 1 by push_cast; ring, Real.rpow_one]
  rw [rest, semiT, e1, inv_inv]
  linear_combination (energyT .whole (mult N ρ)) * e2 -
    (expectedCoeff d * energyP .whole ρ) * e3

/-- Between two integers the error is at most the larger one of the two errors, up to a constant. -/
theorem rest_le_max (hd : 2 ≤ d) (hρ : InClass .whole ρ) {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (n + t) ^ (1 + 2 / d : ℝ) * rest .whole ρ ((n + t) ^ (-(1 / d) : ℝ)) ≤
      max (n ^ (1 + 2 / d : ℝ) * rest .whole ρ (n ^ (-(1 / d) : ℝ)))
        ((n + 1) ^ (1 + 2 / d : ℝ) * rest .whole ρ ((n + 1) ^ (-(1 / d) : ℝ))) +
        (1 + 2 / d) * energyB .whole ρ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq2 : (2 / d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd2
  have hq0 : (0 : ℝ) ≤ 2 / d := by positivity
  have hB : 0 ≤ energyB .whole ρ := ENNReal.toReal_nonneg
  have h1 := energyT_convex (by omega) hρ.isH1Density hn.le (by linarith : 0 ≤ n + 1)
    (by linarith : 0 ≤ 1 - t) ht (by ring)
  rw [show (1 - t) * n + t * (n + 1) = n + t by ring] at h1
  have h2 := mul_le_mul_of_nonneg_right
    (chord_le (q := 1 + 2 / d) hn ht ht1 (by linarith) (by linarith)) hB
  have r1 := rest_mult (ρ := ρ) hd hn
  have r2 := rest_mult (ρ := ρ) hd (by linarith : 0 < n + 1)
  rw [rest_mult hd (by linarith : 0 < n + t)]
  rw [r1, r2]
  set X := energyT .whole (mult n ρ) - n ^ (1 + 2 / d : ℝ) * energyB .whole ρ -
    n * (expectedCoeff d * energyP .whole ρ)
  set Y := energyT .whole (mult (n + 1) ρ) - (n + 1) ^ (1 + 2 / d : ℝ) * energyB .whole ρ -
    (n + 1) * (expectedCoeff d * energyP .whole ρ)
  have h3 : (1 - t) * X + t * Y ≤ max X Y := by
    have a1 : (1 - t) * X ≤ (1 - t) * max X Y :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have a2 : t * Y ≤ t * max X Y := mul_le_mul_of_nonneg_left (le_max_right _ _) ht
    linarith
  simp only [X, Y] at h3 ⊢
  linarith

/-- **Integer particle numbers** (whole space, `κ < d + 2`): if the limsup over all `h` is positive,
then so is the one over `h = n^{-1/d}`, `n ∈ ℕ`. -/
theorem pos_limsup_nat (hd : 2 ≤ d) (hρ : InClass .whole ρ) {κ : ℝ} (hκ : κ < d + 2)
    (h : 0 < limsupOrder .whole ρ κ) :
    0 < limsup (fun n : ℕ => ((rest .whole ρ ((n : ℝ) ^ (-(1 / d) : ℝ)) /
      ((n : ℝ) ^ (-(1 / d) : ℝ)) ^ κ : ℝ) : EReal)) atTop := by
  have hd0 : (0 : ℝ) < d := by positivity
  set p : ℝ := 1 + 2 / d - κ / d with hp
  have hp0 : 0 < p := by
    have : p = (d + 2 - κ) / d := by rw [hp]; field_simp
    rw [this]; exact div_pos (by linarith) hd0
  -- the quotient in terms of `N`
  have hq (N : ℝ) (hN : 0 < N) : N ^ (1 + 2 / d : ℝ) * rest .whole ρ (N ^ (-(1 / d) : ℝ)) =
      N ^ p * (rest .whole ρ (N ^ (-(1 / d) : ℝ)) / (N ^ (-(1 / d) : ℝ)) ^ κ) := by
    have e : (N ^ (-(1 / d) : ℝ)) ^ κ = N ^ (-(κ / d) : ℝ) := by
      rw [← Real.rpow_mul hN.le]; congr 1; ring
    rw [e, hp, show 1 + 2 / d - κ / d = 1 + 2 / d + -(κ / d) by ring,
      Real.rpow_add hN (1 + 2 / d) (-(κ / d))]
    rw [mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hN (-(κ / d))).ne']
  obtain ⟨ε, hε, h1⟩ := pos_limsup_iff.1 h
  have h2 : ∃ᶠ N : ℝ in atTop, ε ≤ rest .whole ρ (N ^ (-(1 / d) : ℝ)) /
      (N ^ (-(1 / d) : ℝ)) ^ κ := by
    refine (tendsto_inv_pow (by omega : 1 ≤ d)).frequently
      (p := fun N : ℝ => ε ≤ rest .whole ρ (N ^ (-(1 / d) : ℝ)) / (N ^ (-(1 / d) : ℝ)) ^ κ)
      ((h1.and_eventually self_mem_nhdsWithin).mono ?_)
    rintro h ⟨h3, hh : 0 < h⟩
    rwa [inv_pow_rpow (by omega) hh]
  set K : ℝ := (1 + 2 / d) * energyB .whole ρ with hK
  have h3 : ∀ᶠ N : ℝ in atTop, K ≤ ε / 2 * N ^ p :=
    ((tendsto_rpow_atTop hp0).const_mul_atTop (by positivity)).eventually_ge_atTop K
  refine pos_limsup_iff.2 ⟨ε / 2 * 2 ^ (-p), by positivity, frequently_atTop.2 fun m => ?_⟩
  obtain ⟨N, hN, h4, h5⟩ := (h2.and_eventually (h3.and (eventually_ge_atTop ((m : ℝ) + 1)))).exists
  have hN1 : 1 ≤ N := le_trans (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) h5
  set n := ⌊N⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hN1)
  have hmn : m ≤ n := Nat.le_floor (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h6 : (n : ℝ) ≤ N := Nat.floor_le (by linarith)
  have h7 : N ≤ n + 1 := (Nat.lt_floor_add_one N).le
  have h8 := rest_le_max hd hρ hn0 (t := N - n) (by linarith) (by linarith)
  rw [add_sub_cancel, hq N (by linarith)] at h8
  have h9 : N ^ p * ε ≤ N ^ p * (rest .whole ρ (N ^ (-(1 / d) : ℝ)) / (N ^ (-(1 / d) : ℝ)) ^ κ) :=
    mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg (by linarith) _)
  have h10 : ε / 2 * N ^ p ≤ max (n ^ (1 + 2 / d : ℝ) * rest .whole ρ (n ^ (-(1 / d) : ℝ)))
      ((n + 1) ^ (1 + 2 / d : ℝ) * rest .whole ρ (((n : ℝ) + 1) ^ (-(1 / d) : ℝ))) := by
    linarith
  -- the same for one integer
  have fin (k : ℕ) (hk : m ≤ k) (hk0 : (0 : ℝ) < k) (hk1 : (k : ℝ) ≤ 2 * N)
      (hk2 : ε / 2 * N ^ p ≤ k ^ (1 + 2 / d : ℝ) * rest .whole ρ ((k : ℝ) ^ (-(1 / d) : ℝ))) :
      ∃ b ≥ m, ε / 2 * 2 ^ (-p) ≤ rest .whole ρ ((b : ℝ) ^ (-(1 / d) : ℝ)) /
        ((b : ℝ) ^ (-(1 / d) : ℝ)) ^ κ := by
    refine ⟨k, hk, ?_⟩
    rw [hq k hk0] at hk2
    have a1 : (k : ℝ) ^ p ≤ 2 ^ p * N ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow hk0.le hk1 hp0.le
    have a2 : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk0 _
    have a3 : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos _
    refine le_of_mul_le_mul_left (le_trans ?_ hk2) a2
    calc (k : ℝ) ^ p * (ε / 2 * 2 ^ (-p)) ≤ 2 ^ p * N ^ p * (ε / 2 * 2 ^ (-p)) := by gcongr
      _ = ε / 2 * N ^ p := by rw [Real.rpow_neg two_pos.le]; field_simp
  rcases le_max_iff.1 h10 with h11 | h11
  · exact fin n hmn hn0 (by linarith) h11
  · refine fin (n + 1) (by omega) (by positivity) (by push_cast; linarith) ?_
    push_cast
    exact h11

/-! ### Multiples of a density -/

/-- A factor `c` in the density changes only the scale of `h`. -/
theorem rest_const_mul {g : Geom} (hd : 1 ≤ d) (hρ : InClass g ρ) {c h : ℝ} (hc : 0 < c) :
    rest g (mult c ρ) h = c ^ (1 + 2 / d : ℝ) * rest g ρ (c ^ (-(1 / d) : ℝ) * h) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set k : ℝ := c ^ (-(1 / d) : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hc _
  have e1 : k ^ d = c⁻¹ := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg_one]
    congr 1; field_simp
  have e2 : c ^ (1 + 2 / d : ℝ) * k ^ (d + 2) = 1 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
    rw [show (1 + 2 / d + -(1 / d) * ((d + 2 : ℕ) : ℝ) : ℝ) = 0 by push_cast; field_simp; ring,
      Real.rpow_zero]
  have e3 : c ^ (1 + 2 / d : ℝ) * k ^ 2 = c := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
    rw [show (1 + 2 / d + -(1 / d) * ((2 : ℕ) : ℝ) : ℝ) = 1 by push_cast; ring, Real.rpow_one]
  have e4 : mult ((k * h) ^ d)⁻¹ ρ = mult (h ^ d)⁻¹ (mult c ρ) := by
    funext x
    simp only [mult, mul_pow, e1, mul_inv, inv_inv]
    ring
  rw [rest, rest, semiT, semiT, e4, energyB_mult hρ hc, (Loc.energies_mult g ρ hc).2]
  linear_combination (-(h ^ (d + 2) * energyT g (mult (h ^ d)⁻¹ (mult c ρ)))) * e2 +
    (h ^ 2 * expectedCoeff d * energyP g ρ) * e3

/-- The sign of the limit superior does not depend on a factor in the density. -/
theorem pos_limsupOrder_mult {g : Geom} (hd : 1 ≤ d) (hρ : InClass g ρ) {c κ : ℝ} (hc : 0 < c)
    (h : 0 < limsupOrder g ρ κ) : 0 < limsupOrder g (mult c ρ) κ := by
  obtain ⟨ε, hε, h1⟩ := pos_limsup_iff.1 h
  set k : ℝ := c ^ (-(1 / d) : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hc _
  have hc1 : 0 < c ^ (1 + 2 / d : ℝ) := Real.rpow_pos_of_pos hc _
  have ht : Tendsto (fun h : ℝ => k⁻¹ * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_const_mul k⁻¹).tendsto (0 : ℝ)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact mul_pos (inv_pos.2 hk0) hh
  refine pos_limsup_iff.2 ⟨c ^ (1 + 2 / d : ℝ) * k ^ κ * ε,
    mul_pos (mul_pos hc1 (Real.rpow_pos_of_pos hk0 _)) hε, ?_⟩
  refine ht.frequently (p := fun h : ℝ => c ^ (1 + 2 / d : ℝ) * k ^ κ * ε ≤
    rest g (mult c ρ) h / h ^ κ) ((h1.and_eventually self_mem_nhdsWithin).mono ?_)
  rintro h ⟨h2, hh : 0 < h⟩
  rw [rest_const_mul hd hρ hc, ← hk, mul_inv_cancel_left₀ hk0.ne',
    Real.mul_rpow (by positivity) hh.le, Real.inv_rpow hk0.le]
  have h3 := Real.rpow_pos_of_pos hk0 κ
  have h4 := Real.rpow_pos_of_pos hh κ
  calc _ ≤ c ^ (1 + 2 / d : ℝ) * k ^ κ * (rest g ρ h / h ^ κ) := by gcongr
    _ = _ := by field_simp

/-! ### Integer particle numbers with any mass -/

/-- **Integer particle numbers suffice** (whole space). -/
theorem integersSuffice : IntegersSuffice := fun d hd ρ hρ κ M hκ hM h => by
  have hd0 : (0 : ℝ) < d := by positivity
  have hc : 0 < M⁻¹ := inv_pos.2 hM
  have h1 := pos_limsup_nat hd (hρ.mult hc) hκ (pos_limsupOrder_mult (by omega) hρ hc h)
  obtain ⟨ε, hε, h2⟩ := pos_limsup_iff.1 h1
  set k : ℝ := M⁻¹ ^ (-(1 / d) : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hc _
  set C : ℝ := M⁻¹ ^ (1 + 2 / d : ℝ) * k ^ κ with hC
  have hC0 : 0 < C := mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hk0 _)
  refine pos_limsup_iff.2 ⟨ε / C, by positivity,
    (h2.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro n ⟨h3, hn⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ((n / M : ℝ)) ^ (-(1 / d) : ℝ) = k * (n : ℝ) ^ (-(1 / d) : ℝ) := by
    rw [hk, ← Real.mul_rpow hc.le hn0.le]; congr 1; ring
  have h4 := Real.rpow_pos_of_pos hn0 (-(1 / d) : ℝ)
  rw [rest_const_mul (by omega) hρ hc] at h3
  rw [e, div_le_iff₀ hC0, Real.mul_rpow hk0.le h4.le, hC]
  refine h3.trans_eq ?_
  have h5 := Real.rpow_pos_of_pos hk0 κ
  have h6 := Real.rpow_pos_of_pos h4 κ
  rw [← hk]
  field_simp

end NextOrder.Fourth.Checks
