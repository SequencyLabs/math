module

public import NextOrder.OneTheorem.Local.WindowWhole
public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Stub.B2
public import NextOrder.OneTheorem.Stub.B3

/-!
# Windows on the torus (package B4)

`unit_window`, (6.5): `k^{d-1} ∑_i lam(e_i/k) |φ_i(x)|² ≤ C ∑_n a_n` at all points `x` with
`‖x - z‖ ≤ 1/16`, for `k ≤ k₀`.  The constant `C` comes before the bounds `B` of the derivatives of
the potential and before the window.

*Proof.*  With `r = min v₀ (1/4)` and `Nk ≤ r`, `lam ≤ c⁻¹ ∑_{-N ≤ n < N} a_n win(·-n)` on `[-N,N)`.
For each of these windows the kernels on the torus and on `ℝ^d` agree near `z` up to `A(B) k`
(`ker_near` with `E = nk ≤ 1/4`), and on `ℝ^d` we have `dens_win_le`.  The energies outside
`[-N,N)k` satisfy `|e_i|+k ≥ r`; there `lam(e_i/k)` is smaller than every power of `k/(1+|e_i|)`,
`|φ_i(x)|` is bounded by a power of `(1+|e_i|)/k` (`deriv_crude`), and the number of eigenvalues is
bounded by `eig_weight`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}
  {q : ℕ} {ℓ k : ℝ} {z : Pos d} {u u' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

namespace B4

/-- On the diagonal the kernel on the torus is the density. -/
theorem tker_diag (k : ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (F : ℝ → ℝ) (x : Pos d) :
    tker k e φ F x x = ((∑' i, F (e i / k) * ‖φ i x‖ ^ 2 : ℝ) : ℂ) := by
  rw [tker, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [mul_assoc, Complex.mul_conj']
  push_cast
  rfl

/-- The difference of the kernels on the diagonal is the difference of the densities. -/
theorem abs_dens_sub_le {F : ℝ → ℝ} {x : Pos d} {δ : ℝ}
    (h : ‖tker k e φ F x x - wker k m u' χ F x x‖ ≤ δ) :
    |∑' i, F (e i / k) * ‖φ i x‖ ^ 2 - dens k m u' χ F x| ≤ δ := by
  refine le_trans ?_ h
  have e1 : (tker k e φ F x x - wker k m u' χ F x x).re =
      ∑' i, F (e i / k) * ‖φ i x‖ ^ 2 - dens k m u' χ F x := by
    rw [tker_diag, Complex.sub_re, Complex.ofReal_re]; rfl
  rw [← e1]
  exact Complex.abs_re_le_norm _

theorem one_add_abs_le_div {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (s : ℝ) :
    1 + |s| ≤ 1 + |s / k| := by
  rw [abs_div, abs_of_pos hk]
  gcongr
  exact le_div_self (abs_nonneg s) hk hk1

/-- `F(e_i/k)` decreases faster than every power of the eigenvalue, if `F` decreases rapidly. -/
theorem rapid_energy {F : ℝ → ℝ} (hF : Rapid F) (hk : 0 < k) (hk1 : k ≤ 1) (e : ℕ → ℝ) (N : ℕ) :
    ∃ C, ∀ i, (1 + |e i|) ^ N * |F (e i / k)| ≤ C := by
  obtain ⟨C, hC⟩ := hF N
  refine ⟨C, fun i => le_trans ?_ (hC (e i / k))⟩
  have := one_add_abs_le_div hk hk1 (e i)
  gcongr

theorem summable_window (hL : LocalAt B K v₀ q ℓ k z u u' e φ) (hd : 1 ≤ d) (hk : 0 < k)
    (hk1 : k ≤ 1) {F : ℝ → ℝ} (hF : Rapid F) (x : Pos d) :
    Summable fun i => F (e i / k) * ‖φ i x‖ ^ 2 := by
  have hℓ : 0 < ℓ := by linarith [hL.side]
  have h := (hL.eig.contDiff_dens hd hℓ hk hL.smooth hL.per (rapid_energy hF hk hk1 e)).2.1 x
  refine Summable.of_norm (h.congr fun i => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]

/-- The number of eigenvalues in local units: at most a power of `1/k`. -/
theorem weight_le (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℕ → ℝ) (K v₀ : ℝ) (q : ℕ)
    (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
    LocalAt B K v₀ q ℓ k z u u' e φ → Summable (fun i => ((1 + |e i|) ^ (d + 1))⁻¹) ∧
      ∑' i, ((1 + |e i|) ^ (d + 1))⁻¹ ≤ C * (k ^ ((2 * q + 1) * d))⁻¹ := by
  obtain ⟨C, hC, H⟩ := eig_weight d hd
  refine ⟨C * 2 ^ d, by positivity, fun B K v₀ q ℓ k z u u' e φ hk hk1 hL => ?_⟩
  have hℓ : 0 < ℓ := by linarith [hL.side]
  have hM : 1 ≤ (k ^ q)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hk.le hk1)
  obtain ⟨h1, h2⟩ := H ℓ k (k ^ q)⁻¹ u e φ hℓ hk hM hL.up hL.smooth hL.per hL.eig
  refine ⟨h1, h2.trans ?_⟩
  have h3 : 1 + ℓ / k ≤ 2 * (k ^ (q + 1))⁻¹ := by
    have h4 : 1 ≤ (k ^ (q + 1))⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hk.le hk1)
    have h5 : ℓ / k ≤ (k ^ (q + 1))⁻¹ := by
      rw [pow_succ, mul_inv, div_eq_mul_inv]
      gcongr
      exact hL.side_le
    linarith
  calc C * (1 + ℓ / k) ^ d * (k ^ q)⁻¹ ^ d ≤ C * (2 * (k ^ (q + 1))⁻¹) ^ d * (k ^ q)⁻¹ ^ d := by
        gcongr
    _ = C * 2 ^ d * ((k ^ (q + 1)) ^ d * (k ^ q) ^ d)⁻¹ := by
        rw [mul_pow, inv_pow, inv_pow, mul_inv]; ring
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 3; ring

/-- **The energies far from the Fermi level.**  For every rapidly decreasing `lam ≥ 0`: the part of
the density with `e_i/k ∉ J`, where `1+|s| ≥ r/k` outside `J`, is at most `E D k`.  Here `E` depends
on `r`, `B`, `q` and `D` is a bound of `(1+|s|)^n lam(s)`. -/
theorem far_le (hF : LFrame B K v₀ t₀ m χ κ) (hd : 1 ≤ d) (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (E : ℝ), 0 ≤ E ∧ ∀ (lam : ℝ → ℝ) (D : ℝ), (∀ s, 0 ≤ lam s) →
      (∀ s, (1 + |s|) ^ n * lam s ≤ D) → ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ)
      (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 → LocalAt B K v₀ q ℓ k z u u' e φ → ∀ J : Set ℝ,
      (∀ s, s ∉ J → r / k ≤ 1 + |s|) → ∀ x, ‖x - z‖ ≤ 1 / 16 →
        Summable (fun i => Jᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2) ∧
        ∑' i, Jᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2 ≤ E * D * k := by
  obtain ⟨N, A, hA, H⟩ := deriv_crude hF q 0
  obtain ⟨C, hC, HC⟩ := weight_le d hd
  set P := 2 * N + (2 * q + 1) * d + 1 with hP
  refine ⟨P + (2 * N + (d + 1)), (r ^ P)⁻¹ * A ^ 2 * C, by positivity,
    fun lam D h0 hD ℓ k z u u' e φ hk hk1 hL J hJ x hx => ?_⟩
  have hD0 : 0 ≤ D := le_trans (by have := h0 0; positivity) (hD 0)
  obtain ⟨hs, hsum⟩ := HC B K v₀ q ℓ k z u u' e φ hk hk1 hL
  set G := D * (k / r) ^ P * (A ^ 2 * (k ^ (2 * N))⁻¹) with hG
  have hG0 : 0 ≤ G := by positivity
  have h1 : ∀ i, Jᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2 ≤ G * ((1 + |e i|) ^ (d + 1))⁻¹ := by
    intro i
    by_cases hi : e i / k ∈ J
    · rw [indicator_of_notMem (by simpa using hi), zero_mul]; positivity
    rw [indicator_of_mem (by simpa using hi)]
    have h2 : ‖φ i x‖ ^ 2 ≤ A ^ 2 * (k ^ (2 * N))⁻¹ * (1 + |e i|) ^ (2 * N) := by
      have h3 := H ℓ k z u u' e φ hk hk1 hL i x hx
      rw [norm_iteratedFDeriv_zero] at h3
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm N 2]
    have h4 : lam (e i / k) ≤ D * (k / r) ^ P * ((1 + |e i|) ^ (2 * N + (d + 1)))⁻¹ := by
      have h5 : (r / k) ^ P * (1 + |e i|) ^ (2 * N + (d + 1)) * lam (e i / k) ≤ D := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (h0 _)) (hD (e i / k))
        rw [pow_add _ P]
        have h6 := hJ _ hi
        have h7 := one_add_abs_le_div hk hk1 (e i)
        gcongr
      rw [show (k / r) ^ P = ((r / k) ^ P)⁻¹ by rw [← inv_pow, inv_div], mul_assoc, ← mul_inv,
        ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
      exact h5
    calc _ ≤ D * (k / r) ^ P * ((1 + |e i|) ^ (2 * N + (d + 1)))⁻¹ *
          (A ^ 2 * (k ^ (2 * N))⁻¹ * (1 + |e i|) ^ (2 * N)) := by gcongr
      _ = G * (((1 + |e i|) ^ (2 * N + (d + 1)))⁻¹ * (1 + |e i|) ^ (2 * N)) := by rw [hG]; ring
      _ = _ := by rw [pow_add _ (2 * N) (d + 1), mul_inv]; field_simp
  have h0' : ∀ i, 0 ≤ Jᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2 := fun i =>
    mul_nonneg (indicator_nonneg (fun s _ => h0 s) _) (by positivity)
  have h2 : Summable fun i => Jᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2 :=
    Summable.of_nonneg_of_le h0' h1 (hs.mul_left G)
  refine ⟨h2, (h2.tsum_le_tsum h1 (hs.mul_left G)).trans ?_⟩
  rw [tsum_mul_left]
  calc _ ≤ G * (C * (k ^ ((2 * q + 1) * d))⁻¹) := by gcongr
    _ = _ := by
      rw [hG, div_pow, hP, pow_add k _ 1, pow_add k (2 * N), pow_one]
      field_simp

/-- **One window on the torus**: `k^{d-1} ∑_i win(e_i/k - n)|φ_i(x)|² ≤ C`, `C` before `B`. -/
theorem torus_win_le (hd : 1 ≤ d) (K : ℝ) {v₀ : ℝ} (hv : 0 < v₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {B : ℕ → ℝ} {t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ},
    LFrame B K v₀ t₀ m χ κ → ∀ q : ℕ, ∃ k₀ : ℝ, 0 < k₀ ∧ k₀ ≤ 1 ∧ ∀ (ℓ k : ℝ) (z : Pos d)
      (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ k₀ →
      LocalAt B K v₀ q ℓ k z u u' e φ → ∀ n : ℤ,
      |(n : ℝ) * k| ≤ min v₀ (1 / 4) → |((n : ℝ) + 1) * k| ≤ min v₀ (1 / 4) →
      ∀ x, ‖x - z‖ ≤ 1 / 16 → k ^ (d - 1) * ∑' i, win κ (e i / k - n) * ‖φ i x‖ ^ 2 ≤ C := by
  obtain ⟨C, hC, HC⟩ := dens_win_le hd K hv
  have hcpi := Op.Cell.cPi_pos d
  refine ⟨cPi d * (C + 1) + 1, by positivity, fun {B t₀ m χ κ} hF q => ?_⟩
  obtain ⟨A, hA, HA⟩ := HC hF.frame
  have hk := hF.frame.hk
  obtain ⟨A₁, hA₁, H₁⟩ := ker_near hF hd (band_win hk).1 (rapid_win hk) (band_win hk).2 q 1
  refine ⟨min 1 (min (1 / (A + 1)) (1 / (A₁ + 1))), by positivity, min_le_left _ _,
    fun ℓ k z u u' e φ hk0 hle hL n hn hn1 x hx => ?_⟩
  have hk1 : k ≤ 1 := hle.trans (min_le_left _ _)
  have hAk : A * k ≤ 1 := by
    have := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hAk1 : A₁ * k ≤ 1 := by
    have := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hr : min v₀ (1 / 4) ≤ min v₀ 1 := min_le_min_left _ (by norm_num)
  have h1 := H₁ (n * k) ((le_abs_self _).trans (hn.trans (min_le_right _ _))) ℓ k z u u' e φ hk0 hk1
    hL x x hx hx
  rw [mul_div_cancel_right₀ _ hk0.ne', pow_one] at h1
  have h2 := (abs_le.1 (abs_dens_sub_le h1)).2
  have h3 := pow_mul_le hd hk0 (HA u' k hk0 hk1 hL.pot hL.low hL.high n (hn.trans hr)
    (hn1.trans hr) x) hAk
  have h4 : k ^ (d - 1) ≤ 1 := pow_le_one₀ hk0.le hk1
  calc _ ≤ k ^ (d - 1) * (dens k m u' χ (fun s => win κ (s - n)) x + A₁ * k) := by
        gcongr; linarith
    _ = k ^ (d - 1) * dens k m u' χ (fun s => win κ (s - n)) x + k ^ (d - 1) * (A₁ * k) := by ring
    _ ≤ cPi d * (C + 1) + 1 * 1 := by gcongr
    _ = _ := by ring

end B4

open B4

/-- **Windows, (6.5)**, for every rapidly decreasing `lam ≥ 0`, at all points near `z`. -/
theorem unit_window (hd : 1 ≤ d) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ (q : ℕ) (lam : ℝ → ℝ) (a : ℤ → ℝ),
    IsWindow lam a → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ)
      (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ k₀ → LocalAt B K v₀ q ℓ k z u u' e φ →
        ∀ x, ‖x - z‖ ≤ 1 / 16 →
          k ^ (d - 1) * ∑' i, lam (e i / k) * ‖φ i x‖ ^ 2 ≤ C * ∑' n, a n := by
  by_cases hex : ∃ B, LFrame B K v₀ t₀ m χ κ
  swap
  · exact ⟨0, le_rfl, fun B hB => absurd ⟨B, hB⟩ hex⟩
  obtain ⟨B₀, hF₀⟩ := hex
  have hv := hF₀.frame.hv
  have hks := hF₀.frame.hk
  obtain ⟨c, hc0, hc⟩ := hF₀.kap_pos
  obtain ⟨C, hC, HC⟩ := torus_win_le hd K hv
  refine ⟨c⁻¹ * C + 1, by positivity, fun B hF q lam a hla => ?_⟩
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := HC hF q
  have hr0 : 0 < min v₀ (1 / 4) := lt_min hv (by norm_num)
  obtain ⟨p, E, hE, HE⟩ := far_le hF hd q hr0
  obtain ⟨D, k₂, hD, hk₂, HD, Habs⟩ := IsWindow.exists_absorb hla p hE
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun ℓ k z u u' e φ hk hle hL x hx => ?_⟩
  have hk1 : k ≤ 1 := (hle.trans (min_le_left _ _)).trans hk₁'
  obtain ⟨N, hN, hout⟩ := exists_num hr0.le hk
  obtain ⟨hs2, h2⟩ := HE lam D hla.nonneg HD ℓ k z u u' e φ hk hk1 hL (Ico (-N : ℝ) N) hout x hx
  have hsw : ∀ n : ℤ, Summable fun i => win κ (e i / k - n) * ‖φ i x‖ ^ 2 := fun n =>
    summable_window hL hd hk hk1 (F := fun s => win κ (s - n)) (rapid_shift (rapid_win hks) n) x
  set S := Finset.Ico (-N : ℤ) N with hS
  have hs1 : Summable fun i => ∑ n ∈ S, c⁻¹ * a n * (win κ (e i / k - n) * ‖φ i x‖ ^ 2) :=
    summable_sum fun n _ => (hsw n).mul_left _
  have h1 : ∀ i, lam (e i / k) * ‖φ i x‖ ^ 2 ≤
      ∑ n ∈ S, c⁻¹ * a n * (win κ (e i / k - n) * ‖φ i x‖ ^ 2) +
        (Ico (-N : ℝ) N)ᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2 := by
    intro i
    have e1 : ∑ n ∈ S, c⁻¹ * a n * (win κ (e i / k - n) * ‖φ i x‖ ^ 2) =
        (c⁻¹ * ∑ n ∈ S, a n * win κ (e i / k - n)) * ‖φ i x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases hi : e i / k ∈ Ico (-N : ℝ) N
    · rw [indicator_of_notMem (by simpa using hi), add_zero]
      exact IsWindow.le_sum hla hks hF.kap_nonneg hc0 hc N hi
    · rw [indicator_of_mem (by exact hi)]
      have : 0 ≤ ∑ n ∈ S, a n * win κ (e i / k - n) := Finset.sum_nonneg fun n _ =>
        mul_nonneg (IsWindow.a_nonneg hla n) (win_nonneg hks hF.kap_nonneg _)
      have : 0 ≤ c⁻¹ * ∑ n ∈ S, a n * win κ (e i / k - n) := by positivity
      linarith
  have h3 := (summable_window hL hd hk hk1 hla.rapid x).tsum_le_tsum h1 (hs1.add hs2)
  rw [hs1.tsum_add hs2, Summable.tsum_finsetSum fun n _ => (hsw n).mul_left _] at h3
  simp only [tsum_mul_left] at h3
  have h4 := sum_win_le (IsWindow.a_nonneg hla) hla.summable hc0 hC S
    (w := fun n => k ^ (d - 1) * ∑' i, win κ (e i / k - n) * ‖φ i x‖ ^ 2) fun n hn => by
      obtain ⟨b1, b2⟩ := num_bounds hk hN hn
      exact H₁ ℓ k z u u' e φ hk (hle.trans (min_le_left _ _)) hL n b1 b2 x hx
  have h5 : k ^ (d - 1) ≤ 1 := pow_le_one₀ hk.le hk1
  have h6 := Habs k hk (hle.trans (min_le_right _ _))
  have h7 : 0 ≤ ∑' i, (Ico (-N : ℝ) N)ᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2 :=
    tsum_nonneg fun i => mul_nonneg (indicator_nonneg (fun s _ => hla.nonneg s) _) (by positivity)
  calc _ ≤ k ^ (d - 1) * (∑ n ∈ S, c⁻¹ * a n * ∑' i, win κ (e i / k - n) * ‖φ i x‖ ^ 2 +
        ∑' i, (Ico (-N : ℝ) N)ᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2) := by gcongr
    _ = c⁻¹ * ∑ n ∈ S, a n * (k ^ (d - 1) * ∑' i, win κ (e i / k - n) * ‖φ i x‖ ^ 2) +
        k ^ (d - 1) * ∑' i, (Ico (-N : ℝ) N)ᶜ.indicator lam (e i / k) * ‖φ i x‖ ^ 2 := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ c⁻¹ * C * ∑' n, a n + 1 * (E * D * k) := by gcongr
    _ ≤ _ := by linarith

end NextOrder.OneTheorem.Upper
