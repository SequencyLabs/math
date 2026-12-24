module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Stub.B4
public import NextOrder.OneTheorem.Local.Frames
public import NextOrder.OneTheorem.Local.FixedScale
public import NextOrder.Short.ShortInput

/-!
# Windows and the smoothed ground state on `B_R` (package B7)

* `B7.exists_setting`: one frame for all test spaces, and the setting `LocalAt` at all points of
  `B_{R+1}` for small `h`;
* `n10w : N10w` (Lemma 5.4): `unit_window` at `x = z`, `k = h`;
* `n10g : N10g` (the formula before (8.4)): `unit_step` at `x = z`, `k = h`, and Taylor's formula
  `L₀(W+hV)^{d/2} = f + h n₀V + O(h²)`.

**The order of the constants**: `R`, the frame, the constant of `unit_window`; then the test space
`ψ`, `A₁` and the window; then `h`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ContDiff SchwartzMap

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- **One frame for all test spaces.** The frame (`K`, `v₀`, `t₀`, `m`, `χ`, `κ`) and the comparison
potential `W` depend on `ρ` and `R` (and on an upper bound `T` for the time) only; the bounds `B'`
and the number `q` depend on the test space, `A₁` and the constants of the torus. -/
theorem B7.exists_setting (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) {R : ℝ} (hR : 0 < R) {T : ℝ}
    (hT : 0 < T) : ∃ (W : Pos d → ℝ) (v₀ V₁ K t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ)
      (B : ℕ → ℝ), 0 < v₀ ∧ t₀ ≤ T ∧ V₁ + 3 ≤ K ^ 2 ∧ (∀ x, 3 * v₀ ≤ W x ∧ W x ≤ V₁) ∧
      (∀ x, ‖x‖ ≤ R + 3 → W x = potential ρ x) ∧ HasCompactSupport χ ∧ LFrame B K v₀ t₀ m χ κ ∧
      ∀ (ε r₀ δ : ℝ) (A : ℕ → ℝ) (n : ℕ) (ψ : Fin n → Pos d → ℝ), Test R ψ → ∀ A₁ : ℝ,
      ∃ (B' : ℕ → ℝ) (q : ℕ), LFrame B' K v₀ t₀ m χ κ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ, Mix h ℓ f ψ A₁ c V' e φ θ →
          ∀ z, ‖z‖ ≤ R + 1 →
            LocalAt B' K v₀ q ℓ h z (pot d f h V') (fun x => W x + h * ∑ i, c i * ψ i x) e φ := by
  obtain ⟨W, v₀, V₁, B₁, hv, hW, hW1, hW2⟩ := exists_extension (by omega) hρ R
  have hV : 0 ≤ V₁ := by linarith [(hW1 0).1, (hW1 0).2]
  obtain ⟨C₀, K, χ, B₀, hK, -, hG, hχ, H⟩ := exists_lframe d V₁ (B₁ 1 + 1) hv hV
  obtain ⟨t₀, κ, ht, hF⟩ := H T hT
  have h1 : ∀ n, B₀ n ≤ max (B₀ n) (if n = 1 then B₀ 1 else B₁ n) := fun n => le_max_left _ _
  have h2 : max (B₀ 1) (if 1 = 1 then B₀ 1 else B₁ 1) = B₀ 1 := by simp
  refine ⟨W, v₀, V₁, K, t₀, C₀.m, χ, κ, fun n => max (B₀ n) (if n = 1 then B₀ 1 else B₁ n), hv, ht,
    hK, hW1, hW2, hχ, hF _ h1 h2, fun ε r₀ δ A n ψ hψ A₁ => ?_⟩
  obtain ⟨B', q, hB', hB1', hloc⟩ := fixed_local hd hρ hR hv hW hW1 hW2 hK
    (B := fun n => max (B₀ n) (if n = 1 then B₀ 1 else B₁ n)) (fun n => by
      split_ifs with hn
      · subst hn; exact (by linarith : B₁ 1 ≤ B₀ 1).trans (le_max_left _ _)
      · exact le_max_right _ _) (by rw [h2]; exact hG) ε r₀ δ A hψ A₁
  exact ⟨B', q, (hF _ h1 h2).mono hB' hB1', hloc⟩

/-- **N10w (Lemma 5.4).** -/
theorem n10w : N10w := by
  intro d hd ρ hρ ε r₀ _ _
  refine ⟨1, one_pos, fun δ _ _ A R hR => ?_⟩
  obtain ⟨W, v₀, V₁, K, t₀, m, χ, κ, B, -, -, -, -, -, -, -, H⟩ :=
    B7.exists_setting hd hρ hR one_pos
  obtain ⟨C, -, hC⟩ := unit_window (d := d) (by omega) K v₀ t₀ m χ κ
  refine ⟨C, fun n ψ A₁ lam a hψ h0 hrap hsum hle => ?_⟩
  obtain ⟨B', q, hF, hloc⟩ := H ε r₀ δ A n ψ hψ A₁
  obtain ⟨k₀, hk₀, hw⟩ := hC B' hF q lam a ⟨h0, hrap, hsum, hle⟩
  filter_upwards [hloc, self_mem_nhdsWithin, Ioo_mem_nhdsGT hk₀] with h h1 hh h2
    ℓ f j F T c V' e φ θ M x hx
  have hx' : ‖x‖ ≤ R + 1 := by linarith [mem_ball_zero_iff.1 hx]
  exact hw ℓ h x _ _ e φ hh h2.2.le (h1 ℓ f j F T c V' e φ θ M x hx') x (by simp)

/-- The numbers `g(e_i/h)` decrease faster than every power of `e_i`, if `g` decreases rapidly on
the right half line. -/
theorem B7.rapid_step {g lam : ℝ → ℝ} (hlam : Rapid lam) (hg : ∀ s > 0, |g s| ≤ lam s) {h ℓ : ℝ}
    (hh : 0 < h) {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} (hE : Eig ℓ h u e φ) (N : ℕ) :
    ∃ C, ∀ i, (1 + |e i|) ^ N * |g (e i / h)| ≤ C := by
  obtain ⟨n₀, hn₀⟩ := hE.exists_bound
  obtain ⟨C, hC⟩ := hlam N
  refine ⟨max ((1 + h) ^ N * C)
    (∑ i ∈ Finset.range n₀, (1 + |e i|) ^ N * |g (e i / h)|), fun i => ?_⟩
  by_cases hi : n₀ ≤ i
  · refine le_max_of_le_left ?_
    have h1 : 0 < e i / h := div_pos (hn₀ i hi) hh
    have h2 : 1 + |e i| ≤ (1 + h) * (1 + |e i / h|) := by
      have h3 : |e i| = h * |e i / h| := by
        rw [abs_div, abs_of_pos hh]; field_simp
      nlinarith [abs_nonneg (e i / h)]
    calc (1 + |e i|) ^ N * |g (e i / h)|
        ≤ ((1 + h) * (1 + |e i / h|)) ^ N * |lam (e i / h)| := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) h2 N)
            ((hg _ h1).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      _ = (1 + h) ^ N * ((1 + |e i / h|) ^ N * |lam (e i / h)|) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact hC _
  · refine le_max_of_le_right ?_
    exact Finset.single_le_sum (f := fun i => (1 + |e i|) ^ N * |g (e i / h)|)
      (fun i _ => by positivity) (Finset.mem_range.2 (not_le.1 hi))

/-- `L₀(W+s)^{d/2} = f + n₀ s + O(s²)`, `W = (f/L₀)^{2/d}`, uniformly for `a ≤ W, W+s ≤ b`. -/
theorem B7.exists_density_taylor (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Pos d → ℝ) (x : Pos d) (s : ℝ), 0 < f x → (f x / L0 d) ^ (2 / d : ℝ) ∈ Icc a b →
      (f x / L0 d) ^ (2 / d : ℝ) + s ∈ Icc a b →
      |L0 d * ((f x / L0 d) ^ (2 / d : ℝ) + s) ^ (d / 2 : ℝ) - f x - nz d f x * s| ≤ C * s ^ 2 := by
  obtain ⟨C, hC, h⟩ := Op.Cell.exists_rpow_taylor ha b (d / 2 : ℝ)
  have hL := Dyn.L0_pos d
  refine ⟨L0 d * C, by positivity, fun f x s hf h1 h2 => ?_⟩
  have h3 := h _ h2 _ h1
  have h4 : L0 d * ((f x / L0 d) ^ (2 / d : ℝ)) ^ (d / 2 : ℝ) = f x :=
    Asm.L0_mul_potential_rpow (ρ := f) hd hf
  rw [add_sub_cancel_left, sq_abs] at h3
  calc _ = L0 d * |((f x / L0 d) ^ (2 / d : ℝ) + s) ^ (d / 2 : ℝ) -
        ((f x / L0 d) ^ (2 / d : ℝ)) ^ (d / 2 : ℝ) -
          d / 2 * ((f x / L0 d) ^ (2 / d : ℝ)) ^ (d / 2 - 1 : ℝ) * s| := by
        rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
        congr 1
        rw [nz]
        linear_combination h4
    _ ≤ L0 d * (C * s ^ 2) := by gcongr
    _ = _ := by ring

/-- **N10g**, the formula before (8.4). -/
theorem n10g : N10g := by
  intro d hd ρ hρ ε r₀ _ _
  refine ⟨1, one_pos, fun δ _ _ A R hR => ?_⟩
  obtain ⟨W, v₀, V₁, K, t₀, m, χ, κ, B, hv, -, hK, hW1, hW2, -, hF, H⟩ :=
    B7.exists_setting hd hρ hR one_pos
  obtain ⟨-, -, lam, hrap, -, hl1, hl2, hl3⟩ := hF.step
  refine ⟨gSm κ, lam, hrap, hl1, hl2, hl3, fun n ψ A₁ hψ => ?_⟩
  obtain ⟨B', q, hF', hloc⟩ := H ε r₀ δ A n ψ hψ A₁
  obtain ⟨C, hC0, hC⟩ := unit_step (by omega) hF' q
  obtain ⟨D, hD0, hD⟩ := B7.exists_test_bounds hψ A₁
  obtain ⟨C', hC'0, hC'⟩ := B7.exists_density_taylor (d := d) (by omega) hv (K ^ 2)
  refine ⟨C + C' * D 0 ^ 2, ?_⟩
  filter_upwards [hloc, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    ball_in_Omega (by omega) hρ (R + 3)] with h h1 hh h2 h5 ℓ f j F T c V' e φ θ M
  rw [mem_Ioi] at hh
  have hℓ : 0 < ℓ := zero_lt_one.trans_le T.side
  have hdens := M.eig.contDiff_dens (by omega) hℓ hh (B7.contDiff_pot T M.smooth)
    (B7.per_pot T M.per) (a := fun i => gSm κ (e i / h))
    (fun N => B7.rapid_step hrap hl2 hh M.eig N)
  refine ⟨fun x => ?_, hdens.1.continuous, fun x hx => ?_⟩
  · refine Summable.of_abs ((hdens.2.1 x).congr fun i => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖φ i x‖ ^ 2)]
  have hx' : ‖x‖ ≤ R + 1 := by linarith [mem_ball_zero_iff.1 hx]
  have hL := h1 ℓ f j F T c V' e φ θ M x hx'
  have k1 := hC ℓ h x _ _ e φ hh h2.2.le hL x (by simp)
  obtain ⟨k2, k3, k4⟩ := B7.pot_eq T hh h5 M (mem_ball_zero_iff.2 (by linarith) : x ∈ BR d (R + 3))
  have k5 : (f x / L0 d) ^ (2 / d : ℝ) = W x := by rw [k2, hW2 x (by linarith)]; rfl
  have k6 : (f x / L0 d) ^ (2 / d : ℝ) + h * V' x = W x + h * ∑ i, c i * ψ i x := by rw [k5, k3]
  have k7 := hC' f x (h * V' x) (T.pos x).1
    (by rw [k5]; exact ⟨by linarith [(hW1 x).1], by linarith [(hW1 x).2]⟩)
    (by rw [k6]; exact ⟨by linarith [hL.low x], by linarith [hL.high x]⟩)
  have k8 : |V' x| ≤ D 0 := by rw [k3]; exact (hD c M.bd).abs_le x
  have k9 : (h * V' x) ^ 2 ≤ h ^ 2 * D 0 ^ 2 := by
    rw [mul_pow, ← sq_abs (V' x)]; gcongr
  have k10 := abs_add_le (h ^ d * ∑' i, gSm κ (e i / h) * ‖φ i x‖ ^ 2 -
    L0 d * pot d f h V' x ^ (d / 2 : ℝ))
    (L0 d * pot d f h V' x ^ (d / 2 : ℝ) - f x - nz d f x * (h * V' x))
  calc _ = |h ^ d * ∑' i, gSm κ (e i / h) * ‖φ i x‖ ^ 2 - L0 d * pot d f h V' x ^ (d / 2 : ℝ) +
        (L0 d * pot d f h V' x ^ (d / 2 : ℝ) - f x - nz d f x * (h * V' x))| := by
        congr 1; ring
    _ ≤ C * h ^ 2 + C' * (h * V' x) ^ 2 := k10.trans (add_le_add k1 k7)
    _ ≤ C * h ^ 2 + C' * (h ^ 2 * D 0 ^ 2) := by gcongr
    _ = _ := by ring

end NextOrder.OneTheorem.Upper
