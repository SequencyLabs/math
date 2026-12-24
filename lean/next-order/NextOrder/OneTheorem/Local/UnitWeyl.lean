module

public import NextOrder.OneTheorem.Local.Interpolate
public import NextOrder.OneTheorem.Local.KineticWindow
public import NextOrder.OneTheorem.Stub.B4
public import NextOrder.Short.ShortInput

/-!
# Ground states in local units (package B8; Lemma 5.1 to 5.3 for one point)

`θ_i = g(e_i/k) + y_i` with the smoothed step function `g = gSm κ` and `|y_i| ≤ lam(e_i/k)`.

* The part with `y_i` (`rest_part`): windows for `lam` and `dens_deriv_le` with `p = 0, 1, 2`.
* The part with `g` (`smooth_part`): `G = k^d ∑ g(e_i/k)|φ_i|²` differs from `F = L₀u'^{d/2}` by
  `O_B(k²)`, and `|D^jG| ≤ C k^{-j}`, `C` independent of `B`.  With `k = τ⁴` the symmetric
  difference quotient with the step `τ⁶` gives the gradient, the five-point formula with the step
  `τ⁵` the Laplacian: `k²|ΔG| ≤ τ⁴(6C_Bτ² + 2D_Bτ⁴ + C)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.B8

open NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-! ## The Laplacian -/

theorem abs_pd_pd_le {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (j : Fin d) (x : Pos d) :
    |pd j (pd j U) x| ≤ ‖iteratedFDeriv ℝ 2 U x‖ := by
  rw [Op.pd_pd (contDiff_infty.1 hU 2), ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
    ← Real.norm_eq_abs]
  have h1 := (fderiv ℝ (fderiv ℝ U) x).le_opNorm₂ (eb j) (eb j)
  simpa using h1

theorem abs_lapl_le {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (x : Pos d) :
    |lapl U x| ≤ d * ‖iteratedFDeriv ℝ 2 U x‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => abs_pd_pd_le hU j x).trans (le_of_eq ?_))
  simp

theorem lapl_add {U V : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (x : Pos d) :
    lapl (fun x => U x + V x) x = lapl U x + lapl V x := by
  have h1 : ∀ {W : Pos d → ℝ}, ContDiff ℝ ∞ W → Differentiable ℝ (fderiv ℝ W) := fun hW =>
    ((contDiff_infty.1 hW 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (fun x => U x + V x) = fun x => fderiv ℝ U x + fderiv ℝ V x :=
    funext fun x => fderiv_fun_add (hU.differentiable (by simp) x) (hV.differentiable (by simp) x)
  rw [lapl, lapl, lapl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Op.pd_pd (contDiff_infty.1 (hU.add hV) 2), Op.pd_pd (contDiff_infty.1 hU 2),
    Op.pd_pd (contDiff_infty.1 hV 2), e, fderiv_fun_add (h1 hU x) (h1 hV x)]
  rfl

theorem lapl_const_mul {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (c : ℝ) (x : Pos d) :
    lapl (fun x => c * U x) x = c * lapl U x := by
  have h1 : Differentiable ℝ (fderiv ℝ U) :=
    ((contDiff_infty.1 hU 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (fun x => c * U x) = fun x => c • fderiv ℝ U x :=
    funext fun x => fderiv_const_mul (hU.differentiable (by simp) x) c
  rw [lapl, lapl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Op.pd_pd (contDiff_infty.1 (contDiff_const.mul hU) 2), Op.pd_pd (contDiff_infty.1 hU 2), e,
    fderiv_fun_const_smul (h1 x)]
  rfl

/-! ## The function `L₀ u^{d/2}` -/

/-- Bounds for `F = L₀u^{d/2}`: for the size and for first differences with a constant that does not
depend on `B`, for second differences with a constant that depends on `B`. -/
theorem exists_tf_bound (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∃ D : ℝ, 0 ≤ D ∧ ∀ U : Pos d → ℝ,
      IsPot B K v₀ U → (∀ x, |L0 d * U x ^ (d / 2 : ℝ)| ≤ C) ∧
      (∀ (z v : Pos d) (a : ℝ), ‖v‖ = 1 → 0 < a → |L0 d * U (z + a • v) ^ (d / 2 : ℝ) -
        L0 d * U (z + (-a) • v) ^ (d / 2 : ℝ)| ≤ 2 * a * C) ∧
      ∀ (z v : Pos d) (s : ℝ), ‖v‖ = 1 → |L0 d * U (z + s • v) ^ (d / 2 : ℝ) +
        L0 d * U (z + (-s) • v) ^ (d / 2 : ℝ) - 2 * (L0 d * U z ^ (d / 2 : ℝ))| ≤ D * s ^ 2 := by
  rcases le_or_gt v₀ 0 with hv | hv
  · exact ⟨0, le_rfl, fun B hF => absurd hF.frame.hv hv.not_gt⟩
  rcases le_or_gt t₀ 0 with ht | ht
  · exact ⟨0, le_rfl, fun B hF => absurd hF.frame.ht₀ ht.not_gt⟩
  have hL : 0 ≤ L0 d := by rw [L0]; positivity
  obtain ⟨C₁, hC₁, h₁⟩ := Op.Cell.exists_rpow_lipschitz hv (K ^ 2) (d / 2 : ℝ)
  obtain ⟨C₂, hC₂, h₂⟩ := Op.Cell.exists_rpow_lipschitz hv (K ^ 2) (d / 2 - 1 : ℝ)
  obtain ⟨C₃, hC₃, h₃⟩ := Op.Cell.exists_rpow_taylor hv (K ^ 2) (d / 2 : ℝ)
  refine ⟨L0 d * C₁ * (1 + 1 / (64 * t₀)), by positivity, fun B hF => ?_⟩
  refine ⟨L0 d * (2 * C₃ * B 1 ^ 2 + 2 * (d / 2 * C₂ * |B 2|)), by positivity, fun U hU => ?_⟩
  have hI : ∀ x, U x ∈ Icc v₀ (K ^ 2) := fun x => ⟨hU.lower x, by linarith [hU.upper x]⟩
  have hB0 : 0 ≤ B 1 := hU.cb.nonneg zero_le_one 1
  have hB1 : B 1 ≤ 1 / (64 * t₀) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hF.slow]
  have hLC : 0 ≤ L0 d * C₁ := by positivity
  refine ⟨fun x => ?_, fun z v a hv1 ha => ?_, fun z v s hv1 => ?_⟩
  · rw [abs_mul, abs_of_nonneg hL]
    refine (mul_le_mul_of_nonneg_left (h₁ _ (hI x)).1 hL).trans ?_
    exact le_mul_of_one_le_right hLC (by linarith [show 0 ≤ 1 / (64 * t₀) by positivity])
  · rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    have a1 := (h₁ _ (hI (z + a • v))).2 _ (hI (z + (-a) • v))
    have a2 := hU.cb.norm_sub_le (z + a • v) (z + (-a) • v)
    have a3 : ‖z + a • v - (z + (-a) • v)‖ = 2 * a := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv1, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      ring
    rw [a3] at a2
    calc _ ≤ L0 d * (C₁ * (B 1 * (2 * a))) := by gcongr; exact a1.trans (by gcongr)
      _ = L0 d * C₁ * B 1 * (2 * a) := by ring
      _ ≤ L0 d * C₁ * (1 + 1 / (64 * t₀)) * (2 * a) := by gcongr; linarith
      _ = _ := by ring
  · set b : ℝ := (d / 2 : ℝ) with hb
    set c := b * U z ^ (b - 1) with hc
    have hc1 : |c| ≤ d / 2 * C₂ := by
      rw [hc, abs_mul, hb, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d / 2)]
      exact mul_le_mul_of_nonneg_left (h₂ _ (hI z)).1 (by positivity)
    have key : ∀ r : ℝ, |U (z + r • v) ^ b - U z ^ b - c * (U (z + r • v) - U z)| ≤
        C₃ * (B 1 ^ 2 * r ^ 2) := fun r => by
      refine (h₃ _ (hI _) _ (hI z)).trans (mul_le_mul_of_nonneg_left ?_ hC₃)
      have := hU.cb.taylor_one z (r • v)
      rw [norm_smul, hv1, mul_one, Real.norm_eq_abs] at this
      calc |U (z + r • v) - U z| ^ 2 ≤ (B 1 * |r|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = _ := by rw [mul_pow, sq_abs]
    have k2 : ∀ r : ℝ, |U (z + r • v) - U z - r * fderiv ℝ U z v| ≤ |B 2| * r ^ 2 := fun r => by
      have := Op.norm_taylor_two (contDiff_infty.1 hU.cb.smooth 2)
        (hU.cb.norm_iteratedFDeriv_le 2) z (r • v)
      rw [map_smul, smul_eq_mul, norm_smul, hv1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have e : L0 d * U (z + s • v) ^ b + L0 d * U (z + (-s) • v) ^ b - 2 * (L0 d * U z ^ b) =
        L0 d * ((U (z + s • v) ^ b - U z ^ b - c * (U (z + s • v) - U z)) +
          (U (z + (-s) • v) ^ b - U z ^ b - c * (U (z + (-s) • v) - U z)) +
          c * ((U (z + s • v) - U z - s * fderiv ℝ U z v) +
            (U (z + (-s) • v) - U z - (-s) * fderiv ℝ U z v))) := by ring
    rw [e, abs_mul, abs_of_nonneg hL, mul_assoc (L0 d)]
    refine mul_le_mul_of_nonneg_left ?_ hL
    have q1 := key s
    have q2 := key (-s)
    have q3 := k2 s
    have q4 := k2 (-s)
    rw [neg_sq] at q2 q4
    have q5 : |c * ((U (z + s • v) - U z - s * fderiv ℝ U z v) +
        (U (z + (-s) • v) - U z - (-s) * fderiv ℝ U z v))| ≤
        d / 2 * C₂ * (|B 2| * s ^ 2 + |B 2| * s ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul hc1 ((abs_add_le _ _).trans (add_le_add q3 q4)) (abs_nonneg _)
        (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2))
      q5).trans (le_of_eq ?_))
    ring

/-! ## The smoothed step function -/

/-- The fourth root of `k`, for small `k`. -/
theorem exists_root {Q k : ℝ} (hQ : 1 ≤ Q) (hk : 0 < k) (h : k ≤ (1 / Q) ^ 4) :
    ∃ τ : ℝ, 0 < τ ∧ τ ^ 4 = k ∧ Q * τ ≤ 1 := by
  refine ⟨√(√k), by positivity, ?_, ?_⟩
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hk.le]
  · have hQ0 : 0 < Q := by linarith
    have h1 : √(√k) ≤ 1 / Q := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
      rw [← pow_mul]
      exact h
    calc Q * √(√k) ≤ Q * (1 / Q) := by gcongr
      _ = 1 := by field_simp

/-- The weights `g(e_i/k)`: `0 ≤ g ≤ 1`, and `g ≤ lam` on the right half-line. -/
theorem wt_step {g lam : ℝ → ℝ} (hg : ∀ s, g s ∈ Icc (0 : ℝ) 1) (hl : ∀ s > 0, |g s| ≤ lam s)
    {M : ℕ → ℝ} {k : ℝ} (hk : 0 < k) {e : ℕ → ℝ} (h : Wt M k e fun i => lam (e i / k)) :
    Wt (fun N => 1 + |M N|) k e fun i => g (e i / k) := by
  refine ⟨fun i => (hg _).1, fun i => (hg _).2.trans (by linarith [abs_nonneg (M 0)]),
    fun i N hi => ?_⟩
  have h1 : g (e i / k) ≤ lam (e i / k) :=
    (le_abs_self _).trans (hl _ (div_pos (by linarith) hk))
  calc g (e i / k) * (1 + |e i|) ^ N ≤ lam (e i / k) * (1 + |e i|) ^ N := by gcongr
    _ ≤ M N * k ^ N := h.high i N hi
    _ ≤ (1 + |M N|) * k ^ N := by gcongr; linarith [le_abs_self (M N)]

/-- The two parts of a ground state. -/
theorem occ_split {g lam : ℝ → ℝ} (h1 : ∀ s < 0, |1 - g s| ≤ lam s) (h2 : ∀ s > 0, |g s| ≤ lam s)
    (h3 : ∀ t ∈ Icc (0 : ℝ) 1, |t - g 0| ≤ lam 0) {k : ℝ} (hk : 0 < k) {e θ : ℕ → ℝ}
    (hθ : Occ e θ) (i : ℕ) : |θ i - g (e i / k)| ≤ lam (e i / k) := by
  rcases lt_trichotomy (e i) 0 with h | h | h
  · rw [hθ.2.1 i h]
    exact h1 _ (div_neg_of_neg_of_pos h hk)
  · rw [h, zero_div]
    exact h3 _ (hθ.1 i)
  · rw [hθ.2.2 i h, zero_sub, abs_neg]
    exact h2 _ (div_pos h hk)

/-- **The part with the smoothed step function.** -/
theorem smooth_part (hd : 1 ≤ d) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ (q : ℕ) (M : ℕ → ℝ),
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ)
      (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ k₀ → LocalAt B K v₀ q ℓ k z u u' e φ →
      (Wt M k e fun i => gSm κ (e i / k)) →
        (∀ x, ‖x - z‖ ≤ 1 / 16 → k ^ d * ∑' i, gSm κ (e i / k) * ‖φ i x‖ ^ 2 ≤ C) ∧
        |k ^ d * rhoT φ (fun i => gSm κ (e i / k)) z - L0 d * u z ^ (d / 2 : ℝ)| ≤ C * k ∧
        k ^ d * ‖fderiv ℝ (rhoT φ fun i => gSm κ (e i / k)) z‖ ≤ C ∧
        k ^ (d + 2) * |lapl (rhoT φ fun i => gSm κ (e i / k)) z| ≤ C * k := by
  obtain ⟨CF, hCF, hF1⟩ := exists_tf_bound K v₀ t₀ m χ κ
  obtain ⟨C₃, hC₃, h₃⟩ := dens_deriv_le hd K v₀ t₀ m χ κ 3
  obtain ⟨C₆, hC₆, h₆⟩ := dens_deriv_le hd K v₀ t₀ m χ κ 6
  refine ⟨(1 + CF) + (1 + CF + (C₃ * (CF + 1) + 1)) + d * (8 + 14 * (C₆ * (CF + 1) + 1)),
    by positivity, fun B hF q M => ?_⟩
  obtain ⟨D, hD, hF1⟩ := hF1 B hF
  obtain ⟨CB, hCB, hstep⟩ := unit_step hd hF q
  obtain ⟨A₃, hA₃, h₃⟩ := h₃ B hF q M
  obtain ⟨A₆, hA₆, h₆⟩ := h₆ B hF q M
  set Q := 64 + CB + D + A₃ + A₆ with hQ
  have hQ1 : 64 ≤ Q := by rw [hQ]; linarith
  refine ⟨(1 / Q) ^ 4, by positivity, fun ℓ k z u u' e φ hk hk0 hL hw => ?_⟩
  obtain ⟨τ, hτ, hτk, hQτ⟩ := exists_root (by linarith) hk hk0
  have hc : ∀ c, 0 ≤ c → c ≤ Q → c * τ ≤ 1 := fun c _ h =>
    (mul_le_mul_of_nonneg_right h hτ.le).trans hQτ
  have h64 : 64 * τ ≤ 1 := hc 64 (by norm_num) hQ1
  have hCBτ : CB * τ ≤ 1 := hc CB hCB (by rw [hQ]; linarith)
  have hDτ : D * τ ≤ 1 := hc D hD (by rw [hQ]; linarith)
  have hA₃τ : A₃ * τ ≤ 1 := hc A₃ hA₃ (by rw [hQ]; linarith)
  have hA₆τ : A₆ * τ ≤ 1 := hc A₆ hA₆ (by rw [hQ]; linarith)
  have hτ1 : τ ≤ 1 := by linarith
  have hτn : ∀ n : ℕ, 1 ≤ n → τ ^ n ≤ τ := fun n hn => by
    simpa using pow_le_pow_of_le_one hτ.le hτ1 hn
  have habs : ∀ c, 0 ≤ c → c * τ ≤ 1 → ∀ n : ℕ, 1 ≤ n → c * τ ^ n ≤ 1 := fun c h0 h n hn =>
    (mul_le_mul_of_nonneg_left (hτn n hn) h0).trans h
  have hk1 : k ≤ 1 := by rw [← hτk]; exact pow_le_one₀ hτ.le hτ1
  have hk2 : k ^ 2 = τ ^ 8 := by rw [← hτk, ← pow_mul]
  have hℓ : 0 < ℓ := by linarith [hL.side]
  set a : ℕ → ℝ := fun i => gSm κ (e i / k) with ha
  -- the density
  set F : Pos d → ℝ := fun x => L0 d * u' x ^ (d / 2 : ℝ) with hFdef
  obtain ⟨f1, f2, f3⟩ := hF1 u' hL.pot
  have hGF : ∀ x, ‖x - z‖ ≤ 1 / 16 → |k ^ d * rhoT φ a x - F x| ≤ CB * τ ^ 8 := fun x hx => by
    have := hstep ℓ k z u u' e φ hk hk1 hL x hx
    rwa [hL.eq x (by linarith), hk2] at this
  have hS : ∀ x, ‖x - z‖ ≤ 1 / 16 → k ^ d * ∑' i, a i * ‖φ i x‖ ^ 2 ≤ CF + 1 := fun x hx => by
    have a1 := (abs_le.1 (hGF x hx)).2
    have a2 := (abs_le.1 (f1 x)).2
    have a3 := habs CB hCB hCBτ 8 (by norm_num)
    change k ^ d * rhoT φ a x ≤ _
    simp only [hFdef] at a1
    linarith
  have ha1 : ∀ i, |a i| ≤ a i := fun i => (abs_of_nonneg (hw.nonneg i)).le
  have hrap := hw.rapid (E := (k ^ q)⁻¹)
    (fun i => hL.eig.neg_le hℓ hL.smooth hL.per hL.up i) ha1
  have hsm : ContDiff ℝ ∞ (rhoT φ a) :=
    (hL.eig.contDiff_dens hd hℓ hk hL.smooth hL.per hrap).1
  set G : Pos d → ℝ := fun x => k ^ d * rhoT φ a x with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_const.mul hsm
  have hGd : ∀ (n : ℕ) x, ‖iteratedFDeriv ℝ n G x‖ = k ^ d * ‖iteratedFDeriv ℝ n (rhoT φ a) x‖ :=
    fun n x => by
      have : G = k ^ d • rhoT φ a := rfl
      rw [this, iteratedFDeriv_const_smul_apply ((contDiff_infty.1 hsm n).contDiffAt), norm_smul,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hGb : ∀ (n : ℕ) (C A : ℝ), 0 ≤ A → A * τ ≤ 1 → (∀ y, ‖y - z‖ ≤ 1 / 32 →
      k ^ d * (k ^ n * ‖iteratedFDeriv ℝ n (rhoT φ a) y‖) ≤ C * (CF + 1) + A * k ^ 2) →
      ∀ y, ‖y - z‖ ≤ 1 / 32 →
        ‖iteratedFDeriv ℝ n G y‖ ≤ (C * (CF + 1) + 1) / τ ^ (4 * n) := fun n C A hA hAτ h y hy => by
    have a1 := h y hy
    have a2 := habs A hA hAτ 8 (by norm_num)
    rw [hk2] at a1
    rw [hGd, le_div_iff₀ (by positivity), pow_mul, hτk]
    calc _ = k ^ d * (k ^ n * ‖iteratedFDeriv ℝ n (rhoT φ a) y‖) := by ring
      _ ≤ _ := by linarith
  have g3 := hGb 3 C₃ A₃ hA₃ hA₃τ fun y hy => h₃ ℓ k z u u' e φ hk hk1 hL a hw _ hS a ha1 y hy
  have g6 := hGb 6 C₆ A₆ hA₆ hA₆τ fun y hy => h₆ ℓ k z u u' e φ hk hk1 hL a hw _ hS a ha1 y hy
  set P₃ := C₃ * (CF + 1) + 1 with hP₃
  set P₆ := C₆ * (CF + 1) + 1 with hP₆
  have hP₃0 : 0 ≤ P₃ := by positivity
  have hP₆0 : 0 ≤ P₆ := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  -- the gradient
  have hgrad : ‖fderiv ℝ G z‖ ≤ 1 + CF + P₃ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    have hv' : ‖v‖ = 1 := by simpa using hv
    have b0 : τ ^ 6 ≤ 1 / 32 := (hτn 6 (by norm_num)).trans (by linarith)
    have b1 := gradient_le (F := F) hGs (z := z) hv' (a := τ ^ 6) (ε := CB * τ ^ 8) (D := CF)
      (M := P₃ / τ ^ (4 * 3)) (by positivity) (fun x hx => g3 x (hx.trans b0))
      (fun x hx => hGF x (hx.trans (by linarith))) (f2 z v _ hv' (by positivity))
    refine b1.trans ?_
    have b2 : CB * τ ^ 8 / τ ^ 6 = CB * τ ^ 2 := by field_simp
    have b3 : P₃ / τ ^ (4 * 3) * (τ ^ 6) ^ 2 = P₃ := by
      field_simp
    rw [b2, b3]
    linarith [habs CB hCB hCBτ 2 (by norm_num)]
  -- the Laplacian
  have hlap : k ^ 2 * |lapl G z| ≤ d * (8 + 14 * P₆) * k := by
    have b0 : 2 * τ ^ 5 ≤ 1 / 32 := by linarith [hτn 5 (by norm_num)]
    have b1 : ∀ j : Fin d, |pd j (pd j G) z| ≤
        6 * (CB * τ ^ 8) / (τ ^ 5) ^ 2 + 2 * D +
          14 * (P₆ / τ ^ (4 * 6)) * (τ ^ 5) ^ 4 := fun j => by
      rw [Op.pd_pd (contDiff_infty.1 hGs 2)]
      exact second_le (F := F) hGs (by simp) (by positivity) (fun x hx => g6 x (hx.trans b0))
        (fun x hx => hGF x (hx.trans (by linarith))) fun s _ => f3 z _ s (by simp)
    have b2 : |lapl G z| ≤ d * (6 * (CB * τ ^ 8) / (τ ^ 5) ^ 2 + 2 * D +
        14 * (P₆ / τ ^ (4 * 6)) * (τ ^ 5) ^ 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => b1 j).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have b3 : τ ^ 8 * (6 * (CB * τ ^ 8) / (τ ^ 5) ^ 2 + 2 * D +
        14 * (P₆ / τ ^ (4 * 6)) * (τ ^ 5) ^ 4) =
        (6 * (CB * τ ^ 2) + 2 * (D * τ ^ 4) + 14 * P₆) * τ ^ 4 := by
      field_simp
      ring
    have b4 := habs CB hCB hCBτ 2 (by norm_num)
    have b5 := habs D hD hDτ 4 (by norm_num)
    rw [hk2]
    calc τ ^ 8 * |lapl G z| ≤ τ ^ 8 * (d * (6 * (CB * τ ^ 8) / (τ ^ 5) ^ 2 + 2 * D +
          14 * (P₆ / τ ^ (4 * 6)) * (τ ^ 5) ^ 4)) := by gcongr
      _ = d * ((6 * (CB * τ ^ 2) + 2 * (D * τ ^ 4) + 14 * P₆) * τ ^ 4) := by rw [← b3]; ring
      _ ≤ d * ((8 + 14 * P₆) * τ ^ 4) := by gcongr; linarith
      _ = _ := by rw [hτk]; ring
  have hx1 : 0 ≤ d * (8 + 14 * P₆) := by positivity
  refine ⟨fun x hx => (hS x hx).trans (by linarith), ?_, ?_, ?_⟩
  · have a1 := hGF z (by simp)
    rw [hL.eq z (by simp)]
    refine a1.trans ?_
    have a2 := habs CB hCB hCBτ 4 (by norm_num)
    calc CB * τ ^ 8 = CB * τ ^ 4 * τ ^ 4 := by ring
      _ ≤ 1 * τ ^ 4 := by gcongr
      _ ≤ _ := by rw [hτk]; gcongr; linarith
  · have a1 : fderiv ℝ G z = k ^ d • fderiv ℝ (rhoT φ a) z :=
      fderiv_const_mul (hsm.differentiable (by simp) z) _
    rw [a1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hgrad
    exact hgrad.trans (by linarith)
  · rw [lapl_const_mul hsm, abs_mul, abs_of_pos (by positivity)] at hlap
    calc _ = k ^ 2 * (k ^ d * |lapl (rhoT φ a) z|) := by ring
      _ ≤ _ := hlap
      _ ≤ _ := by gcongr; linarith

/-- **The rest**: weights `|y_i| ≤ w_i` with `k^d ∑ w_i|φ_i|² ≤ C k` near `z`. -/
theorem rest_part (hd : 1 ≤ d) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ (q : ℕ) (M : ℕ → ℝ),
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ)
      (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ k₀ → LocalAt B K v₀ q ℓ k z u u' e φ → ∀ w, Wt M k e w →
      (∀ x, ‖x - z‖ ≤ 1 / 16 → k ^ d * ∑' i, w i * ‖φ i x‖ ^ 2 ≤ Λ * k) → ∀ y : ℕ → ℝ,
      (∀ i, |y i| ≤ w i) → ContDiff ℝ ∞ (rhoT φ y) ∧
        |k ^ d * rhoT φ y z| ≤ C * k ∧ k ^ d * ‖fderiv ℝ (rhoT φ y) z‖ ≤ C ∧
        k ^ (d + 2) * |lapl (rhoT φ y) z| ≤ C * k := by
  choose C hC h using dens_deriv_le hd K v₀ t₀ m χ κ
  refine ⟨(C 0 * |Λ| + 1) + (C 1 * |Λ| + 1) + d * (C 2 * |Λ| + 1), ?_, fun B hF q M => ?_⟩
  · have := hC 0
    have := hC 1
    have := hC 2
    positivity
  choose A hA h using fun p => h p B hF q M
  have hA0 := hA 0
  have hA1 := hA 1
  have hA2 := hA 2
  refine ⟨1 / (1 + A 0 + A 1 + A 2), by positivity, fun ℓ k z u u' e φ hk hk0 hL w hw hS y hy => ?_⟩
  have hk1 : k * (1 + A 0 + A 1 + A 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hk0
  have hk1' : k ≤ 1 := hk0.trans (by rw [div_le_one (by positivity)]; linarith)
  have hAk : ∀ c, 0 ≤ c → c ≤ 1 + A 0 + A 1 + A 2 → c * k ^ 2 ≤ k := fun c _ hc => by
    calc c * k ^ 2 ≤ (1 + A 0 + A 1 + A 2) * k ^ 2 := by gcongr
      _ = k * (1 + A 0 + A 1 + A 2) * k := by ring
      _ ≤ 1 * k := by gcongr
      _ = k := one_mul k
  have hℓ : 0 < ℓ := by linarith [hL.side]
  have hrap := hw.rapid (E := (k ^ q)⁻¹)
    (fun i => hL.eig.neg_le hℓ hL.smooth hL.per hL.up i) hy
  have hsm : ContDiff ℝ ∞ (rhoT φ y) :=
    (hL.eig.contDiff_dens hd hℓ hk hL.smooth hL.per hrap).1
  have h1 : ∀ p, A p ≤ 1 + A 0 + A 1 + A 2 →
      k ^ d * (k ^ p * ‖iteratedFDeriv ℝ p (rhoT φ y) z‖) ≤ (C p * |Λ| + 1) * k := fun p hp => by
    have a1 := h p ℓ k z u u' e φ hk hk1' hL w hw _ hS y hy z (by simp)
    have a2 := hAk _ (hA p) hp
    have a3 : C p * (Λ * k) ≤ C p * (|Λ| * k) := by
      have := hC p
      gcongr
      exact le_abs_self _
    linarith
  have c0 := h1 0 (by linarith)
  have c1 := h1 1 (by linarith)
  have c2 := h1 2 (by linarith)
  have p0 : 0 ≤ C 0 * |Λ| + 1 := add_nonneg (mul_nonneg (hC 0) (abs_nonneg _)) zero_le_one
  have p1 : 0 ≤ C 1 * |Λ| + 1 := add_nonneg (mul_nonneg (hC 1) (abs_nonneg _)) zero_le_one
  have p2 : 0 ≤ C 2 * |Λ| + 1 := add_nonneg (mul_nonneg (hC 2) (abs_nonneg _)) zero_le_one
  have p3 : 0 ≤ d * (C 2 * |Λ| + 1) := by positivity
  refine ⟨hsm, ?_, ?_, ?_⟩
  · rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at c0
    rw [abs_mul, abs_of_pos (by positivity)]
    exact c0.trans (mul_le_mul_of_nonneg_right (by linarith) hk.le)
  · rw [norm_iteratedFDeriv_one, pow_one] at c1
    have : k ^ d * ‖fderiv ℝ (rhoT φ y) z‖ ≤ C 1 * |Λ| + 1 := by
      refine le_of_mul_le_mul_right ?_ hk
      calc _ = k ^ d * (k * ‖fderiv ℝ (rhoT φ y) z‖) := by ring
        _ ≤ _ := c1
    linarith
  · calc k ^ (d + 2) * |lapl (rhoT φ y) z|
        ≤ k ^ (d + 2) * (d * ‖iteratedFDeriv ℝ 2 (rhoT φ y) z‖) := by
          gcongr
          exact abs_lapl_le hsm z
      _ = d * (k ^ d * (k ^ 2 * ‖iteratedFDeriv ℝ 2 (rhoT φ y) z‖)) := by ring
      _ ≤ d * ((C 2 * |Λ| + 1) * k) := by gcongr
      _ = d * (C 2 * |Λ| + 1) * k := by ring
      _ ≤ _ := by gcongr; linarith

end NextOrder.OneTheorem.B8

namespace NextOrder.OneTheorem.Upper

open NextOrder.OneTheorem.B8

variable {d : ℕ}

/-- **The local Weyl law for ground states**, for the density, its gradient, its Laplacian, and the
kinetic energy density. -/
theorem unit_weyl (hd : 1 ≤ d) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ q : ℕ, ∃ k₀ : ℝ, 0 < k₀ ∧
    ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ),
      0 < k → k ≤ k₀ → LocalAt B K v₀ q ℓ k z u u' e φ → Occ e θ →
        |k ^ d * rhoT φ θ z - L0 d * u z ^ (d / 2 : ℝ)| ≤ C * k ∧
        k ^ d * ‖fderiv ℝ (rhoT φ θ) z‖ ≤ C ∧
        k ^ (d + 2) * |lapl (rhoT φ θ) z| ≤ C * k ∧
        k ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ i) z (eb a)‖ ^ 2 ≤ C := by
  by_cases h0 : ∃ B₀ : ℕ → ℝ, LFrame B₀ K v₀ t₀ m χ κ
  swap
  · exact ⟨0, le_rfl, fun B hF => (h0 ⟨B, hF⟩).elim⟩
  -- the window and its constants are chosen before `B`
  obtain ⟨B₀, hF₀⟩ := h0
  obtain ⟨-, hg01, lam, hlR, hl0, hl1, hl2, hl3⟩ := hF₀.step
  obtain ⟨b, hb⟩ := hlR.exists_window hl0
  obtain ⟨M, hM⟩ := exists_wt_rapid hlR hl0
  obtain ⟨Cw, hCw, hwin⟩ := unit_window hd K v₀ t₀ m χ κ
  set Λ := Cw * ∑' n, b n with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg hCw (tsum_nonneg fun n =>
    (hb.nonneg n).trans (hb.le n n ⟨le_rfl, by linarith⟩))
  obtain ⟨C₁, hC₁, hsmooth⟩ := smooth_part hd K v₀ t₀ m χ κ
  obtain ⟨C₂, hC₂, hrest⟩ := rest_part hd K v₀ t₀ m χ κ Λ
  obtain ⟨C₃, hC₃, hkin⟩ := sum_deriv_le hd K v₀ t₀ m χ κ 1
  refine ⟨(C₁ + C₂) + d * (C₃ * (C₁ + Λ) + 2), by positivity, fun B hF q => ?_⟩
  obtain ⟨k₁, hk₁, hwin⟩ := hwin B hF q lam b hb
  obtain ⟨k₂, hk₂, hsmooth⟩ := hsmooth B hF q fun N => 1 + |M N|
  obtain ⟨k₃, hk₃, hrest⟩ := hrest B hF q M
  obtain ⟨A₁, hA₁, hkin₁⟩ := hkin B hF q fun N => 1 + |M N|
  obtain ⟨A₂, hA₂, hkin₂⟩ := hkin B hF q M
  refine ⟨min (min k₁ k₂) (min k₃ (1 / (1 + A₁ + A₂))), by positivity,
    fun ℓ k z u u' e φ θ hk hk0 hL hθ => ?_⟩
  have hkk₁ : k ≤ k₁ := hk0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hkk₂ : k ≤ k₂ := hk0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hkk₃ : k ≤ k₃ := hk0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hkk₄ : k ≤ 1 / (1 + A₁ + A₂) := hk0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hkA : k * (1 + A₁ + A₂) ≤ 1 := (le_div_iff₀ (by positivity)).1 hkk₄
  have hk1 : k ≤ 1 := hkk₄.trans (by rw [div_le_one (by positivity)]; linarith)
  have hℓ : 0 < ℓ := by linarith [hL.side]
  -- weights
  have hwl : Wt M k e fun i => lam (e i / k) := hM k e hk
  have hwg : Wt (fun N => 1 + |M N|) k e fun i => gSm κ (e i / k) := wt_step hg01 hl2 hk hwl
  set g : ℕ → ℝ := fun i => gSm κ (e i / k) with hg
  set w : ℕ → ℝ := fun i => lam (e i / k) with hw
  have hy : ∀ i, |θ i - g i| ≤ w i := fun i => occ_split hl1 hl2 hl3 hk hθ i
  have hwS : ∀ x, ‖x - z‖ ≤ 1 / 16 → k ^ d * ∑' i, w i * ‖φ i x‖ ^ 2 ≤ Λ * k := fun x hx => by
    have a1 := hwin ℓ k z u u' e φ hk hkk₁ hL x hx
    have a2 : k ^ d = k ^ (d - 1) * k := by rw [← pow_succ, Nat.sub_add_cancel hd]
    calc _ = k ^ (d - 1) * (∑' i, w i * ‖φ i x‖ ^ 2) * k := by rw [a2]; ring
      _ ≤ _ := by gcongr
  obtain ⟨s0, s1, s2, s3⟩ := hsmooth ℓ k z u u' e φ hk hkk₂ hL hwg
  obtain ⟨r0, r1, r2, r3⟩ := hrest ℓ k z u u' e φ hk hkk₃ hL w hwl hwS (fun i => θ i - g i) hy
  -- the density is the sum of the two parts
  have hrapg := hwg.rapid (E := (k ^ q)⁻¹) (fun i => hL.eig.neg_le hℓ hL.smooth hL.per hL.up i)
    (a := g) fun i => (abs_of_nonneg (hwg.nonneg i)).le
  have hrapy := hwl.rapid (E := (k ^ q)⁻¹) (fun i => hL.eig.neg_le hℓ hL.smooth hL.per hL.up i) hy
  obtain ⟨hgs, hgsum, -⟩ := hL.eig.contDiff_dens hd hℓ hk hL.smooth hL.per hrapg
  obtain ⟨-, hysum, -⟩ := hL.eig.contDiff_dens hd hℓ hk hL.smooth hL.per hrapy
  have hsum : rhoT φ θ = fun x => rhoT φ g x + rhoT φ (fun i => θ i - g i) x := funext fun x => by
    have a1 : Summable fun i => g i * ‖φ i x‖ ^ 2 := by
      refine Summable.of_norm ((hgsum x).congr fun i => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖φ i x‖)]
    have a2 : Summable fun i => (θ i - g i) * ‖φ i x‖ ^ 2 := by
      refine Summable.of_norm ((hysum x).congr fun i => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖φ i x‖)]
    rw [rhoT, rhoT, rhoT, ← a1.tsum_add a2]
    exact tsum_congr fun i => by ring
  have hgs' : ContDiff ℝ ∞ (rhoT φ g) := hgs
  have hd3 : 0 ≤ d * (C₃ * (C₁ + Λ) + 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum]
    calc _ = |(k ^ d * rhoT φ g z - L0 d * u z ^ (d / 2 : ℝ)) +
          k ^ d * rhoT φ (fun i => θ i - g i) z| := by congr 1; ring
      _ ≤ C₁ * k + C₂ * k := (abs_add_le _ _).trans (add_le_add s1 r1)
      _ = (C₁ + C₂) * k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hk.le
  · rw [hsum, fderiv_fun_add (hgs'.differentiable (by simp) z) (r0.differentiable (by simp) z)]
    calc _ ≤ k ^ d * (‖fderiv ℝ (rhoT φ g) z‖ + ‖fderiv ℝ (rhoT φ fun i => θ i - g i) z‖) := by
          gcongr
          exact norm_add_le _ _
      _ ≤ C₁ + C₂ := by rw [mul_add]; exact add_le_add s2 r2
      _ ≤ _ := by linarith
  · rw [hsum, lapl_add hgs' r0]
    calc _ ≤ k ^ (d + 2) * (|lapl (rhoT φ g) z| + |lapl (rhoT φ fun i => θ i - g i) z|) := by
          gcongr
          exact abs_add_le _ _
      _ ≤ C₁ * k + C₂ * k := by rw [mul_add]; exact add_le_add s3 r3
      _ = (C₁ + C₂) * k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hk.le
  · obtain ⟨t1, t2⟩ := hkin₁ ℓ k z u u' e φ hk hk1 hL g hwg C₁ s0 z (by simp)
    obtain ⟨t3, t4⟩ := hkin₂ ℓ k z u u' e φ hk hk1 hL w hwl _ hwS z (by simp)
    have t5 : ∀ i, k ^ 2 * (θ i * ∑ a, ‖fderiv ℝ (φ i) z (eb a)‖ ^ 2) ≤
        d * (g i * (k ^ 1 * ‖iteratedFDeriv ℝ 1 (φ i) z‖) ^ 2 +
          w i * (k ^ 1 * ‖iteratedFDeriv ℝ 1 (φ i) z‖) ^ 2) := fun i => by
      have b1 : ∑ a, ‖fderiv ℝ (φ i) z (eb a)‖ ^ 2 ≤ d * ‖iteratedFDeriv ℝ 1 (φ i) z‖ ^ 2 := by
        rw [norm_iteratedFDeriv_one]
        refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
          ((fderiv ℝ (φ i) z).le_opNorm (eb a)) 2).trans (le_of_eq ?_)
        simp
      have b2 : θ i ≤ g i + w i := by linarith [(abs_le.1 (hy i)).2]
      have b3 : 0 ≤ g i + w i := add_nonneg (hwg.nonneg i) (hwl.nonneg i)
      calc _ ≤ k ^ 2 * ((g i + w i) * (d * ‖iteratedFDeriv ℝ 1 (φ i) z‖ ^ 2)) := by gcongr
        _ = _ := by ring
    have t6 := (t1.add t3).mul_left (d : ℝ)
    have t7 : ∀ i, 0 ≤ k ^ 2 * (θ i * ∑ a, ‖fderiv ℝ (φ i) z (eb a)‖ ^ 2) := fun i =>
      mul_nonneg (by positivity) (mul_nonneg (hθ.1 i).1 (Finset.sum_nonneg fun a _ => sq_nonneg _))
    have t8 : A₁ * k ^ 2 ≤ 1 ∧ A₂ * k ^ 2 ≤ 1 := by
      have c1 : k ^ 2 ≤ k := by nlinarith
      constructor <;> nlinarith
    have t9 : Λ * k ≤ Λ := mul_le_of_le_one_right hΛ0 hk1
    calc k ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ i) z (eb a)‖ ^ 2
        = k ^ d * ∑' i, k ^ 2 * (θ i * ∑ a, ‖fderiv ℝ (φ i) z (eb a)‖ ^ 2) := by
          rw [tsum_mul_left]; ring
      _ ≤ k ^ d * ∑' i, d * (g i * (k ^ 1 * ‖iteratedFDeriv ℝ 1 (φ i) z‖) ^ 2 +
          w i * (k ^ 1 * ‖iteratedFDeriv ℝ 1 (φ i) z‖) ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum t5 (Summable.of_nonneg_of_le t7 t5 t6) t6) (by positivity)
      _ = d * (k ^ d * ∑' i, g i * (k ^ 1 * ‖iteratedFDeriv ℝ 1 (φ i) z‖) ^ 2 +
          k ^ d * ∑' i, w i * (k ^ 1 * ‖iteratedFDeriv ℝ 1 (φ i) z‖) ^ 2) := by
          rw [tsum_mul_left, t1.tsum_add t3]; ring
      _ ≤ d * ((C₃ * C₁ + A₁ * k ^ 2) + (C₃ * (Λ * k) + A₂ * k ^ 2)) := by gcongr
      _ ≤ d * ((C₃ * C₁ + 1) + (C₃ * Λ + 1)) := by
          gcongr
          · exact t8.1
          · exact t8.2
      _ = d * (C₃ * (C₁ + Λ) + 2) := by ring
      _ ≤ _ := by linarith

end NextOrder.OneTheorem.Upper
