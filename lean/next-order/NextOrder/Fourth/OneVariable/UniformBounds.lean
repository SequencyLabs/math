module

public import NextOrder.Fourth.OneVariable.Slice
public import NextOrder.Assembly.Calculus

/-!
# The approximate Green function: bounds that are uniform in `V`, `h` and `z`
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate ContDiff

namespace NextOrder.Fourth.OV

/-- Potentials with bounds for six derivatives. -/
structure Pot1 (M v0 v1 : ℝ) (V : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  v0_pos : 0 < v0
  lower : ∀ x, v0 ≤ V x
  upper : ∀ x, V x ≤ v1
  bound : ∀ k ≤ 6, ∀ x, |iteratedDeriv k V x| ≤ M

/-- The derivatives of the orders `1, ..., 6`. -/
def jet6 (V : ℝ → ℝ) (x : ℝ) (i : ℕ) : ℂ := if 1 ≤ i ∧ i ≤ 6 then jet V x i else 0

section Jets
variable (h : ℝ) (Q : ℂ) (V : ℝ → ℝ) (x : ℝ) (g : ℂ)
theorem jet6_eq (i : ℕ) (h : 1 ≤ i ∧ i ≤ 6) : jet6 V x i = jet V x i := by
  rw [jet6, ite_eq_left h]
theorem G0_jet6 : G0 h (jet V x) g = G0 h (jet6 V x) g := by
  simp [G0, b0, c0, jet6]
theorem G1_jet6 : G1 h (jet V x) g = G1 h (jet6 V x) g := by
  simp [G1, b1, c1, jet6]
theorem G2_jet6 : G2 h (jet V x) g = G2 h (jet6 V x) g := by
  simp [G2, b2, c2, jet6]
end Jets

/-- A continuous function is bounded on the set of all jets. -/
theorem exists_bound_jet (M G R : ℝ) (F : ℝ × ℂ × ℂ × (ℕ → ℂ) × ℂ → ℂ) (hF : Continuous F) :
    ∃ B, 0 ≤ B ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ Q y : ℂ, ‖Q‖ ≤ R → ‖y‖ ≤ R → ∀ v : ℕ → ℂ, (∀ i, ‖v i‖ ≤ M) →
      ∀ g : ℂ, ‖g‖ ≤ G → ‖F (h, Q, y, v, g)‖ ≤ B := by
  have hK : IsCompact ((Icc (0:ℝ) 1) ×ˢ closedBall (0:ℂ) R ×ˢ closedBall (0:ℂ) R ×ˢ
      (Set.pi univ fun _ : ℕ => closedBall (0:ℂ) M) ×ˢ closedBall (0:ℂ) G) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun h hh Q y hQ hy v hv g hg =>
    (hB (h, Q, y, v, g) ⟨hh, by simpa using hQ, by simpa using hy, fun i _ => by simpa using hv i,
      by simpa using hg⟩).trans (le_max_left _ _)⟩

/-- `(γ/g - 1)/h²` as a polynomial in `y = g²`. -/
def Np (h : ℝ) (v : ℕ → ℂ) (y : ℂ) : ℂ := y^2*v 2/8 + 5*y^3*v 1^2/32 + h^2*(y^3*v 4/32
  + 7*y^4*v 1*v 3/32 + 21*y^4*v 2^2/128 + 231*y^5*v 1^2*v 2/256 + 1155*y^6*v 1^4/2048)

/-- Its difference quotient. -/
def Dp (h : ℝ) (v : ℕ → ℂ) (y w : ℂ) : ℂ := (y+w)*v 2/8 + 5*(y^2+y*w+w^2)*v 1^2/32
  + h^2*((y^2+y*w+w^2)*v 4/32 + 7*(y^3+y^2*w+y*w^2+w^3)*v 1*v 3/32
  + 21*(y^3+y^2*w+y*w^2+w^3)*v 2^2/128 + 231*(y^4+y^3*w+y^2*w^2+y*w^3+w^4)*v 1^2*v 2/256
  + 1155*(y^5+y^4*w+y^3*w^2+y^2*w^3+y*w^4+w^5)*v 1^4/2048)

theorem Np_sub (h : ℝ) (v : ℕ → ℂ) (y w : ℂ) : Np h v y - Np h v w = (y - w) * Dp h v y w := by
  rw [Np, Np, Dp]; ring

theorem G0_eq_mul (h : ℝ) (v : ℕ → ℂ) (g : ℂ) : G0 h v g = g * (1 + h^2 * Np h v (g^2)) := by
  rw [G0, b0, c0, Np]; ring

theorem conj_Np (h : ℝ) (V : ℝ → ℝ) (x : ℝ) (y : ℂ) :
    conj (Np h (jet6 V x) y) = Np h (jet6 V x) (conj y) := by
  have hj (i : ℕ) : conj (jet6 V x i) = jet6 V x i := by
    rw [jet6]; split_ifs
    · rw [jet, conj_ofReal]
    · simp
  simp only [Np, map_add, map_mul, map_div₀, map_pow, conj_ofReal, Complex.conj_ofNat, hj]

/-- **The approximate diagonal, uniformly.** -/
theorem exists_appr {M v0 v1 r : ℝ} (hv0 : 0 < v0) (hv1 : 2 * v1 ≤ r) (hr : 0 < r) :
    ∃ c₁ c' C K h0, 0 < c₁ ∧ 0 < c' ∧ 0 ≤ C ∧ 0 ≤ K ∧ 0 < h0 ∧ h0 ≤ 1 ∧ ∀ V, Pot1 M v0 v1 V →
      ∀ h, 0 < h → h < h0 → ∀ z : ℂ, ‖z + r‖ = r → z ≠ 0 → ∃ q : ℝ → ℂ, (∀ x, ‖q x‖ ≤ K * h^6) ∧
        Appr h (c₁ * ‖z‖) c' C V z (fun x => G0 h (jet V x) (g0 z (V x)))
          (fun x => G1 h (jet V x) (g0 z (V x))) (fun x => G2 h (jet V x) (g0 z (V x))) q := by
  obtain ⟨c₀, hc₀, hre⟩ := re_sqrt_circle hr hv0
  set R := max (3*r) v0⁻¹ with hR
  have hR0 : 0 < R := lt_max_of_lt_left (by positivity)
  set G := (√v0)⁻¹ with hG
  have hG0 : 0 < G := inv_pos.2 (Real.sqrt_pos.2 hv0)
  set M' := max M 0 with hM'
  obtain ⟨Bb, hBb, bb⟩ := exists_bound_jet M' G R (fun p => b0 p.2.2.2.1 p.2.2.2.2)
    (by unfold b0; fun_prop)
  obtain ⟨Bc, hBc, bc⟩ := exists_bound_jet M' G R (fun p => c0 p.2.2.2.1 p.2.2.2.2)
    (by unfold c0; fun_prop)
  obtain ⟨B1, hB1, b1'⟩ := exists_bound_jet M' G R (fun p => G1 p.1 p.2.2.2.1 p.2.2.2.2)
    (by unfold G1 b1 c1; fun_prop)
  obtain ⟨B2, hB2, b2'⟩ := exists_bound_jet M' G R (fun p => G2 p.1 p.2.2.2.1 p.2.2.2.2)
    (by unfold G2 b2 c2; fun_prop)
  obtain ⟨Br, hBr, br⟩ := exists_bound_jet M' G R (fun p => Rem p.1 p.2.1 p.2.2.2.1 p.2.2.2.2)
    (by unfold Rem b0 b1 b2 c0 c1 c2; fun_prop)
  obtain ⟨Bn, hBn, bn⟩ := exists_bound_jet M' G R (fun p => Np p.1 p.2.2.2.1 p.2.2.1)
    (by unfold Np; fun_prop)
  obtain ⟨Bd, hBd, bd⟩ := exists_bound_jet M' G R (fun p => Dp p.1 p.2.2.2.1 p.2.2.1 (p.2.1))
    (by unfold Dp; fun_prop)
  set g₁ := (√(3*r))⁻¹ with hg₁
  have hg₁0 : 0 < g₁ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  set H := min 1 (min (1/(2*(Bn+1))) (c₀ * v0^2 / (4 * (√(3*r) * Bd + 1)))) with hH
  have hH0 : 0 < H := by positivity
  refine ⟨c₀/9, g₁/2, G + Bb + Bc + B1 + B2, Br / (g₁/2)^2, √H, by positivity, by positivity,
    by positivity, by positivity, Real.sqrt_pos.2 hH0, ?_, ?_⟩
  · exact (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq Real.sqrt_one
  intro V hV h hh hlt z hz hz0
  have hh2 : h^2 < H := by rwa [← Real.lt_sqrt hh.le]
  have hh1 : h ≤ 1 := by
    have : h^2 < 1 := hh2.trans_le (min_le_left _ _)
    nlinarith
  have hI : h ∈ Icc (0:ℝ) 1 := ⟨hh.le, hh1⟩
  have hN1 : h^2 * Bn ≤ 1/2 := by
    have a1 : h^2 ≤ 1/(2*(Bn+1)) := hh2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc h^2 * Bn ≤ 1/(2*(Bn+1)) * (Bn+1) := by gcongr; linarith
      _ = 1/2 := by field_simp
  have hN2 : √(3*r) * (h^2 * (Bd / v0^2)) ≤ c₀/4 := by
    have a1 : h^2 ≤ c₀ * v0^2 / (4 * (√(3*r) * Bd + 1)) :=
      hh2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc √(3*r) * (h^2 * (Bd / v0^2)) = h^2 * (√(3*r) * Bd) / v0^2 := by ring
      _ ≤ (c₀ * v0^2 / (4 * (√(3*r) * Bd + 1))) * (√(3*r) * Bd + 1) / v0^2 := by gcongr; linarith
      _ = c₀/4 := by field_simp
  have hv0r (x) : 0 < V x := hv0.trans_le (hV.lower x)
  have hvr (x) : V x ≤ r/2 := (hV.upper x).trans (by linarith)
  have hsl (x) : -(V x : ℂ) - z ∈ slitPlane := slit_circle hr hz hz0 (by linarith [hvr x])
  have hQn (x) := norm_add_circle hr hz (hv0r x) (by linarith [hvr x])
  have hQ1 (x) : v0 ≤ ‖-(V x : ℂ) - z‖ := (hV.lower x).trans (hQn x).1
  have hQ2 (x) : ‖-(V x : ℂ) - z‖ ≤ 3*r := (hQn x).2.trans (by linarith [hvr x])
  -- the size of `g`
  have hgn (x) : ‖g0 z (V x)‖ = (√‖-(V x : ℂ) - z‖)⁻¹ := by
    have h1 : ‖g0 z (V x)‖^2 = ‖-(V x : ℂ) - z‖⁻¹ := by
      have := congrArg norm (g0_sq (slitPlane_ne_zero (hsl x)))
      rw [norm_mul, norm_pow, norm_one] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [← Real.sqrt_inv, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have hgG (x) : ‖g0 z (V x)‖ ≤ G := by
    rw [hgn]; exact inv_anti₀ (Real.sqrt_pos.2 hv0) (Real.sqrt_le_sqrt (hQ1 x))
  have hgg (x) : g₁ ≤ ‖g0 z (V x)‖ := by
    rw [hgn]
    exact inv_anti₀ (Real.sqrt_pos.2 (hv0.trans_le (hQ1 x))) (Real.sqrt_le_sqrt (hQ2 x))
  have hj (x) (i) : ‖jet6 V x i‖ ≤ M' := by
    rw [jet6]; split_ifs with h
    · rw [jet, norm_real, Real.norm_eq_abs]; exact (hV.bound i h.2 x).trans (le_max_left _ _)
    · simp [hM']
  have hQR (x) : ‖-(V x : ℂ) - z‖ ≤ R := (hQ2 x).trans (le_max_left _ _)
  have hy (x) : ‖g0 z (V x)^2‖ ≤ R := by
    refine le_trans ?_ (le_max_right _ _)
    rw [norm_pow, hgn, inv_pow, Real.sq_sqrt (norm_nonneg _)]
    exact inv_anti₀ hv0 (hQ1 x)
  have hyc (x) : ‖conj (g0 z (V x)^2)‖ ≤ R := by rw [norm_conj]; exact hy x
  -- the factor `N`
  set N : ℝ → ℂ := fun x => 1 + h^2 * Np h (jet6 V x) (g0 z (V x)^2) with hN
  have hNb (x) : ‖h^2 * Np h (jet6 V x) (g0 z (V x)^2)‖ ≤ 1/2 := by
    have := bn h hI 0 (g0 z (V x)^2) (by simpa using hR0.le) (hy x) (jet6 V x) (hj x)
      (g0 z (V x)) (hgG x)
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left this (sq_nonneg h)).trans hN1
  have hNl (x) : 1/2 ≤ ‖N x‖ := by
    have := norm_sub_norm_le (1:ℂ) (-(h^2 * Np h (jet6 V x) (g0 z (V x)^2)))
    rw [norm_neg, sub_neg_eq_add, norm_one] at this
    linarith [hNb x]
  have hNu (x) : ‖N x‖ ≤ 3/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; linarith [hNb x]
  have hγ (x) : G0 h (jet V x) (g0 z (V x)) = g0 z (V x) * N x := by rw [G0_jet6, G0_eq_mul]
  have hγl (x) : g₁/2 ≤ ‖G0 h (jet V x) (g0 z (V x))‖ := by
    rw [hγ, norm_mul]
    calc g₁/2 = g₁ * (1/2) := by ring
      _ ≤ _ := mul_le_mul (hgg x) (hNl x) (by norm_num) (norm_nonneg _)
  -- the real part
  have hκ (x) : (g0 z (V x))⁻¹ = (-(V x : ℂ) - z) ^ ((1/2 : ℝ) : ℂ) := by
    rw [g0, cpow_neg, inv_inv]; norm_num
  have hRe (x) : c₀/9 * ‖z‖ ≤ ((G0 h (jet V x) (g0 z (V x)))⁻¹).re := by
    set κ := (g0 z (V x))⁻¹ with hκd
    have k1 : c₀ * ‖z‖ ≤ κ.re := by
      rw [hκd, hκ]; exact hre z hz (V x) (hV.lower x) (by linarith [hvr x])
    have k2 : ‖κ‖ ≤ √(3*r) := by
      rw [hκd, norm_inv, hgn, inv_inv]; exact Real.sqrt_le_sqrt (hQ2 x)
    have k3 : (N x).re = 1 + (h^2 * Np h (jet6 V x) (g0 z (V x)^2)).re := by rw [hN]; simp
    have k4 : 1/2 ≤ (N x).re := by
      have := (abs_le.1 ((abs_re_le_norm _).trans (hNb x))).1
      rw [k3]; linarith
    have k5 : |(N x).im| ≤ h^2 * (Bd / v0^2) * ‖z‖ := by
      set y := g0 z (V x)^2 with hyd
      have e1 : ((N x).im : ℂ) * (2 * I) = h^2 * ((y - conj y) * Dp h (jet6 V x) y (conj y)) := by
        rw [← Np_sub, ← conj_Np, mul_sub, mul_comm (((N x).im : ℂ)), ← ofReal_ofNat]
        have : N x - conj (N x) = ((2 * (N x).im : ℝ) : ℂ) * I := sub_conj _
        have h2 : N x - conj (N x) = h^2 * Np h (jet6 V x) y - h^2 * conj (Np h (jet6 V x) y) := by
          rw [hN]; simp only [map_add, map_one, map_mul, map_pow, conj_ofReal]; ring
        rw [← h2, this]; push_cast; ring
      have e2 : y - conj y = ((2 * y.im : ℝ) : ℂ) * I := sub_conj _
      have e3 : |y.im| ≤ ‖z‖ / v0^2 := by
        have a1 : y = (-(V x : ℂ) - z)⁻¹ := by
          have := g0_sq (slitPlane_ne_zero (hsl x))
          exact eq_inv_of_mul_eq_one_right this
        have a2 : (-(V x : ℂ) - z).im = -z.im := by simp
        rw [a1, inv_im, a2, neg_neg, abs_div, normSq_eq_norm_sq,
          abs_of_nonneg (sq_nonneg ‖-(V x : ℂ) - z‖)]
        have := hQ1 x
        gcongr
        exact abs_im_le_norm z
      have e4 := bd h hI (conj y) y (hyc x) (hy x) (jet6 V x) (hj x) (g0 z (V x)) (hgG x)
      have e5 := congrArg norm e1
      rw [e2, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real,
        norm_pow, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh,
        abs_mul, Complex.norm_ofNat] at e5
      have e6 : |(2:ℝ)| = 2 := by norm_num
      rw [e6] at e5
      have e7 : |(N x).im| = h^2 * (|y.im| * ‖Dp h (jet6 V x) y (conj y)‖) := by linarith
      rw [e7]
      calc _ ≤ h^2 * ((‖z‖ / v0^2) * Bd) := by gcongr
        _ = _ := by ring
    have k6 : (G0 h (jet V x) (g0 z (V x)))⁻¹.re =
        (κ.re * (N x).re + κ.im * (N x).im) / ‖N x‖^2 := by
      rw [hγ, mul_inv, ← hκd, mul_re, inv_re (N x), inv_im (N x), normSq_eq_norm_sq]; ring
    have k7 : c₀/4 * ‖z‖ ≤ κ.re * (N x).re + κ.im * (N x).im := by
      have b1 : c₀ * ‖z‖ * (1/2) ≤ κ.re * (N x).re :=
        mul_le_mul k1 k4 (by norm_num) (le_trans (by positivity) k1)
      have b2 : |κ.im * (N x).im| ≤ c₀/4 * ‖z‖ := by
        rw [abs_mul]
        calc _ ≤ √(3*r) * (h^2 * (Bd / v0^2) * ‖z‖) :=
              mul_le_mul ((abs_im_le_norm _).trans k2) k5 (abs_nonneg _) (by positivity)
          _ = √(3*r) * (h^2 * (Bd / v0^2)) * ‖z‖ := by ring
          _ ≤ _ := by gcongr
      linarith [(abs_le.1 b2).1]
    have hNp : 0 < ‖N x‖ := lt_of_lt_of_le (by norm_num) (hNl x)
    rw [k6, le_div_iff₀ (by positivity)]
    calc c₀/9 * ‖z‖ * ‖N x‖^2 ≤ c₀/9 * ‖z‖ * (3/2)^2 := by gcongr; exact hNu x
      _ = c₀/4 * ‖z‖ := by ring
      _ ≤ _ := k7
  -- continuity
  have hV6 : ContDiff ℝ 6 V := hV.smooth.of_le (by norm_cast)
  have cj (i) : Continuous fun x => jet V x i :=
    continuous_ofReal.comp (hV.smooth.continuous_iteratedDeriv i (by simp))
  have cg : Continuous fun x => g0 z (V x) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_gx hV6 (hsl x)).continuousAt
  have D : Dat h (c₀/9 * ‖z‖) (g₁/2) (G + Bb + Bc + B1 + B2)
      (fun x => G0 h (jet V x) (g0 z (V x))) (fun x => G1 h (jet V x) (g0 z (V x)))
      (fun x => G2 h (jet V x) (g0 z (V x))) :=
    { h_pos := hh
      β_pos := by have := norm_pos_iff.2 hz0; positivity
      c_pos := by positivity
      d1 := fun x => hasDerivAt_G0 h hV6 (hsl x)
      d2 := fun x => hasDerivAt_G1 h hV6 (hsl x)
      cont := by
        have h1 := cj 1; have h2 := cj 2; have h3 := cj 3; have h4 := cj 4
        have h5 := cj 5; have h6 := cj 6
        unfold G2 b2 c2; fun_prop
      lower := hγl
      upper := fun x => by
        have a1 := bb h hI 0 0 (by simpa using hR0.le) (by simpa using hR0.le) (jet6 V x) (hj x)
          (g0 z (V x)) (hgG x)
        have a2 := bc h hI 0 0 (by simpa using hR0.le) (by simpa using hR0.le) (jet6 V x) (hj x)
          (g0 z (V x)) (hgG x)
        simp only at a1 a2
        rw [G0_jet6, G0]
        have p2 : h^2 ≤ 1 := pow_le_one₀ hh.le hh1
        have p4 : h^4 ≤ 1 := pow_le_one₀ hh.le hh1
        have s1 : ‖(h:ℂ)^2 * b0 (jet6 V x) (g0 z (V x))‖ ≤ Bb := by
          rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hh]
          calc _ ≤ 1 * Bb := by gcongr
            _ = _ := one_mul _
        have s2 : ‖(h:ℂ)^4 * c0 (jet6 V x) (g0 z (V x))‖ ≤ Bc := by
          rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hh]
          calc _ ≤ 1 * Bc := by gcongr
            _ = _ := one_mul _
        have s3 := norm_add_le (g0 z (V x) + (h:ℂ)^2 * b0 (jet6 V x) (g0 z (V x)))
          ((h:ℂ)^4 * c0 (jet6 V x) (g0 z (V x)))
        have s4 := norm_add_le (g0 z (V x)) ((h:ℂ)^2 * b0 (jet6 V x) (g0 z (V x)))
        have s5 := hgG x
        linarith
      upper1 := fun x => by
        have a1 := b1' h hI 0 0 (by simpa using hR0.le) (by simpa using hR0.le) (jet6 V x) (hj x)
          (g0 z (V x)) (hgG x)
        rw [G1_jet6]; exact a1.trans (by linarith)
      upper2 := fun x => by
        have a1 := b2' h hI 0 0 (by simpa using hR0.le) (by simpa using hR0.le) (jet6 V x) (hj x)
          (g0 z (V x)) (hgG x)
        rw [G2_jet6]; exact a1.trans (by linarith)
      re := hRe }
  refine ⟨fun x => QN h (fun x => G0 h (jet V x) (g0 z (V x)))
    (fun x => G1 h (jet V x) (g0 z (V x)))
    (fun x => G2 h (jet V x) (g0 z (V x))) x - (-(V x : ℂ) - z), ?_, D, ?_, ?_, fun x => by ring⟩
  all_goals
    have hq (x : ℝ) : ‖QN h (fun x => G0 h (jet V x) (g0 z (V x)))
        (fun x => G1 h (jet V x) (g0 z (V x))) (fun x => G2 h (jet V x) (g0 z (V x))) x -
          (-(V x : ℂ) - z)‖ ≤ Br / (g₁/2)^2 * h^6 := by
      have a1 := defect h (-(V x : ℂ) - z) (jet V x) (g0 z (V x))
        (g0_sq (slitPlane_ne_zero (hsl x)))
      have a2 := br h hI (-(V x : ℂ) - z) 0 (hQR x) (by simpa using hR0.le) (jet6 V x) (hj x)
        (g0 z (V x)) (hgG x)
      have a3 := D.ne_zero x
      have a4 : QN h (fun x => G0 h (jet V x) (g0 z (V x)))
          (fun x => G1 h (jet V x) (g0 z (V x))) (fun x => G2 h (jet V x) (g0 z (V x))) x -
          (-(V x : ℂ) - z) = (h:ℂ)^6 * Rem h (-(V x : ℂ) - z) (jet V x) (g0 z (V x)) /
            G0 h (jet V x) (g0 z (V x))^2 := by
        rw [← a1, QN]; field_simp
      have a5 : Rem h (-(V x : ℂ) - z) (jet V x) (g0 z (V x)) =
          Rem h (-(V x : ℂ) - z) (jet6 V x) (g0 z (V x)) := by
        simp [Rem, b0, b1, b2, c0, c1, c2, jet6]
      rw [a4, a5, norm_div, norm_mul, norm_pow, norm_pow, norm_real, Real.norm_eq_abs,
        abs_of_pos hh]
      have a6 := hγl x
      calc _ ≤ h^6 * Br / (g₁/2)^2 := by gcongr
        _ = _ := by ring
  · exact hq
  · exact D.continuous_QN.sub
      (((continuous_ofReal.comp hV.smooth.continuous).neg).sub continuous_const)
  · exact ⟨_, hq⟩

end NextOrder.Fourth.OV
