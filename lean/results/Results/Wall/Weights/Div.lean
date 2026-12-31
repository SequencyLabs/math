import Results.Wall.Weights.Field

/-! The bound of `Σ ∂(G ∂ div 𝖷)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {n : ℕ} {ρ : ℝ} {w y : Pos (n + 2)}

/-- The `x`-block of `carX`. -/
theorem carX_zero (y : Pos (n + 2)) (a : Fin 3) :
    carX ρ y 0 a = -y 0 a + rx y ^ 1 * (mm ρ y * y 0 a) := by
  simp only [carX, Fin.cons_zero, qq, rx, mm]
  change -(1 - ‖y 0‖ / ell ρ y) * y 0 a = _
  ring

/-- The other blocks of `carX`. -/
theorem carX_succ (y : Pos (n + 2)) (k : Fin (n + 1)) (a : Fin 3) :
    carX ρ y k.succ a = om k * (rx y ^ 2 * (mm ρ y ^ 1 * pd (ell ρ) k.succ a y)
      - rx y ^ 3 * (mm ρ y ^ 2 * pd (ell ρ) k.succ a y)) := by
  simp only [carX, Fin.cons_succ, qq, rx, mm, om]
  ring

/-- Differentiability of the `x`-block. -/
theorem carX_zero_diff (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (a : Fin 3) :
    DifferentiableAt ℝ (fun y => carX ρ y 0 a) w := by
  simp only [carX_zero]
  exact (coord_diff a).neg.add
    (((rx_diff hw.2).pow 1).mul ((mm_diff hρ hw.1).mul (coord_diff a)))

/-- Differentiability of the derivative of `ℓ`. -/
theorem pd_ell_diff (hρ : 0 < ρ) (j : Fin (n + 2)) (a : Fin 3) (w : Pos (n + 2)) :
    DifferentiableAt ℝ (pd (ell ρ) j a) w :=
  diffAt isOpen_univ (pd_smoothOn isOpen_univ (ell_cd hρ).contDiffOn j a) (Set.mem_univ _)

/-- Differentiability of the other blocks. -/
theorem carX_succ_diff (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (k : Fin (n + 1)) (a : Fin 3) :
    DifferentiableAt ℝ (fun y => carX ρ y k.succ a) w := by
  simp only [carX_succ]
  have m1 := mm_diff hρ hw.1
  have h := pd_ell_diff hρ k.succ a w
  exact ((((rx_diff hw.2).pow 2).mul ((m1.pow 1).mul h)).sub
    (((rx_diff hw.2).pow 3).mul ((m1.pow 2).mul h))).const_mul _

/-- Differentiability of all components. -/
theorem carX_comp_diff (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) (j : Fin (n + 2)) (a : Fin 3) :
    DifferentiableAt ℝ (fun y => carX ρ y j a) w := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact carX_zero_diff hρ hw a
  · exact carX_succ_diff hρ hw k a

/-- The divergence through the components. -/
theorem dvg_eq {X : Pos (n + 2) → Pos (n + 2)}
    (h : ∀ j a, DifferentiableAt ℝ (fun y => X y j a) w) :
    dvg X w = ∑ j, ∑ a, pd (fun y => X y j a) j a w := by
  have dj : ∀ j, DifferentiableAt ℝ (fun y => X y j) w := fun j =>
    (differentiableAt_euclidean (𝕜 := ℝ)).2 fun a => h j a
  have dX : DifferentiableAt ℝ X w := differentiableAt_pi.2 dj
  unfold dvg
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) j)).hasFDerivAt.comp w
      dX.hasFDerivAt
  rw [pd_of (F := fun y => X y j a) h2]
  rfl

/-- The coefficients of `|x|`, `|x|²`, `|x|³` in `div 𝖷`. -/
def H1 (ρ : ℝ) {n : ℕ} (y : Pos (n + 2)) : ℝ := 4 * mm ρ y ^ 1

/-- The coefficient of `|x|²`. -/
def H2 (ρ : ℝ) {n : ℕ} (y : Pos (n + 2)) : ℝ :=
  lapw (ell ρ) y * mm ρ y ^ 1 + (-1) * (grw (ell ρ) (ell ρ) y * mm ρ y ^ 2)

/-- The coefficient of `|x|³`. -/
def H3 (ρ : ℝ) {n : ℕ} (y : Pos (n + 2)) : ℝ :=
  (-1) * (lapw (ell ρ) y * mm ρ y ^ 2) + 2 * (grw (ell ρ) (ell ρ) y * mm ρ y ^ 3)

/-- `div 𝖷 = -3 + |x| H₁ + |x|² H₂ + |x|³ H₃`. -/
theorem dvg_carX (hρ : 0 < ρ) (hw : w ∈ Vpos ρ n) :
    dvg (carX ρ) w
      = -3 + rx w ^ 1 * H1 ρ w + rx w ^ 2 * H2 ρ w + rx w ^ 3 * H3 ρ w := by
  rw [dvg_eq (carX_comp_diff hρ hw), Fin.sum_univ_succ]
  have m1 := mm_diff hρ hw.1
  have X : (∑ a, pd (fun y => carX ρ y 0 a) 0 a w) = -3 + 4 * (rx w * mm ρ w) := by
    have hr : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.2 hw.2
    have t : ∀ a : Fin 3, pd (fun y => carX ρ y 0 a) 0 a w
        = -1 + rx w * mm ρ w + w 0 a ^ 2 / ‖w 0‖ * mm ρ w := by
      intro a
      have m0 : pd (mm ρ) 0 a w = 0 := by
        rw [pd_mm hρ hw.1, pd_ell_zero hρ]
        ring
      simp only [carX_zero]
      rw [pd_add (F := fun y => -y 0 a) (coord_diff a).fun_neg
          (((rx_diff hw.2).fun_pow 1).fun_mul (m1.fun_mul (coord_diff a))),
        pd_neg, pd_coord, ite_eq_left rfl,
        pd_mul (F := fun y => rx y ^ 1) ((rx_diff hw.2).fun_pow 1) (m1.fun_mul (coord_diff a)),
        pd_pow 1 (rx_diff hw.2), pd_rx_zero hw.2, pd_mul m1 (coord_diff a), m0, pd_coord,
        ite_eq_left rfl]
      push_cast
      ring
    have sq : (∑ a, w 0 a ^ 2) = ‖w 0‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
    rw [Fin.sum_univ_three] at sq
    have key : w 0 0 ^ 2 / ‖w 0‖ + w 0 1 ^ 2 / ‖w 0‖ + w 0 2 ^ 2 / ‖w 0‖ = rx w := by
      rw [← add_div, ← add_div, sq, rx]
      field_simp
    have key' := congrArg (· * mm ρ w) key
    simp only [add_mul] at key'
    simp only [t, Fin.sum_univ_three]
    linear_combination key'
  have Z : ∀ k : Fin (n + 1), (∑ a, pd (fun y => carX ρ y k.succ a) k.succ a w)
      = om k * ∑ a, (rx w ^ 2 * (mm ρ w * pd (pd (ell ρ) k.succ a) k.succ a w
          - mm ρ w ^ 2 * pd (ell ρ) k.succ a w ^ 2)
        - rx w ^ 3 * (mm ρ w ^ 2 * pd (pd (ell ρ) k.succ a) k.succ a w
          - 2 * mm ρ w ^ 3 * pd (ell ρ) k.succ a w ^ 2)) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := pd_ell_diff hρ k.succ a w
    have d1 : DifferentiableAt ℝ (fun y => mm ρ y ^ 1 * pd (ell ρ) k.succ a y) w :=
      (m1.fun_pow 1).fun_mul h
    have d2 : DifferentiableAt ℝ (fun y => mm ρ y ^ 2 * pd (ell ρ) k.succ a y) w :=
      (m1.fun_pow 2).fun_mul h
    have e1 := ((rx_diff hw.2).fun_pow 2).fun_mul d1
    have e2 := ((rx_diff hw.2).fun_pow 3).fun_mul d2
    simp only [carX_succ]
    rw [pd_const_mul (F := fun y => rx y ^ 2 * (mm ρ y ^ 1 * pd (ell ρ) k.succ a y)
        - rx y ^ 3 * (mm ρ y ^ 2 * pd (ell ρ) k.succ a y)) _ (e1.fun_sub e2), pd_sub e1 e2,
      pd_rpow_succ hw.2 d1, pd_rpow_succ hw.2 d2, pd_mul (m1.fun_pow 1) h,
      pd_mul (m1.fun_pow 2) h, pd_mpow hρ hw.1 _ _ 0, pd_mpow hρ hw.1 _ _ 1]
    push_cast
    ring
  have hl : lapw (ell ρ) w = ∑ k : Fin (n + 1), om k * ∑ a, pd (pd (ell ρ) k.succ a) k.succ a w :=
    rfl
  have hg : grw (ell ρ) (ell ρ) w = ∑ k : Fin (n + 1), om k * ∑ a, pd (ell ρ) k.succ a w ^ 2 := by
    unfold grw
    simp only [sq]
  have S : (∑ k : Fin (n + 1), ∑ a, pd (fun y => carX ρ y k.succ a) k.succ a w)
      = rx w ^ 2 * (mm ρ w * lapw (ell ρ) w - mm ρ w ^ 2 * grw (ell ρ) (ell ρ) w)
        - rx w ^ 3 * (mm ρ w ^ 2 * lapw (ell ρ) w - 2 * mm ρ w ^ 3 * grw (ell ρ) (ell ρ) w) := by
    simp only [Z]
    rw [hl, hg]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.sum_univ_three]
    ring
  rw [X, S]
  unfold H1 H2 H3
  ring

/-! ### The estimate -/

/-- A monomial `q^(i+1) r^(j+1) u` with `|u| ≤ B N` is at most `B q r N`. -/
theorem mono1 {q r N u B : ℝ} (i j : ℕ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : |u| ≤ B * N) : |q ^ (i + 1) * r ^ (j + 1) * u| ≤ B * (q * r * N) := by
  have h1 : q ^ (i + 1) ≤ q := by
    rw [pow_succ]; exact mul_le_of_le_one_left hq (pow_le_one₀ hq hq1)
  have h2 : r ^ (j + 1) ≤ r := by
    rw [pow_succ]; exact mul_le_of_le_one_left hr (pow_le_one₀ hr hr1)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hq _) (pow_nonneg hr _))]
  refine (mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hr _) hq) h (abs_nonneg _)
    (mul_nonneg hq hr)).trans_eq ?_
  ring

/-- A monomial `q^(i+1) r^j u` with `|u| ≤ B` is at most `B q`. -/
theorem mono0 {q r u B : ℝ} (i j : ℕ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : |u| ≤ B) : |q ^ (i + 1) * r ^ j * u| ≤ B * q := by
  have h1 : q ^ (i + 1) ≤ q := by
    rw [pow_succ]; exact mul_le_of_le_one_left hq (pow_le_one₀ hq hq1)
  have h2 : r ^ j ≤ 1 := pow_le_one₀ hr hr1
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hq _) (pow_nonneg hr _))]
  refine (mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hr _) hq) h (abs_nonneg _)
    (mul_nonneg hq zero_le_one)).trans_eq ?_
  ring

/-- A monomial `q^(i+2) r^(j+2) Λ²` is at most `B² q² r² N²`. -/
theorem mono2 {q r N u B : ℝ} (i j : ℕ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : |u| ≤ B * N) : |q ^ (i + 2) * r ^ (j + 2) * u ^ 2| ≤ B ^ 2 * (q ^ 2 * r ^ 2 * N ^ 2) := by
  have h1 : q ^ (i + 2) ≤ q ^ 2 := pow_le_pow_of_le_one hq hq1 (by omega)
  have h2 : r ^ (j + 2) ≤ r ^ 2 := pow_le_pow_of_le_one hr hr1 (by omega)
  have h3 : u ^ 2 ≤ (B * N) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq _) (pow_nonneg hr _)) (sq_nonneg u))]
  refine (mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hr _) (sq_nonneg q)) h3 (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
  ring

/-- The pointwise estimate of the fourth-order expression, in real numbers. -/
theorem real_c {r m N B Λ Λ₂ K L₂ M L : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hm : 0 ≤ m)
    (hq1 : r * m ≤ 1) (hB : 0 ≤ B) (hN : 1 ≤ N)
    (hΛ : |Λ| ≤ B * N) (hΛ₂ : |Λ₂| ≤ B * N) (hK : |K| ≤ B * N) (hL₂ : |L₂| ≤ B * N)
    (hM : |M| ≤ B) (hL0 : 0 ≤ L) (hL : L ≤ B) :
    |4 * r * (4 * m) + 10 * r ^ 2 * (Λ * m - L * m ^ 2) + 18 * r ^ 3 * (-(Λ * m ^ 2) + 2
        * L * m ^ 3)
      + r ^ 3 * (4 * (2 * (L * m ^ 3) - Λ * m ^ 2))
      + r ^ 4 * (Λ₂ * m - 2 * (m ^ 2 * K) - Λ ^ 2 * m ^ 2 + 2 * Λ * L * m ^ 3
          - (L₂ * m ^ 2 - 4 * (m ^ 3 * M) - 2 * L * Λ * m ^ 3 + 6 * L ^ 2 * m ^ 4))
      + r ^ 5 * (-(Λ₂ * m ^ 2 - 4 * (m ^ 3 * K) - 2 * Λ ^ 2 * m ^ 3 + 6 * Λ * L * m ^ 4)
          + 2 * (L₂ * m ^ 3 - 6 * (m ^ 4 * M) - 3 * Λ * L * m ^ 4 + 12 * L ^ 2 * m ^ 5))|
      ≤ (16 + 200 * B + 200 * B ^ 2)
        * (r * m + r * m * r * N + (r * m) ^ 2 * r ^ 2 * N ^ 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = r * m := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ mul_nonneg hr hm
  have hq1' : q ≤ 1 := hq ▸ hq1
  rw [← hq]
  have e : 4 * r * (4 * m) + 10 * r ^ 2 * (Λ * m - L * m ^ 2)
      + 18 * r ^ 3 * (-(Λ * m ^ 2) + 2 * L * m ^ 3)
      + r ^ 3 * (4 * (2 * (L * m ^ 3) - Λ * m ^ 2))
      + r ^ 4 * (Λ₂ * m - 2 * (m ^ 2 * K) - Λ ^ 2 * m ^ 2 + 2 * Λ * L * m ^ 3
          - (L₂ * m ^ 2 - 4 * (m ^ 3 * M) - 2 * L * Λ * m ^ 3 + 6 * L ^ 2 * m ^ 4))
      + r ^ 5 * (-(Λ₂ * m ^ 2 - 4 * (m ^ 3 * K) - 2 * Λ ^ 2 * m ^ 3 + 6 * Λ * L * m ^ 4)
          + 2 * (L₂ * m ^ 3 - 6 * (m ^ 4 * M) - 3 * Λ * L * m ^ 4 + 12 * L ^ 2 * m ^ 5))
      = 16 * q
        + 10 * (q ^ (0 + 1) * r ^ (0 + 1) * Λ) - 10 * (q ^ (1 + 1) * r ^ 0 * L)
        - 22 * (q ^ (1 + 1) * r ^ (0 + 1) * Λ) + 44 * (q ^ (2 + 1) * r ^ 0 * L)
        + q ^ (0 + 1) * r ^ (2 + 1) * Λ₂ - 2 * (q ^ (1 + 1) * r ^ (1 + 1) * K)
        - q ^ (0 + 2) * r ^ (0 + 2) * Λ ^ 2
        + 4 * (q ^ (2 + 1) * r ^ (0 + 1) * (Λ * L))
        - q ^ (1 + 1) * r ^ (1 + 1) * L₂ + 4 * (q ^ (2 + 1) * r ^ (0 + 1) * M)
        - 6 * (q ^ (3 + 1) * r ^ 0 * L ^ 2)
        - q ^ (1 + 1) * r ^ (2 + 1) * Λ₂ + 4 * (q ^ (2 + 1) * r ^ (1 + 1) * K)
        + 2 * (q ^ (1 + 2) * r ^ (0 + 2) * Λ ^ 2)
        - 12 * (q ^ (3 + 1) * r ^ (0 + 1) * (Λ * L))
        + 2 * (q ^ (2 + 1) * r ^ (1 + 1) * L₂) - 12 * (q ^ (3 + 1) * r ^ (0 + 1) * M)
        + 24 * (q ^ (4 + 1) * r ^ 0 * L ^ 2) := by
    rw [hq]; ring
  rw [e]
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have aL : |L| ≤ B := by rwa [abs_of_nonneg hL0]
  have aLL : |L ^ 2| ≤ B ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hL0 hL 2
  have aLΛ : |Λ * L| ≤ B ^ 2 * N := by
    rw [abs_mul]
    refine (mul_le_mul hΛ aL (abs_nonneg _) (mul_nonneg hB hN0)).trans_eq ?_
    ring
  have aM : |M| ≤ B * N := hM.trans (le_mul_of_one_le_right hB hN)
  have t1 := mono1 0 0 hq0 hq1' hr hr1 hΛ
  have t2 := mono0 1 0 hq0 hq1' hr hr1 aL
  have t3 := mono1 1 0 hq0 hq1' hr hr1 hΛ
  have t4 := mono0 2 0 hq0 hq1' hr hr1 aL
  have t5 := mono1 0 2 hq0 hq1' hr hr1 hΛ₂
  have t6 := mono1 1 1 hq0 hq1' hr hr1 hK
  have t7 := mono2 0 0 hq0 hq1' hr hr1 hΛ
  have t8 := mono1 2 0 hq0 hq1' hr hr1 aLΛ
  have t9 := mono1 1 1 hq0 hq1' hr hr1 hL₂
  have t10 := mono1 2 0 hq0 hq1' hr hr1 aM
  have t11 := mono0 3 0 hq0 hq1' hr hr1 aLL
  have t12 := mono1 1 2 hq0 hq1' hr hr1 hΛ₂
  have t13 := mono1 2 1 hq0 hq1' hr hr1 hK
  have t14 := mono2 1 0 hq0 hq1' hr hr1 hΛ
  have t15 := mono1 3 0 hq0 hq1' hr hr1 aLΛ
  have t16 := mono1 2 1 hq0 hq1' hr hr1 hL₂
  have t17 := mono1 3 0 hq0 hq1' hr hr1 aM
  have t18 := mono0 4 0 hq0 hq1' hr hr1 aLL
  rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  have p1 : 0 ≤ B * q := mul_nonneg hB hq0
  have p2 : 0 ≤ B ^ 2 * q := mul_nonneg (sq_nonneg _) hq0
  have p3 : 0 ≤ B * (q * r * N) := mul_nonneg hB (mul_nonneg (mul_nonneg hq0 hr) hN0)
  have p4 : 0 ≤ B ^ 2 * (q * r * N) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hq0 hr) hN0)
  have p5 : 0 ≤ B ^ 2 * (q ^ 2 * r ^ 2 * N ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have p6 : 0 ≤ q * r * N := mul_nonneg (mul_nonneg hq0 hr) hN0
  have p7 : 0 ≤ q ^ 2 * r ^ 2 * N ^ 2 := by positivity
  have p8 : 0 ≤ B * (q ^ 2 * r ^ 2 * N ^ 2) := mul_nonneg hB p7
  have s1 : (16 + 200 * B + 200 * B ^ 2) * (q + q * r * N + q ^ 2 * r ^ 2 * N ^ 2)
      = 16 * q + 200 * (B * q) + 200 * (B ^ 2 * q) + 16 * (q * r * N) + 200 * (B * (q * r * N))
        + 200 * (B ^ 2 * (q * r * N)) + 16 * (q ^ 2 * r ^ 2 * N ^ 2)
        + 200 * (B * (q ^ 2 * r ^ 2 * N ^ 2)) + 200 * (B ^ 2 * (q ^ 2 * r ^ 2 * N ^ 2)) := by
    ring
  rw [abs_le, s1]
  constructor <;> linarith

end Results.Wall.Wts
