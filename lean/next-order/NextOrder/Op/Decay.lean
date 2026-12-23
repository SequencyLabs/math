module

public import NextOrder.Op.PointVec
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Values at a point of vectors in the weighted balls

`⟨f(hD)δ_x, u⟩` is the value at `x` of the function `f̄(hD)u`.  For `u` in the ball `c.InW n C`,
`h = ab`, it is bounded by `a^{-d/2}`, with decay in `(x-q)/a` and in `ξ`.

* `Point.integral_norm_le`: `∫ |u| ≤ A a^{d/2} C` for `u ∈ c.InW d C`;
  `Point.integral_norm_le_split`: the version with the norm of `u` in the main term.  They are
  applied to `û` at the dual centre, whose scale is `1/(2πa)`.
* `inner_pt_decay`: `|⟨f(hD)δ_x, u⟩| ≤ A C a^{-d/2} (1+|x-q|/a)^{-k} (1+|ξ|)^{-l}` for
  `u ∈ c.InW (d+k+l) C`.
* `inner_pt_interp`: `|⟨f(hD)δ_x, u⟩| ≤ A sup|f| a^{-d/2} (R^{d/2}‖u‖ + R⁻¹C)` for
  `u ∈ c.InW (d+1) C` and `R ≥ 1`.  So convergence in `L²` and bounds in the balls give convergence
  of the values.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder

variable {d : ℕ}

namespace Op

namespace Point

/-! ## The Cauchy-Schwarz inequality with a weight at the scale `a` -/

/-- `∫ w((x-q)/a) |v(x)| dx ≤ ‖w‖ a^{d/2} ‖v‖`. -/
theorem integral_weight_mul_le {w : Pos d → ℝ} (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (hw2 : Integrable fun y => w y ^ 2) {a : ℝ} (ha : 0 < a) (q : Pos d) (v : L2 d) :
    Integrable (fun x => w (a⁻¹ • (x - q)) * ‖v x‖) ∧
      ∫ x, w (a⁻¹ • (x - q)) * ‖v x‖ ≤ √(∫ y, w y ^ 2) * a ^ (d / 2 : ℝ) * ‖v‖ := by
  have hm : Measurable fun x : Pos d => w (a⁻¹ • (x - q)) := hw.comp (by fun_prop)
  have h1 : Integrable fun x => w (a⁻¹ • (x - q)) ^ 2 :=
    (hw2.comp_smul (inv_pos.2 ha).ne').comp_sub_right q
  have h2 : MemLp (fun x => w (a⁻¹ • (x - q))) 2 (volume : Measure (Pos d)) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h1
  have h3 : MemLp (fun x => ‖v x‖) 2 (volume : Measure (Pos d)) := (Lp.memLp v).norm
  refine ⟨h2.integrable_mul h3, ?_⟩
  have h4 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun x => hw0 (a⁻¹ • (x - q))) (.of_forall fun x => norm_nonneg (v x))
    (by simpa using h2) (by simpa using h3)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h4
  rw [← Kinetic.norm_sq_eq_integral, Real.sqrt_sq (norm_nonneg v)] at h4
  refine h4.trans (le_of_eq ?_)
  have h5 : ∫ x, w (a⁻¹ • (x - q)) ^ 2 = a ^ d * ∫ y, w y ^ 2 := by
    rw [integral_sub_right_eq_self (fun x => w (a⁻¹ • x) ^ 2) q]
    have h6 := Measure.integral_comp_smul_of_nonneg volume (fun y : Pos d => w y ^ 2)
      a⁻¹ (hR := (inv_pos.2 ha).le)
    rw [h6, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul]
  rw [h5, Real.sqrt_mul (by positivity), mul_comm √(a ^ d), Real.sqrt_eq_rpow (a ^ d),
    ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  congr 3
  ring

/-- The weight `(1+|y|)^{-d}`. -/
def wt (y : Pos d) : ℝ := ((1 + ‖y‖) ^ d)⁻¹

theorem wt_nonneg (y : Pos d) : 0 ≤ wt y := by unfold wt; positivity

theorem measurable_wt : Measurable (wt : Pos d → ℝ) := by unfold wt; fun_prop

theorem wt_mul (y : Pos d) : wt y * (1 + ‖y‖) ^ d = 1 :=
  inv_mul_cancel₀ (by positivity)

theorem integrable_wt_sq : Integrable fun y : Pos d => wt y ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : (fun y : Pos 0 => wt y ^ 2) = fun _ => 1 := by ext y; simp [wt]
    rw [this]
    exact continuous_const.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have h1 := integrable_one_add_norm (E := Pos d) (μ := volume) (r := ((2 * d : ℕ) : ℝ)) (by
      rw [finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast (by omega : d < 2 * d))
    refine h1.congr (.of_forall fun y => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, wt, inv_pow, ← pow_mul, mul_comm d]

/-! ## Weighted functions -/

theorem sum_pow_le {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (n : ℕ) :
    (∑ i, z i) ^ n ≤ (Fintype.card ι : ℝ) ^ n * ∑ i, z i ^ n := by
  obtain ⟨i₀, h⟩ := Finite.exists_max z
  have h1 : ∑ i, z i ≤ Fintype.card ι * z i₀ := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  calc _ ≤ (Fintype.card ι * z i₀) ^ n :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hz i) h1 n
    _ = (Fintype.card ι : ℝ) ^ n * z i₀ ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => z i ^ n)
        (fun i _ => pow_nonneg (hz i) n) (Finset.mem_univ i₀)) (by positivity)

/-- `(1+|y|)^n ≤ (d+1)^n (1 + Σ_j |y_j|^n)`. -/
theorem one_add_norm_pow_le (y : Pos d) (n : ℕ) :
    (1 + ‖y‖) ^ n ≤ (d + 1 : ℝ) ^ n * (1 + ∑ j, |y j| ^ n) := by
  have h1 := sum_pow_le (fun i : Option (Fin d) => i.elim 1 fun j => |y j|)
    (by rintro (_ | j) <;> simp) n
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, one_pow, Fintype.card_option,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h1
  exact (pow_le_pow_left₀ (by positivity) (by gcongr; exact norm_le_sum_abs y) n).trans h1

/-- For `u` in the ball of order `n`, `(1+|x-q|/a)^n |u|` is bounded by `d+1` functions of norm
`≤ C`. -/
theorem exists_ae_weight_le {c : Cen d} {n : ℕ} {C : ℝ} (hC : 0 ≤ C) {u : L2 d}
    (h : c.InW n C u) : ∃ v : Option (Fin d) → L2 d, (∀ i, ‖v i‖ ≤ C) ∧
      ∀ᵐ x, (1 + ‖c.a⁻¹ • (x - c.q)‖) ^ n * ‖u x‖ ≤ (d + 1 : ℝ) ^ n * ∑ i, ‖v i x‖ := by
  have h' : c.InW (0 + n) C u := by rwa [zero_add]
  choose v hv hv' using fun j => h'.exists_ae_pow j n
  refine ⟨fun i => i.elim u v, ?_, ?_⟩
  · rintro (_ | j)
    · exact h.norm_le hC
    · exact (hv j).norm_le hC
  · filter_upwards [ae_all_iff.2 hv'] with x hx
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
    refine (mul_le_mul_of_nonneg_right (one_add_norm_pow_le _ n) (norm_nonneg _)).trans
      (le_of_eq ?_)
    rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
    congr 3 with j
    rw [hx j, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, PiLp.smul_apply, smul_eq_mul,
      ← div_eq_inv_mul]
    rfl

/-- `∫ wt((x-q)/a) (Σ_i |v_i|) ≤ A a^{d/2} C` if all `‖v_i‖ ≤ C`. -/
theorem integral_wt_sum_le {a C : ℝ} (ha : 0 < a) (q : Pos d) {v : Option (Fin d) → L2 d}
    (hv : ∀ i, ‖v i‖ ≤ C) :
    Integrable (fun x => wt (a⁻¹ • (x - q)) * ∑ i, ‖v i x‖) ∧
      ∫ x, wt (a⁻¹ • (x - q)) * ∑ i, ‖v i x‖ ≤
        (d + 1) * √(∫ y : Pos d, wt y ^ 2) * a ^ (d / 2 : ℝ) * C := by
  have h1 := fun i => integral_weight_mul_le measurable_wt wt_nonneg integrable_wt_sq ha q (v i)
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ => (h1 i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h1 i).1]
  calc _ ≤ ∑ _i : Option (Fin d), √(∫ y : Pos d, wt y ^ 2) * a ^ (d / 2 : ℝ) * C :=
        Finset.sum_le_sum fun i _ => (h1 i).2.trans
          (mul_le_mul_of_nonneg_left (hv i) (by positivity))
    _ = _ := by simp; ring

/-- `∫ |u| ≤ A a^{d/2} C` for `u ∈ c.InW d C`. -/
theorem integral_norm_le (d : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ c : Cen d, 0 < c.a → ∀ (C : ℝ) (u : L2 d),
    0 ≤ C → c.InW d C u →
      Integrable (fun x => ‖u x‖) ∧ ∫ x, ‖u x‖ ≤ A * c.a ^ (d / 2 : ℝ) * C := by
  refine ⟨(d + 1) ^ d * ((d + 1) * √(∫ y : Pos d, wt y ^ 2)), by positivity,
    fun c ha C u hC hu => ?_⟩
  obtain ⟨v, hv, hae⟩ := exists_ae_weight_le hC hu
  obtain ⟨h1, h2⟩ := integral_wt_sum_le ha c.q hv
  have h3 : ∀ᵐ x, ‖u x‖ ≤ (d + 1 : ℝ) ^ d * (wt (c.a⁻¹ • (x - c.q)) * ∑ i, ‖v i x‖) := by
    filter_upwards [hae] with x hx
    have h4 := mul_le_mul_of_nonneg_left hx (wt_nonneg (c.a⁻¹ • (x - c.q)))
    rw [← mul_assoc, wt_mul, one_mul] at h4
    exact h4.trans (le_of_eq (by ring))
  have hi : Integrable fun x => ‖u x‖ := (h1.const_mul ((d + 1 : ℝ) ^ d)).mono'
    (Lp.aestronglyMeasurable u).norm (by simpa using h3)
  refine ⟨hi, (integral_mono_ae hi (h1.const_mul _) h3).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))

/-- `∫ |u| ≤ A a^{d/2} (R^{d/2}‖u‖ + R⁻¹C)` for `u ∈ c.InW (d+1) C` and `R ≥ 1`. -/
theorem integral_norm_le_split (d : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ c : Cen d, 0 < c.a →
    ∀ (C R : ℝ) (u : L2 d), 0 ≤ C → 1 ≤ R → c.InW (d + 1) C u →
      Integrable (fun x => ‖u x‖) ∧
        ∫ x, ‖u x‖ ≤ A * c.a ^ (d / 2 : ℝ) * (R ^ (d / 2 : ℝ) * ‖u‖ + R⁻¹ * C) := by
  set w₁ : Pos d → ℝ := (Metric.closedBall (0 : Pos d) 1).indicator 1 with hw₁
  have hm₁ : Measurable w₁ := measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  have hn₁ : ∀ y, 0 ≤ w₁ y := fun y => indicator_nonneg (fun _ _ => zero_le_one) y
  have hi₁ : Integrable fun y => w₁ y ^ 2 := by
    have e : (fun y => w₁ y ^ 2) = w₁ := by
      ext y
      by_cases hy : y ∈ Metric.closedBall (0 : Pos d) 1 <;> simp [hw₁, hy]
    rw [e]
    exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  set A₁ := √(∫ y, w₁ y ^ 2) with hA₁
  set A₂ := (d + 1 : ℝ) ^ (d + 1) * ((d + 1) * √(∫ y : Pos d, wt y ^ 2)) with hA₂
  have h0₁ : 0 ≤ A₁ := Real.sqrt_nonneg _
  have h0₂ : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂, by positivity, fun c ha C R u hC hR hu => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨v, hv, hae⟩ := exists_ae_weight_le hC hu
  obtain ⟨h1, h2⟩ := integral_wt_sum_le ha c.q hv
  obtain ⟨h3, h4⟩ := integral_weight_mul_le hm₁ hn₁ hi₁ (mul_pos ha hR0) c.q u
  set G : Pos d → ℝ := fun x => w₁ ((c.a * R)⁻¹ • (x - c.q)) * ‖u x‖ +
    R⁻¹ * (d + 1 : ℝ) ^ (d + 1) * (wt (c.a⁻¹ • (x - c.q)) * ∑ i, ‖v i x‖) with hG
  have hGi : Integrable G := h3.add (h1.const_mul _)
  have h5 : ∀ᵐ x, ‖u x‖ ≤ G x := by
    filter_upwards [hae] with x hx
    set y := c.a⁻¹ • (x - c.q) with hy
    have ey : (c.a * R)⁻¹ • (x - c.q) = R⁻¹ • y := by rw [hy, smul_smul, mul_inv, mul_comm]
    have hS : 0 ≤ ∑ i, ‖v i x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hw := wt_nonneg y
    simp only [hG, ey]
    by_cases hyR : ‖y‖ ≤ R
    · have h6 : w₁ (R⁻¹ • y) = 1 := by
        rw [hw₁, indicator_of_mem, Pi.one_apply]
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
          ← div_eq_inv_mul, div_le_one hR0]
        exact hyR
      rw [h6, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · push Not at hyR
      refine le_add_of_nonneg_of_le (mul_nonneg (hn₁ _) (norm_nonneg _)) ?_
      have h7 := mul_le_mul_of_nonneg_left hx hw
      rw [← mul_assoc, pow_succ, ← mul_assoc, wt_mul, one_mul] at h7
      have h8 : R * ‖u x‖ ≤ (1 + ‖y‖) * ‖u x‖ := by gcongr; linarith
      calc ‖u x‖ = R⁻¹ * (R * ‖u x‖) := by field_simp
        _ ≤ R⁻¹ * (wt y * ((d + 1 : ℝ) ^ (d + 1) * ∑ i, ‖v i x‖)) := by
          exact mul_le_mul_of_nonneg_left (h8.trans h7) (by positivity)
        _ = _ := by ring
  have hi : Integrable fun x => ‖u x‖ := hGi.mono' (Lp.aestronglyMeasurable u).norm
    (by simpa using h5)
  refine ⟨hi, (integral_mono_ae hi hGi h5).trans ?_⟩
  rw [hG, integral_add h3 (h1.const_mul _), integral_const_mul]
  have e1 : (c.a * R) ^ (d / 2 : ℝ) = c.a ^ (d / 2 : ℝ) * R ^ (d / 2 : ℝ) :=
    Real.mul_rpow ha.le hR0.le
  rw [e1] at h4
  have h6 : R⁻¹ * (d + 1 : ℝ) ^ (d + 1) * ∫ x, wt (c.a⁻¹ • (x - c.q)) * ∑ i, ‖v i x‖ ≤
      A₂ * c.a ^ (d / 2 : ℝ) * (R⁻¹ * C) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by rw [hA₂]; ring))
  have h7 : 0 ≤ A₂ * c.a ^ (d / 2 : ℝ) * (R ^ (d / 2 : ℝ) * ‖u‖) := by positivity
  have h8 : 0 ≤ A₁ * c.a ^ (d / 2 : ℝ) * (R⁻¹ * C) := by positivity
  linarith

/-! ## Values at a point -/

/-- `|⟨β(hD)δ_x, u⟩| ≤ sup|β| ∫|û|`. -/
theorem norm_inner_pt_le {h : ℝ} (hh : h ≠ 0) (x : Pos d) {β : 𝓢(Pos d, ℂ)} {F : ℝ}
    (hF : ∀ p, ‖β p‖ ≤ F) {u : L2 d} (hu : Integrable fun ζ => ‖(𝓕 u : L2 d) ζ‖) :
    ‖⟪pt h x β, u⟫_ℂ‖ ≤ F * ∫ ζ, ‖(𝓕 u : L2 d) ζ‖ := by
  rw [inner_pt_eq_integral hh, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hu.const_mul F) (.of_forall fun ζ => ?_)
  rw [norm_mul, RCLike.norm_conj, norm_mul, norm_chr, one_mul]
  exact mul_le_mul_of_nonneg_right (hF _) (norm_nonneg _)

theorem dual_a_rpow {c : Cen d} (ha : 0 < c.a) :
    c.dual.a ^ (d / 2 : ℝ) = (2 * Real.pi)⁻¹ ^ (d / 2 : ℝ) * c.a ^ (-(d / 2 : ℝ)) := by
  have hpi := Real.pi_pos
  change (2 * Real.pi * c.a)⁻¹ ^ (d / 2 : ℝ) = _
  rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ha.le,
    Real.rpow_neg ha.le]

/-- The bound without decay: `|⟨β(hD)δ_x, u⟩| ≤ A sup|β| a^{-d/2} C` for `u ∈ c.InW d C`. -/
theorem inner_pt_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ (β : 𝓢(Pos d, ℂ)) (F : ℝ), (∀ p, ‖β p‖ ≤ F) →
    ∀ c : Cen d, 0 < c.a → 0 < c.b → ∀ (x : Pos d) (C : ℝ) (u : L2 d), 0 ≤ C → c.InW d C u →
      ‖⟪pt (c.a * c.b) x β, u⟫_ℂ‖ ≤ A * F * c.a ^ (-(d / 2 : ℝ)) * C := by
  have hpi := Real.pi_pos
  obtain ⟨A, hA, h⟩ := integral_norm_le d
  refine ⟨A * (2 * Real.pi)⁻¹ ^ (d / 2 : ℝ), by positivity,
    fun β F hF c ha hb x C u hC hu => ?_⟩
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  obtain ⟨h1, h2⟩ := h c.dual (dual_a_pos ha) C (𝓕 u) hC ((InW_fourier c ha hb _ _ _).2 hu)
  rw [dual_a_rpow ha] at h2
  refine (norm_inner_pt_le (mul_pos ha hb).ne' x hF h1).trans
    ((mul_le_mul_of_nonneg_left h2 hF0).trans (le_of_eq (by ring)))

/-! ## Decay -/

/-- The algebra of one step of the inductions in `inner_pt_decay`. -/
theorem one_add_mul_le {ι : Type*} [Fintype ι] {P N X S₀ : ℝ} {r T S : ι → ℝ} (hP : 0 ≤ P)
    (hN : 0 ≤ N) (hX : X ≤ ∑ j, r j) (hT : ∀ j, r j * N ≤ T j) (h0 : P * N ≤ S₀)
    (hS : ∀ j, P * T j ≤ S j) : P * (1 + X) * N ≤ S₀ + ∑ j, S j := by
  have h1 : P * (X * N) ≤ ∑ j, S j := by
    calc P * (X * N) ≤ P * ((∑ j, r j) * N) := by gcongr
      _ = ∑ j, P * (r j * N) := by rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (hT j) hP).trans (hS j)
  linarith

theorem inner_pt_decay_aux (k l : ℕ) : ∀ β : 𝓢(Pos d, ℂ), ∃ A : ℝ, 0 ≤ A ∧
    ∀ c : Cen d, 0 < c.a → 0 < c.b → c.b ≤ 1 → ∀ (x : Pos d) (C : ℝ) (u : L2 d), 0 ≤ C →
      c.InW (d + k + l) C u →
      (1 + ‖x - c.q‖ / c.a) ^ k * (1 + ‖c.ξ‖) ^ l * ‖⟪pt (c.a * c.b) x β, u⟫_ℂ‖ ≤
        A * C * c.a ^ (-(d / 2 : ℝ)) := by
  induction k with
  | zero =>
    induction l with
    | zero =>
      intro β
      obtain ⟨A, hA, h⟩ := inner_pt_bound (d := d)
      have hF := fun p => β.norm_le_seminorm ℝ p
      have hF0 := (norm_nonneg _).trans (hF 0)
      refine ⟨A * SchwartzMap.seminorm ℝ 0 0 β, by positivity, fun c ha hb _ x C u hC hu => ?_⟩
      rw [pow_zero, pow_zero, one_mul, one_mul]
      exact (h β _ hF c ha hb x C u hC hu).trans (le_of_eq (by ring))
    | succ l ih =>
      intro β
      obtain ⟨A₀, hA₀, h₀⟩ := ih β
      choose A hA h using fun j => ih (mulp j β)
      refine ⟨A₀ + ∑ j, (A j + A₀),
        add_nonneg hA₀ (Finset.sum_nonneg fun j _ => add_nonneg (hA j) hA₀),
        fun c ha hb hb1 x C u hC hu => ?_⟩
      choose v hv hv' using fun j => Cen.InW.exists_rel (k := d + 0 + l) hu (.inr j)
      have hu' : c.InW (d + 0 + l) C u := hu.mono (Nat.le_succ _) le_rfl
      set P := (1 + ‖x - c.q‖ / c.a) ^ 0 * (1 + ‖c.ξ‖) ^ l with hP
      have hP0 : 0 ≤ P := by positivity
      have h1 := one_add_mul_le hP0 (norm_nonneg ⟪pt (c.a * c.b) x β, u⟫_ℂ) (norm_le_sum_abs c.ξ)
        (T := fun j => ‖⟪pt (c.a * c.b) x (mulp j β), u⟫_ℂ‖ + ‖⟪pt (c.a * c.b) x β, v j⟫_ℂ‖)
        (S := fun j => (A j + A₀) * C * c.a ^ (-(d / 2 : ℝ)))
        (fun j => ?_) (h₀ c ha hb hb1 x C u hC hu') fun j => ?_
      · rw [hP, mul_assoc _ _ (1 + ‖c.ξ‖), ← pow_succ] at h1
        refine h1.trans (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, mul_inner_pt_inr ha hb x β (hv j)]
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hb1
      · rw [mul_add, add_mul, add_mul]
        exact add_le_add (h j c ha hb hb1 x C u hC hu') (h₀ c ha hb hb1 x C (v j) hC (hv' j))
  | succ k ih =>
    intro β
    obtain ⟨A₀, hA₀, h₀⟩ := ih β
    choose A hA h using fun j : Fin d => ih (∂_{eb j} β)
    refine ⟨A₀ + ∑ j, (A₀ + A j),
      add_nonneg hA₀ (Finset.sum_nonneg fun j _ => add_nonneg hA₀ (hA j)),
      fun c ha hb hb1 x C u hC hu => ?_⟩
    have hu1 : c.InW (d + k + l + 1) C u := hu.mono (by omega) le_rfl
    choose v hv hv' using fun j => hu1.exists_rel (.inl j)
    have hu' : c.InW (d + k + l) C u := hu1.mono (Nat.le_succ _) le_rfl
    set P := (1 + ‖x - c.q‖ / c.a) ^ k * (1 + ‖c.ξ‖) ^ l with hP
    have hP0 : 0 ≤ P := by positivity
    have hX : ‖x - c.q‖ / c.a ≤ ∑ j, |(x j - c.q j) / c.a| := by
      simp only [abs_div, abs_of_pos ha]
      rw [← Finset.sum_div]
      gcongr
      exact norm_le_sum_abs (x - c.q)
    have h1 := one_add_mul_le hP0 (norm_nonneg ⟪pt (c.a * c.b) x β, u⟫_ℂ) hX
      (T := fun j => ‖⟪pt (c.a * c.b) x β, v j⟫_ℂ‖ + ‖⟪pt (c.a * c.b) x (∂_{eb j} β), u⟫_ℂ‖)
      (S := fun j => (A₀ + A j) * C * c.a ^ (-(d / 2 : ℝ)))
      (fun j => ?_) (h₀ c ha hb hb1 x C u hC hu') fun j => ?_
    · have e : (1 + ‖x - c.q‖ / c.a) ^ (k + 1) * (1 + ‖c.ξ‖) ^ l = P * (1 + ‖x - c.q‖ / c.a) := by
        rw [hP]; ring
      rw [e]
      refine h1.trans (le_of_eq ?_)
      rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, mul_inner_pt_inl ha hb x β (hv j)]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    · rw [mul_add, add_mul, add_mul]
      exact add_le_add (h₀ c ha hb hb1 x C (v j) hC (hv' j)) (h j c ha hb hb1 x C u hC hu')

end Point

open Point

/-! ## The interface -/

/-- P07. -/
theorem inner_pt_decay (β : 𝓢(Pos d, ℂ)) (k l : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ c : Cen d, 0 < c.a → 0 < c.b → c.b ≤ 1 → ∀ (x : Pos d) (C : ℝ) (u : L2 d), 0 ≤ C →
      c.InW (d + k + l) C u →
      ‖⟪pt (c.a * c.b) x β, u⟫_ℂ‖ ≤ A * C * c.a ^ (-(d / 2 : ℝ)) *
        ((1 + ‖x - c.q‖ / c.a) ^ k)⁻¹ * ((1 + ‖c.ξ‖) ^ l)⁻¹ := by
  obtain ⟨A, hA, h⟩ := inner_pt_decay_aux k l β
  refine ⟨A, hA, fun c ha hb hb1 x C u hC hu => ?_⟩
  have h1 := h c ha hb hb1 x C u hC hu
  have h2 : 0 < (1 + ‖x - c.q‖ / c.a) ^ k * (1 + ‖c.ξ‖) ^ l := by positivity
  rw [mul_assoc _ _ ((1 + ‖c.ξ‖) ^ l)⁻¹, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]
  exact h1

/-- P07. -/
theorem inner_pt_interp : ∃ A : ℝ, 0 ≤ A ∧ ∀ (β : 𝓢(Pos d, ℂ)) (F : ℝ), (∀ p, ‖β p‖ ≤ F) →
    ∀ c : Cen d, 0 < c.a → 0 < c.b → ∀ (x : Pos d) (C R : ℝ) (u : L2 d), 0 ≤ C → 1 ≤ R →
      c.InW (d + 1) C u → ‖⟪pt (c.a * c.b) x β, u⟫_ℂ‖ ≤
        A * F * c.a ^ (-(d / 2 : ℝ)) * (R ^ (d / 2 : ℝ) * ‖u‖ + R⁻¹ * C) := by
  have hpi := Real.pi_pos
  obtain ⟨A, hA, h⟩ := integral_norm_le_split d
  refine ⟨A * (2 * Real.pi)⁻¹ ^ (d / 2 : ℝ), by positivity,
    fun β F hF c ha hb x C R u hC hR hu => ?_⟩
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  obtain ⟨h1, h2⟩ := h c.dual (dual_a_pos ha) C R (𝓕 u) hC hR ((InW_fourier c ha hb _ _ _).2 hu)
  rw [dual_a_rpow ha, Lp.norm_fourier_eq] at h2
  refine (norm_inner_pt_le (mul_pos ha hb).ne' x hF h1).trans
    ((mul_le_mul_of_nonneg_left h2 hF0).trans (le_of_eq (by ring)))

end Op

end NextOrder
