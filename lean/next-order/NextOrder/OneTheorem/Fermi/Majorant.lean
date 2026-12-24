module

public import NextOrder.OneTheorem.Stub.B7
public import NextOrder.Assembly.Calculus

/-!
# Band-limited majorants of rapidly decreasing functions

The kernel of Section 7 of `notes/onetheorem/PROOF.md`.  For a rapidly decreasing `lam` and `T > 0`
the function `Q(s) = ∑_n b_n q(s-n)`, `b_n = a_n^{1/4} + a_{-n}^{1/4}`, `a_n = sup_[n,n+1] |lam|`,
is a majorant of `|lam|^{1/4}`.  Here `q ≥ 0` is even and band limited, `q ≥ 1` on `[-1,1]`; it is a
multiple of the kernel `kapOf κ` of a frame (`exists_lframe`).  Also: the square of a band-limited
function is band limited, with the double band (`C7.hatR_sq_eq_zero`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ContDiff SchwartzMap

namespace NextOrder.OneTheorem.Upper

namespace C7

/-! ## 1. Rapidly decreasing functions -/

theorem rapid_abs {f : ℝ → ℝ} (h : Rapid f) : Rapid fun s => |f s| := fun n => by
  simpa using h n

theorem rapid_pow {f : ℝ → ℝ} (h : Rapid f) (k : ℕ) : Rapid fun s => f s ^ (k + 1) := fun n => by
  obtain ⟨C, hC⟩ := h n
  obtain ⟨D, hD⟩ := h 0
  refine ⟨C * D ^ k, fun s => ?_⟩
  have h1 : |f s| ≤ D := by simpa using hD s
  rw [abs_pow, pow_succ', ← mul_assoc]
  exact mul_le_mul (hC s) (pow_le_pow_left₀ (abs_nonneg _) h1 _) (by positivity)
    ((by positivity : 0 ≤ (1 + |s|) ^ n * |f s|).trans (hC s))

theorem moments_of_rapid {f : ℝ → ℝ} (hc : Continuous f) (h : Rapid f) (n : ℕ) :
    Integrable fun s => |s| ^ n * |f s| := by
  obtain ⟨C, hC⟩ := h (n + 2)
  have h1 : Integrable fun s : ℝ => C * (1 + ‖s‖) ^ (-(2 : ℝ)) :=
    (integrable_one_add_norm (by simp)).const_mul C
  refine h1.mono' (by fun_prop) (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.norm_eq_abs]
  refine le_trans ?_ (hC s)
  have h2 : (1 + |s|) ^ (2 : ℝ) = (1 + |s|) ^ 2 := by exact_mod_cast Real.rpow_natCast _ 2
  rw [h2, pow_add]
  have h3 : |s| ^ n ≤ (1 + |s|) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg s]) _
  calc |s| ^ n * |f s| * (1 + |s|) ^ 2 = |s| ^ n * ((1 + |s|) ^ 2 * |f s|) := by ring
    _ ≤ (1 + |s|) ^ n * ((1 + |s|) ^ 2 * |f s|) := by gcongr
    _ = _ := by ring

theorem band_of_rapid {f : ℝ → ℝ} (hc : Continuous f) (h : Rapid f) {T : ℝ}
    (hs : ∀ t, T ≤ |t| → hatR f t = 0) : Band f where
  cont := hc
  moments := moments_of_rapid hc h
  compact := HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => hs t <| by
    by_contra h1
    exact ht (abs_le.1 (not_le.1 h1).le)

/-! ## 2. Squares of band-limited functions -/

/-- `(f²)^ = (2π)⁻¹ f^ * f^`; so the band of `f²` is at most the double band of `f`. -/
theorem hatR_sq_eq_zero {f : ℝ → ℝ} (hf : Band f) {T : ℝ} (hs : ∀ t, T / 2 ≤ |t| → hatR f t = 0)
    (t : ℝ) (ht : T ≤ |t|) : hatR (fun s => f s ^ 2) t = 0 := by
  have h1 : ∀ s : ℝ, ((f s ^ 2 : ℝ) : ℂ) * cexp (-(I * t * s)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ u, (f s : ℂ) * hatR f u * cexp (-(I * (t - u : ℝ) * s)) := fun s => by
    have e1 : ((f s ^ 2 : ℝ) : ℂ) * cexp (-(I * t * s)) =
        f s * cexp (-(I * t * s)) * (f s : ℂ) := by push_cast; ring
    rw [e1]
    nth_rw 2 [Op.band_inversion hf s]
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [show (f s : ℂ) * cexp (-(I * t * s)) * (hatR f u * cexp (I * u * s)) =
      f s * hatR f u * (cexp (-(I * t * s)) * cexp (I * u * s)) by ring, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 : Integrable (hatR f) :=
    hf.continuous_hatR.integrable_of_hasCompactSupport hf.compact
  have h3 : Integrable (Function.uncurry fun (s u : ℝ) =>
      (f s : ℂ) * hatR f u * cexp (-(I * (t - u : ℝ) * s))) (volume.prod volume) := by
    refine (hf.integrable.ofReal.mul_prod h2).mul_bdd (c := 1)
      (g := fun p : ℝ × ℝ => cexp (-(I * (t - p.2 : ℝ) * p.1)))
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
    rw [show -(I * ((t - p.2 : ℝ) : ℂ) * p.1) = ((-((t - p.2) * p.1) : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  have h4 : ∀ u : ℝ, ∫ s : ℝ, (f s : ℂ) * hatR f u * cexp (-(I * (t - u : ℝ) * s)) = 0 := by
    intro u
    have h5 : ∫ s : ℝ, (f s : ℂ) * hatR f u * cexp (-(I * (t - u : ℝ) * s)) =
        hatR f u * hatR f (t - u) := by
      rw [hatR.eq_1 f (t - u), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only; ring
    rw [h5]
    by_cases h6 : T / 2 ≤ |u|
    · rw [hs u h6, zero_mul]
    · rw [hs (t - u), mul_zero]
      have := abs_sub_abs_le_abs_sub t u
      push Not at h6
      linarith
  rw [hatR]
  simp_rw [h1]
  rw [integral_const_mul, integral_integral_swap h3, integral_congr_ae (.of_forall h4)]
  simp

theorem band_sq {f : ℝ → ℝ} (hf : Band f) (hR : Rapid f) {T : ℝ}
    (hs : ∀ t, T / 2 ≤ |t| → hatR f t = 0) : Band fun s => f s ^ 2 :=
  band_of_rapid (hf.cont.pow 2) (rapid_pow hR 1) (hatR_sq_eq_zero hf hs)

/-! ## 3. The basic function -/

/-- An even, rapidly decreasing function `q ≥ 0` with a small band, and `q ≥ 1` on `[-1,1]`. -/
theorem exists_unit {T : ℝ} (hT : 0 < T) : ∃ q : ℝ → ℝ, (∀ s, 0 ≤ q s) ∧ (∀ s, q (-s) = q s) ∧
    Band q ∧ Rapid q ∧ (∀ t, T ≤ |t| → hatR q t = 0) ∧ ∀ s, |s| ≤ 1 → 1 ≤ q s := by
  obtain ⟨C₀, K, χ, B₀, -, -, -, -, h⟩ := exists_lframe 1 1 0 one_pos zero_le_one
  obtain ⟨t₀, κ, ht, hF⟩ := h T hT
  have F := hF B₀ (fun n => le_rfl) rfl
  obtain ⟨c, hc, hc1⟩ := F.kap_pos
  have hk := F.frame.hk
  refine ⟨fun s => c⁻¹ * Op.kapOf κ s, fun s => mul_nonneg (inv_nonneg.2 hc.le) (F.kap_nonneg s),
    fun s => by simp only [Op.kapOf_neg], (Op.band_kapOf hk).const_mul _, fun n => ?_,
    fun t h1 => ?_, fun s h1 => ?_⟩
  · obtain ⟨A, -, hA⟩ := Op.kapOf_decay hk n
    refine ⟨c⁻¹ * A, fun s => ?_⟩
    have h2 := hA s
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h2
    rw [abs_mul, abs_of_pos (inv_pos.2 hc), mul_left_comm]
    gcongr
    linarith
  · rw [hatR_const_mul, Op.hatR_kapOf hk, hk.supp t (ht.trans h1)]
    simp
  · have := hc1 s h1
    dsimp only
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith

/-! ## 4. The numbers `b_n` -/

/-- Even, rapidly decreasing numbers `b_n` with `|lam s| ≤ b_n⁴` for `s ∈ [n,n+1]`. -/
theorem exists_seq {lam : ℝ → ℝ} (hR : Rapid lam) : ∃ b : ℤ → ℝ, (∀ n, 0 ≤ b n) ∧
    (∀ n, b (-n) = b n) ∧ (∀ N : ℕ, ∃ C, ∀ n : ℤ, (1 + |(n : ℝ)|) ^ N * b n ≤ C) ∧
    ∀ (n : ℤ) (s : ℝ), s ∈ Icc (n : ℝ) (n + 1) → |lam s| ≤ b n ^ 4 := by
  let a : ℤ → ℝ := fun n => sSup ((fun s => |lam s|) '' Icc (n : ℝ) (n + 1))
  have hne : ∀ n : ℤ, ((fun s => |lam s|) '' Icc (n : ℝ) (n + 1)).Nonempty := fun n =>
    ⟨_, n, ⟨le_rfl, by linarith⟩, rfl⟩
  have hbd : ∀ n : ℤ, BddAbove ((fun s => |lam s|) '' Icc (n : ℝ) (n + 1)) := fun n => by
    obtain ⟨C, hC⟩ := hR 0
    refine ⟨C, ?_⟩
    rintro _ ⟨s, -, rfl⟩
    simpa using hC s
  have ha : ∀ (n : ℤ) (s : ℝ), s ∈ Icc (n : ℝ) (n + 1) → |lam s| ≤ a n := fun n s hs =>
    le_csSup (hbd n) ⟨s, hs, rfl⟩
  have ha0 : ∀ n, 0 ≤ a n := fun n => (abs_nonneg _).trans (ha n n ⟨le_rfl, by linarith⟩)
  have hr : ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ n : ℤ,
      (1 + |(n : ℝ)|) ^ N * a n ^ (1 / 4 : ℝ) ≤ C := fun N => by
    obtain ⟨C, hC⟩ := hR (4 * N)
    have hC0 : 0 ≤ C := (by positivity : 0 ≤ (1 + |(0 : ℝ)|) ^ (4 * N) * |lam 0|).trans (hC 0)
    refine ⟨(2 ^ (4 * N) * C) ^ (1 / 4 : ℝ), by positivity, fun n => ?_⟩
    have h1 : a n ≤ 2 ^ (4 * N) * C / (1 + |(n : ℝ)|) ^ (4 * N) := by
      refine csSup_le (hne n) ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [le_div_iff₀ (by positivity)]
      have h2 : 1 + |(n : ℝ)| ≤ 2 * (1 + |s|) := by
        have h3 : |(n : ℝ)| ≤ |s| + 1 := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2, neg_abs_le s, le_abs_self s]
        linarith [abs_nonneg s]
      calc |lam s| * (1 + |(n : ℝ)|) ^ (4 * N) ≤ |lam s| * (2 * (1 + |s|)) ^ (4 * N) := by gcongr
        _ = 2 ^ (4 * N) * ((1 + |s|) ^ (4 * N) * |lam s|) := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr; exact hC s
    rw [le_div_iff₀ (by positivity)] at h1
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by have := ha0 n; positivity) h1
      (by norm_num : (0 : ℝ) ≤ 1 / 4))
    rw [Real.mul_rpow (ha0 n) (by positivity), pow_mul', mul_comm]
    congr 1
    rw [show ((1 + |(n : ℝ)|) ^ N) ^ 4 = ((1 + |(n : ℝ)|) ^ N) ^ ((4 : ℕ) : ℝ) from
      (Real.rpow_natCast _ _).symm, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨fun n => a n ^ (1 / 4 : ℝ) + a (-n) ^ (1 / 4 : ℝ), fun n => ?_, fun n => ?_, fun N => ?_,
    fun n s hs => ?_⟩
  · have := ha0 n; have := ha0 (-n); positivity
  · dsimp only; rw [neg_neg, add_comm]
  · obtain ⟨C, -, hC⟩ := hr N
    refine ⟨C + C, fun n => ?_⟩
    have h1 := hC (-n)
    push_cast at h1
    rw [abs_neg] at h1
    rw [mul_add]
    exact add_le_add (hC n) h1
  · have h1 : a n = (a n ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ha0 n)]; norm_num
    refine (ha n s hs).trans ?_
    nth_rw 1 [h1]
    have h2 : 0 ≤ a (-n) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (ha0 _) _
    have h3 : 0 ≤ a n ^ (1 / 4 : ℝ) := Real.rpow_nonneg (ha0 _) _
    exact pow_le_pow_left₀ h3 (by linarith) 4

theorem summable_of_seq {b : ℤ → ℝ} (h0 : ∀ n, 0 ≤ b n)
    (hb : ∀ N : ℕ, ∃ C, ∀ n : ℤ, (1 + |(n : ℝ)|) ^ N * b n ≤ C) (N : ℕ) :
    Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ N * b n := by
  obtain ⟨C, hC⟩ := hb (N + 2)
  have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (h0 0)).trans (hC 0)
  have h1 : Summable fun n : ℤ => C * (1 / |(n : ℝ)| ^ 2) := by
    refine Summable.mul_left C ?_
    simpa using Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : ∀ n : ℤ, n ≠ 0 → (1 + |(n : ℝ)|) ^ N * b n ≤ C * (1 / |(n : ℝ)| ^ 2) := fun n hn => by
    have h3 : (0 : ℝ) < |(n : ℝ)| := by simpa using hn
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (hC n)
    rw [pow_add]
    have h4 : |(n : ℝ)| ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by gcongr; linarith
    calc (1 + |(n : ℝ)|) ^ N * b n * |(n : ℝ)| ^ 2
        ≤ (1 + |(n : ℝ)|) ^ N * b n * (1 + |(n : ℝ)|) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg (by positivity) (h0 n))
      _ = _ := by ring
  refine Summable.of_norm_bounded_eventually h1 ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  by_contra h3
  refine hn ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (h0 n))]
  exact h2 n h3

end C7

/-! ## 5. The majorant -/

/-- **A band-limited majorant.** For every rapidly decreasing `lam` and every `T > 0` there is an
even, rapidly decreasing `Q ≥ 0` with `Q^(t) = 0` for `|t| ≥ T` and `|lam| ≤ Q⁴`. -/
theorem exists_band_majorant {lam : ℝ → ℝ} (hR : Rapid lam) {T : ℝ} (hT : 0 < T) :
    ∃ Q : ℝ → ℝ, (∀ s, 0 ≤ Q s) ∧ (∀ s, Q (-s) = Q s) ∧ Band Q ∧ Rapid Q ∧
      (∀ t, T ≤ |t| → hatR Q t = 0) ∧ ∀ s, |lam s| ≤ Q s ^ 4 := by
  obtain ⟨q, q0, qe, qB, qR, qs, q1⟩ := C7.exists_unit hT
  obtain ⟨b, b0, be, bR, bl⟩ := C7.exists_seq hR
  have hbs := C7.summable_of_seq b0 bR
  have hb : Summable b := by simpa using hbs 0
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, |q s| ≤ M := by simpa using qR 0
  have hbd : ∀ (n : ℤ) (s : ℝ), ‖b n * q (s - n)‖ ≤ b n * M := fun n s => by
    rw [norm_mul, Real.norm_of_nonneg (b0 n), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (b0 n)
  have hsum : ∀ s : ℝ, Summable fun n : ℤ => b n * q (s - n) := fun s =>
    .of_norm_bounded (hb.mul_right M) fun n => hbd n s
  have hc : Continuous fun s : ℝ => ∑' n : ℤ, b n * q (s - n) :=
    continuous_tsum (fun n => by have := qB.cont; fun_prop) (hb.mul_right M) hbd
  have h0 : ∀ s : ℝ, 0 ≤ ∑' n : ℤ, b n * q (s - n) := fun s =>
    tsum_nonneg fun n => mul_nonneg (b0 n) (q0 _)
  have hQR : Rapid fun s : ℝ => ∑' n : ℤ, b n * q (s - n) := fun N => by
    obtain ⟨C, hC⟩ := qR N
    refine ⟨∑' n : ℤ, (1 + |(n : ℝ)|) ^ N * b n * C, fun s => ?_⟩
    rw [abs_of_nonneg (h0 s), ← tsum_mul_left]
    refine ((hsum s).mul_left _).tsum_le_tsum (fun n => ?_) ((hbs N).mul_right C)
    have h2 : 1 + |s| ≤ (1 + |(n : ℝ)|) * (1 + |s - n|) := by
      have h3 : |s| ≤ |(n : ℝ)| + |s - n| := by
        have := abs_add_le (n : ℝ) (s - n); simpa using this
      nlinarith [mul_nonneg (abs_nonneg (n : ℝ)) (abs_nonneg (s - n))]
    calc (1 + |s|) ^ N * (b n * q (s - n))
        ≤ ((1 + |(n : ℝ)|) * (1 + |s - n|)) ^ N * (b n * q (s - n)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 N)
            (mul_nonneg (b0 n) (q0 _))
      _ = (1 + |(n : ℝ)|) ^ N * b n * ((1 + |s - n|) ^ N * |q (s - n)|) := by
          rw [abs_of_nonneg (q0 _), mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (by positivity) (b0 n))
  have hhat : ∀ t, T ≤ |t| → hatR (fun s : ℝ => ∑' n : ℤ, b n * q (s - n)) t = 0 := fun t ht => by
    have hsh : ∀ n : ℤ, Integrable fun s : ℝ => q (s - n) := fun n => qB.integrable.comp_sub_right _
    have hF : ∀ (n : ℤ) (s : ℝ), ‖((b n * q (s - n) : ℝ) : ℂ) * cexp (-(I * t * s))‖ =
        b n * |q (s - n)| := fun n s => by
      rw [norm_mul, show -(I * (t : ℂ) * s) = ((-(t * s) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_mul, Real.norm_of_nonneg (b0 n),
        Real.norm_eq_abs]
    have h1 := hasSum_integral_of_summable_integral_norm
      (F := fun (n : ℤ) (s : ℝ) => ((b n * q (s - n) : ℝ) : ℂ) * cexp (-(I * t * s)))
      (μ := volume) (fun n => ?_) ?_
    · have h2 : ∀ n : ℤ, ∫ s : ℝ, ((b n * q (s - n) : ℝ) : ℂ) * cexp (-(I * t * s)) = 0 := by
        intro n
        have h3 := integral_add_right_eq_self
          (fun s : ℝ => ((b n * q (s - n) : ℝ) : ℂ) * cexp (-(I * t * s))) (n : ℝ) (μ := volume)
        rw [← h3]
        have h4 : ∀ s : ℝ, ((b n * q (s + n - n) : ℝ) : ℂ) * cexp (-(I * t * ((s + n : ℝ) : ℂ))) =
            (b n * cexp (-(I * t * n))) * ((q s : ℂ) * cexp (-(I * t * s))) := fun s => by
          rw [add_sub_cancel_right]
          push_cast
          rw [show -(I * (t : ℂ) * (s + n)) = -(I * t * n) + -(I * t * s) by ring, Complex.exp_add]
          ring
        simp_rw [h4]
        rw [integral_const_mul]
        have := qs t ht
        rw [hatR] at this
        rw [this, mul_zero]
      simp_rw [h2] at h1
      have h5 := h1.unique hasSum_zero
      rw [hatR, ← h5]
      refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only
      rw [tsum_mul_right, Complex.ofReal_tsum]
    · have h6 : Integrable fun s : ℝ => ((b n * q (s - n) : ℝ) : ℂ) := ((hsh n).const_mul _).ofReal
      refine h6.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun s => ?_)
      rw [show -(I * (t : ℂ) * s) = ((-(t * s) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    · simp_rw [hF]
      refine (hb.mul_right (∫ s, |q s|)).congr fun n => ?_
      rw [integral_const_mul, integral_sub_right_eq_self (fun s : ℝ => |q s|) (n : ℝ)]
  refine ⟨fun s : ℝ => ∑' n : ℤ, b n * q (s - n), h0, fun s => ?_, C7.band_of_rapid hc hQR hhat,
    hQR, hhat, fun s => ?_⟩
  · dsimp only
    rw [← (Equiv.neg ℤ).tsum_eq fun n : ℤ => b n * q (-s - n)]
    refine tsum_congr fun n => ?_
    rw [Equiv.neg_apply, be, ← qe]
    congr 2
    push_cast; ring
  · refine (bl ⌊s⌋ s ⟨Int.floor_le s, (Int.lt_floor_add_one s).le⟩).trans
      (pow_le_pow_left₀ (b0 _) ?_ 4)
    refine le_trans ?_ ((hsum s).le_tsum ⌊s⌋ fun n _ => mul_nonneg (b0 n) (q0 _))
    refine le_mul_of_one_le_right (b0 _) (q1 _ ?_)
    rw [abs_of_nonneg (by linarith [Int.floor_le s])]
    linarith [Int.lt_floor_add_one s]

end NextOrder.OneTheorem.Upper
