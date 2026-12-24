module

public import NextOrder.Fourth.Gauss.RegularSolution
public import NextOrder.Fourth.Gauss.ToolsReal

/-!
# The zeros of the regular solution control the radial form (A5)

Jacobi's identity `∫ G'² + (p/ħ²) G² = ∫ (G' - G v'/v)²` for functions `G` that vanish at the zeros
of `v(y) = e^{my} φ(e^{2y})`, on `[-i, i]`, `i → ∞`.  The boundary term `G² v'/v` at the left end
tends to `0`: `v'/v → m`, and `G → 0`, or `m = 0` and `G` is bounded.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

open G5

/-- The positive zeros of `φ` form a finite set with at most `n` elements if there are no `n + 1`
zeros. -/
theorem G5.exists_zeroSet {m ħ κ : ℝ} {n : ℕ} (hn : ¬ Zeros m ħ κ (n + 1)) :
    ∃ Z : Finset ℝ, Z.card ≤ n ∧ ∀ t, t ∈ Z ↔ 0 < t ∧ phi m ħ κ t = 0 := by
  let A : Set ℝ := {t | 0 < t ∧ phi m ħ κ t = 0}
  have key (T : Finset ℝ) (hT : (T : Set ℝ) ⊆ A) : T.card ≤ n := by
    by_contra hc
    obtain ⟨T', hT', hc'⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ T.card by lia)
    refine hn ⟨T'.orderEmbOfFin hc', (T'.orderEmbOfFin hc').strictMono, fun i => ?_⟩
    exact hT (Finset.mem_coe.2 (hT' (T'.orderEmbOfFin_mem hc' i)))
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := key T hT
    lia
  exact ⟨hfin.toFinset, key _ (by simp), fun t => by simp [A]⟩

/-- A5.  The zeros of the regular solution control the form. -/
theorem radPos_of_zeros {m ħ κ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) {n : ℕ}
    (hn : ¬ Zeros m ħ κ (n + 1)) :
    ∃ S : Finset ℝ, S.card ≤ n ∧ (∀ z ∈ S, 0 < z) ∧
      RadPos m ħ (fun r => Real.exp (-r ^ 2) - κ) S := by
  obtain ⟨Z, hZn, hZ⟩ := exists_zeroSet hn
  refine ⟨Z.image Real.sqrt, Finset.card_image_le.trans hZn, fun z hz => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    exact Real.sqrt_pos.2 ((hZ t).1 ht).1
  intro G G' hG cG' hY hbd hS hint
  obtain ⟨Y, hY⟩ := hY
  have cG : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  have hv0 (y : ℝ) (hy : vv m ħ κ y = 0) : Real.exp (2 * y) ∈ Z := by
    refine (hZ _).2 ⟨Real.exp_pos _, Complex.ext ?_ (phi_im m ħ κ _)⟩
    exact (mul_eq_zero.1 hy).resolve_left (Real.exp_pos _).ne'
  have hcount : {y | vv m ħ κ y = 0}.Countable := by
    refine ((Z.finite_toSet.image fun t => Real.log t / 2).subset fun y hy => ?_).countable
    exact ⟨_, Finset.mem_coe.2 (hv0 y hy), by simp⟩
  have hGv (y : ℝ) (hy : vv m ħ κ y = 0) : G y = 0 := by
    have := hS (Real.sqrt (Real.exp (2 * y))) (Finset.mem_image_of_mem _ (hv0 y hy))
    rwa [show Real.exp (2 * y) = Real.exp y ^ 2 by rw [← Real.exp_natCast_mul]; norm_num,
      Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp] at this
  have cp : Continuous fun y => pr m ħ κ y / ħ ^ 2 := by unfold pr; fun_prop
  -- the integrand
  have hI (y : ℝ) : ħ ^ 2 * (G' y ^ 2 + m ^ 2 * G y ^ 2) -
      (Real.exp (-Real.exp y ^ 2) - κ) * Real.exp (2 * y) * G y ^ 2 =
      ħ ^ 2 * (G' y ^ 2 + pr m ħ κ y / ħ ^ 2 * G y ^ 2) := by
    rw [show Real.exp y ^ 2 = Real.exp (2 * y) by rw [← Real.exp_natCast_mul]; norm_num, pr]
    field_simp; ring
  simp only [hI] at hint ⊢
  have hlim := intervalIntegral_tendsto_integral hint
    (tendsto_neg_atBot_iff.2 tendsto_id : Tendsto (fun i : ℝ => -i) atTop atBot) tendsto_id
  -- the boundary term
  have hq := tendsto_dv_div_vv hm hħ κ
  have hb : Tendsto (fun y => G y ^ 2 * (dv m ħ κ y / vv m ħ κ y)) atBot (𝓝 0) := by
    rcases hbd with h | ⟨rfl, C, hC⟩
    · simpa using (h.pow 2).mul hq
    · refine squeeze_zero_norm (fun y => ?_) (by simpa using hq.abs.const_mul (C ^ 2))
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      gcongr
      exact hC y
  have hb' : Tendsto (fun i : ℝ => ħ ^ 2 * -(G (-i) ^ 2 * (dv m ħ κ (-i) / vv m ħ κ (-i))))
      atTop (𝓝 0) := by
    simpa using ((hb.comp (tendsto_neg_atBot_iff.2 tendsto_id :
      Tendsto (fun i : ℝ => -i) atTop atBot)).neg).const_mul (ħ ^ 2)
  refine le_of_tendsto_of_tendsto hb' hlim ?_
  have hvb := (tendsto_neg_atBot_iff.2 tendsto_id :
    Tendsto (fun i : ℝ => -i) atTop atBot).eventually (vv_pos_atBot hm hħ κ)
  filter_upwards [hvb, eventually_ge_atTop Y, eventually_ge_atTop (0 : ℝ)] with i hi hiY hi0
  rw [id, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (certificate_left (hasDerivAt_vv hm hħ κ) (hasDerivAt_dv hm hħ κ)
    hG cG' cp hcount hGv (fun y hy => dv_ne_zero hm hħ hy) (by linarith) hi.ne' (hY i hiY))
    (by positivity)

end NextOrder.Fourth.Gauss
