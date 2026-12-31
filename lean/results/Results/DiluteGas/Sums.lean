import Results.DiluteGas.Defs

/-! Packing sums (package C9 of `notes/C/PLAN.md`; PROOF-2, Lemma 4). -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- `|y|^{-k}` cut off inside radius `r`. -/
private def tail (k : ℕ) (r t : ℝ) : ℝ := (Ici r).indicator (fun s => (s ^ k)⁻¹) t

/-- The cut-off power is nonnegative. -/
private theorem tail_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : 0 ≤ tail k r t :=
  indicator_nonneg (fun s (hs : r ≤ s) => inv_nonneg.2 (pow_nonneg (hr.trans hs) k)) t

/-- The radial integrand of the tail is a cut-off power `s^(2-k)`. -/
private theorem tail_radial (k : ℕ) (r : ℝ) :
    EqOn (fun s : ℝ => s ^ 2 • tail k r s)
      ((Ici r).indicator fun s => s ^ (2 - (k : ℝ))) (Ioi 0) := by
  intro s (hs : 0 < s)
  by_cases h : s ∈ Ici r
  · simp only [tail, indicator_of_mem h, smul_eq_mul]
    rw [Real.rpow_sub hs, Real.rpow_two, Real.rpow_natCast, div_eq_mul_inv]
  · simp only [tail, indicator_of_notMem h, smul_zero]

/-- The tail `|y|^{-k}`, `k ≥ 4`, is integrable on `ℝ³`. -/
private theorem integrable_tail {k : ℕ} (hk : 4 ≤ k) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : E3 => tail k r ‖y‖) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  rw [integrable_fun_norm_addHaar volume (f := tail k r), finrank_euclideanSpace_fin]
  refine IntegrableOn.congr_fun ?_ (tail_radial k r).symm measurableSet_Ioi
  refine Integrable.integrableOn ?_
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt (by linarith) hr

/-- `∫_{|y| ≥ r} |y|^{-k} dy = 4π r^{3-k} / (k - 3)`. -/
private theorem integral_tail {k : ℕ} (hk : 4 ≤ k) {r : ℝ} (hr : 0 < r) :
    ∫ y : E3, tail k r ‖y‖ = 4 * Real.pi * (r ^ 3 * (r ^ k)⁻¹) / (k - 3) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hvol : volume.real (ball (0 : E3) 1) = Real.pi * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hI : ∫ s in Ioi (0 : ℝ), s ^ 2 • tail k r s = r ^ 3 * (r ^ k)⁻¹ / (k - 3) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (tail_radial k r),
      setIntegral_indicator measurableSet_Ici,
      inter_eq_self_of_subset_right (Ici_subset_Ioi.2 hr), integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) hr,
      show (2 : ℝ) - k + 1 = (3 : ℕ) - (k : ℝ) by push_cast; ring,
      Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv (r ^ 3),
      Nat.cast_ofNat, ← neg_sub (k : ℝ) 3, neg_div_neg_eq]
  rw [integral_fun_norm_addHaar volume (tail k r), finrank_euclideanSpace_fin, hvol,
    show (3 : ℕ) - 1 = 2 from rfl, hI, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- One term of the sum is bounded by the integral of the tail over a small ball. -/
private theorem ball_term {k : ℕ} (hk : 4 ≤ k) {a : ℝ} (ha : 0 < a) {p q : E3}
    (hpq : a ≤ ‖p - q‖) :
    (a / 2) ^ 3 * (Real.pi * 4 / 3) * (((3 / 2) ^ k)⁻¹ * (‖p - q‖ ^ k)⁻¹)
      ≤ ∫ y in ball q (a / 2), tail k (a / 2) ‖y - p‖ := by
  have hd : 0 < ‖p - q‖ := ha.trans_le hpq
  have hvol : volume.real (ball q (a / 2)) = (a / 2) ^ 3 * (Real.pi * 4 / 3) := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hi : IntegrableOn (fun y => tail k (a / 2) ‖y - p‖) (ball q (a / 2)) :=
    ((integrable_tail hk (half_pos ha)).comp_sub_right p).integrableOn
  rw [← hvol, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi measurableSet_ball ?_
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have h1 : ‖p - q‖ ≤ ‖y - p‖ + ‖y - q‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub p y q
    rwa [norm_sub_rev p y] at this
  have h2 : ‖y - p‖ ≤ ‖y - q‖ + ‖p - q‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub y q p
    rwa [norm_sub_rev q p] at this
  have h3 : a / 2 ≤ ‖y - p‖ := by linarith
  have h4 : ‖y - p‖ ≤ 3 / 2 * ‖p - q‖ := by linarith
  rw [tail, indicator_of_mem (show ‖y - p‖ ∈ Ici (a / 2) from h3), ← mul_inv, ← mul_pow]
  have h5 : 0 < ‖y - p‖ := (half_pos ha).trans_le h3
  gcongr

/-- Lemma 4(a): inverse powers of the distances from one point of an `a`-separated family. -/
theorem sum_inv_pow_le {N : ℕ} {a : ℝ} (ha : 0 < a) {x : Pos N}
    (hx : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖) (i : Fin N) {k : ℕ} (hk : 4 ≤ k) :
    ∑ j with j ≠ i, (‖x i - x j‖ ^ k)⁻¹ ≤ 3 ^ (k + 1) * (a ^ k)⁻¹ / (k - 3) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (0 : ℝ) < k - 3 := by linarith
  set c : ℝ := (a / 2) ^ 3 * (Real.pi * 4 / 3) * ((3 / 2) ^ k)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set s : Finset (Fin N) := {j | j ≠ i} with hs
  have hg : Integrable (fun y : E3 => tail k (a / 2) ‖y - x i‖) :=
    (integrable_tail hk (half_pos ha)).comp_sub_right (x i)
  have hdisj : Set.Pairwise (s : Set (Fin N))
      (Function.onFun Disjoint fun j => ball (x j) (a / 2)) := by
    intro j _ l _ hjl
    apply ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact hx j l hjl
  have hsum : c * ∑ j ∈ s, (‖x i - x j‖ ^ k)⁻¹ ≤ ∫ y : E3, tail k (a / 2) ‖y‖ := by
    rw [Finset.mul_sum, ← integral_sub_right_eq_self (fun y : E3 => tail k (a / 2) ‖y‖) (x i)]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (le_trans (integral_biUnion_finset (μ := volume) s (fun j _ => measurableSet_ball) hdisj
        (fun j _ => hg.integrableOn)).ge
        (setIntegral_le_integral hg
          (Eventually.of_forall fun y => tail_nonneg k (half_pos ha).le _)))
    have hji : j ≠ i := by simpa [hs] using hj
    rw [hc, mul_assoc]
    exact ball_term hk ha (hx i j hji.symm)
  have hval : ∫ y : E3, tail k (a / 2) ‖y‖ = c * (3 ^ (k + 1) * (a ^ k)⁻¹ / (k - 3)) := by
    rw [integral_tail hk (half_pos ha), hc, div_pow a 2 k, div_pow (3 : ℝ) 2 k, pow_succ]
    have : a ^ k ≠ 0 := pow_ne_zero _ ha.ne'
    have : (3 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have := hk3.ne'
    field_simp
    ring
  exact le_of_mul_le_mul_left (hsum.trans hval.le) hc0

/-- Lemma 4(b): a `1/20`-separated set in the shell of width one around the sphere. -/
theorem card_shell_le {N : ℕ} (hN : 1 ≤ N) (s : Finset E3)
    (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 1 / 20 ≤ ‖u - v‖)
    (hR : ∀ u ∈ s, radius N 1 - 1 ≤ ‖u‖ ∧ ‖u‖ ≤ radius N 1 + 1) :
    (s.card : ℝ) ≤ 4100000 * (N : ℝ) ^ (2 / 3 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set R := radius N 1 with hRdef
  set m : ℝ := max (R - 2) 0 with hm
  have hR0 : 0 ≤ R := by rw [hRdef, radius]; positivity
  have hm0 : 0 ≤ m := le_max_right _ _
  have hmR : m ≤ R + 2 := max_le (by linarith) (by linarith)
  have vb : ∀ (x : E3) (r : ℝ), 0 ≤ r → volume.real (ball x r) = r ^ 3 * (Real.pi * 4 / 3) := by
    intro x r hr
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hdisj : Set.Pairwise (s : Set E3)
      (Function.onFun Disjoint fun u => ball u (1 / 40 : ℝ)) := by
    intro u hu v hv huv
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [hs u hu v hv huv]
  have hsub : (⋃ u ∈ s, ball u (1 / 40 : ℝ)) ⊆ ball (0 : E3) (R + 2) \ ball 0 m := by
    refine iUnion₂_subset fun u hu y hy => ?_
    rw [mem_ball, dist_eq_norm] at hy
    have h1 : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := norm_le_norm_sub_add y u
    have h2 : ‖u‖ ≤ ‖y - u‖ + ‖y‖ := by
      rw [norm_sub_rev]; exact norm_le_norm_sub_add u y
    obtain ⟨h3, h4⟩ := hR u hu
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; linarith
    · rw [mem_ball_zero_iff, not_lt, hm]
      exact max_le (by linarith) (norm_nonneg y)
  have hmeas : (s.card : ℝ) * ((1 / 40) ^ 3 * (Real.pi * 4 / 3))
      ≤ ((R + 2) ^ 3 - m ^ 3) * (Real.pi * 4 / 3) := by
    have h := measureReal_mono (μ := volume) hsub
      (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
    rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
        (fun _ _ => measure_ball_lt_top.ne),
      measureReal_sdiff (ball_subset_ball hmR) measurableSet_ball measure_ball_lt_top.ne,
      vb 0 _ (by linarith), vb 0 _ hm0,
      Finset.sum_congr rfl (fun u _ => vb u (1 / 40) (by norm_num)), Finset.sum_const,
      nsmul_eq_mul, ← sub_mul] at h
    exact h
  have hcard : (s.card : ℝ) ≤ 64000 * ((R + 2) ^ 3 - m ^ 3) := by
    have hpi : (0 : ℝ) < Real.pi * 4 / 3 := by positivity
    rw [← mul_assoc] at hmeas
    have := le_of_mul_le_mul_right hmeas hpi
    linarith
  have h23 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hR2 : R ^ 2 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : R ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [hRdef, radius]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.two_le_pi]
    have h2 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    exact h2 ▸ pow_le_pow_left₀ hR0 h1 2
  rcases le_total 2 R with h | h
  · have hm' : m = R - 2 := max_eq_left (by linarith)
    have : (R + 2) ^ 3 - m ^ 3 = 12 * R ^ 2 + 16 := by rw [hm']; ring
    nlinarith
  · have h1 : (R + 2) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : 0 ≤ m ^ 3 := pow_nonneg hm0 3
    nlinarith

end Results.DiluteGas
