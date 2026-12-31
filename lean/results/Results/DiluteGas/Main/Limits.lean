import Results.DiluteGas.Defs

/-! Elementary facts on sequences and powers (package C20). -/

set_option autoImplicit false

open Filter Topology

namespace Results.DiluteGas

/-- The surface term per particle vanishes. -/
theorem tendsto_rpow_two_thirds_div :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2 / 3 : ℝ) / N) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.rpow_sub_one hN'.ne' (2 / 3 : ℝ)
  rw [Function.comp_apply, ← this]
  norm_num

/-- A sequence which is uniformly close to convergent sequences converges. -/
theorem exists_tendsto_of_approx {x : ℕ → ℝ}
    (H : ∀ ε > 0, ∃ y : ℕ → ℝ, (∃ l, Tendsto y atTop (𝓝 l)) ∧ ∀ᶠ N in atTop, |x N - y N| ≤ ε) :
    ∃ l, Tendsto x atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨y, ⟨l, hl⟩, h1⟩ := H (ε / 5) (by positivity)
  have h2 : ∀ᶠ N in atTop, dist (y N) l < ε / 5 :=
    Metric.tendsto_nhds.1 hl _ (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨a1, a2⟩ := hM n hn
  obtain ⟨b1, b2⟩ := hM M le_rfl
  rw [← Real.dist_eq] at a1 b1
  have t1 := dist_triangle4 (x n) (y n) l (x M)
  have t2 := dist_triangle l (y M) (x M)
  have t3 := dist_triangle (x n) (y n) l
  have t4 := dist_triangle (x n) l (x M)
  rw [dist_comm l (y M), dist_comm (y M) (x M)] at t2
  linarith

/-- The `liminf` of a sequence close to a convergent one is close to the limit. -/
theorem abs_liminf_sub_le {F y d : ℕ → ℝ} {L c : ℝ} (hy : Tendsto y atTop (𝓝 L))
    (hd : Tendsto d atTop (𝓝 0)) (H : ∀ᶠ N in atTop, |F N - y N| ≤ c + d N) :
    |liminf F atTop - L| ≤ c := by
  have lo : Tendsto (fun N => y N - (c + d N)) atTop (𝓝 (L - c)) := by
    simpa using hy.sub (hd.const_add c)
  have hi : Tendsto (fun N => y N + (c + d N)) atTop (𝓝 (L + c)) := by
    simpa using hy.add (hd.const_add c)
  have l1 : ∀ᶠ N in atTop, y N - (c + d N) ≤ F N := H.mono fun N hN => by
    linarith [(abs_le.1 hN).1]
  have l2 : ∀ᶠ N in atTop, F N ≤ y N + (c + d N) := H.mono fun N hN => by
    linarith [(abs_le.1 hN).2]
  have bge : IsBoundedUnder (· ≥ ·) atTop F := by
    obtain ⟨b, hb⟩ := lo.isBoundedUnder_ge
    exact ⟨b, by
      rw [eventually_map] at hb ⊢
      filter_upwards [hb, l1] with N p q using p.trans q⟩
  have ble : IsBoundedUnder (· ≤ ·) atTop F := by
    obtain ⟨b, hb⟩ := hi.isBoundedUnder_le
    exact ⟨b, by
      rw [eventually_map] at hb ⊢
      filter_upwards [hb, l2] with N p q using q.trans p⟩
  have r1 := liminf_le_liminf l1 lo.isBoundedUnder_ge ble.isCoboundedUnder_ge
  have r2 := liminf_le_liminf l2 bge hi.isBoundedUnder_le.isCoboundedUnder_ge
  rw [lo.liminf_eq] at r1
  rw [hi.liminf_eq] at r2
  rw [abs_le]
  constructor <;> linarith

/-- Real powers of a sixth power. -/
theorem pow_six_rpow {h : ℝ} (hh : 0 ≤ h) {r : ℝ} (m : ℕ) (hm : (6 : ℕ) * r = m) :
    (h ^ 6) ^ r = h ^ m := by
  rw [← Real.rpow_natCast h 6, ← Real.rpow_mul hh, hm, Real.rpow_natCast]

end Results.DiluteGas
