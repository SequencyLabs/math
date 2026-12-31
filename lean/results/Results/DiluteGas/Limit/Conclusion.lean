import Results.DiluteGas.Limit.Glue

/-! Package C17, third helper: the limit, from stability, the filler and the holes
(PROOF-2, 6.5). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Limit

/-- The radius of the droplet grows without bound. -/
theorem tendsto_radius : Tendsto (fun n : ℕ => radius n 1) atTop atTop := by
  have h : Tendsto (fun n : ℕ => 3 * (n : ℝ) / (4 * Real.pi * 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_div_const
      (by positivity)
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp h

/-- The energy of the droplet is at most a multiple of the number of particles. -/
theorem gse_upper (hst : Stable) (hfill : Filler) (hholes : Holes) {q : ℕ} (hq : 1 ≤ q)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → Nonempty (Trial q n 1) ∧ gse q n h ≤ C * n := by
  obtain ⟨C, hC⟩ := hfill
  refine ⟨C * (1 + h ^ 2), fun n hn => ?_⟩
  obtain ⟨Ψ, hΨ, ⟨T, hT, hT', hs⟩, hen⟩ :=
    hC (q := q) (h := h) hq hn (region_ball n) (roomy_ball hholes n) hh
  have hTd : T ⊆ droplet n 1 := hT'.trans interior_subset
  obtain ⟨Φ, -⟩ := exists_trial hΨ hT hTd hs
  exact ⟨⟨Φ⟩, (gse_le hst hΨ hT hTd hs).trans hen⟩

/-- The main estimate: balls with small energy per particle give small energy per particle in
every large droplet. -/
theorem eventually_le (hst : Stable) (hfill : Filler) (hholes : Holes) {q : ℕ} (hq : 1 ≤ q)
    {h : ℝ} (hh : 0 ≤ h) (l : ℝ) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∃ᶠ n : ℕ in atTop, gse q n h / n < l + ε) →
      ∀ᶠ N : ℕ in atTop, gse q N h / N ≤ l + ε * K := by
  obtain ⟨C, hC⟩ := hfill
  set C' : ℝ := C * (1 + h ^ 2) with hC'
  obtain ⟨_, hup⟩ := gse_upper hst ⟨C, hC⟩ hholes hq hh
  refine ⟨|l| + 2 + |C'|, fun ε hε hε1 hfreq => ?_⟩
  -- the sizes of the balls
  have hpick : ∀ B : ℝ, ∃ n : ℕ, B ≤ radius n 1 ∧ 1 ≤ n ∧ gse q n h / n < l + ε := by
    intro B
    obtain ⟨n, hn, hB, h1⟩ := (hfreq.and_eventually
      ((tendsto_radius.eventually_ge_atTop B).and (eventually_ge_atTop 1))).exists
    exact ⟨n, hB, h1, hn⟩
  choose f hfr hf1 hfa using hpick
  set D : ℝ := 22 / ε with hDdef
  have hD22 : 22 ≤ D := by
    rw [hDdef, le_div_iff₀ hε]
    linarith
  set n : ℕ → ℕ := fun k => Nat.rec (f 20) (fun _ prev => f (D * radius prev 1)) k with hndef
  have hn0 : n 0 = f 20 := rfl
  have hnS : ∀ k, n (k + 1) = f (D * radius (n k) 1) := fun k => rfl
  have hn1 : ∀ k, 1 ≤ n k := by
    rintro (_ | k)
    · exact hf1 _
    · exact hf1 _
  have hna : ∀ k, gse q (n k) h / (n k) < l + ε := by
    rintro (_ | k)
    · exact hfa _
    · exact hfa _
  have hstep : ∀ k, D * radius (n k) 1 ≤ radius (n (k + 1)) 1 := fun k => by
    rw [hnS]
    exact hfr _
  have h20 : ∀ k, 20 ≤ radius (n k) 1 := by
    intro k
    induction k with
    | zero => exact hfr _
    | succ k ih =>
      have := mul_le_mul_of_nonneg_right hD22 (Packing.radius_nn (n k))
      linarith [hstep k]
  -- the number of sizes
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (8 / 9 : ℝ) < 1 by norm_num)
  set m := m₀ + 1 with hmdef
  have hm : (8 / 9 : ℝ) ^ m ≤ ε / 2 := by
    refine le_trans ?_ hm₀.le
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  filter_upwards [tendsto_radius.eventually_ge_atTop (D * radius (n (m - 1)) 1),
    eventually_ge_atTop 1] with N hN hN1
  obtain ⟨P, hPn, hPin, hPap, hPun⟩ := exists_packing n (D := D) (by linarith) (h20 0)
    (fun k _ => hstep k) (N := N) (by omega) hN
  have hP : Packing.Good (radius N 1) P := ⟨hPin, hPap⟩
  have hR : 1 ≤ radius N 1 := by
    have := mul_le_mul_of_nonneg_right hD22 (Packing.radius_nn (n (m - 1)))
    linarith [h20 (m - 1)]
  have hp1 : ∀ p ∈ P, 1 ≤ p.2 := fun p hp => by
    obtain ⟨k, -, hk⟩ := hPn p hp
    rw [hk]
    exact hn1 k
  -- states in the balls
  have hnear : ∀ p ∈ P, ∃ (Ψ : (Fin p.2 → Fin q) → Pos p.2 → ℂ) (r : ℝ), QState Ψ ∧
      r < radius p.2 1 ∧ InSet (Metric.closedBall 0 r) Ψ ∧
      enS h (jell (droplet p.2 1)) Ψ ≤ (l + 2 * ε) * (p.2 : ℝ) := by
    intro p hp
    obtain ⟨Ψ, r, hΨ, hr, hs, hen⟩ :=
      exists_near (hp1 p hp) h (hup p.2 (hp1 p hp)).1 hε
    refine ⟨Ψ, r, hΨ, hr, hs, hen.trans ?_⟩
    obtain ⟨k, -, hk⟩ := hPn p hp
    have h1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp1 p hp
    have h2 : gse q p.2 h < (l + ε) * p.2 := by
      rw [← div_lt_iff₀ (by linarith), hk]
      exact hna k
    have h3 := le_mul_of_one_le_right hε.le h1
    linarith
  -- the free part
  obtain ⟨M, hM1, hMN, hreg⟩ := region_hole hP hR
  have hroomy : Roomy (Packing.hole (radius N 1) P) := by
    classical
    set P' : Finset (E3 × ℝ) := P.image fun p => (p.1, radius p.2 1) with hP'
    have h20' : ∀ p ∈ P, 20 ≤ radius p.2 1 := fun p hp => by
      obtain ⟨k, -, hk⟩ := hPn p hp
      rw [hk]
      exact h20 k
    have := hholes (N := N) P'
      (fun p' hp' => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
        exact h20' p hp)
      (fun p' hp' => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
        exact hPin p hp)
      (fun a ha b hb hab => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.1 hb
        refine hPap p hp p₂ hp₂ fun e => hab ?_
        rw [e])
    rw [hP', Finset.set_biUnion_finset_image] at this
    exact this
  obtain ⟨Ψ₀, hΨ₀, hsupp, hen₀⟩ := hC (q := q) (h := h) hq hM1 hreg hroomy hh
  have hmain := gse_le_sum hst (E₀ := C' * M) hP hp1 (fun k => (l + 2 * ε) * (k : ℝ)) hnear
    hreg hMN ⟨Ψ₀, hΨ₀, hsupp, hen₀⟩
  -- arithmetic
  have hsum : ∑ p ∈ P, (p.2 : ℝ) = N - M := by
    have : (M : ℝ) + ∑ p ∈ P, (p.2 : ℝ) = N := by exact_mod_cast hMN
    linarith
  have hMsmall : (M : ℝ) ≤ ε * N := by
    have h11 : 11 / D = ε / 2 := by
      rw [hDdef]
      field_simp
      ring
    have hco : (8 / 9 : ℝ) ^ m + 11 / D ≤ ε := by linarith
    have := hPun.trans (mul_le_mul_of_nonneg_right hco N.cast_nonneg)
    linarith
  rw [← Finset.mul_sum, hsum] at hmain
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [div_le_iff₀ hNpos]
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have e1 : C' * M ≤ |C'| * (ε * N) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hM0).trans
      (mul_le_mul_of_nonneg_left hMsmall (abs_nonneg _))
  have e2 : -l * M ≤ |l| * (ε * N) :=
    (mul_le_mul_of_nonneg_right (neg_le_abs _) hM0).trans
      (mul_le_mul_of_nonneg_left hMsmall (abs_nonneg _))
  have e3 : 0 ≤ ε * M := mul_nonneg hε.le hM0
  linarith

/-- The energy per particle converges. -/
theorem exists_limit_of (hst : Stable) (hfill : Filler) (hholes : Holes) {q : ℕ} (hq : 1 ≤ q)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ l : ℝ, Tendsto (fun N : ℕ => gse q N h / N) atTop (𝓝 l) := by
  set a : ℕ → ℝ := fun N => gse q N h / N with ha
  obtain ⟨C, hC⟩ := le_gse hst
  obtain ⟨C', hC'⟩ := gse_upper hst hfill hholes hq hh
  have hlow : IsBoundedUnder (· ≥ ·) atTop a := by
    refine isBoundedUnder_of_eventually_ge (a := -C) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ha]
    dsimp only
    rw [le_div_iff₀ hn0, neg_mul]
    exact hC q n h
  have hupp : IsBoundedUnder (· ≤ ·) atTop a := by
    refine isBoundedUnder_of_eventually_le (a := C') ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ha]
    dsimp only
    rw [div_le_iff₀ hn0]
    exact (hC' n hn).2
  set l := liminf a atTop with hl
  refine ⟨l, tendsto_order.2 ⟨fun b hb => eventually_lt_of_lt_liminf hb hlow, fun b hb => ?_⟩⟩
  obtain ⟨K, hK⟩ := eventually_le hst hfill hholes hq hh l
  set ε : ℝ := min 1 ((b - l) / (2 * (|K| + 1))) with hε
  have hbl : 0 < b - l := by linarith
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hfreq : ∃ᶠ n in atTop, a n < l + ε :=
    frequently_lt_of_liminf_lt hupp.isCoboundedUnder_ge (by linarith)
  have hεK : ε * K < b - l := by
    have h1 : ε * (2 * (|K| + 1)) ≤ b - l :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self K) hε0.le
    have h3 := mul_nonneg hε0.le (abs_nonneg K)
    linarith
  filter_upwards [hK ε hε0 (min_le_left _ _) hfreq] with N hN
  exact lt_of_le_of_lt hN (by linarith)

end Results.DiluteGas.Limit
