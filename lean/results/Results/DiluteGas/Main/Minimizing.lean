import Results.DiluteGas.Main.Slope

/-! The slope of the envelope is the least limit of the zero-point energy per particle along
near-minimizing sequences (package C20). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

variable {a h₀ C eCl σ : ℝ}

/-- Along a near-minimizing sequence the zero-point energy per particle is eventually at least
`σ - ε`. -/
theorem EnvData.eventually_le_zeroPoint (D : EnvData a h₀ C eCl)
    (low : ∀ ε > 0, ∃ h₁, 0 < h₁ ∧ h₁ ≤ h₀ ∧ ∀ h, 0 < h → h ≤ h₁ → eCl + (σ - ε) * h ≤ envLim a h)
    {n : ℕ → ℕ} {x : ∀ k, Pos (n k)} (hx : NearMinimizing a n x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, σ - ε ≤ zeroPoint (n k) (x k) / n k := by
  obtain ⟨h, hh, -, H⟩ := low (ε / 2) (half_pos hε)
  obtain ⟨h₁, hh₁, hle₁, H₁⟩ := low (ε / 2) (half_pos hε)
  set t := min h h₁ with ht
  have t0 : 0 < t := lt_min hh hh₁
  have tle : t ≤ h₀ := (min_le_right _ _).trans hle₁
  have hf := H t t0 (min_le_left _ _)
  set δ := ε * t / 4 with hδ
  have δ0 : 0 < δ := by positivity
  have p1 := hx.size.eventually (D.eventually_gt t0.le δ0)
  have hu := D.lim.comp hx.size
  have p2 : ∀ᶠ k in atTop, potential (n k) 1 (x k) / n k ≤ eCl + δ := by
    have := hx.excess.add hu
    rw [zero_add] at this
    refine (this.eventually_le_const (lt_add_of_pos_right eCl δ0)).mono fun k hk => ?_
    have e : potential (n k) 1 (x k) / n k
        = (potential (n k) 1 (x k) - classicalEnergy (n k)) / n k
          + classicalEnergy (n k) / n k := by ring
    rw [e]
    exact hk
  filter_upwards [p1, p2, hx.size.eventually_ge_atTop 1] with k q1 q2 q3
  have hmem : x k ∈ sepConf a (n k) := ⟨hx.mem k, hx.separated k⟩
  have c : envelope a (n k) t / n k
      ≤ potential (n k) 1 (x k) / n k + t * (zeroPoint (n k) (x k) / n k) := by
    have := div_le_div_of_nonneg_right (envelope_le_value t0.le hmem)
      (Nat.cast_nonneg (α := ℝ) (n k))
    rwa [add_div, mul_div_assoc] at this
  refine le_of_mul_le_mul_left ?_ t0
  linarith [show t * (σ - ε) = (σ - ε / 2) * t - 2 * δ by rw [hδ]; ring]

/-- The slope `σ` is the least limit of the zero-point energy per particle along
near-minimizing sequences. -/
theorem EnvData.isLeast (D : EnvData a h₀ C eCl)
    (up : ∀ h, 0 < h → h ≤ h₀ → envLim a h ≤ eCl + σ * h)
    (low : ∀ ε > 0, ∃ h₁, 0 < h₁ ∧ h₁ ≤ h₀ ∧ ∀ h, 0 < h → h ≤ h₁ → eCl + (σ - ε) * h ≤ envLim a h) :
    IsLeast (zeroPointLimits a) σ := by
  constructor
  swap
  · rintro s ⟨n, x, hx, hs⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := ge_of_tendsto hs (D.eventually_le_zeroPoint low hx hε)
    linarith
  set t : ℕ → ℝ := fun j => h₀ / (j + 1) with ht
  have t0 : ∀ j, 0 < t j := fun j => by
    have := D.pos
    positivity
  have tle : ∀ j, t j ≤ h₀ := fun j =>
    div_le_self D.pos.le (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have tt : Tendsto t atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h₀
    rw [mul_zero] at this
    exact this.congr fun j => by rw [ht, mul_one_div]
  have freq : ∀ j, ∃ᶠ N : ℕ in atTop, envelope a N (t j) / N < envLim a (t j) + t j ^ 2 ∧
      eCl - t j ^ 2 ≤ classicalEnergy N / N ∧ 1 ≤ N := by
    intro j
    have h2 : 0 < t j ^ 2 := pow_pos (t0 j) 2
    exact (D.frequently_lt (t0 j) (tle j) h2).and_eventually
      ((D.lim.eventually_const_le (sub_lt_self eCl h2)).and (eventually_ge_atTop 1))
  obtain ⟨n, hn, hP⟩ := extraction_forall_of_frequently freq
  have ex : ∀ j, ∃ x ∈ sepConf a (n j),
      potential (n j) 1 x + t j * zeroPoint (n j) x ≤ envelope a (n j) (t j) + n j * t j ^ 2 := by
    intro j
    have hN : (0 : ℝ) < n j := by exact_mod_cast (hP j).2.2
    exact exists_near_envelope (D.ne _ (hP j).2.2) (mul_pos hN (pow_pos (t0 j) 2))
  choose x hx hv using ex
  have key : ∀ j, 0 ≤ (potential (n j) 1 (x j) - classicalEnergy (n j)) / n j ∧
      (potential (n j) 1 (x j) - classicalEnergy (n j)) / n j ≤ σ * t j + 3 * t j ^ 2 ∧
      zeroPoint (n j) (x j) / n j ≤ σ + 3 * t j := by
    intro j
    obtain ⟨p1, p2, p3⟩ := hP j
    have hN : (0 : ℝ) < n j := by exact_mod_cast p3
    have c : potential (n j) 1 (x j) / n j + t j * (zeroPoint (n j) (x j) / n j)
        ≤ envelope a (n j) (t j) / n j + t j ^ 2 := by
      have := div_le_div_of_nonneg_right (hv j) hN.le
      rwa [add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hN.ne'] at this
    have low' : classicalEnergy (n j) / n j ≤ potential (n j) 1 (x j) / n j :=
      div_le_div_of_nonneg_right (classicalEnergy_le_of_mem (hx j).1) hN.le
    have z0 : 0 ≤ t j * (zeroPoint (n j) (x j) / n j) :=
      mul_nonneg (t0 j).le (div_nonneg (zeroPoint_nonneg _ _) hN.le)
    have f := up (t j) (t0 j) (tle j)
    rw [sub_div]
    refine ⟨by linarith, by linarith, ?_⟩
    refine le_of_mul_le_mul_left ?_ (t0 j)
    linarith [show t j * (σ + 3 * t j) = σ * t j + 3 * t j ^ 2 by ring]
  have hnm : NearMinimizing a n x := by
    refine ⟨hn.tendsto_atTop, fun j => (hx j).1, fun j => (hx j).2, ?_⟩
    refine squeeze_zero (fun j => (key j).1) (fun j => (key j).2.1) ?_
    have := (tt.const_mul σ).add ((tt.pow 2).const_mul 3)
    simpa using this
  refine ⟨n, x, hnm, tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · filter_upwards [D.eventually_le_zeroPoint low hnm (half_pos (sub_pos.2 hb))] with j hj
    linarith
  · have : Tendsto (fun j => σ + 3 * t j) atTop (𝓝 σ) := by
      simpa using (tt.const_mul 3).const_add σ
    filter_upwards [this.eventually_lt_const hb] with j hj
    exact (key j).2.2.trans_lt hj

end Results.DiluteGas
