module

public import NextOrder.Fourth.Gauss.ToolsReal
public import NextOrder.Fourth.Gauss.WindingCount
public import NextOrder.Fourth.Gauss.PhaseFunction

/-!
# The number of zeros of the regular solution (Q3)

If `φ_κ` has `n + 1` zeros, some `φ_{κ'}` with `κ ≤ κ' < κ_max` has a zero at a distant point `X`
and `n` zeros before it (`shooting`).  The quantisation rule holds at `κ'`, and its right side
decreases in the energy.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss

namespace G4

/-- `U` decreases on `[δ, κ_max]`. -/
theorem UU_anti (K : ℕ) : ∃ s₀ ≥ Real.exp 1, ∀ s ≥ s₀, ∀ lam : ℝ, 0 ≤ lam → lam ≤ Real.exp (-1) →
    AntitoneOn (fun κ => UU K s κ lam) (Icc (del s) (kmax lam)) := by
  obtain ⟨B, hB, N, _, s₀, hs₀, H⟩ := phase_bounds K
  refine ⟨s₀, hs₀, fun s hs lam hl hl1 => ?_⟩
  have hs1 : Real.exp 1 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs1
  have hlog : 1 ≤ Real.log s := by rwa [Real.le_log_iff_exp_le hs0]
  have hlam : lam < 1 := hl1.trans_lt (by rw [Real.exp_lt_one_iff]; norm_num)
  have hd (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) :
      HasDerivAt (fun κ => UU K s κ lam) (U1 K s κ lam) κ :=
    hasDerivAt_UU ((del_pos hs0).trans_le hκ.1) (by linarith [hκ.2, kmax_le_one hl]) hl hlam K hs0
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun κ hκ => (hd κ hκ).continuousAt.continuousWithinAt)
    (fun κ hκ => (hd κ (interior_subset hκ)).differentiableAt.differentiableWithinAt)
    fun κ hκ => ?_
  have hκ := interior_subset hκ
  rw [(hd κ hκ).deriv]
  have h := (H s hs κ lam hl hl1 hκ.1 hκ.2).2.2.1
  have h0 : 0 ≤ s / (B * Real.log s ^ N * √(κ + lam)) := by positivity
  linarith

theorem cnt_nonneg (K : ℕ) (s κ ν : ℝ) : 0 ≤ cnt K s κ ν := by
  rw [cnt]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem cnt_eq (K : ℕ) {s κ ν : ℝ} (h : κ < kmax ((ν / s) ^ 2)) :
    cnt K s κ ν = ⌊UU K s κ ((ν / s) ^ 2)⌋₊ := by
  rw [cnt, ite_eq_left h]; rfl

/-- `λ < 1/e` in every channel with a positive largest energy. -/
theorem lt_exp_of_lt_kmax {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 ≤ lam) (h : κ < kmax lam) :
    lam < Real.exp (-1) := (kmax_facts.2.1 lam hl).1 (hκ.trans h)

end G4

/-- Q3.  The number of zeros of the regular solution is at most `cnt`. -/
theorem zeros_le : ∃ (K : ℕ) (s₀ : ℝ), ∀ s ≥ s₀, ∀ m ≥ 0, ∀ κ ∈ Icc (del s) 1, ∀ n : ℕ,
    Zeros m (1 / s) κ n → (n : ℝ) ≤ cnt K s κ m := by
  obtain ⟨K, s₁, HQ⟩ := quant
  obtain ⟨s₂, hs₂, HA⟩ := G4.UU_anti K
  refine ⟨K, max s₁ s₂, fun s hs m hm κ hκ n hn => ?_⟩
  have hs1 : Real.exp 1 ≤ s := hs₂.trans ((le_max_right _ _).trans hs)
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs1
  have hħ : 0 < 1 / s := by positivity
  have hκ0 : 0 < κ := (G4.del_pos hs0).trans_le hκ.1
  have hl : 0 ≤ (m / s) ^ 2 := sq_nonneg _
  rcases n with _ | n
  · rw [Nat.cast_zero]; exact G4.cnt_nonneg K s κ m
  obtain ⟨z, hzm, hz⟩ := hn
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := phi_facts hm hħ
  -- above the largest energy there is no zero
  have habove (κ' : ℝ) (h : kmax ((m / s) ^ 2) ≤ κ') (t : ℝ) (ht : 0 ≤ t) :
      phi m (1 / s) κ' t ≠ 0 := fun h0 => by
    have := phi_pos_of_nonneg (κ := κ') hm hħ (fun τ hτ => by
      rw [mul_one_div]; exact kmax_facts.2.2.2.1 _ κ' τ hl hτ h) ht
    rw [h0] at this
    simp at this
  have hκm : κ < kmax ((m / s) ^ 2) := by
    by_contra h
    exact habove κ (not_lt.1 h) _ (hz 0).1.le (hz 0).2
  have hl1 := G4.lt_exp_of_lt_kmax hκ0 hl hκm
  have hl2 : (m / s) ^ 2 ≤ 1 := hl1.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  obtain ⟨X, hX, HX⟩ := HQ s ((le_max_left _ _).trans hs) m hm hl2 (z (Fin.last n) + 1)
  have hzX (i : Fin (n + 1)) : z i ∈ Ioo 0 X :=
    ⟨(hz i).1, by linarith [hzm.monotone (Fin.le_last i)]⟩
  have hX0 : 0 < X := (hzX 0).1.trans (hzX 0).2
  have re0 (κ' t : ℝ) (h : (phi m (1 / s) κ' t).re = 0) : phi m (1 / s) κ' t = 0 :=
    Complex.ext h (f4 κ' t)
  have hincl : Continuous fun p : ℝ × ℝ => (p.1, (p.2 : ℂ)) := by fun_prop
  obtain ⟨κ', h1, h2, h3, z', hzm', hz'⟩ := shooting (X := X) (κ₀ := κ) (n := n)
    (φ := fun κ t => (phi m (1 / s) κ t).re) (φ' := fun κ t => (deriv (phi m (1 / s) κ) t).re)
    hκ.2 hX0 (fun κ t => ((f1 κ) t).hasDerivAt.real_of_complex)
    (Complex.continuous_re.comp (f5.comp hincl)) (Complex.continuous_re.comp (f6.comp hincl))
    (fun κ => by rw [Complex.ofReal_zero, f2]; norm_num)
    (fun κ' _ _ t ht h h' => deriv_phi_ne_zero hm hħ ht.1 (re0 κ' t h)
      (Complex.ext h' (deriv_phi_im hm hħ κ' t)))
    (fun t ht => (f7 t ht.1.le).ne') ⟨z, hzm, fun i => ⟨hzX i, by rw [(hz i).2]; rfl⟩⟩
  have hκm' : κ' < kmax ((m / s) ^ 2) := by
    by_contra h
    exact habove κ' (not_lt.1 h) X hX0.le (re0 κ' X h3)
  have key := HX X le_rfl κ' ⟨hκ.1.trans h1, h2⟩ n (re0 κ' X h3)
    ⟨z', hzm', fun i => ⟨(hz' i).1, re0 κ' _ (hz' i).2⟩⟩
  have mono := HA s ((le_max_right _ _).trans hs) _ hl hl1.le ⟨hκ.1, hκm.le⟩
    ⟨hκ.1.trans h1, hκm'.le⟩ h1
  rw [G4.cnt_eq K hκm]
  refine Nat.cast_le.2 (Nat.le_floor ?_)
  have e : G4.UU K s κ' ((m / s) ^ 2) = 1 / 2 + (s * act κ' ((m / s) ^ 2) +
      act2 κ' ((m / s) ^ 2) / s + err K s κ' ((m / s) ^ 2)) := by rw [G4.UU]; ring
  simp only [e] at mono
  push_cast
  linarith

end NextOrder.Fourth.Gauss
