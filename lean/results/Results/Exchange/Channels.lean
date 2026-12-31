import Results.Exchange.Channels.Prop10

/-! Package B14, "Channels": Lemmas 12', 13, 14 and Proposition 10 of `notes/B/PROOF-2.md`.
The covering lemma `covering` and `IsMove` are in `Channels/Covering.lean`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- Proposition 10 as a property of the constants `C_1`, `C_3`, `C_8`. -/
def ChanOK (n : ℕ) (c : Ch) : Prop := 1 ≤ c.C1 ∧ 1 ≤ c.C3 ∧ 1 ≤ c.C8 ∧ ∀ᶠ a in atTop,
  ∀ C : Fin n → E3, Equi a C → ∀ δ : ℝ, |δ| ≤ A0 a / 1000 → ∀ v : Fin n → Ver n, Vok v →
  ∀ x, x ∉ sing C → x ∉ Ks C a →
    A0 a / 4 * Yfun c C a v x
      ≤ Hcl (pot1 C a) (Yfun c C a v) x - (δ - n / 2) * Yfun c C a v x ∧
    ((∀ i, goodO C a i (x i)) →
      (∃ i j, j ≠ i ∧ a - mm a ≤ ‖x i - C i‖ ∧ ‖x i - C j‖ ≤ mm a) →
      3 * c.C3 / (80 * mm a) * Ychan c C a v id x
        ≤ Hcl (pot1 C a) (Yfun c C a v) x - (δ - n / 2) * Yfun c C a v x)

namespace Chan

/-- All large `a` satisfy the numerical conditions. -/
theorem eventually_large (M : ℝ) : ∀ᶠ a in atTop, Large M a := by
  have h1 : ∀ᶠ a : ℝ in atTop, 1920000 ≤ Real.log a :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ a : ℝ in atTop, 2400 ≤ a ^ (1 / 60 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h3 : ∀ᶠ a : ℝ in atTop, 8 ≤ a ^ (1 / 6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h4 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  filter_upwards [eventually_ge_atTop (500000 : ℝ), eventually_ge_atTop (768 * M), h1, h2, h3,
    h4] with a ha haM l1 m2 m3 l4
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have A0p := A0_pos ha0
  have half0 : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha0.le _
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log a), Real.norm_of_nonneg half0] at l4
  have A8 : A0 a ≤ 1 / (8 * a) := by
    have e : A0 a * a ^ (1 / 6 : ℝ) = 1 / a := by
      have u : a ^ (-(7 / 6) : ℝ) * a ^ (1 / 6 : ℝ) = a ^ (-1 : ℝ) := by
        rw [← Real.rpow_add ha0]; norm_num
      rw [Real.rpow_neg_one, ← one_div] at u
      exact u
    have := mul_le_mul_of_nonneg_left m3 A0p.le
    rw [e] at this
    have e2 : 1 / (8 * a) = 1 / a / 8 := by rw [div_div, mul_comm]
    rw [e2]
    linarith
  refine ⟨ha, l1, m2, A8, ?_, ?_⟩
  · have e : A0 a * a ^ 2 = a ^ (5 / 6 : ℝ) := by
      unfold A0
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]
      norm_num
    have mono : a ^ (1 / 2 : ℝ) ≤ a ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have big : 1 ≤ a ^ (1 / 2 : ℝ) := Real.one_le_rpow ha1 (by norm_num)
    have inv : 3 * (1 / a) ≤ 1 / 100 := by
      rw [mul_one_div, div_le_iff₀ ha0]; linarith
    have key : (72 * Real.log a / a ^ 2 + 3 * (1 / a) ^ 3) * a ^ 2
        = 72 * Real.log a + 3 * (1 / a) := by field_simp
    have rhs : A0 a / 10 * a ^ 2 = a ^ (5 / 6 : ℝ) / 10 := by
      rw [← e]; ring
    refine le_of_mul_le_mul_right ?_ (show 0 < a ^ 2 by positivity)
    rw [key, rhs]
    linarith
  · have e1 := Real.pow_div_factorial_le_exp (x := a / 4) (by linarith) 3
    have f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [f] at e1
    have A2 : (a ^ 2)⁻¹ ≤ A0 a := by
      have : a ^ (-2 : ℝ) ≤ A0 a := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      rwa [Real.rpow_neg ha0.le, Real.rpow_two] at this
    have w := mul_le_mul e1 (show (a ^ 2)⁻¹ / 2 ≤ A0 a / 2 by linarith)
      (by positivity) (Real.exp_pos _).le
    have e2 : (a / 4) ^ 3 / 6 * ((a ^ 2)⁻¹ / 2) = a / 768 := by
      field_simp
      ring
    rw [e2] at w
    linarith

end Chan

open Chan in
/-- Proposition 10. -/
theorem channels (hn : n = 2 ∨ n = 3) : ∃ c : Ch, ChanOK n c := by
  obtain ⟨Cb1, hbad⟩ := own_bad hn
  obtain ⟨Cb2, hwrong⟩ := wrong hn
  obtain ⟨T3, hgood3⟩ := own_good hn
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = max T3 1 := ⟨_, rfl⟩
  obtain ⟨T1, hgood1⟩ := hgood3 C3 (hC3 ▸ le_max_left _ _)
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = max T1 200 := ⟨_, rfl⟩
  have c1 : 200 ≤ C1 := hC1 ▸ le_max_right _ _
  have c1' : 1 ≤ C1 := by linarith
  have c3 : 1 ≤ C3 := hC3 ▸ le_max_right _ _
  obtain ⟨b, hb, cov⟩ := covering hn ⟨C1, C3, 1⟩ c1' c3
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = max Cb1 Cb2 := ⟨_, rfl⟩
  have Cb1le : Cb1 ≤ Cb := hCb ▸ le_max_left _ _
  have Cb2le : Cb2 ≤ Cb := hCb ▸ le_max_right _ _
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = 4 * 27 * (3 * max Cb 1 + 1) := ⟨_, rfl⟩
  have Cm108 : 108 ≤ Cm := by
    have := le_max_right Cb 1
    linarith
  obtain ⟨C8, hC8⟩ : ∃ C8, C8 = max 1 (max (1 / b) (12 * Cm / b)) := ⟨_, rfl⟩
  have c8 : 1 ≤ C8 := hC8 ▸ le_max_left _ _
  have c8b : 1 ≤ C8 * b := by
    have : 1 / b ≤ C8 := hC8 ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    rwa [div_le_iff₀ hb] at this
  have c8M : Cm ≤ C8 * b / 12 := by
    have : 12 * Cm / b ≤ C8 := hC8 ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    rw [div_le_iff₀ hb] at this
    linarith
  refine ⟨⟨C1, C3, C8⟩, c1', c3, c8, ?_⟩
  filter_upwards [eventually_big 0, eventually_large (C8 * b / 12), cov C8 c8 c8b,
    slope_bounds hn ⟨C1, C3, C8⟩ c1' c3, factor_smooth hn ⟨C1, C3, C8⟩ c1' c3,
    hgood1 ⟨C1, C3, C8⟩ rfl (hC1 ▸ le_max_left _ _), hbad ⟨C1, C3, C8⟩ c1' c3,
    hwrong ⟨C1, C3, C8⟩ c1' c3] with a big large cv sl sm gd bd wr
  intro C hC δ hδ v hv x hs hks
  have L : Local ⟨C1, C3, C8⟩ Cb a C := by
    refine ⟨fun k hk i => gd C hC k hk i, ?_, ?_, sm C hC, sl⟩
    · intro k hk i w hw y hy hg
      exact le_trans (neg_le_neg Cb1le) (bd C hC k hk i w hw y hy hg)
    · intro k hk j w y hy
      have u := wr C hC k hk j w y hy
      exact ⟨le_trans (neg_le_neg Cb2le) u.1, u.2⟩
  have M1 : 4 * 27 * (3 * max Cb 1 + 1) ≤ C8 * b / 12 := hCm ▸ c8M
  have M2 : 2 * 27 ≤ C8 * b / 12 := by linarith
  exact prop10_at (c := ⟨C1, C3, C8⟩) hn L big le_rfl large c1 (show 0 ≤ C3 by linarith)
    (show 0 < C8 by linarith) hb M1 M2 hC hδ hv
    (fun y α β hm hne => cv C hC v hv y α β hm hne) x hs hks

end Results.Exchange
