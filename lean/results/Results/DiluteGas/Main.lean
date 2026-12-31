import Results.DiluteGas.Lower
import Results.DiluteGas.Upper
import Results.DiluteGas.Scaling
import Results.DiluteGas.Points
import Results.DiluteGas.Stability
import Results.DiluteGas.Limit
import Results.DiluteGas.Positive
import Results.DiluteGas.Main.Minimizing
import Results.DiluteGas.Main.Limits

/-! Assembly of the dilute electron gas theorems: `FiniteTarget` and `Target` (package C20). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- The finite-volume theorem. -/
theorem finiteTarget : FiniteTarget := by
  obtain ⟨C, h₀, h0, H⟩ := lower_bound
  refine ⟨1 / 25, by norm_num, fun a ha ha' => ?_⟩
  obtain ⟨C', h₀', h0', H'⟩ := upper_bound ha ha'
  refine ⟨max C 0 + max C' 0, min h₀ h₀', lt_min h0 h0', fun q N hq hN h hh hle => ?_⟩
  have h1 := H a ha ha' q N hq hN h hh (hle.trans (min_le_left _ _))
  have h2 := H' q N hq hN h hh (hle.trans (min_le_right _ _))
  have p1 : 0 ≤ (N : ℝ) * h ^ (6 / 5 : ℝ) := by positivity
  have p2 : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) * h := by positivity
  have e1 := mul_le_mul_of_nonneg_right (le_max_left C 0) p1
  have e2 := mul_le_mul_of_nonneg_right (le_max_left C' 0) (add_nonneg p1 p2)
  have e3 := mul_nonneg (le_max_right C 0) p2
  have e4 := mul_nonneg (le_max_right C 0) p1
  have e5 := mul_nonneg (le_max_right C' 0) (add_nonneg p1 p2)
  rw [groundEnergy_scale q N hh, abs_le]
  constructor <;> nlinarith

/-- Section 7, with everything it uses as hypotheses. -/
theorem target_of (hF : FiniteTarget)
    (hE : ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ a, 0 < a → a ≤ 1 / 25 → ∀ N : ℕ, 1 ≤ N →
      ∀ h, 0 < h → h ≤ h₀ → envelope a N h ≤ classicalEnergy N + C * N * h)
    (hne : ∀ a, a ≤ 1 / 25 → ∀ N, 1 ≤ N → (sepConf a N).Nonempty)
    (hu : ∃ C : ℝ, ∀ N : ℕ, |classicalEnergy N| ≤ C * N)
    (hB : ∀ q, 1 ≤ q → ∀ h, 0 < h → ∃ l : ℝ,
      Tendsto (fun N : ℕ => gse q N h / N) atTop (𝓝 l))
    (hP : ∀ a, 0 < a → ∀ s ∈ zeroPointLimits a, √(2 * Real.pi) ≤ s) : Target := by
  obtain ⟨a₀, a₀0, hF⟩ := hF
  obtain ⟨CE, hE₀, hE0, hE⟩ := hE
  set a₁ : ℝ := min a₀ (1 / 25) with ha₁
  have a₁0 : 0 < a₁ := lt_min a₀0 (by norm_num)
  -- the finite-volume estimate, with a positive constant and in terms of `gse`
  have fin : ∀ a, 0 < a → a ≤ a₁ → ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
      ∀ q N : ℕ, 1 ≤ q → 1 ≤ N → ∀ h, 0 < h → h ≤ h₀ →
        |gse q N h - envelope a N h| ≤ C * (N * h ^ (6 / 5 : ℝ) + N ^ (2 / 3 : ℝ) * h) := by
    intro a ha haa
    obtain ⟨C, h₀, h0, H⟩ := hF a ha (haa.trans (min_le_left _ _))
    refine ⟨max C 1, h₀, lt_max_of_lt_right one_pos, h0, fun q N hq hN h hh hle => ?_⟩
    have := H q N hq hN h hh hle
    rw [groundEnergy_scale q N hh] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the classical energy per particle converges
  have hlim : ∃ l, Tendsto (fun N : ℕ => classicalEnergy N / N) atTop (𝓝 l) := by
    refine exists_tendsto_of_approx fun ε hε => ?_
    obtain ⟨C, h₀, C0, h0, H⟩ := fin a₁ a₁0 le_rfl
    set K : ℝ := 2 * C + max CE 0 with hK
    have K0 : 0 < K := by positivity
    set h : ℝ := min (min h₀ hE₀) (min 1 (ε / K)) with hh
    have h0' : 0 < h := lt_min (lt_min h0 hE0) (lt_min one_pos (by positivity))
    have le0 : h ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
    have leE : h ≤ hE₀ := (min_le_left _ _).trans (min_le_right _ _)
    have le1 : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have leε : K * h ≤ ε := by
      have : h ≤ ε / K := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ K0] at this
      linarith
    refine ⟨fun N => gse 1 N h / N, hB 1 le_rfl h h0', ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := one_pos.trans_le hN1
    have s1 := H 1 N le_rfl hN h h0' le0
    have s2 : h ^ (6 / 5 : ℝ) ≤ h := by
      simpa using Real.rpow_le_rpow_of_exponent_ge h0' le1 (show (1 : ℝ) ≤ 6 / 5 by norm_num)
    have s3 : (N : ℝ) ^ (2 / 3 : ℝ) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    have s4 : C * (N * h ^ (6 / 5 : ℝ) + N ^ (2 / 3 : ℝ) * h) ≤ C * (N * h + N * h) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left s2 hN0.le)
        (mul_le_mul_of_nonneg_right s3 h0'.le)) C0.le
    have s5 := hE a₁ a₁0 (min_le_right _ _) N hN h h0' leE
    have s6 := classicalEnergy_le_envelope h0'.le (hne a₁ (min_le_right _ _) N hN)
    have s7 : CE * N * h ≤ max CE 0 * N * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le) h0'.le
    have s8 : |classicalEnergy N - gse 1 N h| ≤ K * h * N := by
      have t := abs_le.1 (s1.trans s4)
      have e : K * h * N = C * (N * h + N * h) + max CE 0 * N * h := by rw [hK]; ring
      have p : 0 ≤ max CE 0 * N * h := by
        have := le_max_right CE 0
        positivity
      rw [e, abs_le]
      constructor <;> linarith [t.1, t.2]
    rw [div_sub_div_same, abs_div, Nat.abs_cast, div_le_iff₀ hN0]
    exact s8.trans (mul_le_mul_of_nonneg_right leε hN0.le)
  obtain ⟨eCl, hlim⟩ := hlim
  set L : ℕ → ℝ → ℝ := fun q h => limUnder atTop fun N : ℕ => gse q N h / N with hL
  have hLt : ∀ q, 1 ≤ q → ∀ h, 0 < h → Tendsto (fun N : ℕ => gse q N h / N) atTop (𝓝 (L q h)) :=
    fun q hq h hh => tendsto_nhds_limUnder (hB q hq h hh)
  -- the slope, for each separation `a`
  have slope : ∀ a, 0 < a → a ≤ a₁ → ∃ σ, IsLeast (zeroPointLimits a) σ ∧
      ∀ ε > 0, ∃ h₁ > 0, ∀ q, 1 ≤ q → ∀ h, 0 < h → h ≤ h₁ → |L q h - (eCl + σ * h)| ≤ ε * h := by
    intro a ha haa
    have ha25 : a ≤ 1 / 25 := haa.trans (min_le_right _ _)
    have D : EnvData a hE₀ CE eCl := ⟨hE0, hne a ha25, hE a ha ha25, hlim⟩
    obtain ⟨σ, up, low⟩ := D.exists_slope
    refine ⟨σ, D.isLeast up low, fun ε hε => ?_⟩
    obtain ⟨C, h₀, C0, h0, H⟩ := fin a ha haa
    obtain ⟨h₂, h₂0, h₂le, low'⟩ := low (ε / 2) (half_pos hε)
    set x : ℝ := ε / (2 * C) with hx
    have x0 : 0 < x := by positivity
    refine ⟨min (min h₀ h₂) (x ^ 5), lt_min (lt_min h0 h₂0) (pow_pos x0 5), ?_⟩
    intro q hq h hh hle
    have le0 : h ≤ h₀ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have le2 : h ≤ h₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have lex : h ^ (1 / 5 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow hh.le (hle.trans (min_le_right _ _))
        (show (0 : ℝ) ≤ 1 / 5 by norm_num)
      rwa [one_div, show (5 : ℝ)⁻¹ = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast x0.le (by norm_num),
        show (((5 : ℕ) : ℝ))⁻¹ = 1 / 5 by norm_num] at this
    have e65 : h ^ (6 / 5 : ℝ) = h ^ (1 / 5 : ℝ) * h := by
      rw [← Real.rpow_add_one hh.ne']
      norm_num
    have small : C * h ^ (6 / 5 : ℝ) ≤ ε / 2 * h := by
      have := mul_le_mul_of_nonneg_left lex C0.le
      have e : C * x = ε / 2 := by
        rw [hx]
        field_simp
      rw [e65, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (e ▸ this) hh.le
    have cmp : |envLim a h - L q h| ≤ C * h ^ (6 / 5 : ℝ) := by
      refine abs_liminf_sub_le (hLt q hq h hh)
        (d := fun N : ℕ => C * h * ((N : ℝ) ^ (2 / 3 : ℝ) / N))
        (by simpa using tendsto_rpow_two_thirds_div.const_mul (C * h)) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_sub_div_same, abs_div, Nat.abs_cast, abs_sub_comm, div_le_iff₀ hN0]
      refine (H q N hq hN h hh le0).trans_eq ?_
      field_simp
    have u := up h hh (le2.trans h₂le)
    have l := low' h hh le2
    have c := abs_le.1 (cmp.trans small)
    rw [abs_le]
    constructor <;> linarith [c.1, c.2]
  obtain ⟨σ, hσ, est⟩ := slope a₁ a₁0 le_rfl
  have σpos : √(2 * Real.pi) ≤ σ := hP a₁ a₁0 σ hσ.1
  refine ⟨eCl, σ, fun q ρ => ρ ^ (4 / 3 : ℝ) * L q (ρ ^ (6 : ℝ)⁻¹), σpos, hlim,
    ⟨a₁, a₁0, fun a ha haa => ?_⟩, fun q hq ρ hρ => ?_, fun ε hε => ?_⟩
  · -- `σ` does not depend on `a`
    obtain ⟨σ', hσ', est'⟩ := slope a ha haa
    suffices σ' = σ by rwa [this] at hσ'
    refine eq_of_forall_dist_le fun δ hδ => ?_
    obtain ⟨h₁, h₁0, H₁⟩ := est (δ / 2) (half_pos hδ)
    obtain ⟨h₂, h₂0, H₂⟩ := est' (δ / 2) (half_pos hδ)
    set h := min h₁ h₂ with hh
    have h0 : 0 < h := lt_min h₁0 h₂0
    have c1 := abs_le.1 (H₁ 1 le_rfl h h0 (min_le_left _ _))
    have c2 := abs_le.1 (H₂ 1 le_rfl h h0 (min_le_right _ _))
    rw [Real.dist_eq, abs_le]
    constructor
    · refine le_of_mul_le_mul_right ?_ h0
      linarith [c1.1, c2.2]
    · refine le_of_mul_le_mul_right ?_ h0
      linarith [c1.2, c2.1]
  all_goals
    have root : ∀ h : ℝ, 0 ≤ h → (h ^ 6) ^ (6 : ℝ)⁻¹ = h := fun h hh =>
      Real.pow_rpow_inv_natCast hh (by norm_num : (6 : ℕ) ≠ 0)
    have sixth : ∀ ρ : ℝ, 0 < ρ → ∃ h, 0 < h ∧ ρ = h ^ 6 := fun ρ hρ =>
      ⟨ρ ^ (6 : ℝ)⁻¹, Real.rpow_pos_of_pos hρ _,
        (Real.rpow_inv_natCast_pow hρ.le (by norm_num : (6 : ℕ) ≠ 0)).symm⟩
  · obtain ⟨h, hh, rfl⟩ := sixth ρ hρ
    simp only [root h hh.le, pow_six_rpow hh.le (r := 4 / 3) 8 (by norm_num)]
    refine ((hLt q hq h hh).const_mul (h ^ 8)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e := groundEnergy_scale q N hh
    rw [div_eq_iff (pow_ne_zero 2 hh.ne')] at e
    rw [e]
    field_simp
  · obtain ⟨h₁, h₁0, H⟩ := est ε hε
    refine ⟨h₁ ^ 6, pow_pos h₁0 6, fun q hq ρ hρ hle => ?_⟩
    obtain ⟨h, hh, rfl⟩ := sixth ρ hρ
    have hle' : h ≤ h₁ := le_of_pow_le_pow_left₀ (by norm_num) h₁0.le hle
    simp only [root h hh.le, pow_six_rpow hh.le (r := 4 / 3) 8 (by norm_num),
      pow_six_rpow hh.le (r := 3 / 2) 9 (by norm_num)]
    have e : h ^ 8 * L q h - (eCl * h ^ 8 + σ * h ^ 9) = h ^ 8 * (L q h - (eCl + σ * h)) := by
      ring
    rw [e, abs_mul, abs_of_pos (pow_pos hh 8),
      show ε * h ^ 9 = h ^ 8 * (ε * h) by ring]
    exact mul_le_mul_of_nonneg_left (H q hq h hh hle') (pow_nonneg hh.le 8)

/-- The first quantum correction of the dilute electron gas. -/
theorem target : Target :=
  target_of finiteTarget envelope_le_classical (fun _ ha _ hN => sepConf_nonempty ha hN)
    abs_classicalEnergy_le (fun _ hq _ hh => exists_limit hq hh)
    (fun _ ha _ hs => le_of_mem_zeroPointLimits ha hs)

end Results.DiluteGas
