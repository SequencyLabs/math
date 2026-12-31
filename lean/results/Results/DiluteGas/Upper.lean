import Results.DiluteGas.Gaussian
import Results.DiluteGas.Points
import Results.DiluteGas.Upper.Gauss
import Results.DiluteGas.Upper.Place

/-! Package C13: the upper bound `E_{N,q}(h) ≤ F_N^{(a)}(h) + C (N h^(6/5) + N^(2/3) h)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- The upper bound `gse ≤ envelope + C (N h^(6/5) + N^(2/3) h)`. -/
theorem upper_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 25) : ∃ C h₀ : ℝ, 0 < h₀ ∧
    ∀ q N : ℕ, 1 ≤ q → 1 ≤ N → ∀ h, 0 < h → h ≤ h₀ →
      gse q N h ≤ envelope a N h + C * (N * h ^ (6 / 5 : ℝ) + N ^ (2 / 3 : ℝ) * h) := by
  obtain ⟨C₄, h₁, h₁0, Henv⟩ := envelope_le_classical
  obtain ⟨Cg, Hg⟩ := exists_gaussian_state ha
  obtain ⟨Cc, hCc, C₂, hC₂, Hplace⟩ := Upper.place_step
  set CZ : ℝ := max C₄ 0 + 1 with hCZdef
  have hCZ : 0 ≤ CZ := by
    have := le_max_right C₄ 0
    linarith
  set C₅ : ℝ := 5 / 2 + max Cg 0 * (1 + √((CZ + 3) / 2)) with hC₅def
  have hC₅ : 0 ≤ C₅ := by
    have := le_max_right Cg 0
    positivity
  set D : ℝ := 1 + C₅ + Cc * 1000 ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨max D (8200000 * C₂),
    min (min h₁ 1) (min (1 / 2000 ^ 2) (1 / (8 * C₂))),
    lt_min (lt_min h₁0 one_pos) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro q N hq hN h hh hle
  have hle1 : h ≤ h₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : h ≤ 1 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : h ≤ 1 / 2000 ^ 2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle4 : C₂ * h ≤ 1 / 8 := by
    have h4 : h ≤ 1 / (8 * C₂) := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hP : h ^ 2 ≤ h ^ (6 / 5 : ℝ) := (Upper.pow_facts hh hle2).2.2.2.2
  set P : ℝ := h ^ (6 / 5 : ℝ) with hPdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hh.le _
  have hNh : N * h ^ 2 ≤ N * P := mul_le_mul_of_nonneg_left hP hN0
  -- a configuration that almost attains the envelope
  have hne : ((fun x => potential N 1 x + h * zeroPoint N x) ''
      {x ∈ configurations N | ∀ i j, i ≠ j → a ≤ ‖x i - x j‖}).Nonempty :=
    (sepConf_nonempty ha' hN).image _
  have hlt : envelope a N h < envelope a N h + N * h ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    have := mul_pos this (pow_pos hh 2)
    linarith
  obtain ⟨_, ⟨X, hX, rfl⟩, hXe⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨⟨hinj, hball⟩, hsep⟩ := hX
  dsimp only at hXe
  -- its zero-point energy is of order `N`
  have hZ : zeroPoint N X = ∑ k, √(max ((hessian_isHermitian hinj).eigenvalues k) 0 / 2) :=
    zeroPoint_eq_sum hinj
  have hU : classicalEnergy N ≤ potential N 1 X :=
    (isGLB_classicalEnergy N).1 ⟨X, ⟨hinj, hball⟩, rfl⟩
  have hZN : zeroPoint N X ≤ CZ * N := by
    have h2 := Henv a ha ha' N hN h hh hle1
    have h3 : C₄ * N * h ≤ max C₄ 0 * N * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0) hh.le
    have h4 : N * h ^ 2 ≤ N * h := by
      refine mul_le_mul_of_nonneg_left ?_ hN0
      rw [sq]
      exact mul_le_of_le_one_left hh.le hle2
    have h5 : h * zeroPoint N X ≤ h * (CZ * N) := by
      have e : h * (CZ * N) = max C₄ 0 * N * h + N * h := by
        rw [hCZdef]
        ring
      linarith
    exact le_of_mul_le_mul_left h5 hh
  -- the Gaussian state at `X`, then the state in the ball
  obtain ⟨ψ, hψ, hψi, hψe⟩ := Upper.gauss_step (X := X) (Cg := Cg) hN hh hle2 hCZ _ _ hZ hZN
    (Hg hinj hsep)
  obtain ⟨Ψ, hΨ, ⟨T, hT, hT', hs⟩, hΨe⟩ := Hplace (q := q) hq hN hh hle3 hle4 hψ hψi
  have hgse := gse_le_of_state (h := h) hN hΨ hT hT' hs
  rw [ext_eq hball] at hψe
  rw [← hC₅def, ← hPdef] at hψe
  have h6 : Cc * 1000 ^ 2 * (N * h ^ 2) ≤ Cc * 1000 ^ 2 * (N * P) :=
    mul_le_mul_of_nonneg_left hNh (mul_nonneg hCc (by norm_num))
  have hQ0 : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) * h := mul_nonneg (Real.rpow_nonneg hN0 _) hh.le
  have h7 : D * (N * P) + 8200000 * C₂ * ((N : ℝ) ^ (2 / 3 : ℝ) * h)
      ≤ max D (8200000 * C₂) * (N * P + (N : ℝ) ^ (2 / 3 : ℝ) * h) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hN0 hP0))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ0)
  have e : D * (N * P) = N * P + C₅ * (N * P) + Cc * 1000 ^ 2 * (N * P) := by
    rw [hD]
    ring
  linarith

end Results.DiluteGas
