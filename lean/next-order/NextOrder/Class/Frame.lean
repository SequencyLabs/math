module

public import NextOrder.Class.Potential
public import NextOrder.Stub.O1

/-!
# Bounds and cut-offs of the operator part for a periodic potential

* `exists_pots` (C12): `W` and `V` smooth and periodic, `W > 0`, satisfy the hypotheses `Pots` of
  the density theorem;
* `Ret.exists_bounds`: the bounds of `Pots` and of `Cut` as one sequence;
* `exists_frame` (C11): the setting `IsFrame` of the expansion for short times.  The time `t₁`
  depends on `W` and on the cut-offs only, not on `V`.

**Proof of the last statement.**  Let `0 < 2v₀ ≤ W`, let `W_n`, `V_n`, `m_n` be bounds of the
derivatives of order `n` of `W`, `V`, `m`, and `b = max(m₁, W₁ + 1)`.  Choose
`h₀ = min(1, v₀) / (1 + V₀ + V₁)`.  For `0 < h ≤ h₀` one has `h|V| ≤ min(1, v₀)`, so
`v₀ ≤ W + hV ≤ B + 1 ≤ K² - 1`, and `|∇(W + hV)| ≤ W₁ + 1 ≤ b`.  The bound `B₁ = b` of the class
does not depend on `V`, and `t₁` is chosen such that `4t₁ ≤ 1` and `4 b t₁ ≤ min(3/(8K), √v₀/2)`.
-/

set_option autoImplicit false

@[expose] public section

open Set
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

/-- C12.  Periodic smooth potentials satisfy the hypotheses of the density theorem. -/
theorem exists_pots {Λ : ℝ} (hW : Adm (.periodic Λ) W) {B : ℝ} (hB : ∀ x, W x ≤ B)
    (hV : SmoothPer (latt Λ) V) : ∃ v₀, Pots W V v₀ B := by
  have hΛ : 0 < Λ := hW.proper
  obtain ⟨v₀, h0, h1⟩ := exists_pos_le_of_periodic hΛ hW.smooth.continuous hW.pos hW.invariant
  exact ⟨v₀, {
    W_smooth := hW.smooth
    W_bdd := exists_bound_iteratedFDeriv hΛ hW.smooth hW.invariant
    V_smooth := hV.smooth
    V_bdd := exists_bound_iteratedFDeriv hΛ hV.smooth hV.invariant
    v₀_pos := h0
    lower := h1
    upper := hB }⟩

/-- Bounds of the derivatives as a class `CbB`. -/
theorem exists_cbB {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) : ∃ Bn : ℕ → ℝ, CbB 1 Bn f := by
  choose Bn hBn using h
  exact ⟨Bn, hf, fun n x => by simpa using hBn n x⟩

namespace Ret

/-- The bounds for one pair `W`, `V` and one cut-off as sequences. -/
theorem exists_bounds {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) : ∃ Bn : ℕ → ℝ,
    CbB 1 Bn C.m ∧ CbB 1 Bn W ∧ CbB 1 Bn V := by
  obtain ⟨B₁, h1⟩ := exists_cbB C.m_smooth C.m_bounded
  obtain ⟨B₂, h2⟩ := exists_cbB hW.W_smooth hW.W_bdd
  obtain ⟨B₃, h3⟩ := exists_cbB hW.V_smooth hW.V_bdd
  exact ⟨fun n => max (B₁ n) (max (B₂ n) (B₃ n)), h1.mono fun n => le_max_left _ _,
    h2.mono fun n => (le_max_left _ _).trans (le_max_right _ _),
    h3.mono fun n => (le_max_right _ _).trans (le_max_right _ _)⟩

end Ret

/-- The function `χ` of a pair of cut-offs, as a Schwartz function. -/
theorem Cut.isCut {B : ℝ} (C : Cut d B) : IsCut C.K C.χS where
  real p := Kinetic.conj_toTest _ _
  one p hp := by
    rw [Cut.χS, Kinetic.toTest_apply C.χ_smooth C.χ_compact, C.χ_eq p hp, Complex.ofReal_one]

/-- C11.  All bounds and cut-offs of the operator part, for one potential `W` and **before** `V` is
chosen: `t₁` depends on `W` and on the cut-offs only.  For each `V` there are then bounds `Bn` and
`h₀` such that `W + hV` is in one class `IsPot` for `h ≤ h₀`. -/
theorem exists_frame {Λ : ℝ} (hW : Adm (.periodic Λ) W) {B : ℝ} (hB : ∀ x, W x ≤ B) (C : Cut d B) :
    ∃ v₀ t₁ : ℝ, 0 < v₀ ∧ 0 < t₁ ∧ ∀ t₀, 0 < t₀ → t₀ ≤ t₁ → ∀ V, SmoothPer (latt Λ) V →
      ∃ (Bn : ℕ → ℝ) (h₀ : ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧
        (∀ h, 0 < h → h ≤ h₀ → IsPot Bn C.K v₀ fun x => W x + h * V x) ∧
        ∀ k, IsSmoother t₀ k → IsFrame Bn C.K v₀ t₀ C.m C.χS k := by
  have hΛ : 0 < Λ := hW.proper
  have hK := C.K_pos
  obtain ⟨v, hv, hvW⟩ := exists_pos_le_of_periodic hΛ hW.smooth.continuous hW.pos hW.invariant
  obtain ⟨Bm, hm⟩ := exists_cbB C.m_smooth C.m_bounded
  obtain ⟨BW, hBW⟩ := exists_cbB hW.smooth
    (exists_bound_iteratedFDeriv hΛ hW.smooth hW.invariant)
  have hBW1 := hBW.nonneg zero_le_one 1
  set b : ℝ := max (Bm 1) (BW 1 + 1) with hb
  have hb0 : 0 < b := lt_max_of_lt_right (by linarith)
  set r : ℝ := min (3 / (8 * C.K)) (√(v / 2) / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨v / 2, min (1 / 4) (r / (4 * b)), half_pos hv, lt_min (by norm_num) (by positivity),
    fun t₀ ht₀ ht₁ V hV => ?_⟩
  obtain ⟨BV, hBV⟩ := exists_cbB hV.smooth
    (exists_bound_iteratedFDeriv hΛ hV.smooth hV.invariant)
  have hV0 := hBV.nonneg zero_le_one 0
  have hV1 := hBV.nonneg zero_le_one 1
  have hs : 0 < 1 + BV 0 + BV 1 := by linarith
  have hmin : 0 < min 1 (v / 2) := lt_min one_pos (half_pos hv)
  refine ⟨fun n => if n = 1 then b else max (Bm n) (BW n + BV n),
    min 1 (v / 2) / (1 + BV 0 + BV 1), div_pos hmin hs, ?_, fun h hh hh₀ => ?_, fun k hk => ?_⟩
  · exact (div_le_self hmin.le (by linarith)).trans (min_le_left _ _)
  · have h1 : h * (1 + BV 0 + BV 1) ≤ min 1 (v / 2) := (le_div_iff₀ hs).1 hh₀
    have h2 : h * (1 + BV 0 + BV 1) ≤ 1 := h1.trans (min_le_left _ _)
    have h3 : h * (1 + BV 0 + BV 1) ≤ v / 2 := h1.trans (min_le_right _ _)
    have h4 : 0 ≤ h * BV 0 := by positivity
    have h5 : 0 ≤ h * BV 1 := by positivity
    have h6 : ∀ x, |h * V x| ≤ h * BV 0 := fun x => by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (hBV.abs_le x) hh.le
    refine ⟨(hBW.add zero_le_one (hBV.const_mul h)).mono fun n => ?_, fun x => ?_, fun x => ?_⟩
    · rw [abs_of_pos hh]
      split_ifs with hn
      · subst hn
        exact le_max_of_le_right (by linarith)
      · refine le_max_of_le_right (add_le_add le_rfl ?_)
        exact mul_le_of_le_one_left (hBV.nonneg zero_le_one n) (by linarith)
    · have := (abs_le.1 (h6 x)).1
      have := hvW x
      linarith
    · have := (abs_le.1 (h6 x)).2
      have := hB x
      have := C.gap
      linarith
  · exact
      { hv := half_pos hv
        hK := hK
        ht₀ := ht₀
        ht₀' := by linarith [ht₁.trans (min_le_left _ _)]
        small := by
          have h1 := (le_div_iff₀ (by positivity)).1 (ht₁.trans (min_le_right _ _))
          rw [ite_eq_left rfl]
          linarith
        hm := ⟨hm.mono fun n => by
          split_ifs with hn
          · subst hn; exact le_max_left _ _
          · exact le_max_left _ _, C.m_eq, C.m_ge⟩
        hχ := C.isCut
        hk := hk }

end NextOrder
