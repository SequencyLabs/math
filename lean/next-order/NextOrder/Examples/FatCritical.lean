module

public import NextOrder.Examples.OneScale
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A smooth function with a fat critical set (node X09)

`exists_fat_critical`: Lemmas 10.2 and 10.3 of the paper in one.  There are a smooth function `k`
and a closed set `K ⊆ [0,1]` of measure at least `1/2` with `k' = 0` on `K` and
`∫_K exp (i ξ k(y)) dy → 0` for `ξ → ∞`.

Construction.  At level `n` every cell of the grid with `gridN n` cells of `[0,1]` is divided into
`digitBase n` smaller cells, and the last `digitBase n * gapSize n` of them are removed; `K` is what
remains (`fatSet`).  The function `k` (`fatFun`) is a sum over the levels of smooth staircases of
height `stepHeight n`, which vary only in the gaps.  On `K` its value is, up to a constant,
`∑ n, stepHeight n * a n (digit of level n)`, with the points `a n i` from `one_scale`.  The
oscillating integral factorises in the digits, so every single level bounds it, and level `n`
gives the bound `2^(-n)` for the frequencies between `freqBound n` and `freqBound (n + 1)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Complex (I)
open scoped ENNReal NNReal Real ContDiff

namespace NextOrder.Ex

/-! ### The smooth step -/

theorem deriv_smoothTransition_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
  rw [Real.smoothTransition.zero_of_nonpos ht]; exact Real.smoothTransition.nonneg x

theorem deriv_smoothTransition_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => ?_)
  rw [Real.smoothTransition.one_of_one_le ht]; exact Real.smoothTransition.le_one x

/-- All derivatives of the smooth step are bounded. -/
theorem exists_bound_iteratedDeriv_smoothTransition (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |iteratedDeriv j Real.smoothTransition t| ≤ C := by
  rcases j with _ | j
  · refine ⟨1, zero_le_one, fun t => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  · have hc : HasCompactSupport (deriv Real.smoothTransition) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
      intro t ht
      by_contra hcon
      rw [mem_Icc, not_and_or, not_le, not_le] at hcon
      rcases hcon with h | h
      · exact ht (deriv_smoothTransition_of_nonpos h.le)
      · exact ht (deriv_smoothTransition_of_one_le h.le)
    have hs : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
      (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2
    obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun t => ?_⟩
    rw [iteratedDeriv_succ', ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC t

/-! ### Smooth staircases -/

/-- The smooth staircase: on `{y ∈ [0,1] | fract (y N) ≤ 1 - g}` it is `α ⌊y N⌋₊ - α 0`. -/
noncomputable def stair (α : ℕ → ℝ) (N : ℕ) (g y : ℝ) : ℝ :=
  ∑ J ∈ Finset.range N, (α (J + 1) - α J) * Real.smoothTransition ((N / g) * y + (1 - (J + 1) / g))

theorem contDiff_stair (α : ℕ → ℝ) (N : ℕ) (g : ℝ) : ContDiff ℝ ∞ (stair α N g) := by
  unfold stair
  refine ContDiff.sum fun J _ => contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_)
  fun_prop

theorem abs_iteratedDeriv_stair_le {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Icc (0 : ℝ) 1) (N : ℕ) {g : ℝ}
    (hg : 0 < g) {j : ℕ} {C : ℝ} (hC : ∀ t, |iteratedDeriv j Real.smoothTransition t| ≤ C) (y : ℝ) :
    |iteratedDeriv j (stair α N g) y| ≤ N * ((N / g) ^ j * C) := by
  have hsm (c : ℝ) : ContDiff ℝ ∞ fun y : ℝ => Real.smoothTransition (y + c) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hsm' (a c : ℝ) : ContDiff ℝ ∞ fun y : ℝ => Real.smoothTransition (a * y + c) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 : iteratedDeriv j (stair α N g) y = ∑ J ∈ Finset.range N, (α (J + 1) - α J) *
      ((N / g) ^ j * iteratedDeriv j Real.smoothTransition ((N / g) * y + (1 - (J + 1) / g))) := by
    unfold stair
    rw [iteratedDeriv_fun_sum fun J _ =>
      ((contDiff_const.mul (hsm' _ _)).of_le (by exact_mod_cast le_top)).contDiffAt]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have := iteratedDeriv_comp_const_mul (n := j)
      ((hsm (1 - ((J : ℝ) + 1) / g)).of_le (by exact_mod_cast le_top)) (N / g)
    rw [this]
    simp only [iteratedDeriv_comp_add_const]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (N / g) ^ j * C) fun J _ => ?_).trans (by simp)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N / g) ^ j)]
  have h2 : |α (J + 1) - α J| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hα (J + 1)).1, (hα (J + 1)).2, (hα J).1, (hα J).2]
  calc _ ≤ 1 * ((N / g) ^ j * C) := by gcongr; exact hC _
    _ = _ := one_mul _

section
variable {N : ℕ} {g y : ℝ}

theorem stair_arg (hg : 0 < g) (hy : 0 ≤ y) (h : Int.fract (y * N) ≤ 1 - g) (J : ℕ) :
    (J < ⌊y * N⌋₊ ∧ 1 ≤ (N / g) * y + (1 - (J + 1) / g)) ∨
      (⌊y * N⌋₊ ≤ J ∧ (N / g) * y + (1 - (J + 1) / g) ≤ 0) := by
  have h0 : 0 ≤ y * N := by positivity
  have h1 : Int.fract (y * N) = y * N - ⌊y * N⌋₊ := by
    rw [Int.fract, natCast_floor_eq_intCast_floor h0]
  have h2 : (N / g) * y + (1 - (J + 1) / g) = 1 + (y * N - (J + 1)) / g := by
    field_simp; ring
  rw [h2]
  rcases lt_or_ge J ⌊y * N⌋₊ with hJ | hJ
  · refine Or.inl ⟨hJ, ?_⟩
    have : ((J : ℝ) + 1) ≤ ⌊y * N⌋₊ := by exact_mod_cast hJ
    have h3 : 0 ≤ y * N - (J + 1) := by linarith [Nat.floor_le h0]
    have : 0 ≤ (y * N - (J + 1)) / g := by positivity
    linarith
  · refine Or.inr ⟨hJ, ?_⟩
    have : (⌊y * N⌋₊ : ℝ) ≤ J := by exact_mod_cast hJ
    have h3 : (y * N - (J + 1)) / g ≤ -1 := by
      rw [div_le_iff₀ hg]; linarith
    linarith

theorem stair_eq (α : ℕ → ℝ) (hg : 0 < g) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : Int.fract (y * N) ≤ 1 - g) : stair α N g y = α ⌊y * N⌋₊ - α 0 := by
  have hle : ⌊y * N⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ?_
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith [hy.2]
  rw [← Finset.sum_range_sub α, stair, ← Finset.sum_subset (Finset.range_mono hle)]
  · refine Finset.sum_congr rfl fun J hJ => ?_
    rcases stair_arg hg hy.1 h J with h1 | h1
    · rw [Real.smoothTransition.one_of_one_le h1.2, mul_one]
    · exact absurd (Finset.mem_range.1 hJ) (not_lt.2 h1.1)
  · intro J _ hJ
    rcases stair_arg hg hy.1 h J with h1 | h1
    · exact absurd (Finset.mem_range.2 h1.1) hJ
    · rw [Real.smoothTransition.zero_of_nonpos h1.2, mul_zero]

theorem deriv_stair (α : ℕ → ℝ) (hg : 0 < g) (hy : 0 ≤ y)
    (h : Int.fract (y * N) ≤ 1 - g) : deriv (stair α N g) y = 0 := by
  refine HasDerivAt.deriv ?_
  have h0 : (0 : ℝ) = ∑ J ∈ Finset.range N, (α (J + 1) - α J) * (0 * (N / g * 1)) := by simp
  rw [h0]
  unfold stair
  refine HasDerivAt.fun_sum fun J _ => HasDerivAt.const_mul _ ?_
  have h1 : deriv Real.smoothTransition ((N / g) * y + (1 - (J + 1) / g)) = 0 := by
    rcases stair_arg hg hy h J with h1 | h1
    · exact deriv_smoothTransition_of_one_le h1.2
    · exact deriv_smoothTransition_of_nonpos h1.2
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((N / g) * y + (1 - (J + 1) / g))).hasDerivAt
  rw [h1] at h2
  exact h2.comp y (((hasDerivAt_id y).const_mul _).add_const _)

end

/-! ### The numbers of the construction -/

/-- Number of digits at level `n`. -/
def digitBase (n : ℕ) : ℕ := 2 ^ (6 * n + 6)

/-- Number of cells at level `n`: the product of `digitBase j`, `j < n`. -/
def gridN (n : ℕ) : ℕ := 2 ^ (3 * n * (n + 1))

/-- Relative size of the gap in each cell of level `n`. -/
noncomputable def gapSize (n : ℕ) : ℝ := 1 / 2 ^ (n + 2)

/-- Number of digits that are kept at level `n`: `digitBase n * (1 - gapSize n)`. -/
def digitKeep (n : ℕ) : ℕ := 2 ^ (6 * n + 6) - 2 ^ (5 * n + 4)

/-- Height of the steps at level `n`. -/
noncomputable def stepHeight (n : ℕ) : ℝ := 1 / 2 ^ (2 ^ n)

theorem digitBase_pos (n : ℕ) : 0 < digitBase n := by unfold digitBase; positivity
theorem gridN_pos (n : ℕ) : 0 < gridN n := by unfold gridN; positivity
theorem gapSize_pos (n : ℕ) : 0 < gapSize n := by unfold gapSize; positivity
theorem stepHeight_pos (n : ℕ) : 0 < stepHeight n := by unfold stepHeight; positivity

theorem gapSize_le (n : ℕ) : gapSize n ≤ 1 / 4 := by
  unfold gapSize
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  rw [pow_add]
  gcongr
  linarith

theorem gridN_succ (n : ℕ) : gridN (n + 1) = gridN n * digitBase n := by
  unfold gridN digitBase; rw [← pow_add]; congr 1; ring

theorem exists_gridN_mul {j n : ℕ} (h : j ≤ n) : ∃ q, 0 < q ∧ gridN n = gridN j * q := by
  obtain ⟨q, hq⟩ : gridN j ∣ gridN n := pow_dvd_pow 2 (by gcongr)
  refine ⟨q, Nat.pos_of_ne_zero ?_, hq⟩
  rintro rfl
  exact (gridN_pos n).ne' (by simpa using hq)

theorem digitKeep_eq (n : ℕ) : (digitKeep n : ℝ) = digitBase n * (1 - gapSize n) := by
  have h : 2 ^ (5 * n + 4) ≤ 2 ^ (6 * n + 6) := Nat.pow_le_pow_right two_pos (by omega)
  unfold digitKeep digitBase gapSize
  rw [Nat.cast_sub h]
  have h2 : (2 : ℝ) ^ (6 * n + 6) = 2 ^ (5 * n + 4) * 2 ^ (n + 2) := by
    rw [← pow_add]; congr 1; ring
  push_cast
  rw [h2]
  field_simp

theorem digitKeep_le (n : ℕ) : digitKeep n ≤ digitBase n := Nat.sub_le _ _

theorem summable_stepHeight : Summable stepHeight := by
  refine Summable.of_nonneg_of_le (fun n => (stepHeight_pos n).le) (fun n => ?_)
    (summable_geometric_two)
  unfold stepHeight
  rw [one_div_pow]
  gcongr
  · exact one_le_two
  · exact Nat.lt_two_pow_self.le

/-! ### The closed set -/

/-- The closed set `K` of the construction: at every level the last part of every cell is
removed. -/
def fatSet : Set ℝ := {y | y ∈ Icc (0 : ℝ) 1 ∧ ∀ n, Int.fract (y * gridN n) ≤ 1 - gapSize n}

theorem isClosed_fract_le {c : ℝ} (hc : 0 ≤ c) : IsClosed {x : ℝ | Int.fract x ≤ c} := by
  have h : {x : ℝ | Int.fract x ≤ c}ᶜ = ⋃ j : ℤ, Ioo (j + c) (j + 1) := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, mem_Ioo]
    constructor
    · intro hx
      exact ⟨⌊x⌋, by linarith [Int.self_sub_floor x], Int.lt_floor_add_one x⟩
    · rintro ⟨j, h1, h2⟩
      have : ⌊x⌋ = j := Int.floor_eq_iff.2 ⟨by linarith, h2⟩
      rw [Int.fract, this]; linarith
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion fun j => isOpen_Ioo

theorem isClosed_fatSet : IsClosed fatSet := by
  have h : fatSet = Icc (0 : ℝ) 1 ∩
      ⋂ n, (fun y : ℝ => y * gridN n) ⁻¹' {x | Int.fract x ≤ 1 - gapSize n} := by
    ext y; simp [fatSet]
  rw [h]
  refine isClosed_Icc.inter (isClosed_iInter fun n => ?_)
  exact (isClosed_fract_le (by linarith [gapSize_le n])).preimage (by fun_prop)

theorem volume_fract_gt_le {N : ℕ} (hN : 0 < N) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    volume {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ 1 - g < Int.fract (y * N)} ≤ ENNReal.ofReal g := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ 1 - g < Int.fract (y * N)} ⊆
      ⋃ J ∈ Finset.range N, Ioo ((J + 1 - g) / N) (((J : ℝ) + 1) / N) := by
    rintro y ⟨hy, h⟩
    have h0 : 0 ≤ y * N := mul_nonneg hy.1 hN'.le
    have h1 : Int.fract (y * N) = y * N - ⌊y * N⌋₊ := by
      rw [Int.fract, natCast_floor_eq_intCast_floor h0]
    have hlt : ⌊y * N⌋₊ < N := by
      rw [Nat.floor_lt h0]
      rcases hy.2.lt_or_eq with h2 | rfl
      · nlinarith
      · simp at h; linarith
    simp only [mem_iUnion, Finset.mem_range]
    refine ⟨⌊y * N⌋₊, hlt, ?_, ?_⟩
    · rw [div_lt_iff₀ hN']; linarith
    · rw [lt_div_iff₀ hN']; exact Nat.lt_floor_add_one _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h1 (J : ℕ) : volume (Ioo ((J + 1 - g) / N) (((J : ℝ) + 1) / N)) =
      ENNReal.ofReal (g / N) := by
    rw [Real.volume_Ioo]; congr 1; ring
  simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN'.le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem le_volume_fatSet : ENNReal.ofReal (1 / 2) ≤ volume fatSet := by
  have hs : HasSum gapSize (1 / 2) := by
    have := (hasSum_geometric_two).mul_left (1 / 4 : ℝ)
    convert this using 1
    · ext n; unfold gapSize; rw [pow_add, one_div_pow]; ring
    · norm_num
  have h1 : volume (Icc (0 : ℝ) 1 \ fatSet) ≤ ENNReal.ofReal (1 / 2) := by
    have hsub : Icc (0 : ℝ) 1 \ fatSet ⊆
        ⋃ n, {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ 1 - gapSize n < Int.fract (y * gridN n)} := by
      rintro y ⟨hy, h⟩
      simp only [fatSet, mem_ofPred_eq, not_and, not_forall, not_le] at h
      obtain ⟨n, hn⟩ := h hy
      exact mem_iUnion.2 ⟨n, hy, hn⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => (gapSize_pos n).le) hs.summable]
    exact tsum_le_tsum fun n =>
      volume_fract_gt_le (gridN_pos n) (gapSize_pos n) ((gapSize_le n).trans (by norm_num))
  have h2 : ENNReal.ofReal 1 ≤ volume fatSet + ENNReal.ofReal (1 / 2) := by
    calc ENNReal.ofReal 1 = volume (Icc (0 : ℝ) 1) := by simp
      _ ≤ volume (fatSet ∪ (Icc (0 : ℝ) 1 \ fatSet)) := measure_mono (by
        rw [union_sdiff_self]; exact subset_union_right)
      _ ≤ volume fatSet + volume (Icc (0 : ℝ) 1 \ fatSet) := measure_union_le _ _
      _ ≤ _ := by gcongr
  have h3 : ENNReal.ofReal 1 = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h3] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

/-! ### Digits -/

/-- The digit of `y` at level `n`. -/
noncomputable def dig (n : ℕ) (y : ℝ) : ℕ := ⌊y * gridN (n + 1)⌋₊ % digitBase n

theorem measurable_dig (n : ℕ) : Measurable (dig n) :=
  (measurable_from_nat (f := fun i => i % digitBase n)).comp
    (Measurable.nat_floor (measurable_id.mul_const _))

theorem dig_lt_iff {n : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    dig n y < digitKeep n ↔ Int.fract (y * gridN n) < 1 - gapSize n := by
  have hb : (0 : ℝ) < digitBase n := by exact_mod_cast digitBase_pos n
  have h0 : 0 ≤ y * gridN n := by positivity
  have h1 : y * gridN n = Int.fract (y * gridN n) + ⌊y * gridN n⌋₊ := by
    rw [Int.fract, natCast_floor_eq_intCast_floor h0]; ring
  set f := Int.fract (y * gridN n) with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have h2 : y * gridN (n + 1) = f * digitBase n + (⌊y * gridN n⌋₊ * digitBase n : ℕ) := by
    rw [gridN_succ]; push_cast; linear_combination (digitBase n : ℝ) * h1
  have h3 : dig n y = ⌊f * digitBase n⌋₊ := by
    rw [dig, h2, Nat.floor_add_natCast (by positivity), Nat.add_mul_mod_self_right]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.floor_lt (by positivity)]; nlinarith
  rw [h3, Nat.floor_lt (by positivity), digitKeep_eq, mul_comm f, mul_lt_mul_iff_right₀ hb]

/-- The points all of whose digits are kept. -/
def coreSet : Set ℝ := {y | ∀ n, dig n y < digitKeep n}

theorem measurableSet_coreSet : MeasurableSet coreSet := by
  have : coreSet = ⋂ n, {y | dig n y < digitKeep n} := by ext; simp [coreSet]
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_lt (measurable_dig n) measurable_const

theorem core_subset_fatSet : Ico (0 : ℝ) 1 ∩ coreSet ⊆ fatSet := fun _ hy =>
  ⟨Ico_subset_Icc_self hy.1, fun n => ((dig_lt_iff hy.1.1).1 (hy.2 n)).le⟩

theorem fatSet_ae_eq : fatSet =ᵐ[volume] (Ico (0 : ℝ) 1 ∩ coreSet : Set ℝ) := by
  have h0 : (Ico (0 : ℝ) 1 ∩ coreSet : Set ℝ) ≤ᵐ[volume] fatSet :=
    core_subset_fatSet.eventuallySubset
  refine Filter.EventuallySubset.antisymm ?_ h0
  have hc : (⋃ n : ℕ, ⋃ j : ℤ, {((j : ℝ) + (1 - gapSize n)) / gridN n}).Countable :=
    countable_iUnion fun n => countable_iUnion fun j => countable_singleton _
  have h1 : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
  filter_upwards [h1, hc.ae_notMem volume] with y hy1 hy2 hy
  refine ⟨⟨hy.1.1, lt_of_le_of_ne hy.1.2 hy1⟩, fun n => (dig_lt_iff hy.1.1).2 ?_⟩
  refine lt_of_le_of_ne (hy.2 n) fun hcon => hy2 ?_
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⌊y * gridN n⌋, ?_⟩⟩
  have : (0 : ℝ) < gridN n := by exact_mod_cast gridN_pos n
  rw [mem_singleton_iff, eq_div_iff this.ne', ← hcon, Int.fract]; ring

/-! ### Integrals over digits -/

/-- If a function on `[0,1)` is the product of a function of the digits before one digit, a
function of this digit, and a function of the digits after it (that is, of period `1/(N b)`), then
its integral is bounded by the mean over this one digit. -/
theorem norm_integral_digits_le (N b : ℕ) (hN : 0 < N) (hb : 0 < b) (P Q : ℕ → ℂ)
    (R : ℝ → ℂ) (hP : ∀ c, ‖P c‖ ≤ 1) (hR : ∀ y, ‖R y‖ ≤ 1) (hRm : Measurable R)
    (hper : ∀ y, R (y + 1 / (N * b)) = R y) :
    ‖∫ y in Ico (0 : ℝ) 1, P ⌊y * N⌋₊ * Q (⌊y * (N * b)⌋₊ % b) * R y‖ ≤
      ‖∑ i ∈ Finset.range b, Q i‖ / b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set w : ℝ := 1 / (N * b) with hw
  have hw0 : 0 < w := by positivity
  set f : ℝ → ℂ := fun y => P ⌊y * N⌋₊ * Q (⌊y * (N * b)⌋₊ % b) * R y with hf
  let I : ℂ := ∫ y in (0 : ℝ)..w, R y
  have hIle : ‖I‖ ≤ w := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := w) (C := 1)
      (f := R) (fun x _ => hR x)
    simpa [abs_of_pos hw0] using this
  have hRi : ∀ a c : ℝ, IntervalIntegrable R volume a c := fun a c =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hRm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hR x)
  have hshift : ∀ J : ℕ, ∫ y in (J * w)..((J + 1 : ℕ) * w), R y = I := by
    intro J
    have hp : Function.Periodic R w := hper
    have h1 : ((J + 1 : ℕ) : ℝ) * w = J * w + w := by push_cast; ring
    rw [h1, hp.intervalIntegral_add_eq (J * w) 0, zero_add]
  have hval : ∀ J : ℕ, ∀ y ∈ Ico (J * w) ((J + 1 : ℕ) * w),
      ⌊y * (N * b)⌋₊ = J ∧ ⌊y * N⌋₊ = J / b := by
    intro J y hy
    have h1 : ⌊y * (N * b)⌋₊ = J := by
      have h0 : (0 : ℝ) ≤ y := (by positivity : (0 : ℝ) ≤ J * w).trans hy.1
      rw [Nat.floor_eq_iff (mul_nonneg h0 (by positivity))]
      have e1 : (J * w) * (N * b) = J := by rw [hw]; field_simp
      have e2 : (((J + 1 : ℕ) : ℝ) * w) * (N * b) = J + 1 := by rw [hw]; push_cast; field_simp
      constructor
      · rw [← e1]; exact mul_le_mul_of_nonneg_right hy.1 (by positivity)
      · rw [← e2]; exact mul_lt_mul_of_pos_right hy.2 (by positivity)
    refine ⟨h1, ?_⟩
    have h2 : y * N = y * (N * b) / b := by field_simp
    rw [h2, Nat.floor_div_natCast, h1]
  have hcell : ∀ J : ℕ, ∫ y in (J * w)..((J + 1 : ℕ) * w), f y = P (J / b) * Q (J % b) * I := by
    intro J
    have hle : (J : ℝ) * w ≤ ((J + 1 : ℕ) : ℝ) * w := by push_cast; nlinarith
    rw [← hshift J, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
      ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
    obtain ⟨h1, h2⟩ := hval J y hy
    simp only [hf, h1, h2]
  have hfi : ∀ J : ℕ, IntervalIntegrable f volume (J * w) ((J + 1 : ℕ) * w) := by
    intro J
    have hle : (J : ℝ) * w ≤ ((J + 1 : ℕ) : ℝ) * w := by push_cast; nlinarith
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hle]
    have := (intervalIntegrable_iff_integrableOn_Ico_of_le hle).1
      ((hRi (J * w) ((J + 1 : ℕ) * w)).const_mul (P (J / b) * Q (J % b)))
    refine this.congr_fun (fun y hy => ?_) measurableSet_Ico
    obtain ⟨h1, h2⟩ := hval J y hy
    simp only [hf, h1, h2]
  have htot : ∫ y in Ico (0 : ℝ) 1, f y =
      ∑ J ∈ Finset.range (N * b), P (J / b) * Q (J % b) * I := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun J : ℕ => (J : ℝ) * w) (n := N * b) (fun J _ => hfi J)
    have h2 : ((N * b : ℕ) : ℝ) * w = 1 := by rw [hw]; push_cast; field_simp
    simp only [Nat.cast_zero, zero_mul, h2] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun J _ => hcell J
  rw [htot]
  have hsum : ∑ J ∈ Finset.range (N * b), P (J / b) * Q (J % b) * I =
      (∑ c ∈ Finset.range N, P c) * (∑ i ∈ Finset.range b, Q i) * I := by
    rw [← Finset.sum_mul]
    congr 1
    clear hP
    clear_value f w I
    clear hw hf hN hN' htot hcell hfi hval hshift hIle hper
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_mul, Nat.one_mul, Finset.sum_range_add (M := ℂ), ih, Finset.sum_range_succ,
        add_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [mul_comm n b, Nat.mul_add_div hb, Nat.div_eq_of_lt hi', Nat.mul_add_mod,
        Nat.mod_eq_of_lt hi', add_zero]
  rw [hsum, norm_mul, norm_mul]
  have h1 : ‖∑ c ∈ Finset.range N, P c‖ ≤ N := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hP c).trans (by simp))
  calc _ ≤ N * ‖∑ i ∈ Finset.range b, Q i‖ * w := by gcongr
    _ = _ := by rw [hw]; field_simp

theorem dig_of_lt {j n : ℕ} (hj : j < n) (y : ℝ) :
    dig j ((⌊y * gridN n⌋₊ : ℝ) / gridN n) = dig j y := by
  obtain ⟨q, hq, h⟩ := exists_gridN_mul (Nat.succ_le_of_lt hj)
  have hN : (0 : ℝ) < gridN (j + 1) := by exact_mod_cast gridN_pos _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((⌊y * gridN n⌋₊ : ℝ) / gridN n) * gridN (j + 1) = (⌊y * gridN n⌋₊ : ℝ) / q := by
    rw [Nat.succ_eq_add_one] at h
    rw [h]; push_cast; field_simp
  have h2 : y * gridN (j + 1) = y * gridN n / q := by
    rw [Nat.succ_eq_add_one] at h
    rw [h]; push_cast; field_simp
  rw [dig, dig, h1, h2, Nat.floor_div_eq_div, Nat.floor_div_natCast]

theorem dig_of_gt {j n : ℕ} (hj : n ≤ j) {y : ℝ} (hy : 0 ≤ y) :
    dig j (Int.fract (y * gridN n) / gridN n) = dig j y := by
  obtain ⟨q, hq, h⟩ := exists_gridN_mul hj
  have hN : (0 : ℝ) < gridN n := by exact_mod_cast gridN_pos _
  have h0 : 0 ≤ y * gridN n := by positivity
  have hf := Int.fract_nonneg (y * gridN n)
  have h1 : y * gridN n = Int.fract (y * gridN n) + ⌊y * gridN n⌋₊ := by
    rw [Int.fract, natCast_floor_eq_intCast_floor h0]; ring
  have h2 : Int.fract (y * gridN n) / gridN n * gridN (j + 1) =
      Int.fract (y * gridN n) * (q * digitBase j) := by
    rw [gridN_succ, h]; push_cast; field_simp
  have h3 : y * gridN (j + 1) = Int.fract (y * gridN n) * (q * digitBase j) +
      (⌊y * gridN n⌋₊ * q * digitBase j : ℕ) := by
    rw [gridN_succ, h]; push_cast; linear_combination ((q : ℝ) * digitBase j) * h1
  rw [dig, dig, h2, h3, Nat.floor_add_natCast (by positivity), Nat.add_mul_mod_self_right]

/-- A bounded sequence with the weights `stepHeight` is summable. -/
theorem summable_stepHeight_mul {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    Summable fun n => stepHeight n * f n := by
  refine Summable.of_norm_bounded summable_stepHeight fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stepHeight_pos n)]
  exact mul_le_of_le_one_right (stepHeight_pos n).le (hf n)

open Classical in
/-- One level controls the whole integral. -/
theorem norm_integral_level_le {a : ℕ → ℕ → ℝ} (ha : ∀ n i, |a n i| ≤ 1) (ξ : ℝ) (n : ℕ) :
    ‖∫ y in Ico (0 : ℝ) 1, coreSet.indicator
        (fun y => Complex.exp (I * (ξ * ∑' j, stepHeight j * a j (dig j y) : ℝ))) y‖ ≤
      ‖∑ i ∈ Finset.range (digitKeep n), Complex.exp (I * (ξ * (stepHeight n * a n i) : ℝ))‖ /
        digitBase n := by
  let P : ℕ → ℂ := fun c => if ∀ j < n, dig j ((c : ℝ) / gridN n) < digitKeep j then
    Complex.exp (I * (ξ * ∑ j ∈ Finset.range n,
      stepHeight j * a j (dig j ((c : ℝ) / gridN n)) : ℝ)) else 0
  let Q : ℕ → ℂ := fun i => if i < digitKeep n then
    Complex.exp (I * (ξ * (stepHeight n * a n i) : ℝ)) else 0
  let z : ℝ → ℝ := fun y => Int.fract (y * gridN (n + 1)) / gridN (n + 1)
  let R : ℝ → ℂ := fun y => if ∀ j, dig (j + (n + 1)) (z y) < digitKeep (j + (n + 1)) then
    Complex.exp (I * (ξ * ∑' j, stepHeight (j + (n + 1)) *
      a (j + (n + 1)) (dig (j + (n + 1)) (z y)) : ℝ)) else 0
  have hz : Measurable z := (measurable_fract.comp (measurable_id.mul_const _)).div_const _
  have hd (j : ℕ) : Measurable fun y => dig j (z y) := (measurable_dig j).comp hz
  have hsum (y : ℝ) : Summable fun j => stepHeight j * a j (dig j y) :=
    summable_stepHeight_mul fun j => ha _ _
  have hP (c : ℕ) : ‖P c‖ ≤ 1 := by
    simp only [P]; split_ifs
    · rw [Complex.norm_exp_I_mul_ofReal]
    · simp
  have hR (y : ℝ) : ‖R y‖ ≤ 1 := by
    simp only [R]; split_ifs
    · rw [Complex.norm_exp_I_mul_ofReal]
    · simp
  have hRm : Measurable R := by
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {y | ∀ j, dig (j + (n + 1)) (z y) < digitKeep (j + (n + 1))} =
          ⋂ j, {y | dig (j + (n + 1)) (z y) < digitKeep (j + (n + 1))} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun j => measurableSet_lt (hd _) measurable_const
    · have h1 : Measurable fun y => ∑' j, stepHeight (j + (n + 1)) *
          a (j + (n + 1)) (dig (j + (n + 1)) (z y)) := by
        exact Measurable.tsum fun j =>
          ((measurable_from_nat (f := a (j + (n + 1)))).comp (hd _)).const_mul _
      fun_prop
  have hper (y : ℝ) : R (y + 1 / (gridN n * digitBase n)) = R y := by
    have hN : (0 : ℝ) < gridN n := by exact_mod_cast gridN_pos _
    have hb : (0 : ℝ) < digitBase n := by exact_mod_cast digitBase_pos _
    have : z (y + 1 / (gridN n * digitBase n)) = z y := by
      simp only [z]
      rw [← Int.fract_add_one (y * gridN (n + 1))]
      congr 2
      rw [gridN_succ]; push_cast; field_simp
    simp only [R, this]
  have key := norm_integral_digits_le (gridN n) (digitBase n) (gridN_pos n) (digitBase_pos n)
    P Q R hP hR hRm hper
  have hQ : ∑ i ∈ Finset.range (digitBase n), Q i =
      ∑ i ∈ Finset.range (digitKeep n), Complex.exp (I * (ξ * (stepHeight n * a n i) : ℝ)) := by
    rw [← Finset.sum_subset (Finset.range_mono (digitKeep_le n))]
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)
    · exact fun i _ hi => ite_eq_right fun h => hi (Finset.mem_range.2 h)
  rw [hQ] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
  have h1 : (y * (gridN n * digitBase n) : ℝ) = y * gridN (n + 1) := by
    rw [gridN_succ]; push_cast; ring
  have h2 : ⌊y * (gridN n * digitBase n)⌋₊ % digitBase n = dig n y := by rw [h1]; rfl
  have h3 (j : ℕ) : dig (j + (n + 1)) (z y) = dig (j + (n + 1)) y := dig_of_gt (by omega) hy.1
  have hPy : P ⌊y * gridN n⌋₊ = if ∀ j < n, dig j y < digitKeep j then
      Complex.exp (I * (ξ * ∑ j ∈ Finset.range n, stepHeight j * a j (dig j y) : ℝ)) else 0 := by
    have e1 : ∑ j ∈ Finset.range n, stepHeight j *
        a j (dig j ((⌊y * gridN n⌋₊ : ℝ) / gridN n)) =
        ∑ j ∈ Finset.range n, stepHeight j * a j (dig j y) :=
      Finset.sum_congr rfl fun j hj => by rw [dig_of_lt (Finset.mem_range.1 hj)]
    have e2 : (∀ j < n, dig j ((⌊y * gridN n⌋₊ : ℝ) / gridN n) < digitKeep j) ↔
        ∀ j < n, dig j y < digitKeep j :=
      forall₂_congr fun j hj => by rw [dig_of_lt hj]
    simp only [P, e1, e2]
  rw [h2, hPy]
  simp only [R, h3, Q]
  by_cases hc : y ∈ coreSet
  · rw [indicator_of_mem hc, ite_eq_left fun j _ => hc j, ite_eq_left (hc n),
      ite_eq_left fun j => hc _, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [← (hsum y).sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
    push_cast; ring
  · rw [indicator_of_notMem hc]
    by_contra hne
    refine hc fun j => ?_
    have hne' := Ne.symm hne
    rw [mul_ne_zero_iff, mul_ne_zero_iff] at hne'
    obtain ⟨⟨c1, c2⟩, c3⟩ := hne'
    have c1' := (ite_ne_right_iff.1 c1).1
    have c2' := (ite_ne_right_iff.1 c2).1
    have c3' := (ite_ne_right_iff.1 c3).1
    rcases lt_trichotomy j n with h | rfl | h
    · exact c1' j h
    · exact c2'
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
      have := c3' i
      rwa [show i + (n + 1) = n + i + 1 by omega] at this


/-! ### The choice of the points -/

theorem pow_exponent_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ n + 2 * n + 11 ≤ 2 ^ (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2 ^ (4 * (n + 1)) = 16 * 2 ^ (4 * n) := by rw [mul_add, pow_add]; ring
    rw [h1, pow_succ]; omega

/-- The points of level `n`, from `one_scale`. -/
theorem exists_points {n : ℕ} (hn : 1 ≤ n) : ∃ c : ℕ → ℝ, (∀ i, c i ∈ Icc (0 : ℝ) 1) ∧
    ∀ η : ℝ, 16 * 2 ^ n ≤ |η| → |η| ≤ 16 * 2 ^ (n + 1) * 2 ^ (2 ^ n) →
      ‖∑ i ∈ Finset.range (digitKeep n), Complex.exp (I * η * c i)‖ ≤ 1 / 2 ^ n * digitKeep n := by
  have hbig : 4 * (8 * ((16 : ℝ) * 2 ^ (n + 1) * 2 ^ (2 ^ n)) / (1 / 2 ^ n) + 3) *
      Real.exp (-(digitKeep n * (1 / 2 ^ n) ^ 2 / 32)) < 1 := by
    have hkeep : (2 : ℝ) ^ (6 * n + 5) ≤ digitKeep n := by
      have h1 : 2 ^ (5 * n + 4) ≤ 2 ^ (6 * n + 5) := Nat.pow_le_pow_right two_pos (by omega)
      have h2 : 2 ^ (6 * n + 6) = 2 * 2 ^ (6 * n + 5) := by ring
      have h3 : 2 ^ (6 * n + 5) ≤ digitKeep n := by unfold digitKeep; omega
      exact_mod_cast h3
    have hexp : (2 : ℝ) ^ (4 * n) ≤ digitKeep n * (1 / 2 ^ n) ^ 2 / 32 := by
      have h1 : (2 : ℝ) ^ (6 * n + 5) * (1 / 2 ^ n) ^ 2 / 32 = 2 ^ (4 * n) := by
        have : (2 : ℝ) ^ (6 * n + 5) = 2 ^ (4 * n) * (2 ^ n) ^ 2 * 32 := by
          rw [← pow_mul, ← pow_add]; ring
        rw [this]; field_simp
      rw [← h1]; gcongr
    have hfac : 4 * (8 * ((16 : ℝ) * 2 ^ (n + 1) * 2 ^ (2 ^ n)) / (1 / 2 ^ n) + 3) ≤
        2 ^ (2 ^ n + 2 * n + 11) := by
      have h1 : 8 * ((16 : ℝ) * 2 ^ (n + 1) * 2 ^ (2 ^ n)) / (1 / 2 ^ n) =
          2 ^ (2 ^ n + 2 * n + 8) := by
        rw [div_div_eq_mul_div, div_one]
        have : (2 : ℝ) ^ (2 ^ n + 2 * n + 8) = 2 ^ (2 ^ n) * (2 ^ n * 2 ^ n) * 256 := by
          rw [← pow_add, ← pow_add]; ring
        rw [this, pow_succ]; ring
      have h2 : (2 : ℝ) ^ (2 ^ n + 2 * n + 11) = 8 * 2 ^ (2 ^ n + 2 * n + 8) := by ring
      have h3 : (3 : ℝ) ≤ 2 ^ (2 ^ n + 2 * n + 8) := by
        calc (3 : ℝ) ≤ 2 ^ 8 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)
      rw [h1, h2]; linarith
    have hlt : (2 : ℝ) ^ (2 ^ n + 2 * n + 11) < Real.exp (2 ^ (4 * n)) := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
      calc (2 : ℝ) ^ (2 ^ n + 2 * n + 11) < Real.exp 1 ^ (2 ^ n + 2 * n + 11) :=
            pow_lt_pow_left₀ h1 zero_le_two (Nat.succ_ne_zero _)
        _ = Real.exp ((2 ^ n + 2 * n + 11 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ _ := Real.exp_le_exp.2 (by exact_mod_cast pow_exponent_le hn)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hfac.trans_lt (hlt.trans_le (Real.exp_le_exp.2 hexp))
  obtain ⟨p, hp, hp'⟩ := one_scale (digitKeep n) (1 / 2 ^ n) (16 * 2 ^ (n + 1) * 2 ^ (2 ^ n))
    (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) (by positivity) hbig
  refine ⟨fun i => if h : i < digitKeep n then p ⟨i, h⟩ else 0, fun i => ?_, fun η h1 h2 => ?_⟩
  · by_cases h : i < digitKeep n
    · simpa only [h, dite_true] using hp ⟨i, h⟩
    · simp [h]
  · rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true]
    exact hp' η (by rwa [div_div_eq_mul_div, div_one]) h2

/-! ### The smooth function -/

/-- The smooth function of the construction, for given points `a n i`. -/
noncomputable def fatFun (a : ℕ → ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n, stepHeight n *
    stair (fun J => a n (J % digitBase n)) (gridN (n + 1)) (gapSize (n + 1)) y

theorem summable_fat_bound (j : ℕ) (C : ℝ) : Summable fun n =>
    stepHeight n * (gridN (n + 1) * (((gridN (n + 1) : ℝ) / gapSize (n + 1)) ^ j * C)) := by
  have hD : ∀ᶠ n : ℕ in atTop, (22 * j + 19) * n ^ 2 ≤ 2 ^ n := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))
    have h' : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 / 2 ^ n < 1 / (22 * j + 19) :=
      h.eventually_lt_const (by positivity)
    filter_upwards [h'] with n hn
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hn
    have : (22 * (j : ℝ) + 19) * n ^ 2 ≤ 2 ^ n := by linarith
    exact_mod_cast this
  have h1 (n : ℕ) : stepHeight n * (gridN (n + 1) *
      (((gridN (n + 1) : ℝ) / gapSize (n + 1)) ^ j * C)) =
      C * (2 ^ (3 * (n + 1) * (n + 2) * (1 + j) + (n + 3) * j) / 2 ^ (2 ^ n)) := by
    unfold stepHeight gridN gapSize
    push_cast
    rw [div_div_eq_mul_div, div_one, ← pow_add, ← pow_mul]
    have : (2 : ℝ) ^ (3 * (n + 1) * (n + 2) * (1 + j) + (n + 3) * j) =
        2 ^ (3 * (n + 1) * (n + 1 + 1)) * 2 ^ ((3 * (n + 1) * (n + 1 + 1) + (n + 1 + 2)) * j) := by
      rw [← pow_add]; congr 1; ring
    rw [this]; ring
  simp only [h1]
  refine Summable.mul_left C ?_
  refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [hD, eventually_ge_atTop 1] with n hn hn1
  rw [Real.norm_of_nonneg (by positivity), one_div_pow, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul, ← pow_add]
  refine pow_le_pow_right₀ one_le_two (le_trans ?_ hn)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn1
  ring_nf
  nlinarith [Nat.zero_le (i * j), Nat.zero_le (i ^ 2 * j), Nat.zero_le (i ^ 2), Nat.zero_le j]

section
variable {a : ℕ → ℕ → ℝ}

theorem abs_iteratedDeriv_fat_term_le (ha : ∀ n i, a n i ∈ Icc (0 : ℝ) 1) {j : ℕ} {C : ℝ}
    (hC : ∀ t, |iteratedDeriv j Real.smoothTransition t| ≤ C) (n : ℕ) (y : ℝ) :
    |iteratedDeriv j (fun y => stepHeight n *
      stair (fun J => a n (J % digitBase n)) (gridN (n + 1)) (gapSize (n + 1)) y) y| ≤
      stepHeight n * (gridN (n + 1) * (((gridN (n + 1) : ℝ) / gapSize (n + 1)) ^ j * C)) := by
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (stepHeight_pos n)]
  exact mul_le_mul_of_nonneg_left
    (abs_iteratedDeriv_stair_le (fun i => ha _ _) _ (gapSize_pos _) hC y) (stepHeight_pos n).le

theorem contDiff_fatFun (ha : ∀ n i, a n i ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (fatFun a) := by
  choose C _ hC using exists_bound_iteratedDeriv_smoothTransition
  refine contDiff_tsum (N := ⊤) (v := fun j n => stepHeight n *
    (gridN (n + 1) * (((gridN (n + 1) : ℝ) / gapSize (n + 1)) ^ j * C j)))
    (fun n => contDiff_const.mul (contDiff_stair _ _ _)) (fun j _ => summable_fat_bound j (C j))
    fun j n y _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact abs_iteratedDeriv_fat_term_le ha (hC j) n y

theorem deriv_fatFun (ha : ∀ n i, a n i ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ fatSet) :
    deriv (fatFun a) y = 0 := by
  obtain ⟨C0, _, hC0⟩ := exists_bound_iteratedDeriv_smoothTransition 0
  obtain ⟨C1, _, hC1⟩ := exists_bound_iteratedDeriv_smoothTransition 1
  have hd (n : ℕ) : Differentiable ℝ
      (stair (fun J => a n (J % digitBase n)) (gridN (n + 1)) (gapSize (n + 1))) :=
    (contDiff_stair _ _ _).differentiable (by simp)
  have h := deriv_tsum_apply (𝕜 := ℝ) (y₀ := 0) (summable_fat_bound 1 C1)
    (g := fun n y => stepHeight n *
      stair (fun J => a n (J % digitBase n)) (gridN (n + 1)) (gapSize (n + 1)) y)
    (fun n => (hd n).const_mul _)
    (fun n y => by
      have := abs_iteratedDeriv_fat_term_le ha hC1 n y
      rwa [iteratedDeriv_one] at this)
    (Summable.of_norm_bounded (summable_fat_bound 0 C0) fun n => by
      have := abs_iteratedDeriv_fat_term_le ha hC0 n 0
      rwa [iteratedDeriv_zero] at this) y
  refine h.trans ?_
  simp only [deriv_const_mul_field, deriv_stair _ (gapSize_pos _) hy.1.1 (hy.2 _), mul_zero,
    tsum_zero]

theorem fatFun_eq (ha : ∀ n i, a n i ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ fatSet) :
    fatFun a y = ∑' n, stepHeight n * a n (dig n y) - ∑' n, stepHeight n * a n 0 := by
  have ha' (n i : ℕ) : |a n i| ≤ 1 := by rw [abs_of_nonneg (ha n i).1]; exact (ha n i).2
  rw [← (summable_stepHeight_mul fun n => ha' _ _).tsum_sub
    (summable_stepHeight_mul fun n => ha' _ _), fatFun]
  refine tsum_congr fun n => ?_
  rw [stair_eq _ (gapSize_pos _) hy.1 (hy.2 _), Nat.zero_mod, mul_sub]; rfl

/-- One level controls the oscillating integral over `fatSet`. -/
theorem norm_integral_fatSet_le (ha : ∀ n i, a n i ∈ Icc (0 : ℝ) 1) (ξ : ℝ) (n : ℕ) :
    ‖∫ y in fatSet, Complex.exp (I * ξ * fatFun a y)‖ ≤
      ‖∑ i ∈ Finset.range (digitKeep n), Complex.exp (I * (ξ * stepHeight n : ℝ) * a n i)‖ /
        digitBase n := by
  have ha' (n i : ℕ) : |a n i| ≤ 1 := by rw [abs_of_nonneg (ha n i).1]; exact (ha n i).2
  set c := ∑' n, stepHeight n * a n 0 with hc
  have h1 : ∫ y in fatSet, Complex.exp (I * ξ * fatFun a y) =
      Complex.exp (I * (-(ξ * c) : ℝ)) * ∫ y in Ico (0 : ℝ) 1, coreSet.indicator
        (fun y => Complex.exp (I * (ξ * ∑' j, stepHeight j * a j (dig j y) : ℝ))) y := by
    rw [setIntegral_congr_set fatSet_ae_eq, setIntegral_indicator measurableSet_coreSet,
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ico.inter measurableSet_coreSet) fun y hy => ?_
    rw [fatFun_eq ha (core_subset_fatSet hy), ← hc, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (norm_integral_level_le ha' ξ n).trans (le_of_eq ?_)
  congr 3
  ext i
  congr 1; push_cast; ring

end

/-! ### The main result -/

/-- The end point of the range of frequencies that level `n` controls. -/
noncomputable def freqBound (n : ℕ) : ℝ := 16 * 2 ^ n * 2 ^ (2 ^ n)

theorem exists_freqBound {n₀ : ℕ} {ξ : ℝ} (h : freqBound n₀ ≤ ξ) :
    ∃ n, n₀ ≤ n ∧ freqBound n ≤ ξ ∧ ξ ≤ freqBound (n + 1) := by
  classical
  have hmono : Monotone freqBound := fun m n hmn => by
    unfold freqBound
    have := pow_le_pow_right₀ (one_le_two (α := ℕ)) hmn
    gcongr <;> exact one_le_two
  have hex : ∃ n, ξ < freqBound n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ξ
    refine ⟨n, hn.trans_le ?_⟩
    have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (1 : ℝ) ≤ 2 ^ (2 ^ n) := one_le_pow₀ one_le_two
    have h3 : (0 : ℝ) < 2 ^ n := by positivity
    unfold freqBound; nlinarith
  have hlt : n₀ < Nat.find hex := by
    by_contra hcon
    exact absurd (Nat.find_spec hex) (not_lt.2 ((hmono (not_lt.1 hcon)).trans h))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : Nat.find hex ≠ 0)
  refine ⟨n, by omega, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  rw [← hn]; exact (Nat.find_spec hex).le

/-- **Lemmas 10.2 and 10.3 of the paper in one.**  There are a smooth function `k` on `ℝ` and a
closed set `K ⊆ [0,1]` of measure at least `1/2` such that `k' = 0` on `K` and the image of
Lebesgue measure on `K` under `k` is a Rajchman measure: `∫_K exp (i ξ k(y)) dy → 0` for
`ξ → ∞`. -/
theorem exists_fat_critical : ∃ (k : ℝ → ℝ) (K : Set ℝ), ContDiff ℝ ∞ k ∧ IsClosed K ∧
    K ⊆ Icc 0 1 ∧ ENNReal.ofReal (1 / 2) ≤ volume K ∧ (∀ y ∈ K, deriv k y = 0) ∧
    Tendsto (fun ξ : ℝ => ∫ y in K, Complex.exp (Complex.I * ξ * k y)) atTop (𝓝 0) := by
  have hex (n : ℕ) : ∃ c : ℕ → ℝ, (∀ i, c i ∈ Icc (0 : ℝ) 1) ∧ (1 ≤ n →
      ∀ η : ℝ, 16 * 2 ^ n ≤ |η| → |η| ≤ 16 * 2 ^ (n + 1) * 2 ^ (2 ^ n) →
        ‖∑ i ∈ Finset.range (digitKeep n), Complex.exp (I * η * c i)‖ ≤
          1 / 2 ^ n * digitKeep n) := by
    by_cases hn : 1 ≤ n
    · obtain ⟨c, h1, h2⟩ := exists_points hn
      exact ⟨c, h1, fun _ => h2⟩
    · exact ⟨fun _ => 0, by simp, fun h => absurd h hn⟩
  choose a ha hbd using hex
  refine ⟨fatFun a, fatSet, contDiff_fatFun ha, isClosed_fatSet, fun y hy => hy.1,
    le_volume_fatSet, fun y hy => deriv_fatFun ha hy, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨freqBound (n₀ + 1), fun ξ hξ => ?_⟩
  obtain ⟨n, hn, h1, h2⟩ := exists_freqBound hξ
  have hξ0 : 0 ≤ ξ := le_trans (by unfold freqBound; positivity) h1
  rw [dist_zero_right]
  have hp : (0 : ℝ) < 2 ^ (2 ^ n) := by positivity
  have habs : |ξ * stepHeight n| = ξ / 2 ^ (2 ^ n) := by
    rw [abs_of_nonneg (mul_nonneg hξ0 (stepHeight_pos n).le), stepHeight, mul_one_div]
  have hb : (0 : ℝ) < digitBase n := by exact_mod_cast digitBase_pos n
  calc _ ≤ _ := norm_integral_fatSet_le ha ξ n
    _ ≤ 1 / 2 ^ n * digitKeep n / digitBase n := by
        gcongr
        refine hbd n (by omega) _ ?_ ?_
        · rw [habs, le_div_iff₀ hp]; exact h1
        · rw [habs, div_le_iff₀ hp]
          refine h2.trans (le_of_eq ?_)
          rw [freqBound, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, pow_add (2 : ℝ) (2 ^ n)]; ring
    _ ≤ 1 / 2 ^ n := by
        rw [div_le_iff₀ hb]
        have : (digitKeep n : ℝ) ≤ digitBase n := by exact_mod_cast digitKeep_le n
        gcongr
    _ ≤ (1 / 2) ^ n₀ := by
        rw [← one_div_pow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < ε := hn₀

end NextOrder.Ex
