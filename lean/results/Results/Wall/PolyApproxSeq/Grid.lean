import Results.Wall.PolyApproxSeq.Change

/-! Package A55: the covering of `|c| < 2.6ρ` by cubes of side `h`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin)

noncomputable section

namespace Results.Wall.PolyApx

variable {n : ℕ}

/-- The index of the cube of side `h` which contains `c`. -/
def kidx (h : ℝ) (c : E3) : Fin 3 → ℤ := fun i => ⌊c i / h⌋

/-- The corner of the cube of side `3h` around the cube `k`. -/
def qk (h : ℝ) (k : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => h * ((k i : ℝ) - 1)

/-- Coordinates of the corner. -/
theorem qk_apply (h : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) : qk h k i = h * ((k i : ℝ) - 1) := rfl

open Classical in
/-- The cubes which meet the ball of radius `13ρ/5`. -/
def grid (ρ h : ℝ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 3 =>
      Finset.Icc (-((⌈13 / 5 * ρ / h⌉₊ : ℤ) + 1)) (⌈13 / 5 * ρ / h⌉₊ : ℤ)).filter
    fun k => ∃ c : E3, ‖c‖ < 13 / 5 * ρ ∧ kidx h c = k

/-- Every cube of the grid meets the ball. -/
theorem of_mem_grid {ρ h : ℝ} {k : Fin 3 → ℤ} (hk : k ∈ grid ρ h) :
    ∃ c : E3, ‖c‖ < 13 / 5 * ρ ∧ kidx h c = k := by
  classical
  exact (Finset.mem_filter.1 hk).2

/-- The cube of a point of the ball is in the grid. -/
theorem mem_grid {ρ h : ℝ} (h0 : 0 < h) {c : E3} (hc : ‖c‖ < 13 / 5 * ρ) :
    kidx h c ∈ grid ρ h := by
  classical
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, c, hc, rfl⟩
  have h1 : |c i| ≤ 13 / 5 * ρ := (PiLp.norm_apply_le c i).trans hc.le
  have h2 : |c i / h| ≤ (⌈13 / 5 * ρ / h⌉₊ : ℝ) := by
    rw [abs_div, abs_of_pos h0]
    exact (div_le_div_of_nonneg_right h1 h0.le).trans (Nat.le_ceil _)
  obtain ⟨a, b⟩ := abs_le.1 h2
  rw [Finset.mem_Icc]
  constructor
  · refine le_trans (by omega)
      (Int.le_floor.2 (?_ : ((-(⌈13 / 5 * ρ / h⌉₊ : ℤ) : ℤ) : ℝ) ≤ c i / h))
    push_cast
    exact a
  · have := (Int.floor_le (c i / h)).trans b
    exact_mod_cast this

/-- There are at most `64 h⁻³` cubes. -/
theorem card_grid {ρ h : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 20) (h0 : 0 < h) (h1 : h ≤ 1 / 2) :
    ((grid ρ h).card : ℝ) * h ^ 3 ≤ 64 := by
  classical
  set N := ⌈13 / 5 * ρ / h⌉₊ with hN
  have c1 : (grid ρ h).card ≤ (2 * N + 2) ^ 3 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hN,
      Int.card_Icc]
    exact Nat.pow_le_pow_left (by omega) 3
  have c2 : (N : ℝ) ≤ 13 / 5 * ρ / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have c3 : ((2 * N + 2 : ℕ) : ℝ) * h ≤ 4 := by
    have h2 : (N : ℝ) * h ≤ 13 / 5 * ρ + h := by
      have := mul_le_mul_of_nonneg_right c2 h0.le
      rwa [add_mul, div_mul_cancel₀ _ h0.ne', one_mul] at this
    push_cast
    nlinarith
  calc ((grid ρ h).card : ℝ) * h ^ 3 ≤ ((2 * N + 2 : ℕ) : ℝ) ^ 3 * h ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast c1
    _ = (((2 * N + 2 : ℕ) : ℝ) * h) ^ 3 := by ring
    _ ≤ 4 ^ 3 := pow_le_pow_left₀ (by positivity) c3 3
    _ = 64 := by norm_num

/-- A point lies in its cube. -/
theorem kidx_bounds {h : ℝ} (h0 : 0 < h) {c : E3} {k : Fin 3 → ℤ} (hk : kidx h c = k)
    (i : Fin 3) : h * (k i : ℝ) ≤ c i ∧ c i < h * (k i : ℝ) + h := by
  have a := Int.floor_le (c i / h)
  have b := Int.lt_floor_add_one (c i / h)
  have e : (⌊c i / h⌋ : ℝ) = (k i : ℝ) := by
    rw [← hk]
    rfl
  rw [e] at a b
  rw [le_div_iff₀ h0] at a
  rw [div_lt_iff₀ h0] at b
  constructor <;> linarith

/-- `c ± x/2` lies in the cube of side `3h`. -/
theorem mem_cube {h : ℝ} (h0 : 0 < h) {c x : E3} {k : Fin 3 → ℤ} (hk : kidx h c = k)
    (hx : ‖x‖ < h) {a : ℝ} (ha : |a| ≤ 1 / 2) : c + a • x ∈ cell (3 * h) (qk h k) := by
  intro i
  have h1 := kidx_bounds h0 hk i
  have h2 : |a * x i| ≤ h / 2 := by
    rw [abs_mul]
    have h3 : |x i| ≤ h := (PiLp.norm_apply_le x i).trans hx.le
    exact (mul_le_mul ha h3 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have e : (c + a • x) i = c i + a * x i := rfl
  rw [e, qk_apply]
  constructor <;> nlinarith [h1.1, h1.2]

/-- The cubes of the grid lie in the ball of radius `27ρ/10`. -/
theorem cube_ball {ρ h : ℝ} (h0 : 0 < h) (h1 : h ≤ ρ / 40) {k : Fin 3 → ℤ} (hk : k ∈ grid ρ h) :
    cell (3 * h) (qk h k) ⊆ Metric.ball 0 (27 / 10 * ρ) := by
  intro y hy
  obtain ⟨c, hc, hck⟩ := of_mem_grid hk
  have d : ‖y - c‖ ≤ 4 * h := by
    have e : ‖y - c‖ ^ 2 ≤ (4 * h) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ : Fin 3 => (2 * h) ^ 2) fun i _ => ?_).trans ?_
      · have a := hy i
        have b := kidx_bounds h0 hck i
        rw [qk_apply] at a
        have e : (y - c) i = y i - c i := rfl
        rw [e]
        exact sq_le_sq' (by nlinarith [a.1, b.2]) (by nlinarith [a.2, b.1])
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg h]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 e
  rw [mem_ball_zero_iff]
  have t := norm_le_insert' y c
  linarith

/-- The diameter of a cube of side `3h`. -/
theorem cube_diam {h : ℝ} (h0 : 0 < h) {q X Y : E3} (hX : X ∈ cell (3 * h) q)
    (hY : Y ∈ cell (3 * h) q) : ‖X - Y‖ ≤ 6 * h := by
  have e : ‖X - Y‖ ^ 2 ≤ (6 * h) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ : Fin 3 => (3 * h) ^ 2) fun i _ => ?_).trans ?_
    · have a := hX i
      have b := hY i
      have e : (X - Y) i = X i - Y i := rfl
      rw [e]
      exact sq_le_sq' (by linarith [a.1, b.2]) (by linarith [a.2, b.1])
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg h]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 e

open Classical in
/-- A point lies in at most 27 of the cubes of side `3h`. -/
theorem overlap {ρ h : ℝ} (h0 : 0 < h) (y : E3) :
    ((grid ρ h).filter fun k => y ∈ cell (3 * h) (qk h k)).card ≤ 27 := by
  have sub : ((grid ρ h).filter fun k => y ∈ cell (3 * h) (qk h k))
      ⊆ Fintype.piFinset fun i => Finset.Icc (⌊y i / h⌋ - 1) (⌊y i / h⌋ + 1) := by
    intro k hk
    have hy := (Finset.mem_filter.1 hk).2
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have a := hy i
    rw [qk_apply] at a
    have b1 : ((k i - 1 : ℤ) : ℝ) ≤ y i / h := by
      rw [le_div_iff₀ h0]
      push_cast
      linarith [a.1]
    have b2 : y i / h < ((k i + 2 : ℤ) : ℝ) := by
      rw [div_lt_iff₀ h0]
      push_cast
      nlinarith [a.2]
    have c1 := Int.le_floor.2 b1
    have c2 := Int.floor_lt.2 b2
    omega
  refine (Finset.card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  have e : ∀ i : Fin 3, (Finset.Icc (⌊y i / h⌋ - 1) (⌊y i / h⌋ + 1)).card = 3 := fun i => by
    rw [Int.card_Icc]
    omega
  simp only [e]
  simp

/-- `x₁, x₂` in the cube `k` and no spectator in `U`. -/
def reg (U : Set E3) (h : ℝ) (k : Fin 3 → ℤ) (n : ℕ) : Set (Pos (n + 2)) :=
  {X | X 0 ∈ cell (3 * h) (qk h k) ∧ X 1 ∈ cell (3 * h) (qk h k) ∧ spec X ∈ outs U n}

/-- The region of one cube is measurable. -/
theorem measurableSet_reg {U : Set E3} (hU : MeasurableSet U) (h : ℝ) (k : Fin 3 → ℤ) :
    MeasurableSet (reg U h k n) := by
  have sm : Measurable fun X : Pos (n + 2) => spec X :=
    Measurable.of_eval fun a => measurable_pi_apply _
  exact ((measurable_pi_apply 0) (measurableSet_cube _ _)).inter
    (((measurable_pi_apply 1) (measurableSet_cube _ _)).inter (sm (measurableSet_outs hU n)))

/-- The measure of `(x₁, x₂, y)` restricted to one cube. -/
abbrev rhoc (U : Set E3) (h : ℝ) (k : Fin 3 → ℤ) (n : ℕ) : Measure (E3 × E3 × Pos n) :=
  (muc (3 * h) (qk h k)).prod ((muc (3 * h) (qk h k)).prod (volume.restrict (outs U n)))

/-- The measure of a cube as a restriction. -/
theorem rhoc_eq (U : Set E3) (h : ℝ) (k : Fin 3 → ℤ) :
    rhoc U h k n = (volume.prod (volume.prod volume)).restrict (eT n ⁻¹' reg U h k n) := by
  have e : eT n ⁻¹' reg U h k n
      = cell (3 * h) (qk h k) ×ˢ (cell (3 * h) (qk h k) ×ˢ outs U n) := by
    ext ⟨x₁, x₂, y⟩
    rfl
  rw [e, rhoc, muc, Measure.prod_restrict, Measure.prod_restrict]

/-- The measure of a cube is at most the volume. -/
theorem rhoc_le (U : Set E3) (h : ℝ) (k : Fin 3 → ℤ) :
    rhoc U h k n ≤ volume.prod (volume.prod volume) := by
  rw [rhoc_eq]
  exact Measure.restrict_le_self

/-- `eT` is a measurable embedding. -/
theorem eT_emb : MeasurableEmbedding (eT n) := (eT n).toHomeomorph.measurableEmbedding

/-- Integrals over one cube in the original variables. -/
theorem integral_rhoc (U : Set E3) (h : ℝ) (k : Fin 3 → ℤ) (g : Pos (n + 2) → ℝ) :
    ∫ w, g (eT n w) ∂rhoc U h k n = ∫ X in reg U h k n, g X := by
  rw [rhoc_eq]
  exact (mp_eT n).setIntegral_preimage_emb eT_emb g _

/-- Integrability over one cube in the original variables. -/
theorem integrableOn_reg (U : Set E3) (h : ℝ) (k : Fin 3 → ℤ) (g : Pos (n + 2) → ℝ)
    (hg : Integrable (fun w => g (eT n w)) (rhoc U h k n)) :
    IntegrableOn g (reg U h k n) volume := by
  rw [rhoc_eq] at hg
  exact ((mp_eT n).integrableOn_comp_preimage eT_emb).1 hg

/-- The sum of the integrals over the cubes. -/
theorem sum_reg_le {ρ h : ℝ} (h0 : 0 < h) (h1 : h ≤ ρ / 40) {U : Set E3} (hU : MeasurableSet U)
    {g : Pos (n + 2) → ℝ} (hg : Integrable g) (hg0 : ∀ X, 0 ≤ g X) :
    ∑ k ∈ grid ρ h, ∫ X in reg U h k n, g X
      ≤ 27 * ∫ X in toPairL n '' {z : Pos (n + 2) | ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 27 / 10 * ρ}, g X := by
  classical
  set V := toPairL n '' {z : Pos (n + 2) | ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 27 / 10 * ρ} with hV
  have mV : MeasurableSet V := by
    refine (toPairL n).toHomeomorph.measurableEmbedding.measurableSet_image.2 ?_
    exact (measurableSet_le (measurable_pi_apply 0).norm measurable_const).inter
      (measurableSet_le (measurable_pi_apply 1).norm measurable_const)
  have sub : ∀ k ∈ grid ρ h, reg U h k n ⊆ V := by
    intro k hk X hX
    refine ⟨(toPairL n).symm X, ⟨?_, ?_⟩, (toPairL n).apply_symm_apply X⟩
    · have e : (toPairL n).symm X 0 = X 0 - X 1 := rfl
      rw [e]
      exact (cube_diam h0 hX.1 hX.2.1).trans (by linarith)
    · have e : (toPairL n).symm X 1 = (1 / 2 : ℝ) • (X 0 + X 1) := rfl
      rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have a := mem_ball_zero_iff.1 (cube_ball h0 h1 hk hX.1)
      have b := mem_ball_zero_iff.1 (cube_ball h0 h1 hk hX.2.1)
      linarith [norm_add_le (X 0) (X 1)]
  have mr : ∀ k, MeasurableSet (reg U h k n) := fun k => measurableSet_reg hU h k
  simp only [← integral_indicator (mr _)]
  rw [← integral_finsetSum _ fun k _ => hg.indicator (mr k), ← integral_indicator mV,
    ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun k _ => hg.indicator (mr k))
    ((hg.indicator mV).const_mul _) fun X => ?_
  by_cases hX : X ∈ V
  · rw [Set.indicator_of_mem hX]
    have e : ∑ k ∈ grid ρ h, (reg U h k n).indicator g X
        = ∑ k ∈ (grid ρ h).filter (fun k => X ∈ reg U h k n), g X := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => Set.indicator_apply _ _ _
    dsimp only
    rw [e, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 X)
    have c : ((grid ρ h).filter fun k => X ∈ reg U h k n).card ≤ 27 := by
      refine le_trans (Finset.card_le_card fun k hk => ?_) (overlap (ρ := ρ) h0 (X 0))
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    exact_mod_cast c
  · have z : ∑ k ∈ grid ρ h, (reg U h k n).indicator g X = 0 :=
      Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (fun c => hX (sub k hk c)) _
    dsimp only
    rw [z, Set.indicator_of_notMem hX, mul_zero]

end Results.Wall.PolyApx
