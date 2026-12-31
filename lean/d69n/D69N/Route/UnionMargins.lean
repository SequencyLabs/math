/-
D69N formalization, the route to `WitnessHartree`: node C1 of `BLUEPRINT.md`, energy and charge
margins of two distant units, from the nodes K1, M2, M6, M7 (visible hypotheses).
-/
module

public import D69N.Route.CellTransport
public import D69N.Route.Monotone
public import D69N.Route.UnionMarginsAux
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Node C1: two distant units have a charge margin

`C1_of`: let `Y₁`, `Y₂` be good units with `Z₁`, `Z₂` electrons on the window `[lo, hi]` and
`ε > 0`.  There are `γ > 0` and `b₁` such that for all natural `b ≥ b₁` the union
`Y = Y₁ ∪ (Y₂ + b⁸ e₃)` has `Z = Z₁ + Z₂` protons, `|E_Y(Z) - E_{Y₁}(Z₁) - E_{Y₂}(Z₂)| ≤ ε`, and
`γ |k - Z| ≤ E_Y(k) - E_Y(Z) + t (k - Z)` for all `k` and all `t ∈ [lo + ε, hi - ε]`.

## Proof

* `exists_pairCells`: M2 and M0 give cells of radius `b` for the two units, with one common
  `Quality` and the cut-off error `η = D e^{-b/D}`.
* `pairArr`: these cells at `0` and at `R e₃` form an array of two sites (A11).  For `R = b⁸` its
  mean potential and the interaction of its sites are `O(1/R)`, so that for large `b` the hypotheses
  `ArrayHyp` of M6 and M7 hold for every smallness constant and for every tilt in the window with
  a margin `δ` (`pairArr_hyp`).  `exists_pairArr` adds the kernel of K1 and the partition of unity
  of A4.
* M6 bounds `E_Y(k) + t (k - Z)` below by `E₁ + E₂ - O(δ) + c₁ |k - Z|` (`C1.gsE_array_ge`: the
  misplaced charge of every labelling is at least `|k - Z|`).  M7 bounds `E_Y(Z)` above by
  `E₁ + E₂ + O(δ)`.  For small `δ` this is the claim with `γ = c₁/2`.

`dimer_margin_of` and `trimer_margin_of` are the cases of two hydrogen atoms (for C3) and of a dimer
and a hydrogen atom (for C8).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## The array of two cells -/

section PairArray

/-- Two cells at `0`, moved to `0` and `R e₃`, as an array of two sites. -/
noncomputable def pairArr (Y₁ Y₂ : Finset E3) (Z₁ Z₂ r₁ r₂ : ℕ) (û₁ : Fin (r₁ + 1) → Wavefn Z₁)
    (û₂ : Fin (r₂ + 1) → Wavefn Z₂) (e₁ e₂ R : ℝ) : Arr where
  m := 2
  y := sites2 R
  Y := fun | 0 => Y₁ | 1 => shiftY R Y₂
  Z := fun | 0 => Z₁ | 1 => Z₂
  r := fun | 0 => r₁ | 1 => r₂
  u := fun | 0 => û₁ | 1 => fun i => tp (LinearIsometryEquiv.refl ℝ E3) (ax R) (û₂ i)
  e := fun | 0 => e₁ | 1 => e₂

variable {Y₁ Y₂ : Finset E3} {Z₁ Z₂ r₁ r₂ : ℕ} {û₁ : Fin (r₁ + 1) → Wavefn Z₁}
  {û₂ : Fin (r₂ + 1) → Wavefn Z₂} {e₁ e₂ R b η : ℝ} {q : Quality}

/-- The protons of the array of two cells are `Y₁ ∪ (Y₂ + R e₃)`. -/
theorem pairArr_tot : (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).tot = pairY Y₁ Y₂ R := by
  change (Finset.univ : Finset (Fin 2)).biUnion _ = _
  ext a
  simp [pairArr, pairY, Fin.exists_fin_two]

/-- The neutral electron number of the array of two cells is `Z₁ + Z₂`. -/
theorem pairArr_Ztot : (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).Ztot = Z₁ + Z₂ :=
  Fin.sum_univ_two (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).Z

/-- The energy of the product of the reference states is `W = e₁ + e₂ + v₀₁`. -/
theorem pairArr_W (w : E3 → ℝ) : (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).W w
    = e₁ + e₂ + (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).v w (0 : Fin 2) (1 : Fin 2) := by
  have h1 : ∑ i, (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).e i = e₁ + e₂ :=
    Fin.sum_univ_two (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).e
  have h2 : ∀ F : Fin 2 → Fin 2 → ℝ, ∑ i, ∑ l with i < l, F i l = F 0 1 := fun F => by
    simp [Finset.sum_filter, Fin.sum_univ_two]
  rw [Arr.W, h1]
  exact congrArg _ (h2 ((pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).v w))

/-- Two cells of the same quality at distance `R` form an admissible array, with `row = R⁻³`. -/
theorem pairArr_ok (hR : 0 < R)
    (h₁ : IsCell q b η 0 Y₁ Z₁ û₁ e₁) (h₂ : IsCell q b η 0 Y₂ Z₂ û₂ e₂) :
    (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).Ok q b η R (1 / R ^ 3) where
  cell := by
    refine fun i : Fin 2 => ?_
    match i with
    | 0 => exact h₁
    | 1 =>
      exact A11_CellTransport_holds q b η e₂ Y₂ Z₂ r₂ û₂ h₂ (LinearIsometryEquiv.refl ℝ E3) (ax R)
  sep := by
    change ∀ i l : Fin 2, i ≠ l → R ≤ ‖sites2 R i - sites2 R l‖
    intro i l hil
    fin_cases i <;> fin_cases l <;> simp_all [sites2, norm_ax, le_abs_self]
  row_nonneg := by positivity
  row_le := by
    change ∀ i : Fin 2, ∑ l : Fin 2 with l ≠ i, 1 / ‖sites2 R i - sites2 R l‖ ^ 3 ≤ 1 / R ^ 3
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> simp [sites2, norm_ax, abs_of_pos hR]

/-- `W` differs from `e₁ + e₂` by at most `16 Z₀² c₀/R` for a kernel of smearing length `R/4`. -/
theorem abs_pairArr_W_sub_le {d row : ℝ} {w : E3 → ℝ}
    (hA : (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).Ok q b η d row)
    (hw : IsKernel q.c₀ (R / 4) w) :
    |(pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).W w - e₁ - e₂| ≤ 16 * q.Z₀ ^ 2 * q.c₀ / R := by
  rw [pairArr_W, show ∀ a b c : ℝ, a + b + c - a - b = c by intros; ring]
  refine (C1.abs_v_le hA hw _ _).trans (le_of_eq ?_)
  rw [div_div_eq_mul_div]
  ring

/-- The mean potential of the array is at most `16 Z₀ c₀/R` for a kernel of smearing length
`R/4`. -/
theorem abs_pairArr_B_le {d row : ℝ} {w : E3 → ℝ}
    (hA : (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).Ok q b η d row)
    (hw : IsKernel q.c₀ (R / 4) w) (z : E3) :
    |(pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).B w z| ≤ 16 * q.Z₀ * q.c₀ / R := by
  refine (C1.abs_B_le hA hw z).trans (le_of_eq ?_)
  rw [show ((pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).m : ℝ) = 2 from Nat.cast_ofNat,
    div_div_eq_mul_div]
  ring

end PairArray

/-! ## Two good units as an array -/

/-- **Cells for two good units with one `Quality`**, from M2.  Given `c₀`, `A₀` there are an
admissible `q` with these constants and the window `[lo, hi]`, and `D > 0`, such that for every
`b ≥ D` both units have cells of radius `b` at `0` with the cut-off error `D e^{-b/D}`, and with the
energies `E_{Y₁}(Z₁)`, `E_{Y₂}(Z₂)`. -/
theorem exists_pairCells (h2 : M2_CellOfUnit) {Y₁ Y₂ : Finset E3}
    {Z₁ Z₂ r₁ r₂ : ℕ} {u₁ : Fin (r₁ + 1) → H1State Z₁} {u₂ : Fin (r₂ + 1) → H1State Z₂}
    {g₁ g₂ c₁ c₂ lo hi c₀ A₀ : ℝ} (hU₁ : GoodUnit Y₁ Z₁ u₁ g₁ c₁ lo hi)
    (hU₂ : GoodUnit Y₂ Z₂ u₂ g₂ c₂ lo hi) (hlo : 0 < lo) (hle : lo ≤ hi) (hc₀ : 0 < c₀)
    (hA₀ : 0 < A₀) : ∃ q : Quality, q.Ok ∧ q.c₀ = c₀ ∧ q.A₀ = A₀ ∧ q.lo = lo ∧ q.hi = hi ∧
      ∃ D : ℝ, 0 < D ∧ ∀ b, D ≤ b →
        ∃ (û₁ : Fin (r₁ + 1) → Wavefn Z₁) (û₂ : Fin (r₂ + 1) → Wavefn Z₂),
          IsCell q b (D * Real.exp (-b / D)) 0 Y₁ Z₁ û₁ (gsE Z₁ Y₁) ∧
          IsCell q b (D * Real.exp (-b / D)) 0 Y₂ Z₂ û₂ (gsE Z₂ Y₂) := by
  obtain ⟨q₁, ok₁, a₁, a₂, a₃, a₄, C₁, hC₁, cell₁⟩ :=
    h2 Y₁ Z₁ r₁ u₁ g₁ c₁ lo hi c₀ A₀ hU₁ hlo hle hc₀ hA₀
  obtain ⟨q₂, ok₂, b₁, b₂, b₃, b₄, C₂, hC₂, cell₂⟩ :=
    h2 Y₂ Z₂ r₂ u₂ g₂ c₂ lo hi c₀ A₀ hU₂ hlo hle hc₀ hA₀
  have hD0 : 0 < max C₁ C₂ := lt_max_of_lt_left hC₁
  refine ⟨⟨max q₁.Z₀ q₂.Z₀, min q₁.g q₂.g, min q₁.c q₂.c, min q₁.τ q₂.τ, c₀, A₀, lo, hi⟩,
    ⟨lt_min ok₁.g ok₂.g, lt_min ok₁.c ok₂.c, lt_min ok₁.τ ok₂.τ, hc₀, hA₀, hlo, hle⟩,
    rfl, rfl, rfl, rfl, max C₁ C₂, hD0, fun b hb => ?_⟩
  have hb0 : 0 < b := hD0.trans_le hb
  have hη : ∀ C : ℝ, 0 < C → C ≤ max C₁ C₂ →
      C * Real.exp (-b / C) ≤ max C₁ C₂ * Real.exp (-b / max C₁ C₂) := fun C h1 h2 => by
    refine mul_le_mul h2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hD0.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hb0.le h1 h2
  obtain ⟨û₁, d₁, -⟩ := cell₁ b ((le_max_left _ _).trans hb)
  obtain ⟨û₂, d₂, -⟩ := cell₂ b ((le_max_right _ _).trans hb)
  exact ⟨û₁, û₂,
    M0_Monotone_holds.1 q₁ _ b _ _ _ 0 Y₁ Z₁ r₁ û₁ d₁ hb0 (hη C₁ hC₁ (le_max_left _ _))
      (le_max_left _ _) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) a₁.symm a₂.symm
      a₃.le a₄.ge,
    M0_Monotone_holds.1 q₂ _ b _ _ _ 0 Y₂ Z₂ r₂ û₂ d₂ hb0 (hη C₂ hC₂ (le_max_right _ _))
      (le_max_right _ _) (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) b₁.symm
      b₂.symm b₃.le b₄.ge⟩

/-- **Two cells at distance `b⁸` satisfy the hypotheses of M5, M6 and M7 for large `b`.**  Let `q`
be admissible, `D > 0`, `C` real, `δ > 0`.  For all large natural `b`, with `R = b⁸`, `row = R⁻³`
and `η = D e^{-b/D}`: `b⁴ row² + η ≤ δ`, and for all cells of the two units of radius `b` with the
error `η`, every kernel `w` of smearing length `R/4` and every partition of unity `χ` of radius `b`,
the array `A` of the two cells has `|W - e₁ - e₂| ≤ δ` and satisfies `ArrayHyp` for every tilt
`μ ∈ [lo + δ, hi - δ]`. -/
theorem pairArr_hyp {q : Quality} (hq : q.Ok) {D : ℝ} (hD : 0 < D) (C : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b →
      D ≤ (b : ℝ) ∧ 0 < (b : ℝ) ∧ 16 * (b : ℝ) ≤ (b : ℝ) ^ 8 ∧
      (b : ℝ) ^ 4 * (1 / ((b : ℝ) ^ 8) ^ 3) ^ 2 + D * Real.exp (-(b : ℝ) / D) ≤ δ ∧
      ∀ (Y₁ Y₂ : Finset E3) (Z₁ Z₂ r₁ r₂ : ℕ) (û₁ : Fin (r₁ + 1) → Wavefn Z₁)
        (û₂ : Fin (r₂ + 1) → Wavefn Z₂) (e₁ e₂ : ℝ),
        IsCell q b (D * Real.exp (-(b : ℝ) / D)) 0 Y₁ Z₁ û₁ e₁ →
        IsCell q b (D * Real.exp (-(b : ℝ) / D)) 0 Y₂ Z₂ û₂ e₂ →
        ∀ (w : E3 → ℝ) (χ : Option (Fin 2) → E3 → ℝ), IsKernel q.c₀ ((b : ℝ) ^ 8 / 4) w →
        IsPartition q.A₀ b (sites2 ((b : ℝ) ^ 8)) χ →
          |(pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ ((b : ℝ) ^ 8)).W w - e₁ - e₂| ≤ δ ∧
          ∀ μ ∈ Set.Icc (q.lo + δ) (q.hi - δ),
            ArrayHyp q C (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ ((b : ℝ) ^ 8)) b
              (D * Real.exp (-(b : ℝ) / D)) ((b : ℝ) ^ 8) (1 / ((b : ℝ) ^ 8) ^ 3) μ w χ := by
  have ev : ∀ K : ℝ, ∀ᶠ b : ℕ in Filter.atTop, K / (b : ℝ) ≤ δ := fun K =>
    (tendsto_const_div_atTop_nhds_zero_nat K).eventually_le_const hδ
  have ev2 : ∀ K : ℝ, ∀ᶠ b : ℕ in Filter.atTop, K ≤ (b : ℝ) := fun K =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop K
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [ev (1 + D * D), ev (16 * q.Z₀ * q.c₀), ev (16 * q.Z₀ ^ 2 * q.c₀), ev2 D, ev2 C,
    ev2 16] with b e1 e2 e3 e4 e5 e6
  set x : ℝ := (b : ℝ)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx8 : x ≤ x ^ 8 := le_self_pow₀ hx1 (by norm_num)
  have hxx : x * x ≤ x ^ 8 := by
    calc x * x = x ^ 2 := by ring
      _ ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  set η := D * Real.exp (-x / D)
  have hη0 : 0 ≤ η := by positivity
  have hηx : η ≤ D * D / x := by
    have h1 : x / D ≤ Real.exp (x / D) := by linarith [Real.add_one_le_exp (x / D)]
    have h2 : Real.exp (-x / D) ≤ D / x := by
      rw [neg_div, Real.exp_neg, ← inv_div x D]
      exact inv_anti₀ (by positivity) h1
    calc η ≤ D * (D / x) := mul_le_mul_of_nonneg_left h2 hD.le
      _ = D * D / x := by ring
  have hrow : x ^ 4 * (1 / (x ^ 8) ^ 3) ^ 2 ≤ 1 / x := by
    have h1 : x ^ 4 * (1 / (x ^ 8) ^ 3) ^ 2 = 1 / x ^ 44 := by
      field_simp
    rw [h1]
    exact one_div_le_one_div_of_le hx0 (le_self_pow₀ hx1 (by norm_num))
  have hP : ∀ K : ℝ, 0 ≤ K → K / x ^ 8 ≤ K / x := fun K hK => div_le_div_of_nonneg_left hK hx0 hx8
  have hc₀ := hq.c₀
  refine ⟨e4, hx0, (mul_le_mul_of_nonneg_right e6 hx0.le).trans hxx,
    (add_le_add hrow hηx).trans (le_of_eq_of_le (by ring) e1), ?_⟩
  intro Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ h₁ h₂ w χ hw hχ
  have hok := pairArr_ok (pow_pos hx0 8) h₁ h₂
  have hB := fun z => abs_le.1 ((abs_pairArr_B_le hok hw z).trans
    ((hP (16 * q.Z₀ * q.c₀) (by positivity)).trans e2))
  refine ⟨(abs_pairArr_W_sub_le hok hw).trans
    ((hP (16 * q.Z₀ ^ 2 * q.c₀) (by positivity)).trans e3), fun μ hμ => ⟨hok, hw, hχ, e5,
      (mul_le_mul_of_nonneg_right e5 hx0.le).trans hxx, ?_, hη0, fun z =>
        ⟨by linarith [hμ.1, (hB z).2], by linarith [hμ.2, (hB z).1]⟩⟩⟩
  rw [mul_one_div, div_le_one (by positivity)]
  calc C * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right e5 (by positivity)
    _ = x ^ 3 := by ring
    _ ≤ x ^ 24 := pow_le_pow_right₀ hx1 (by norm_num)
    _ = (x ^ 8) ^ 3 := by ring

/-- **Two good units fit the hypotheses of M6 and M7**, from K1 and M2.  For a common
window `[lo, hi]`, `0 < lo < hi`, there is one admissible `Quality` such that for every smallness
constant `C` and every `δ > 0`, for all large natural `b`, the two cells at distance `b⁸` form an
array `A` of two sites with the protons `Y₁ ∪ (Y₂ + b⁸ e₃)` and `Z₁ + Z₂` electrons that satisfies
`ArrayHyp` for every tilt `μ ∈ [lo + δ, hi - δ]`, with `|W - E₁ - E₂| ≤ δ` and with the error terms
`b⁴ row² + η` and `η` at most `δ`.

For statements that need the reference states of the sites (their number `r_i + 1`), a given
constant `A₀` of the partition of unity, all partitions, or the exponential smallness of `η`, use
`exists_pairCells` and `pairArr_hyp`, of which this is a consequence. -/
theorem exists_pairArr (hK : K1_KernelExists) (h2 : M2_CellOfUnit) {Y₁ Y₂ : Finset E3}
    {Z₁ Z₂ r₁ r₂ : ℕ}
    {u₁ : Fin (r₁ + 1) → H1State Z₁} {u₂ : Fin (r₂ + 1) → H1State Z₂} {g₁ g₂ c₁ c₂ lo hi : ℝ}
    (hU₁ : GoodUnit Y₁ Z₁ u₁ g₁ c₁ lo hi) (hU₂ : GoodUnit Y₂ Z₂ u₂ g₂ c₂ lo hi) (hlo : 0 < lo)
    (hlt : lo < hi) : ∃ q : Quality, q.Ok ∧ ∀ C δ : ℝ, 1 ≤ C → 0 < δ → ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b →
      ∃ (A : Arr) (η row : ℝ) (w : E3 → ℝ) (χ : Option (Fin A.m) → E3 → ℝ), A.m = 2 ∧
        A.tot = pairY Y₁ Y₂ ((b : ℝ) ^ 8) ∧ A.Ztot = Z₁ + Z₂ ∧ 0 < (b : ℝ) ∧
        16 * (b : ℝ) ≤ (b : ℝ) ^ 8 ∧
        |A.W w - gsE Z₁ Y₁ - gsE Z₂ Y₂| ≤ δ ∧ (b : ℝ) ^ 4 * row ^ 2 + η ≤ δ ∧
        (0 ≤ (b : ℝ) ^ 4 * row ^ 2 + η ∧ η ≤ δ) ∧
        ∀ μ ∈ Set.Icc (lo + δ) (hi - δ), ArrayHyp q C A b η ((b : ℝ) ^ 8) row μ w χ := by
  obtain ⟨c₀, hc₀, hK⟩ := hK
  obtain ⟨A₀, ζ, hA₀, hcut⟩ := exists_isTwoCut A4_Localisation_holds
  obtain ⟨q, hq, rfl, rfl, rfl, rfl, D, hD, hcell⟩ :=
    exists_pairCells h2 hU₁ hU₂ hlo hlt.le hc₀ hA₀
  refine ⟨q, hq, fun C δ _ hδ => ?_⟩
  obtain ⟨b₁, h⟩ := pairArr_hyp hq hD C hδ
  refine ⟨b₁, fun b hb => ?_⟩
  obtain ⟨hDb, hb0, h16, herr, h⟩ := h b hb
  obtain ⟨û₁, û₂, d₁, d₂⟩ := hcell b hDb
  obtain ⟨w, hw⟩ := hK ((b : ℝ) ^ 8 / 4) (by positivity)
  obtain ⟨χ, hχ⟩ := hcut b ((b : ℝ) ^ 8) hb0 (by linarith)
  obtain ⟨hW, hyp⟩ := h Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ _ _ d₁ d₂ w χ hw hχ.part
  exact ⟨_, _, _, w, χ, rfl, pairArr_tot, pairArr_Ztot, hb0, h16, hW, herr,
    ⟨by positivity, le_trans (le_add_of_nonneg_left (by positivity)) herr⟩, hyp⟩

/-! ## The node -/

/-- **Node C1, two units: energy and charge margins**, from K1, M2, M6, M7.  Let `Y₁`,
`Y₂` be good units with `Z₁`, `Z₂` electrons on a common window `[lo, hi]`, `0 < lo < hi`, and
`ε > 0`.  There are `γ > 0` and `b₁` such that for all natural `b ≥ b₁` the union
`Y = Y₁ ∪ (Y₂ + b⁸ e₃)` has `Z = Z₁ + Z₂` protons, `|E_Y(Z) - E_{Y₁}(Z₁) - E_{Y₂}(Z₂)| ≤ ε`, and
`γ |k - Z| ≤ E_Y(k) - E_Y(Z) + t (k - Z)` for all `k` and all `t ∈ [lo + ε, hi - ε]`. -/
theorem C1_of (hK : K1_KernelExists) (h2 : M2_CellOfUnit) (h6 : M6_ArrayLower)
    (h7 : M7_ProductUpper) : C1_UnionMargins := by
  intro Y₁ Y₂ Z₁ Z₂ r₁ r₂ u₁ u₂ g₁ g₂ c₁ c₂ lo hi ε hU₁ hU₂ hlo hlt hε
  obtain ⟨q, hq, hA⟩ := exists_pairArr hK h2 hU₁ hU₂ hlo hlt
  obtain ⟨C, γ, hC, hγ, h6⟩ := h6 q hq
  have hC0 : 0 < C := by linarith
  -- the smallness of the errors
  obtain ⟨δ, hδ, hδ1, hδ2, hδ4, hδ5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ (hi - lo) / 2 ∧
      (2 * C + 3) * δ ≤ ε ∧ (2 * C + 3) * δ ≤ γ / 2 := by
    have h1 : 0 < hi - lo := sub_pos.2 hlt
    refine ⟨min (min ε ((hi - lo) / 2)) (min ε (γ / 2) / (2 * C + 3)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h2 : (2 * C + 3) * min (min ε ((hi - lo) / 2)) (min ε (γ / 2) / (2 * C + 3))
        ≤ min ε (γ / 2) := by
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    exact ⟨h2.trans (min_le_left _ _), h2.trans (min_le_right _ _)⟩
  obtain ⟨b₁, hA⟩ := hA C δ hC hδ
  refine ⟨γ / 2, by positivity, b₁, fun b hb => ?_⟩
  obtain ⟨A, η, row, w, χ, hm, htot, hZ, hb0, h16, hW, herr, -, hyp⟩ := hA b hb
  have hmid := hyp ((lo + hi) / 2) ⟨by linarith, by linarith⟩
  -- the upper bound M7 and the lower bound M6
  have up := h7 q A b η ((b : ℝ) ^ 8) row w hq hmid.ok hb0 h16 hmid.kernel
  have low : ∀ μ ∈ Set.Icc (lo + δ) (hi - δ), ∀ n : ℕ,
      A.W w - C * A.m * ((b : ℝ) ^ 4 * row ^ 2 + η) + γ * |(n : ℝ) - A.Ztot|
        ≤ gsE n A.tot + μ * ((n : ℝ) - A.Ztot) := fun μ hμ n =>
    C1.gsE_array_ge hγ (hyp μ hμ) (h6 A b η _ row μ w χ (hyp μ hμ)) n
  rw [htot, hZ, hm] at up
  simp only [htot, hZ, hm] at low
  have hloss : C * (2 : ℕ) * ((b : ℝ) ^ 4 * row ^ 2 + η) ≤ 2 * C * δ := by
    have h1 := mul_le_mul_of_nonneg_left herr hC0.le
    push_cast
    linarith
  have hηδ : η ≤ δ := le_trans (le_add_of_nonneg_left (by positivity)) herr
  have hup := up.2
  push_cast at hup hloss
  have hWa := abs_le.1 hW
  refine ⟨up.1, abs_le.2 ⟨?_, ?_⟩, fun k t ht => ?_⟩
  · have h := low ((lo + hi) / 2) ⟨by linarith, by linarith⟩ (Z₁ + Z₂)
    rw [sub_self, abs_zero, mul_zero, mul_zero, add_zero, add_zero] at h
    push_cast at h
    linarith [hWa.1]
  · nlinarith [hWa.2]
  · rcases eq_or_ne k (Z₁ + Z₂) with rfl | hk
    · simp
    · have h := low t ⟨by linarith [ht.1], by linarith [ht.2]⟩ k
      have h3 : (1 : ℝ) ≤ |(k : ℝ) - (Z₁ + Z₂ : ℕ)| := by
        have h4 : ((k : ℤ) - (Z₁ + Z₂ : ℕ)) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hk)
        exact_mod_cast Int.one_le_abs h4
      push_cast at h h3 ⊢
      nlinarith

/-! ## Two hydrogen atoms; a dimer and a hydrogen atom -/

/-- C1 for two hydrogen atoms: the margins of the dimer `{0, b⁸ e₃}` that C3 needs, on the window
`[.135, .465]`, with a constant that does not depend on `b`. -/
theorem dimer_margin_of (h1 : C1_UnionMargins) (h9 : H9_HydrogenUnit) : ∃ γ : ℝ, 0 < γ ∧
    ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b → (dimer ((b : ℝ) ^ 8)).card = 2 ∧
      ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (135 / 1000 : ℝ) (465 / 1000) →
        γ * |(k : ℝ) - (2 : ℕ)| ≤ gsE k (dimer ((b : ℝ) ^ 8)) - gsE 2 (dimer ((b : ℝ) ^ 8))
          + t * ((k : ℝ) - (2 : ℕ)) := by
  obtain ⟨u, g, c, hU, -⟩ := h9
  obtain ⟨γ, hγ, b₁, h⟩ := h1 {0} {0} 1 1 1 1 u u g g c c _ _ (1 / 200) hU hU (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨γ, hγ, b₁, fun b hb => ?_⟩
  obtain ⟨e1, -, e2⟩ := h b hb
  rw [pairY_dimer] at e1
  simp only [pairY_dimer] at e2
  exact ⟨e1, fun k t ht => e2 k t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- C1 for a dimer unit and a hydrogen atom: the margins of the trimer `{0, L e₃, b⁸ e₃}` that C8
needs, on the window `[.14, .46]`, with a constant that does not depend on `b`. -/
theorem trimer_margin_of (h1 : C1_UnionMargins) (h9 : H9_HydrogenUnit)
    {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2} (hD : IsDimerUnit L g c u f) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b → (trimer L ((b : ℝ) ^ 8)).card = 3 ∧
      ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (14 / 100 : ℝ) (46 / 100) →
        γ * |(k : ℝ) - (3 : ℕ)| ≤ gsE k (trimer L ((b : ℝ) ^ 8)) - gsE 3 (trimer L ((b : ℝ) ^ 8))
          + t * ((k : ℝ) - (3 : ℕ)) := by
  obtain ⟨u', g', c', hU, -⟩ := h9
  have hU' := M0_Monotone_holds.2 _ _ _ _ _ _ _ _ (135 / 1000) (465 / 1000) hU (by norm_num)
    (by norm_num)
  obtain ⟨γ, hγ, b₁, h⟩ := h1 (dimer L) {0} 2 1 0 1 u u' g g' c c' _ _ (1 / 200) hD.good hU'
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨γ, hγ, b₁, fun b hb => ?_⟩
  obtain ⟨e1, -, e2⟩ := h b hb
  rw [pairY_trimer] at e1
  simp only [pairY_trimer] at e2
  exact ⟨e1, fun k t ht => e2 k t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

end D69N
