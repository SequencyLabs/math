/-
D69N formalization, the route to `WitnessHartree`: node M5, third auxiliary file.
Everything in this file is proved; the node A3 is a visible hypothesis where it is used.
-/
module

public import D69N.Route.BranchInequalityAuxMean

/-!
# Node M5, auxiliary file 3: single sites and scalar losses

* `ledger`: one smallness constant `C`, depending on the `Quality` and on the constant of K10 only,
  such that the reserve of a charged site pays all its losses for every electron number `k`, and the
  lower end `lo` of the window pays the losses of an exterior electron.
* `neutral_in_branch`, `charged_in_branch`: the estimates of a cell for a group of electrons in a
  branch function (node A3 as hypothesis).
* `mean_debit`, `mean_debit_le`: the localisation debit, sorted by groups.
* `sum_pairs_le`: the pairs of sites that are not both neutral cost at most `R` per charged site.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N.M5

variable {n k r m : ℕ}

/-! ## The loss ledger -/

/-- **Loss ledger.**  `K` is the constant of K10.  One constant `C`, chosen before `b`, `d`, `row`,
`Z`, `k`, pays the self-energy, the oscillation of `B_w`, the debit and the missing `v_{il}` of a
charged site with any number `k` of electrons out of its reserve, the losses of an exterior
electron out of `lo/2`, and gives `16 b ≤ d`. -/
theorem ledger (Z₀ : ℕ) (c₀ A₀ τ lo K : ℝ) (hc : 0 < c₀) (hA : 0 < A₀) (hτ : 0 < τ) (hlo : 0 < lo)
    (hK : 0 < K) : ∃ C : ℝ, 1 ≤ C ∧ ∀ b d row : ℝ, C ≤ b → C * b ≤ d → 0 ≤ row →
      C * b ^ 2 * row ≤ 1 →
      (∀ Z k : ℕ, Z ≤ Z₀ → 2 * c₀ / d * ((Z : ℝ) + k) ^ 2 + K * (1 / d + b ^ 2 * row) * (1 + k)
          + k * (A₀ / (2 * b ^ 2)) + K * (b ^ 2 * row) ≤ τ * ((1 + k) ^ 2 / b + (1 + k))) ∧
      2 * c₀ / d + 3 * Z₀ / b + A₀ / (2 * b ^ 2) ≤ lo / 2 ∧ 16 * b ≤ d := by
  obtain ⟨C, hC1, h1, h2, h3⟩ : ∃ C : ℝ, 16 ≤ C ∧ 2 * c₀ * (Z₀ + 1) ^ 2 ≤ C * τ ∧
      3 * K + A₀ ≤ C * τ ∧ 2 * (2 * c₀ + 3 * Z₀ + A₀) ≤ C * lo := by
    have p1 : 0 ≤ 2 * c₀ * ((Z₀ : ℝ) + 1) ^ 2 / τ := by positivity
    have p2 : 0 ≤ (3 * K + A₀) / τ := by positivity
    have p3 : 0 ≤ 2 * (2 * c₀ + 3 * (Z₀ : ℝ) + A₀) / lo := by positivity
    refine ⟨16 + 2 * c₀ * (Z₀ + 1) ^ 2 / τ + (3 * K + A₀) / τ + 2 * (2 * c₀ + 3 * Z₀ + A₀) / lo,
      by linarith, ?_, ?_, ?_⟩
    all_goals
      rw [← div_le_iff₀ (by assumption)]
      linarith
  have hC0 : 0 < C := by linarith
  refine ⟨C, by linarith, fun b d row hb hd hr hs => ?_⟩
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have e1 : 1 / d ≤ 1 / (C * b) := one_div_le_one_div_of_le (by positivity) hd
  have e3 : b ^ 2 * row ≤ 1 / C := by rw [le_div_iff₀ hC0]; linarith
  have e4 : 1 / b ≤ 1 / C := one_div_le_one_div_of_le hC0 hb
  have e5 : A₀ / (2 * b ^ 2) ≤ A₀ * (1 / C) := by
    rw [div_eq_mul_one_div]; gcongr; nlinarith
  have e6 : 0 ≤ b ^ 2 * row := by positivity
  have eCd : C ≤ d := le_trans (by nlinarith) hd
  have i0 : 0 < 1 / C := by positivity
  have q (a t : ℝ) (h : a ≤ C * t) : a * (1 / C) ≤ t := by
    rw [mul_one_div, div_le_iff₀ hC0]; linarith
  refine ⟨fun Z k hZ => ?_, ?_, by nlinarith⟩
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hZ' : (Z : ℝ) ≤ Z₀ := by exact_mod_cast hZ
    have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
    have s1 : ((Z : ℝ) + k) ^ 2 ≤ (Z₀ + 1) ^ 2 * (1 + k) ^ 2 := by
      rw [← mul_pow]; gcongr; nlinarith
    have t1 : 2 * c₀ / d * ((Z : ℝ) + k) ^ 2 ≤ τ * ((1 + k) ^ 2 / b) := by
      calc 2 * c₀ / d * ((Z : ℝ) + k) ^ 2 = 2 * c₀ * (1 / d) * ((Z : ℝ) + k) ^ 2 := by ring
        _ ≤ 2 * c₀ * (1 / (C * b)) * ((Z₀ + 1) ^ 2 * (1 + k) ^ 2) := by gcongr
        _ = (2 * c₀ * (Z₀ + 1) ^ 2 * (1 / C)) * ((1 + k) ^ 2 / b) := by field_simp
        _ ≤ _ := by gcongr; exact q _ _ h1
    have t2 : K * (1 / d + b ^ 2 * row) * (1 + k) ≤ K * (1 / C + 1 / C) * (1 + k) := by
      gcongr
    have t3 : k * (A₀ / (2 * b ^ 2)) ≤ (1 + k) * (A₀ * (1 / C)) := by gcongr; linarith
    have t4 : K * (b ^ 2 * row) ≤ K * (1 / C) * (1 + k) := by
      calc K * (b ^ 2 * row) ≤ K * (1 / C) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
    have t5 : (3 * K + A₀) * (1 / C) * (1 + k) ≤ τ * (1 + k) := by gcongr; exact q _ _ h2
    rw [mul_add]
    linarith
  · have := q (2 * c₀ + 3 * Z₀ + A₀) (lo / 2) (by linarith)
    have t1 : 2 * c₀ / d ≤ 2 * c₀ * (1 / C) := by
      rw [div_eq_mul_one_div]; gcongr
    have t2 : 3 * (Z₀ : ℝ) / b ≤ 3 * Z₀ * (1 / C) := by rw [div_eq_mul_one_div]; gcongr
    linarith

/-! ## Cells in a branch function -/

/-- A neutral cell in a branch function: `(e - η) ‖J‖² + g · exc ≤ form(S; J) - ⟨∑ D⟩`. -/
theorem neutral_in_branch (h3 : A3_SliceTransfer) {q : Quality} {b η e : ℝ} {y : E3}
    {Y : Finset E3} {Z : ℕ} {u : Fin (r + 1) → Wavefn Z} (hc : IsCell q b η y Y Z u e)
    {D : E3 → ℝ} (hD : Measurable D) (hD1 : ∀ x, 0 ≤ D x ∧ D x ≤ q.A₀ / b ^ 2)
    (hD2 : ∀ x, ‖x - y‖ ≤ b / 2 → D x = 0) (S : Finset (Fin n)) (h : S.card = Z) {J : Wavefn n}
    (hJ : Smooth J) (ha : AntisymmOn S J) (hs : SuppIn (Metric.closedBall y b) S J) :
    (e - η) * nSq J + q.g * excOn u S h J ≤ formOn Y S J - mean J fun x => ∑ j ∈ S, D (x j) :=
  h3 True n Z (r + 1) S h Y _ D (e - η) q.g u hD
    ⟨q.A₀ / b ^ 2, fun x => abs_le.2 ⟨by linarith [(hD1 x).1, (hD1 x).2], (hD1 x).2⟩⟩ hc.frame.1
    (fun f hf hf' hf2 => hc.neutral D hD hD1 hD2 f hf (hf' trivial) hf2) J hJ (fun _ => ha) hs

/-- A charged cell in a branch function, at a tilt `t` in the window. -/
theorem charged_in_branch (h3 : A3_SliceTransfer) {q : Quality} {b η e : ℝ} {y : E3}
    {Y : Finset E3} {Z : ℕ} {u : Fin (r + 1) → Wavefn Z} (hc : IsCell q b η y Y Z u e)
    (S : Finset (Fin n)) (hk : S.card ≠ Z) {t : ℝ} (ht : t ∈ Set.Icc q.lo q.hi) {J : Wavefn n}
    (hJ : Smooth J) (ha : AntisymmOn S J) (hs : SuppIn (Metric.closedBall y b) S J) :
    (e + q.c * |(S.card : ℝ) - Z| + q.τ * ((1 + S.card) ^ 2 / b + (1 + S.card))
      - t * ((S.card : ℝ) - Z)) * nSq J ≤ formOn Y S J := by
  have h := h3 True n S.card 0 S rfl Y _ (fun _ => 0)
    (e + q.c * |(S.card : ℝ) - Z| + q.τ * ((1 + S.card) ^ 2 / b + (1 + S.card))
      - t * ((S.card : ℝ) - Z)) 0 (fun i => i.elim0)
    measurable_const ⟨0, by simp⟩ (fun i => i.elim0)
    (fun f hf hf' hf2 => by
      have h1 := hc.charged S.card hk t ht f hf (hf' trivial) hf2
      have h0 : mean f (fun x => ∑ j, (fun _ : E3 => (0 : ℝ)) (x j)) = 0 := by simp [mean]
      rw [h0, zero_mul, add_zero, sub_zero]
      linarith) J hJ (fun _ => ha) hs
  simpa [mean] using h

/-! ## The localisation debit -/

section Debit
variable {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}

theorem debit_measurable (h : IsPartition A₀ b y χ) : Measurable (debit χ) := by
  have h1 : Continuous (debit χ) := by
    unfold debit
    refine continuous_const.mul (continuous_finsetSum _ fun o _ => ?_)
    exact ((h.smooth o).continuous_fderiv (by norm_num)).norm.pow 2
  exact h1.measurable

theorem debit_nonneg (χ : Option (Fin m) → E3 → ℝ) (x : E3) : 0 ≤ debit χ x := by
  unfold debit; positivity

theorem debit_le (h : IsPartition A₀ b y χ) (x : E3) : debit χ x ≤ A₀ / (2 * b ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_left (h.grad_le x) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine h1.trans_eq ?_
  rw [div_mul_div_comm, one_mul]

theorem debit_le' (h : IsPartition A₀ b y χ) (x : E3) : debit χ x ≤ A₀ / b ^ 2 := by
  have h1 := h.grad_le x
  have h2 : 0 ≤ ∑ o, ‖fderiv ℝ (χ o) x‖ ^ 2 := by positivity
  unfold debit
  linarith

theorem debit_zero (h : IsPartition A₀ b y χ) (i : Fin m) (x : E3) (hx : ‖x - y i‖ ≤ b / 2) :
    debit χ x = 0 := by
  simp [debit, h.grad_zero i x hx]

theorem bm_debit (h : IsPartition A₀ b y χ) : BM (debit χ) :=
  ⟨debit_measurable h, A₀ / (2 * b ^ 2), fun x => by
    rw [abs_of_nonneg (debit_nonneg χ x)]; exact debit_le h x⟩

theorem mInt_debit (h : IsPartition A₀ b y χ) {J : Wavefn n} (hJ : Smooth J)
    (S : Finset (Fin n)) : MInt J fun x => ∑ j ∈ S, debit χ (x j) :=
  BM.mInt hJ (BM.sum S fun j _ => (bm_debit h).comp (measurable_pi_apply j))

/-- The debit of all electrons, sorted by groups. -/
theorem mean_debit (h : IsPartition A₀ b y χ) {J : Wavefn n} (hJ : Smooth J)
    {m' : ℕ} (lab : Fin n → Option (Fin m')) : mean J (fun x => ∑ j, debit χ (x j)) =
      mean J (fun x => ∑ j ∈ grp lab none, debit χ (x j))
        + ∑ i, mean J (fun x => ∑ j ∈ grp lab (some i), debit χ (x j)) := by
  have hi := fun i (_ : i ∈ Finset.univ) => mInt_debit h hJ (grp lab (some i))
  simp only [sum_univ_eq lab]
  rw [mean_add (mInt_debit h hJ _) (MInt.sum _ hi), mean_sum _ hi]

/-- The debit of a group is at most `|S| A₀/(2b²)`. -/
theorem mean_debit_le (h : IsPartition A₀ b y χ) {J : Wavefn n} (hJ : Smooth J)
    (S : Finset (Fin n)) : mean J (fun x => ∑ j ∈ S, debit χ (x j))
      ≤ S.card * (A₀ / (2 * b ^ 2)) * nSq J := by
  rw [← mean_const]
  refine mean_mono (mInt_debit h hJ S) (mInt_const hJ _)
    (Filter.Eventually.of_forall fun x s _ => ?_)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => debit_le h _

end Debit

/-! ## Pairs of sites -/

/-- If `|v_{il}| ≤ B_{il}` for `i ≠ l`, `B` symmetric with row sums at most `R`, then the sum of `v`
over all pairs is at most the sum over the pairs of sites with property `P`, plus `R` for every site
without it. -/
theorem sum_pairs_le (v B : Fin m → Fin m → ℝ) (P : Fin m → Prop) [DecidablePred P] (R : ℝ)
    (h : ∀ i l, i ≠ l → |v i l| ≤ B i l) (hs : ∀ i l, B i l = B l i)
    (hR : ∀ i, ∑ l with l ≠ i, B i l ≤ R) :
    ∑ i, ∑ l with i < l, v i l ≤ ∑ i with P i, ∑ l with P l ∧ i < l, v i l
      + ∑ i with ¬P i, R := by
  have h1 : ∑ i with ¬P i, ∑ l with l ≠ i, B i l ≤ ∑ i with ¬P i, R :=
    Finset.sum_le_sum fun i _ => hR i
  refine le_trans ?_ (add_le_add_right h1 _)
  have h2 : ∑ i with ¬P i, ∑ l with l ≠ i, B i l
      = ∑ i, ∑ l, ((if ¬P i ∧ i < l then B i l else 0) + if ¬P l ∧ i < l then B i l else 0) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i l => if ¬P l ∧ i < l then B i l else 0),
      ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    by_cases hi : P i
    · simp [hi]
    · rw [ite_eq_left hi, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases lt_trichotomy i l with hl | hl | hl
      · simp [hi, hl, hl.ne', hl.not_gt]
      · simp [hl]
      · simp [hi, hl, hl.ne, hl.not_gt, hs i l]
  have h3 : ∑ i with P i, ∑ l with P l ∧ i < l, v i l
      = ∑ i, ∑ l, if P i ∧ P l ∧ i < l then v i l else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i
    · simp [hi, Finset.sum_filter]
    · simp [hi]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : i < l
  · have h4 := (le_abs_self _).trans (h i l hl.ne)
    have h5 := (abs_nonneg _).trans (h i l hl.ne)
    by_cases hi : P i
    · by_cases hp : P l <;> simp [hl, hi, hp, h4]
    · by_cases hp : P l
      · simp [hl, hi, hp, h4]
      · simpa [hl, hi, hp] using h4.trans (le_add_of_nonneg_right h5)
  · simp [hl]

end D69N.M5
