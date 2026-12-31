import Results.Exchange.Spin
import Results.Exchange.Cluster
import Results.Exchange.Limit
import Results.Exchange.GroundState

/-! Package B24 "Main": the two limits of `Target`, from the packages Spin (B1), GroundState (B5),
Cluster (B18) and Limit (B23). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

/-- `e^(-5a/2)` is negligible. -/
theorem exp_small (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in atTop, A * Real.exp (-(5 / 2) * a) ≤ ε * exchangeScale a := by
  have h : Tendsto (fun a : ℝ => |A| * Real.exp (-(1 / 2) * a)) atTop (𝓝 (|A| * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))).const_mul _
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with a h1 ha
  have h2 : (1 : ℝ) ≤ a ^ (5 / 2 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have h3 : Real.exp (-(5 / 2) * a) = Real.exp (-(1 / 2) * a) * Real.exp (-2 * a) := by
    rw [← Real.exp_add]; ring_nf
  have h4 := Real.exp_pos (-2 * a)
  calc A * Real.exp (-(5 / 2) * a) ≤ |A| * Real.exp (-(1 / 2) * a) * Real.exp (-2 * a) := by
        rw [h3, ← mul_assoc]; gcongr; exact le_abs_self A
    _ ≤ ε * Real.exp (-2 * a) := by gcongr
    _ ≤ ε * exchangeScale a := by
        rw [exchangeScale]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h4.le h2) hε.le

/-- From an estimate for every `ε` to the limit. -/
theorem tendsto_of_le {J : ℝ → ℝ} {l B : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, |J a - l * exchangeScale a| ≤ B * ε * exchangeScale a) :
    Tendsto (fun a => J a / exchangeScale a) atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB : 0 < |B| + 1 := by positivity
  filter_upwards [h (ε / 2 / (|B| + 1)) (by positivity), eventually_gt_atTop 0] with a h1 ha
  have hs := exchangeScale_pos ha
  have e : J a / exchangeScale a - l = (J a - l * exchangeScale a) / exchangeScale a := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  refine h1.trans_lt (mul_lt_mul_of_pos_right ?_ hs)
  calc B * (ε / 2 / (|B| + 1)) ≤ (|B| + 1) * (ε / 2 / (|B| + 1)) := by
        gcongr; linarith [le_abs_self B]
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The splitting of two hydrogen atoms has the limit `γ`. -/
theorem targetPair : TargetPair := by
  obtain ⟨A, hA⟩ := cluster_two
  refine tendsto_of_le (B := 3) fun ε hε => ?_
  filter_upwards [hA, limit_tex (n := 2) (.inl rfl) ε hε, exists_ground (n := 2) (.inl rfl),
    exp_small A ε hε, eventually_gt_atTop 0] with a h1 h2 h3 h4 ha
  obtain ⟨G⟩ := h3 _ (equi_pairC ha)
  have e1 := h1 _ (equi_pairC ha) G
  have e2 := h2 _ (equi_pairC ha) G 0 1 (by decide)
  rw [splittingPair, spinEnergy_triplet ha, spinEnergy_singlet ha]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- The splitting of the equilateral triangle has the limit `(3/2) γ`. -/
theorem targetTriangle : TargetTriangle := by
  obtain ⟨A, hA⟩ := cluster_three
  refine tendsto_of_le (B := 22) fun ε hε => ?_
  filter_upwards [hA, limit_tex (n := 3) (.inr rfl) ε hε, exists_ground (n := 3) (.inr rfl),
    exp_small A ε hε, eventually_gt_atTop 0] with a h1 h2 h3 h4 ha
  obtain ⟨G⟩ := h3 _ (equi_triC ha)
  have e1 := h1 _ (equi_triC ha) G
  have e2 := h2 _ (equi_triC ha) G 0 1 (by decide)
  have e3 := h2 _ (equi_triC ha) G 0 2 (by decide)
  have e4 := h2 _ (equi_triC ha) G 1 2 (by decide)
  rw [splittingTriangle, spinEnergy_quartet ha, spinEnergy_doublet ha]
  generalize tex (triC a) a G.φ 0 1 = t₁ at *
  generalize tex (triC a) a G.φ 0 2 = t₂ at *
  generalize tex (triC a) a G.φ 1 2 = t₃ at *
  rw [abs_le] at e2 e3 e4
  have f1 : |t₁ - t₂| ≤ 2 * (ε * exchangeScale a) := by rw [abs_le]; constructor <;> linarith
  have f2 : |t₂ - t₃| ≤ 2 * (ε * exchangeScale a) := by rw [abs_le]; constructor <;> linarith
  have f3 : |t₁ - t₃| ≤ 2 * (ε * exchangeScale a) := by rw [abs_le]; constructor <;> linarith
  have e5 := abs_le.1 (e1.trans (add_le_add h4 (by linarith :
    3 * (|t₁ - t₂| + |t₂ - t₃| + |t₁ - t₃|) ≤ 18 * (ε * exchangeScale a))))
  rw [abs_le]
  constructor <;> linarith [e5.1, e5.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- The frozen statement `Target`: both limits. -/
theorem target : Target := ⟨targetPair, targetTriangle⟩

end Results.Exchange
