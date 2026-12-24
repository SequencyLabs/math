/-
Chain rule for Lipschitz functions of a function with a gradient in L².
-/
module

public import Determinant.Grad.Energy

/-!
# The chain rule for Lipschitz functions

1. `HasGrad.comp`: if `Φ` is Lipschitz, `Φ 0 = 0`, `∇V = G`, and for almost every `x` the function
   `t ↦ Φ(V(x) + t G_j(x))` has the derivative `G'_j(x)` at `0`, then `∇(Φ ∘ V) = G'`.
2. `HasGrad.exists_comp`: `Φ ∘ V` has some gradient if `Φ` is Lipschitz with values in `ℝⁿ`.
3. `HasGrad.ae_eq_zero`: `∇V = 0` almost everywhere on `{V = 0}`.  `HasGrad.ae_eq_of_ae_eq_on`: if
   `V = W` on a set `A`, then `∇V = ∇W` almost everywhere on `A`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A derivative of a Lipschitz function along a line has norm at most `K |v|`. -/
theorem norm_le_of_hasDerivAt_line {Φ : E → F} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) {y v : E} {w : F}
    (h : HasDerivAt (fun t : ℝ => Φ (y + t • v)) w 0) : ‖w‖ ≤ K * ‖v‖ := by
  refine le_of_tendsto h.tendsto_slope_zero.norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < |t| := abs_pos.2 ht
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ ht']
  refine (hΦ.norm_sub_le _ _).trans (le_of_eq ?_)
  simp only [zero_add, zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  ring

namespace HasGrad

variable {V W : Rd d → E} {G H : Fin d → Rd d → E}

/-! ## The chain rule -/

/-- **Chain rule.**  Let `Φ` be Lipschitz with `Φ 0 = 0`, let `V` have the gradient `G`, and suppose
that for every `j` and almost every `x` the function `t ↦ Φ(V(x) + t G_j(x))` has the derivative
`G'_j(x)` at `0`.  Then `Φ ∘ V` has the gradient `G'`.  (`G'` is automatically measurable.) -/
theorem comp (h : HasGrad V G) {Φ : E → F} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) (h0 : Φ 0 = 0)
    {G' : Fin d → Rd d → F}
    (hG' : ∀ j, ∀ᵐ x, HasDerivAt (fun t : ℝ => Φ (V x + t • G j x)) (G' j x) 0) :
    HasGrad (fun x => Φ (V x)) G' := by
  have hVm := h.memLp.aestronglyMeasurable
  have hGm (j : Fin d) := (h.grad_memLp j).aestronglyMeasurable
  -- the difference quotient of `Φ` along the gradient
  set q : Fin d → ℝ → Rd d → F := fun j t x => t⁻¹ • (Φ (V x + t • G j x) - Φ (V x)) with hq
  have hqm (j : Fin d) (t : ℝ) : AEStronglyMeasurable (q j t) :=
    ((hΦ.continuous.comp_aestronglyMeasurable (hVm.add ((hGm j).const_smul t))).sub
      (hΦ.continuous.comp_aestronglyMeasurable hVm)).const_smul _
  have hlim (j : Fin d) : ∀ᵐ x, Tendsto (fun t => q j t x) (𝓝[≠] 0) (𝓝 (G' j x)) := by
    filter_upwards [hG' j] with x hx
    simpa [hq] using hx.tendsto_slope_zero
  have hG'm (j : Fin d) : AEStronglyMeasurable (G' j) :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ)) (hqm j) (hlim j)
  have hG'b (j : Fin d) : ∀ᵐ x, ‖G' j x‖ ≤ K * ‖G j x‖ := by
    filter_upwards [hG' j] with x hx using norm_le_of_hasDerivAt_line hΦ hx
  refine ⟨hΦ.comp_memLp h0 h.memLp, fun j => (h.grad_memLp j).of_le_mul (hG'm j) (hG'b j),
    fun j => ?_⟩
  have h1 : Tendsto (fun t => ENNReal.ofReal K * eLpNorm (dq V j t - G j) 2 volume) (𝓝[≠] 0)
      (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (h.tendsto_dq j) (.inr ENNReal.ofReal_ne_top)
  have h2 : Tendsto (fun t => eLpNorm (q j t - G' j) 2 volume) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_eLpNorm_two_of_dominated (b := fun x => 2 * K * ‖G j x‖)
      ((h.grad_memLp j).norm.const_mul _) (.of_forall fun t => (hqm j t).sub (hG'm j)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < |t| := abs_pos.2 ht
      filter_upwards [hG'b j] with x hx
      have h3 : ‖q j t x‖ ≤ K * ‖G j x‖ := by
        rw [hq, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ ht']
        refine (hΦ.norm_sub_le _ _).trans (le_of_eq ?_)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        ring
      calc ‖(q j t - G' j) x‖ ≤ ‖q j t x‖ + ‖G' j x‖ := norm_sub_le _ _
        _ ≤ 2 * K * ‖G j x‖ := by linarith
    · filter_upwards [hlim j] with x hx
      simpa using hx.sub_const (G' j x)
  have h3 : Tendsto (fun t => ENNReal.ofReal K * eLpNorm (dq V j t - G j) 2 volume +
      eLpNorm (q j t - G' j) 2 volume) (𝓝[≠] 0) (𝓝 0) := by simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < |t| := abs_pos.2 ht
  set r : Rd d → F := fun x => t⁻¹ • (Φ (V (x + t • ev j)) - Φ (V x + t • G j x)) with hr
  have h4 : (fun x => t⁻¹ • (Φ (V (x + t • ev j)) - Φ (V x)) - G' j x) = r + (q j t - G' j) := by
    ext x
    simp only [hr, hq, Pi.add_apply, Pi.sub_apply, smul_sub]
    abel
  rw [h4]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (.of_forall fun x => ?_) 2
  · exact ((hΦ.continuous.comp_aestronglyMeasurable (Kinetic.aestronglyMeasurable_shift hVm _)).sub
      (hΦ.continuous.comp_aestronglyMeasurable (hVm.add ((hGm j).const_smul t)))).const_smul _
  · rw [hr, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ ht']
    refine (hΦ.norm_sub_le _ _).trans (le_of_eq ?_)
    have h5 : V (x + t • ev j) - (V x + t • G j x) = t • (dq V j t - G j) x := by
      simp only [dq, Pi.sub_apply, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
      abel
    rw [h5, norm_smul, Real.norm_eq_abs]
    ring

/-! ## Existence of the gradient of a Lipschitz function of `V` -/

/-- A real Lipschitz function of `V` has a gradient. -/
theorem exists_comp_real (h : HasGrad V G) {Φ : E → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (h0 : Φ 0 = 0) : ∃ g : Fin d → Rd d → ℝ, HasGrad (fun x => Φ (V x)) g := by
  have hm : MemLp (fun x => Φ (V x)) 2 volume := hΦ.comp_memLp h0 h.memLp
  refine exists_hasGrad_real ?_ hm
  set a : ℝ≥0∞ := ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 with ha
  have ha' : a ≠ ⊤ := h.sum_lintegral_ne_top
  have h1 : a < a + 1 := ENNReal.lt_add_right ha' one_ne_zero
  rw [Kinetic.Textbook.dirichlet_eq hm]
  refine ne_top_of_le_ne_top (b := (K : ℝ≥0∞) ^ 2 * (a + 1)) (by finiteness)
    (Kinetic.dirichlet_le_of_frequently_real hm (Eventually.frequently ?_))
  filter_upwards [h.eventually_sum_diffSq_le h1] with t ht
  calc _ ≤ ∑ j, (K : ℝ≥0∞) ^ 2 * Kinetic.diffSq V (t • ev j) :=
        Finset.sum_le_sum fun j _ => Kinetic.diffSq_le_of_norm_sub_le (p := fun _ => True)
          (.of_forall fun _ => trivial) (fun _ _ _ _ => hΦ.norm_sub_le _ _) _
    _ ≤ (K : ℝ≥0∞) ^ 2 * (‖t‖ₑ ^ 2 * (a + 1)) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = _ := mul_left_comm _ _ _

/-- A Lipschitz function of `V` with values in `ℝⁿ` has a gradient. -/
theorem exists_comp (h : HasGrad V G) {n : ℕ} {Φ : E → Vec n} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (h0 : Φ 0 = 0) : ∃ G' : Fin d → Rd d → Vec n, HasGrad (fun x => Φ (V x)) G' := by
  have h1 (k : Fin n) : ∃ g : Fin d → Rd d → ℝ, HasGrad (fun x => Φ (V x) k) g := by
    refine h.exists_comp_real (Φ := fun v => Φ v k) (K := K)
      (LipschitzWith.of_dist_le_mul fun x y => ?_) (by simp [h0])
    rw [dist_eq_norm, dist_eq_norm]
    exact (PiLp.norm_apply_le (Φ x - Φ y) k).trans (hΦ.norm_sub_le _ _)
  choose g hg using h1
  exact ⟨fun j x => WithLp.toLp 2 fun k => g k j x, .of_component hg⟩

/-! ## The gradient on level sets -/

/-- **The gradient of `V` is zero almost everywhere on the set `{V = 0}`.** -/
theorem ae_eq_zero (h : HasGrad V G) (j : Fin d) : ∀ᵐ x, V x = 0 → G j x = 0 := by
  -- `N = ‖V‖` has a gradient `g`; on `{V = 0}` it is the limit of `±‖(quotient of V)‖`
  obtain ⟨g, hg⟩ := h.exists_comp_real lipschitzWith_one_norm norm_zero
  have key {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ 𝓝[≠] 0) :
      ∃ t : ℕ → ℝ, Tendsto t atTop l ∧ ∀ᵐ x,
        Tendsto (fun n => dq (fun x => ‖V x‖) j (t n) x) atTop (𝓝 (g j x)) ∧
        Tendsto (fun n => ‖dq V j (t n) x‖) atTop (𝓝 ‖G j x‖) := by
    obtain ⟨t, ht, h1⟩ := hg.exists_seq_tendsto_ae j hl
    obtain ⟨s, hs, h2⟩ := h.exists_seq_tendsto_ae j (l := map t atTop) (ht.trans hl)
    refine ⟨s, hs.trans ht, ?_⟩
    filter_upwards [h1, h2] with x h3 h4
    have h5 : Tendsto (fun t => dq (fun x => ‖V x‖) j t x) (map t atTop) (𝓝 (g j x)) :=
      tendsto_map'_iff.2 h3
    exact ⟨h5.comp hs, h4.norm⟩
  obtain ⟨t, ht, h1⟩ := key (l := 𝓝[>] 0) (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  obtain ⟨s, hs, h2⟩ := key (l := 𝓝[<] 0) (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  filter_upwards [h1, h2] with x h1 h2 hx
  have h3 : g j x = ‖G j x‖ := by
    refine tendsto_nhds_unique (h1.1.congr' ?_) h1.2
    filter_upwards [(tendsto_nhdsWithin_iff.1 ht).2] with n (hn : 0 < t n)
    simp [dq, hx, norm_smul, abs_of_pos hn]
  have h4 : g j x = -‖G j x‖ := by
    refine tendsto_nhds_unique (h2.1.congr' ?_) h2.2.neg
    filter_upwards [(tendsto_nhdsWithin_iff.1 hs).2] with n (hn : s n < 0)
    simp [dq, hx, norm_smul, abs_of_neg hn]
  exact norm_eq_zero.1 (by linarith)

/-- If `V` and `W` have gradients, then these agree almost everywhere on the set `{V = W}`. -/
theorem ae_eq_of_eq (h : HasGrad V G) (h' : HasGrad W H) (j : Fin d) :
    ∀ᵐ x, V x = W x → G j x = H j x := by
  filter_upwards [(h.sub h').ae_eq_zero j] with x hx hVW
  exact sub_eq_zero.1 (hx (sub_eq_zero.2 hVW))

/-- **Locality**: if `V = W` almost everywhere on a set `A`, then the gradients agree almost
everywhere on `A`.  The set need not be measurable. -/
theorem ae_eq_of_ae_eq_on (h : HasGrad V G) (h' : HasGrad W H) {A : Set (Rd d)}
    (hA : ∀ᵐ x, x ∈ A → V x = W x) (j : Fin d) : ∀ᵐ x, x ∈ A → G j x = H j x := by
  filter_upwards [h.ae_eq_of_eq h' j, hA] with x h1 h2 hx using h1 (h2 hx)

end HasGrad

end Determinant
