module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Stub.C1
public import NextOrder.Stub.D1

/-!
# Speed, returns and time integrals (node TIMES of RETURNS)

`Ψ` is the flow of `m(p) - W(x)`, `(q_t,p_t) = Ψ^t z`, and `E = m(ξ) - W(q)` is the energy of `z`.

* `Ret.flowM_energy`: `E` is constant along the orbit.
* `Ret.flowM_near_shell`: if `|E| ≤ min(v₀/2, 1)`, the orbit stays in the ball where `m = |p|²`, so
  `q' = 2p` and `|p|² ≥ v₀/2`.
* `Ret.speed`: then `|q_s - q_t| ≥ c|s - t|` for `|s - t| ≤ τ₀`.
* `Ret.time_integral`: `∫_{-M}^{M} (1 + |x - q_t|/√h)⁻² dt ≤ A√h(1 + |E|/√h)` for every `x` and `z`.
  An interval of length `τ₀` is compared with the point where `|x - q_t|` is minimal, so no return
  has to be located.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-! ### The orbits of `m(p) - W` -/

/-- `∇W` is bounded. -/
theorem exists_gradient_le {v₀ B : ℝ} (hW : Pots W V v₀ B) :
    ∃ L, 0 ≤ L ∧ ∀ x, ‖gradient W x‖ ≤ L := by
  obtain ⟨L, hL⟩ := hW.W_bdd 1
  have h (x : Pos d) : ‖gradient W x‖ ≤ L := by
    rw [Dyn.norm_gradient, ← norm_iteratedFDeriv_one]; exact hL x
  exact ⟨L, (norm_nonneg _).trans (h 0), h⟩

/-- `Ψ` is a global flow. -/
theorem flowM_isGlobalFlow {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) :
    IsGlobalFlow (fieldM C.m W) (flowM C.m W) := by
  obtain ⟨Bn, h1, h2, -⟩ := exists_bounds C hW
  exact Dyn.isGlobalFlow_flowM h1 h2

/-- `∇m(p) = 2p` in the ball where `m = |p|²`. -/
theorem gradient_cut {B : ℝ} (C : Cut d B) {p : Pos d} (hp : ‖p‖ < C.K) :
    gradient C.m p = (2 : ℝ) • p := by
  have h1 : C.m =ᶠ[𝓝 p] fun p => ‖p‖ ^ 2 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with y hy
    exact C.m_eq y (le_of_lt hy)
  refine (HasGradientAt.congr_of_eventuallyEq ?_ h1).gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasStrictFDerivAt_norm_sq p).hasFDerivAt.congr_fderiv ?_
  ext y
  simp

/-- The energy is constant along the orbits of `Ψ`. -/
theorem flowM_energy {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (z : Phase d) (t : ℝ) :
    C.m (flowM C.m W t z).2 - W (flowM C.m W t z).1 = C.m z.2 - W z.1 := by
  have hΨ := flowM_isGlobalFlow C hW
  have hm : Differentiable ℝ C.m := C.m_smooth.differentiable (by simp)
  have hW' : Differentiable ℝ W := hW.W_smooth.differentiable (by simp)
  have h (s : ℝ) : HasDerivAt
      (fun s => C.m (flowM C.m W s z).2 - W (flowM C.m W s z).1) 0 s := by
    have h1 := (hm (flowM C.m W s z).2).hasGradientAt.hasFDerivAt.comp_hasDerivAt s
      (hΨ.hasDerivAt s z).snd
    have h2 := (hW' (flowM C.m W s z).1).hasGradientAt.hasFDerivAt.comp_hasDerivAt s
      (hΨ.hasDerivAt s z).fst
    refine (h1.sub h2).congr_deriv ?_
    simp only [fieldM, InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm, sub_self]
  have := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simpa only [hΨ.zero] using this

/-- Near the shell the orbit stays in the ball where `m = |p|²`, and the momentum is bounded from
below. -/
theorem flowM_near_shell {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {z : Phase d}
    (hz : |C.m z.2 - W z.1| ≤ min (v₀ / 2) 1) (t : ℝ) :
    ‖(flowM C.m W t z).2‖ < C.K ∧ v₀ / 2 ≤ ‖(flowM C.m W t z).2‖ ^ 2 := by
  have h1 := flowM_energy C hW z t
  have h2 := abs_le.1 (hz.trans (min_le_left _ _))
  have h3 := abs_le.1 (hz.trans (min_le_right _ _))
  have hu := hW.upper (flowM C.m W t z).1
  have hl := hW.lower (flowM C.m W t z).1
  have hg := C.gap
  have h4 : ‖(flowM C.m W t z).2‖ < C.K := by
    by_contra hcon
    have := C.m_ge _ (not_lt.1 hcon)
    linarith
  refine ⟨h4, ?_⟩
  rw [C.m_eq _ h4.le] at h1
  linarith

/-- TIMES.  The positions separate with positive speed near the shell. -/
theorem speed {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) :
    ∃ c τ₀ : ℝ, 0 < c ∧ 0 < τ₀ ∧ ∀ z : Phase d, |C.m z.2 - W z.1| ≤ min (v₀ / 2) 1 →
      ∀ s t : ℝ, |s - t| ≤ τ₀ → c * |s - t| ≤ ‖(flowM C.m W s z).1 - (flowM C.m W t z).1‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_gradient_le hW
  have hΨ := flowM_isGlobalFlow C hW
  have hv := hW.v₀_pos
  have hc : 0 < √(v₀ / 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨√(v₀ / 2), √(v₀ / 2) / (2 * (L + 1)), hc, by positivity, fun z hz s t hst => ?_⟩
  set c := √(v₀ / 2)
  set q : ℝ → Pos d := fun s => (flowM C.m W s z).1 with hq
  set p : ℝ → Pos d := fun s => (flowM C.m W s z).2 with hp
  have hq' (s : ℝ) : HasDerivAt q ((2 : ℝ) • p s) s := by
    have := (hΨ.hasDerivAt s z).fst
    simp only [fieldM] at this
    rwa [gradient_cut C (flowM_near_shell C hW hz s).1] at this
  have hp' (s : ℝ) : HasDerivAt p (gradient W (q s)) s := (hΨ.hasDerivAt s z).snd
  have h1 (u : ℝ) : ‖p u - p t‖ ≤ L * |u - t| :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hp' s).hasDerivWithinAt) (fun s _ => hL _) (mem_univ t) (mem_univ u)
  have h2 (u : ℝ) : HasDerivAt (fun u => q u - (2 * (u - t)) • p t) ((2 : ℝ) • (p u - p t)) u := by
    have h3 : HasDerivAt (fun u : ℝ => 2 * (u - t)) 2 u := by
      simpa using ((hasDerivAt_id u).sub_const t).const_mul 2
    refine ((hq' u).sub (h3.smul_const (p t))).congr_deriv ?_
    rw [smul_sub]
  have h3 : ‖(q s - (2 * (s - t)) • p t) - (q t - (2 * (t - t)) • p t)‖ ≤
      (2 * (L * |s - t|)) * |s - t| := by
    refine (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (h2 u).hasDerivWithinAt) (fun u hu => ?_) left_mem_uIcc right_mem_uIcc
    rw [norm_smul, Real.norm_two]
    have : |u - t| ≤ |s - t| := abs_sub_left_of_mem_uIcc hu
    exact mul_le_mul_of_nonneg_left ((h1 u).trans (by gcongr)) zero_le_two
  have h4 : c ≤ ‖p t‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, (flowM_near_shell C hW hz t).2⟩
  have h5 : ‖(2 * (s - t)) • p t‖ = 2 * |s - t| * ‖p t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
  have h6 : 2 * (L * |s - t|) ≤ c := by
    rw [le_div_iff₀ (by positivity)] at hst
    nlinarith [abs_nonneg (s - t)]
  have h7 : ‖(2 * (s - t)) • p t‖ ≤ ‖q s - q t‖ + 2 * (L * |s - t|) * |s - t| := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le (q s - q t)
      ((q s - (2 * (s - t)) • p t) - (q t - (2 * (t - t)) • p t))).trans (by gcongr))
    congr 1
    rw [sub_self, mul_zero, zero_smul]; abel
  rw [h5] at h7
  nlinarith [abs_nonneg (s - t), mul_le_mul_of_nonneg_left h4 (abs_nonneg (s - t)),
    mul_le_mul_of_nonneg_right h6 (abs_nonneg (s - t))]

/-! ### The integral over the time -/

/-- `(1+|u|)⁻²` is integrable. -/
theorem integrable_inv_sq : Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine this.congr (.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity)]; norm_cast

/-- One interval: if `q` moves with speed at least `c` on `[a,b]`, then the time that `q` spends at
the distance `δ` from `x` is `O(δ/c)`. -/
theorem time_integral_piece {q : ℝ → Pos d} (hq : Continuous q) {a b c δ : ℝ} (hab : a ≤ b)
    (hc : 0 < c) (hδ : 0 < δ) (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, c * |s - t| ≤ ‖q s - q t‖)
    (x : Pos d) : ∫ t in a..b, ((1 + ‖x - q t‖ / δ) ^ 2)⁻¹ ≤
      2 * δ / c * ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (f := fun t => ‖x - q t‖) (by fun_prop)
  have hk : 0 < c / (2 * δ) := by positivity
  have hint : Integrable fun t : ℝ => ((1 + |c / (2 * δ) * (t - t₀)|) ^ 2)⁻¹ :=
    (integrable_inv_sq.comp_mul_left' hk.ne').comp_sub_right t₀
  have e : ∫ t : ℝ, ((1 + |c / (2 * δ) * (t - t₀)|) ^ 2)⁻¹ =
      2 * δ / c * ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ := by
    rw [integral_sub_right_eq_self (fun t : ℝ => ((1 + |c / (2 * δ) * t|) ^ 2)⁻¹) t₀,
      Measure.integral_comp_mul_left (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) (c / (2 * δ)),
      abs_of_pos (inv_pos.2 hk), inv_div, smul_eq_mul]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← e]
  refine le_trans (setIntegral_mono_on ?_ hint.integrableOn measurableSet_Icc fun t ht => ?_)
    (setIntegral_le_integral hint (.of_forall fun t => by positivity))
  · refine Continuous.integrableOn_Icc ?_
    have : ∀ t, (1 + ‖x - q t‖ / δ) ^ 2 ≠ 0 := fun t => by positivity
    fun_prop (disch := assumption)
  · have h1 : ‖x - q t₀‖ ≤ ‖x - q t‖ := hmin ht
    have h2 : ‖q t - q t₀‖ ≤ ‖x - q t₀‖ + ‖x - q t‖ := by
      have := norm_sub_le (x - q t₀) (x - q t)
      rwa [sub_sub_sub_cancel_left] at this
    have h3 : |c / (2 * δ) * (t - t₀)| ≤ ‖x - q t‖ / δ := by
      rw [abs_mul, abs_of_pos hk, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hδ]
      nlinarith [h t ht t₀ ht₀]
    gcongr

/-- TIMES. -/
theorem time_integral {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (M : ℝ) :
    ∃ A, ∀ h, 0 < h → h ≤ 1 → ∀ (x : Pos d) (z : Phase d),
      ∫ t in Icc (-M) M, ((1 + ‖x - (flowM C.m W t z).1‖ / √h) ^ 2)⁻¹ ≤
        A * √h * (1 + |C.m z.2 - W z.1| / √h) := by
  obtain ⟨c, τ₀, hc, hτ, hsp⟩ := speed C hW
  have hΨ := flowM_isGlobalFlow C hW
  have he : 0 < min (v₀ / 2) 1 := lt_min (half_pos hW.v₀_pos) one_pos
  set e₀ := min (v₀ / 2) 1
  set J : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun u => by positivity
  set N : ℕ := ⌈2 * M / τ₀⌉₊
  have hA1 : 0 ≤ N * (2 / c * J) := by positivity
  have hA2 : 0 ≤ max (2 * M) 0 / e₀ := by positivity
  refine ⟨N * (2 / c * J) + max (2 * M) 0 / e₀, fun h hh _ x z => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hE := abs_nonneg (C.m z.2 - W z.1)
  set E := |C.m z.2 - W z.1| with hEdef
  have hR : (N * (2 / c * J) + max (2 * M) 0 / e₀) * √h * (1 + E / √h) =
      (N * (2 / c * J) + max (2 * M) 0 / e₀) * (√h + E) := by field_simp
  rw [hR]
  have hq : Continuous fun t => (flowM C.m W t z).1 :=
    continuous_fst.comp (hΨ.cont.comp (by fun_prop : Continuous fun t : ℝ => (t, z)))
  have hcont : Continuous fun t => ((1 + ‖x - (flowM C.m W t z).1‖ / √h) ^ 2)⁻¹ := by
    have : ∀ t, (1 + ‖x - (flowM C.m W t z).1‖ / √h) ^ 2 ≠ 0 := fun t => by positivity
    fun_prop (disch := assumption)
  rcases lt_or_ge M 0 with hM | hM
  · rw [Icc_eq_empty (by linarith), setIntegral_empty]; positivity
  rcases le_or_gt E e₀ with hEe | hEe
  · -- near the shell
    have h1 : 2 * M ≤ N * τ₀ := by
      have := Nat.le_ceil (2 * M / τ₀)
      rwa [div_le_iff₀ hτ] at this
    let a : ℕ → ℝ := fun k => -M + k * τ₀
    have ha (k : ℕ) : a (k + 1) = a k + τ₀ := by simp only [a]; push_cast; ring
    calc ∫ t in Icc (-M) M, ((1 + ‖x - (flowM C.m W t z).1‖ / √h) ^ 2)⁻¹
        ≤ ∫ t in Icc (a 0) (a N), ((1 + ‖x - (flowM C.m W t z).1‖ / √h) ^ 2)⁻¹ := by
          refine setIntegral_mono_set hcont.integrableOn_Icc
            (.of_forall fun t => by positivity) (.of_forall
              (Icc_subset_Icc (by simp [a]) (by simp only [a]; linarith)))
      _ = ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1),
            ((1 + ‖x - (flowM C.m W t z).1‖ / √h) ^ 2)⁻¹ := by
          rw [intervalIntegral.sum_integral_adjacent_intervals
            (fun k _ => hcont.intervalIntegrable _ _), integral_Icc_eq_integral_Ioc,
            intervalIntegral.integral_of_le]
          simp only [a, Nat.cast_zero, zero_mul, add_zero]
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hτ.le]
      _ ≤ ∑ _k ∈ Finset.range N, 2 * √h / c * J := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine time_integral_piece hq (by rw [ha]; linarith) hc hs (fun s hs t ht => ?_) x
          refine hsp z hEe s t (abs_le.2 ?_)
          rw [ha] at hs ht
          constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      _ = N * (2 / c * J) * √h := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (N * (2 / c * J) + max (2 * M) 0 / e₀) * (√h + E) := by
          gcongr <;> linarith
  · -- away from the shell
    calc ∫ t in Icc (-M) M, ((1 + ‖x - (flowM C.m W t z).1‖ / √h) ^ 2)⁻¹
        ≤ ∫ _t in Icc (-M) M, (1 : ℝ) := by
          refine setIntegral_mono hcont.integrableOn_Icc (by simp) fun t => ?_
          refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
          have : 0 ≤ ‖x - (flowM C.m W t z).1‖ / √h := by positivity
          linarith
      _ = 2 * M := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; simp; ring
      _ ≤ max (2 * M) 0 / e₀ * e₀ := by
          rw [div_mul_cancel₀ _ he.ne']; exact le_max_left _ _
      _ ≤ (N * (2 / c * J) + max (2 * M) 0 / e₀) * (√h + E) := by
          gcongr <;> linarith

end Ret

end NextOrder
