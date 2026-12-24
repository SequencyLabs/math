module

public import NextOrder.OneTheorem.Results.Section8

/-!
# Section 11: part (b) from the lemmas

`mainUpperBound_of_nodes`: Lemmas 1, 2, 3, 5, 6, 10, 15 and 17 imply `MainUpperBound`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- A bump function `χ₀`. -/
theorem exists_bump (d : ℕ) : ∃ χ₀ : Pos d → ℝ, ContDiff ℝ ∞ χ₀ ∧ tsupport χ₀ ⊆ Metric.ball 0 1 ∧
    (∀ x, 0 ≤ χ₀ x) ∧ ∫ x, χ₀ x = 1 := by
  let b : ContDiffBump (0 : Pos d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, ?_, fun x => b.nonneg_normed x, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (by norm_num [b])

/-- `C h^{2+c} ≤ ε h²` for small `h`. -/
theorem small_pow {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ (2 + c) ≤ ε * h ^ 2 := by
  have h1 : Tendsto (fun h : ℝ => h ^ c) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 c (.inr hc.le)).tendsto
    rw [Real.zero_rpow hc.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with h h2 (h3 : 0 < h)
  rw [Real.rpow_add h3, Real.rpow_two, mul_comm]
  gcongr

/-- `N10out` follows from `N10`: `V = 0` outside `B_R`. -/
theorem n10out_of (H : N10) : N10out := by
  classical
  intro d hd ρ hρ ε r₀ hε hr
  obtain ⟨δ₀, h0, H⟩ := H d hd ρ hρ ε r₀ hε hr
  refine ⟨δ₀, h0, fun δ hδ hle A => ?_⟩
  obtain ⟨A', H⟩ := H δ hδ hle A
  refine ⟨A', fun R m ψ A₁ hψ => ?_⟩
  filter_upwards [H R m ψ A₁ hψ] with h H ℓ f j F T c V' e φ S G x hx hxR
  have h1 := (H ℓ f j F T c V' e φ (fun i => if i ∈ S then 1 else 0)
    ⟨⟨G.smooth, G.per, G.eq, G.eig, fun i => by by_cases h : i ∈ S <;> simp [h], fun i hi => by
      simp [G.neg i hi], fun i hi => by
      have : i ∉ S := fun h => by linarith [G.nonpos i h]
      simp [this]⟩, G.bd⟩ x hx).1
  have h2 : V' x = 0 := by
    rw [G.eq x hx]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h4 : ψ i x = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := hψ.2 i h
      rw [mem_ball_zero_iff] at this; linarith
    rw [h4, mul_zero]
  have h3 : rT h f φ (fun i => if i ∈ S then 1 else 0) x = rP h f φ S x := by
    rw [rT, rP, tsum_eq_sum (s := S) fun i hi => by simp [hi]]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  rwa [h2, mul_zero, sub_zero, h3] at h1

/-- **Section 11.**  The nodes imply part (b). -/
theorem partB_of_nodes (H5 : N5_6) (H7 : N7) (H8 : N8) (H10 : N10out) (H16 : N16) (H19 : N19)
    (H21 : N21) : MainUpperBound := by
  intro d hd ρ hρ ε hε
  obtain ⟨χ₀, x1, x2, x3, x4⟩ := exists_bump d
  obtain ⟨e₁, r₀, he, hr, H5⟩ := H5 d hd ρ hρ
  obtain ⟨δ7, p7, H7⟩ := H7 d hd ρ hρ e₁ r₀ he hr
  obtain ⟨δ8, p8, H8⟩ := H8 d hd ρ hρ e₁ r₀ he hr
  obtain ⟨δ10, p10, H10⟩ := H10 d hd ρ hρ e₁ r₀ he hr
  obtain ⟨δ16, p16, H16⟩ := H16 d hd ρ hρ e₁ r₀ he hr
  obtain ⟨δ19, p19, H19⟩ := H19 d hd ρ hρ e₁ r₀ he hr
  obtain ⟨δ21, p21, H21⟩ := H21 d hd ρ hρ e₁ r₀ he hr
  obtain ⟨δ, hδ, l1, l7, l8, l10, l16, l19, l21⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ δ ≤ δ7 ∧ δ ≤ δ8 ∧
      δ ≤ δ10 ∧ δ ≤ δ16 ∧ δ ≤ δ19 ∧ δ ≤ δ21 := by
    refine ⟨min (1 / 8) (min δ7 (min δ8 (min δ10 (min δ16 (min δ19 δ21))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  -- the constants that do not depend on `R`
  obtain ⟨A, H5⟩ := H5 δ hδ l1
  obtain ⟨A21, c21, hc21, H21⟩ := H21 δ hδ l21 A
  obtain ⟨c7, hc7, H7⟩ := H7 δ hδ l7 A A21
  obtain ⟨c8, hc8, H8⟩ := H8 δ hδ l8 A
  obtain ⟨A10, H10⟩ := H10 δ hδ l10 A
  obtain ⟨a, ha, H16⟩ := H16 δ hδ l16 A χ₀ x1 x2 x3 x4
  obtain ⟨A2, b, hb, H19⟩ := H19 δ hδ l19 A A10 χ₀ x1 x2
  -- the size of `x(R,η)`
  obtain ⟨y, hy, hy1, hy2⟩ : ∃ y : ℝ, 0 < y ∧ 2 * y ≤ 1 ∧ |A21| * (4 * y) ≤ ε / 4 := by
    refine ⟨min (1 / 2) (ε / (16 * (|A21| + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 2 : ℝ) (ε / (16 * (|A21| + 1)))]
    · have h1 := min_le_right (1 / 2 : ℝ) (ε / (16 * (|A21| + 1)))
      have h2 : 0 ≤ |A21| := abs_nonneg _
      calc |A21| * (4 * min (1 / 2) (ε / (16 * (|A21| + 1))))
          ≤ |A21| * (4 * (ε / (16 * (|A21| + 1)))) := by gcongr
        _ = (|A21| / (|A21| + 1)) * (ε / 4) := by field_simp; ring
        _ ≤ 1 * (ε / 4) := by
            gcongr
            exact (div_le_one (by positivity)).2 (by linarith)
        _ = ε / 4 := one_mul _
  -- first `R`
  have hR : Tendsto (fun R => |A2| * |a R| + |b R|) atTop (𝓝 0) := by
    simpa using (ha.abs.const_mul |A2|).add hb.abs
  obtain ⟨R, h16, h19, hR1⟩ :=
    (H16.and (H19.and (hR.eventually (gt_mem_nhds hy)))).exists
  obtain ⟨A3, h19⟩ := h19
  -- then `η`
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ |A3| * η ≤ y := by
    refine ⟨y / (|A3| + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A3]
  obtain ⟨m, ψ, A1, hψ, h16⟩ := h16 η hη
  -- then `h`
  have hle := detNhdsZero_le .whole ρ
  filter_upwards [h16, H5.filter_mono hle, (H7).filter_mono hle,
    (H8 R m ψ A1 hψ).filter_mono hle, (H10 R m ψ A1 hψ).filter_mono hle, h19.filter_mono hle,
    (H21 R m ψ A1 hψ).filter_mono hle, (small_pow hc7 (by positivity : 0 < ε / 4)).filter_mono hle,
    (small_pow hc8 (by positivity : 0 < ε / 4)).filter_mono hle,
    (small_pow hc21 (by positivity : 0 < ε / 4)).filter_mono hle,
    hle self_mem_nhdsWithin]
    with h k16 k5 k7 k8 k10 k19 k21 s7 s8 s21 (hh : 0 < h)
  obtain ⟨ℓ, f, j, F, T⟩ := k5
  obtain ⟨c', μ, V', e, φ, S, G, hμ, hcard, hη2⟩ := k16 ℓ f j F T
  have hr1 : ContDiff ℝ ∞ (rP h f φ S) :=
    (contDiff_const.mul (ContDiff.sum fun i _ => (G.eig.smooth i).norm_sq ℝ)).sub T.f_smooth
  have hN := k19 ℓ f j F T _ μ η hr1 hη.le (k10 ℓ f j F T c' V' e φ S G) hη2
  -- the size of `NN(r)`
  have hsize : A2 * |μ| + b R + A3 * η ≤ 2 * y := by
    have h1 : A2 * |μ| ≤ |A2| * |a R| :=
      mul_le_mul (le_abs_self _) (hμ.trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
    have h2 := le_abs_self (b R)
    have h3 : A3 * η ≤ |A3| * η := by gcongr; exact le_abs_self _
    linarith
  have hsize' : -(2 * y) ≤ A2 * |μ| + b R + A3 * η := by
    have h1 : -(|A2| * |a R|) ≤ A2 * |μ| := by
      have h0 : |μ| ≤ |a R| := hμ.trans (le_abs_self _)
      nlinarith [neg_abs_le A2, abs_nonneg A2, abs_nonneg μ,
        mul_nonneg (abs_nonneg A2) (sub_nonneg.2 h0),
        mul_nonneg (sub_nonneg.2 (neg_abs_le A2)) (abs_nonneg μ)]
    have h2 := neg_abs_le (b R)
    have h3 : -(|A3| * η) ≤ A3 * η := by nlinarith [neg_abs_le A3]
    linarith
  have hN2 : NN2 r₀ δ ℓ f j (rP h f φ S) ≤ ENNReal.ofReal ((h * (2 * y)) ^ 2) := by
    refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, mul_pow]
    gcongr ?_ * ?_
    exact sq_le_sq' hsize' hsize
  obtain ⟨v, hv, hE⟩ := k21 ℓ f j F T c' V' e φ S G hcard (h * (2 * y)) (by positivity)
    (by nlinarith) hN2
  have h7 := k7 ℓ f j F T S.card v hv
  have h8 := k8 ℓ f j F T c' V' e φ S G
  have h9 : A21 * ((h * (2 * y)) ^ 2 + h * (h * (2 * y))) ≤ ε / 4 * h ^ 2 := by
    calc A21 * ((h * (2 * y)) ^ 2 + h * (h * (2 * y)))
        ≤ |A21| * ((h * (2 * y)) ^ 2 + h * (h * (2 * y))) := by gcongr; exact le_abs_self _
      _ = |A21| * ((2 * y) * (2 * y) + 2 * y) * h ^ 2 := by ring
      _ ≤ |A21| * (1 * (2 * y) + 2 * y) * h ^ 2 := by gcongr
      _ = |A21| * (4 * y) * h ^ 2 := by ring
      _ ≤ _ := by gcongr
  linarith

/-- **Part (b) from Lemmas 1, 2, 3, 5, 6, 10, 15 and 17.** -/
theorem mainUpperBound_of_nodes (H1 : N5_6) (H2 : N7) (H3 : N8) (H5 : N10) (H5w : N10w)
    (H5g : N10g) (H6 : N13) (H10 : N14) (H15 : N19) (H17 : N21) : MainUpperBound :=
  partB_of_nodes H1 H2 H3 (n10out_of H5) (n16_of_nodes H5 H5w H5g H6 H10) H15 H17

end NextOrder.OneTheorem.Upper
