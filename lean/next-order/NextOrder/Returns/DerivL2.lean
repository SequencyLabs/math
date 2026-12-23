module

public import NextOrder.Defs

/-!
# Derivatives in `L²` of explicit functions (node L2D of RETURNS)

* `Ret.tendsto_eLpNorm_two_of_dominated`: dominated convergence for the norm of `L²`.
* `Ret.hasDerivAt_toLp`: a family of functions `F_s(x)` that is differentiable in `s` near `s₀` for
  every `x`, with `|∂_s F_s(x)| ≤ B(x)` and `B ∈ L²`, is differentiable in `L²` at `s₀`.
  `Ret.hasDerivAt_schwartz_toLp` is the same for families of Schwartz functions.
* `Ret.memLp_weight`, `Ret.family_decay`, `Ret.exists_norm_toLp_le`: norms in `L²` from pointwise
  bounds, uniformly on bounded families of Schwartz functions.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open Kinetic (Pos)
open scoped ENNReal NNReal SchwartzMap

namespace NextOrder

variable {d : ℕ}

namespace Ret

/-! ## 1. Derivatives in `L²` -/

/-- Dominated convergence for the norm of `L²`, with the limit `0`. -/
theorem tendsto_eLpNorm_two_of_dominated {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → ℂ} {B : α → ℝ} (hB : MemLp B 2 μ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hb : ∀ᶠ i in l, ∀ x, ‖f i x‖ ≤ B x)
    (hl : ∀ x, Tendsto (fun i => f i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0) := by
  have e : ∀ i, eLpNorm (f i) 2 μ = (∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun i => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hf i)]
    simp
  have hB' : ∫⁻ x, ‖B x‖ₑ ^ (2 : ℝ) ∂μ ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hB.eLpNorm_lt_top
    simpa using this.ne
  have h1 : Tendsto (fun i => ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) ∂μ) l (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖B x‖ₑ ^ (2 : ℝ))
      (.of_forall fun i => (hf i).eNorm.pow_const _) (hb.mono fun i hi => .of_forall fun x => ?_)
      hB' (.of_forall fun x => ?_)
    · gcongr
      exact eNorm_le_iff_norm_le.2 ((hi x).trans (le_abs_self _))
    · have := ((hl x).eNorm).ennrpow_const 2
      simpa using this
  simp_rw [e]
  have h2 := h1.ennrpow_const (1 / 2)
  simpa using h2

/-- L2D.  A family of functions that is differentiable for every point, with a common `L²` bound of
the derivatives, is differentiable in `L²`. -/
theorem hasDerivAt_toLp {F F' : ℝ → Pos d → ℂ} {B : Pos d → ℝ} {s₀ ε : ℝ} (hε : 0 < ε)
    (hB : MemLp B 2 volume) (hF : ∀ s, MemLp (F s) 2 volume) (hF' : MemLp (F' s₀) 2 volume)
    (hd : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ x, HasDerivAt (fun s => F s x) (F' s x) s)
    (hb : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ x, ‖F' s x‖ ≤ B x) :
    HasDerivAt (fun s => (hF s).toLp) hF'.toLp s₀ := by
  have hs₀ : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have hsl : ∀ s, MemLp (slope F s₀ s) 2 volume := fun s => by
    simp only [slope, vsub_eq_sub]
    exact ((hF s).sub (hF s₀)).const_smul _
  have e : slope (fun s => (hF s).toLp) s₀ = fun s => (hsl s).toLp (slope F s₀ s) := by
    funext s
    simp only [slope, vsub_eq_sub]
    rfl
  rw [hasDerivAt_iff_tendsto_slope, e, Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hsl _ hF']
  refine tendsto_eLpNorm_two_of_dominated (hB.const_mul 2)
    (fun s => ((hsl s).sub hF').aestronglyMeasurable) ?_ fun x => ?_
  · have h1 : ∀ᶠ s in 𝓝[≠] s₀, s ∈ Ioo (s₀ - ε) (s₀ + ε) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hs₀.1 hs₀.2)
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hne x
    have h2 : ‖F s x - F s₀ x‖ ≤ B x * ‖s - s₀‖ :=
      (convex_Ioo _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => F s x)
        (fun t ht => (hd t ht x).hasDerivWithinAt) (fun t ht => hb t ht x) hs₀ hs
    have h3 : 0 < ‖s - s₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    calc ‖(slope F s₀ s - F' s₀) x‖ ≤ ‖slope F s₀ s x‖ + ‖F' s₀ x‖ := norm_sub_le _ _
      _ ≤ B x + B x := by
          refine add_le_add ?_ (hb s₀ hs₀ x)
          simp only [slope, vsub_eq_sub, Pi.smul_apply, Pi.sub_apply, norm_smul, norm_inv]
          rw [inv_mul_le_iff₀ h3, mul_comm]
          exact h2
      _ = 2 * B x := by ring
  · have h1 := hasDerivAt_iff_tendsto_slope.1 (hd s₀ hs₀ x)
    have h2 := h1.sub_const (F' s₀ x)
    rw [sub_self] at h2
    refine h2.congr fun s => ?_
    simp only [slope, vsub_eq_sub, Pi.smul_apply, Pi.sub_apply]

/-- L2D for families of Schwartz functions. -/
theorem hasDerivAt_schwartz_toLp {G G' : ℝ → 𝓢(Pos d, ℂ)} {B : Pos d → ℝ} {s₀ ε : ℝ} (hε : 0 < ε)
    (hB : MemLp B 2 volume)
    (hd : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ x, HasDerivAt (fun s => G s x) (G' s x) s)
    (hb : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ x, ‖G' s x‖ ≤ B x) :
    HasDerivAt (fun s => (G s).toLp 2 (volume : Measure (Pos d))) ((G' s₀).toLp 2 volume) s₀ := by
  have h := hasDerivAt_toLp (F := fun s => G s) (F' := fun s => G' s) hε hB
    (fun s => (G s).memLp 2 two_ne_zero volume) ((G' s₀).memLp 2 two_ne_zero volume) hd hb
  simpa only [SchwartzMap.toLp_of_ne_zero _ two_ne_zero] using h

/-! ## 2. Norms of bounded families -/

/-- The weight `(1+|x|)^{-(d+1)}` is in `L²`. -/
theorem memLp_weight (d : ℕ) :
    MemLp (fun x : Pos d => ((1 + ‖x‖) ^ (d + 1))⁻¹) 2 (volume : Measure (Pos d)) := by
  have hc : Continuous fun x : Pos d => ((1 + ‖x‖) ^ (d + 1))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => by positivity
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  have h := integrable_one_add_norm (E := Pos d) (μ := volume) (r := 2 * (d + 1))
    (by rw [finrank_euclideanSpace_fin]; linarith)
  refine h.congr (.of_forall fun x => ?_)
  have h1 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  change (1 + ‖x‖) ^ (-(2 * (d + 1) : ℝ)) = (((1 + ‖x‖) ^ (d + 1))⁻¹) ^ 2
  rw [Real.rpow_neg h1, inv_pow, ← pow_mul, ← Real.rpow_natCast]
  congr 2; push_cast; ring

/-- Decay of the derivatives in a bounded family, in terms of `1+|y|`. -/
theorem family_decay (β : ℕ → ℕ → ℝ) (k n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ v : 𝓢(Pos d, ℂ),
    (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) → ∀ y,
      ‖iteratedFDeriv ℝ n v y‖ ≤ C * ((1 + ‖y‖) ^ k)⁻¹ := by
  refine ⟨2 ^ (k - 1) * (|β 0 n| + |β k n|), by positivity, fun v hv y => ?_⟩
  have hy := norm_nonneg y
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  have h0 := (hv 0 n y).trans (le_abs_self _)
  have h1 := (hv k n y).trans (le_abs_self _)
  rw [pow_zero, one_mul] at h0
  calc (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n v y‖
      ≤ (2 ^ (k - 1) * (1 ^ k + ‖y‖ ^ k)) * ‖iteratedFDeriv ℝ n v y‖ := by
        gcongr; exact add_pow_le zero_le_one hy k
    _ = 2 ^ (k - 1) * (‖iteratedFDeriv ℝ n v y‖ + ‖y‖ ^ k * ‖iteratedFDeriv ℝ n v y‖) := by
        rw [one_pow]; ring
    _ ≤ _ := by gcongr

/-- A function with the bound `c(1+|x|)^{-(d+1)}` has a norm `≤ cC`. -/
theorem norm_toLp_le_of_weight (u : 𝓢(Pos d, ℂ)) {c : ℝ}
    (h : ∀ x, ‖u x‖ ≤ c * ((1 + ‖x‖) ^ (d + 1))⁻¹) :
    ‖u.toLp 2 (volume : Measure (Pos d))‖ ≤ c * ‖(memLp_weight d).toLp‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [u.coeFn_toLp two_ne_zero volume, (memLp_weight d).coeFn_toLp] with x h1 h2
  rw [h1, h2, Real.norm_of_nonneg (by positivity)]
  exact h x

/-- `‖u‖ ≤ cC` if `|u(y)| ≤ c(1+|y|)^k |v(y)|` for a function `v` of a bounded family. -/
theorem exists_norm_toLp_le (β : ℕ → ℕ → ℝ) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ v : 𝓢(Pos d, ℂ),
    (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) → ∀ (u : 𝓢(Pos d, ℂ)) (c : ℝ), 0 ≤ c →
      (∀ y, ‖u y‖ ≤ c * ((1 + ‖y‖) ^ k * ‖v y‖)) →
        ‖u.toLp 2 (volume : Measure (Pos d))‖ ≤ c * C := by
  obtain ⟨C, hC, h⟩ := family_decay (d := d) β (k + (d + 1)) 0
  refine ⟨C * ‖(memLp_weight d).toLp‖, by positivity, fun v hv u c hc hu => ?_⟩
  rw [← mul_assoc]
  refine norm_toLp_le_of_weight u fun y => (hu y).trans ?_
  have h1 := h v hv y
  rw [norm_iteratedFDeriv_zero] at h1
  have hy := norm_nonneg y
  calc c * ((1 + ‖y‖) ^ k * ‖v y‖) ≤ c * ((1 + ‖y‖) ^ k * (C * ((1 + ‖y‖) ^ (k + (d + 1)))⁻¹)) := by
        gcongr
    _ = _ := by rw [pow_add]; field_simp

/-- The Laplacian is bounded by the second derivative. -/
theorem norm_laplacian_le (v : 𝓢(Pos d, ℂ)) (y : Pos d) :
    ‖(Δ v : 𝓢(Pos d, ℂ)) y‖ ≤ d * ‖iteratedFDeriv ℝ 2 v y‖ := by
  rw [SchwartzMap.laplacian_apply, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  calc _ ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 v y‖ := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        simp
    _ = _ := by simp

end Ret

end NextOrder
