module

public import NextOrder.Defs
public import NextOrder.Dynamics.Sigma

/-!
# Distribution of the angular momentum on the energy surface (node X24)

For a radial potential `W` with profile `|x|² W(x) = Lm² - ζ²`, `log |x| = U(ζ)`, `u = U'`, the
image of `σ` under the angular momentum `L(x,p) = (|x|²|p|² - (x·p)²)^{1/2}` has the density
`|S^{d-1}||S^{d-2}| L^{d-2} τ_r(L)` on `(0,Lm)` (`lintegral_angMom`).  Consequence: `ae_angMom`.

## Proof

1. `lintegral_sphere_axis`: `∫_{S^n} G((1-(e·ζ)²)^{1/2}) dζ = |S^{n-1}| ∫_{-π/2}^{π/2} G(cos θ)
   cos^{n-1}θ dθ`.  The integral of `1_{|v|<1} G(|b|/|v|)`, `v = a e + b`, is computed in polar
   coordinates of `ℝ^{n+1}`, and in polar coordinates of the half plane of the points `(|b|,a)`.
2. With `x = r e`, `w = r² W(x)`, we have `L(x, √W ζ) = √w (1-(e·ζ)²)^{1/2}`, and
   `r^{d-1} · ½ W^{d/2-1} = ½ r √w^{d-2}`.  The substitution `r = e^{U(ζ)}` gives `w = Lm² - ζ²` and
   `½ r dr = ½ e^{2U} u dζ`.
3. The substitutions `L = √w cos θ` and `ζ = R(L) sin a` lead to the same integral over the half
   disc `ζ² + L² < Lm²`, `L > 0`, with the kernel `(Lm² - ζ² - L²)^{-1/2}` (`lintegral_halfDisc`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder.Ex

namespace AngDist

/-! ## Integrals over the sphere -/

/-- Orthogonal coordinates `v = a e + b`, `b ⊥ e`, for a unit vector `e`. -/
theorem exists_split {n : ℕ} {e : Pos (n + 1)} (he : ‖e‖ = 1) :
    ∃ T : ℝ × Pos n → Pos (n + 1), MeasurePreserving T ∧
      ∀ y, ⟪e, T y⟫_ℝ = y.1 ∧ ‖T y‖ ^ 2 = y.1 ^ 2 + ‖y.2‖ ^ 2 := by
  have : Fact (Module.finrank ℝ (Pos (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  let φ : Pos n ≃ₗᵢ[ℝ] (Submodule.span ℝ {e})ᗮ :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n he0).repr.symm
  have h1 (b : Pos n) : ⟪e, (φ b : Pos (n + 1))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (φ b).2
  have h2 (b : Pos n) : ‖(φ b : Pos (n + 1))‖ = ‖b‖ := by
    exact φ.norm_map b
  have h3 (a : ℝ) (b : Pos n) : ‖a • e + (φ b : Pos (n + 1))‖ ^ 2 = a ^ 2 + ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, h1, h2, norm_smul, he]
    simp
  let L : WithLp 2 (ℝ × Pos n) →ₗᵢ[ℝ] Pos (n + 1) :=
    { toFun := fun y => y.fst • e + (φ y.snd : Pos (n + 1))
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c y => by simp [smul_smul]
      norm_map' := fun y => by
        have h : ‖y‖ ^ 2 = y.fst ^ 2 + ‖y.snd‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h]
        exact h3 _ _ }
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × Pos n)) = Module.finrank ℝ (Pos (n + 1)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Pos n)).finrank_eq, Module.finrank_prod]
    simp [add_comm]
  let E := L.toLinearIsometryEquiv hdim
  refine ⟨fun y => y.1 • e + (φ y.2 : Pos (n + 1)), ?_, fun y => ⟨?_, h3 _ _⟩⟩
  · exact E.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Pos n))
  · rw [inner_add_right, inner_smul_right, h1, real_inner_self_eq_norm_sq, he]; simp

/-- Integration of a function of `‖b‖`. -/
theorem lintegral_norm {n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ b : Pos n, φ ‖b‖ = sphMeas n univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * φ r := by
  rw [Dyn.lintegral_polar hn (f := fun b => φ ‖b‖) (hφ.comp measurable_norm), mul_comm,
    ← lintegral_const]
  refine lintegral_congr fun ζ => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (mem_Ioi.1 hr).le]

/-- `0 < ∫_0^1 r^n dr < ∞`.  The value is not needed: it cancels. -/
theorem lintegral_radial_aux {n : ℕ} :
    ∃ A : ℝ≥0∞, A ≠ 0 ∧ A ≠ ⊤ ∧ A = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
      (Iio (1 : ℝ)).indicator 1 r := by
  refine ⟨_, ?_, ?_, rfl⟩
  · have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ n) * (Iio (1 : ℝ)).indicator 1 r := by
        have : Measurable ((Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
          measurable_one.indicator measurableSet_Iio
        fun_prop
    rw [← pos_iff_ne_zero, setLIntegral_pos_iff hm]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 1) fun r hr => ⟨?_, hr.1⟩)
    · simp
    · simp only [Function.mem_support, indicator_of_mem (mem_Iio.2 hr.2), Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_pos.2 (pow_pos hr.1 n)).ne'
  · refine ne_top_of_le_ne_top (b := ∫⁻ r in Ioo (0 : ℝ) 1, 1) (by simp) ?_
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun r => ?_
    by_cases h0 : r ∈ Ioi (0 : ℝ)
    · by_cases h1 : r ∈ Iio (1 : ℝ)
      · rw [indicator_of_mem h0, indicator_of_mem h1, indicator_of_mem (mem_Ioo.2 ⟨h0, h1⟩),
          Pi.one_apply, mul_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (mem_Ioi.1 h0).le (mem_Iio.1 h1).le)
      · rw [indicator_of_mem h0, indicator_of_notMem h1, mul_zero]
        exact zero_le
    · simp [indicator_of_notMem h0]

/-- **Integrals over the sphere of functions of the distance to an axis.**  For a unit vector `e`,
`∫_{S^n} G((1 - (e·ζ)²)^{1/2}) dζ = |S^{n-1}| ∫_{-π/2}^{π/2} G(cos θ) cos^{n-1}θ dθ`. -/
theorem lintegral_sphere_axis {n : ℕ} (hn : 0 < n) {e : Pos (n + 1)} (he : ‖e‖ = 1)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ζ : Sph (n + 1), G √(1 - ⟪e, (ζ : Pos (n + 1))⟫_ℝ ^ 2) ∂sphMeas (n + 1) =
      sphMeas n univ * ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ENNReal.ofReal (Real.cos θ ^ (n - 1)) * G (Real.cos θ) := by
  obtain ⟨T, hT, hTy⟩ := exists_split he
  obtain ⟨A, hA0, hA1, hA⟩ := lintegral_radial_aux (n := n)
  set ι : ℝ → ℝ≥0∞ := (Iio (1 : ℝ)).indicator 1 with hι
  have hιm : Measurable ι := measurable_one.indicator measurableSet_Iio
  -- the auxiliary function on `ℝ^{n+1}`
  let F : Pos (n + 1) → ℝ≥0∞ := fun v => ι ‖v‖ * G (√(‖v‖ ^ 2 - ⟪e, v⟫_ℝ ^ 2) / ‖v‖)
  have hF : Measurable F := by unfold F; fun_prop
  -- first evaluation: polar coordinates
  have h1 : ∫⁻ v, F v = A *
      ∫⁻ ζ : Sph (n + 1), G √(1 - ⟪e, (ζ : Pos (n + 1))⟫_ℝ ^ 2) ∂sphMeas (n + 1) := by
    rw [Dyn.lintegral_polar n.succ_pos hF, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun ζ => ?_
    rw [hA, ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    have h3 : ‖r • (ζ : Pos (n + 1))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
    have h4 : √(r ^ 2 - ⟪e, r • (ζ : Pos (n + 1))⟫_ℝ ^ 2) / r =
        √(1 - ⟪e, (ζ : Pos (n + 1))⟫_ℝ ^ 2) := by
      rw [inner_smul_right, show r ^ 2 - (r * ⟪e, (ζ : Pos (n + 1))⟫_ℝ) ^ 2 =
        r ^ 2 * (1 - ⟪e, (ζ : Pos (n + 1))⟫_ℝ ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hr.le, mul_div_cancel_left₀ _ hr.ne']
    simp only [F, h3, h4, Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_assoc]
  -- second evaluation: orthogonal coordinates, then polar coordinates in the half plane
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => (Ioi (0 : ℝ)).indicator 1 p.1 *
    (ENNReal.ofReal (p.1 ^ (n - 1)) * (ι √(p.2 ^ 2 + p.1 ^ 2) * G (p.1 / √(p.2 ^ 2 + p.1 ^ 2))))
  have hH : Measurable H := by
    have : Measurable ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_one.indicator measurableSet_Ioi
    unfold H; fun_prop
  have h2 : ∫⁻ v, F v = sphMeas n univ * ∫⁻ p, H p := by
    rw [← hT.lintegral_comp hF, Measure.volume_eq_prod,
      lintegral_prod (fun y => F (T y)) (hF.comp hT.measurable).aemeasurable,
      Measure.volume_eq_prod,
      lintegral_prod_symm _ hH.aemeasurable, ← lintegral_const_mul _ hH.lintegral_prod_left']
    refine lintegral_congr fun a => ?_
    have h5 (b : Pos n) : F (T (a, b)) = ι √(a ^ 2 + ‖b‖ ^ 2) *
        G (‖b‖ / √(a ^ 2 + ‖b‖ ^ 2)) := by
      have h6 : ‖T (a, b)‖ = √(a ^ 2 + ‖b‖ ^ 2) := by
        rw [← (hTy (a, b)).2, Real.sqrt_sq (norm_nonneg _)]
      simp only [F]
      rw [(hTy (a, b)).2, (hTy (a, b)).1, h6]
      simp only [add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
    simp only [h5]
    rw [lintegral_norm hn (φ := fun s => ι √(a ^ 2 + s ^ 2) * G (s / √(a ^ 2 + s ^ 2)))
      (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
    congr 1
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ) <;> simp [H, hs]
  have h3 : ∫⁻ p, H p = A * ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ENNReal.ofReal (Real.cos θ ^ (n - 1)) * G (Real.cos θ) := by
    rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod _ (by
        have : Measurable polarCoord.symm := by
          exact continuous_polarCoord_symm.measurable
        fun_prop), hA, ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    have hsub : Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆ Ioo (-Real.pi) Real.pi :=
      Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    simp only
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ => ?_
    by_cases h1 : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem h1]
      have h7 : √((r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2) = r := by
        rw [show (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 =
          r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one,
          Real.sqrt_sq hr.le]
      simp only [polarCoord_symm_apply, H, h7, mul_div_cancel_left₀ _ hr.ne', smul_eq_mul]
      by_cases h2 : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
      · have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo h2
        rw [indicator_of_mem h2, indicator_of_mem (mem_Ioi.2 (mul_pos hr hc)), mul_pow,
          ENNReal.ofReal_mul (by positivity), Pi.one_apply, one_mul,
          show r ^ n = r * r ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn],
          ENNReal.ofReal_mul hr.le]
        ring
      · have hc : Real.cos θ ≤ 0 := by
          rcases le_or_gt (Real.pi / 2) θ with h | h
          · exact Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [h1.2, Real.pi_pos])
          · have h' : θ ≤ -(Real.pi / 2) := by
              by_contra h''
              exact h2 ⟨not_le.1 h'', h⟩
            rw [← Real.cos_neg]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
              (by linarith [h1.1, Real.pi_pos])
        rw [indicator_of_notMem h2, indicator_of_notMem (by
          simpa using mul_nonpos_of_nonneg_of_nonpos hr.le hc)]
        simp
    · rw [indicator_of_notMem h1, indicator_of_notMem fun h => h1 (hsub h)]
  have h4 := h1.symm.trans (h2.trans (congrArg _ h3))
  rw [mul_left_comm] at h4
  exact (ENNReal.mul_right_inj hA0 hA1).1 h4

/-! ## One-dimensional substitutions -/

/-- The integral of an even function over a symmetric interval. -/
theorem setLIntegral_Ioo_neg {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ≥0∞} (hg : ∀ x, g (-x) = g x) :
    ∫⁻ x in Ioo (-b) b, g x = 2 * ∫⁻ x in Ioo 0 b, g x := by
  have h1 : ∫⁻ x in Ioo (-b) 0, g x = ∫⁻ x in Ioo 0 b, g x := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ => -x)
      (f' := fun _ => -1) (measurableSet_Ioo (a := (0 : ℝ)) (b := b))
      (fun x _ => (hasDerivAt_id x).neg.hasDerivWithinAt) neg_injective.injOn g
    simpa [hg] using h
  rw [← Ioo_union_Ico_eq_Ioo (neg_lt_zero.2 hb) hb.le,
    lintegral_union measurableSet_Ico, h1, setLIntegral_congr Ioo_ae_eq_Ico.symm, two_mul]
  exact disjoint_left.2 fun x h h' => (h.2.trans_le h'.1).false

/-- Substitution `L = s cos θ`. -/
theorem lintegral_cos_subst {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), F (s * Real.cos θ) =
      2 * ∫⁻ L in Ioo 0 s, F L * ENNReal.ofReal (√(s ^ 2 - L ^ 2))⁻¹ := by
  have hπ := Real.pi_pos
  rw [setLIntegral_Ioo_neg (g := fun θ => F (s * Real.cos θ)) (by positivity) (by simp)]
  congr 1
  have hc : StrictAntiOn (fun θ => s * Real.cos θ) (Icc 0 (Real.pi / 2)) := fun x hx y hy h =>
    mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ⟨hx.1, by linarith [hx.2]⟩
      ⟨hy.1, by linarith [hy.2]⟩ h) hs
  have himg : (fun θ => s * Real.cos θ) '' Ioo 0 (Real.pi / 2) = Ioo 0 s := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      have h1 := hc (left_mem_Icc.2 (by positivity)) (Ioo_subset_Icc_self hθ) hθ.1
      have h2 := hc (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 (by positivity)) hθ.2
      simp only [Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero] at h1 h2
      exact ⟨h2, h1⟩
    · have h := intermediate_value_Ioo' (a := 0) (b := Real.pi / 2) (by positivity)
        (f := fun θ => s * Real.cos θ) (by fun_prop)
      simpa using h
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => s * -Real.sin θ)
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul s).hasDerivWithinAt)
    (hc.injOn.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin : 0 < s * Real.sin θ :=
    mul_pos hs (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]))
  have h1 : √(s ^ 2 - (s * Real.cos θ) ^ 2) = s * Real.sin θ := by
    rw [show s ^ 2 - (s * Real.cos θ) ^ 2 = (s * Real.sin θ) ^ 2 by
      rw [mul_pow, mul_pow, Real.sin_sq]; ring, Real.sqrt_sq hsin.le]
  simp only [h1, mul_neg, abs_neg, abs_of_pos hsin]
  rw [mul_left_comm, ← ENNReal.ofReal_mul hsin.le, mul_inv_cancel₀ hsin.ne', ENNReal.ofReal_one,
    mul_one]

/-- Substitution `ζ = s sin a`. -/
theorem lintegral_sin_subst {s : ℝ} (hs : 0 < s) (G : ℝ → ℝ≥0∞) :
    ∫⁻ a in Ioo (-(Real.pi / 2)) (Real.pi / 2), G (s * Real.sin a) =
      ∫⁻ ζ in Ioo (-s) s, G ζ * ENNReal.ofReal (√(s ^ 2 - ζ ^ 2))⁻¹ := by
  have hπ := Real.pi_pos
  have hc : StrictMonoOn (fun θ => s * Real.sin θ) (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun x hx y hy h => mul_lt_mul_of_pos_left (Real.strictMonoOn_sin hx hy h) hs
  have himg : (fun θ => s * Real.sin θ) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = Ioo (-s) s := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      have h1 := hc (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self hθ) hθ.1
      have h2 := hc (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 (by linarith)) hθ.2
      simp only [Real.sin_neg, Real.sin_pi_div_two, mul_one, mul_neg] at h1 h2
      exact ⟨h1, h2⟩
    · have h := intermediate_value_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith)
        (f := fun θ => s * Real.sin θ) (by fun_prop)
      simpa using h
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => s * Real.cos θ)
    (fun θ _ => ((Real.hasDerivAt_sin θ).const_mul s).hasDerivWithinAt)
    (hc.injOn.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hcos : 0 < s * Real.cos θ := mul_pos hs (Real.cos_pos_of_mem_Ioo hθ)
  have h1 : √(s ^ 2 - (s * Real.sin θ) ^ 2) = s * Real.cos θ := by
    rw [show s ^ 2 - (s * Real.sin θ) ^ 2 = (s * Real.cos θ) ^ 2 by
      rw [mul_pow, mul_pow, Real.cos_sq']; ring, Real.sqrt_sq hcos.le]
  simp only [h1, abs_of_pos hcos]
  rw [mul_left_comm, ← ENNReal.ofReal_mul hcos.le, mul_inv_cancel₀ hcos.ne', ENNReal.ofReal_one,
    mul_one]

/-- `∫_0^{2π} g(sin a) da = 2 ∫_{-π/2}^{π/2} g(sin a) da`. -/
theorem integral_sin_symm {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ a in (0 : ℝ)..2 * Real.pi, g (Real.sin a) =
      2 * ∫ a in (-(Real.pi / 2))..(Real.pi / 2), g (Real.sin a) := by
  have hc : Continuous fun a => g (Real.sin a) :=
    hg.comp_continuous Real.continuous_sin Real.sin_mem_Icc
  have hp : Function.Periodic (fun a => g (Real.sin a)) (2 * Real.pi) := fun a => by
    simp only [Real.sin_periodic a]
  have h1 := hp.intervalIntegral_add_eq 0 (-(Real.pi / 2))
  rw [zero_add] at h1
  have h2 := intervalIntegral.integral_comp_sub_left (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun a => g (Real.sin a)) Real.pi
  simp only [Real.sin_pi_sub] at h2
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    show Real.pi - -(Real.pi / 2) = -(Real.pi / 2) + 2 * Real.pi by ring] at h2
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← h2, ← two_mul]

/-- Tonelli for the kernel `(Lm² - ζ² - L²)^{-1/2}` on the half disc `L > 0`, `ζ² + L² < Lm²`. -/
theorem lintegral_halfDisc {Lm : ℝ} {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ ζ in Ioo (-Lm) Lm, G ζ * ∫⁻ L in Ioo 0 √(Lm ^ 2 - ζ ^ 2),
        F L * ENNReal.ofReal (√(√(Lm ^ 2 - ζ ^ 2) ^ 2 - L ^ 2))⁻¹ =
      ∫⁻ L in Ioo 0 Lm, F L * ∫⁻ ζ in Ioo (-rad Lm L) (rad Lm L),
        G ζ * ENNReal.ofReal (√(rad Lm L ^ 2 - ζ ^ 2))⁻¹ := by
  let D : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < Lm ^ 2 ∧ 0 < Lm}
  have hD : MeasurableSet D := by
    unfold D
    simp only [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop)
        (by fun_prop)))
  let K : ℝ × ℝ → ℝ≥0∞ := D.indicator fun p =>
    G p.1 * F p.2 * ENNReal.ofReal (√(Lm ^ 2 - p.1 ^ 2 - p.2 ^ 2))⁻¹
  have hK : Measurable K := by
    refine Measurable.indicator ?_ hD
    fun_prop
  have h1 : ∫⁻ ζ in Ioo (-Lm) Lm, G ζ * ∫⁻ L in Ioo 0 √(Lm ^ 2 - ζ ^ 2),
      F L * ENNReal.ofReal (√(√(Lm ^ 2 - ζ ^ 2) ^ 2 - L ^ 2))⁻¹ = ∫⁻ ζ, ∫⁻ L, K (ζ, L) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ζ ∈ Ioo (-Lm) Lm
    · have h0 : 0 < Lm ^ 2 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
      have hL : 0 < Lm := by linarith [hζ.1, hζ.2]
      rw [indicator_of_mem hζ, ← lintegral_const_mul _ (by fun_prop),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun L => ?_
      have h2 : L ∈ Ioo 0 √(Lm ^ 2 - ζ ^ 2) ↔ (ζ, L) ∈ D := by
        simp only [mem_Ioo, D, mem_ofPred_eq]
        refine and_congr_right fun h => ?_
        rw [Real.lt_sqrt h.le]
        exact ⟨fun h' => ⟨by linarith, hL⟩, fun h' => by linarith [h'.1]⟩
      by_cases h3 : (ζ, L) ∈ D
      · rw [indicator_of_mem (h2.2 h3)]
        simp only [K]
        rw [indicator_of_mem h3, Real.sq_sqrt h0.le, mul_assoc]
      · rw [indicator_of_notMem fun h => h3 (h2.1 h)]
        simp only [K]
        rw [indicator_of_notMem h3]
    · rw [indicator_of_notMem hζ]
      symm
      rw [lintegral_eq_zero_iff (by fun_prop)]
      refine Eventually.of_forall fun L => indicator_of_notMem (fun h => hζ ?_) _
      have h2 : ζ ^ 2 < Lm ^ 2 := by nlinarith [h.2.1, sq_nonneg L]
      exact abs_lt.1 (abs_lt_of_sq_lt_sq h2 h.2.2.le)
  have h2 : ∫⁻ L in Ioo 0 Lm, F L * ∫⁻ ζ in Ioo (-rad Lm L) (rad Lm L),
      G ζ * ENNReal.ofReal (√(rad Lm L ^ 2 - ζ ^ 2))⁻¹ = ∫⁻ L, ∫⁻ ζ, K (ζ, L) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun L => ?_
    by_cases hL : L ∈ Ioo 0 Lm
    · have h0 : 0 < Lm ^ 2 - L ^ 2 := by nlinarith [hL.1, hL.2]
      have hLm : 0 < Lm := hL.1.trans hL.2
      rw [indicator_of_mem hL, ← lintegral_const_mul _ (by fun_prop),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun ζ => ?_
      have h2 : ζ ∈ Ioo (-rad Lm L) (rad Lm L) ↔ (ζ, L) ∈ D := by
        simp only [D, mem_ofPred_eq, rad]
        rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg _), sq_abs]
        exact ⟨fun h => ⟨hL.1, by linarith, hLm⟩, fun h => by linarith [h.2.1]⟩
      by_cases h3 : (ζ, L) ∈ D
      · rw [indicator_of_mem (h2.2 h3)]
        simp only [K]
        rw [indicator_of_mem h3, rad, Real.sq_sqrt h0.le, ← mul_assoc, mul_comm (F L),
          sub_right_comm]
      · rw [indicator_of_notMem fun h => h3 (h2.1 h)]
        simp only [K]
        rw [indicator_of_notMem h3]
    · rw [indicator_of_notMem hL]
      symm
      rw [lintegral_eq_zero_iff (by fun_prop)]
      refine Eventually.of_forall fun ζ => indicator_of_notMem
        (fun h : (ζ, L) ∈ D => hL ⟨h.1, ?_⟩) _
      have h2 : L ^ 2 < Lm ^ 2 := by nlinarith [h.2.1, sq_nonneg ζ]
      exact lt_of_pow_lt_pow_left₀ 2 h.2.2.le h2
  rw [h1, h2]
  exact lintegral_lintegral_swap hK.aemeasurable

/-! ## The radial profile -/

section Profile

variable {d : ℕ} {W : Pos d → ℝ} {Lm : ℝ} {U u Z : ℝ → ℝ}

/-- `U` is continuous on `(-Lm,Lm)`. -/
theorem continuousOn_U (h : RadialProfile W Lm U u Z) :
    ContinuousOn U (Ioo (-Lm) Lm) :=
  fun ζ hζ => (h.hasDeriv ζ hζ).continuousAt.continuousWithinAt

/-- `U` is strictly increasing on `(-Lm,Lm)`. -/
theorem strictMonoOn_U (h : RadialProfile W Lm U u Z) :
    StrictMonoOn U (Ioo (-Lm) Lm) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_U h) fun ζ hζ => ?_
  rw [interior_Ioo] at hζ
  rw [(h.hasDeriv ζ hζ).deriv]
  exact h.u_pos ζ hζ

/-- `Z` is the inverse of `U`. -/
theorem Z_U (h : RadialProfile W Lm U u Z) {ζ : ℝ}
    (hζ : ζ ∈ Ioo (-Lm) Lm) : Z (U ζ) = ζ :=
  (strictMonoOn_U h).injOn (h.Z_mem _) hζ (h.U_Z _)

/-- `R(L) = (Lm² - L²)^{1/2}` lies in `(0,Lm)` for `0 < L < Lm`. -/
theorem rad_mem {L : ℝ} (hL : L ∈ Ioo 0 Lm) : rad Lm L ∈ Ioo 0 Lm := by
  have h0 : 0 < Lm := hL.1.trans hL.2
  refine ⟨Real.sqrt_pos.2 (by nlinarith [hL.1, hL.2]), ?_⟩
  rw [rad, Real.sqrt_lt' h0]
  nlinarith [hL.1]

/-- The density `½ e^{2U(ζ)} u(ζ)` on `(-Lm,Lm)`, and `0` outside. -/
noncomputable def profDens (Lm : ℝ) (U u : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo (-Lm) Lm).indicator fun ζ => ENNReal.ofReal (1 / 2 * Real.exp (2 * U ζ) * u ζ)

/-- `profDens` is measurable. -/
theorem measurable_profDens (h : RadialProfile W Lm U u Z) : Measurable (profDens Lm U u) := by
  classical
  unfold profDens
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Ioo
  refine ENNReal.continuous_ofReal.comp_continuousOn ?_
  exact (continuousOn_const.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_U h)))).mul
    h.u_cont

/-- The radial period as an integral over `ζ = R sin a`. -/
theorem ofReal_radPeriod (h : RadialProfile W Lm U u Z) {L : ℝ} (hL : L ∈ Ioo 0 Lm) :
    ENNReal.ofReal (radPeriod Lm U u L) = 2 * ∫⁻ ζ in Ioo (-rad Lm L) (rad Lm L),
      profDens Lm U u ζ * ENNReal.ofReal (√(rad Lm L ^ 2 - ζ ^ 2))⁻¹ := by
  obtain ⟨hR0, hR1⟩ := rad_mem hL
  set R := rad Lm L with hR
  have hmem : ∀ y ∈ Icc (-1 : ℝ) 1, R * y ∈ Ioo (-Lm) Lm := fun y hy => by
    constructor <;> nlinarith [hy.1, hy.2]
  let g : ℝ → ℝ := fun y => 1 / 2 * Real.exp (2 * U (R * y)) * u (R * y)
  have hg : ContinuousOn g (Icc (-1) 1) := by
    have h1 : ContinuousOn (fun y => R * y) (Icc (-1) 1) := by fun_prop
    exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_U h).comp h1 hmem)))).mul (h.u_cont.comp h1 hmem)
  have h1 : radPeriod Lm U u L = 2 * ∫ a in (-(Real.pi / 2))..(Real.pi / 2), g (Real.sin a) :=
    integral_sin_symm hg
  have hc : Continuous fun a => g (Real.sin a) :=
    hg.comp_continuous Real.continuous_sin Real.sin_mem_Icc
  have h0 (a : ℝ) : 0 ≤ g (Real.sin a) :=
    mul_nonneg (by positivity) (h.u_pos _ (hmem _ (Real.sin_mem_Icc a))).le
  have hπ := Real.pi_pos
  rw [h1, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self) (Eventually.of_forall h0),
    ← lintegral_sin_subst hR0]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [profDens, indicator_of_mem (hmem _ (Real.sin_mem_Icc a))]

/-- Substitution `r = e^{U(ζ)}`. -/
theorem lintegral_radius (h : RadialProfile W Lm U u Z) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / 2) * g √(Lm ^ 2 - Z (Real.log r) ^ 2) =
      ∫⁻ ζ in Ioo (-Lm) Lm, profDens Lm U u ζ * g √(Lm ^ 2 - ζ ^ 2) := by
  have himg : (fun ζ => Real.exp (U ζ)) '' Ioo (-Lm) Lm = Ioi 0 := by
    apply Subset.antisymm
    · rintro _ ⟨ζ, -, rfl⟩
      exact Real.exp_pos _
    · intro r hr
      exact ⟨Z (Real.log r), h.Z_mem _, by simp only [h.U_Z, Real.exp_log (mem_Ioi.1 hr)]⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun ζ => Real.exp (U ζ) * u ζ) (fun ζ hζ => (h.hasDeriv ζ hζ).exp.hasDerivWithinAt)
    (Real.exp_injective.comp_injOn (strictMonoOn_U h).injOn)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ζ hζ => ?_
  have hu := h.u_pos ζ hζ
  simp only [profDens]
  rw [indicator_of_mem hζ, Real.log_exp, Z_U h hζ, abs_of_pos (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [two_mul, Real.exp_add]
  ring

/-- `L(x, √W(x) ζ) = |x| √W(x) (1 - (e·ζ)²)^{1/2}` with `e = x/|x|`. -/
theorem angMom_shell {x : Pos d} {e : Pos d} (he : ‖e‖ = 1) {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w)
    (hx : r ^ 2 * W x = w) (ζ : Sph d) :
    angMom (r • e, √(W x) • (ζ : Pos d)) = √w * √(1 - ⟪e, (ζ : Pos d)⟫_ℝ ^ 2) := by
  have hW : 0 ≤ W x := nonneg_of_mul_nonneg_right (hx ▸ hw) (by positivity)
  rw [angMom, ← Real.sqrt_mul hw]
  congr 1
  simp only [norm_smul, he, norm_eq_of_mem_sphere, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_pow, Real.sq_sqrt hW, RCLike.conj_to_real]
  rw [← hx]
  ring

end Profile

section Main

variable {Lm : ℝ} {U u Z : ℝ → ℝ}

/-- X24 in dimension `n + 1`, with the measures of the spheres as constants. -/
theorem lintegral_angMom_succ {n : ℕ} (hn : 0 < n) {W : Pos (n + 1) → ℝ} (hW : IsPotential W)
    (h : RadialProfile W Lm U u Z) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (angMom z) ∂liouvilleOn W univ = sphMeas (n + 1) univ * sphMeas n univ *
      ∫⁻ L in Ioo 0 Lm, f L * ENNReal.ofReal (L ^ (n - 1) * radPeriod Lm U u L) := by
  have hWm : Measurable W := hW.smooth.continuous.measurable
  have hang : Measurable (angMom (d := n + 1)) := by unfold angMom; fun_prop
  let F : ℝ → ℝ≥0∞ := fun L => f L * ENNReal.ofReal (L ^ (n - 1))
  have hF : Measurable F := by unfold F; fun_prop
  -- the integral over the sphere, as a function of `x`
  let Φ : Pos (n + 1) → ℝ≥0∞ := fun x => ENNReal.ofReal (Dyn.shellDens W x) *
    ∫⁻ ζ : Sph (n + 1), f (angMom (x, √(W x) • (ζ : Pos (n + 1)))) ∂sphMeas (n + 1)
  have hΦ : Measurable Φ := by
    have h1 := Dyn.measurable_shellDens hWm
    have h2 : Measurable fun y : Pos (n + 1) × Sph (n + 1) =>
        f (angMom (y.1, √(W y.1) • (y.2 : Pos (n + 1)))) :=
      hf.comp (hang.comp (Dyn.measurable_shellPoint hWm))
    exact h1.ennreal_ofReal.mul h2.lintegral_prod_right'
  have h1 (ω : Sph (n + 1)) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ n) * Φ (r • (ω : Pos (n + 1))) = sphMeas n univ *
        (ENNReal.ofReal (r / 2) * ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          F (√(Lm ^ 2 - Z (Real.log r) ^ 2) * Real.cos θ)) := by
    have hω : ‖(ω : Pos (n + 1))‖ = 1 := norm_eq_of_mem_sphere ω
    have hnorm : ‖r • (ω : Pos (n + 1))‖ = r := by
      rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
    have hne : r • (ω : Pos (n + 1)) ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm]; exact hr.ne'
    have hw := h.eq _ hne
    rw [hnorm] at hw
    set w := Lm ^ 2 - Z (Real.log r) ^ 2 with hwdef
    have hw0 : 0 < w := by
      have := h.Z_mem (Real.log r)
      nlinarith [this.1, this.2]
    have hdens : r ^ n * Dyn.shellDens W (r • (ω : Pos (n + 1))) = r / 2 * √w ^ (n - 1) := by
      have h2 : W (r • (ω : Pos (n + 1))) = (√w / r) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hw0.le, ← hw]
        field_simp
      have h3 : 0 ≤ √w / r := by positivity
      rw [Dyn.shellDens, h2, ← Real.rpow_natCast (√w / r) 2, ← Real.rpow_mul h3,
        show ((2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / 2 - 1) = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hn]; push_cast; ring, Real.rpow_natCast, div_pow]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
    simp only [Φ]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hdens,
      lintegral_congr fun ζ => congrArg f (angMom_shell hω hr hw0.le hw ζ),
      lintegral_sphere_axis hn hω (G := fun c => f (√w * c)) (by fun_prop), mul_left_comm]
    congr 1
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
    congr 1
    refine lintegral_congr fun θ => ?_
    simp only [F]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_comm]
  have h2 : ∫⁻ z, f (angMom z) ∂liouvilleOn W univ = ∫⁻ x, Φ x := by
    rw [Dyn.lintegral_liouvilleOn hWm univ (F := fun z => f (angMom z)) (hf.comp hang),
      Measure.restrict_univ]
  have h3 : ∫⁻ x, Φ x = sphMeas (n + 1) univ * (sphMeas n univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / 2) * ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          F (√(Lm ^ 2 - Z (Real.log r) ^ 2) * Real.cos θ)) := by
    rw [Dyn.lintegral_polar n.succ_pos hΦ, mul_comm (sphMeas (n + 1) univ), ← lintegral_const]
    refine lintegral_congr fun ω => ?_
    rw [← lintegral_const_mul']
    · exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => h1 ω hr
    · rw [Dyn.sphMeas_univ]
      exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  rw [h2, h3, mul_assoc]
  congr 2
  rw [lintegral_radius h fun s => ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), F (s * Real.cos θ)]
  have h4 : ∫⁻ ζ in Ioo (-Lm) Lm, profDens Lm U u ζ *
      ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), F (√(Lm ^ 2 - ζ ^ 2) * Real.cos θ) =
      2 * ∫⁻ ζ in Ioo (-Lm) Lm, profDens Lm U u ζ * ∫⁻ L in Ioo 0 √(Lm ^ 2 - ζ ^ 2),
        F L * ENNReal.ofReal (√(√(Lm ^ 2 - ζ ^ 2) ^ 2 - L ^ 2))⁻¹ := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun ζ hζ => ?_
    rw [lintegral_cos_subst (Real.sqrt_pos.2 (by nlinarith [hζ.1, hζ.2])), mul_left_comm]
  rw [h4, lintegral_halfDisc hF (measurable_profDens h), ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun L hL => ?_
  simp only [F]
  rw [mul_left_comm, ← ofReal_radPeriod h hL, mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hL.1.le _)]

/-- The constant `|S^{d-1}| |S^{d-2}|` as a product of total masses. -/
theorem ofReal_sphC (d : ℕ) :
    ENNReal.ofReal (sphC d) = sphMeas d univ * sphMeas (d - 1) univ := by
  rw [Dyn.sphMeas_univ, Dyn.sphMeas_univ, sphC, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

end Main

end AngDist

/-! ## The results -/

section Results

variable {d : ℕ} {W : Pos d → ℝ} {Lm : ℝ} {U u Z : ℝ → ℝ}

/-- **Distribution of the angular momentum under `σ`** (node X24).  For a radial potential with
profile `(U,u)`, `∫ f(L(z)) dσ = |S^{d-1}||S^{d-2}| ∫_0^{Lm} f(L) L^{d-2} τ_r(L) dL`, where
`τ_r(L) = radPeriod Lm U u L` is the time of one radial oscillation. -/
theorem lintegral_angMom (hd : 2 ≤ d) (hW : IsPotential W) (h : RadialProfile W Lm U u Z)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f (angMom z) ∂liouvilleOn W univ =
      ENNReal.ofReal (sphC d) *
        ∫⁻ L in Ioo 0 Lm, f L * ENNReal.ofReal (L ^ (d - 2) * radPeriod Lm U u L) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [AngDist.ofReal_sphC]
  exact AngDist.lintegral_angMom_succ (by omega) hW h hf

/-- A property that holds for almost every `L ∈ (0,Lm)` holds for the angular momentum of
`σ`-almost every point (node X24); in particular `0 < L(z) < Lm` almost everywhere. -/
theorem ae_angMom (hd : 2 ≤ d) (hW : IsPotential W) (h : RadialProfile W Lm U u Z) {p : ℝ → Prop}
    (hp : ∀ᵐ L, L ∈ Ioo 0 Lm → p L) :
    ∀ᵐ z ∂liouvilleOn W univ, angMom z ∈ Ioo 0 Lm ∧ p (angMom z) := by
  let N : Set ℝ := toMeasurable volume {L | ¬(L ∈ Ioo 0 Lm → p L)}
  have hN : volume N = 0 := by rw [measure_toMeasurable]; exact hp
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  let B : Set ℝ := N ∪ (Ioo 0 Lm)ᶜ
  have hB : MeasurableSet B := hNm.union measurableSet_Ioo.compl
  have hang : Measurable (angMom (d := d)) := by unfold angMom; fun_prop
  have h1 := lintegral_angMom hd hW h (f := B.indicator 1) (measurable_one.indicator hB)
  have h2 : ∫⁻ L in Ioo 0 Lm, B.indicator 1 L *
      ENNReal.ofReal (L ^ (d - 2) * radPeriod Lm U u L) = 0 := by
    rw [← lintegral_zero (μ := volume.restrict (Ioo 0 Lm))]
    refine setLIntegral_congr_fun_ae measurableSet_Ioo ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with L hL hL'
    rw [indicator_of_notMem, zero_mul]
    rintro (h | h)
    exacts [hL h, h hL']
  rw [h2, mul_zero] at h1
  have h3 : liouvilleOn W univ (angMom ⁻¹' B) = 0 := by
    rw [← h1, ← lintegral_indicator_one (hang hB)]
    rfl
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with z hz
  have h4 : angMom z ∈ Ioo 0 Lm := by
    by_contra h'
    exact hz (Or.inr h')
  refine ⟨h4, ?_⟩
  by_contra h'
  exact hz (Or.inl (subset_toMeasurable _ _ fun h'' => h' (h'' h4)))

end Results

end NextOrder.Ex
