import Results.Wall.Near.Cover

/-! Package A11: volume of the neighbourhoods of the graph, and the logarithmic cut-off. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
open D69N (E3)

noncomputable section

namespace Results.Wall.NearAux

/-- The volume of the `r`-neighbourhood of a set of length `≤ ℓ`, for `1 ≤ r ≤ ℓ`. -/
theorem volume_near_le {D : Set E3} (hD : IsCompact D) (hne : D.Nonempty) (hc : IsPreconnected D)
    {ℓ r : ℝ} (hr : 0 < r) (hrℓ : r ≤ ℓ) (hlen : μH[1] D ≤ ENNReal.ofReal ℓ) :
    volume {x | infDist x D ≤ r} ≤ ENNReal.ofReal (32 * Real.pi * ℓ * r ^ 2) := by
  have hℓ : 0 ≤ ℓ := hr.le.trans hrℓ
  obtain ⟨F, hcard, hcov⟩ := exists_cover hD.isClosed hc hℓ hr hlen
  have hsub : {x | infDist x D ≤ r} ⊆ ⋃ z ∈ F, closedBall z (2 * r) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hD.exists_infDist_eq_dist hne x
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
    refine mem_iUnion₂.2 ⟨z, hz, mem_closedBall.2 ?_⟩
    have h1 : dist x y ≤ r := hxy ▸ hx
    have h2 : dist y z ≤ r := hyz
    linarith [dist_triangle x y z]
  have hcard' : (F.card : ℝ) ≤ 3 * ℓ / r := by
    refine hcard.trans ?_
    rw [div_add_one hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  calc volume {x | infDist x D ≤ r} ≤ volume (⋃ z ∈ F, closedBall z (2 * r)) := measure_mono hsub
    _ ≤ ∑ z ∈ F, volume (closedBall z (2 * r)) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (F.card * ((2 * r) ^ 3 * (Real.pi * 4 / 3))) := by
        simp only [EuclideanSpace.volume_closedBall_fin_three]
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul (p := (2 * r) ^ 3) (by positivity),
          ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * r),
          ENNReal.ofReal_mul (p := 2) zero_le_two]
    _ ≤ ENNReal.ofReal (32 * Real.pi * ℓ * r ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := mul_le_mul_of_nonneg_right hcard'
          (show 0 ≤ (2 * r) ^ 3 * (Real.pi * 4 / 3) by positivity)
        refine h.trans (le_of_eq ?_)
        field_simp
        ring

/-- `log` is `1/c`-Lipschitz on `[c, ∞)`. -/
theorem abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have key : ∀ a b : ℝ, c ≤ b → b ≤ a → Real.log a - Real.log b ≤ (a - b) / c := by
    intro a b hb hab
    have hb0 : 0 < b := hc.trans_le hb
    have ha0 : 0 < a := hb0.trans_le hab
    have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne', div_sub_one hb0.ne'] at h
    exact h.trans (div_le_div_of_nonneg_left (by linarith) hc hb)
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (hc.trans_le hb) h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key a b hb h
  · rw [abs_sub_comm, abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (hc.trans_le ha) h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key b a ha h

/-- The logarithmic profile of the distance to `D`, cut off below the distance `c`. -/
def prof (D : Set E3) (Λ c : ℝ) (x : E3) : ℝ := 1 - min 1 (Real.log (max c (infDist x D)) / Λ)

/-- The profile is `1/(cΛ)`-Lipschitz. -/
theorem lipschitz_prof (D : Set E3) {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    LipschitzWith (Real.toNNReal (c * Λ)⁻¹) (prof D Λ c) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  unfold prof
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hΛ]
  have h1 : |max c (infDist x D) - max c (infDist y D)| ≤ dist x y := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_le]
    have h2 := infDist_le_infDist_add_dist (s := D) (x := x) (y := y)
    have h3 := infDist_le_infDist_add_dist (s := D) (x := y) (y := x)
    rw [dist_comm] at h3
    constructor <;> linarith
  have h4 := (abs_log_sub_log_le hc (le_max_left c (infDist x D))
    (le_max_left c (infDist y D))).trans (div_le_div_of_nonneg_right h1 hc.le)
  refine (div_le_div_of_nonneg_right h4 hΛ.le).trans (le_of_eq ?_)
  field_simp

/-- The gradient of the cut-off where the distance is larger than `c ≥ 1`. -/
theorem norm_fderiv_prof_le (D : Set E3) {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 1 ≤ c) {x : E3}
    (hx : c < infDist x D) : ‖fderiv ℝ (prof D Λ 1) x‖ ≤ (c * Λ)⁻¹ := by
  have hc0 : 0 < c := one_pos.trans_le hc
  have hev : prof D Λ 1 =ᶠ[𝓝 x] prof D Λ c := by
    filter_upwards [(isOpen_lt continuous_const (continuous_infDist_pt D)).mem_nhds hx] with y hy
    have hy' : c < infDist y D := hy
    simp only [prof, max_eq_right hy'.le, max_eq_right (hc.trans hy'.le)]
  rw [hev.fderiv_eq]
  refine (norm_fderiv_le_of_lipschitz ℝ (lipschitz_prof D hΛ hc0)).trans (le_of_eq ?_)
  exact Real.coe_toNNReal _ (by positivity)

/-- The cut-off: `1` within distance `1` of `D`, `0` beyond `2^K`, with Dirichlet integral at most
a constant times `ℓ / K`. -/
theorem exists_cutoff {D : Set E3} (hD : IsCompact D) (hne : D.Nonempty) (hc : IsPreconnected D)
    {ℓ : ℝ} (hlen : μH[1] D ≤ ENNReal.ofReal ℓ) {K : ℕ} (hK : 1 ≤ K) (hKℓ : (2 : ℝ) ^ K ≤ ℓ) :
    ∃ (f : E3 → ℝ) (c : NNReal), LipschitzWith c f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, infDist x D ≤ 1 → f x = 1) ∧
      (∀ x, (2 : ℝ) ^ K ≤ infDist x D → f x = 0) ∧
      ∫ y, ‖fderiv ℝ f y‖ ^ 2 ≤ 128 * Real.pi / Real.log 2 ^ 2 * ℓ / K := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hℓ : 0 ≤ ℓ := le_trans (by positivity) hKℓ
  set Λ : ℝ := K * Real.log 2 with hΛdef
  have hΛ : 0 < Λ := mul_pos hK0 hlog
  have hlip := lipschitz_prof D hΛ one_pos
  have h01 : ∀ x, 0 ≤ prof D Λ 1 x ∧ prof D Λ 1 x ≤ 1 := by
    intro x
    have h0 : 0 ≤ Real.log (max 1 (infDist x D)) / Λ :=
      div_nonneg (Real.log_nonneg (le_max_left _ _)) hΛ.le
    have h1 := le_min zero_le_one h0
    have h2 := min_le_left 1 (Real.log (max 1 (infDist x D)) / Λ)
    unfold prof
    constructor <;> linarith
  have hone : ∀ x, infDist x D ≤ 1 → prof D Λ 1 x = 1 := by
    intro x hx
    simp [prof, max_eq_left hx]
  have hzero : ∀ x, (2 : ℝ) ^ K ≤ infDist x D → prof D Λ 1 x = 0 := by
    intro x hx
    have h1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ one_le_two
    have h2 : Λ ≤ Real.log (max 1 (infDist x D)) := by
      rw [max_eq_right (h1.trans hx), hΛdef, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hx
    simp only [prof, min_eq_left ((one_le_div hΛ).2 h2), sub_self]
  have hcompact : ∀ r : ℝ, IsCompact {x | infDist x D ≤ r} := by
    intro r
    refine isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_infDist_pt D) continuous_const) ?_
    refine (hD.isBounded.cthickening (δ := max r 0)).subset fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := hD.exists_infDist_eq_dist hne x
    refine mem_cthickening_of_dist_le x y _ D hy ?_
    rw [← hxy]
    exact le_trans hx (le_max_left _ _)
  have hsupp : HasCompactSupport (prof D Λ 1) := by
    refine HasCompactSupport.of_support_subset_isCompact (hcompact (2 ^ K)) fun x hx => ?_
    by_contra h
    exact hx (hzero x (le_of_lt (not_le.1 h)))
  refine ⟨prof D Λ 1, _, hlip, hsupp, h01, hone, hzero, ?_⟩
  -- the Dirichlet integral
  set S : ℕ → Set E3 := fun i => {x | infDist x D ≤ 2 ^ (i + 1)} with hS
  set w : ℕ → ℝ := fun i => (2 ^ i * Λ)⁻¹ ^ 2 with hw
  have hpt : ∀ x, ‖fderiv ℝ (prof D Λ 1) x‖ ^ 2
      ≤ ∑ i ∈ Finset.range K, (S i).indicator (fun _ => w i) x := by
    intro x
    have hnn : ∀ i ∈ Finset.range K, 0 ≤ (S i).indicator (fun _ => w i) x :=
      fun i _ => indicator_nonneg (fun _ _ => sq_nonneg _) x
    rcases lt_or_ge ((2 : ℝ) ^ K) (infDist x D) with hfar | hnear
    · have hev : prof D Λ 1 =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_infDist_pt D)).mem_nhds hfar]
          with y hy
        exact hzero y (le_of_lt hy)
      rw [hev.fderiv_eq]
      simpa using Finset.sum_nonneg hnn
    have hex : ∃ i, infDist x D ≤ 2 ^ (i + 1) :=
      ⟨K - 1, by rwa [Nat.sub_add_cancel hK]⟩
    classical
    set i := Nat.find hex with hi
    have hiK : i < K := by
      have : i ≤ K - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hK])
      omega
    have hxS : x ∈ S i := Nat.find_spec hex
    have hbound : ‖fderiv ℝ (prof D Λ 1) x‖ ≤ (2 ^ i * Λ)⁻¹ := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, pow_zero]
        refine (norm_fderiv_le_of_lipschitz ℝ hlip).trans (le_of_eq ?_)
        exact Real.coe_toNNReal _ (by positivity)
      · have hlt : (2 : ℝ) ^ i < infDist x D := by
          have h := Nat.find_min hex (show i - 1 < Nat.find hex by omega)
          rw [Nat.sub_add_cancel h0] at h
          exact not_le.1 h
        exact norm_fderiv_prof_le D hΛ (one_le_pow₀ one_le_two) hlt
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.2 hiK))
    rw [indicator_of_mem hxS]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (isClosed_le (continuous_infDist_pt D) continuous_const).measurableSet
  have hint : ∀ i, Integrable ((S i).indicator fun _ => w i) := fun i =>
    (integrableOn_const (hcompact _).measure_lt_top.ne).integrable_indicator (hSm i)
  have hterm : ∀ i ∈ Finset.range K, ∫ x, (S i).indicator (fun _ => w i) x
      ≤ 128 * Real.pi * ℓ / Λ ^ 2 := by
    intro i hi
    have hiK : i + 1 ≤ K := Finset.mem_range.1 hi
    have h2 : (2 : ℝ) ^ (i + 1) ≤ ℓ := (pow_le_pow_right₀ one_le_two hiK).trans hKℓ
    have hvol := volume_near_le hD hne hc (by positivity) h2 hlen
    have hreal : volume.real (S i) ≤ 32 * Real.pi * ℓ * (2 ^ (i + 1)) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
    rw [integral_indicator_const _ (hSm i), smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hreal (sq_nonneg _)).trans (le_of_eq ?_)
    have h3 : (2 : ℝ) ^ i ≠ 0 := by positivity
    simp only [pow_succ]
    field_simp
    ring
  calc ∫ y, ‖fderiv ℝ (prof D Λ 1) y‖ ^ 2
      ≤ ∫ y, ∑ i ∈ Finset.range K, (S i).indicator (fun _ => w i) y :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (integrable_finsetSum _ fun i _ => hint i) (Eventually.of_forall hpt)
    _ = ∑ i ∈ Finset.range K, ∫ y, (S i).indicator (fun _ => w i) y :=
        integral_finsetSum _ fun i _ => hint i
    _ ≤ ∑ _i ∈ Finset.range K, 128 * Real.pi * ℓ / Λ ^ 2 := Finset.sum_le_sum hterm
    _ = 128 * Real.pi / Real.log 2 ^ 2 * ℓ / K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hΛdef]
        field_simp

end Results.Wall.NearAux
