import Results.Wall.Lift.Flow

/-! Package A38: `𝔇` commutes with the generators of the flows, in the weak sense
`⟨𝔇 G a, b⟩ + ⟨𝔇 a, G b⟩ = 0`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Asymptotics
open scoped ContDiff ENNReal ComplexConjugate
open D69N (E3 Pos Spin partialDeriv IsTestFunction)

noncomputable section

namespace Results.Wall.LiftAux

variable {r n : ℕ} {ρ R : ℝ} {v : E3 → E3} {w : E3 × E3}

/-- The generator `V · ∇ + ½ div V`, applied to `u` with gradient `d`. -/
def gen (w : E3 × E3) (v : E3 → E3) (d : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ)
    (u : Pos (n + 2) → ℂ) : Pos (n + 2) → ℂ := fun z =>
  (∑ j, ∑ c, ((vf w v z j c : ℝ) : ℂ) * d j c z) + (hdiv v z : ℂ) * u z

/-- A derivative through the coordinates. -/
theorem fderiv_eq_sum {m : ℕ} (φ : Pos m → ℂ) (z X : Pos m) :
    fderiv ℝ φ z X = ∑ j, ∑ c, ((X j c : ℝ) : ℂ) * partialDeriv φ j c z := by
  have e : X = ∑ j, ∑ c, X j c • Pi.single j (EuclideanSpace.single c (1 : ℝ)) := by
    conv_lhs => rw [← Finset.univ_sum_single X]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : X j = ∑ c, X j c • EuclideanSpace.single c (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (X j)
      simpa using this.symm
    conv_lhs => rw [h]
    rw [← LinearMap.coe_single ℝ (fun _ : Fin m => E3) j, map_sum]
    simp only [map_smul]
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, Complex.real_smul]
  rfl

/-- The vector field on the split variables. -/
theorem vf_apply (z : Pos (n + 2)) :
    vf w v z = Fin.cons w.1 (Fin.cons w.2 fun a => v (spec z a)) := splitE_apply n _

/-- The vector field is continuous. -/
theorem continuous_vf (h : Field3 R v) : Continuous (vf (n := n) w v) := by
  have e : vf (n := n) w v = fun z => Fin.cons w.1 (Fin.cons w.2 fun a => v (spec z a)) :=
    funext vf_apply
  rw [e]
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · exact continuous_const
  · exact continuous_const
  · exact h.smooth.continuous.comp (continuous_apply a.succ.succ)

/-- The vector field is bounded. -/
theorem vf_bound (h : Field3 R v) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Pos (n + 2), ‖vf w v z‖ ≤ B := by
  obtain ⟨L, hL0, hv, -⟩ := h.bounds
  refine ⟨‖w.1‖ + ‖w.2‖ + L, by positivity, fun z => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity), vf_apply]
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · simp only [Fin.cons_zero]
    linarith [norm_nonneg w.2]
  · simp only [Fin.cons_succ, Fin.cons_zero]
    linarith [norm_nonneg w.1]
  · simp only [Fin.cons_succ]
    linarith [norm_nonneg w.1, norm_nonneg w.2, hv (spec z a)]

/-- Half the divergence is continuous. -/
theorem continuous_hdiv (h : Field3 R v) : Continuous (hdiv (n := n) v) := by
  refine continuous_finsetSum _ fun a _ => Continuous.div_const ?_ _
  have hc : Continuous (tr3) :=
    (((LinearMap.trace ℝ E3).comp (ContinuousLinearMap.coeLM ℝ) :
      (E3 →L[ℝ] E3) →ₗ[ℝ] ℝ)).continuous_of_finiteDimensional
  exact hc.comp ((h.smooth.continuous_fderiv (by simp)).comp (continuous_apply a.succ.succ))

/-- A test function and its derivatives are in `L²`. -/
theorem memLp_partial {χ : Pos (n + 2) → ℂ} (hχ : IsTestFunction χ) : MemLp χ 2 volume ∧
    ∀ j c, MemLp (partialDeriv χ j c) 2 volume := by
  refine ⟨hχ.1.continuous.memLp_of_hasCompactSupport hχ.2, fun j c => ?_⟩
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · exact (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact hχ.2.fderiv_apply (𝕜 := ℝ) (Pi.single j (EuclideanSpace.single c (1 : ℝ)))

/-- The generator of an `L²` gradient is in `L²`. -/
theorem memLp_gen (h : Field3 R v) {d : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ}
    {u : Pos (n + 2) → ℂ} (hd : ∀ j c, MemLp (d j c) 2 volume) (hu : MemLp u 2 volume) :
    MemLp (gen w v d u) 2 volume := by
  obtain ⟨B, hB0, hB⟩ := vf_bound (n := n) (w := w) h
  obtain ⟨L, hL0, -, hL⟩ := h.bounds
  have h1 : ∀ j c,
      MemLp (fun z => ((vf w v z j c : ℝ) : ℂ)) ∞ (volume : Measure (Pos (n + 2))) := by
    intro j c
    refine memLp_top_of_bound ?_ B (Eventually.of_forall fun z => ?_)
    · exact (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ c).comp
        ((continuous_apply j).comp (continuous_vf h)))).aestronglyMeasurable
    · rw [Complex.norm_real]
      exact (PiLp.norm_apply_le _ c).trans ((norm_le_pi_norm _ j).trans (hB z))
  have h2 : MemLp (fun z => (hdiv v z : ℂ)) ∞ (volume : Measure (Pos (n + 2))) := by
    refine memLp_top_of_bound (Complex.continuous_ofReal.comp
      (continuous_hdiv h)).aestronglyMeasurable (∑ _a : Fin n, 3 * L / 2)
      (Eventually.of_forall fun z => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (det_expand hL0 _ (hL _)).1 zero_le_two
  have h3 : MemLp (fun z => ∑ j, ∑ c, ((vf w v z j c : ℝ) : ℂ) * d j c z) 2 volume :=
    memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun c _ => (h1 j c).mul (hd j c)
  exact h3.add (h2.mul hu)

/-- **Taylor's formula** for the action on a test function. -/
theorem act_taylor (h : Field3 R v) {φ : Pos (n + 2) → ℂ} (hφ : IsTestFunction φ) :
    ∃ t₁ C : ℝ, 0 < t₁ ∧ 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ t₁ →
      eLpNorm (act w v t φ - φ - (t : ℂ) • gen w v (fun j c => partialDeriv φ j c) φ) 2 volume
        ≤ ENNReal.ofReal (C * t ^ 2) := by
  obtain ⟨t₀, K, D, ht0, ht1, hK0, hD0, hD, hJ⟩ := jac_prod_expand h n
  obtain ⟨B, hB0, hB⟩ := vf_bound (n := n) (w := w) h
  obtain ⟨M0, hM0⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  obtain ⟨M1, hM1⟩ := (hφ.2.fderiv ℝ).exists_bound_of_continuous
    (hφ.1.continuous_fderiv (by simp))
  obtain ⟨M2, hM2⟩ : ∃ M2 : NNReal, LipschitzWith M2 (fderiv ℝ φ) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
      hφ.1.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
    exact h1.lipschitzWith_of_hasCompactSupport (hφ.2.fderiv ℝ) one_ne_zero
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  set S : Set (Pos (n + 2)) := Metric.cthickening B (tsupport φ) with hS
  have hSc : IsCompact S := hφ.2.isCompact.cthickening
  set C0 : ℝ := K * M0 + D * (M1 * B) + M2 * B ^ 2 with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set V : ℝ≥0∞ := volume S ^ (1 / (2 : ℝ≥0∞).toReal) with hV
  have hVtop : V ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by positivity) hSc.measure_lt_top.ne
  refine ⟨t₀, C0 * V.toReal, ht0, mul_nonneg hC00 ENNReal.toReal_nonneg, fun t ht => ?_⟩
  have ht' : |t| ≤ 1 := ht.trans ht1
  -- the pointwise bound
  have hpt : ∀ z, ‖(act w v t φ - φ - (t : ℂ) • gen w v (fun j c => partialDeriv φ j c) φ) z‖
      ≤ ‖S.indicator (fun _ => C0 * t ^ 2) z‖ := by
    intro z
    have hflow : flow w v t z = z + t • vf w v z := flow_eq t z
    have hstep : ‖flow w v t z - z‖ ≤ |t| * B := by
      rw [hflow, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _)
    have hgen : gen w v (fun j c => partialDeriv φ j c) φ z
        = fderiv ℝ φ z (vf w v z) + (hdiv v z : ℂ) * φ z := by
      rw [fderiv_eq_sum]
      rfl
    have hE : (act w v t φ - φ - (t : ℂ) • gen w v (fun j c => partialDeriv φ j c) φ) z
        = ((jacv v t z - 1 - t * hdiv v z : ℝ) : ℂ) * φ (flow w v t z)
          + ((t * hdiv v z : ℝ) : ℂ) * (φ (flow w v t z) - φ z)
          + (φ (flow w v t z) - φ z - fderiv ℝ φ z (t • vf w v z)) := by
      rw [map_smul, Complex.real_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgen, act]
      push_cast
      ring
    by_cases hz : z ∈ S
    swap
    · have h1 : z ∉ tsupport φ := fun h1 => hz (Metric.self_subset_cthickening _ h1)
      have h2 : flow w v t z ∉ tsupport φ := fun h2 => by
        refine hz (Metric.mem_cthickening_of_dist_le z _ B _ h2 ?_)
        rw [dist_comm, dist_eq_norm]
        exact hstep.trans ((mul_le_mul_of_nonneg_right ht' hB0).trans_eq (one_mul _))
      have h3 : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport
        (f := fderiv ℝ φ) fun h => h1 (tsupport_fderiv_subset ℝ h)
      rw [hE, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, h3]
      simp
    rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (mul_nonneg hC00 (sq_nonneg t)), hE]
    have hlip : ‖φ (flow w v t z) - φ z‖ ≤ M1 * (|t| * B) := by
      refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hφ.1.differentiable (by simp) y) (fun y _ => hM1 y) (Set.mem_univ z)
        (Set.mem_univ _)).trans ?_
      exact mul_le_mul_of_nonneg_left hstep hM10
    have htay : ‖φ (flow w v t z) - φ z - fderiv ℝ φ z (t • vf w v z)‖
        ≤ M2 * B ^ 2 * t ^ 2 := by
      have hb : ∀ y ∈ segment ℝ z (flow w v t z),
          ‖fderiv ℝ φ y - fderiv ℝ φ z‖ ≤ M2 * (|t| * B) := by
        intro y hy
        refine (hM2.norm_sub_le y z).trans (mul_le_mul_of_nonneg_left ?_ M2.coe_nonneg)
        have := norm_sub_le_of_mem_segment hy
        exact this.trans hstep
      have := (convex_segment z (flow w v t z)).norm_image_sub_le_of_norm_fderiv_le'
        (fun y _ => hφ.1.differentiable (by simp) y) hb (left_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _)
      have e : flow w v t z - z = t • vf w v z := by rw [hflow, add_sub_cancel_left]
      rw [e] at this
      refine this.trans ?_
      have h1 : ‖t • vf w v z‖ ≤ |t| * B := by rw [← e]; exact hstep
      refine (mul_le_mul_of_nonneg_left h1
        (mul_nonneg M2.coe_nonneg (mul_nonneg (abs_nonneg _) hB0))).trans
        (le_of_eq ?_)
      rw [← sq_abs t]
      ring
    have hj : |jacv v t z - 1 - t * hdiv v z| ≤ K * t ^ 2 := hJ (spec z) t ht
    have hd : |hdiv v z| ≤ D := hD (spec z)
    refine (norm_add₃_le).trans ?_
    have b1 : ‖((jacv v t z - 1 - t * hdiv v z : ℝ) : ℂ) * φ (flow w v t z)‖
        ≤ K * M0 * t ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul hj (hM0 _) (norm_nonneg _) (mul_nonneg hK0 (sq_nonneg _))).trans_eq ?_
      ring
    have b2 : ‖((t * hdiv v z : ℝ) : ℂ) * (φ (flow w v t z) - φ z)‖
        ≤ D * (M1 * B) * t ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hlip (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) hD0)).trans_eq ?_
      rw [← sq_abs t]
      ring
    refine (add_le_add (add_le_add b1 b2) htay).trans_eq ?_
    rw [hC0]
    ring
  have hm : AEStronglyMeasurable
      (act w v t φ - φ - (t : ℂ) • gen w v (fun j c => partialDeriv φ j c) φ) volume := by
    have hc : Continuous (act w v t φ) := by
      have hf : Continuous (flow (n := n) w v t) := by
        rw [show flow (n := n) w v t = fun z => z + t • vf w v z from funext (flow_eq t)]
        exact continuous_id.add ((continuous_vf h).const_smul t)
      have hj : Continuous (jac (mot v t)) := by
        have h1 : ContDiff ℝ ∞ (mot v t) := contDiff_id.add (h.smooth.const_smul t)
        exact ((ContinuousLinearMap.continuous_det.comp
          (h1.continuous_fderiv (by simp))).abs).sqrt
      refine (Complex.continuous_ofReal.comp ?_).mul (hφ.1.continuous.comp hf)
      exact continuous_finsetProd _ fun a _ => hj.comp (continuous_apply a.succ.succ)
    refine (hc.aestronglyMeasurable.sub hφ.1.continuous.aestronglyMeasurable).sub ?_
    exact ((memLp_gen h (memLp_partial hφ).2
      (memLp_partial hφ).1).aestronglyMeasurable).const_smul _
  refine (eLpNorm_mono hm hpt).trans
    ((eLpNorm_indicator_const_le _ _ hSc.measurableSet.nullMeasurableSet).trans ?_)
  rw [Real.eNorm_of_nonneg (mul_nonneg hC00 (sq_nonneg t)), ← hV]
  conv_lhs => rw [← ENNReal.ofReal_toReal hVtop]
  rw [← ENNReal.ofReal_mul (mul_nonneg hC00 (sq_nonneg t))]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The derivative at `0` of a family that stays constant. -/
theorem skew_of_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →L[ℂ] H) {a ga b gb : H} {ut vt : ℝ → H} {t₀ C : ℝ} (ht0 : 0 < t₀)
    (hu : ∀ t : ℝ, |t| ≤ t₀ → ‖ut t - a - (t : ℂ) • ga‖ ≤ C * t ^ 2)
    (hv : ∀ t : ℝ, |t| ≤ t₀ → ‖vt t - b - (t : ℂ) • gb‖ ≤ C * t ^ 2)
    (hc : ∀ t : ℝ, |t| ≤ t₀ → (inner ℂ (D (ut t)) (vt t) : ℂ) = inner ℂ (D a) b) :
    (inner ℂ (D ga) b : ℂ) + inner ℂ (D a) gb = 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ t₀ := by
    have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually_le_const ht0
  have key : ∀ (f : ℝ → H) (x g : H), (∀ t : ℝ, |t| ≤ t₀ → ‖f t - x - (t : ℂ) • g‖ ≤ C * t ^ 2) →
      f 0 = x ∧ HasDerivAt f g 0 := by
    intro f x g hf
    have h0 : f 0 = x := by
      have := hf 0 (by simpa using ht0.le)
      simpa [sub_eq_zero] using this
    refine ⟨h0, ?_⟩
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun t : ℝ => f (0 + t) - f 0 - t • g) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hn] with t ht
      rw [zero_add, h0, Real.norm_of_nonneg (sq_nonneg t), ← Complex.coe_smul]
      exact hf t ht
    exact hb.trans_isLittleO (isLittleO_pow_id one_lt_two)
  obtain ⟨u0, du⟩ := key ut a ga hu
  obtain ⟨v0, dv⟩ := key vt b gb hv
  have dD : HasDerivAt (fun t => D (ut t)) (D ga) 0 :=
    ((D.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) du
  have d1 := dD.inner ℂ dv
  have d2 : HasDerivAt (fun t => (inner ℂ (D (ut t)) (vt t) : ℂ)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (inner ℂ (D a) b : ℂ)).congr_of_eventuallyEq
      (hn.mono fun t ht => hc t ht)
  have h := d1.unique d2
  rw [u0, v0, add_comm] at h
  exact h

/-- Componentwise convergence in `ZL`. -/
theorem tendsto_ZL {a : ℕ → ZL r n} {b : ZL r n} {f : ℕ → Lab r n → Pos (n + 2) → ℂ}
    {g : Lab r n → Pos (n + 2) → ℂ}
    (ha : ∀ k l, (a k l : Pos (n + 2) → ℂ) =ᵐ[volume] f k l)
    (hb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] g l)
    (h : ∀ l, Tendsto (fun k => eLpNorm (f k l - g l) 2 volume) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 b) := by
  have h1 : ∀ l, Tendsto (fun k => a k l) atTop (𝓝 (b l)) := fun l => by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (h l).congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [ha k l, hb l] with z u1 u2
    rw [Pi.sub_apply, Pi.sub_apply, u1, u2]
  have h2 : Tendsto (fun k => WithLp.ofLp (a k)) atTop (𝓝 (WithLp.ofLp b)) := tendsto_pi_nhds.2 h1
  exact ((PiLp.continuous_toLp 2
    fun _ : Lab r n => Lp ℂ 2 (volume : Measure (Pos (n + 2)))).tendsto _).comp h2

/-- The generator is continuous from `H¹` to `L²`. -/
theorem tendsto_gen (h : Field3 R v)
    {d : ℕ → Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ} {u : ℕ → Pos (n + 2) → ℂ}
    {d₀ : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ} {u₀ : Pos (n + 2) → ℂ}
    (hd : ∀ k j c, MemLp (d k j c) 2 volume) (hu : ∀ k, MemLp (u k) 2 volume)
    (hd₀ : ∀ j c, MemLp (d₀ j c) 2 volume) (hu₀ : MemLp u₀ 2 volume)
    (td : ∀ j c, Tendsto (fun k => eLpNorm (d k j c - d₀ j c) 2 volume) atTop (𝓝 0))
    (tu : Tendsto (fun k => eLpNorm (u k - u₀) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (gen w v (d k) (u k) - gen w v d₀ u₀) 2 volume) atTop (𝓝 0) := by
  have e : ∀ k, gen w v (d k) (u k) - gen w v d₀ u₀
      = gen w v (fun j c => d k j c - d₀ j c) (u k - u₀) := by
    intro k
    funext z
    simp only [gen, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [e]
  obtain ⟨B, hB0, hB⟩ := vf_bound (n := n) (w := w) h
  obtain ⟨L, hL0, -, hL⟩ := h.bounds
  set D : ℝ := ∑ _a : Fin n, 3 * L / 2 with hDd
  have hD : ∀ z : Pos (n + 2), ‖(hdiv v z : ℂ)‖ ≤ D := fun z => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (det_expand hL0 _ (hL _)).1 zero_le_two
  have hb : ∀ k, eLpNorm (gen w v (fun j c => d k j c - d₀ j c) (u k - u₀)) 2 volume
      ≤ (∑ j, ∑ c, ENNReal.ofReal B * eLpNorm (d k j c - d₀ j c) 2 volume)
        + ENNReal.ofReal D * eLpNorm (u k - u₀) 2 volume := by
    intro k
    have e2 : gen w v (fun j c => d k j c - d₀ j c) (u k - u₀)
        = (∑ j, ∑ c, fun z => ((vf w v z j c : ℝ) : ℂ) * (d k j c - d₀ j c) z)
          + fun z => (hdiv v z : ℂ) * (u k - u₀) z := by
      funext z
      simp only [gen, Pi.add_apply, Finset.sum_apply]
    rw [e2]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun c _ => ?_)
      have mv : Continuous fun z : Pos (n + 2) => ((vf w v z j c : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ c).comp
          ((continuous_apply j).comp (continuous_vf h)))
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (mv.aestronglyMeasurable.mul ((hd k j c).sub (hd₀ j c)).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_) 2
      rw [Pi.mul_apply, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        ((PiLp.norm_apply_le _ c).trans ((norm_le_pi_norm _ j).trans (hB z))) (norm_nonneg _)
    · have mv : Continuous fun z : Pos (n + 2) => (hdiv v z : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_hdiv h)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (mv.aestronglyMeasurable.mul ((hu k).sub hu₀).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_) 2
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hD z) (norm_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
  have h1 : Tendsto (fun k => ∑ j, ∑ c, ENNReal.ofReal B * eLpNorm (d k j c - d₀ j c) 2 volume)
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin (n + 2))) fun j _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun c _ =>
        ENNReal.Tendsto.const_mul (td j c) (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    simpa using this
  have h2 := ENNReal.Tendsto.const_mul tu (Or.inr (ENNReal.ofReal_ne_top (r := D)))
  simpa using h1.add h2

/-- The identity `⟨𝔇 G φ, ψ⟩ + ⟨𝔇 φ, G ψ⟩ = 0` for antisymmetric test functions. -/
theorem skew_test (hρ : 0 < ρ) (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M)
    (h : Field3 (6 * ρ) v) {φ ψ : Lab r n → Pos (n + 2) → ℂ}
    (hφ : ∀ l, IsTestFunction (φ l)) (hψ : ∀ l, IsTestFunction (ψ l)) (hφa : TailAnti φ)
    (a b ga gb : ZL r n) (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] φ l)
    (hb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] ψ l)
    (hga : ∀ l, (ga l : Pos (n + 2) → ℂ) =ᵐ[volume]
      gen w v (fun j c => partialDeriv (φ l) j c) (φ l))
    (hgb : ∀ l, (gb l : Pos (n + 2) → ℂ) =ᵐ[volume]
      gen w v (fun j c => partialDeriv (ψ l) j c) (ψ l)) :
    (inner ℂ (amp (fibT γ M) ga) b : ℂ) + inner ℂ (amp (fibT γ M) a) gb = 0 := by
  obtain ⟨t₀, ht0, hgood⟩ := exists_good h
  -- the common expansion of all components
  have comp : ∀ (χ : Lab r n → Pos (n + 2) → ℂ), (∀ l, IsTestFunction (χ l)) →
      ∀ (x gx : ZL r n), (∀ l, (x l : Pos (n + 2) → ℂ) =ᵐ[volume] χ l) →
      (∀ l, (gx l : Pos (n + 2) → ℂ) =ᵐ[volume]
        gen w v (fun j c => partialDeriv (χ l) j c) (χ l)) →
      ∃ s C : ℝ, 0 < s ∧ s ≤ t₀ ∧ ∀ (t : ℝ) (ht : |t| ≤ s), ∀ hg : Good (6 * ρ) v t,
        ‖actL hg w x - x - (t : ℂ) • gx‖ ≤ C * t ^ 2 := by
    intro χ hχ x gx hx hgx
    choose s C hs hC H using fun l => act_taylor (w := w) h (hχ l)
    have hmin : ∃ s0 : ℝ, 0 < s0 ∧ s0 ≤ t₀ ∧ ∀ l, s0 ≤ s l := by
      have : ∀ S : Finset (Lab r n), ∃ s0 : ℝ, 0 < s0 ∧ s0 ≤ t₀ ∧ ∀ l ∈ S, s0 ≤ s l := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨t₀, ht0, le_rfl, by simp⟩
        | insert l S _ ih =>
          obtain ⟨s0, p, q, hh⟩ := ih
          refine ⟨min s0 (s l), lt_min p (hs l), (min_le_left _ _).trans q, fun l' hl' => ?_⟩
          rcases Finset.mem_insert.1 hl' with rfl | hl'
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hh l' hl')
      obtain ⟨s0, p, q, hh⟩ := this Finset.univ
      exact ⟨s0, p, q, fun l => hh l (Finset.mem_univ _)⟩
    obtain ⟨s0, hs0, hs1, hs2⟩ := hmin
    refine ⟨s0, ∑ l, C l, hs0, hs1, fun t ht hg => ?_⟩
    have hl : ∀ l, ‖(actL hg w x - x - (t : ℂ) • gx) l‖ ≤ C l * t ^ 2 := by
      intro l
      rw [Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (hC l) (sq_nonneg _)) ?_
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (H l t (ht.trans (hs2 l)))
      have e : (actL hg w x - x - (t : ℂ) • gx) l
          = actL hg w x l - x l - (t : ℂ) • gx l := rfl
      rw [e]
      have h1 : act w v t (x l) =ᵐ[volume] act w v t (χ l) := by
        filter_upwards [(qmp_flow (w := w) hg).ae (hx l)] with z hz
        rw [act, act, hz]
      filter_upwards [Lp.coeFn_sub (actL hg w x l - x l) ((t : ℂ) • gx l),
        Lp.coeFn_sub (actL hg w x l) (x l), Lp.coeFn_smul (t : ℂ) (gx l),
        coe_actL (w := w) hg x l, h1, hx l, hgx l] with z u1 u2 u3 u4 u5 u6 u7
      rw [u1, Pi.sub_apply, u2, Pi.sub_apply, u3, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, u4, u5, u6, u7]
    have hsum : ∀ y : ZL r n, ‖y‖ ≤ ∑ l, ‖y l‖ := fun y => by
      rw [PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    rw [Finset.sum_mul]
    exact (hsum _).trans (Finset.sum_le_sum fun l _ => hl l)
  obtain ⟨s1, C1, hs1, hs1', H1⟩ := comp φ hφ a ga ha hga
  obtain ⟨s2, C2, hs2, -, H2⟩ := comp ψ hψ b gb hb hgb
  have hmin : ∀ t : ℝ, |t| ≤ min s1 s2 → Good (6 * ρ) v t := fun t ht =>
    hgood t (ht.trans ((min_le_left _ _).trans hs1'))
  classical
  refine skew_of_expand (amp (fibT γ M)) (C := max C1 C2) (lt_min hs1 hs2)
    (ut := fun t => if ht : |t| ≤ min s1 s2 then actL (hmin t ht) w a else a)
    (vt := fun t => if ht : |t| ≤ min s1 s2 then actL (hmin t ht) w b else b)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · rw [dite_eq_left ht]
    exact (H1 t (ht.trans (min_le_left _ _)) (hmin t ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [dite_eq_left ht]
    exact (H2 t (ht.trans (min_le_right _ _)) (hmin t ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · rw [dite_eq_left ht, dite_eq_left ht]
    have haa : TailAnti (fun l => (a l : Pos (n + 2) → ℂ)) := by
      intro π i s
      have hp := (D69N.measurePreserving_comp_perm (liftE π)).quasiMeasurePreserving
      filter_upwards [hp.ae (ha (i, s ∘ liftP π)), ha (i, s), hφa π i s] with z u1 u2 u3
      rw [u2, ← u3]
      exact u1
    rw [comm_actL hρ γ hM (hmin t ht) a haa, inner_actL]

/-- `⟨𝔇 G a, b⟩ + ⟨𝔇 a, G b⟩ = 0` for antisymmetric `H¹` functions. -/
theorem skew (hρ : 0 < ρ) (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M)
    (h : Field3 (6 * ρ) v) (u u' : Lab r n → H1Fun (n + 2)) (hu : TailAnti fun l => (u l).u)
    (hu' : TailAnti fun l => (u' l).u) (a b ga gb : ZL r n)
    (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (u l).u)
    (hb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] (u' l).u)
    (hga : ∀ l, (ga l : Pos (n + 2) → ℂ) =ᵐ[volume] gen w v (u l).d (u l).u)
    (hgb : ∀ l, (gb l : Pos (n + 2) → ℂ) =ᵐ[volume] gen w v (u' l).d (u' l).u) :
    (inner ℂ (amp (fibT γ M) ga) b : ℂ) + inner ℂ (amp (fibT γ M) a) gb = 0 := by
  obtain ⟨φ, φt, φa, φu, φd⟩ := exists_approx u hu
  obtain ⟨ψ, ψt, -, ψu, ψd⟩ := exists_approx u' hu'
  -- the approximating vectors
  have vec : ∀ (χ : ℕ → Lab r n → Pos (n + 2) → ℂ), (∀ k l, IsTestFunction (χ k l)) →
      ∃ x gx : ℕ → ZL r n, (∀ k l, (x k l : Pos (n + 2) → ℂ) =ᵐ[volume] χ k l) ∧
        ∀ k l, (gx k l : Pos (n + 2) → ℂ) =ᵐ[volume]
          gen w v (fun j c => partialDeriv (χ k l) j c) (χ k l) := by
    intro χ hχ
    have m1 : ∀ k l, MemLp (χ k l) 2 volume := fun k l => (memLp_partial (hχ k l)).1
    have m2 : ∀ k l, MemLp (gen w v (fun j c => partialDeriv (χ k l) j c) (χ k l)) 2 volume :=
      fun k l => memLp_gen h (memLp_partial (hχ k l)).2 (m1 k l)
    exact ⟨fun k => WithLp.toLp 2 fun l => (m1 k l).toLp _,
      fun k => WithLp.toLp 2 fun l => (m2 k l).toLp _,
      fun k l => (m1 k l).coeFn_toLp, fun k l => (m2 k l).coeFn_toLp⟩
  obtain ⟨x, gx, hx, hgx⟩ := vec φ φt
  obtain ⟨y, gy, hy, hgy⟩ := vec ψ ψt
  have tx : Tendsto x atTop (𝓝 a) := tendsto_ZL hx ha φu
  have ty : Tendsto y atTop (𝓝 b) := tendsto_ZL hy hb ψu
  have tgx : Tendsto gx atTop (𝓝 ga) := tendsto_ZL hgx hga fun l =>
    tendsto_gen h (fun k => (memLp_partial (φt k l)).2) (fun k => (memLp_partial (φt k l)).1)
      (u l).d_memLp (u l).u_memLp (fun j c => φd j c l) (φu l)
  have tgy : Tendsto gy atTop (𝓝 gb) := tendsto_ZL hgy hgb fun l =>
    tendsto_gen h (fun k => (memLp_partial (ψt k l)).2) (fun k => (memLp_partial (ψt k l)).1)
      (u' l).d_memLp (u' l).u_memLp (fun j c => ψd j c l) (ψu l)
  have D := (amp (r := r) (fibT γ M)).continuous
  have lim := (((D.tendsto _).comp tgx).inner (𝕜 := ℂ) ty).add
    (((D.tendsto _).comp tx).inner tgy)
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun k => ?_)
  exact (skew_test hρ γ hM h (φt k) (ψt k) (φa k) (x k) (y k) (gx k) (gy k) (hx k) (hy k)
    (hgx k) (hgy k)).symm

end Results.Wall.LiftAux
