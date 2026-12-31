import Results.Wall.Hole.Laplacian

/-! Package A25, part 7: few electrons near the minimizing place. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.Hole

/-! ### The kernel of the ball of radius 4 -/

/-- The kernel of the mean value formula on the ball of radius `4`. -/
def ker (x : E3) : ℝ :=
  1 / (4 * Real.pi * ‖x‖) - (3 * 4 ^ 2 - ‖x‖ ^ 2) / (8 * Real.pi * 4 ^ 3)

/-- A lower bound of the kernel in the ball of radius `3`. -/
def ker3 : ℝ := 11 / (1536 * Real.pi)

/-- `ker3` is positive. -/
theorem ker3_pos : 0 < ker3 := by
  unfold ker3
  have := Real.pi_pos
  positivity

/-- The kernel as a rational function of the norm. -/
theorem ker_eq {x : E3} (hx : x ≠ 0) :
    ker x = (‖x‖ ^ 3 - 48 * ‖x‖ + 128) / (512 * Real.pi * ‖x‖) := by
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  have := Real.pi_pos
  unfold ker
  field_simp
  ring

/-- The kernel is nonnegative in the ball. -/
theorem ker_nonneg {x : E3} (hx : x ≠ 0) : 0 ≤ ker x := by
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  have := Real.pi_pos
  rw [ker_eq hx]
  refine div_nonneg ?_ (by positivity)
  have e : ‖x‖ ^ 3 - 48 * ‖x‖ + 128 = (‖x‖ - 4) ^ 2 * (‖x‖ + 8) := by ring
  rw [e]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- The kernel is at least `ker3` in the ball of radius `3`. -/
theorem ker3_le {x : E3} (hx : x ≠ 0) (h3 : ‖x‖ ≤ 3) : ker3 ≤ ker x := by
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  have := Real.pi_pos
  rw [ker_eq hx, ker3, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (3 - ‖x‖) * (128 / 3 - 3 * ‖x‖ - ‖x‖ ^ 2) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith
  have h2 := mul_nonneg Real.pi_pos.le h1
  nlinarith

/-- The kernel is integrable on the ball. -/
theorem integrableOn_ker : IntegrableOn ker (ball (0 : E3) 4) := by
  have h1 : IntegrableOn (fun x : E3 => 1 / (4 * Real.pi * ‖x‖)) (ball (0 : E3) 4) := by
    have h := (Sm.locInt_inv.integrableOn_isCompact (isCompact_closedBall (0 : E3) 4)).mono_set
      ball_subset_closedBall
    refine (h.const_mul (1 / (4 * Real.pi))).congr (.of_forall fun x => ?_)
    simp only
    rw [div_mul_div_comm, one_mul]
  have h2 : IntegrableOn (fun x : E3 => (3 * 4 ^ 2 - ‖x‖ ^ 2) / (8 * Real.pi * 4 ^ 3))
      (ball (0 : E3) 4) :=
    ((by fun_prop : Continuous fun x : E3 => (3 * 4 ^ 2 - ‖x‖ ^ 2) / (8 * Real.pi * 4 ^ 3)
      ).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 4)).mono_set
        ball_subset_closedBall
  exact h1.sub h2

/-! ### Few electrons near `z₀` -/

/-- The integral of the smeared density over a ball of radius `3` counts the electrons in the
ball of radius `2`. -/
theorem count_le (σ : Smear) (z₀ : E3) {n : ℕ} (ψ : Wavefn n)
    (hψ : ∀ s, MemLp (ψ s) 2 volume) :
    IntegrableOn (fun z => avg (fun x => ∑ i, σ.s (z - x i)) ψ) (ball z₀ 3) ∧
      avg (cnt (ball z₀ 2)) ψ ≤ ∫ z in ball z₀ 3, avg (fun x => ∑ i, σ.s (z - x i)) ψ := by
  have hs := σ.s_props.1.continuous
  have hs0 := σ.s_props.2.1
  obtain ⟨M, hM⟩ := hs.bounded_above_of_compact_support (compact_s σ)
  have hρ : ∀ s, Integrable fun x => ‖ψ s x‖ ^ 2 := fun s =>
    (memLp_two_iff_integrable_sq_norm (hψ s).aestronglyMeasurable).1 (hψ s)
  have hfin : IsFiniteMeasure (volume.restrict (ball z₀ 3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h2 : ∀ (s : Spin n) (i : Fin n), Integrable (fun p : E3 × Pos n =>
      σ.s (p.1 - p.2 i) * ‖ψ s p.2‖ ^ 2) ((volume.restrict (ball z₀ 3)).prod volume) := by
    intro s i
    have hd := (integrable_const (μ := volume.restrict (ball z₀ 3)) M).mul_prod (hρ s)
    refine hd.mono' ?_ (.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.mul ?_ (hρ s).aestronglyMeasurable.comp_snd
      exact (hs.measurable.comp (measurable_fst.sub
        ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖ψ s p.2‖)]
      exact mul_le_mul_of_nonneg_right (hM _) (sq_nonneg _)
  have e : ∀ z, avg (fun x => ∑ i, σ.s (z - x i)) ψ
      = ∑ s, ∑ i, ∫ x, σ.s (z - x i) * ‖ψ s x‖ ^ 2 := by
    intro z
    unfold avg
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.sum_mul]
    refine integral_finsetSum _ fun i _ => ?_
    refine (hρ s).bdd_mul (c := M) ?_ (.of_forall fun x => hM _)
    exact (hs.measurable.comp
      (measurable_const.sub (measurable_pi_apply i))).aestronglyMeasurable
  have i1 : ∀ (s : Spin n) (i : Fin n),
      IntegrableOn (fun z => ∫ x, σ.s (z - x i) * ‖ψ s x‖ ^ 2) (ball z₀ 3) :=
    fun s i => (h2 s i).integral_prod_left
  refine ⟨?_, ?_⟩
  · simp only [e]
    exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => i1 s i
  simp only [e]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => i1 s i]
  unfold avg cnt
  refine Finset.sum_le_sum fun s _ => ?_
  rw [integral_finsetSum _ fun i _ => i1 s i]
  have iι : ∀ i : Fin n, Integrable fun x : Pos n =>
      (ball z₀ 2).indicator (fun _ => (1 : ℝ)) (x i) * ‖ψ s x‖ ^ 2 := by
    intro i
    refine (hρ s).bdd_mul (c := 1) ?_ (.of_forall fun x => ?_)
    · exact ((measurable_const.indicator measurableSet_ball).comp
        (measurable_pi_apply i)).aestronglyMeasurable
    · by_cases h : x i ∈ ball z₀ 2
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => iι i]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsw := integral_integral_swap (f := fun z (x : Pos n) => σ.s (z - x i) * ‖ψ s x‖ ^ 2)
    (h2 s i)
  rw [hsw]
  refine integral_mono (iι i) (h2 s i).integral_prod_right fun x => ?_
  simp only
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases h : x i ∈ ball z₀ 2
  swap
  · rw [indicator_of_notMem h]
    exact integral_nonneg fun z => hs0 _
  rw [indicator_of_mem h]
  have h1 : ∫ z in ball z₀ 3, σ.s (z - x i) = ∫ z, σ.s (z - x i) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    refine σ.s_props.2.2.2.1 _ ?_
    rw [mem_ball, not_lt] at hz
    have hx := mem_ball.1 h
    have h3 := dist_triangle z (x i) z₀
    rw [dist_eq_norm z (x i)] at h3
    linarith [σ.η1]
  rw [h1, integral_sub_right_eq_self σ.s (x i), σ.s_props.2.2.1]

/-- Few electrons near `z₀`. -/
theorem few (P : Par) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : Adm P) (n : ℕ) (z₀ : E3) (J : ℝ),
    (∀ (z : E3) (Φ : H1State n), J * Φ.normSq ≤ (A.hamAt z n).en Φ) →
    ∀ w : H1State n, w.normSq = 1 → (A.hamAt z₀ n).en w - J ≤ 1 →
      avg (cnt (ball z₀ 2)) w.ψ ≤ B := by
  obtain ⟨C, hC, hlap⟩ := laplacian_hamAt' P
  have hpi := Real.pi_pos
  have hk3 := ker3_pos
  set K : ℝ := ∫ x in ball (0 : E3) 4, ker x with hK
  have h00 : ∀ᵐ u : E3, u ≠ 0 := by
    rw [ae_iff]
    simp
  have hK0 : 0 ≤ K := by
    refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [h00] with x hx using ker_nonneg hx
  refine ⟨(1 + C * K) / (4 * Real.pi * ker3), by positivity, fun A n z₀ J hJ w hw hQ0 => ?_⟩
  set Q : E3 → ℝ := fun z => (A.hamAt z n).en w - J with hQ
  obtain ⟨hF2, hFl⟩ := hlap A n w
  have hQ2 : ContDiff ℝ 2 Q := hF2.sub contDiff_const
  have hQnn : ∀ z, 0 ≤ Q z := fun z => by
    have := hJ z w
    rw [hw, mul_one] at this
    simp only [hQ]
    linarith
  set S : E3 → ℝ := fun z => avg (fun x => ∑ i, P.σ.s (z - x i)) w.ψ with hS
  have hQl : ∀ z, Laplacian.laplacian Q z ≤ C - 4 * Real.pi * S z := by
    intro z
    have h1 : HasLap (fun z => (A.hamAt z n).en w)
        (Laplacian.laplacian fun z => (A.hamAt z n).en w) := ⟨hF2, fun _ => rfl⟩
    have h2 := (h1.add (HasLap.const (-J))).2 z
    have e : (fun z => (A.hamAt z n).en w + -J) = Q := by
      funext z
      simp only [hQ, sub_eq_add_neg]
    simp only [add_zero] at h2
    rw [e] at h2
    rw [h2]
    have h3 := hFl z
    rwa [hw, mul_one] at h3
  have hSnn : ∀ z, 0 ≤ S z := fun z => by
    refine Finset.sum_nonneg fun s _ => integral_nonneg fun x => mul_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_nonneg fun i _ => P.σ.s_props.2.1 _
  have mean := ball_mean' hQ2 z₀ (R := 4) (by norm_num)
  have h0 : 0 ≤ ∫ z in ball z₀ 4, Q z := integral_nonneg fun z => hQnn z
  rw [mean] at h0
  have h1 : 0 ≤ Q z₀ + ∫ z in ball z₀ 4, ker (z - z₀) * Laplacian.laplacian Q z := by
    have h := nonneg_of_mul_nonneg_right h0 (by positivity)
    exact h
  have ik : IntegrableOn (fun z => ker (z - z₀)) (ball z₀ 4) := by
    have h := (integrable_indicator_iff measurableSet_ball).2 integrableOn_ker
    refine (integrable_indicator_iff measurableSet_ball).1 ((h.comp_sub_right z₀).congr
      (.of_forall fun z => ?_))
    have hm : z - z₀ ∈ ball (0 : E3) 4 ↔ z ∈ ball z₀ 4 := by
      rw [mem_ball_zero_iff, mem_ball_iff_norm]
    by_cases hz : z ∈ ball z₀ 4
    · simp only [indicator_of_mem hz, indicator_of_mem (hm.2 hz)]
    · simp only [indicator_of_notMem hz, indicator_of_notMem (mt hm.1 hz)]
  have eK : ∫ z in ball z₀ 4, ker (z - z₀) = K := by
    rw [setIntegral_shift]
    simp only [add_sub_cancel_left]
    rfl
  -- the smeared density
  obtain ⟨iS, hcount⟩ := count_le P.σ z₀ w.ψ w.ψ_memLp
  have hlc := continuous_laplacian hQ2
  have ikl : IntegrableOn (fun z => ker (z - z₀) * Laplacian.laplacian Q z) (ball z₀ 4) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ 4).exists_bound_of_continuousOn hlc.continuousOn
    refine Integrable.mul_bdd (c := M) ik hlc.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_ball).2
      (.of_forall fun z hz => hM z (ball_subset_closedBall hz))
  have ikc : IntegrableOn (fun z => C * ker (z - z₀)) (ball z₀ 4) := ik.const_mul C
  set g : E3 → ℝ := fun z => (ball z₀ 3).indicator (fun z => 4 * Real.pi * ker3 * S z) z
    with hg
  have ig : IntegrableOn g (ball z₀ 4) :=
    (((integrable_indicator_iff measurableSet_ball).2 iS).const_mul
      (4 * Real.pi * ker3)).integrableOn.congr (.of_forall fun z => by
        by_cases hz : z ∈ ball z₀ 3
        · simp only [hg, indicator_of_mem hz, hS]
        · simp only [hg, indicator_of_notMem hz, mul_zero])
  have h2 : ∫ z in ball z₀ 4, ker (z - z₀) * Laplacian.laplacian Q z
      ≤ ∫ z in ball z₀ 4, (C * ker (z - z₀) - g z) := by
    refine integral_mono_ae ikl (ikc.sub ig) (ae_restrict_of_ae ?_)
    have hne : ∀ᵐ z : E3, z ≠ z₀ := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with z hz
    have hz' : z - z₀ ≠ 0 := sub_ne_zero.2 hz
    have hk := ker_nonneg hz'
    have h3 := mul_le_mul_of_nonneg_left (hQl z) hk
    have h4 : g z ≤ 4 * Real.pi * S z * ker (z - z₀) := by
      by_cases hz3 : z ∈ ball z₀ 3
      · simp only [hg, indicator_of_mem hz3]
        have h5 : ker3 ≤ ker (z - z₀) := ker3_le hz' (mem_ball_iff_norm.1 hz3).le
        have h6 := mul_le_mul_of_nonneg_left h5
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (hSnn z))
        linarith
      · simp only [hg, indicator_of_notMem hz3]
        exact mul_nonneg (mul_nonneg (by positivity) (hSnn z)) hk
    linarith
  have h3 : ∫ z in ball z₀ 4, g z = 4 * Real.pi * ker3 * ∫ z in ball z₀ 3, S z := by
    simp only [hg]
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_right.2 (ball_subset_ball (by norm_num)), integral_const_mul]
  rw [integral_sub ikc ig, integral_const_mul, eK, h3] at h2
  have h4 : 4 * Real.pi * ker3 * avg (cnt (ball z₀ 2)) w.ψ
      ≤ 4 * Real.pi * ker3 * ∫ z in ball z₀ 3, S z :=
    mul_le_mul_of_nonneg_left hcount (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have h5 : Q z₀ ≤ 1 := hQ0
  linarith

end Results.Wall.Hole
