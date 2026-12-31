import Results.Wall.Carleman.Bounds

/-! The integrand of the kinetic part, and the quantity of (7.3) (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ} (G : Good ρ r₀ δ) (τ : ℝ) (W : Lab r n → H2Fun (n + 2))

/-- The last coefficient of `kinI`, written with the functions themselves. -/
def K3 (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  ∑ j, ∑ a, pd (fun y => carG j y * pd (dvg (carX ρ)) j a y) j a z

/-- The kinetic integrand in terms of `carG` and `carX` on the region. -/
theorem kin_loc {z : Pos (n + 2)} (h : InU ρ r₀ δ z) (l : Lab r n) :
    kinI G τ W l z
      = 4 * (∑ j, ∑ a, ∑ k, ∑ b, carG j z * pd (fun y => carX ρ y k b) j a z
          * (starRingEnd ℂ ((wE G τ W l).d j a z) * (wE G τ W l).d k b z).re)
        - 2 * (∑ j, ∑ a, fderiv ℝ (carG j) z (carX ρ z) * ‖(wE G τ W l).d j a z‖ ^ 2)
        - (∑ j, ∑ a, pd (fun y => Gg j y * pd (dvg (Xg ρ r₀ δ)) j a y) j a z)
          * ‖(wE G τ W l).u z‖ ^ 2
      ∧ ∑ j, ∑ a, pd (fun y => Gg j y * pd (dvg (Xg ρ r₀ δ)) j a y) j a z = K3 ρ z := by
  have h1 : ∀ (j : Fin (n + 2)) (a : Fin 3) (k : Fin (n + 2)) (b : Fin 3),
      pd (fun y => Xg ρ r₀ δ y k b) j a z = pd (fun y => carX ρ y k b) j a z := by
    intro j a k b
    refine pd_congr ?_
    filter_upwards [Xg_ev G h] with y hy
    rw [hy]
  have h2 : ∀ j : Fin (n + 2), fderiv ℝ (Gg j) z = fderiv ℝ (carG j) z := fun j =>
    (Gg_ev G h j).fderiv_eq
  have h3 : Xg ρ r₀ δ z = carX ρ z := Xg_eq G h
  have h4 : ∑ j, ∑ a, pd (fun y => Gg j y * pd (dvg (Xg ρ r₀ δ)) j a y) j a z = K3 ρ z := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => pd_congr ?_
    filter_upwards [U_nhds G h] with y hy
    have hy' := InU.of_mem hy
    have e : (dvg (Xg ρ r₀ δ) : Pos (n + 2) → ℝ) =ᶠ[𝓝 y] dvg (carX ρ) := by
      filter_upwards [U_nhds G hy'] with x hx
      unfold dvg
      rw [(Xg_ev G (InU.of_mem hx)).fderiv_eq]
    rw [Gg_eq G hy', pd_congr e]
  refine ⟨?_, h4⟩
  unfold kinI
  simp only [h1, h2, h3, Gg_eq G h]

/-- The kinetic integrand is integrable. -/
theorem kinI_int (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun) (M : ℝ)
    (hM : ∀ z ∈ Sset ρ r₀ δ n, |K3 ρ z| ≤ M) (l : Lab r n) : Integrable (kinI G τ W l) := by
  set w := wE G τ W l with hw
  have hd : ∀ j a, Integrable fun z => ‖w.d j a z‖ ^ 2 := fun j a => int_sq (w.d_memLp j a)
  have i1 : Integrable fun z => ∑ j, ∑ a, ∑ k, ∑ b, Gg j z * pd (fun y => Xg ρ r₀ δ y k b) j a z
      * (starRingEnd ℂ (w.d j a z) * w.d k b z).re := by
    refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => ?_
    have hX : SmoothBdd fun y : Pos (n + 2) => Xg ρ r₀ δ y k b :=
      sb_comp (g := (EuclideanSpace.proj (𝕜 := ℝ) b).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) k))
        ((EuclideanSpace.proj (𝕜 := ℝ) b).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) k)).contDiff
        (Xg_sb G)
    obtain ⟨C, -, hC⟩ := pd_bdd hX
    obtain ⟨D, hD⟩ := sb_bound (Gg_sb (n := n) j)
    have h : Integrable fun z => (starRingEnd ℂ (w.d j a z) * w.d k b z).re :=
      ((w.d_memLp j a).star.integrable_mul (w.d_memLp k b)).re
    refine h.bdd_mul (c := D * C) ((Gg_sb j).1.continuous.aestronglyMeasurable.mul
      (meas_pd _ j a).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (hD z) (hC j a z) (norm_nonneg _) ((norm_nonneg _).trans (hD z))
  have i2 : Integrable fun z => ∑ j, ∑ a, fderiv ℝ (Gg j) z (Xg ρ r₀ δ z) * ‖w.d j a z‖ ^ 2 := by
    refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => ?_
    obtain ⟨C, hC⟩ := sb_fderiv (Gg_sb (n := n) j)
    obtain ⟨D, hD⟩ := sb_bound (Xg_sb (n := n) G)
    refine (hd j a).bdd_mul (c := C * D)
      (meas_fderiv_apply _ (Xg_sb G).1.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    exact ((fderiv ℝ _ z).le_opNorm _).trans
      (mul_le_mul (hC z) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hC z)))
  have i3 : Integrable fun z => (∑ j, ∑ a, pd (fun y => Gg j y * pd (dvg (Xg ρ r₀ δ)) j a y) j a z)
      * ‖w.u z‖ ^ 2 := by
    have hm : Measurable fun z : Pos (n + 2) => ∑ j : Fin (n + 2), ∑ a : Fin 3,
        pd (fun y : Pos (n + 2) => Gg j y
          * pd (dvg (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2))) j a y) j a z :=
      Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun a _ => meas_pd _ j a
    refine int_of_le (u := w.u) w.u_memLp (hm.aestronglyMeasurable.mul
      (w.u_memLp.aestronglyMeasurable.norm.pow 2)) M (Eventually.of_forall fun z => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w.u z‖)]
    by_cases hz : z ∈ Sset ρ r₀ δ n
    · rw [(kin_loc G τ W (InU.of_mem (S_sub_U G hz)) l).2]
      exact mul_le_mul_of_nonneg_right (hM z hz) (sq_nonneg _)
    · have h0 : w.u z = 0 := by
        have hu : (W l).u z = 0 := hs l z hz
        rw [hw, wE_u, hu, mul_zero]
      simp [h0]
  have e : kinI G τ W l = fun z =>
      4 * (∑ j, ∑ a, ∑ k, ∑ b, Gg j z * pd (fun y => Xg ρ r₀ δ y k b) j a z
          * (starRingEnd ℂ (w.d j a z) * w.d k b z).re)
        - 2 * (∑ j, ∑ a, fderiv ℝ (Gg j) z (Xg ρ r₀ δ z) * ‖w.d j a z‖ ^ 2)
        - (∑ j, ∑ a, pd (fun y => Gg j y * pd (dvg (Xg ρ r₀ δ)) j a y) j a z)
          * ‖w.u z‖ ^ 2 := rfl
  rw [e]
  exact ((i1.const_mul 4).sub (i2.const_mul 2)).sub i3

/-! ### The quantity bounded by `q` -/

/-- `|∇_c h|² + Σ_D |∇_{y} h|² + 𝗇²|h|²`. -/
def nD (R : ℝ) (h : H1Fun (n + 2)) (z : Pos (n + 2)) : ℝ :=
  (∑ j : Fin (n + 1), near R z j * ∑ a, ‖h.d j.succ a z‖ ^ 2) + nn R z ^ 2 * ‖h.u z‖ ^ 2

/-- The near indicator is measurable. -/
theorem meas_near (R : ℝ) (j : Fin (n + 1)) : Measurable fun z : Pos (n + 2) => near R z j := by
  refine Fin.cases ?_ (fun b => ?_) j
  · exact measurable_const
  · exact (measurable_const.indicator (Metric.isOpen_ball.measurableSet)).comp
      (measurable_pi_apply (b.succ.succ : Fin (n + 2)))

/-- The near indicator is at most one. -/
theorem near_le_one (R : ℝ) (z : Pos (n + 2)) (j : Fin (n + 1)) : near R z j ≤ 1 := by
  refine Fin.cases ?_ (fun b => ?_) j
  · exact le_rfl
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) _

/-- `nn` written with the near indicators. -/
theorem nn_eq (R : ℝ) (z : Pos (n + 2)) :
    nn R z = 1 + ∑ i : Fin n, (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z i) :=
  rfl

/-- `nn` is measurable. -/
theorem meas_nn (R : ℝ) : Measurable (nn R : Pos (n + 2) → ℝ) := by
  have e : (nn R : Pos (n + 2) → ℝ) = fun z => 1 + ∑ i : Fin n,
      (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z i) := rfl
  rw [e]
  refine Measurable.const_add ?_ 1
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_const.indicator (Metric.isOpen_ball.measurableSet)).comp
    (measurable_pi_apply (i.succ.succ : Fin (n + 2)))

/-- `nn` is at least one. -/
theorem one_le_nn (R : ℝ) (z : Pos (n + 2)) : 1 ≤ nn R z := by
  rw [nn_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- `nn` is at most `1 + n`. -/
theorem nn_le (R : ℝ) (z : Pos (n + 2)) : nn R z ≤ 1 + n := by
  rw [nn_eq]
  have : ∑ i : Fin n, (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z i)
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  simpa using this

/-- `nn` grows with the radius. -/
theorem nn_mono {s t : ℝ} (h : s ≤ t) (z : Pos (n + 2)) : nn s z ≤ nn t z := by
  rw [nn_eq, nn_eq]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  exact Set.indicator_le_indicator_of_subset (Metric.ball_subset_ball h)
    (fun _ => zero_le_one) _

/-- Near-weighted squares of derivatives are integrable. -/
theorem near_int (R : ℝ) (h : H1Fun (n + 2)) (j : Fin (n + 1)) (a : Fin 3) :
    Integrable fun z => near R z j * ‖h.d j.succ a z‖ ^ 2 :=
  (int_sq (h.d_memLp j.succ a)).bdd_mul (c := 1) (meas_near R j).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (near_nonneg _ _ _)]
      exact near_le_one _ _ _)

/-- `nn²|h|²` is integrable. -/
theorem nnu_int (R : ℝ) (h : H1Fun (n + 2)) :
    Integrable fun z => nn R z ^ 2 * ‖h.u z‖ ^ 2 :=
  (int_sq h.u_memLp).bdd_mul (c := (1 + n) ^ 2) ((meas_nn R).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (zero_le_one.trans (one_le_nn R z)) (nn_le R z) 2)

/-- The integrand `nD` is integrable. -/
theorem nD_int (R : ℝ) (h : H1Fun (n + 2)) : Integrable (nD R h) := by
  have i1 : ∀ j : Fin (n + 1), Integrable fun z => near R z j * ∑ a, ‖h.d j.succ a z‖ ^ 2 := by
    intro j
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => near_int R h j a
  have i2 : Integrable fun z => ∑ j : Fin (n + 1), near R z j * ∑ a, ‖h.d j.succ a z‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => i1 j
  exact i2.add (nnu_int R h)

/-- The norm `nrm` is the integral of `nD`. -/
theorem nrm_eq (R : ℝ) (h : Lab r n → H1Fun (n + 2)) (ha : TailAnti fun l => (h l).u) :
    (zs h ha).nrm R = ∑ l, ∫ z, nD R (h l) z := by
  unfold ZState.nrm nD
  refine Finset.sum_congr rfl fun l _ => ?_
  have i1 : ∀ j : Fin (n + 1), Integrable fun z => near R z j * ∑ a, ‖(h l).d j.succ a z‖ ^ 2 := by
    intro j
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => near_int R (h l) j a
  have i2 : Integrable fun z => ∑ j : Fin (n + 1), near R z j * ∑ a, ‖(h l).d j.succ a z‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => i1 j
  rw [integral_add i2 (nnu_int R (h l)), integral_finsetSum _ fun j _ => i1 j]
  congr 1
  have e : ∀ j : Fin (n + 1), ∫ z, near R z j * ∑ a, ‖(h l).d j.succ a z‖ ^ 2
      = ∑ a, ∫ z, near R z j * ‖(h l).d j.succ a z‖ ^ 2 := by
    intro j
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ fun a _ => near_int R (h l) j a
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succ]
  have h0 : ∀ z : Pos (n + 2), near R z (0 : Fin (n + 1)) = 1 := fun _ => rfl
  simp only [h0, one_mul]
  rfl

end Results.Wall.Carl
