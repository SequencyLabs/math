module

public import NextOrder.OneTheorem.Defs
public import NextOrder.Fourth.Rods.CircleTube
public import NextOrder.Det.Whole

/-!
# Integrals over cells, finite sums over eigenfunctions, the region `Ω` for small `h`
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

theorem intB {R : ℝ} {F : Pos d → ℝ} (hF : Continuous F) : IntegrableOn F (BR d R) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

theorem memB {R : ℝ} {F : Pos d → ℝ} (hF : Continuous F) :
    MemLp F 2 (volume.restrict (BR d R)) :=
  (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 (intB (hF.pow 2))

theorem norm_le_sum (x : Pos d) : ‖x‖ ≤ ∑ i, |x i| := by
  calc ‖x‖ = ‖∑ i, x i • EuclideanSpace.single i (1 : ℝ)‖ := by
        congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
    _ ≤ ∑ i, |x i| := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul]; simp)

theorem intCell {ℓ : ℝ} {F : Pos d → ℝ} (hF : Continuous F) : IntegrableOn F (centredCell d ℓ) := by
  obtain ⟨r, hr⟩ := (NextOrder.Fourth.Rods.R10.isBounded_centredCell d ℓ).subset_closedBall 0
  exact (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set hr

theorem integral_two_cells {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Pos d → ℝ} (hF : Continuous F)
    (hp : Geom.Invariant F (.periodic ℓ)) :
    ∫ x in tcell d ℓ, F x = ∫ x in centredCell d ℓ, F x := by
  have h1 := isTiling_iff_loc.1 (isTiling_statementCell (d := d) hℓ)
  have h2 := isTiling_iff_loc.1 (isTiling_centredCell (d := d) hℓ)
  have i1 : IntegrableOn F (tcell d ℓ) := by
    refine (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 (d * |ℓ|))).mono_set ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine (norm_le_sum x).trans
      ((Finset.sum_le_sum (g := fun _ => |ℓ|) fun i _ => ?_).trans (by simp))
    have h4 := hx i
    rw [abs_of_nonneg h4.1, abs_of_pos hℓ]
    exact h4.2.le
  have hsh : ∀ (G : ℝ → ℝ≥0∞) (a : Fin d → ℤ), ∀ᵐ x, G (F (x + latt ℓ a)) = G (F x) := fun G a =>
    .of_forall fun x => by
      have : F (x + latt ℓ a) = F x := hp a x
      rw [this]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (intCell hF),
    h1.setLIntegral_eq h2 (f := fun x => ENNReal.ofReal (F x)) (hsh fun t => ENNReal.ofReal t),
    h1.setLIntegral_eq h2 (f := fun x => ENNReal.ofReal (-F x)) (hsh fun t => ENNReal.ofReal (-t))]

section Mixed

variable {h ℓ : ℝ} {f : Pos d → ℝ} {V' : Pos d → ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ}
  {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}

/-- Only finitely many eigenvalues are `≤ 0`. -/
theorem Eig.exists_bound (hE : Eig ℓ h u e φ) : ∃ N : ℕ, ∀ i, N ≤ i → 0 < e i :=
  eventually_atTop.1 (hE.tendsto.eventually (eventually_gt_atTop 0))

theorem tsum_occ {N : ℕ} (hN : ∀ i, N ≤ i → 0 < e i) (hθ : Occ e θ) (a : ℕ → ℝ) :
    ∑' i, θ i * a i = ∑ i ∈ Finset.range N, θ i * a i :=
  tsum_eq_sum fun i hi => by rw [hθ.2.2 i (hN i (by simpa using hi)), zero_mul]

theorem Eig.cont_sq (hE : Eig ℓ h u e φ) (i : ℕ) : Continuous fun x => ‖φ i x‖ ^ 2 :=
  ((hE.smooth i).continuous.norm).pow 2

theorem cont_rT (hE : Eig ℓ h u e φ) (hθ : Occ e θ) (hf : Continuous f) :
    Continuous (rT h f φ θ) := by
  obtain ⟨N, hN⟩ := hE.exists_bound
  have : rT h f φ θ = fun x => h ^ d * ∑ i ∈ Finset.range N, θ i * ‖φ i x‖ ^ 2 - f x := by
    funext x; rw [rT, tsum_occ hN hθ]
  rw [this]
  have := hE.cont_sq
  fun_prop

theorem per_rT (hE : Eig ℓ h u e φ) (hf : Geom.Invariant f (.periodic ℓ)) :
    Geom.Invariant (rT h f φ θ) (.periodic ℓ) := fun k x => by
  simp only [rT, hE.per _ k x, hf k x]

/-- `∫_TT |φ_i|² = 1`. -/
theorem Eig.integral_sq (hE : Eig ℓ h u e φ) (i : ℕ) : ∫ x in tcell d ℓ, ‖φ i x‖ ^ 2 = 1 := by
  have h1 := hE.orth i i
  simp only [ite_true] at h1
  have h2 : ∀ x, conj (φ i x) * φ i x = ((‖φ i x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h2] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

theorem Eig.integral_sq' (hE : Eig ℓ h u e φ) (hℓ : 0 < ℓ) (i : ℕ) :
    ∫ x in centredCell d ℓ, ‖φ i x‖ ^ 2 = 1 := by
  rw [← integral_two_cells hℓ (hE.cont_sq i) fun k x => by rw [hE.per i k x], hE.integral_sq]

/-- The mass of `r_γ`. -/
theorem integral_rT (hE : Eig ℓ h u e φ) (hθ : Occ e θ) (hℓ : 0 < ℓ) (hf : Continuous f)
    (hfp : Geom.Invariant f (.periodic ℓ)) :
    ∫ x in centredCell d ℓ, rT h f φ θ x = h ^ d * ∑' i, θ i - ∫ x in tcell d ℓ, f x := by
  obtain ⟨N, hN⟩ := hE.exists_bound
  have e1 : ∑' i, θ i = ∑ i ∈ Finset.range N, θ i := by
    simpa using tsum_occ hN hθ fun _ => 1
  have hc := hE.cont_sq
  have i1 : IntegrableOn (fun x => h ^ d * ∑ i ∈ Finset.range N, θ i * ‖φ i x‖ ^ 2)
      (centredCell d ℓ) := intCell (by fun_prop)
  simp only [rT, tsum_occ hN hθ]
  rw [integral_sub i1 (intCell hf), integral_two_cells hℓ hf hfp, integral_const_mul,
    integral_finsetSum _ fun i _ => intCell ((hc i).const_mul _), e1]
  simp_rw [integral_const_mul, hE.integral_sq' hℓ, mul_one]

end Mixed

theorem M0_tendsto (hd : 1 ≤ d) : Tendsto (M0 d) (𝓝[>] 0) (𝓝 0) := by
  have h1 : (0 : ℝ) < 2 * d / (d + 1) := by positivity
  have := (Real.continuousAt_rpow_const 0 _ (.inr h1.le)).tendsto
  rw [Real.zero_rpow h1.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem jb_pos (x : Pos d) : 0 < jb x := Real.sqrt_pos.2 (by positivity)

theorem half_le_jb (x : Pos d) : (1 + ‖x‖) / 2 ≤ jb x := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]

theorem cont_Mr {ρ : Pos d → ℝ} (hρ : Continuous ρ) : Continuous (Mr ρ) := by
  unfold Mr jb; fun_prop

/-- For small `h` the ball `B_R` lies in `Ω`. -/
theorem ball_in_Omega (hd : 1 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (R : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ BR d R, M0 d h ≤ Mr ρ x := by
  rcases (BR d R).eq_empty_or_nonempty with h0 | h0
  · exact .of_forall fun h x hx => by rw [h0] at hx; exact hx.elim
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMinOn
    (h0.mono Metric.ball_subset_closedBall) (cont_Mr hρ.smooth.continuous).continuousOn
  have h1 : 0 < Mr ρ x₀ := mul_pos (pow_pos (jb_pos _) _) (hρ.pos _)
  filter_upwards [(M0_tendsto hd).eventually (gt_mem_nhds h1)] with h h2 x hx
  exact h2.le.trans (hx₀ (Metric.ball_subset_closedBall hx))

theorem ball_in_cell {ρ : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ} {f j : Pos d → ℝ}
    {F : Pos d → Pos d} (T : Torus ρ ε r₀ δ A h ℓ f j F) (hh : 0 < h) {R : ℝ}
    (h1 : ∀ x ∈ BR d R, M0 d h ≤ Mr ρ x) : BR d R ⊆ centredCell d ℓ := fun x hx i => by
  have h2 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  have h3 := T.inside x (by linarith [h1 x hx])
  have h4 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have h5 := T.side
  rw [abs_le] at h4
  constructor <;> linarith [h4.1, h4.2]

end NextOrder.OneTheorem.Upper
