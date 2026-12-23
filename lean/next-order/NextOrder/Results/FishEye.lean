module

public import NextOrder.Results.Consequences
public import NextOrder.Stub.C2
public import NextOrder.Stub.X14
public import NextOrder.Stub.X16
public import NextOrder.Stub.X17

/-!
# Theorems 1.3, 1.4, 8.5, 8.6 and 10.1
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

/-- `((c·u)/L₀)^{2/d}`. -/
theorem potential_mul_rpow {u : Pos d → ℝ} (hu : ∀ x, 0 < u x) {c : ℝ} (hc : 0 < c)
    (x : Pos d) : potential (fun x => c * u x) x =
      (c / L0 d) ^ (2 / d : ℝ) * u x ^ (2 / d : ℝ) := by
  rw [potential, mul_div_right_comm, Real.mul_rpow (div_pos hc (Dyn.L0_pos d)).le (hu x).le]

theorem potential_gauss (a : ℝ) : potential (gaussDensity d a) =
    fun x => (1 / L0 d) ^ (2 / d : ℝ) * Real.exp (-(a * (2 / d)) * ‖x‖ ^ 2) := by
  funext x
  have := potential_mul_rpow (u := gaussDensity d a) (fun x => Real.exp_pos _) one_pos x
  simp only [one_mul] at this
  change potential (fun x => gaussDensity d a x) x = _
  rw [this, gaussDensity, ← Real.exp_mul]; congr 2; ring

theorem powerDensity_pos (s : ℝ) (x : Pos d) : 0 < powerDensity d s x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem potential_power (s : ℝ) {c : ℝ} (hc : 0 < c) :
    potential (fun x : Pos d => c * powerDensity d s x) =
      fun x => (c / L0 d) ^ (2 / d : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(s * (2 / d))) := by
  funext x
  rw [potential_mul_rpow (powerDensity_pos s) hc, powerDensity, ← Real.rpow_mul (by positivity)]
  congr 2; ring

/-- **Theorem 8.5.** -/
theorem gaussianAndPower : GaussianAndPower := fun d hd => by
  have hd0 : (0 : ℝ) < d := by positivity
  have hL : 0 < (1 / L0 d) ^ (2 / d : ℝ) :=
    Real.rpow_pos_of_pos (by have := Dyn.L0_pos d; positivity) _
  refine ⟨fun a ha => expectedTerm_of_null hd (inClass_gauss hd ha) ?_, fun s hs hs' =>
    expectedTerm_of_null hd (inClass_power hd hs) ?_⟩
  · rw [potential_gauss]
    exact Ex.null_gauss hd hL (by positivity)
  · have e := potential_power (d := d) s one_pos
    simp only [one_mul] at e
    change liouville .whole (potential fun x => powerDensity d s x)
      (closedPts (potential fun x => powerDensity d s x)) = 0
    rw [e]
    refine Ex.null_power hd hL ?_ fun h => hs' ?_
    · rw [mul_div_assoc', lt_div_iff₀ hd0]; linarith
    · field_simp at h; linarith

theorem fishEye_eq_mult (d : ℕ) : fishEye d = mult (2 ^ d * L0 d) (powerDensity d d) := rfl

theorem inClass_fishEye (hd : 2 ≤ d) : InClass .whole (fishEye d) := by
  have : (d : ℝ) / 2 < d := by
    have : (0 : ℝ) < d := by positivity
    linarith
  exact (inClass_power hd this).mult (mul_pos (by positivity) (Dyn.L0_pos d))

/-- The potential of the fish-eye density. -/
theorem potential_fishEye (hd : 1 ≤ d) : potential (fishEye d) = fishW d := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hL := Dyn.L0_pos d
  change potential (fun x : Pos d => 2 ^ d * L0 d * powerDensity d d x) = _
  rw [potential_power _ (mul_pos (by positivity) hL)]
  funext x
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [mul_div_cancel_right₀ _ hL.ne', ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, fishW,
    mul_div_cancel₀ _ hd0, Real.rpow_neg h1.le]
  norm_num [div_eq_mul_inv]

theorem cutFishEye_pos (d : ℕ) (R : ℝ) (x : Pos d) : 0 < cutFishEye d R x :=
  mul_pos (mul_pos (mul_pos (by positivity) (Dyn.L0_pos d)) (powerDensity_pos _ x)) (Real.exp_pos _)

theorem inClass_cutFishEye (hd : 2 ≤ d) {R : ℝ} (hR : 1 ≤ R) : InClass .whole (cutFishEye d R) := by
  obtain ⟨h1, h2, -, ⟨c₁, c₂, a, b, -, h3, -, h4, h5⟩, -⟩ := cutDensityDecay d hd R hR
  refine ⟨h1, h2, ⟨c₂, fun x => (h5 x).2.trans ?_⟩,
    (isH1Density_cutFishEye hd (by linarith)).sqrt_memH1⟩
  have : Real.exp (-b * ‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x‖])
  nlinarith

/-- The potential of `ρ_R`. -/
theorem potential_cutFishEye (hd : 1 ≤ d) (R : ℝ) : potential (cutFishEye d R) = fishWR d R := by
  funext x
  have h1 := congrFun (potential_fishEye hd) x
  have h0 : 0 < fishEye d x :=
    mul_pos (mul_pos (by positivity) (Dyn.L0_pos d)) (powerDensity_pos _ x)
  rw [potential, cutFishEye, mul_div_right_comm, Real.mul_rpow (div_pos h0 (Dyn.L0_pos d)).le
    (Real.exp_pos _).le, fishWR, ← h1, potential, ← Real.exp_mul]
  congr 2; ring

/-- `N` and `cN` give the same limit points. -/
theorem mapClusterPt_comp_mul {q : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (x : ℝ) :
    MapClusterPt x atTop (fun N => q (c * N)) ↔ MapClusterPt x atTop q := by
  have h1 : Tendsto (fun N : ℝ => c * N) atTop atTop := tendsto_id.const_mul_atTop hc
  have h2 : Tendsto (fun N : ℝ => c⁻¹ * N) atTop atTop := tendsto_id.const_mul_atTop (inv_pos.2 hc)
  refine ⟨fun h => .of_comp (φ := fun N => c * N) h1 h, fun h =>
    .of_comp (φ := fun N => c⁻¹ * N) h2 ?_⟩
  refine h.congrFun (.of_forall fun N => ?_)
  simp only [Function.comp, mul_inv_cancel_left₀ hc.ne']

theorem setOf_mapClusterPt_ratioMult (hd : 2 ≤ d) (hρ : InClass g ρ) :
    {L : ℝ | MapClusterPt L atTop (ratioMult g ρ)} = LimitPoints g ρ := by
  ext L
  refine Filter.EventuallyEq.mapClusterPt_iff ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact ((scalingRelations d hd g ρ (.inr hρ) N hN).2.2.2.1).symm

/-- From one phase and the weight to the interval. -/
theorem limitPoints_fish (hd : 2 ≤ d) (hρ : InClass .whole ρ) {θ : ℝ} (hθ : 0 < θ)
    (h1 : ∃ μ₀ : ℕ, ∀ᵐ z ∂liouville .whole (potential ρ), z ∈ closedPts (potential ρ) →
      action (potential ρ) z = 2 * Real.pi ∧ signExp (potential ρ) z = μ₀)
    (h2 : orbitWeight .whole (potential ρ) = 12 * qCoeff d * θ * energyP .whole ρ) :
    LimitPoints .whole ρ =
      Icc (expectedCoeff d - qCoeff d * θ / 2) (expectedCoeff d + qCoeff d * θ) := by
  have hA := hρ.adm hd
  have hP := energyP_pos hρ (hρ.exists_ne (by omega))
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < qCoeff d := by
    unfold qCoeff
    have : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  obtain ⟨μ₀, hμ⟩ := h1
  rw [onePhase d hd .whole ρ hρ ((Dyn.orbitWeight_pos_iff hd hA).1 (by rw [h2]; positivity))
    ⟨2 * Real.pi, μ₀, hμ⟩, h2]
  have e1 : 12 * qCoeff d * θ * energyP .whole ρ / (24 * energyP .whole ρ) = qCoeff d * θ / 2 := by
    rw [mul_div_mul_right _ _ hP.ne']; ring
  have e2 : 12 * qCoeff d * θ * energyP .whole ρ / (12 * energyP .whole ρ) = qCoeff d * θ := by
    rw [mul_div_mul_right _ _ hP.ne']; ring
  rw [e1, e2]

/-- **Theorem 8.6.** -/
theorem fishEyeFamilies : FishEyeFamilies := fun d hd => by
  have hρ := inClass_fishEye hd
  have hP := energyP_pos hρ (hρ.exists_ne (by omega))
  have e := potential_fishEye (d := d) (by omega)
  refine ⟨?_, fun R hR => ?_, ?_⟩
  · rw [setOf_mapClusterPt_ratioMult hd hρ, limitPoints_fish hd hρ one_pos
      (by rw [e]; exact (Ex.fish_onePhase hd).1)
      (by rw [e, mul_one]; exact (Ex.fish_onePhase hd).2)]
    simp only [mul_one]
  · have hρR := inClass_cutFishEye hd hR.le
    have hPR := energyP_pos hρR (hρR.exists_ne (by omega))
    have eR := potential_cutFishEye (d := d) (by omega) R
    have hθ : 0 < thetaCoeff d R := by
      have h1 : 0 ≤ 2 * R / (1 + R ^ 2) := by positivity
      have h2 : 2 * R / (1 + R ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (R - 1)]
      have h3 : (2 * R / (1 + R ^ 2)) ^ (d + 2) < 1 := pow_lt_one₀ h1 h2 (by omega)
      have h4 : 0 < 1 - (2 * R / (1 + R ^ 2)) ^ (d + 2) := by linarith
      unfold thetaCoeff; positivity
    rw [setOf_mapClusterPt_ratioMult hd hρR, limitPoints_fish hd hρR hθ
      (by rw [eR]; exact (Ex.fishR_onePhase hd hR).1) ?_]
    rw [eR, (Ex.fishR_onePhase hd hR).2, thetaCoeff]
    field_simp
  · have h1 : Tendsto (fun R : ℝ => 2 * R / (1 + R ^ 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℝ => 2 / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_gt_atTop 0] with R hR; positivity
      · filter_upwards [eventually_gt_atTop 0] with R hR
        rw [div_le_div_iff₀ (by positivity) hR]; nlinarith
    have h3 := ((h1.pow (d + 2)).const_sub 1).mul
      ((tendsto_const_nhds (x := energyP .whole (fishEye d))).div (tendsto_energyP_cutFishEye hd)
        hP.ne')
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, div_self hP.ne', mul_one] at h3
    exact h3

/-- **Theorem 1.3.** -/
theorem fishEyeLimitPoints : FishEyeLimitPoints := fun d hd => by
  have hc : 0 < 2 ^ d * L0 d := mul_pos (by positivity) (Dyn.L0_pos d)
  have hρ : InClass .whole (powerDensity d d) := by
    refine inClass_power hd ?_
    have : (0 : ℝ) < d := by positivity
    linarith
  rw [← setOf_mapClusterPt_ratioMult hd hρ, ← (fishEyeFamilies d hd).1]
  ext L
  refine ((mapClusterPt_comp_mul hc L).symm).trans ?_
  refine iff_of_eq (congrArg _ (funext fun N => ?_))
  have : mult (2 ^ d * L0 d * N) (powerDensity d d) = mult N (fishEye d) := by
    funext x; simp only [mult, fishEye]; ring
  rw [ratioMult, ratioMult, this]

theorem potential_densityOf (hd : 1 ≤ d) (hW : ∀ x, 0 < W x) : potential (densityOf W) = W := by
  funext x
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [potential, densityOf, mul_div_cancel_left₀ _ (Dyn.L0_pos d).ne', ← Real.rpow_mul (hW x).le]
  field_simp; exact Real.rpow_one _

/-- **Theorem 10.1**, with the lower bound of the actions. -/
theorem converse (hd : 2 ≤ d) : ∃ ρ : Pos d → ℝ, Radial ρ ∧ InClass .whole ρ ∧
    ActionGap .whole (potential ρ) ∧
    0 < liouville .whole (potential ρ) (closedPts (potential ρ)) ∧ ExpectedTerm .whole ρ := by
  obtain ⟨W, h1, h2, ⟨f, hf⟩, ⟨A, hA⟩, h3, h4, h5⟩ := Ex.exists_converse hd
  have e := potential_densityOf (by omega) h2
  have hρ := inClass_densityOf hd h1 h2 hA
  have hW := hρ.adm hd
  rw [e] at hW
  refine ⟨densityOf W, ⟨fun r => L0 d * f r ^ (d / 2 : ℝ), fun x => by rw [densityOf, hf]⟩, hρ,
    by rwa [e], by rwa [e], (criterion d hd _ _ hρ).1 ?_⟩
  rw [e]
  exact (Ex.isRajchman_iff hd hW).2 h5

/-- **Theorem 10.1.** -/
theorem converseFails : ConverseFails := fun d hd => by
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := converse hd
  exact ⟨ρ, h1, h2, h3, h4, h5⟩

/-- **Theorem 1.4.** -/
theorem criterionIntro : CriterionIntro := fun d hd => by
  refine ⟨fun g ρ hρ => ?_, ?_⟩
  · obtain ⟨-, -, h3, h4⟩ := criterion d hd g ρ hρ
    refine ⟨h3, fun hS => ⟨(h4 hS).1, fun han => ?_⟩⟩
    rw [← (h4 hS).1]
    exact ((criterionConsequences d hd g ρ hρ).1 hS).2.2 han
  · obtain ⟨ρ, -, h2, h3, h4, h5⟩ := converse hd
    exact ⟨ρ, h2, h3, h5, h4⟩

end NextOrder
