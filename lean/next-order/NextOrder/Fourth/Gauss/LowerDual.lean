module

public import NextOrder.Fourth.Checks.Gaussian
public import NextOrder.Fourth.Stub.G3
public import NextOrder.Fourth.Stub.G4
public import NextOrder.Fourth.Stub.G5
public import NextOrder.Fourth.Stub.G12
public import NextOrder.Fourth.Stub.G13
public import Kinetic.Sanity.Frank

/-!
# The lower bound by duality (A)

`T(ρ_N)` for `ρ_N(x) = e^{-|x|²/N^{2/d}}` is bounded from below by duality with the potential
`v₀ (e^{-(2/d) |x|²/N^{2/d}} - δ)`, `v₀ = L₀^{-2/d}`, `δ = s^{-8/5}`.  After a dilation the density
is `M e^{-(d/2)|x|²}`, `M = (d/2)^{d/2} N`, the potential is `e^{-|x|²} - δ`, and `ħ = 1/s` with
`s = σ N^{1/d}`, `σ = (d v₀/2)^{1/2}` (`G14.dual_gauss`).

The number of negative directions at the energy `-κ` is at most the sum over the angular momenta `l`
of the dimension `mult d l` times the bound `cnt` for the number of zeros of the regular solution
(`G14.exists_functional`).  Its integral is `s^d ries d K s` (`G14.integral_num`).

The constants `cl`, `mas`, `se` are the Gaussian integrals of the classical terms (`G14.cl_eq`,
`G14.mas_eq`, `G14.se_eq`); with these there is no further error, so `C = 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos IsWeakGradient IsH1Density)
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

namespace G14

variable {d : ℕ}

/-! ### Gaussian integrals and the constants -/

theorem integral_exp {b : ℝ} (hb : 0 < b) :
    ∫ x : Pos d, Real.exp (-b * ‖x‖ ^ 2) = (Real.pi / b) ^ (d / 2 : ℝ) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

/-- `|B₁| = π^{d/2}/Γ(d/2+1)`. -/
theorem ball_eq (hd : 1 ≤ d) : volume.real (Metric.ball (0 : Pos d) 1) =
    Real.pi ^ (d / 2 : ℝ) / Real.Gamma (d / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hp : √Real.pi ^ d = Real.pi ^ (d / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by positivity), hp]

/-- `L₀ = 1/(2^d π^{d/2} Γ(d/2+1))`. -/
theorem L0_eq (hd : 1 ≤ d) :
    L0 d = 1 / (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d / 2 + 1)) := by
  have hp2 : Real.pi ^ (d / 2 : ℝ) * Real.pi ^ (d / 2 : ℝ) = Real.pi ^ d := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; congr 1; ring
  have h1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.pi ^ (d / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  rw [L0, ball_eq hd, mul_pow, ← hp2]
  field_simp

/-- `∫ |x|² e^{-|x|²} = (d/2) π^{d/2}`. -/
theorem integral_sq_exp (hd : 1 ≤ d) : ∫ x : Pos d, ‖x‖ ^ 2 * Real.exp (-1 * ‖x‖ ^ 2) =
    d / 2 * Real.pi ^ (d / 2 : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Pos d) := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_euclideanSpace_fin]; exact hd
  have h1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h := integral_fun_norm_addHaar (volume : Measure (Pos d))
    fun r => r ^ 2 * Real.exp (-1 * r ^ 2)
  rw [h, finrank_euclideanSpace_fin, ball_eq hd]
  have e : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (y ^ 2 * Real.exp (-1 * y ^ 2)) =
      1 / 2 * Real.Gamma (d / 2 + 1) := by
    have h2 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := d + 1) two_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
    rw [show ((d : ℝ) + 1 + 1) / 2 = d / 2 + 1 by ring] at h2
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    have h3 : y ^ ((d : ℝ) + 1) = y ^ (d - 1) * y ^ 2 := by
      rw [← pow_add, ← Real.rpow_natCast]; congr 1
      push_cast [Nat.cast_sub hd]; ring
    simp only [smul_eq_mul]
    rw [h3, Real.rpow_two, neg_one_mul, mul_assoc]
  rw [e, nsmul_eq_mul, smul_eq_mul]
  field_simp

/-- `B(e^{-|x|²})`. -/
theorem energyB_gauss (hd : 2 ≤ d) : energyB .whole (gaussDensity d 1) =
    d / (d + 2) * L0 d ^ (-(2 / d) : ℝ) * (Real.pi / (1 + 2 / d)) ^ (d / 2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by positivity
  rw [energyB_eq_bulkR (inClass_gauss hd one_pos), bulkR, Geom.cell, Measure.restrict_univ,
    ← integral_exp (d := d) (b := 1 + 2 / d) (by positivity)]
  have hb : 0 < volume.real (Metric.ball (0 : Pos d) 1) := by
    rw [ball_eq (by omega)]
    have h1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  congr 1
  · rw [Kinetic.tfConst, L0, Real.div_rpow hb.le (by positivity),
      ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
      show (d : ℝ) * -(2 / d) = -2 by field_simp,
      Real.rpow_neg (x := 2 * Real.pi) (by positivity), Real.rpow_two]
    field_simp
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [gaussDensity]
    rw [← Real.exp_mul]; congr 1; ring

/-- `P(e^{-|x|²}) = (d/2) π^{d/2}`. -/
theorem energyP_gauss (hd : 2 ≤ d) : energyP .whole (gaussDensity d 1) =
    d / 2 * Real.pi ^ (d / 2 : ℝ) := by
  rw [energyP_eq_gradR (inClass_gauss hd one_pos), gradR, Geom.cell, Measure.restrict_univ,
    ← integral_sq_exp (by omega)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h4 : fderiv ℝ (gaussDensity d 1) x =
      gaussDensity d 1 x • ((-1 : ℝ) • ((2 : ℕ) • innerSL ℝ x)) :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-1)).exp).fderiv
  have hp : 0 < gaussDensity d 1 x := Real.exp_pos _
  have h5 : ‖fderiv ℝ (gaussDensity d 1) x‖ = 2 * ‖x‖ * gaussDensity d 1 x := by
    rw [h4, norm_smul, norm_smul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm,
      Real.norm_of_nonneg hp.le]
    norm_num; ring
  simp only [h5]
  change _ = ‖x‖ ^ 2 * gaussDensity d 1 x
  field_simp
  ring

/-- The classical constant: `∫ e^{-|x|²} e^{-a|x|²}` minus the Thomas-Fermi term, `a = d/2`. -/
theorem cl_eq (hd : 1 ≤ d) : cl d = L0 d * (Real.pi / (1 + d / 2)) ^ (d / 2 : ℝ) -
    L0 d * (d / (d + 2)) * ((d / 2 : ℝ) ^ (d / 2 : ℝ))⁻¹ *
      (Real.pi / (1 + 2 / d)) ^ (d / 2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Real.pi / (1 + 2 / d) = d / 2 * (2 * Real.pi / (d + 2)) := by field_simp
  have h2 : Real.pi / (1 + d / 2) = 2 * Real.pi / (d + 2) := by field_simp; ring
  have h3 : 0 < (d / 2 : ℝ) ^ (d / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [cl, ← L0_eq hd, h1, h2, Real.mul_rpow (by positivity) (by positivity)]
  field_simp
  ring

theorem mas_eq (hd : 1 ≤ d) : mas d = L0 d * (Real.pi / (d / 2)) ^ (d / 2 : ℝ) := by
  have h2 : Real.pi / (d / 2) = 2 * Real.pi / d := by field_simp
  rw [mas, ← L0_eq hd, h2]

/-- The coefficient of `s^{-2}` is `β_d P`. -/
theorem se_eq (hd : 1 ≤ d) : se d = expectedCoeff d * (d / 2 * Real.pi ^ (d / 2 : ℝ)) * L0 d *
    (d / 2) * ((d / 2 : ℝ) ^ (d / 2 : ℝ))⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hG : Real.Gamma (d / 2 + 1) = d / 2 * Real.Gamma (d / 2) :=
    Real.Gamma_add_one (by positivity)
  have h1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.pi ^ (d / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  have h3 : 0 < (d / 2 : ℝ) ^ (d / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h4 : (2 / d : ℝ) ^ ((d : ℝ) / 2 + 1) = ((d / 2 : ℝ) ^ (d / 2 : ℝ))⁻¹ * (2 / d) := by
    rw [Real.rpow_add_one (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [se, L0_eq hd, h4, hG, expectedCoeff]
  field_simp
  ring

/-! ### The kinetic energy is not zero -/

/-- `T(ρ) ≠ 0`, by the inequality `P ≤ T` of Hoffmann-Ostenhof. -/
theorem energyT_ne_zero (hd : 2 ≤ d) {ρ : Pos d → ℝ} (h : InClass .whole ρ) :
    energyT .whole ρ ≠ 0 := by
  have h1 : gradE .whole ρ ≤ kineticE .whole ρ := by
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    rcases eq_or_ne (Kinetic.kinetic γ) ⊤ with h2 | h2
    · rw [h2]; exact le_top
    · exact (hγ.isH1Density h.smooth.continuous.aemeasurable (.of_forall fun x => (h.pos x).le)
        h2).2
  have h2 := ((finiteEnergies d hd).2 .whole ρ h).1
  have h3 := energyP_pos h (h.exists_ne (by omega))
  exact (h3.trans_le (ENNReal.toReal_mono h2 h1)).ne'

/-! ### Counting -/

theorem mult_nonneg (l : ℕ) : 0 ≤ NextOrder.Fourth.Gauss.mult d l := by
  rw [Gauss.mult, sub_nonneg]
  split_ifs
  · exact_mod_cast Nat.choose_le_choose _ (by omega)
  · positivity

theorem nuu_nonneg (hd : 2 ≤ d) (l : ℕ) : 0 ≤ nuu d l := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold nuu; have := Nat.cast_nonneg (α := ℝ) l; linarith

theorem le_nuu (hd : 2 ≤ d) (l : ℕ) : (l : ℝ) ≤ nuu d l := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold nuu; linarith

/-- `cnt` as a natural number. -/
noncomputable def kk (K : ℕ) (s κ ν : ℝ) : ℕ :=
  if κ < kmax ((ν / s) ^ 2) then
    ⌊1 / 2 + s * act κ ((ν / s) ^ 2) + act2 κ ((ν / s) ^ 2) / s + err K s κ ((ν / s) ^ 2)⌋₊
  else 0

theorem cnt_eq (K : ℕ) (s κ ν : ℝ) : cnt K s κ ν = kk K s κ ν := by
  unfold cnt kk; split_ifs <;> simp

theorem cnt_nonneg (K : ℕ) (s κ ν : ℝ) : 0 ≤ cnt K s κ ν := by rw [cnt_eq]; positivity

theorem cnt_eq_zero (K : ℕ) {s κ ν : ℝ} (h : kmax ((ν / s) ^ 2) ≤ κ) : cnt K s κ ν = 0 := by
  rw [cnt, ite_eq_right (not_lt.2 h)]

/-- The upper bound for the number of states below `-κ`. -/
noncomputable def tot (d K : ℕ) (s κ : ℝ) : ℝ :=
  ∑ l ∈ Finset.range ⌈s⌉₊, Gauss.mult d l * cnt K s κ (nuu d l)

/-- The number of linear conditions. -/
noncomputable def num (d K : ℕ) (s κ : ℝ) : ℕ := ⌊tot d K s κ⌋₊

theorem tot_nonneg (K : ℕ) (s κ : ℝ) : 0 ≤ tot d K s κ :=
  Finset.sum_nonneg fun l _ => mul_nonneg (mult_nonneg l) (cnt_nonneg K s κ _)

theorem tot_eq_zero (K : ℕ) {s κ : ℝ} (h : 1 ≤ κ) : tot d K s κ = 0 :=
  Finset.sum_eq_zero fun l _ => by
    rw [cnt_eq_zero K ((kmax_le_one (sq_nonneg _)).trans h), mul_zero]

theorem del_pos {s : ℝ} (hs : 0 < s) : 0 < del s := Real.rpow_pos_of_pos hs _

/-- Enlarging the target space of a system of linear conditions. -/
theorem pad {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ} (h : n ≤ m)
    (Λ : E →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ Λ' : E →ₗ[ℝ] (Fin m → ℝ), ∀ u, Λ' u = 0 → Λ u = 0 := by
  refine ⟨LinearMap.pi fun i => if hi : (i : ℕ) < n then (LinearMap.proj ⟨i, hi⟩).comp Λ else 0,
    fun u hu => funext fun i => ?_⟩
  have h1 := congrFun hu (Fin.castLE h i)
  simpa using h1

/-- The conditions: separation of variables, and the zeros of the regular solutions. -/
theorem exists_functional (hd : 2 ≤ d) : ∃ (K : ℕ) (s₀ : ℝ), ∀ s ≥ s₀, 0 < s → ∀ κ > del s,
    ∃ Λ : TestFun d →ₗ[ℝ] (Fin (num d K s κ) → ℝ), ∀ u : TestFun d, Λ u = 0 →
      ∫ x, (Real.exp (-‖x‖ ^ 2) - κ) * (u : Pos d → ℝ) x ^ 2 ≤
        (1 / s) ^ 2 * gradSq (u : Pos d → ℝ) := by
  obtain ⟨K, s₀, hz⟩ := zeros_le
  refine ⟨K, s₀, fun s hs s0 κ hκ => ?_⟩
  have hκ0 : 0 < κ := (del_pos s0).trans hκ
  rcases lt_or_ge 1 κ with h1 | h1
  · refine ⟨0, fun u _ => le_trans (integral_nonpos fun x => ?_) (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _))⟩
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg ‖x‖; linarith)
    linarith
  have hk (l : ℕ) (hl : l ≥ ⌈s⌉₊) : kk K s κ (nuu d l) = 0 := by
    have h2 : s ≤ nuu d l := ((Nat.le_ceil s).trans (by exact_mod_cast hl)).trans (le_nuu hd l)
    have h3 : 1 ≤ nuu d l / s := (one_le_div s0).2 h2
    have h4 : (1 : ℝ) ≤ (nuu d l / s) ^ 2 := one_le_pow₀ h3
    refine ite_eq_right (not_lt.2 (le_trans (not_lt.1 fun h5 => ?_) hκ0.le))
    have h6 := (kmax_facts.2.1 _ (sq_nonneg _)).1 h5
    have h7 : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
    linarith
  obtain ⟨n, Λ, hn, hΛ⟩ := radial_codim hd (w := fun r => Real.exp (-r ^ 2) - κ)
    (by fun_prop) (C := 1 + κ) (fun r => by
      have h2 : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg r; linarith)
      have h3 := Real.exp_pos (-r ^ 2)
      rw [abs_le]; constructor <;> linarith) (h := 1 / s) (by positivity)
    (k := fun l => kk K s κ (nuu d l)) (l₀ := ⌈s⌉₊) hk fun l => by
      refine radPos_of_zeros (nuu_nonneg hd l) (by positivity) fun h => ?_
      have h2 := hz s hs (nuu d l) (nuu_nonneg hd l) κ ⟨hκ.le, h1⟩ _ h
      rw [cnt_eq] at h2
      push_cast at h2
      linarith
  have hn' : n ≤ num d K s κ := by
    refine Nat.le_floor (hn.trans_eq ?_)
    exact Finset.sum_congr rfl fun l _ => by rw [cnt_eq]
  obtain ⟨Λ', h2⟩ := pad hn' Λ
  exact ⟨Λ', fun u hu => hΛ u (h2 u hu)⟩

/-- The integral of the number of conditions is at most the Riesz mean. -/
theorem integral_num (hd : 2 ≤ d) (K : ℕ) : ∃ s₀ : ℝ, ∀ s ≥ s₀, 0 < s →
    IntegrableOn (fun κ => (num d K s κ : ℝ)) (Ioi (del s)) ∧
      ∫ κ in Ioi (del s), (num d K s κ : ℝ) ≤ s ^ (d : ℝ) * ries d K s := by
  obtain ⟨s₀, hi⟩ := intervalIntegrable_cnt K
  refine ⟨max s₀ 1, fun s hs s0 => ?_⟩
  have h1 : del s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ((le_max_right _ _).trans hs)
    (by norm_num)
  have hc (l : ℕ) := hi s ((le_max_left _ _).trans hs) (nuu d l) (nuu_nonneg hd l)
  have i1 : IntegrableOn (tot d K s) (Ioc (del s) 1) := by
    refine integrable_finsetSum _ fun l _ => ?_
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 (hc l)).const_mul _
  have i2 : IntegrableOn (tot d K s) (Ioi (del s)) := by
    rw [← Ioc_union_Ioi_eq_Ioi h1]
    refine i1.union (IntegrableOn.congr_fun integrableOn_zero (fun κ (hκ : 1 < κ) => ?_)
      measurableSet_Ioi)
    exact (tot_eq_zero K hκ.le).symm
  have i3 : IntegrableOn (fun κ => (num d K s κ : ℝ)) (Ioi (del s)) := by
    refine i2.mono' ?_ (.of_forall fun κ => ?_)
    · exact ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
        Nat.measurable_floor).comp_aemeasurable i2.aestronglyMeasurable.aemeasurable
          |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact Nat.floor_le (tot_nonneg K s κ)
  refine ⟨i3, (setIntegral_mono i3 i2 fun κ => Nat.floor_le (tot_nonneg K s κ)).trans_eq ?_⟩
  have e1 : ∫ κ in Ioi (del s), tot d K s κ = ∫ κ in Ioc (del s) 1, tot d K s κ := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun κ hκ => tot_eq_zero K ?_)
    by_contra h2
    exact hκ.2 ⟨hκ.1, (not_le.1 h2).le⟩
  have h2 : s ^ (d : ℝ) * s ^ (-(d : ℝ)) = 1 := by rw [← Real.rpow_add s0]; simp
  rw [e1, ries, ← mul_assoc, h2, one_mul, ← intervalIntegral.integral_of_le h1]
  simp only [tot]
  rw [intervalIntegral.integral_finsetSum fun l _ => (hc l).const_mul _]
  simp only [intervalIntegral.integral_const_mul]

/-! ### Duality for the dilated density -/

/-- Duality for `M e^{-(d/2)|x|²}` and the potential `e^{-|x|²}`. -/
theorem dual_gauss (hd : 2 ≤ d) : ∃ (K : ℕ) (s₀ : ℝ), ∀ s ≥ s₀, 0 < s → ∀ M : ℝ, 0 < M →
    M * (Real.pi / (1 + d / 2)) ^ (d / 2 : ℝ) - del s * (M * (Real.pi / (d / 2)) ^ (d / 2 : ℝ)) -
      s ^ (d : ℝ) * ries d K s ≤
        (1 / s) ^ 2 * energyT .whole (NextOrder.mult M (gaussDensity d (d / 2))) := by
  obtain ⟨K, s₁, h1⟩ := exists_functional hd
  obtain ⟨s₂, h2⟩ := integral_num hd K
  refine ⟨K, max s₁ s₂, fun s hs s0 M hM => ?_⟩
  have hd0 : (0 : ℝ) < d / 2 := by positivity
  have hρ := (inClass_gauss hd hd0).mult hM
  obtain ⟨i1, i2⟩ := h2 s ((le_max_right _ _).trans hs) s0
  have h3 := dual_count hd hρ.isH1Density (energyT_ne_zero hd hρ)
    (V := fun x => Real.exp (-‖x‖ ^ 2)) (by fun_prop) (fun x => (Real.exp_pos _).le)
    (fun x => Real.exp_le_one_iff.2 (by have := sq_nonneg ‖x‖; linarith)) (h := 1 / s)
    (by positivity) (del_pos s0).le i1 (h1 s ((le_max_left _ _).trans hs) s0)
  have e1 : ∫ x : Pos d, Real.exp (-‖x‖ ^ 2) * NextOrder.mult M (gaussDensity d (d / 2)) x =
      M * (Real.pi / (1 + d / 2)) ^ (d / 2 : ℝ) := by
    rw [← integral_exp (d := d) (b := 1 + d / 2) (by positivity), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [NextOrder.mult, gaussDensity]
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have e2 : ∫ x : Pos d, NextOrder.mult M (gaussDensity d (d / 2)) x =
      M * (Real.pi / (d / 2)) ^ (d / 2 : ℝ) := by
    simp only [NextOrder.mult, gaussDensity]
    rw [integral_const_mul, integral_exp hd0]
  rw [e1, e2] at h3
  linarith

end G14

/-- **A** (duality, separation of variables, counting): `s = σ N^{1/d}`. -/
theorem lower_dual (d : ℕ) (hd : 2 ≤ d) :
    ∃ A > 0, ∃ σ > 0, ∃ K : ℕ, ∃ C s₀ : ℝ, ∀ s ≥ s₀, 0 < s →
      let N := (s / σ) ^ (d : ℝ)
      A * N * (cl d - mas d * del s - se d * s ^ (-2 : ℝ) - ries d K s -
          C * s ^ (-(13 / 5) : ℝ)) ≤
        excess .whole (slow (gaussDensity d 1) N) -
          expectedCoeff d * energyP .whole (slow (gaussDensity d 1) N) := by
  obtain ⟨K, s₀, H⟩ := G14.dual_gauss hd
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by positivity
  set a : ℝ := d / 2 with ha
  have ha0 : 0 < a := by positivity
  have hL := Dyn.L0_pos d
  set v : ℝ := L0 d ^ (-(2 / d) : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hL _
  have haa : 0 < a ^ a := Real.rpow_pos_of_pos ha0 _
  have hσ : 0 < √(a * v) := Real.sqrt_pos.2 (by positivity)
  refine ⟨v * a ^ a / L0 d, by positivity, √(a * v), hσ, K, 0, s₀, fun s hs s0 => ?_⟩
  intro N
  have hN : 0 < N := Real.rpow_pos_of_pos (div_pos s0 hσ) _
  have hM : 0 < N * a ^ a := by positivity
  have h1 := H s hs s0 _ hM
  -- the powers of `N`
  have p1 : N ^ (1 / d : ℝ) = s / √(a * v) := by
    rw [← Real.rpow_mul (div_pos s0 hσ).le, mul_one_div_cancel hd0.ne', Real.rpow_one]
  have p2 : N ^ (2 / d : ℝ) = s ^ 2 / (a * v) := by
    rw [show (2 / d : ℝ) = 1 / d * (2 : ℕ) by push_cast; ring, Real.rpow_mul hN.le, p1,
      Real.rpow_natCast, div_pow, Real.sq_sqrt (by positivity)]
  have p3 : ((N * a ^ a) ^ (1 / d : ℝ)) ^ 2 = s ^ 2 / v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le, Real.mul_rpow hN.le haa.le,
      ← Real.rpow_mul ha0.le, show (1 / d * (2 : ℕ) : ℝ) = 2 / d by push_cast; ring, p2,
      show a * (2 / d) = 1 by rw [ha]; field_simp, Real.rpow_one]
    field_simp
  have p4 : s ^ (d : ℝ) = N * a ^ a / L0 d := by
    have h2 : s = √(a * v) * N ^ (1 / d : ℝ) := by rw [p1]; field_simp
    rw [h2, Real.mul_rpow hσ.le (by positivity), ← Real.rpow_mul hN.le,
      one_div_mul_cancel hd0.ne', Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 * d : ℝ) = a by rw [ha]; ring, Real.mul_rpow ha0.le hv0.le, hv,
      ← Real.rpow_mul hL.le, show -(2 / d : ℝ) * a = -1 by rw [ha]; field_simp, Real.rpow_neg_one]
    ring
  -- the energies
  have hg := inClass_gauss hd one_pos
  have hga := inClass_gauss hd ha0
  obtain ⟨-, b1, b2, -⟩ := scalingRelations d hd .whole _ (.inr hg) N hN
  obtain ⟨t1, -⟩ := Loc.energies_mult_slow hd (.inr hga) hM rfl
  have t2 : slow (gaussDensity d a) (N * a ^ a) = slow (gaussDensity d 1) N := by
    rw [← Checks.slow_gauss hd1 ha0]
    have h3 : 0 < a ^ (-(d / 2) : ℝ) := Real.rpow_pos_of_pos ha0 _
    have h4 : N * a ^ a * a ^ (-(d / 2) : ℝ) = N := by
      rw [mul_assoc, ← Real.rpow_add ha0, ← ha, add_neg_cancel, Real.rpow_zero, mul_one]
    funext x
    simp only [slow, smul_smul]
    rw [← Real.mul_rpow h3.le hM.le, mul_comm (a ^ (-(d / 2) : ℝ)), h4]
  rw [show slowGeom d .whole N = .whole from rfl] at b1 b2
  rw [show slowGeom d .whole (N * a ^ a) = .whole from rfl, t2, p3] at t1
  rw [G14.energyB_gauss hd] at b1
  rw [G14.energyP_gauss hd, show (1 - 2 / d : ℝ) = 1 + -(2 / d) by ring, Real.rpow_add hN,
    Real.rpow_one, Real.rpow_neg hN.le, p2] at b2
  rw [t1, p4] at h1
  rw [excess, b1, b2, G14.cl_eq hd1, G14.mas_eq hd1, G14.se_eq hd1, Real.rpow_neg s0.le,
    Real.rpow_two, zero_mul, sub_zero]
  have h5 := mul_le_mul_of_nonneg_left h1 hv0.le
  have e1 : v * ((1 / s) ^ 2 * (s ^ 2 / v * energyT .whole (slow (gaussDensity d 1) N))) =
      energyT .whole (slow (gaussDensity d 1) N) := by field_simp
  rw [e1] at h5
  refine le_trans (le_of_eq ?_) (sub_le_sub_right (sub_le_sub_right h5 _) _)
  rw [← ha]
  field_simp
  ring

end NextOrder.Fourth.Gauss
