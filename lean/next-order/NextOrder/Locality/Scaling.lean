module

public import NextOrder.Locality.WholeFromPeriodic

/-!
# Scaling: (2.2) and (4.1) of the paper

`T(s^d r(s·)) = s² T(r)`, and the same for `B` and `P`; in the periodic case the cell of `r` has the
side `sΛ` if the cell of `s^d r(s·)` has the side `Λ`.  With `s = N^{1/d}` and `r = ρ_N` this
relates the energies of `Nρ` and `ρ_N` (`scalingRelations`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Loc

variable {d : ℕ}

theorem latt_mul (s Λ : ℝ) (a : Fin d → ℤ) : latt (s * Λ) a = s • latt (d := d) Λ a := by
  ext i; simp [latt, mul_assoc]

/-- A dilation turns the translates of `g` by `sΛ a` into the translates of `s^{d/2} g(s·)` by `Λ
a`. -/
theorem shift_dilateLp {s : ℝ} (hs : 0 < s) (b : Pos d) (f : L2 d) :
    Kinetic.shift b (dilateLp s hs f) = dilateLp s hs (Kinetic.shift (s • b) f) := by
  refine Lp.ext ?_
  have h1 := (measurePreserving_sub_right (volume : Measure (Pos d))
    b).quasiMeasurePreserving.ae_eq_comp (coeFn_dilateLp hs f)
  filter_upwards [shift_ae b (dilateLp s hs f), h1, coeFn_dilateLp hs (Kinetic.shift (s • b) f),
    ae_comp_dilation (shift_ae (s • b) f) hs] with x a1 a2 a3 a4
  simp only [Function.comp_apply] at a2
  rw [a1, a2, a3, a4, smul_sub]

theorem latInf_dilation_le {s Λ : ℝ} (hs : 0 < s) (ρ : Pos d → ℝ) :
    latInf (latt Λ) (fun x => s ^ d * ρ (s • x)) ≤
      ENNReal.ofReal (s ^ 2) * latInf (latt (s * Λ)) ρ := by
  have hsd : 0 < s ^ d := by positivity
  have h0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  conv_rhs => rw [latInf]
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hd => ?_
  have e : orbit (latt Λ) (fun n => dilateLp s hs (g n)) =
      fun p => dilateLp s hs (orbit (latt (s * Λ)) g p) := by
    funext ⟨a, n⟩
    rw [orbit, orbit, shift_dilateLp, latt_mul]
  refine (latInf_le (g := fun n => dilateLp s hs (g n)) (by rw [e]; exact hg.dilate hs) ?_).trans_eq
    ?_
  · filter_upwards [tsum_enorm_sq_dilateLp (orbit (latt (s * Λ)) g) hs, ae_comp_dilation hd hs]
      with x h1 h2
    rw [e, h1, h2, ENNReal.ofReal_mul hsd.le]
  · simp_rw [dirichlet_dilateLp]
    exact ENNReal.tsum_mul_left

/-- `T` per cell of `s^d ρ(s·)`. -/
theorem latInf_dilation {s Λ : ℝ} (hs : 0 < s) (ρ : Pos d → ℝ) :
    latInf (latt Λ) (fun x => s ^ d * ρ (s • x)) =
      ENNReal.ofReal (s ^ 2) * latInf (latt (s * Λ)) ρ := by
  refine le_antisymm (latInf_dilation_le hs ρ) ?_
  have h := latInf_dilation_le (Λ := s * Λ) (inv_pos.2 hs) fun x : Pos d => s ^ d * ρ (s • x)
  have e1 : (fun x : Pos d => (s⁻¹) ^ d * (s ^ d * ρ (s • s⁻¹ • x))) = ρ := by
    funext x
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne',
      one_pow, one_mul]
  rw [e1, inv_mul_cancel_left₀ hs.ne'] at h
  calc ENNReal.ofReal (s ^ 2) * latInf (latt (s * Λ)) ρ
      ≤ ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal (s⁻¹ ^ 2) *
          latInf (latt Λ) fun x => s ^ d * ρ (s • x)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hs.ne',
          one_pow, ENNReal.ofReal_one, one_mul]

/-- Change of variables on a set. -/
theorem setLIntegral_dilation {s : ℝ} (hs : 0 < s) {S : Set (Pos d)} (hS : MeasurableSet S)
    (f : Pos d → ℝ≥0∞) : ∫⁻ x in (fun x => s • x) ⁻¹' S, f (s • x) =
      ENNReal.ofReal (s ^ d)⁻¹ * ∫⁻ x in S, f x := by
  have h := lintegral_comp_dilation (S.indicator f) hs
  rw [lintegral_indicator hS] at h
  rw [← h, ← lintegral_indicator ((measurable_const_smul s) hS)]
  rfl

theorem geomCell_dilate {s : ℝ} (hs : 0 < s) (Λ : ℝ) : (fun x : Pos d => s • x) ⁻¹'
    Geom.cell d (.periodic (s * Λ)) = Geom.cell d (.periodic Λ) := by
  ext x
  simp only [Geom.cell, mem_preimage, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => and_congr ?_ ?_
  · exact mul_nonneg_iff_of_pos_left hs
  · exact mul_lt_mul_iff_right₀ hs

/-- `s^d ρ(s·)`. -/
def dil (s : ℝ) (ρ : Pos d → ℝ) (x : Pos d) : ℝ := s ^ d * ρ (s • x)

theorem bulkE_periodic_dilation (hd : 1 ≤ d) {s Λ : ℝ} (hs : 0 < s) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    bulkE (.periodic Λ) (dil s ρ) = ENNReal.ofReal (s ^ 2) * bulkE (.periodic (s * Λ)) ρ := by
  have hsd : 0 < s ^ d := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hp : (0 : ℝ) ≤ 1 + 2 / d := by positivity
  have hS := (isTiling_geomCell (d := d) (mul_pos hs hΛ)).measurableSet
  simp only [bulkE, dil]
  simp_rw [ENNReal.ofReal_mul hsd.le, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_const_mul' _ _ (by finiteness), ← geomCell_dilate hs Λ,
    setLIntegral_dilation hs hS fun x => ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ), mul_left_comm]
  have : (s ^ d) ^ (1 + 2 / d : ℝ) * (s ^ d)⁻¹ = s ^ 2 := by
    rw [Real.rpow_add hsd, Real.rpow_one, mul_comm (s ^ d), mul_assoc, mul_inv_cancel₀ hsd.ne',
      mul_one, ← Real.rpow_natCast s d, ← Real.rpow_mul hs.le, mul_div_cancel₀ _ hd0]
    norm_cast
  rw [← this, ENNReal.ofReal_mul (p := (s ^ d) ^ (1 + 2 / d : ℝ)) (by positivity),
    ENNReal.ofReal_rpow_of_pos hsd]
  ring

theorem gradE_periodic_dilation {s Λ : ℝ} (hs : 0 < s) (hΛ : 0 < Λ) {ρ : Pos d → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) :
    gradE (.periodic Λ) (dil s ρ) = ENNReal.ofReal (s ^ 2) * gradE (.periodic (s * Λ)) ρ := by
  have hS := (isTiling_geomCell (d := d) (mul_pos hs hΛ)).measurableSet
  have hsd : 0 < s ^ d := by positivity
  set w : Pos d → ℝ := fun x => √(ρ x) with hw
  have hws : ContDiff ℝ ∞ w := contDiff_sqrt hρ h0
  have hw0 : ∀ x, 0 ≤ w x := fun x => Real.sqrt_nonneg _
  have e0 : ρ = fun x => w x ^ 2 := funext fun x => (Real.sq_sqrt (h0 x).le).symm
  let w' : Pos d → ℝ := fun x => √(s ^ d) * w (s • x)
  have hws' : ContDiff ℝ ∞ w' := contDiff_const.mul (hws.comp (contDiff_const_smul s))
  have e1 : dil s ρ = fun x => w' x ^ 2 := funext fun x => by
    simp only [dil, w', mul_pow, Real.sq_sqrt hsd.le]
    rw [Real.sq_sqrt (h0 _).le]
  have e2 : ∀ x, gradSq w' x = s ^ d * s ^ 2 * gradSq w (s • x) := fun x => by
    have h1 : ∀ j, pd w' j x = √(s ^ d) * (s * pd w j (s • x)) := fun j => by
      have h2 := ((hws.differentiable (by simp) (s • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul s)).const_mul √(s ^ d)
      have h3 : pd w' j x = (√(s ^ d) • (fderiv ℝ w (s • x) ∘L
          (s • ContinuousLinearMap.id ℝ (Pos d)))) (EuclideanSpace.single j 1) :=
        congrArg (fun L : Pos d →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h2.fderiv
      rw [h3]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
        smul_eq_mul, pd]
    simp_rw [gradSq, h1, mul_pow, Real.sq_sqrt hsd.le]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [gradE, dirichletOn_sqrt]
  rw [e1, gradOn_sq hws' fun x => mul_nonneg (Real.sqrt_nonneg _) (hw0 _)]
  conv_rhs => rw [e0, gradOn_sq hws hw0]
  simp_rw [e2, ENNReal.ofReal_mul (show (0 : ℝ) ≤ s ^ d * s ^ 2 by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← geomCell_dilate hs Λ,
    setLIntegral_dilation hs hS fun x => ENNReal.ofReal (gradSq w x), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem _root_.NextOrder.InClass.slow {g : Geom} {ρ : Pos d → ℝ} (_hd : 1 ≤ d)
    (h : InClass g ρ) {N : ℝ} (hN : 0 < N) :
    InClass (slowGeom d g N) (NextOrder.slow ρ N) := by
  have hh : 0 < N ^ (-(1 / d) : ℝ) := Real.rpow_pos_of_pos hN _
  refine ⟨h.smooth.comp (contDiff_const_smul _), fun x => h.pos _, ?_⟩
  cases g with
  | whole =>
    obtain ⟨⟨M, hM⟩, G, hG⟩ := h.geom
    exact ⟨⟨M, fun x => hM _⟩, _, hG.comp_dilation hh⟩
  | periodic Λ =>
    refine ⟨mul_pos (Real.rpow_pos_of_pos hN _) h.geom.1, fun k x => ?_⟩
    have e : N ^ (-(1 / d) : ℝ) • (x + latticeVec (N ^ (1 / d : ℝ) * Λ) k) =
        N ^ (-(1 / d) : ℝ) • x + latticeVec Λ k := by
      rw [smul_add, latticeVec_eq, latt_mul, smul_smul, ← Real.rpow_add hN]
      simp [latticeVec_eq]
    change ρ _ = ρ _
    rw [e]; exact h.geom.2 k _

theorem _root_.NextOrder.InClass.mult {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) {N : ℝ}
    (hN : 0 < N) :
    InClass g (NextOrder.mult N ρ) := by
  refine ⟨contDiff_const.mul h.smooth, fun x => mul_pos hN (h.pos x), ?_⟩
  cases g with
  | whole =>
    obtain ⟨⟨M, hM⟩, -⟩ := h.geom
    exact ⟨⟨N * M, fun x => mul_le_mul_of_nonneg_left (hM x) hN.le⟩,
      (h.isH1Density.const_mul hN.le).sqrt_memH1⟩
  | periodic Λ => exact ⟨h.geom.1, fun k x => congrArg (N * ·) (h.geom.2 k x)⟩

/-- For `ρ` in the class, `IsLatDensity` holds per cell. -/
theorem _root_.NextOrder.InClass.isLatDensity {Λ : ℝ} {ρ : Pos d → ℝ}
    (h : InClass (.periodic Λ) ρ) : IsLatDensity (latt Λ) (Geom.cell d (.periodic Λ)) ρ :=
  isLatDensity_of h.geom.2 (.of_forall fun x => (h.pos x).le) (memH1Loc_sqrt h.smooth h.pos)

/-- The three energies of `Nρ` and of `ρ_N`. -/
theorem energies_mult_slow (hd : 2 ≤ d) {g : Geom} {ρ : Pos d → ℝ}
    (h : (g = .whole ∧ IsH1Density ρ) ∨ InClass g ρ) {N s : ℝ} (hN : 0 < N)
    (hs : s = N ^ (1 / d : ℝ)) :
    energyT g (mult N ρ) = s ^ 2 * energyT (slowGeom d g N) (slow ρ N) ∧
      energyB g (mult N ρ) = s ^ 2 * energyB (slowGeom d g N) (slow ρ N) ∧
      energyP g (mult N ρ) = s ^ 2 * energyP (slowGeom d g N) (slow ρ N) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hs0 : 0 < s := hs ▸ Real.rpow_pos_of_pos hN _
  have hs2 : (0 : ℝ) ≤ s ^ 2 := by positivity
  have hsd : s ^ d = N := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div, inv_mul_cancel₀ hd0, Real.rpow_one]
  have e : mult N ρ = dil s (slow ρ N) := funext fun x => by
    have h1 : N ^ (-(1 / d) : ℝ) * s = 1 := by rw [hs, ← Real.rpow_add hN]; simp
    simp only [mult, dil, slow, hsd, smul_smul, h1, one_smul]
  have conv : ∀ {a b : ℝ≥0∞}, a = ENNReal.ofReal (s ^ 2) * b → a.toReal = s ^ 2 * b.toReal :=
    fun h => by rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs2]
  cases g with
  | whole =>
    rw [e]
    exact ⟨conv (kineticInf_dilation 1 _ hs0), conv (bulk_dilation (by omega) 1 _ hs0),
      conv (gradCost_dilation _ hs0)⟩
  | periodic Λ =>
    have hc : InClass (.periodic Λ) ρ := h.resolve_left fun h => by cases h.1
    have hΛ := hc.geom.1
    have hc1 := InClass.mult hc hN
    have hc2 : InClass (.periodic (s * Λ)) (slow ρ N) := hs ▸ InClass.slow (by omega) hc hN
    have hg : slowGeom d (.periodic Λ) N = .periodic (s * Λ) := by rw [hs]; rfl
    rw [hg]
    refine ⟨conv ?_, conv ?_, conv ?_⟩
    · rw [kineticE_periodic_eq hΛ (InClass.isLatDensity hc1),
        kineticE_periodic_eq hc2.geom.1 (InClass.isLatDensity hc2), e]
      exact latInf_dilation hs0 _
    · rw [e]; exact bulkE_periodic_dilation (by omega) hs0 hΛ _
    · rw [e]; exact gradE_periodic_dilation hs0 hΛ hc2.smooth hc2.pos

/-- `B(Nρ) = N^{1+2/d} B(ρ)` and `P(Nρ) = N P(ρ)`. -/
theorem energies_mult (g : Geom) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    energyB g (mult N ρ) = N ^ (1 + 2 / d : ℝ) * energyB g ρ ∧
      energyP g (mult N ρ) = N * energyP g ρ := by
  have hp : (0 : ℝ) ≤ 1 + 2 / d := by positivity
  have hNp : 0 ≤ N ^ (1 + 2 / d : ℝ) := Real.rpow_nonneg hN.le _
  cases g with
  | whole =>
    constructor
    · rw [energyB, energyB, bulkE, bulkE, ← ENNReal.toReal_ofReal hNp, ← ENNReal.toReal_mul]
      exact congrArg _ (Kinetic.Consequences.bulk_const_mul 1 ρ hN)
    · rw [energyP, energyP, gradE, gradE, ← ENNReal.toReal_ofReal hN.le, ← ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal hN.le]
      exact congrArg _ (gradCost_const_mul hN.le ρ)
  | periodic Λ =>
    constructor
    · rw [energyB, energyB, ← ENNReal.toReal_ofReal hNp, ← ENNReal.toReal_mul]
      refine congrArg _ ?_
      simp only [bulkE, mult]
      simp_rw [ENNReal.ofReal_mul hN.le, ENNReal.mul_rpow_of_nonneg _ _ hp]
      rw [lintegral_const_mul' _ _ (by finiteness), mul_left_comm, ENNReal.ofReal_rpow_of_pos hN]
    · rw [energyP, energyP, gradE, gradE, dirichletOn_sqrt, dirichletOn_sqrt]
      have h1 := gradOn_const_mul (Q := Geom.cell d (.periodic Λ)) (ρ := ρ) hN
      rw [show mult N ρ = fun x => N * ρ x from rfl, h1, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hN.le]

end NextOrder.Loc

namespace NextOrder
open Loc

/-- **Scaling**, (2.2) and (4.1) of the paper. -/
theorem scalingRelations : ScalingRelations := fun d hd g ρ h N hN => by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set s : ℝ := N ^ (1 / d : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hN _
  set k : ℝ := N ^ (-(1 / d) : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hN _
  have hks : k * s = 1 := by rw [hk, hs, ← Real.rpow_add hN]; simp
  have hkd : k ^ d = N⁻¹ := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, neg_mul, one_div, inv_mul_cancel₀ hd0,
      Real.rpow_neg_one]
  have hs2 : N ^ (2 / d : ℝ) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 1; push_cast; ring
  obtain ⟨t1, b1, p1⟩ := energies_mult_slow hd h hN hs
  obtain ⟨b2, p2⟩ := energies_mult g ρ hN
  have hb : energyB (slowGeom d g N) (slow ρ N) = N * energyB g ρ := by
    rw [b2, Real.rpow_add hN, Real.rpow_one, hs2] at b1
    have : s ^ 2 * (N * energyB g ρ) = s ^ 2 * energyB (slowGeom d g N) (slow ρ N) := by
      rw [← b1]; ring
    exact (mul_left_cancel₀ (by positivity) this).symm
  have hp : k ^ 2 * (N * energyP g ρ) = energyP (slowGeom d g N) (slow ρ N) := by
    rw [← p2, p1, ← mul_assoc, ← mul_pow, hks, one_pow, one_mul]
  have ht : energyT (slowGeom d g N) (slow ρ N) = N * semiT g k ρ := by
    have e1 : energyT (slowGeom d g N) (slow ρ N) = k ^ 2 * energyT g (mult N ρ) := by
      rw [t1, ← mul_assoc, ← mul_pow, hks, one_pow, one_mul]
    rw [e1, semiT, pow_add, hkd, inv_inv]
    field_simp
  have hN2 : N ^ (1 - 2 / d : ℝ) = N * k ^ 2 := by
    rw [Real.rpow_sub hN, Real.rpow_one, hs2, div_eq_mul_inv]
    congr 1
    rw [← inv_pow]; congr 1
    exact (eq_inv_of_mul_eq_one_left hks).symm
  have r1 : ratio g ρ N = ratioMult g ρ N := by
    rw [ratio, ratioMult, excess, excess, t1, b1, p1, ← mul_sub,
      mul_div_mul_left _ _ (by positivity)]
  refine ⟨ht, hb, by rw [hN2, ← hp]; ring, r1, ?_⟩
  rw [ratio, excess, ht, hb, ← hp, ← mul_sub, show k ^ 2 * (N * energyP g ρ) =
    N * (k ^ 2 * energyP g ρ) by ring, mul_div_mul_left _ _ hN.ne']

end NextOrder
