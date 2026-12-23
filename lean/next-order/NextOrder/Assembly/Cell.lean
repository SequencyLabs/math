module

public import NextOrder.Assembly.Defs
public import NextOrder.Assembly.Calculus
public import NextOrder.Stub.O1
public import NextOrder.Locality.Link
public import NextOrder.Locality.Trace

/-!
# The trace per cell (node A01 of ASSEMBLY)

`v : A →+ ℝ^d` is a lattice, `Q` a measurable fundamental domain (`IsTiling v Q`).

* `Asm.tsum_inner_frame`: the vectors `T_a 1_Q b_m` form a Parseval frame of `L²(ℝ^d)`, if `(b_m)`
  is an orthonormal basis.
* `Asm.tsum_frame_eq`: `∑_m ‖P B* 1_Q b_m‖² = ∫_Q ‖B e_x‖² dx`, if `(Pw)(x) = ⟨e_x, w⟩`.
* `Asm.tsum_orbit_le`: `∑_n ‖B P g_n‖² ≤ ∫_Q ‖B e_x‖² dx`, if the family `T_a g_n` satisfies
  Bessel's inequality.  This replaces `Tr_Q(P B*B P γ) ≤ Tr_Q(P B*B P)` for `0 ≤ γ ≤ 1`.
* `Asm.lower_cell`: the lower bound per cell, from an inequality for one orbital.
* `Asm.isBessel_trial`, `Asm.density_trial`: the trial family `P G 1_Q b_m`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos IsBessel dirichlet inner_shift_left shift_ae lp_enorm_sq
  aemeasurable_enorm_sq ofReal_norm_sq norm_sqrt_sq)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Asm

section Frame
variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

/-! ## The Parseval frame -/

/-- Tonelli over the cells. -/
theorem lintegral_cells (hQ : IsTiling v Q) (F : Pos d → ℝ≥0∞) :
    ∫⁻ x, F x = ∑' a, ∫⁻ x in Q, F (x + v a) := (isTiling_iff_loc.1 hQ).lintegral_eq F

theorem inner_cut (f g : L2 d) : ⟪cut Q f, g⟫_ℂ = ⟪f, cut Q g⟫_ℂ := Loc.inner_cut_left f g

theorem enorm_cut_sq (hQ : MeasurableSet Q) (f : L2 d) :
    ‖cut Q f‖ₑ ^ 2 = ∫⁻ x in Q, ‖f x‖ₑ ^ 2 := Loc.enorm_cut_sq hQ f

theorem enorm_inner_comm (x y : L2 d) : ‖⟪x, y⟫_ℂ‖ₑ = ‖⟪y, x⟫_ℂ‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

/-- **Parseval frame.**  The translates of `1_Q b_m` form a Parseval frame of `L²(ℝ^d)`. -/
theorem tsum_inner_frame (hQ : IsTiling v Q) {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) (w : L2 d) :
    ∑' a, ∑' m, ‖⟪Kinetic.shift (v a) (cut Q (b m)), w⟫_ℂ‖ₑ ^ 2 = ‖w‖ₑ ^ 2 := by
  have h1 (a : A) : ∑' m, ‖⟪Kinetic.shift (v a) (cut Q (b m)), w⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ x in Q, ‖w (x + v a)‖ₑ ^ 2 := by
    simp_rw [inner_shift_left, inner_cut]
    rw [b.tsum_eNorm_inner_sq, enorm_cut_sq hQ.measurableSet]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [shift_ae (-(v a)) w] with x hx
    rw [hx, sub_neg_eq_add]
  simp_rw [h1]
  rw [lp_enorm_sq]
  exact (lintegral_cells hQ fun x => ‖w x‖ₑ ^ 2).symm

/-! ## Operators that commute with the lattice -/

theorem LatComm.adjoint {B : L2 d →L[ℂ] L2 d} (h : LatComm v B) :
    LatComm v (ContinuousLinearMap.adjoint B) := fun a f => by
  refine ext_inner_right ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_shift_left, inner_shift_left,
    ContinuousLinearMap.adjoint_inner_left, ← map_neg, h]

/-- The commutation relation as an identity of operators. -/
theorem latComm_iff {B : L2 d →L[ℂ] L2 d} : LatComm v B ↔ ∀ a, Commute B
    ((Kinetic.shift (v a) : L2 d ≃ₗᵢ[ℂ] L2 d).toContinuousLinearEquiv : L2 d →L[ℂ] L2 d) :=
  ⟨fun h a => ContinuousLinearMap.ext fun f => h a f, fun h a f =>
    congrArg (fun T : L2 d →L[ℂ] L2 d => T f) (h a)⟩

theorem LatComm.fcal {B : L2 d →L[ℂ] L2 d} (h : LatComm v B) (f : ℝ → ℝ) :
    LatComm v (NextOrder.fcal f B) :=
  latComm_iff.2 fun a => fcal_commute (latComm_iff.1 h a) f

theorem LatComm.opSqrt {N : L2 d →L[ℂ] L2 d} (h : LatComm v N) : LatComm v (Kinetic.opSqrt N) :=
  latComm_iff.2 fun a => opSqrt_commute (latComm_iff.1 h a)

theorem LatComm.sub {B C : L2 d →L[ℂ] L2 d} (hB : LatComm v B) (hC : LatComm v C) :
    LatComm v (B - C) := fun a f => by
  change B _ - C _ = Kinetic.shift (v a) (B f - C f)
  rw [hB, hC, map_sub]

theorem LatComm.smul {B : L2 d →L[ℂ] L2 d} (hB : LatComm v B) (c : ℂ) : LatComm v (c • B) :=
  fun a f => by
    change c • B _ = Kinetic.shift (v a) (c • B f)
    rw [hB, map_smul]

theorem LatComm.mul {B C : L2 d →L[ℂ] L2 d} (hB : LatComm v B) (hC : LatComm v C) :
    LatComm v (B * C) := fun a f => by
  change B (C _) = Kinetic.shift (v a) (B (C f))
  rw [hC, hB]

theorem latComm_opP (h : ℝ) (G : Pos d → ℝ) : LatComm v (opP h G) := fun _ _ =>
  (Kinetic.shift_fourierMul _ _ _).symm

theorem latComm_opX {U : Pos d → ℝ} (hU : MemLp (fun x => (U x : ℂ)) ∞ (volume : Measure (Pos d)))
    (hp : ∀ a x, U (x + v a) = U x) : LatComm v (opX U) := fun a f => by
  rw [opX, Kinetic.shift_mulFn hU]
  congr 2
  funext x
  have := hp a (x - v a)
  rw [sub_add_cancel] at this
  rw [this]

theorem latComm_ham {U : Pos d → ℝ} (hU : MemLp (fun x => (U x : ℂ)) ∞ (volume : Measure (Pos d)))
    (hp : ∀ a x, U (x + v a) = U x) (h : ℝ) (m : Pos d → ℝ) : LatComm v (ham h m U) :=
  (latComm_opP h m).sub (latComm_opX hU hp)

theorem latComm_hamh {U : Pos d → ℝ} (hU : MemLp (fun x => (U x : ℂ)) ∞ (volume : Measure (Pos d)))
    (hp : ∀ a x, U (x + v a) = U x) (h : ℝ) (m : Pos d → ℝ) : LatComm v (hamh h m U) :=
  (latComm_ham hU hp h m).smul _

/-! ## The vectors `e_x = χ(hD)δ_x` -/

theorem ptS_coe {h : ℝ} (hh : h ≠ 0) (f : 𝓢(Pos d, ℂ)) :
    (ptS h f : Pos d → ℂ) = fun ζ => f ((2 * Real.pi * h) • ζ) := by
  rw [ptS, dite_eq_left hh]
  rfl

theorem _root_.NextOrder.Cut.χS_apply {B : ℝ} (C : Cut d B) (p : Pos d) : C.χS p = (C.χ p : ℂ) :=
  Kinetic.toTest_apply C.χ_smooth C.χ_compact p

theorem _root_.NextOrder.Cut.conj_χS {B : ℝ} (C : Cut d B) (p : Pos d) : conj (C.χS p) = C.χS p :=
  Kinetic.conj_toTest _ _

theorem pt_covariant (h : ℝ) (f : 𝓢(Pos d, ℂ)) (y x : Pos d) :
    pt h (x + y) f = Kinetic.shift y (pt h x f) := by
  rw [pt, pt, Kinetic.shift_shift, add_comm]

theorem continuous_pt (h : ℝ) (f : 𝓢(Pos d, ℂ)) : Continuous fun x => pt h x f :=
  Kinetic.continuous_shift _

/-- `χ(hD)` and the vectors `e_x = χ(hD)δ_x`. -/
theorem represents_pt {B : ℝ} (C : Cut d B) {h : ℝ} (hh : 0 < h) :
    Represents v (opP h C.χ) fun x => pt h x C.χS := by
  refine ⟨fun w => ?_, fun a x => pt_covariant h _ _ _, continuous_pt h _⟩
  have h1 := Kinetic.fourierMul_ae_eq_inner (m := ptS h C.χS)
    (fun ζ => by rw [ptS_coe hh.ne', C.conj_χS]) w
  have h2 : (ptS h C.χS : Pos d → ℂ) = fun ζ => (C.χ ((2 * Real.pi * h) • ζ) : ℂ) := by
    rw [ptS_coe hh.ne']
    exact funext fun ζ => C.χS_apply _
  rw [h2] at h1
  exact h1

theorem adjoint_opP (h : ℝ) (G : Pos d → ℝ) :
    ContinuousLinearMap.adjoint (opP h G) = opP h G := (Op.isSelfAdjoint_opP h G).adjoint_eq

end Frame

/-! ## The trace per cell -/

section Trace
variable {A : Type} [AddCommGroup A] [Countable A] {v : A →+ Pos d} {Q : Set (Pos d)}

/-- **Trace per cell of `P B*B P*`**, computed with the frame. -/
theorem tsum_frame_eq (hQ : IsTiling v Q) {κ : Type} [Countable κ]
    (b : HilbertBasis κ ℂ (L2 d))
    {P B : L2 d →L[ℂ] L2 d} {e : Pos d → L2 d} (hP : Represents v P e) (hB : LatComm v B) :
    ∑' m, ‖P (ContinuousLinearMap.adjoint B (cut Q (b m)))‖ₑ ^ 2 =
      ∫⁻ x in Q, ‖B (e x)‖ₑ ^ 2 := by
  have h1 (m : κ) : ‖P (ContinuousLinearMap.adjoint B (cut Q (b m)))‖ₑ ^ 2 =
      ∑' a, ∫⁻ x in Q, ‖⟪Kinetic.shift (v (-a)) (cut Q (b m)), B (e x)⟫_ℂ‖ₑ ^ 2 := by
    rw [lp_enorm_sq, lintegral_congr_ae ((hP.ae_eq _).mono fun x hx => by rw [hx]),
      lintegral_cells hQ]
    refine tsum_congr fun a => lintegral_congr fun x => ?_
    change ‖⟪e (x + v a), _⟫_ℂ‖ₑ ^ 2 = _
    rw [hP.covariant, ContinuousLinearMap.adjoint_inner_right, hB, inner_shift_left, map_neg,
      enorm_inner_comm]
  simp_rw [h1]
  rw [tsum_comm]
  have hm (a : A) (m : κ) : Measurable fun x =>
      ‖⟪Kinetic.shift (v (-a)) (cut Q (b m)), B (e x)⟫_ℂ‖ₑ ^ 2 :=
    (continuous_const.inner (B.continuous.comp hP.continuous)).measurable.eNorm.pow_const 2
  calc ∑' a, ∑' m, ∫⁻ x in Q, ‖⟪Kinetic.shift (v (-a)) (cut Q (b m)), B (e x)⟫_ℂ‖ₑ ^ 2
      = ∫⁻ x in Q, ∑' a, ∑' m, ‖⟪Kinetic.shift (v (-a)) (cut Q (b m)), B (e x)⟫_ℂ‖ₑ ^ 2 := by
        rw [lintegral_tsum fun a => (Measurable.tsum fun m => hm a m).aemeasurable]
        exact tsum_congr fun a => (lintegral_tsum fun m => (hm a m).aemeasurable).symm
    _ = _ := lintegral_congr fun x => by
        rw [← tsum_inner_frame hQ b (B (e x))]
        exact (Equiv.neg A).tsum_eq fun a =>
          ∑' m, ‖⟪Kinetic.shift (v a) (cut Q (b m)), B (e x)⟫_ℂ‖ₑ ^ 2

/-- **Bessel's inequality for the trace per cell**: the replacement for
`Tr_Q(P B*B P γ) ≤ Tr_Q(P B*B P)`, `0 ≤ γ ≤ 1`. -/
theorem tsum_orbit_le (hQ : IsTiling v Q) {ι : Type} [Countable ι] {g : ι → L2 d}
    (hg : IsBessel (orbit v g)) {P B : L2 d →L[ℂ] L2 d} {e : Pos d → L2 d}
    (hPs : ContinuousLinearMap.adjoint P = P) (hP : Represents v P e) (hB : LatComm v B)
    (hPc : LatComm v P) : ∑' n, ‖B (P (g n))‖ₑ ^ 2 ≤ ∫⁻ x in Q, ‖B (e x)‖ₑ ^ 2 := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (L2 d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (L2 d) := Lp.SecondCountableTopology
  have : Countable s := Kinetic.countable_basis b
  rw [← tsum_frame_eq hQ b hP hB]
  set K : s → L2 d := fun m => P (ContinuousLinearMap.adjoint B (cut Q (b m))) with hK
  calc ∑' n, ‖B (P (g n))‖ₑ ^ 2
      = ∑' n, ∑' a, ∑' m, ‖⟪Kinetic.shift (v a) (cut Q (b m)), B (P (g n))⟫_ℂ‖ₑ ^ 2 :=
        tsum_congr fun n => (tsum_inner_frame hQ b _).symm
    _ = ∑' n, ∑' a, ∑' m, ‖⟪orbit v g (-a, n), K m⟫_ℂ‖ₑ ^ 2 := by
        refine tsum_congr fun n => tsum_congr fun a => tsum_congr fun m => ?_
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
          hPs, hB.adjoint, hPc, inner_shift_left, enorm_inner_comm, orbit, map_neg]
    _ = ∑' m, ∑' p, ‖⟪orbit v g p, K m⟫_ℂ‖ₑ ^ 2 := by
        have h (n : ι) : ∑' a, ∑' m, ‖⟪orbit v g (-a, n), K m⟫_ℂ‖ₑ ^ 2 =
            ∑' m, ∑' a, ‖⟪orbit v g (a, n), K m⟫_ℂ‖ₑ ^ 2 := by
          rw [tsum_comm]
          exact tsum_congr fun m =>
            (Equiv.neg A).tsum_eq fun a => ‖⟪orbit v g (a, n), K m⟫_ℂ‖ₑ ^ 2
        simp_rw [h]
        rw [tsum_comm]
        refine tsum_congr fun m => ?_
        rw [tsum_comm, ← tsum_prod' (f := fun p => ‖⟪orbit v g p, K m⟫_ℂ‖ₑ ^ 2)]
    _ ≤ _ := tsum_le_tsum fun m => hg _

/-! ## Lower bound: from one orbital to the cell -/

/-- The potential term: `∑_n ∫ U |g_n|² = ∫_Q U ρ`. -/
theorem tsum_potential (hQ : IsTiling v Q) {g : ℕ → L2 d} {r : Pos d → ℝ}
    (hr : ∀ᵐ x, ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (r x)) {U : Pos d → ℝ≥0∞}
    (hU : Measurable U) (hp : ∀ a x, U (x + v a) = U x) :
    ∑' n, ∫⁻ x, U x * ‖g n x‖ₑ ^ 2 = ∫⁻ x in Q, U x * ENNReal.ofReal (r x) := by
  have h1 (n : ℕ) : ∫⁻ x, U x * ‖g n x‖ₑ ^ 2 =
      ∑' a, ∫⁻ x in Q, U x * ‖orbit v g (a, n) x‖ₑ ^ 2 := by
    rw [lintegral_cells hQ, ← (Equiv.neg A).tsum_eq]
    refine tsum_congr fun a => lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [shift_ae (v a) (g n)] with x hx
    rw [orbit, hx, hp, Equiv.neg_apply, map_neg, sub_eq_add_neg]
  simp_rw [h1]
  rw [tsum_comm, ← tsum_prod' (f := fun p => ∫⁻ x in Q, U x * ‖orbit v g p x‖ₑ ^ 2)]
  refine (lintegral_tsum (f := fun (p : A × ℕ) x => U x * ‖orbit v g p x‖ₑ ^ 2) fun p =>
    (hU.aemeasurable.mul (aemeasurable_enorm_sq (orbit v g p))).restrict).symm.trans ?_
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hr] with x hx
  rw [ENNReal.tsum_mul_left, ← hx]

/-- **The core of the lower bound**: from the inequality `h1` for one orbital to one cell. -/
theorem lower_cell {B : ℝ} (C : Cut d B) (hQ : IsTiling v Q) {g : ℕ → L2 d}
    (hg : IsBessel (orbit v g)) {r : Pos d → ℝ}
    (hr : ∀ᵐ x, ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (r x)) {h : ℝ} (hh : 0 < h)
    {N : L2 d →L[ℂ] L2 d} (hN : 0 ≤ N) (hNc : LatComm v N) {U : Pos d → ℝ} (hU : Measurable U)
    (hp : ∀ a x, U (x + v a) = U x) {a b : ℝ≥0∞}
    (h1 : ∀ f : L2 d, ∫⁻ x, ENNReal.ofReal (U x) * ‖f x‖ₑ ^ 2 ≤ a * dirichlet (f : Pos d → ℂ) +
      b * ENNReal.ofReal (⟪opP h C.χ f, N (opP h C.χ f)⟫_ℂ).re) :
    ∫⁻ x in Q, ENNReal.ofReal (U x) * ENNReal.ofReal (r x) ≤ a * ∑' n, dirichlet (g n : Pos d → ℂ) +
      b * ∫⁻ x in Q, ENNReal.ofReal (⟪pt h x C.χS, N (pt h x C.χS)⟫_ℂ).re := by
  have key (y : L2 d) : ENNReal.ofReal (⟪y, N y⟫_ℂ).re = ‖Kinetic.opSqrt N y‖ₑ ^ 2 := by
    rw [← norm_sqrt_sq hN, ofReal_norm_sq]
  rw [← tsum_potential (U := fun x => ENNReal.ofReal (U x)) hQ hr
    (ENNReal.measurable_ofReal.comp hU) fun a x => by simp only [hp]]
  refine (tsum_le_tsum fun n => h1 (g n)).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  gcongr
  simp_rw [key]
  exact tsum_orbit_le hQ hg (adjoint_opP h _) (represents_pt C hh) hNc.opSqrt (latComm_opP h _)

/-! ## Upper bound: the trial family `P G 1_Q b_m` -/

omit [Countable A] in
theorem orbit_trial {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) {P G : L2 d →L[ℂ] L2 d}
    (hP : LatComm v P) (hG : LatComm v G) (p : A × κ) :
    orbit v (fun m => P (G (cut Q (b m)))) p =
      P (G (Kinetic.shift (v p.1) (cut Q (b p.2)))) := by
  rw [orbit, hG, hP]

omit [Countable A] in
/-- The trial family `P G 1_Q b_m` satisfies Bessel's inequality. -/
theorem isBessel_trial (hQ : IsTiling v Q) {κ : Type} (b : HilbertBasis κ ℂ (L2 d))
    {P G : L2 d →L[ℂ] L2 d} (hP : LatComm v P) (hG : LatComm v G) (hP1 : ‖P‖ ≤ 1) (hG1 : ‖G‖ ≤ 1) :
    IsBessel (orbit v fun m => P (G (cut Q (b m)))) := fun f => by
  simp_rw [orbit_trial b hP hG, ← ContinuousLinearMap.adjoint_inner_right P,
    ← ContinuousLinearMap.adjoint_inner_right G]
  rw [tsum_prod', tsum_inner_frame hQ b]
  have h1 : ‖ContinuousLinearMap.adjoint G (ContinuousLinearMap.adjoint P f)‖ ≤ ‖f‖ := by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (c := 1) ?_ _).trans ?_
    · rwa [LinearIsometryEquiv.norm_map]
    rw [one_mul]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (c := 1) ?_ _).trans (one_mul _).le
    rwa [LinearIsometryEquiv.norm_map]
  gcongr
  exact eNorm_le_iff_norm_le.2 h1

/-- The density of the trial family: `∑_{a,m} |(T_a P G 1_Q b_m)(x)|² = ‖G e_x‖²`. -/
theorem density_trial (hQ : IsTiling v Q) {κ : Type} [Countable κ]
    (b : HilbertBasis κ ℂ (L2 d))
    {P G : L2 d →L[ℂ] L2 d} {e : Pos d → L2 d} (hP : Represents v P e) (hPc : LatComm v P)
    (hG : LatComm v G) (hGs : ContinuousLinearMap.adjoint G = G) :
    ∀ᵐ x, ∑' p, ‖orbit v (fun m => P (G (cut Q (b m)))) p x‖ₑ ^ 2 = ‖G (e x)‖ₑ ^ 2 := by
  have h1 : ∀ᵐ x, ∀ p : A × κ, orbit v (fun m => P (G (cut Q (b m)))) p x =
      ⟪e x, G (Kinetic.shift (v p.1) (cut Q (b p.2)))⟫_ℂ := by
    rw [ae_all_iff]
    intro p
    rw [orbit_trial b hPc hG]
    exact hP.ae_eq _
  filter_upwards [h1] with x hx
  simp_rw [hx]
  rw [tsum_prod', ← tsum_inner_frame hQ b (G (e x))]
  refine tsum_congr fun a => tsum_congr fun m => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, hGs, enorm_inner_comm]

end Trace

end Asm

end NextOrder
