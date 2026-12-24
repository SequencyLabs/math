module

public import NextOrder.Fourth.DefsRods

/-!
# T1: the trace per cell with packets

For a bounded operator `T` that commutes with the lattice, with `e_x = χ(hD)δ_x`,

  `∫_{Q×ℝ^d} ⟨χ(hD)U_zv, T χ(hD)U_zv⟩ dz = (2πh)^d ‖v‖² ∫_Q ⟨e_x, T e_x⟩ dx`.

*Proof.*  First for `T = B*B` (`R6.lintegral_pkf_cell`): expand `Bχ(hD)U_zv` in the Parseval frame
`T_a 1_Q b_m` of `Asm.tsum_inner_frame`.  A translation in the lattice moves `z`, so the sum over
`a` gives an integral over all `z`, which is `(2πh)^d ‖v‖² ‖χ(hD)B* 1_Q b_m‖²` by the resolution of
the identity.  The sum over `m` is `∫_Q ‖Be_x‖² dx` by `Asm.tsum_frame_eq`.  For general `T` use
polarisation: `⟨w,Tw⟩` is a combination of `‖(1 ± T)w‖²` and `‖(1 ± iT)w‖²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn dirichlet inner_shift_left ofReal_norm_sq)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R6

/-! ## Translations of packets -/

/-- A translation in space moves the packet. -/
theorem pk_translate {h : ℝ} (hh : 0 < h) (y : Pos d) (z : Phase d) (v : 𝓢(Pos d, ℂ)) :
    pk h (z.1 + y, z.2) v = Kinetic.shift y (pk h z v) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  refine Lp.ext ?_
  have h1 := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
    ((pkt (cen h z) v).coeFn_toLp two_ne_zero volume)
  filter_upwards [(pkt (cen h (z.1 + y, z.2)) v).coeFn_toLp two_ne_zero volume,
    Kinetic.shift_ae y (pk h z v), h1] with x e1 e2 e3
  rw [e2, pk, e1]
  refine Eq.trans ?_ e3.symm
  change _ = pkt (cen h z) v (x - y)
  rw [Op.pkt_apply (c := cen h (z.1 + y, z.2)) hs, Op.pkt_apply (c := cen h z) hs]
  simp only [cen]
  rw [show x - (z.1 + y) = x - y - z.1 by abel]

theorem pkf_translate {h : ℝ} (hh : 0 < h) (y : Pos d) (z : Phase d) (f v : 𝓢(Pos d, ℂ)) :
    pkf h (z.1 + y, z.2) f v = Kinetic.shift y (pkf h z f v) := by
  rw [pkf, pk_translate hh, pkf, Kinetic.shift_fourierMul]

theorem continuous_pk {h : ℝ} (hh : 0 < h) (v : 𝓢(Pos d, ℂ)) : Continuous fun z => pk h z v :=
  Op.continuous_toLp_pkt (Real.sqrt_pos.2 hh) v

theorem continuous_pkf {h : ℝ} (hh : 0 < h) (f v : 𝓢(Pos d, ℂ)) :
    Continuous fun z => pkf h z f v :=
  (fourierMul _ : L2 d →L[ℂ] L2 d).continuous.comp (continuous_pk hh v)

theorem pkf_chi {B : ℝ} (C : Cut d B) (h : ℝ) (z : Phase d) (v : 𝓢(Pos d, ℂ)) :
    pkf h z C.χS v = opP h C.χ (pk h z v) := by
  rw [pkf, opP]
  congr 2
  exact funext fun ζ => C.χS_apply _

/-- `(2πh)^d ‖v‖²`. -/
def pkC (h : ℝ) (v : 𝓢(Pos d, ℂ)) : ℝ :=
  (2 * Real.pi * h) ^ d * ‖v.toLp 2 (volume : Measure (Pos d))‖ ^ 2

theorem pkC_nonneg {h : ℝ} (hh : 0 < h) (v : 𝓢(Pos d, ℂ)) : 0 ≤ pkC h v := by
  have := Real.pi_pos
  unfold pkC; positivity

/-- The resolution of the identity: `∫ |⟨U_zv, w⟩|² dz = (2πh)^d ‖v‖² ‖w‖²`. -/
theorem lintegral_inner_pk {h : ℝ} (hh : 0 < h) (v : 𝓢(Pos d, ℂ)) (w : L2 d) :
    ∫⁻ z : Phase d, ‖⟪pk h z v, w⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal (pkC h v) * ‖w‖ₑ ^ 2 := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 := Op.enorm_pktLin_sq v hs hs w
  have h2 : ‖Op.pktLin v hs hs w‖ ^ 2 = Op.pktConst √h √h v * ‖w‖ ^ 2 := Op.norm_pktT_sq v hs hs w
  have h3 : Op.pktConst √h √h v = pkC h v := by rw [Op.pktConst, pkC, Real.mul_self_sqrt hh.le]
  refine h1.symm.trans ?_
  rw [← ofReal_norm_sq, h2, h3, ENNReal.ofReal_mul (pkC_nonneg hh v), ofReal_norm_sq]

/-! ## The square of one operator -/

section Cell

variable {A : Type} [AddCommGroup A] {a₀ : A →+ Pos d} {Q : Set (Pos d)}

/-- Tonelli over the cells of phase space. -/
theorem lintegral_phase_cells (hQ : IsTiling a₀ Q) {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z = ∑' a, ∫⁻ z in Q ×ˢ univ, F (z.1 + a₀ a, z.2) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable,
    Asm.lintegral_cells hQ fun x => ∫⁻ y, F (x, y)]
  refine tsum_congr fun a => ?_
  have hm : Measurable fun z : Phase d => F (z.1 + a₀ a, z.2) := hF.comp (by fun_prop)
  rw [setLIntegral_prod _ hm.aemeasurable]
  simp only [Measure.restrict_univ]

/-- T1 for `T = B*B`. -/
theorem lintegral_pkf_cell [Countable A] (hQ : IsTiling a₀ Q) {b : ℝ} (C : Cut d b)
    {B : L2 d →L[ℂ] L2 d} (hB : Asm.LatComm a₀ B) (v : 𝓢(Pos d, ℂ)) {h : ℝ} (hh : 0 < h) :
    ∫⁻ z in Q ×ˢ univ, ‖B (pkf h z C.χS v)‖ₑ ^ 2 =
      ENNReal.ofReal (pkC h v) * ∫⁻ x in Q, ‖B (pt h x C.χS)‖ₑ ^ 2 := by
  obtain ⟨s, e, -⟩ := exists_hilbertBasis ℂ (L2 d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (L2 d) := Lp.SecondCountableTopology
  have : Countable s := Kinetic.countable_basis e
  set K : s → L2 d := fun m =>
    opP h C.χ (ContinuousLinearMap.adjoint B (cut Q (e m))) with hK
  have hG (m : s) : Measurable fun z => ‖⟪pk h z v, K m⟫_ℂ‖ₑ ^ 2 :=
    ((continuous_pk hh v).inner continuous_const).measurable.eNorm.pow_const 2
  have hG' (a : A) (m : s) :
      Measurable fun z : Phase d => ‖⟪pk h (z.1 + a₀ a, z.2) v, K m⟫_ℂ‖ₑ ^ 2 :=
    (hG m).comp (by fun_prop)
  have key (z : Phase d) : ‖B (pkf h z C.χS v)‖ₑ ^ 2 =
      ∑' a, ∑' m, ‖⟪pk h (z.1 + a₀ a, z.2) v, K m⟫_ℂ‖ₑ ^ 2 := by
    rw [← Asm.tsum_inner_frame hQ e, ← (Equiv.neg A).tsum_eq]
    refine tsum_congr fun a => tsum_congr fun m => ?_
    rw [Equiv.neg_apply, inner_shift_left, map_neg, neg_neg, ← hB, ← pkf_translate hh, pkf_chi,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
      Asm.adjoint_opP, Asm.enorm_inner_comm]
  simp_rw [key]
  rw [lintegral_tsum fun a => (Measurable.tsum fun m => hG' a m).aemeasurable]
  have h1 (a : A) : ∫⁻ z in Q ×ˢ univ, ∑' m, ‖⟪pk h (z.1 + a₀ a, z.2) v, K m⟫_ℂ‖ₑ ^ 2 =
      ∑' m, ∫⁻ z in Q ×ˢ univ, ‖⟪pk h (z.1 + a₀ a, z.2) v, K m⟫_ℂ‖ₑ ^ 2 :=
    lintegral_tsum fun m => (hG' a m).aemeasurable
  simp_rw [h1]
  rw [tsum_comm]
  simp_rw [← lintegral_phase_cells hQ (hG _), lintegral_inner_pk hh]
  rw [ENNReal.tsum_mul_left, hK, Asm.tsum_frame_eq hQ e (Asm.represents_pt C hh) hB]

end Cell

/-- T1 for `T = B*B`, with real integrals. -/
theorem integral_pkf_cell {Λ : ℝ} (hΛ : 0 < Λ) {b : ℝ} (C : Cut d b) {B : L2 d →L[ℂ] L2 d}
    (hB : Asm.LatComm (latt Λ) B) (v : 𝓢(Pos d, ℂ)) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun x => ‖B (pt h x C.χS)‖ ^ 2) (Geom.cell d (.periodic Λ)) ∧
    IntegrableOn (fun z : Phase d => ‖B (pkf h z C.χS v)‖ ^ 2)
      (Geom.cell d (.periodic Λ) ×ˢ univ) ∧
    ∫ z in Geom.cell d (.periodic Λ) ×ˢ univ, ‖B (pkf h z C.χS v)‖ ^ 2 =
      pkC h v * ∫ x in Geom.cell d (.periodic Λ), ‖B (pt h x C.χS)‖ ^ 2 := by
  have c1 : Continuous fun x => ‖B (pt h x C.χS)‖ ^ 2 :=
    ((B.continuous.comp (Asm.continuous_pt h C.χS)).norm).pow 2
  have c2 : Continuous fun z : Phase d => ‖B (pkf h z C.χS v)‖ ^ 2 :=
    ((B.continuous.comp (continuous_pkf hh C.χS v)).norm).pow 2
  have h0 : 0 ≤ ∫ x in Geom.cell d (.periodic Λ), ‖B (pt h x C.χS)‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have h1 := lintegral_pkf_cell (isTiling_statementCell hΛ) C hB v hh
  simp_rw [← ofReal_norm_sq] at h1
  rw [Asm.lintegral_cell_ofReal c1 (fun _ => by positivity),
    ← ENNReal.ofReal_mul (pkC_nonneg hh v)] at h1
  refine ⟨Asm.integrableOn_periodicCell_of_continuous c1 Λ, ?_, ?_⟩
  · refine (lintegral_ofReal_ne_top_iff_integrable c2.aestronglyMeasurable
      (.of_forall fun _ => by positivity)).1 ?_
    rw [h1]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
      c2.aestronglyMeasurable, h1, ENNReal.toReal_ofReal (mul_nonneg (pkC_nonneg hh v) h0)]

/-- Polarisation: `⟨w, Tw⟩` from the squares of four operators. -/
theorem inner_eq_squares (T : L2 d →L[ℂ] L2 d) (w : L2 d) : ⟪w, T w⟫_ℂ =
    (1 / 4 : ℂ) * ((‖(1 - (-1 : ℂ) • T) w‖ ^ 2 : ℝ) : ℂ) -
      (1 / 4 : ℂ) * ((‖(1 - (1 : ℂ) • T) w‖ ^ 2 : ℝ) : ℂ) +
      ((I / 4 : ℂ) * ((‖(1 - I • T) w‖ ^ 2 : ℝ) : ℂ) -
        (I / 4 : ℂ) * ((‖(1 - (-I) • T) w‖ ^ 2 : ℝ) : ℂ)) := by
  rw [inner_eq_sum_norm_sq_div_four]
  simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, neg_smul, one_smul,
    sub_neg_eq_add, coe_algebraMap, RCLike.I_to_complex, ofReal_pow]
  ring

theorem latComm_one_sub {A : Type} [AddCommGroup A] {a₀ : A →+ Pos d} {T : L2 d →L[ℂ] L2 d}
    (hT : Asm.LatComm a₀ T) (c : ℂ) : Asm.LatComm a₀ (1 - c • T) :=
  Asm.LatComm.sub (fun _ _ => rfl) (hT.smul c)

/-- A combination of four integrable real functions. -/
theorem integral_comb {X : Type*} [MeasurableSpace X] {μ : Measure X} {f₁ f₂ f₃ f₄ : X → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (a b : ℂ) :
    Integrable (fun x => a * (f₁ x : ℂ) - a * (f₂ x : ℂ) + (b * (f₃ x : ℂ) - b * (f₄ x : ℂ))) μ ∧
    ∫ x, a * (f₁ x : ℂ) - a * (f₂ x : ℂ) + (b * (f₃ x : ℂ) - b * (f₄ x : ℂ)) ∂μ =
      a * ((∫ x, f₁ x ∂μ : ℝ) : ℂ) - a * ((∫ x, f₂ x ∂μ : ℝ) : ℂ) +
        (b * ((∫ x, f₃ x ∂μ : ℝ) : ℂ) - b * ((∫ x, f₄ x ∂μ : ℝ) : ℂ)) := by
  have i₁ : Integrable (fun x => a * (f₁ x : ℂ)) μ := (h₁.ofReal (𝕜 := ℂ)).const_mul a
  have i₂ : Integrable (fun x => a * (f₂ x : ℂ)) μ := (h₂.ofReal (𝕜 := ℂ)).const_mul a
  have i₃ : Integrable (fun x => b * (f₃ x : ℂ)) μ := (h₃.ofReal (𝕜 := ℂ)).const_mul b
  have i₄ : Integrable (fun x => b * (f₄ x : ℂ)) μ := (h₄.ofReal (𝕜 := ℂ)).const_mul b
  refine ⟨(i₁.sub i₂).add (i₃.sub i₄), ?_⟩
  refine (integral_add (i₁.sub i₂) (i₃.sub i₄)).trans ?_
  have e (f : X → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal
  refine congrArg₂ _ ((integral_sub i₁ i₂).trans ?_) ((integral_sub i₃ i₄).trans ?_) <;>
    simp only [integral_const_mul, e]

end R6

open R6

/-- T1.  **The trace per cell with packets.** -/
theorem trace_cell_packets {Λ : ℝ} (hΛ : 0 < Λ) {B : ℝ} (C : Cut d B) {T : L2 d →L[ℂ] L2 d}
    (hT : Asm.LatComm (latt Λ) T) (v : 𝓢(Pos d, ℂ)) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun z : Phase d => ⟪pkf h z C.χS v, T (pkf h z C.χS v)⟫_ℂ)
      (Geom.cell d (.periodic Λ) ×ˢ univ) ∧
    ∫ z in Geom.cell d (.periodic Λ) ×ˢ univ, ⟪pkf h z C.χS v, T (pkf h z C.χS v)⟫_ℂ =
      ((2 * Real.pi * h) ^ d * ‖v.toLp 2 (volume : Measure (Pos d))‖ ^ 2 : ℝ) *
        ∫ x in Geom.cell d (.periodic Λ), ⟪pt h x C.χS, T (pt h x C.χS)⟫_ℂ := by
  have H (c : ℂ) := integral_pkf_cell hΛ C (latComm_one_sub hT c) v hh
  obtain ⟨p₁, z₁, e₁⟩ := H (-1)
  obtain ⟨p₂, z₂, e₂⟩ := H 1
  obtain ⟨p₃, z₃, e₃⟩ := H I
  obtain ⟨p₄, z₄, e₄⟩ := H (-I)
  obtain ⟨j₁, k₁⟩ := integral_comb z₁ z₂ z₃ z₄ (1 / 4 : ℂ) (I / 4 : ℂ)
  obtain ⟨-, k₂⟩ := integral_comb p₁ p₂ p₃ p₄ (1 / 4 : ℂ) (I / 4 : ℂ)
  simp only [inner_eq_squares T]
  refine ⟨j₁, ?_⟩
  have e : (2 * Real.pi * h) ^ d * ‖v.toLp 2 (volume : Measure (Pos d))‖ ^ 2 = pkC h v := rfl
  rw [k₁, k₂, e₁, e₂, e₃, e₄, e]
  simp only [ofReal_mul]
  ring

end NextOrder.Fourth.Rods
