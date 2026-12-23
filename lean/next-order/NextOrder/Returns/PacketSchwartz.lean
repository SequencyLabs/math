module

public import NextOrder.Stub.O1
public import NextOrder.Stub.O4
public import NextOrder.Stub.R1
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# Packets on Schwartz functions

Node PKS of `notes/plan/RETURNS.md`.  The packet is `U_z v = h^{-d/4} e^{iξ·(x-q)/h} v((x-q)/√h)`,
`z = (q,ξ)`, and `g_η(y) = e^{iη·y - |y|²/2}`.

* `fourier_pkt`: `𝓕(U_z v)(ζ) = h^{d/4} e^{-2πi q·ζ} v^(√h ζ - ξ/(2π√h))`;
* `pk_ops`: `m(hD)U_z v = U_z m(ξ+√hD)v`, `F(x)U_z v = U_z F(q+√h y)v`, `‖U_z v‖ = ‖v‖`;
* `inner_pt_pk`: the packet `U_z v` at a point, as an integral over the momentum;
* `pk_shift`: `U_{(x,p+√hu e)} g_0 = U_{(x,p)} g_{ue}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos fourierMul mulFn checkLp fourierMul_congr fourier_fourierMul_ae fourier_injective
  fourier_shift_ae fourier_checkLp_ae)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Ret

/-! ## 1. The Fourier transform of a packet -/

/-- The substitution `x = q + a y`. -/
theorem integral_comp_packet (H : Pos d → ℂ) (q : Pos d) {a : ℝ} (ha : 0 < a) :
    ∫ x, H (a⁻¹ • (x - q)) = ((a ^ d : ℝ) : ℂ) * ∫ y, H y := by
  rw [integral_sub_right_eq_self (fun x => H (a⁻¹ • x)) q, Measure.integral_comp_inv_smul,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul]

/-- `𝓕(U v)(ζ) = a^{d/2} e^{-2πi q·ζ} v^(a ζ - ξ/(2πb))` for a packet with the centre
`(q,ξ,a,b)`. -/
theorem fourier_pktFn {c : Cen d} (ha : 0 < c.a) (hb : 0 < c.b) (v : Pos d → ℂ) (ζ : Pos d) :
    𝓕 (pktFn c v) ζ = ((c.a ^ (d / 2 : ℝ) : ℝ) : ℂ) *
      cexp (-(2 * Real.pi * I) * ((⟪c.q, ζ⟫_ℝ : ℝ) : ℂ)) *
        𝓕 v (c.a • ζ - (2 * Real.pi * c.b)⁻¹ • c.ξ) := by
  have hpi := Real.pi_pos
  have h1 : ∀ x, cexp ((↑(-2 * Real.pi * ⟪x, ζ⟫_ℝ) * I)) • pktFn c v x =
      (fun y : Pos d => ((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (-(2 * Real.pi * I) * ((⟪c.q, ζ⟫_ℝ : ℝ) : ℂ)) *
        (cexp ((↑(-2 * Real.pi * ⟪y, c.a • ζ - (2 * Real.pi * c.b)⁻¹ • c.ξ⟫_ℝ) * I)) • v y))
          (c.a⁻¹ • (x - c.q)) := by
    intro x
    have e : x = c.q + c.a • (c.a⁻¹ • (x - c.q)) := by
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
    simp only [pktFn, smul_eq_mul]
    generalize c.a⁻¹ • (x - c.q) = y at e ⊢
    have e' : x - c.q = c.a • y := by rw [e, add_sub_cancel_left]
    have h2 : cexp ((↑(-2 * Real.pi * ⟪x, ζ⟫_ℝ) * I)) *
        cexp (I * ((⟪c.ξ, x - c.q⟫_ℝ / (c.a * c.b) : ℝ) : ℂ)) =
        cexp (-(2 * Real.pi * I) * ((⟪c.q, ζ⟫_ℝ : ℝ) : ℂ)) *
          cexp ((↑(-2 * Real.pi * ⟪y, c.a • ζ - (2 * Real.pi * c.b)⁻¹ • c.ξ⟫_ℝ) * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h3 : -2 * Real.pi * ⟪x, ζ⟫_ℝ + ⟪c.ξ, x - c.q⟫_ℝ / (c.a * c.b) =
          -(2 * Real.pi) * ⟪c.q, ζ⟫_ℝ +
            -2 * Real.pi * ⟪y, c.a • ζ - (2 * Real.pi * c.b)⁻¹ • c.ξ⟫_ℝ := by
        have e2 : ⟪x, ζ⟫_ℝ = ⟪c.q, ζ⟫_ℝ + c.a * ⟪y, ζ⟫_ℝ := by
          rw [e, inner_add_left, real_inner_smul_left]
        rw [e', e2, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm c.ξ y]
        field_simp
        ring
      have h4 := congrArg (fun r : ℝ => (r : ℂ) * I) h3
      push_cast at h4 ⊢
      linear_combination h4
    linear_combination ((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) * v y * h2
  rw [Real.fourier_eq', integral_congr_ae (.of_forall h1), integral_comp_packet
    (fun y : Pos d => ((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) *
      cexp (-(2 * Real.pi * I) * ((⟪c.q, ζ⟫_ℝ : ℝ) : ℂ)) *
      (cexp ((↑(-2 * Real.pi * ⟪y, c.a • ζ - (2 * Real.pi * c.b)⁻¹ • c.ξ⟫_ℝ) * I)) • v y)) _ ha,
    integral_const_mul, Real.fourier_eq', ← mul_assoc, ← mul_assoc, ← ofReal_mul]
  congr 4
  rw [← Real.rpow_natCast, ← Real.rpow_add ha]
  congr 1; ring

theorem sqrt_rpow {h : ℝ} (hh : 0 < h) (s : ℝ) : √h ^ s = h ^ (s / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring

/-- PKS (a).  `𝓕(U_z v)(ζ) = h^{d/4} e^{-2πi q·ζ} v^(√h ζ - ξ/(2π√h))`. -/
theorem fourier_pkt {h : ℝ} (hh : 0 < h) (z : Phase d) (v : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    𝓕 (pkt (cen h z) v) ζ = ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
      cexp (-(2 * Real.pi * I) * ((⟪z.1, ζ⟫_ℝ : ℝ) : ℂ)) *
        𝓕 v (√h • ζ - (2 * Real.pi * √h)⁻¹ • z.2) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  rw [SchwartzMap.fourier_coe, Op.pkt_coe (c := cen h z) hs,
    fourier_pktFn (c := cen h z) hs hs, SchwartzMap.fourier_coe]
  simp only [cen]
  rw [sqrt_rpow hh, div_div, show (2 : ℝ) * 2 = 4 by norm_num]

/-- PKS (a), in `L²`. -/
theorem fourier_pk_ae {h : ℝ} (hh : 0 < h) (z : Phase d) (v : 𝓢(Pos d, ℂ)) :
    (𝓕 (pk h z v) : L2 d) =ᵐ[volume] fun ζ => ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
      cexp (-(2 * Real.pi * I) * ((⟪z.1, ζ⟫_ℝ : ℝ) : ℂ)) *
        𝓕 v (√h • ζ - (2 * Real.pi * √h)⁻¹ • z.2) := by
  rw [pk, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (pkt (cen h z) v)).coeFn_toLp two_ne_zero volume] with ζ h1
  rw [h1, fourier_pkt hh]

/-! ## 2. Functions of `x` and of `hD` on packets -/

theorem temperate_affine {G : Pos d → ℂ} (hG : G.HasTemperateGrowth) (p : Pos d) (r : ℝ) :
    (fun κ : Pos d => G (p + r • κ)).HasTemperateGrowth := by
  refine hG.comp (g := G) (f := fun κ : Pos d => p + r • κ) ?_
  fun_prop

theorem exists_norm_le_schwartz (f : 𝓢(Pos d, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖f p‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := f.decay 0 0
  exact ⟨C, hC.le, fun p => by simpa using h p⟩

theorem memLp_top_schwartz_smul (f : 𝓢(Pos d, ℂ)) (r : ℝ) :
    MemLp (fun ζ : Pos d => f (r • ζ)) ∞ volume := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_schwartz f
  exact memLp_top_of_bound (f.continuous.comp (continuous_const_smul r)).aestronglyMeasurable C
    (.of_forall fun ζ => hC _)

/-- PKS (b).  `G(hD)U_z v = U_z G(ξ+√hD)v`. -/
theorem fourierMul_pk {G : Pos d → ℂ} (hG : G.HasTemperateGrowth)
    {h : ℝ} (hb : MemLp (fun ζ : Pos d => G ((2 * Real.pi * h) • ζ)) ∞ volume)
    (hh : 0 < h) (z : Phase d) (v : 𝓢(Pos d, ℂ)) :
    fourierMul (fun ζ => G ((2 * Real.pi * h) • ζ)) (pk h z v) =
      pk h z (SchwartzMap.fourierMultiplierCLM ℂ
        (fun κ => G (z.2 + (2 * Real.pi * √h) • κ)) v) := by
  have hpi := Real.pi_pos
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  refine fourier_injective (Lp.ext ?_)
  filter_upwards [fourier_fourierMul_ae hb (pk h z v), fourier_pk_ae hh z v,
    fourier_pk_ae hh z (SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => G (z.2 + (2 * Real.pi * √h) • κ)) v)] with ζ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (temperate_affine hG _ _)]
  have e : z.2 + (2 * Real.pi * √h) • (√h • ζ - (2 * Real.pi * √h)⁻¹ • z.2) =
      (2 * Real.pi * h) • ζ := by
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
      add_sub_cancel, mul_assoc, Real.mul_self_sqrt hh.le]
  rw [e, smul_eq_mul, smul_eq_mul]
  ring

/-- PKS (b).  `F(x)U_z v = U_z F(q+√h y)v`. -/
theorem mulFn_pk {F : Pos d → ℂ} (hF : F.HasTemperateGrowth) (hb : MemLp F ∞ volume)
    {h : ℝ} (hh : 0 < h) (z : Phase d) (v : 𝓢(Pos d, ℂ)) :
    mulFn F (pk h z v) =
      pk h z (SchwartzMap.smulLeftCLM ℂ (fun y => F (z.1 + √h • y)) v) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  refine Lp.ext ?_
  filter_upwards [Kinetic.mulFn_ae hb (pk h z v),
    (pkt (cen h z) v).coeFn_toLp two_ne_zero volume,
    (pkt (cen h z) (SchwartzMap.smulLeftCLM ℂ
      (fun y => F (z.1 + √h • y)) v)).coeFn_toLp two_ne_zero volume] with x h1 h2 h3
  rw [h1, pk, pk, h2, h3, Op.pkt_coe (c := cen h z) hs, Op.pkt_coe (c := cen h z) hs, pktFn, pktFn,
    SchwartzMap.smulLeftCLM_apply_apply (temperate_affine hF _ _)]
  have e : z.1 + √h • ((cen h z).a⁻¹ • (x - (cen h z).q)) = x := by
    simp only [cen]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  rw [e, smul_eq_mul, smul_eq_mul]
  ring

/-- PKS.  Functions of `x` and of `hD` on packets. -/
theorem pk_ops {m U : Pos d → ℝ} {Bn : ℕ → ℝ} (hm : CbB 1 Bn m) (hU : CbB 1 Bn U) {h : ℝ}
    (hh : 0 < h) (z : Phase d) (v : 𝓢(Pos d, ℂ)) :
    opP h m (pk h z v) = pk h z (SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => (m (z.2 + (2 * Real.pi * √h) • κ) : ℂ)) v) ∧
    opX U (pk h z v) = pk h z (SchwartzMap.smulLeftCLM ℂ (fun y => (U (z.1 + √h • y) : ℂ)) v) ∧
    (∀ f : 𝓢(Pos d, ℂ), pkf h z f v = pk h z (SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => f (z.2 + (2 * Real.pi * √h) • κ)) v)) ∧
    ‖pk h z v‖ = ‖v.toLp 2 (volume : Measure (Pos d))‖ := by
  refine ⟨fourierMul_pk (hm.temperate one_pos) (hm.memLp_smul _) hh z v,
    mulFn_pk (hU.temperate one_pos) hU.memLp hh z v, fun f => ?_,
    Op.norm_pkt (c := cen h z) (Real.sqrt_pos.2 hh) v⟩
  refine fourierMul_pk f.hasTemperateGrowth ?_ hh z v
  exact memLp_top_schwartz_smul f _

/-! ## 3. Point vectors and packets -/

/-- `ptS h f` is the function `ζ ↦ f(2πhζ)`. -/
theorem ptS_apply {h : ℝ} (hh : 0 < h) (f : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    ptS h f ζ = f ((2 * Real.pi * h) • ζ) := by
  rw [ptS, dite_eq_left hh.ne']; rfl

/-- The Fourier transform of `f(hD)δ_x` is `ζ ↦ e^{-2πi x·ζ} f(2πhζ)`. -/
theorem fourier_pt_ae {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    (𝓕 (pt h x f) : L2 d) =ᵐ[volume] fun ζ =>
      cexp (-(2 * Real.pi * I) * ((⟪x, ζ⟫_ℝ : ℝ) : ℂ)) * f ((2 * Real.pi * h) • ζ) := by
  rw [pt]
  filter_upwards [fourier_shift_ae x (checkLp (ptS h f)), fourier_checkLp_ae (ptS h f)]
    with ζ h1 h2
  rw [h1, h2, ptS_apply hh, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  push_cast; ring

/-- PKS.  A packet at a point. -/
theorem inner_pt_pk (f v : 𝓢(Pos d, ℂ)) {h : ℝ} (hh : 0 < h) (x : Pos d) (z : Phase d) :
    ⟪pt h x f, pk h z v⟫_ℂ = ((h ^ (-(d / 4 : ℝ)) : ℝ) : ℂ) *
      cexp (I * ((⟪z.2, x - z.1⟫_ℝ / h : ℝ) : ℂ)) *
      ∫ κ : Pos d, conj (f (z.2 + (2 * Real.pi * √h) • κ)) * 𝓕 (v : Pos d → ℂ) κ *
        cexp (2 * Real.pi * I * ((⟪κ, (√h)⁻¹ • (x - z.1)⟫_ℝ : ℝ) : ℂ)) := by
  have hpi := Real.pi_pos
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Pos d → ℂ, ∀ κ, Φ κ = ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
        cexp (I * ((⟪z.2, x - z.1⟫_ℝ / h : ℝ) : ℂ)) *
        (conj (f (z.2 + (2 * Real.pi * √h) • κ)) * 𝓕 (v : Pos d → ℂ) κ *
          cexp (2 * Real.pi * I * ((⟪κ, (√h)⁻¹ • (x - z.1)⟫_ℝ : ℝ) : ℂ))) := ⟨_, fun κ => rfl⟩
  have h1 : ∀ᵐ ζ : Pos d, ⟪(𝓕 (pt h x f) : L2 d) ζ, (𝓕 (pk h z v) : L2 d) ζ⟫_ℂ =
      Φ ((√h)⁻¹⁻¹ • (ζ - (2 * Real.pi * h)⁻¹ • z.2)) := by
    filter_upwards [fourier_pt_ae hh x f, fourier_pk_ae hh z v] with ζ h1 h2
    have e1 : (√h)⁻¹⁻¹ • (ζ - (2 * Real.pi * h)⁻¹ • z.2) =
        √h • ζ - (2 * Real.pi * √h)⁻¹ • z.2 := by
      rw [inv_inv, smul_sub, smul_smul]
      congr 2
      rw [show 2 * Real.pi * h = 2 * Real.pi * √h * √h by rw [mul_assoc _ (√h), hss]]
      field_simp
    have e2 : z.2 + (2 * Real.pi * √h) • (√h • ζ - (2 * Real.pi * √h)⁻¹ • z.2) =
        (2 * Real.pi * h) • ζ := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
        add_sub_cancel, mul_assoc, hss]
    rw [hΦ, e1, e2, h1, h2, RCLike.inner_apply, map_mul, ← Complex.exp_conj,
      SchwartzMap.fourier_coe]
    have e3 : cexp (-(2 * Real.pi * I) * ((⟪z.1, ζ⟫_ℝ : ℝ) : ℂ)) *
        cexp (conj (-(2 * Real.pi * I) * ((⟪x, ζ⟫_ℝ : ℝ) : ℂ))) =
        cexp (I * ((⟪z.2, x - z.1⟫_ℝ / h : ℝ) : ℂ)) *
          cexp (2 * Real.pi * I * ((⟪√h • ζ - (2 * Real.pi * √h)⁻¹ • z.2,
            (√h)⁻¹ • (x - z.1)⟫_ℝ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h3 : 2 * Real.pi * (⟪x, ζ⟫_ℝ - ⟪z.1, ζ⟫_ℝ) = ⟪z.2, x - z.1⟫_ℝ / h +
          2 * Real.pi * ⟪√h • ζ - (2 * Real.pi * √h)⁻¹ • z.2, (√h)⁻¹ • (x - z.1)⟫_ℝ := by
        have e5 : ⟪z.2, x - z.1⟫_ℝ / h = ⟪z.2, x - z.1⟫_ℝ / (√h * √h) := by rw [hss]
        rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          ← inner_sub_left, real_inner_comm ζ (x - z.1), e5]
        field_simp
        ring
      have h4 := congrArg (fun r : ℝ => (r : ℂ) * I) h3
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast at h4 ⊢
      linear_combination h4
    linear_combination ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * conj (f ((2 * Real.pi * h) • ζ)) *
      𝓕 (v : Pos d → ℂ) (√h • ζ - (2 * Real.pi * √h)⁻¹ • z.2) * e3
  rw [integral_congr_ae h1, integral_comp_packet Φ _ (inv_pos.2 hs)]
  simp only [hΦ]
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc, ← ofReal_mul]
  congr 3
  rw [inv_pow, ← Real.rpow_natCast, sqrt_rpow hh, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
  congr 1; ring

/-- PKS.  Change of the base point in momentum. -/
theorem pk_shift {h : ℝ} (hh : 0 < h) (x p e : Pos d) (u : ℝ) :
    pk h (x, p + (√h * u) • e) (gau0 0) = pk h (x, p) (gau0 (u • e)) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have h1 : pkt (cen h (x, p + (√h * u) • e)) (gau0 0) = pkt (cen h (x, p)) (gau0 (u • e)) := by
    ext y
    rw [Op.pkt_coe (c := cen h _) hs, Op.pkt_coe (c := cen h _) hs]
    simp only [pktFn, cen, gau0_apply]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have h3 : ⟪p + (√h * u) • e, y - x⟫_ℝ / (√h * √h) =
        ⟪p, y - x⟫_ℝ / (√h * √h) + ⟪u • e, (√h)⁻¹ • (y - x)⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [h3, inner_zero_left]
    push_cast; ring
  rw [pk, pk, h1]

end Ret

end NextOrder
