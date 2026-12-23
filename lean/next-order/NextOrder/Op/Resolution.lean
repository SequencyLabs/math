module

public import NextOrder.Op.Packet
public import Kinetic.Core.Bessel

/-!
# The resolution of the identity by packets

For `u, v ∈ L²`, a profile `φ ∈ 𝓢` and scales `a, b > 0`, with `pkt_z = pkt ⟨q,ξ,a,b⟩ φ`,
`z = (q,ξ)`,

  `∫ ⟨u, pkt_z⟩⟨pkt_z, v⟩ dz = (2πab)^d ‖φ‖² ⟨u,v⟩`,

and the integrand is integrable (`resolution`).

*Proof.*  For `u ∈ 𝓢` and fixed `q` the function `ξ ↦ ⟨pkt_z, u⟩` is, up to a phase, the Fourier
transform of `conj(pkt_{(q,0)})u` at `ξ/(2πab)`; Plancherel's formula and Tonelli's theorem give
`∫ |⟨pkt_z, u⟩|² dz = (2πab)^d ‖φ‖²‖u‖²` (`lintegral_inner_pkt_toLp`).  By Fatou's lemma
`u ↦ (z ↦ ⟨pkt_z, u⟩)` is a bounded linear map from `L²(ℝ^d)` to `L²(ℝ^{2d})` (`pktT`), so the
equality holds for all `u ∈ L²`, and by polarisation for the scalar products.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos lp_enorm_sq ofReal_norm_sq)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Op

/-! ## Schwartz functions -/

theorem enorm_toLp_sq (f : 𝓢(Pos d, ℂ)) :
    ‖f.toLp 2 (volume : Measure (Pos d))‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [lp_enorm_sq]
  exact lintegral_congr_ae ((f.coeFn_toLp two_ne_zero volume).mono fun x hx => by simp only [hx])

/-- Plancherel's formula for `∫⁻`. -/
theorem lintegral_fourier_sq (f : 𝓢(Pos d, ℂ)) :
    ∫⁻ ζ, ‖𝓕 (f : Pos d → ℂ) ζ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [← SchwartzMap.fourier_coe, ← enorm_toLp_sq, ← enorm_toLp_sq, ← ofReal_norm,
    SchwartzMap.norm_fourier_toL2_eq, ofReal_norm]

/-- Scaling of `∫⁻`. -/
theorem lintegral_smul_inv {r : ℝ} (hr : 0 < r) {f : Pos d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (r⁻¹ • ξ) = ENNReal.ofReal (r ^ d) * ∫⁻ ζ, f ζ := by
  have h := Measure.map_addHaar_smul (volume : Measure (Pos d)) (inv_ne_zero hr.ne')
  rw [← lintegral_map hf (measurable_const_smul r⁻¹), h, lintegral_smul_measure, smul_eq_mul,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- The function `conj(pkt_{(q,0)}) u`. -/
def pktMul (a b : ℝ) (φ : 𝓢(Pos d, ℂ)) (q : Pos d) (u : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => conj (pkt ⟨q, 0, a, b⟩ φ x)) u

theorem pktMul_apply (a b : ℝ) (φ : 𝓢(Pos d, ℂ)) (q : Pos d) (u : 𝓢(Pos d, ℂ)) (x : Pos d) :
    pktMul a b φ q u x = conj (pkt ⟨q, 0, a, b⟩ φ x) * u x := by
  have h : (fun x => conj (pkt ⟨q, 0, a, b⟩ φ x)).HasTemperateGrowth :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasTemperateGrowth).comp (pkt ⟨q, 0, a, b⟩ φ).hasTemperateGrowth
  rw [pktMul, SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul]

/-- `⟨pkt_z, u⟩` is a Fourier transform in the momentum. -/
theorem inner_pkt_toLp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ u : 𝓢(Pos d, ℂ)) (q ξ : Pos d) :
    ⟪(pkt ⟨q, ξ, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)), u.toLp 2 volume⟫_ℂ =
      cexp (((⟪ξ, q⟫_ℝ / (a * b) : ℝ) : ℂ) * I) *
        𝓕 (pktMul a b φ q u : Pos d → ℂ) ((2 * Real.pi * (a * b))⁻¹ • ξ) := by
  rw [inner_toLp, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hπ := Real.pi_pos
  have hab : 0 < a * b := mul_pos ha hb
  have e1 : conj (cexp (I * ((⟪ξ, x - q⟫_ℝ / (a * b) : ℝ) : ℂ))) =
      cexp (((⟪ξ, q⟫_ℝ / (a * b) : ℝ) : ℂ) * I) *
        cexp (((-2 * Real.pi * ⟪x, (2 * Real.pi * (a * b))⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * I) := by
    have h1 : -(⟪ξ, x - q⟫_ℝ / (a * b)) = ⟪ξ, q⟫_ℝ / (a * b) +
        -2 * Real.pi * ⟪x, (2 * Real.pi * (a * b))⁻¹ • ξ⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm ξ x]
      field_simp
      ring
    rw [← exp_conj, ← Complex.exp_add, ← add_mul, ← ofReal_add, ← h1, map_mul, conj_I, conj_ofReal,
      ofReal_neg]
    congr 1; ring
  simp only [pktMul_apply, smul_eq_mul]
  rw [pkt_apply (c := ⟨q, ξ, a, b⟩) ha, pkt_apply (c := ⟨q, 0, a, b⟩) ha, map_mul, map_mul, e1]
  simp only [inner_zero_left, zero_div, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, map_mul]
  ring

/-- For `u ∈ 𝓢`: `∫ |⟨pkt_z, u⟩|² dz = (2πab)^d ‖φ‖²‖u‖²`. -/
theorem lintegral_inner_pkt_toLp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ u : 𝓢(Pos d, ℂ)) :
    ∫⁻ z : Phase d, ‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)),
        u.toLp 2 volume⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * Real.pi * (a * b)) ^ d) *
        (‖φ.toLp 2 (volume : Measure (Pos d))‖ₑ ^ 2 *
          ‖u.toLp 2 (volume : Measure (Pos d))‖ₑ ^ 2) := by
  have hr : 0 < 2 * Real.pi * (a * b) := by positivity
  have hc : Continuous fun z : Phase d => ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2
      (volume : Measure (Pos d)), u.toLp 2 volume⟫_ℂ :=
    (continuous_toLp_pkt ha φ).inner continuous_const
  have h1 : ∀ q, ∫⁻ ξ, ‖⟪(pkt ⟨q, ξ, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)),
      u.toLp 2 volume⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal ((2 * Real.pi * (a * b)) ^ d) *
        ∫⁻ x, ‖pkt ⟨q, 0, a, b⟩ φ x‖ₑ ^ 2 * ‖u x‖ₑ ^ 2 := fun q => by
    have e1 : ∀ ξ, ‖⟪(pkt ⟨q, ξ, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)),
        u.toLp 2 volume⟫_ℂ‖ₑ ^ 2 =
          ‖𝓕 (pktMul a b φ q u : Pos d → ℂ) ((2 * Real.pi * (a * b))⁻¹ • ξ)‖ₑ ^ 2 := fun ξ => by
      rw [inner_pkt_toLp ha hb, eNorm_mul, ← ofReal_norm (cexp _), norm_exp_ofReal_mul_I,
        ENNReal.ofReal_one, one_mul]
    simp_rw [e1]
    have hm : Measurable fun ζ => ‖𝓕 (pktMul a b φ q u : Pos d → ℂ) ζ‖ₑ ^ 2 := by
      rw [← SchwartzMap.fourier_coe]
      exact ((𝓕 (pktMul a b φ q u)).continuous.eNorm.measurable.pow_const 2)
    rw [lintegral_smul_inv hr hm, lintegral_fourier_sq]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [pktMul_apply, eNorm_mul, RCLike.eNorm_conj, mul_pow]
  have h2 : ∀ x, ∫⁻ q, ‖pkt ⟨q, 0, a, b⟩ φ x‖ₑ ^ 2 =
      ‖φ.toLp 2 (volume : Measure (Pos d))‖ₑ ^ 2 := fun x => by
    have e1 : ∀ q, pkt ⟨q, 0, a, b⟩ φ x = pkt ⟨0, 0, a, b⟩ φ (x - q) := fun q => by
      rw [pkt_apply (c := ⟨q, 0, a, b⟩) ha, pkt_apply (c := ⟨0, 0, a, b⟩) ha]
      simp
    simp_rw [e1]
    rw [lintegral_sub_left_eq_self (fun y => ‖pkt ⟨0, 0, a, b⟩ φ y‖ₑ ^ 2) x, ← enorm_toLp_sq,
      ← ofReal_norm, norm_pkt (c := ⟨0, 0, a, b⟩) ha, ofReal_norm]
  have hm2 : Measurable fun p : Pos d × Pos d =>
      ‖pkt ⟨p.1, 0, a, b⟩ φ p.2‖ₑ ^ 2 * ‖u p.2‖ₑ ^ 2 := by
    have e : Continuous fun p : Pos d × Pos d => pkt ⟨p.1, 0, a, b⟩ φ p.2 :=
      (continuous_pkt_apply (b := b) ha φ).comp (g := fun p : Phase d × Pos d =>
        pkt ⟨p.1.1, p.1.2, a, b⟩ φ p.2) (f := fun p : Pos d × Pos d => ((p.1, 0), p.2))
        (by fun_prop)
    exact (e.eNorm.measurable.pow_const 2).mul
      ((u.continuous.comp continuous_snd).eNorm.measurable.pow_const 2)
  rw [Measure.volume_eq_prod, lintegral_prod _ (hc.eNorm.measurable.pow_const 2).aemeasurable]
  simp_rw [h1]
  rw [lintegral_const_mul _ hm2.lintegral_prod_right', lintegral_lintegral_swap hm2.aemeasurable]
  congr 1
  have h3 : ∀ x, ∫⁻ q, ‖pkt ⟨q, 0, a, b⟩ φ x‖ₑ ^ 2 * ‖u x‖ₑ ^ 2 =
      ‖φ.toLp 2 (volume : Measure (Pos d))‖ₑ ^ 2 * ‖u x‖ₑ ^ 2 := fun x => by
    rw [lintegral_mul_const' _ _ (by finiteness), h2]
  simp_rw [h3]
  rw [lintegral_const_mul _ (u.continuous.eNorm.measurable.pow_const 2), enorm_toLp_sq u]

/-! ## All functions in `L²` -/

section L2

variable {a b : ℝ} (φ : 𝓢(Pos d, ℂ))

/-- `(2πab)^d ‖φ‖²`. -/
def pktConst (a b : ℝ) (φ : 𝓢(Pos d, ℂ)) : ℝ :=
  (2 * Real.pi * (a * b)) ^ d * ‖φ.toLp 2 (volume : Measure (Pos d))‖ ^ 2

theorem pktConst_nonneg (ha : 0 < a) (hb : 0 < b) : 0 ≤ pktConst a b φ := by
  unfold pktConst; positivity

theorem ofReal_pktConst (ha : 0 < a) (hb : 0 < b) (u : L2 d) :
    ENNReal.ofReal (pktConst a b φ * ‖u‖ ^ 2) = ENNReal.ofReal ((2 * Real.pi * (a * b)) ^ d) *
      (‖φ.toLp 2 (volume : Measure (Pos d))‖ₑ ^ 2 * ‖u‖ₑ ^ 2) := by
  rw [ENNReal.ofReal_mul (pktConst_nonneg φ ha hb), pktConst, ENNReal.ofReal_mul (by positivity),
    ofReal_norm_sq, ofReal_norm_sq, mul_assoc]

theorem continuous_inner_pkt (ha : 0 < a) (u : L2 d) : Continuous fun z : Phase d =>
    ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ :=
  (continuous_toLp_pkt ha φ).inner continuous_const

/-- Fatou's lemma: the bound for all `u ∈ L²`. -/
theorem lintegral_inner_pkt_le (ha : 0 < a) (hb : 0 < b) (u : L2 d) :
    ∫⁻ z : Phase d, ‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ₑ ^ 2 ≤
      ENNReal.ofReal (pktConst a b φ * ‖u‖ ^ 2) := by
  obtain ⟨s, hs, hsu⟩ := mem_closure_iff_seq_limit.1 (dense_sL u)
  choose f hf using hs
  have h1 : ∀ z : Phase d, Tendsto (fun n => ‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2
      (volume : Measure (Pos d)), s n⟫_ℂ‖ₑ ^ 2) atTop
      (𝓝 (‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ₑ ^ 2)) := fun z =>
    ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp (tendsto_const_nhds.inner hsu))
  have h2 : ∀ n, ∫⁻ z : Phase d, ‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)),
      s n⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal (pktConst a b φ * ‖s n‖ ^ 2) := fun n => by
    rw [ofReal_pktConst φ ha hb, ← hf n]
    exact lintegral_inner_pkt_toLp ha hb φ (f n)
  have h3 : Tendsto (fun n => ENNReal.ofReal (pktConst a b φ * ‖s n‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (pktConst a b φ * ‖u‖ ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hsu.norm.pow 2).const_mul _)
  calc _ = ∫⁻ z : Phase d, liminf (fun n => ‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2
        (volume : Measure (Pos d)), s n⟫_ℂ‖ₑ ^ 2) atTop :=
        lintegral_congr fun z => (h1 z).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ z : Phase d, ‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2
        (volume : Measure (Pos d)), s n⟫_ℂ‖ₑ ^ 2) atTop :=
        lintegral_liminf_le fun n => (continuous_inner_pkt φ ha (s n)).eNorm.measurable.pow_const 2
    _ = _ := by simp_rw [h2]; exact h3.liminf_eq

theorem memLp_inner_pkt (ha : 0 < a) (hb : 0 < b) (u : L2 d) :
    MemLp (fun z : Phase d => ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ) 2
      (volume : Measure (Phase d)) := by
  have hm := (continuous_inner_pkt (b := b) φ ha u).aestronglyMeasurable (μ := volume)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
  simpa using (lintegral_inner_pkt_le φ ha hb u).trans_lt ENNReal.ofReal_lt_top

/-- The map `u ↦ (z ↦ ⟨pkt_z, u⟩)` from `L²(ℝ^d)` to `L²(ℝ^{2d})`. -/
def pktLin (ha : 0 < a) (hb : 0 < b) : L2 d →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Phase d)) where
  toFun u := (memLp_inner_pkt φ ha hb u).toLp
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun z => inner_add_right _ _ _)
  map_smul' s u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun z => inner_smul_right _ _ _)

theorem enorm_pktLin_sq (ha : 0 < a) (hb : 0 < b) (u : L2 d) : ‖pktLin φ ha hb u‖ₑ ^ 2 =
    ∫⁻ z : Phase d, ‖⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ₑ ^ 2 := by
  rw [lp_enorm_sq]
  exact lintegral_congr_ae ((memLp_inner_pkt φ ha hb u).coeFn_toLp.mono fun z hz => by
    simp only [pktLin, LinearMap.coe_mk, AddHom.coe_mk, hz])

theorem norm_pktLin_sq_le (ha : 0 < a) (hb : 0 < b) (u : L2 d) :
    ‖pktLin φ ha hb u‖ ^ 2 ≤ pktConst a b φ * ‖u‖ ^ 2 := by
  have h := lintegral_inner_pkt_le φ ha hb u
  rw [← enorm_pktLin_sq φ ha hb, ← ofReal_norm_sq] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pktConst_nonneg φ ha hb) (sq_nonneg _))).1 h

/-- The map `u ↦ (z ↦ ⟨pkt_z, u⟩)` as a bounded operator. -/
def pktT (ha : 0 < a) (hb : 0 < b) : L2 d →L[ℂ] Lp ℂ 2 (volume : Measure (Phase d)) :=
  (pktLin φ ha hb).mkContinuous √(pktConst a b φ) fun u => by
    rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (pktConst_nonneg φ ha hb)]
    exact Real.le_sqrt_of_sq_le (norm_pktLin_sq_le φ ha hb u)

theorem pktT_ae (ha : 0 < a) (hb : 0 < b) (u : L2 d) : ∀ᵐ z : Phase d, pktT φ ha hb u z =
    ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ :=
  (memLp_inner_pkt φ ha hb u).coeFn_toLp

/-- `∫ |⟨pkt_z, u⟩|² dz = (2πab)^d ‖φ‖²‖u‖²` for all `u ∈ L²`. -/
theorem norm_pktT_sq (ha : 0 < a) (hb : 0 < b) (u : L2 d) :
    ‖pktT φ ha hb u‖ ^ 2 = pktConst a b φ * ‖u‖ ^ 2 := by
  refine dense_sL.induction_on (p := fun u => ‖pktT φ ha hb u‖ ^ 2 = pktConst a b φ * ‖u‖ ^ 2) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  have h := (enorm_pktLin_sq φ ha hb (sL d f)).trans (lintegral_inner_pkt_toLp ha hb φ f)
  rw [← sL_apply f, ← ofReal_pktConst φ ha hb, ← ofReal_norm_sq] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (mul_nonneg (pktConst_nonneg φ ha hb) (sq_nonneg _))).1 h

/-- Polarisation. -/
theorem inner_map_map_of_norm {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (T : H →L[ℂ] H') {C : ℝ}
    (h : ∀ u, ‖T u‖ ^ 2 = C * ‖u‖ ^ 2) (u v : H) : ⟪T u, T v⟫_ℂ = C * ⟪u, v⟫_ℂ := by
  have key : ∀ x y : H, (‖T x + T y‖ : ℂ) ^ 2 = C * (‖x + y‖ : ℂ) ^ 2 := fun x y => by
    rw [← map_add]; exact_mod_cast h (x + y)
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  have h1 := key u v
  have h2 := key u (-v)
  have h3 := key u (-(I • v))
  have h4 := key u (I • v)
  simp only [map_neg, map_smul, ← sub_eq_add_neg] at h1 h2 h3 h4
  simp only [coe_algebraMap, RCLike.I_to_complex]
  rw [h1, h2, h3, h4]
  ring

theorem inner_pktT (ha : 0 < a) (hb : 0 < b) (u v : L2 d) :
    ⟪pktT φ ha hb u, pktT φ ha hb v⟫_ℂ = pktConst a b φ * ⟪u, v⟫_ℂ :=
  inner_map_map_of_norm _ (norm_pktT_sq φ ha hb) u v

end L2

/-- P09.  The resolution of the identity by packets. -/
theorem resolution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : 𝓢(Pos d, ℂ)) (u v : L2 d) :
    Integrable (fun z : Phase d => ⟪u, (pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2⟫_ℂ *
      ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2, v⟫_ℂ) ∧
    ∫ z : Phase d, ⟪u, (pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2⟫_ℂ *
        ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2, v⟫_ℂ =
      ((2 * Real.pi * (a * b)) ^ d * ‖φ.toLp 2 (volume : Measure (Pos d))‖ ^ 2 : ℝ) *
        ⟪u, v⟫_ℂ := by
  have e : ∀ᵐ z : Phase d, ⟪pktT φ ha hb u z, pktT φ ha hb v z⟫_ℂ =
      ⟪u, (pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2⟫_ℂ * ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2, v⟫_ℂ := by
    filter_upwards [pktT_ae φ ha hb u, pktT_ae φ ha hb v] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (pktT φ ha hb u) (pktT φ ha hb v)).congr e, ?_⟩
  rw [← integral_congr_ae e, ← L2.inner_def, inner_pktT, pktConst]

end Op

end NextOrder
