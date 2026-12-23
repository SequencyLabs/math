module

public import NextOrder.Returns.DerivL2
public import NextOrder.Stub.C1
public import NextOrder.Stub.D1
public import NextOrder.Stub.O1
public import NextOrder.Stub.O4
public import NextOrder.Stub.R1
public import NextOrder.Stub.R3

/-!
# The evolved packet is an explicit Gaussian (node APPROX of RETURNS)

Let `z = (x,p)` be on the energy surface, `|p|² = W(x)`, `(q_s,p_s) = Φ^s z`, `G_s` the Gaussian of
the linearised flow `dΦ^s(z)` (`Ret.orbGau`), `δ_s = ∫_0^s 2W(q)` and `ν_s = ∫_0^s V(q)`.  With
`U_z` for the packet map and `H = m(hD) - W - hV`,

`‖e^{-isH/h} U_z g_η - e^{i(δ_s/h + ν_s)} U_{Φ^s z} G_s‖ ≤ A√h`,

uniformly for `|s| ≤ M`, `|η| ≤ E`, `0 < h ≤ 1` (`Ret.approx_packet`).

**Proof.**  Write `v = G_s`, `S = W''(q_s)` and `y = (x-q_s)/√h`.

1. `Ret.hasDerivAt_gau_flow`: `∂_s G_s = iΔG_s + (i/2) y·Sy G_s`.  So the derivative of the explicit
   packet is the packet with `i(V(q) + h^{-1/2}∇W(q)·y + ½y·Sy)v + iΔv - 2h^{-1/2}p·∇v`
   (`Ret.velS`, `Ret.hasDerivAt_packet`); here `|p_s|² = W(q_s)` is used.
2. `Ret.fourierMultiplierCLM_symbol`: `m(p+√hD)v = |p|²v - 2i√h p·∇v - hΔv + b(D)v`, and
   `|b(κ)| ≤ Ch²|κ|⁴` since `m = |p|²` in a ball that contains `p_s` in its interior
   (`Ret.exists_symDefect_le`).
3. The sum of the derivative and of `(i/h)H` applied to the packet is the packet with
   `-(i/h)[W(q+√hy) - W(q) - √h∇W(q)·y - (h/2)y·Sy]v - i[V(q+√hy) - V(q)]v + (i/h)b(D)v`
   (`Ret.packetDefect_apply`).  Its norm is `O(√h)`, as the `G_s` are a bounded family of Schwartz
   functions (`Ret.exists_packetDefect_le`).
4. The explicit packet is differentiable in `L²` (`Ret.hasDerivAt_orbState`), so Duhamel's formula
   gives the claim.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology Laplacian Matrix
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-! ## 1. The symbol `m` near a momentum on the energy surface -/

/-- `b(κ) = m(p+η) - |p|² - 2p·η - |η|²`, `η = 2πaκ`: the defect of the quadratic symbol. -/
def symDefect (m : Pos d → ℝ) (p : Pos d) (a : ℝ) (κ : Pos d) : ℝ :=
  m (p + (2 * Real.pi * a) • κ) - ‖p‖ ^ 2 - 2 * ⟪p, (2 * Real.pi * a) • κ⟫_ℝ -
    ‖(2 * Real.pi * a) • κ‖ ^ 2

/-- The defect `b` has temperate growth. -/
theorem temperate_symDefect {m : Pos d → ℝ} {Bn : ℕ → ℝ} (hm : CbB 1 Bn m) (p : Pos d) (a : ℝ) :
    (fun κ => (symDefect m p a κ : ℂ)).HasTemperateGrowth := by
  have h1 := temperate_affine (hm.temperate one_pos) p (2 * Real.pi * a)
  have h2 : (fun κ : Pos d => ((‖p‖ ^ 2 + 2 * ⟪p, (2 * Real.pi * a) • κ⟫_ℝ +
      ‖(2 * Real.pi * a) • κ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    simp only [inner_smul_right, norm_smul, mul_pow]
    fun_prop
  refine (congrArg Function.HasTemperateGrowth (funext fun κ => ?_)).mp (h1.sub h2)
  simp only [symDefect, Pi.sub_apply]
  push_cast; ring

/-- The Fourier transform of a Fourier multiplier. -/
theorem fourier_fourierMultiplierCLM {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℂ 𝕜 ℂ] {g : Pos d → 𝕜} (hg : g.HasTemperateGrowth) (v : 𝓢(Pos d, ℂ))
    (κ : Pos d) : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g v) κ = g κ • 𝓕 v κ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hg]

/-- The Fourier transform is injective on Schwartz functions. -/
theorem fourier_injective_schwartz :
    Function.Injective fun v : 𝓢(Pos d, ℂ) => (𝓕 v : 𝓢(Pos d, ℂ)) :=
  fun u w h => by
    have h' : (𝓕 u : 𝓢(Pos d, ℂ)) = 𝓕 w := h
    have e := fun v : 𝓢(Pos d, ℂ) => fourierInv_fourier_eq (F := 𝓢(Pos d, ℂ)) v
    rw [← e u, h', e w]

/-- `m(p+aD) = |p|² + 2a p·D + a²D² + b(D)`. -/
theorem fourierMultiplierCLM_symbol {m : Pos d → ℝ} {Bn : ℕ → ℝ} (hm : CbB 1 Bn m) (p : Pos d)
    (a : ℝ) (v : 𝓢(Pos d, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ (fun κ => (m (p + (2 * Real.pi * a) • κ) : ℂ)) v =
      ((‖p‖ ^ 2 : ℝ) : ℂ) • v - (2 * I * a) • ∂_{p} v - ((a ^ 2 : ℝ) : ℂ) • Δ v +
        SchwartzMap.fourierMultiplierCLM ℂ (fun κ => (symDefect m p a κ : ℂ)) v := by
  have h1 := temperate_affine (hm.temperate one_pos) p (2 * Real.pi * a)
  have h2 := temperate_symDefect hm p a
  refine fourier_injective_schwartz (SchwartzMap.ext fun κ => ?_)
  have h3 : (fun κ : Pos d => ⟪κ, p⟫_ℝ).HasTemperateGrowth := by fun_prop
  have h4 : (fun κ : Pos d => ‖κ‖ ^ 2).HasTemperateGrowth := by fun_prop
  have h5 : (𝓕 (∂_{p} v) : 𝓢(Pos d, ℂ)) κ = 2 * Real.pi * I * (⟪p, κ⟫_ℝ * 𝓕 v κ) := by
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply h3, Complex.real_smul, smul_eq_mul, real_inner_comm]
  have h6 : (𝓕 (Δ v) : 𝓢(Pos d, ℂ)) κ = -(2 * Real.pi) ^ 2 * (‖κ‖ ^ 2 * 𝓕 v κ) := by
    have h7 := fourier_fourierMultiplierCLM (𝕜 := ℝ) h4 v κ
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul, smul_apply]
    refine (congrArg (fun w : ℂ => (-(2 * Real.pi) ^ 2 : ℝ) • w) h7).trans ?_
    simp only [Complex.real_smul]
    push_cast; ring
  have h7 : (symDefect m p a κ : ℂ) = m (p + (2 * Real.pi * a) • κ) - (‖p‖ : ℂ) ^ 2 -
      2 * (2 * Real.pi * a * ⟪p, κ⟫_ℝ) - (2 * Real.pi * a) ^ 2 * (‖κ‖ : ℂ) ^ 2 := by
    simp only [symDefect, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    push_cast; ring
  simp only [FourierTransform.fourier_add, FourierTransform.fourier_sub,
    FourierTransform.fourier_smul, add_apply, sub_apply, smul_apply,
    fourier_fourierMultiplierCLM h1, fourier_fourierMultiplierCLM h2, h5, h6, h7, smul_eq_mul]
  push_cast
  linear_combination (4 * Real.pi * a * ⟪p, κ⟫_ℝ * 𝓕 v κ : ℂ) * I_sq

/-- `|b(κ)| ≤ C a⁴|κ|⁴`, uniformly for `|p|² ≤ B < K²`. -/
theorem exists_symDefect_le {B : ℝ} (C : Cut d B) : ∃ A, 0 ≤ A ∧ ∀ (p : Pos d), ‖p‖ ^ 2 ≤ B →
    ∀ a κ, |symDefect C.m p a κ| ≤ A * a ^ 4 * ‖κ‖ ^ 4 := by
  obtain ⟨D, hD⟩ := C.m_bounded 0
  have hK := C.K_pos
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hB : √B < C.K := by
    rw [Real.sqrt_lt' hK]; linarith [C.gap]
  set r := C.K - √B with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  refine ⟨((D + C.K ^ 2) / r ^ 4 + 2 * C.K / r ^ 3 + 1 / r ^ 2) * (2 * Real.pi) ^ 4, by positivity,
    fun p hp a κ => ?_⟩
  have hp1 : ‖p‖ ≤ √B := Real.le_sqrt_of_sq_le hp
  have hpK : ‖p‖ ≤ C.K := hp1.trans hB.le
  set η := (2 * Real.pi * a) • κ with hη
  have hη4 : ‖η‖ ^ 4 = (2 * Real.pi) ^ 4 * (a ^ 4 * ‖κ‖ ^ 4) := by
    rw [hη, norm_smul, mul_pow, Real.norm_eq_abs, (show Even 4 by decide).pow_abs]; ring
  have e : symDefect C.m p a κ = C.m (p + η) - (‖p‖ ^ 2 + 2 * ⟪p, η⟫_ℝ + ‖η‖ ^ 2) := by
    rw [symDefect]; ring
  have h0 : 0 ≤ ((D + C.K ^ 2) / r ^ 4 + 2 * C.K / r ^ 3 + 1 / r ^ 2) * ‖η‖ ^ 4 := by positivity
  have h1 : ((D + C.K ^ 2) / r ^ 4 + 2 * C.K / r ^ 3 + 1 / r ^ 2) * ‖η‖ ^ 4 =
      ((D + C.K ^ 2) / r ^ 4 + 2 * C.K / r ^ 3 + 1 / r ^ 2) * (2 * Real.pi) ^ 4 * a ^ 4 *
        ‖κ‖ ^ 4 := by rw [hη4]; ring
  rw [← h1, e]
  rcases le_or_gt ‖η‖ r with h | h
  · rw [C.m_eq _ ((norm_add_le _ _).trans (by linarith)), norm_add_sq_real, sub_self, abs_zero]
    exact h0
  · have h2 : |C.m (p + η)| ≤ D := by simpa using hD (p + η)
    have h3 : |⟪p, η⟫_ℝ| ≤ C.K * ‖η‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h4 : ‖p‖ ^ 2 ≤ C.K ^ 2 := by gcongr
    have h5 : |C.m (p + η) - (‖p‖ ^ 2 + 2 * ⟪p, η⟫_ℝ + ‖η‖ ^ 2)| ≤
        (D + C.K ^ 2) * 1 + 2 * C.K * ‖η‖ + ‖η‖ ^ 2 := by
      have := abs_le.1 h2
      have := abs_le.1 h3
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖η‖]
    have h6 : 1 ≤ ‖η‖ / r := (one_le_div hr0).2 h.le
    have h7 : 0 ≤ ‖η‖ / r := by positivity
    calc _ ≤ _ := h5
      _ ≤ (D + C.K ^ 2) * (‖η‖ / r) ^ 4 + 2 * C.K * ‖η‖ * (‖η‖ / r) ^ 3 +
          ‖η‖ ^ 2 * (‖η‖ / r) ^ 2 := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · gcongr; exact one_le_pow₀ h6
          · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h6)
          · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h6)
      _ = _ := by field_simp

/-! ## 2. The Gaussian along the linearised flow -/

/-- The matrix `-W''(q)`. -/
def hessC (S : Pos d →L[ℝ] Pos d) : CMat d := Matrix.of fun i j => -((S (eb j) i : ℝ) : ℂ)

/-- The matrix `hessC S` acts as `-S`. -/
theorem hessC_mulVec (S : Pos d →L[ℝ] Pos d) (y : Pos d) : hessC S *ᵥ cv y = -cv (S y) := by
  ext i
  have h : S y i = ∑ j, y j * S (eb j) i := by
    conv_lhs => rw [← Op.sum_smul_eb y]
    simp [map_sum, map_smul]
  rw [Pi.neg_apply, cv_apply, h, Matrix.mulVec, dotProduct]
  simp only [hessC, Matrix.of_apply, cv_apply]
  push_cast
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The derivative of the field `(2p, ∇W)`. -/
theorem fderiv_hamField_apply (hW : IsPotential W) (z v : Phase d) :
    fderiv ℝ (hamField W) z v = ((2 : ℝ) • v.2, fderiv ℝ (gradient W) z.1 v.1) := by
  have hG : Differentiable ℝ (gradient W) :=
    (Dyn.contDiff_gradient (n := 1) (hW.smooth.of_le (by norm_cast))).differentiable (by simp)
  have h1 : HasFDerivAt (hamField W)
      (((2 : ℝ) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        ((fderiv ℝ (gradient W) z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) z :=
    (hasFDerivAt_snd.const_smul (2 : ℝ)).prodMk ((hG z.1).hasFDerivAt.comp z hasFDerivAt_fst)
  rw [h1.fderiv]; rfl

/-- GAU (c) along the linearised flow: `∂_s G = iΔG + (i/2) y·W''(q_s)y G`.  The point `y` may move
too. -/
theorem hasDerivAt_gau_flow (hW : IsPotential W) (z : Phase d) {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) {y : ℝ → Pos d} {y' : Pos d} {t : ℝ}
    (hy : HasDerivAt y y' t) (η : Pos d) {G : 𝓢(Pos d, ℂ)}
    (hG : G = gauS (r t) (cornerP (linFlow W t z)) (cornerR (linFlow W t z)) η) :
    HasDerivAt (fun s => gau (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η (y s))
      (I * (Δ G : 𝓢(Pos d, ℂ)) (y t) +
        I / 2 * ((⟪y t, fderiv ℝ (gradient W) (flow W t z).1 (y t)⟫_ℝ : ℝ) : ℂ) * G (y t) +
        fderiv ℝ G (y t) y') t := by
  have hp := Dyn.isRootPath_orbPath hW z
  have hL := (Dyn.isSympl_linFlow hW t z).isLagr
  have hGc : (G : Pos d → ℂ) = gau (r t) (cornerP (linFlow W t z)) (cornerR (linFlow W t z)) η := by
    rw [hG, gauS_coe hL (hr.sq t)]
  set S := fderiv ℝ (gradient W) (flow W t z).1 with hS
  have h := hasDerivAt_gau_path (M := Dyn.orbPath W z) (M' := Dyn.orbVel W z) (A := (2 : ℂ) • 1)
    (B := 0) (C := hessC S) (L := fderiv ℝ (hamField W) (flow W t z)) hp.hasDerivAt hp.cont
    (Dyn.orbPath_zero hW z) (fun s => Dyn.isSympl_linFlow hW s z) hr
    (by simp) (by ext i j; by_cases h : i = j <;> simp [h, Complex.conj_ofNat]) (by ext i j; simp)
    rfl
    (fun v => by
      rw [fderiv_hamField_apply hW, cv_smul, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp)
    (fun v => by
      rw [fderiv_hamField_apply hW, hessC_mulVec, neg_neg, Matrix.transpose_zero,
        Matrix.zero_mulVec, sub_zero]) hy η
  refine h.congr_deriv ?_
  rw [SchwartzMap.laplacian_apply, hGc, laplacian_gau hL, fderiv_gau hL, hessC_mulVec]
  have e : Dyn.orbPath W z t = linFlow W t z := rfl
  simp only [e, zero_add, Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_neg,
    cv_dotProduct_cv, smul_eq_mul, _root_.smul_apply, dotL_apply]
  linear_combination (-(cornerR (linFlow W t z) * (cornerP (linFlow W t z))⁻¹).trace *
    gau (r t) (cornerP (linFlow W t z)) (cornerR (linFlow W t z)) η (y t)) * I_sq

/-! ## 3. The derivative of the packets in time -/

/-- The Gaussian of the evolved packet at the time `s`. -/
def orbGau (W : Pos d → ℝ) (z : Phase d) (r : ℝ → ℂ) (η : Pos d) (s : ℝ) : 𝓢(Pos d, ℂ) :=
  gauS (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η

/-- The values of the Gaussian at the time `s`. -/
theorem orbGau_apply (hW : IsPotential W) {z : Phase d} {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) (η : Pos d) (s : ℝ) (y : Pos d) :
    orbGau W z r η s y = gau (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η y :=
  gauS_apply (Dyn.isSympl_linFlow hW s z).isLagr (hr.sq s) η y

/-- The derivative of the packets: `i(V(q) + a⁻¹∇W(q)·y + ½y·Sy)v + iΔv - (2/a)p·∇v`. -/
def velS (a c : ℝ) (g p : Pos d) (S : Pos d →L[ℝ] Pos d) (v : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  I • SchwartzMap.smulLeftCLM ℂ
    (fun y => ((c + a⁻¹ * ⟪g, y⟫_ℝ + 1 / 2 * ⟪y, S y⟫_ℝ : ℝ) : ℂ)) v +
      I • Δ v - ((2 / a : ℝ) : ℂ) • ∂_{p} v

/-- Quadratic functions have temperate growth. -/
theorem temperate_quad (c : ℝ) (g : Pos d) (S : Pos d →L[ℝ] Pos d) :
    (fun y : Pos d => ((c + ⟪g, y⟫_ℝ + 1 / 2 * ⟪y, S y⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by
  have h (y : Pos d) : ⟪y, S y⟫_ℝ = ∑ j, ⟪eb j, y⟫_ℝ * ⟪eb j, S y⟫_ℝ := by
    simp [PiLp.inner_apply, mul_comm]
  simp only [h]
  fun_prop

/-- The values of `velS`. -/
theorem velS_apply (a c : ℝ) (g p : Pos d) (S : Pos d →L[ℝ] Pos d) (v : 𝓢(Pos d, ℂ)) (y : Pos d) :
    velS a c g p S v y = I * ((c + a⁻¹ * ⟪g, y⟫_ℝ + 1 / 2 * ⟪y, S y⟫_ℝ : ℝ) * v y) +
      I * (Δ v : 𝓢(Pos d, ℂ)) y - (2 / a : ℝ) * fderiv ℝ v y p := by
  have h : (fun y => ((c + a⁻¹ * ⟪g, y⟫_ℝ + 1 / 2 * ⟪y, S y⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by
    simpa only [inner_smul_left, conj_trivial] using temperate_quad c (a⁻¹ • g) S
  simp only [velS, sub_apply, add_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply h,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]

/-- `∂_s ∫_0^s V(q) = V(q_s)`. -/
theorem hasDerivAt_orbInt (hW : IsPotential W) (hV : Continuous V) (z : Phase d) (s : ℝ) :
    HasDerivAt (orbInt W V z) (V (flow W s z).1) s := by
  have h : Continuous fun s => V (flow W s z).1 :=
    hV.comp (continuous_fst.comp (Dyn.continuous_flow_left hW z))
  exact (h.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- The phase `δ_s/h + ν_s`. -/
def orbPhase (W V : Pos d → ℝ) (h : ℝ) (z : Phase d) (s : ℝ) : ℂ :=
  cexp (I * ((orbInt W (fun x => 2 * W x) z s / h + orbInt W V z s : ℝ) : ℂ))

/-- The derivative of the explicit packet for a fixed point `x`. -/
theorem hasDerivAt_packet (hW : IsPotential W) (hV : Continuous V) {z : Phase d}
    (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r) (η : Pos d)
    {h : ℝ} (hh : 0 < h) (x : Pos d) (t : ℝ) :
    HasDerivAt (fun s => orbPhase W V h z s * pktFn (cen h (flow W s z)) (orbGau W z r η s) x)
      (orbPhase W V h z t * pktFn (cen h (flow W t z)) (velS √h (V (flow W t z).1)
        (gradient W (flow W t z).1) (flow W t z).2 (fderiv ℝ (gradient W) (flow W t z).1)
          (orbGau W z r η t)) x) t := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have hΦ := Dyn.isGlobalFlow hW
  set q : ℝ → Pos d := fun s => (flow W s z).1 with hq
  set p : ℝ → Pos d := fun s => (flow W s z).2 with hp
  have hq' (s : ℝ) : HasDerivAt q ((2 : ℝ) • p s) s := (hΦ.hasDerivAt s z).fst
  have hp' (s : ℝ) : HasDerivAt p (gradient W (q s)) s := (hΦ.hasDerivAt s z).snd
  have hx (s : ℝ) : HasDerivAt (fun s => x - q s) (-((2 : ℝ) • p s)) s := (hq' s).const_sub x
  have h3 : ‖p t‖ ^ 2 = W (q t) := (Dyn.flow_mem_shell hW t z).2 hz
  have h1 : HasDerivAt (orbPhase W V h z)
      (orbPhase W V h z t * (I * ((2 * W (q t) / h + V (q t) : ℝ) : ℂ))) t :=
    ((((hasDerivAt_orbInt hW (hW.smooth.continuous.const_mul 2) z t).div_const h).add
      (hasDerivAt_orbInt hW hV z t)).ofReal_comp.const_mul I).cexp
  have h2 : HasDerivAt (fun s => cexp (I * ((⟪p s, x - q s⟫_ℝ / h : ℝ) : ℂ)))
      (cexp (I * ((⟪p t, x - q t⟫_ℝ / h : ℝ) : ℂ)) *
        (I * (((⟪p t, -((2 : ℝ) • p t)⟫_ℝ + ⟪gradient W (q t), x - q t⟫_ℝ) / h : ℝ) : ℂ))) t :=
    ((((hp' t).inner ℝ (hx t)).div_const h).ofReal_comp.const_mul I).cexp
  have h4 := hasDerivAt_gau_flow hW z hr ((hx t).const_smul (√h)⁻¹) η (G := orbGau W z r η t) rfl
  have h5 := h1.mul ((h2.const_mul ((√h ^ (-(d / 2 : ℝ)) : ℝ) : ℂ)).mul h4)
  have e : (fun s => orbPhase W V h z s * pktFn (cen h (flow W s z)) (orbGau W z r η s) x) =
      fun s => orbPhase W V h z s * (((√h ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (I * ((⟪p s, x - q s⟫_ℝ / h : ℝ) : ℂ)) * gau (r s) (cornerP (linFlow W s z))
          (cornerR (linFlow W s z)) η ((√h)⁻¹ • (x - q s))) := by
    funext s
    simp only [pktFn, cen, orbGau_apply hW hr, hss, hq, hp]
  rw [e]
  refine h5.congr_deriv ?_
  have e0 : ⟪gradient W (q t), x - q t⟫_ℝ = √h * ⟪gradient W (q t), (√h)⁻¹ • (x - q t)⟫_ℝ := by
    rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have e1 : (⟪p t, -((2 : ℝ) • p t)⟫_ℝ + ⟪gradient W (q t), x - q t⟫_ℝ) / h =
      -(2 * W (q t) / h) + (√h)⁻¹ * ⟪gradient W (q t), (√h)⁻¹ • (x - q t)⟫_ℝ := by
    have e3 : √h / h = (√h)⁻¹ := by
      rw [div_eq_iff hh.ne', eq_inv_mul_iff_mul_eq₀ hs.ne', hss]
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, h3, e0, ← e3]
    ring
  have e2 : fderiv ℝ (orbGau W z r η t) ((√h)⁻¹ • (x - q t)) ((√h)⁻¹ • -((2 : ℝ) • p t)) =
      -((2 / √h : ℝ) : ℂ) * fderiv ℝ (orbGau W z r η t) ((√h)⁻¹ • (x - q t)) (p t) := by
    rw [smul_neg, smul_smul, map_neg, map_smul, Complex.real_smul, inv_mul_eq_div, neg_mul]
  simp only [Pi.smul_apply, Pi.mul_apply]
  rw [e1, e2]
  simp only [pktFn, cen, velS_apply, hss, ← orbGau_apply hW hr]
  push_cast
  ring

/-! ## 4. The defect of the explicit packets in the Schrödinger equation -/

/-- `⟨D(∇f)(x)a, b⟩ = D²f(x)(a,b)`. -/
theorem inner_fderiv_gradient {f : Pos d → ℝ} (hf : ContDiff ℝ 2 f) (x a b : Pos d) :
    ⟪fderiv ℝ (gradient f) x a, b⟫_ℝ = fderiv ℝ (fderiv ℝ f) x a b := by
  have h1 : ContDiff ℝ 1 (gradient f) := Dyn.contDiff_gradient (by norm_num; exact hf)
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h3 := (((h1.differentiable one_ne_zero) x).hasFDerivAt).inner ℝ (hasFDerivAt_const b x)
  have h4 : HasFDerivAt (fun y => ⟪gradient f y, b⟫_ℝ)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    simp only [Op.inner_gradient]
    exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
      ((h2.differentiable one_ne_zero) x).hasFDerivAt
  have h5 := congrArg (fun L : Pos d →L[ℝ] ℝ => L a) (h3.unique h4)
  simpa using h5

/-- The defect: the derivative of the packet minus the action of the Hamiltonian
`m(hD) - W - hV`, in the variable `y = (x-q)/√h`. -/
def packetDefect (m W V : Pos d → ℝ) (h : ℝ) (z : Phase d) (v : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  velS √h (V z.1) (gradient W z.1) z.2 (fderiv ℝ (gradient W) z.1) v +
    (I * ((h⁻¹ : ℝ) : ℂ)) • (SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => (m (z.2 + (2 * Real.pi * √h) • κ) : ℂ)) v -
        SchwartzMap.smulLeftCLM ℂ
          (fun y => ((W (z.1 + √h • y) + h * V (z.1 + √h • y) : ℝ) : ℂ)) v)

/-- All large terms cancel on the energy surface: only the errors of Taylor's formula remain. -/
theorem packetDefect_apply {m : Pos d → ℝ} {Bn : ℕ → ℝ} (hm : CbB 1 Bn m) (hW : CbB 1 Bn W)
    (hV : CbB 1 Bn V) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {z : Phase d} (hz : z ∈ shell W)
    (v : 𝓢(Pos d, ℂ)) (y : Pos d) :
    (packetDefect m W V h z v - (I * ((h⁻¹ : ℝ) : ℂ)) •
      SchwartzMap.fourierMultiplierCLM ℂ (fun κ => (symDefect m z.2 √h κ : ℂ)) v) y =
      -(I * ((h⁻¹ * (W (z.1 + √h • y) - W z.1 - fderiv ℝ W z.1 (√h • y) -
        1 / 2 * fderiv ℝ (fderiv ℝ W) z.1 (√h • y) (√h • y)) +
          (V (z.1 + √h • y) - V z.1) : ℝ) * v y)) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have hz' : ‖z.2‖ ^ 2 = W z.1 := hz
  have h1 : (fun y => ((W (z.1 + √h • y) + h * V (z.1 + √h • y) : ℝ) :
      ℂ)).HasTemperateGrowth :=
    temperate_affine ((hW.add_mul zero_le_one hV hh.le hh1).temperate one_pos) z.1 √h
  have e1 : fderiv ℝ W z.1 (√h • y) = √h * ⟪gradient W z.1, y⟫_ℝ := by
    rw [map_smul, smul_eq_mul, Op.inner_gradient]
  have e2 : fderiv ℝ (fderiv ℝ W) z.1 (√h • y) (√h • y) =
      h * ⟪y, fderiv ℝ (gradient W) z.1 y⟫_ℝ := by
    rw [real_inner_comm, inner_fderiv_gradient (contDiff_infty.1 hW.smooth 2), ← hss]
    simp; ring
  rw [packetDefect, fourierMultiplierCLM_symbol hm]
  simp only [sub_apply, add_apply, smul_apply, velS_apply, SchwartzMap.smulLeftCLM_apply_apply h1,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, e1, e2, hz']
  have hsc : ((√h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e3 : (h : ℂ) = (√h : ℂ) * √h := by exact_mod_cast hss.symm
  push_cast
  rw [e3]
  generalize ((√h : ℝ) : ℂ) = a at hsc
  field_simp
  linear_combination (-4 * a * fderiv ℝ v y z.2) * I_sq

/-- The defect is `O(√h)` in `L²`, uniformly on bounded families and on the energy surface. -/
theorem exists_packetDefect_le {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B)
    (β : ℕ → ℕ → ℝ) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ z ∈ shell W, ∀ v : 𝓢(Pos d, ℂ),
      (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) →
        ‖(packetDefect C.m W V h z v).toLp 2 (volume : Measure (Pos d))‖ ≤ A * √h := by
  obtain ⟨Bn, hm, hBW, hBV⟩ := exists_bounds C hW
  obtain ⟨Cb, hCb, hb⟩ := exists_symDefect_le C
  obtain ⟨β', hβ'⟩ := fourier_family (d := d) β
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_toLp_le (d := d) β 3
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_toLp_le (d := d) β' 4
  have hB3 := hBW.nonneg zero_le_one 3
  have hB1 := hBV.nonneg zero_le_one 1
  refine ⟨(Bn 3 + Bn 1) * C₁ + Cb * C₂, by positivity, fun h hh hh1 z hz v hv => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hz' : ‖z.2‖ ^ 2 ≤ B := (show ‖z.2‖ ^ 2 = W z.1 from hz).trans_le (hW.upper _)
  set b := SchwartzMap.fourierMultiplierCLM ℂ (fun κ => (symDefect C.m z.2 √h κ : ℂ)) v with hbdef
  set u := packetDefect C.m W V h z v - (I * ((h⁻¹ : ℝ) : ℂ)) • b with hu
  -- the part from Taylor's formula of the potentials
  have h3 : ‖u.toLp 2 (volume : Measure (Pos d))‖ ≤ (Bn 3 + Bn 1) * √h * C₁ := by
    refine h1 v hv u _ (by positivity) fun y => ?_
    have hy := norm_nonneg y
    have e : ‖√h • y‖ = √h * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    have t1 := Op.norm_taylor_three (contDiff_infty.1 hBW.smooth 3) (hBW.norm_iteratedFDeriv_le 3)
      z.1 (√h • y)
    have t2 := hBV.taylor_one z.1 (√h • y)
    rw [Real.norm_eq_abs, e] at t1
    rw [e] at t2
    rw [hu, hbdef, packetDefect_apply hm hBW hBV hh hh1 hz, norm_neg, norm_mul, Complex.norm_I,
      one_mul, norm_mul, Complex.norm_real, ← mul_assoc]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
    calc h⁻¹ * _ + _ ≤ h⁻¹ * (Bn 3 * (√h * ‖y‖) ^ 3) + Bn 1 * (√h * ‖y‖) := by
          gcongr
          · exact t1
          · exact t2
      _ = √h * (Bn 3 * ‖y‖ ^ 3 + Bn 1 * ‖y‖) := by
          have : h⁻¹ * √h ^ 3 = √h := by
            rw [pow_succ, pow_two, hss, inv_mul_cancel_left₀ hh.ne']
          linear_combination (Bn 3 * ‖y‖ ^ 3) * this
      _ ≤ √h * (Bn 3 * (1 + ‖y‖) ^ 3 + Bn 1 * (1 + ‖y‖) ^ 3) := by
          gcongr
          · linarith
          · exact (by linarith : ‖y‖ ≤ 1 + ‖y‖).trans (le_self_pow₀ (by linarith) (by norm_num))
      _ = _ := by ring
  -- the part from the symbol
  have h4 : ‖b.toLp 2 (volume : Measure (Pos d))‖ ≤ Cb * √h ^ 4 * C₂ := by
    rw [← SchwartzMap.norm_fourier_toL2_eq]
    refine h2 _ (hβ' v hv) _ _ (by positivity) fun κ => ?_
    have hκ := norm_nonneg κ
    rw [hbdef, fourier_fourierMultiplierCLM (temperate_symDefect hm _ _), smul_eq_mul, norm_mul,
      Complex.norm_real, ← mul_assoc]
    gcongr
    refine (hb z.2 hz' √h κ).trans ?_
    gcongr
    linarith
  have h5 : packetDefect C.m W V h z v = u + (I * ((h⁻¹ : ℝ) : ℂ)) • b := by
    rw [hu, sub_add_cancel]
  have h6 : (packetDefect C.m W V h z v).toLp 2 (volume : Measure (Pos d)) =
      u.toLp 2 volume + (I * ((h⁻¹ : ℝ) : ℂ)) • b.toLp 2 volume := by
    have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Pos d))).map_add u
      ((I * ((h⁻¹ : ℝ) : ℂ)) • b)
    rw [map_smul] at this
    rw [h5]; exact this
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
  have h7 : h⁻¹ * √h ^ 4 ≤ √h := by
    have : h⁻¹ * √h ^ 4 = √h * √h := by
      rw [show √h ^ 4 = (√h * √h) * (√h * √h) by ring, hss, inv_mul_cancel_left₀ hh.ne']
    rw [this]; exact mul_le_of_le_one_left hs.le hs1
  calc _ ≤ (Bn 3 + Bn 1) * √h * C₁ + h⁻¹ * (Cb * √h ^ 4 * C₂) := by gcongr
    _ = (Bn 3 + Bn 1) * C₁ * √h + Cb * C₂ * (h⁻¹ * √h ^ 4) := by ring
    _ ≤ (Bn 3 + Bn 1) * C₁ * √h + Cb * C₂ * √h := by gcongr
    _ = _ := by ring

/-! ## 5. The derivative of the packets in `L²` -/

/-- A uniform bound of the derivative. -/
theorem exists_velS_le {a : ℝ} (ha : 0 < a) (β : ℕ → ℕ → ℝ) (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (c : ℝ) (g p : Pos d) (S : Pos d →L[ℝ] Pos d), |c| ≤ K → ‖g‖ ≤ K → ‖p‖ ≤ K → ‖S‖ ≤ K →
      ∀ v : 𝓢(Pos d, ℂ), (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) →
        ∀ y, ‖velS a c g p S v y‖ ≤ C * ((1 + ‖y‖) ^ (d + 1))⁻¹ := by
  obtain ⟨C₀, hC₀, h0⟩ := family_decay (d := d) β (2 + (d + 1)) 0
  obtain ⟨C₁, hC₁, h1⟩ := family_decay (d := d) β (d + 1) 1
  obtain ⟨C₂, hC₂, h2⟩ := family_decay (d := d) β (d + 1) 2
  refine ⟨(|K| + a⁻¹ * |K| + |K|) * C₀ + d * C₂ + 2 / a * (C₁ * |K|), by positivity,
    fun c g p S hc hg hp hS v hv y => ?_⟩
  have hy := norm_nonneg y
  have hK : 0 ≤ K := (abs_nonneg c).trans hc
  rw [abs_of_nonneg hK]
  have b0 := h0 v hv y
  rw [norm_iteratedFDeriv_zero] at b0
  have b1 := h1 v hv y
  rw [norm_iteratedFDeriv_one] at b1
  have b2 := h2 v hv y
  set w := ((1 + ‖y‖) ^ (d + 1))⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have t0 : |c + a⁻¹ * ⟪g, y⟫_ℝ + 1 / 2 * ⟪y, S y⟫_ℝ| ≤
      (K + a⁻¹ * K + K) * (1 + ‖y‖) ^ 2 := by
    have e1 : |⟪g, y⟫_ℝ| ≤ K * ‖y‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
    have e2 : |⟪y, S y⟫_ℝ| ≤ ‖y‖ * (K * ‖y‖) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact S.le_of_opNorm_le hS y)
    have e3 : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith)
    have e4 : ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith
    have e5 : ‖y‖ * ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith
    calc _ ≤ |c| + |a⁻¹ * ⟪g, y⟫_ℝ| + |1 / 2 * ⟪y, S y⟫_ℝ| := abs_add_three _ _ _
      _ = |c| + a⁻¹ * |⟪g, y⟫_ℝ| + 1 / 2 * |⟪y, S y⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 ha), abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      _ ≤ K * 1 + a⁻¹ * (K * ‖y‖) + 1 * (‖y‖ * (K * ‖y‖)) := by
          gcongr
          · linarith
          · norm_num
      _ = K * 1 + a⁻¹ * K * ‖y‖ + K * (‖y‖ * ‖y‖) := by ring
      _ ≤ K * (1 + ‖y‖) ^ 2 + a⁻¹ * K * (1 + ‖y‖) ^ 2 + K * (1 + ‖y‖) ^ 2 := by gcongr
      _ = _ := by ring
  rw [velS_apply]
  refine (norm_sub_le _ _).trans ?_
  have t1 : ‖I * ((c + a⁻¹ * ⟪g, y⟫_ℝ + 1 / 2 * ⟪y, S y⟫_ℝ : ℝ) * v y)‖ ≤
      (K + a⁻¹ * K + K) * C₀ * w := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (K + a⁻¹ * K + K) * (1 + ‖y‖) ^ 2 * (C₀ * ((1 + ‖y‖) ^ (2 + (d + 1)))⁻¹) := by gcongr
      _ = _ := by rw [hw, pow_add]; field_simp
  have t2 : ‖I * (Δ v : 𝓢(Pos d, ℂ)) y‖ ≤ d * C₂ * w := by
    rw [norm_mul, Complex.norm_I, one_mul, mul_assoc]
    exact (norm_laplacian_le v y).trans (by gcongr)
  have t3 : ‖((2 / a : ℝ) : ℂ) * fderiv ℝ v y p‖ ≤ 2 / a * (C₁ * K) * w := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2 / a * (C₁ * w * K) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = _ := by ring
  calc _ ≤ (K + a⁻¹ * K + K) * C₀ * w + d * C₂ * w + 2 / a * (C₁ * K) * w :=
        add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3
    _ = _ := by ring

/-- The weights for the variables `x` and `y = (x-q)/a`. -/
theorem weight_comp_le {a Q : ℝ} (ha : 0 < a) {q : Pos d} (hq : ‖q‖ ≤ Q) (x : Pos d) (n : ℕ) :
    ((1 + ‖a⁻¹ • (x - q)‖) ^ n)⁻¹ ≤ (1 + Q + a) ^ n * ((1 + ‖x‖) ^ n)⁻¹ := by
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hq
  set y := a⁻¹ • (x - q) with hy
  have hy0 := norm_nonneg y
  have hx0 := norm_nonneg x
  have e : x = q + a • y := by
    rw [hy, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
  have h1 : ‖x‖ ≤ Q + a * ‖y‖ := by
    conv_lhs => rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    gcongr
  have h2 : 1 + ‖x‖ ≤ (1 + Q + a) * (1 + ‖y‖) := by nlinarith [mul_nonneg hQ hy0]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow,
    mul_comm (1 + ‖y‖)]
  gcongr

/-- The Gaussians along the orbit are a bounded family. -/
theorem exists_orbGau_family (hW : IsPotential W) {z : Phase d} {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) (M E : ℝ) : ∃ β : ℕ → ℕ → ℝ,
      ∀ s, |s| ≤ M → ∀ η : Pos d, ‖η‖ ≤ E → ∀ i j x,
        ‖x‖ ^ i * ‖iteratedFDeriv ℝ j (orbGau W z r η s) x‖ ≤ β i j := by
  have hp := Dyn.isRootPath_orbPath hW z
  have hc : Continuous fun s => linFlow W s z :=
    continuous_iff_continuousAt.2 fun s => (hp.hasDerivAt s).continuousAt
  have hs := fun t => Dyn.isSympl_linFlow hW t z
  obtain ⟨A, hA, h1⟩ := exists_bound_path (isCompact_Icc (a := -M) (b := M))
    hc.continuousOn hr.continuous.continuousOn (fun s _ => isRootAlong_ne_zero hr hs s) E
  obtain ⟨β, hβ⟩ := gau_family d A
  refine ⟨β, fun s hsM η hη => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h1 s (abs_le.1 hsM)
  exact hβ _ _ _ η (hs s).isLagr (hr.sq s) h2 h3 h4 (hη.trans hA)

/-- The explicit packet as a curve in `L²`. -/
def orbState (W V : Pos d → ℝ) (h : ℝ) (z : Phase d) (r : ℝ → ℂ) (η : Pos d) (s : ℝ) : L2 d :=
  orbPhase W V h z s • pk h (flow W s z) (orbGau W z r η s)

/-- A multiple of a packet, as the class of a Schwartz function. -/
theorem smul_pk (c : ℂ) (h : ℝ) (z : Phase d) (v : 𝓢(Pos d, ℂ)) :
    c • pk h z v = (c • pkt (cen h z) v).toLp 2 volume :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Pos d))).map_smul c (pkt (cen h z) v)).symm

/-- The explicit packet is differentiable in `L²`. -/
theorem hasDerivAt_orbState (hW : IsPotential W) (hV : Continuous V) {z : Phase d}
    (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r) (η : Pos d)
    {h : ℝ} (hh : 0 < h) (s₀ : ℝ) :
    HasDerivAt (orbState W V h z r η) (orbPhase W V h z s₀ • pk h (flow W s₀ z)
      (velS √h (V (flow W s₀ z).1) (gradient W (flow W s₀ z).1) (flow W s₀ z).2
        (fderiv ℝ (gradient W) (flow W s₀ z).1) (orbGau W z r η s₀))) s₀ := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  -- bounds of the coefficients near `s₀`
  have hfc := Dyn.continuous_flow_left hW z
  have hG : ContDiff ℝ 1 (gradient W) :=
    Dyn.contDiff_gradient (n := 1) (hW.smooth.of_le (by norm_cast))
  have hI : IsCompact (Icc (s₀ - 1) (s₀ + 1)) := isCompact_Icc
  obtain ⟨K₁, k1⟩ := hI.exists_bound_of_continuousOn
    (hV.comp (continuous_fst.comp hfc)).continuousOn
  obtain ⟨K₂, k2⟩ := hI.exists_bound_of_continuousOn
    (hG.continuous.comp (continuous_fst.comp hfc)).continuousOn
  obtain ⟨K₃, k3⟩ := hI.exists_bound_of_continuousOn (continuous_snd.comp hfc).continuousOn
  obtain ⟨K₄, k4⟩ := hI.exists_bound_of_continuousOn
    ((hG.continuous_fderiv one_ne_zero).comp (continuous_fst.comp hfc)).continuousOn
  obtain ⟨Q, k5⟩ := hI.exists_bound_of_continuousOn (continuous_fst.comp hfc).continuousOn
  obtain ⟨β, hβ⟩ := exists_orbGau_family hW hr (|s₀| + 1) ‖η‖
  obtain ⟨A, hA, hv⟩ := exists_velS_le (d := d) hs β (max (max K₁ K₂) (max K₃ K₄))
  have hB := (memLp_weight d).const_mul (√h ^ (-(d / 2 : ℝ)) * (A * (1 + Q + √h) ^ (d + 1)))
  have key := hasDerivAt_schwartz_toLp
    (G := fun s => orbPhase W V h z s • pkt (cen h (flow W s z)) (orbGau W z r η s))
    (G' := fun s => orbPhase W V h z s • pkt (cen h (flow W s z))
      (velS √h (V (flow W s z).1) (gradient W (flow W s z).1) (flow W s z).2
        (fderiv ℝ (gradient W) (flow W s z).1) (orbGau W z r η s)))
    (s₀ := s₀) one_pos hB (fun s _ x => ?_) (fun s hsI x => ?_)
  · unfold orbState
    simp only [smul_pk]
    exact key
  · simp only [smul_apply, Op.pkt_coe (c := cen h _) hs, smul_eq_mul]
    exact hasDerivAt_packet hW hV hz hr η hh x s
  · have hsI' : s ∈ Icc (s₀ - 1) (s₀ + 1) := Ioo_subset_Icc_self hsI
    have h1 : |s| ≤ |s₀| + 1 := abs_le.2
      ⟨by linarith [hsI.1, neg_abs_le s₀], by linarith [hsI.2, le_abs_self s₀]⟩
    have h2 : ‖orbPhase W V h z s‖ = 1 := by
      rw [orbPhase, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    rw [smul_apply, norm_smul, h2, one_mul, Op.norm_pkt_apply (c := cen h _) hs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.le _)
    refine (hv _ _ _ _ ((k1 s hsI').trans ?_) ((k2 s hsI').trans ?_) ((k3 s hsI').trans ?_)
      ((k4 s hsI').trans ?_) _ (hβ s h1 η le_rfl) _).trans ?_
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (weight_comp_le hs (k5 s hsI') x (d + 1)) hA

/-! ## 6. The evolved packet -/

/-- `U_z` is additive. -/
theorem pk_add {h : ℝ} (hh : 0 < h) (z : Phase d) (v w : 𝓢(Pos d, ℂ)) :
    pk h z (v + w) = pk h z v + pk h z w := by
  rw [pk, Op.pkt_add (c := cen h z) (Real.sqrt_pos.2 hh)]
  exact (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Pos d))).map_add _ _

/-- `U_z` is homogeneous. -/
theorem pk_smul {h : ℝ} (hh : 0 < h) (z : Phase d) (c : ℂ) (v : 𝓢(Pos d, ℂ)) :
    pk h z (c • v) = c • pk h z v := by
  rw [pk, Op.pkt_smul (c := cen h z) (Real.sqrt_pos.2 hh), smul_pk]

/-- `U_z(v - w) = U_z v - U_z w`. -/
theorem pk_sub {h : ℝ} (hh : 0 < h) (z : Phase d) (v w : 𝓢(Pos d, ℂ)) :
    pk h z (v - w) = pk h z v - pk h z w := by
  have h1 := pk_add hh z v ((-1 : ℂ) • w)
  rw [pk_smul hh] at h1
  simpa [sub_eq_add_neg] using h1

/-- The packet at the time `0`. -/
theorem orbState_zero (hW : IsPotential W) (z : Phase d) {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) (h : ℝ) (η : Pos d) :
    orbState W V h z r η 0 = pk h z (gau0 η) := by
  have h1 : linFlow W 0 z = 1 := Dyn.orbPath_zero hW z
  have h2 : flow W 0 z = z := (Dyn.isGlobalFlow hW).zero z
  simp [orbState, orbPhase, orbInt, orbGau, h1, h2, hr.start, gau0]

/-- The algebra of the next theorem. -/
theorem defect_algebra {E : Type*} [AddCommGroup E] [Module ℂ E] (c k : ℂ) (X Y : E) :
    c • Y = I • -(k • c • X) + c • (Y + (I * k) • X) := by module

/-- The explicit packet solves the Schrödinger equation up to the defect. -/
theorem hasDerivAt_orbState_defect {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {z : Phase d}
    (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r) (η : Pos d)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (s : ℝ) :
    HasDerivAt (orbState W V h z r η)
      (I • (-hamh h C.m fun x => W x + h * V x) (orbState W V h z r η s) +
        orbPhase W V h z s • pk h (flow W s z)
          (packetDefect C.m W V h (flow W s z) (orbGau W z r η s))) s := by
  obtain ⟨Bn, hm, hBW, hBV⟩ := exists_bounds C hW
  refine (hasDerivAt_orbState hW.isPotential hW.V_smooth.continuous hz hr η hh s).congr_deriv ?_
  have hU : CbB 1 (fun n => |Bn n| + (Bn n + Bn n)) fun x => W x + h * V x :=
    (hBW.add_mul zero_le_one hBV hh.le hh1).mono fun n => by linarith [abs_nonneg (Bn n)]
  have hm2 : CbB 1 (fun n => |Bn n| + (Bn n + Bn n)) C.m := hm.mono fun n => by
    linarith [le_abs_self (Bn n), hm.nonneg zero_le_one n]
  obtain ⟨o1, o2, -, -⟩ := pk_ops hm2 hU hh (flow W s z) (orbGau W z r η s)
  have e (u : L2 d) : (-hamh h C.m fun x => W x + h * V x) u =
      -(((h⁻¹ : ℝ) : ℂ) • (opP h C.m u - opX (fun x => W x + h * V x) u)) := rfl
  rw [e, orbState, map_smul, map_smul, ← smul_sub, o1, o2, ← pk_sub hh, packetDefect, pk_add hh,
    pk_smul hh]
  exact defect_algebra _ _ _ _

/-- `ψ' = iAψ + ρ` for `A = -B`, with the estimate of the difference to `e^{-isB}ψ(0)`. -/
theorem duhamel_error_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) {ψ ρ : ℝ → H}
    (hψ : ∀ s, HasDerivAt ψ (I • (-B) (ψ s) + ρ s) s) {s M : ℝ}
    (hr : ∀ σ, |σ| ≤ |s| → ‖ρ σ‖ ≤ M) : ‖prop B (-s) (ψ 0) - ψ s‖ ≤ |s| * M := by
  rw [← Op.prop_neg]
  exact Op.duhamel_error hB.neg hψ hr

/-- APPROX.  The evolved packet is an explicit Gaussian. -/
theorem approx_packet {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {z : Phase d}
    (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r) (M E : ℝ) :
    ∃ A, ∀ h, 0 < h → h ≤ 1 → ∀ s, |s| ≤ M → ∀ η : Pos d, ‖η‖ ≤ E →
      ‖Ug h C.m (fun x => W x + h * V x) (-s) (pk h z (gau0 η)) -
        cexp (I * ((orbInt W (fun x => 2 * W x) z s / h + orbInt W V z s : ℝ) : ℂ)) •
          pk h (flow W s z) (gauS (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η)‖ ≤
        A * √h := by
  obtain ⟨β, hβ⟩ := exists_orbGau_family hW.isPotential hr M E
  obtain ⟨A, hA, hd⟩ := exists_packetDefect_le C hW β
  refine ⟨M * A, fun h hh hh1 s hs η hη => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg s).trans hs
  have h1 := duhamel_error_neg (Op.isSelfAdjoint_hamh h C.m fun x => W x + h * V x)
    (hasDerivAt_orbState_defect C hW hz hr η hh hh1) (s := s) (M := A * √h) (fun σ hσ => ?_)
  · rw [orbState_zero hW.isPotential z hr] at h1
    calc _ ≤ |s| * (A * √h) := h1
      _ ≤ M * (A * √h) := by gcongr
      _ = _ := by ring
  · have h2 : ‖orbPhase W V h z σ‖ = 1 := by
      rw [orbPhase, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_smul, h2, one_mul, pk, Op.norm_pkt (c := cen h _) (Real.sqrt_pos.2 hh)]
    exact hd h hh hh1 _ ((Dyn.flow_mem_shell hW.isPotential σ z).2 hz) _
      (hβ σ (hσ.trans hs) η hη)

end Ret

end NextOrder
