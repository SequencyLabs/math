module

public import NextOrder.Returns.Input
public import NextOrder.Stub.R1
public import NextOrder.Stub.R3
public import NextOrder.Stub.R4
public import NextOrder.Stub.R5

/-!
# The limit at one return (node RETURN of RETURNS)

Let `z = (x,p)` be on the energy surface, `Φ^{s₀}z = z`, and `s = s₀ + √h t'`.  With `D₀ = δ_{s₀}`,
`δ_s = ∫_0^s 2W(q)`, `ν_s = ∫_0^s V(q)`:

`e^{-iD₀/h} h^{d/4} ⟨f₁(hD)δ_x, U(-s) f₂(hD) U_z g_η⟩ →
  conj(f₁(p)) f₂(p) e^{iν_{s₀}} e^{-it'² p·∇W(x)} G_{s₀,η}(-2t'p)`   as `h → 0`.

* `norm_pkf_sub_le`: `f₂(hD)U_z v = f₂(p)U_z v + O(√h)` in `L²`;
* `return_diff`, `return_replace`: by `approx_packet` the evolved vector may be replaced by the
  explicit Gaussian; `L²`-convergence and boundedness in the weighted class give convergence at the
  point `x` (`packet_sup`, `tendsto_zero_of_interp`);
* `inner_pt_pk_gauS`: the Gaussian packet at the point `x`, with the cut-off `f₁(hD)`;
* `tendsto_position`, `phase_return`: the argument and the phase near the return;
* `return_limit`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-- Schwartz functions are bounded and Lipschitz continuous. -/
theorem exists_lipschitz_schwartz (f : 𝓢(Pos d, ℂ)) : ∃ L, 0 ≤ L ∧ (∀ p, ‖f p‖ ≤ L) ∧
    ∀ p p', ‖f p - f p'‖ ≤ L * ‖p - p'‖ := by
  obtain ⟨C₀, h0, h0'⟩ := f.decay 0 0
  obtain ⟨C₁, h1, h1'⟩ := f.decay 0 1
  refine ⟨max C₀ C₁, h0.le.trans (le_max_left _ _),
    fun p => le_trans (by simpa using h0' p) (le_max_left _ _), fun p p' => ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => f.differentiableAt) (fun x _ => ?_) (mem_univ _) (mem_univ _)
  refine le_trans ?_ (le_max_right _ _)
  simpa [norm_iteratedFDeriv_one] using h1' x

/-- Packets depend linearly on the profile. -/
theorem pk_sub_smul {h : ℝ} (hh : 0 < h) (z : Phase d) (u v : 𝓢(Pos d, ℂ)) (c : ℂ) :
    pk h z (u - c • v) = pk h z u - c • pk h z v := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 : pkt (cen h z) (u - c • v) = pkt (cen h z) u - c • pkt (cen h z) v := by
    ext y
    rw [sub_apply, smul_apply, Op.pkt_coe (c := cen h z) hs,
      Op.pkt_coe (c := cen h z) hs, Op.pkt_coe (c := cen h z) hs]
    simp only [pktFn, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [pk, pk, pk, h1, Op.toLp_sub, Op.toLp_smul]

/-- `f(hD)U_z v = f(ξ) U_z v + O(√h)`, `z = (q,ξ)`, uniformly in `z`. -/
theorem norm_pkf_sub_le (f v : 𝓢(Pos d, ℂ)) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → ∀ z : Phase d,
    ‖pkf h z f v - f z.2 • pk h z v‖ ≤ A * √h := by
  obtain ⟨L, hL, -, hL2⟩ := exists_lipschitz_schwartz f
  have ht : (fun κ : Pos d => ((1 + ‖κ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  set G : 𝓢(Pos d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun κ : Pos d => ((1 + ‖κ‖ ^ 2 : ℝ) : ℂ)) (𝓕 v) with hG
  refine ⟨2 * Real.pi * L * ‖G.toLp 2 (volume : Measure (Pos d))‖, by positivity,
    fun h hh z => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hops := pk_ops (CbB.const 1 0) (CbB.const (d := d) 1 0) hh z
  have ht' : (fun κ : Pos d => f (z.2 + (2 * Real.pi * √h) • κ)).HasTemperateGrowth := by
    refine f.hasTemperateGrowth.comp (g := f)
      (f := fun κ : Pos d => z.2 + (2 * Real.pi * √h) • κ) ?_
    fun_prop
  rw [(hops v).2.2.1 f, ← pk_sub_smul hh, (hops _).2.2.2, ← SchwartzMap.norm_fourier_toL2_eq]
  have h1 : ‖(𝓕 ((SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => f (z.2 + (2 * Real.pi * √h) • κ))) v - f z.2 • v)).toLp 2
        (volume : Measure (Pos d))‖ ≤ (2 * Real.pi * L * √h) *
      ‖G.toLp 2 (volume : Measure (Pos d))‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ((SchwartzMap.fourierMultiplierCLM ℂ
      (fun κ => f (z.2 + (2 * Real.pi * √h) • κ))) v - f z.2 • v)) two_ne_zero volume,
      G.coeFn_toLp two_ne_zero volume] with κ e1 e2
    rw [e1, e2, FourierTransform.fourier_sub, FourierTransform.fourier_smul,
      SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq, sub_apply,
      smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht', hG,
      SchwartzMap.smulLeftCLM_apply_apply ht, ← sub_smul, norm_smul, norm_smul, ← mul_assoc]
    gcongr
    refine (hL2 _ _).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have : ‖κ‖ ≤ 1 + ‖κ‖ ^ 2 := by nlinarith [sq_nonneg (‖κ‖ - 1), norm_nonneg κ]
    calc L * (2 * Real.pi * √h * ‖κ‖) = 2 * Real.pi * L * √h * ‖κ‖ := by ring
      _ ≤ _ := by gcongr
  exact h1.trans_eq (by ring)

/-- Small in `L²` and bounded in the class: the interpolation estimate gives convergence. -/
theorem tendsto_zero_of_interp {G : ℝ → ℝ} {a K c n : ℝ}
    (hG0 : ∀ h, 0 ≤ G h)
    (hG : ∀ h, 0 < h → h ≤ 1 → ∀ R, 1 ≤ R → G h ≤ a * (R ^ n * (K * √h) + R⁻¹ * c)) :
    Tendsto G (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ a * (R⁻¹ * c) < ε / 2 := by
    have h1 : Tendsto (fun R : ℝ => a * (R⁻¹ * c)) atTop (𝓝 (a * (0 * c))) :=
      (tendsto_inv_atTop_zero.mul_const c).const_mul a
    rw [zero_mul, mul_zero] at h1
    exact ((eventually_ge_atTop 1).and (h1.eventually (gt_mem_nhds (half_pos hε)))).exists
  have h2 : Tendsto (fun h : ℝ => a * (R ^ n * (K * √h))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => a * (R ^ n * (K * √h)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with h h3 h4 h5
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hG0 h)]
  have := hG h h4 h5 R hR1
  rw [mul_add] at this
  linarith

/-- The entries of the linearised flow and of the root are bounded for `|s| ≤ M`. -/
theorem exists_bound_linFlow (hW : IsPotential W) {z : Phase d} {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) (M E : ℝ) : ∃ A : ℝ, E ≤ A ∧ ∀ s, |s| ≤ M →
      ‖(r s)⁻¹‖ ≤ A ∧ (∀ i j, ‖cornerP (linFlow W s z) i j‖ ≤ A) ∧
        ∀ i j, ‖cornerR (linFlow W s z) i j‖ ≤ A := by
  obtain ⟨A, h1, h2⟩ := exists_bound_path (isCompact_Icc (a := -M) (b := M))
    (M := fun t => linFlow W t z) (r := r)
    ((Dyn.continuous_orbPath hW).comp (by fun_prop : Continuous fun t : ℝ => (z, t))).continuousOn
    hr.continuous.continuousOn
    (fun s _ => isRootAlong_ne_zero hr (fun t => Dyn.isSympl_linFlow hW t z) s) E
  exact ⟨A, h1, fun s hs => h2 s (abs_le.1 hs)⟩

/-- The difference between the evolved packet, after the cut-off `f₂(hD)`, and the explicit Gaussian
is `O(√h)` in `L²` and bounded in the weighted class at the point `Φ^s z`. -/
theorem return_diff {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₂ : 𝓢(Pos d, ℂ))
    {z : Phase d} (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r)
    (M : ℝ) (η : Pos d) (k : ℕ) : ∃ A c : ℝ, 0 ≤ c ∧ ∀ h, 0 < h → h ≤ 1 → ∀ s, |s| ≤ M →
      ∀ D : L2 d, D = Ug h C.m (fun x => W x + h * V x) (-s) (pkf h z f₂ (gau0 η)) -
        (f₂ z.2 * cexp (I * ((orbInt W (fun x => 2 * W x) z s / h + orbInt W V z s : ℝ) : ℂ))) •
          pk h (flow W s z) (gauS (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η) →
      ‖D‖ ≤ A * √h ∧ (cen h (flow W s z)).InW k c D := by
  have hP := hW.isPotential
  obtain ⟨A₁, hA₁, h1⟩ := norm_pkf_sub_le f₂ (gau0 η)
  obtain ⟨A₂, h2⟩ := approx_packet C hW hz hr M ‖η‖
  -- the classes
  obtain ⟨E, hE, h3⟩ := exists_bound_linFlow hP hr M ‖η‖
  obtain ⟨β, hβ⟩ := gau_family d E
  obtain ⟨A₃, hA₃, h4⟩ := packet_mem (d := d) k β
  obtain ⟨A₄, hA₄, h5⟩ := packet_mult k f₂
  obtain ⟨A₅, hA₅, h6⟩ := packet_prop C hW M k
  choose γ hγ0 hγ using fun i j => (gau0 η).decay i j
  obtain ⟨A₆, hA₆, h7⟩ := packet_mem (d := d) k γ
  refine ⟨A₁ + ‖f₂ z.2‖ * A₂, A₅ * (A₄ * A₆) + ‖f₂ z.2‖ * A₃, by positivity,
    fun h hh hh1 s hs D hD => ⟨?_, ?_⟩⟩
  · set φ : ℂ := cexp (I * ((orbInt W (fun x => 2 * W x) z s / h + orbInt W V z s : ℝ) : ℂ))
    set G : L2 d := pk h (flow W s z)
      (gauS (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η)
    have e : D = Ug h C.m (fun x => W x + h * V x) (-s)
          (pkf h z f₂ (gau0 η) - f₂ z.2 • pk h z (gau0 η)) +
        f₂ z.2 • (Ug h C.m (fun x => W x + h * V x) (-s) (pk h z (gau0 η)) - φ • G) := by
      rw [hD, map_sub, map_smul, smul_sub, mul_smul]; abel
    rw [e]
    calc _ ≤ ‖Ug h C.m (fun x => W x + h * V x) (-s)
          (pkf h z f₂ (gau0 η) - f₂ z.2 • pk h z (gau0 η))‖ + ‖f₂ z.2 •
          (Ug h C.m (fun x => W x + h * V x) (-s) (pk h z (gau0 η)) - φ • G)‖ := norm_add_le _ _
      _ ≤ A₁ * √h + ‖f₂ z.2‖ * (A₂ * √h) := by
          rw [Op.norm_Ug_apply, norm_smul]
          gcongr
          · exact h1 h hh z
          · exact h2 h hh hh1 s hs η le_rfl
      _ = _ := by ring
  · have hL := (Dyn.isSympl_linFlow hP s z).isLagr
    have g1 := h4 _ (hβ (r s) _ _ η hL (hr.sq s) (h3 s hs).1 (h3 s hs).2.1 (h3 s hs).2.2 hE) h hh
      (flow W s z)
    have g2 := h6 h hh hh1 z s hs _ _ (by positivity)
      (h5 h hh hh1 z _ _ hA₆ (h7 (gau0 η) hγ h hh z))
    rw [Dyn.flowM_eq_flow C hW hz] at g2
    rw [hD]
    refine (g2.sub (g1.smul _)).mono le_rfl (le_of_eq ?_)
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The first part of RETURN: at the point `x` the evolved vector may be replaced by the explicit
Gaussian. -/
theorem return_replace {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    {z : Phase d} (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r)
    (x : Pos d) (s₀ : ℝ) (η : Pos d) (t' : ℝ) :
    Tendsto (fun h : ℝ => h ^ (d / 4 : ℝ) * ‖⟪pt h x f₁,
      Ug h C.m (fun x => W x + h * V x) (-(s₀ + √h * t')) (pkf h z f₂ (gau0 η)) -
        (f₂ z.2 * cexp (I * ((orbInt W (fun x => 2 * W x) z (s₀ + √h * t') / h +
          orbInt W V z (s₀ + √h * t') : ℝ) : ℂ))) • pk h (flow W (s₀ + √h * t') z)
            (gauS (r (s₀ + √h * t')) (cornerP (linFlow W (s₀ + √h * t') z))
              (cornerR (linFlow W (s₀ + √h * t') z)) η)⟫_ℂ‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, c, hc, h1⟩ := return_diff C hW f₂ hz hr (|s₀| + |t'|) η (d + 1)
  obtain ⟨A', hA', h2⟩ := packet_sup (d := d)
  obtain ⟨F, hF0, hF, -⟩ := exists_lipschitz_schwartz f₁
  have key : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ R : ℝ, 1 ≤ R → h ^ (d / 4 : ℝ) * ‖⟪pt h x f₁,
      Ug h C.m (fun x => W x + h * V x) (-(s₀ + √h * t')) (pkf h z f₂ (gau0 η)) -
        (f₂ z.2 * cexp (I * ((orbInt W (fun x => 2 * W x) z (s₀ + √h * t') / h +
          orbInt W V z (s₀ + √h * t') : ℝ) : ℂ))) • pk h (flow W (s₀ + √h * t') z)
            (gauS (r (s₀ + √h * t')) (cornerP (linFlow W (s₀ + √h * t') z))
              (cornerR (linFlow W (s₀ + √h * t') z)) η)⟫_ℂ‖ ≤
        A' * F * (R ^ (d / 2 : ℝ) * (A * √h) + R⁻¹ * c) := by
    intro h hh hh1 R hR
    have hs : |s₀ + √h * t'| ≤ |s₀| + |t'| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg h)]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 hh1)
    obtain ⟨h3, h4⟩ := h1 h hh hh1 _ hs _ rfl
    refine (h2 f₁ F hF h hh x _ _ c R hR hc h4).trans ?_
    gcongr
  -- the function has to be nonnegative for all `h`
  have h3 : Tendsto (fun h : ℝ => |h ^ (d / 4 : ℝ)| * ‖⟪pt h x f₁,
      Ug h C.m (fun x => W x + h * V x) (-(s₀ + √h * t')) (pkf h z f₂ (gau0 η)) -
        (f₂ z.2 * cexp (I * ((orbInt W (fun x => 2 * W x) z (s₀ + √h * t') / h +
          orbInt W V z (s₀ + √h * t') : ℝ) : ℂ))) • pk h (flow W (s₀ + √h * t') z)
            (gauS (r (s₀ + √h * t')) (cornerP (linFlow W (s₀ + √h * t') z))
              (cornerR (linFlow W (s₀ + √h * t') z)) η)⟫_ℂ‖) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_of_interp (a := A' * F) (K := A) (c := c) (n := (d / 2 : ℝ))
      (fun h => by positivity) fun h hh hh1 R hR => ?_
    rw [abs_of_pos (Real.rpow_pos_of_pos hh _)]
    exact key h hh hh1 R hR
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [abs_of_pos (Real.rpow_pos_of_pos hh _)]

/-- A Gaussian packet at a point: the cut-off `f(hD)` becomes the factor `f(p)`, up to
`O(|ξ - p| + √h)`. -/
theorem inner_pt_pk_gauS (f : 𝓢(Pos d, ℂ)) (E : ℝ) : ∃ A : ℝ, ∀ (r : ℂ) (P R : CMat d) (η : Pos d),
    IsLagr P R → r ^ 2 = P.det → ‖r⁻¹‖ ≤ E → (∀ i j, ‖P i j‖ ≤ E) → (∀ i j, ‖R i j‖ ≤ E) →
      ‖η‖ ≤ E → ∀ h, 0 < h → ∀ (x p : Pos d) (z : Phase d),
        ‖((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ⟪pt h x f, pk h z (gauS r P R η)⟫_ℂ -
          cexp (I * ((⟪z.2, x - z.1⟫_ℝ / h : ℝ) : ℂ)) *
            (conj (f p) * gau r P R η ((√h)⁻¹ • (x - z.1)))‖ ≤ A * (‖z.2 - p‖ + √h) := by
  obtain ⟨L, hL, hL1, hL2⟩ := exists_lipschitz_schwartz f
  obtain ⟨C₀, h0⟩ := gau_fourier_integral_bound (d := d) 0 E
  obtain ⟨C₁, h1⟩ := gau_fourier_integral_bound (d := d) 1 E
  refine ⟨L * |C₀| + 2 * Real.pi * L * |C₁|,
    fun r P R η hPR hr g1 g2 g3 g4 h hh x p z => ?_⟩
  obtain ⟨i0, h0⟩ := h0 r P R η hPR hr g1 g2 g3 g4
  obtain ⟨i1, h1⟩ := h1 r P R η hPR hr g1 g2 g3 g4
  simp only [pow_zero, one_mul, pow_one] at i0 h0 i1 h1
  have hpi := Real.pi_pos
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  set G : 𝓢(Pos d, ℂ) := gauS r P R η with hG
  set y : Pos d := (√h)⁻¹ • (x - z.1) with hy
  have hFc : Continuous (𝓕 (G : Pos d → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 G : 𝓢(Pos d, ℂ)).continuous
  have he (κ : Pos d) : ‖cexp (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
    rw [show (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ)) = ((2 * Real.pi * ⟪κ, y⟫_ℝ : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  -- Fourier inversion
  have hinv : gau r P R η y =
      ∫ κ : Pos d, 𝓕 (G : Pos d → ℂ) κ * cexp (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ)) := by
    have e1 : 𝓕⁻ (𝓕 G : 𝓢(Pos d, ℂ)) y = G y := by rw [FourierTransform.fourierInv_fourier_eq]
    rw [← gauS_apply hPR hr, ← hG, ← e1, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun κ => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have iA : Integrable fun κ : Pos d => conj (f (z.2 + (2 * Real.pi * √h) • κ)) *
      𝓕 (G : Pos d → ℂ) κ * cexp (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ)) := by
    refine (i0.const_mul L).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun κ => ?_)
    rw [norm_mul, he, mul_one, norm_mul, RCLike.norm_conj]
    gcongr
    exact hL1 _
  have iB : Integrable fun κ : Pos d => conj (f p) *
      (𝓕 (G : Pos d → ℂ) κ * cexp (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ))) := by
    refine (i0.const_mul L).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun κ => ?_)
    rw [norm_mul, norm_mul, he, mul_one, RCLike.norm_conj]
    gcongr
    exact hL1 _
  have e2 : ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ((h ^ (-(d / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, ofReal_one]
  have e3 : ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ⟪pt h x f, pk h z G⟫_ℂ -
      cexp (I * ((⟪z.2, x - z.1⟫_ℝ / h : ℝ) : ℂ)) * (conj (f p) * gau r P R η y) =
      cexp (I * ((⟪z.2, x - z.1⟫_ℝ / h : ℝ) : ℂ)) *
        ∫ κ : Pos d, (conj (f (z.2 + (2 * Real.pi * √h) • κ)) * 𝓕 (G : Pos d → ℂ) κ *
            cexp (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ)) -
          conj (f p) * (𝓕 (G : Pos d → ℂ) κ *
            cexp (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ)))) := by
    rw [integral_sub iA iB, integral_const_mul, ← hinv, inner_pt_pk f G hh x z]
    linear_combination (cexp (I * ((⟪z.2, x - z.1⟫_ℝ / h : ℝ) : ℂ)) *
      ∫ κ : Pos d, conj (f (z.2 + (2 * Real.pi * √h) • κ)) * 𝓕 (G : Pos d → ℂ) κ *
        cexp (2 * Real.pi * I * ((⟪κ, y⟫_ℝ : ℝ) : ℂ))) * e2
  rw [e3, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have iC : Integrable fun κ : Pos d => L * ‖z.2 - p‖ * ‖𝓕 (G : Pos d → ℂ) κ‖ +
      L * (2 * Real.pi * √h) * (‖κ‖ * ‖𝓕 (G : Pos d → ℂ) κ‖) :=
    (i0.const_mul _).add (i1.const_mul _)
  calc _ ≤ ∫ κ : Pos d, (L * ‖z.2 - p‖ * ‖𝓕 (G : Pos d → ℂ) κ‖ +
        L * (2 * Real.pi * √h) * (‖κ‖ * ‖𝓕 (G : Pos d → ℂ) κ‖)) := by
        refine norm_integral_le_of_norm_le iC (.of_forall fun κ => ?_)
        rw [mul_assoc, ← sub_mul, ← map_sub, norm_mul, norm_mul, he, mul_one, RCLike.norm_conj]
        calc _ ≤ L * (‖z.2 - p‖ + 2 * Real.pi * √h * ‖κ‖) * ‖𝓕 (G : Pos d → ℂ) κ‖ := by
              gcongr
              refine (hL2 _ _).trans ?_
              gcongr
              rw [add_sub_right_comm]
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ = _ := by ring
    _ = L * ‖z.2 - p‖ * (∫ κ : Pos d, ‖𝓕 (G : Pos d → ℂ) κ‖) +
        L * (2 * Real.pi * √h) * ∫ κ : Pos d, ‖κ‖ * ‖𝓕 (G : Pos d → ℂ) κ‖ := by
        rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ L * ‖z.2 - p‖ * |C₀| + L * (2 * Real.pi * √h) * |C₁| := by
        gcongr
        · exact h0.trans (le_abs_self _)
        · exact h1.trans (le_abs_self _)
    _ ≤ _ := by
        have k1 : 0 ≤ L * |C₀| * √h := by positivity
        have k2 : 0 ≤ 2 * Real.pi * L * |C₁| * ‖z.2 - p‖ := by positivity
        nlinarith [k1, k2]

theorem tendsto_sqrt_right : Tendsto (fun h : ℝ => √h) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Real.sqrt_pos.2 hh

theorem tendsto_time (s₀ t' : ℝ) : Tendsto (fun h : ℝ => s₀ + √h * t') (𝓝[>] 0) (𝓝 s₀) := by
  have : Continuous fun h : ℝ => s₀ + √h * t' := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Near a return the position moves with the velocity `2p`. -/
theorem tendsto_position (hW : IsPotential W) {z : Phase d} {s₀ : ℝ} (h0 : flow W s₀ z = z)
    (t' : ℝ) : Tendsto (fun h : ℝ => (√h)⁻¹ • (z.1 - (flow W (s₀ + √h * t') z).1)) (𝓝[>] 0)
      (𝓝 (-(2 * t') • z.2)) := by
  have h1 : HasDerivAt (fun s => (flow W s z).1) ((2 : ℝ) • z.2) s₀ := by
    have : HasDerivAt (fun s => (flow W s z).1) ((2 : ℝ) • (flow W s₀ z).2) s₀ :=
      ((Dyn.isGlobalFlow hW).hasDerivAt s₀ z).fst
    rwa [h0] at this
  have h2 : HasDerivAt (fun a : ℝ => s₀ + a * t') t' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t').const_add s₀
  have h3 : HasDerivAt (fun a : ℝ => (flow W (s₀ + a * t') z).1) (t' • (2 : ℝ) • z.2) 0 :=
    HasDerivAt.scomp (g₁ := fun s => (flow W s z).1) (h := fun a : ℝ => s₀ + a * t') (0 : ℝ)
      (by simpa only [zero_mul, add_zero] using h1) h2
  have h4 := (hasDerivAt_iff_tendsto_slope_zero.1 h3).comp
    (tendsto_sqrt_right.mono_right (nhdsWithin_mono _ fun a ha => ne_of_gt ha))
  have h5 := h4.neg
  rw [show -(2 * t') • z.2 = -(t' • (2 : ℝ) • z.2) by rw [smul_smul, neg_smul, mul_comm]]
  refine h5.congr fun h => ?_
  simp only [Function.comp_apply, zero_add, zero_mul, add_zero, h0]
  rw [← smul_neg, neg_sub]

theorem continuous_orbInt (hW : IsPotential W) (hV : Continuous V) (z : Phase d) :
    Continuous fun s => orbInt W V z s := by
  have : Continuous fun s => V (flow W s z).1 :=
    hV.comp (continuous_fst.comp (Dyn.continuous_flow_left hW z))
  exact intervalIntegral.continuous_primitive (fun a b => this.intervalIntegrable a b) 0

/-- RETURN.  The limit at one return, on the scale `√h` in time. -/
theorem return_limit {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    {z : Phase d} (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r)
    {s₀ : ℝ} (h0 : flow W s₀ z = z) (η : Pos d) (t' : ℝ) :
    Tendsto (fun h : ℝ => cexp (-(I * ((orbInt W (fun x => 2 * W x) z s₀ / h : ℝ) : ℂ))) *
        ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ⟪pt h z.1 f₁, Ug h C.m (fun x => W x + h * V x)
          (-(s₀ + √h * t')) (pkf h z f₂ (gau0 η))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (conj (f₁ z.2) * f₂ z.2 * cexp (I * (orbInt W V z s₀ : ℂ)) *
        cexp (-(I * ((t' ^ 2 * ⟪z.2, gradient W z.1⟫_ℝ : ℝ) : ℂ))) *
        gau (r s₀) (cornerP (linFlow W s₀ z)) (cornerR (linFlow W s₀ z)) η
          (-(2 * t') • z.2))) := by
  have hP := hW.isPotential
  have hflow := Dyn.continuous_flow_left hP z
  have hsympl (s : ℝ) : IsSympl (linFlow W s z) := Dyn.isSympl_linFlow hP s z
  have hst := tendsto_time s₀ t'
  -- the explicit part converges
  have hmain : Tendsto (fun h : ℝ => conj (f₁ z.2) * f₂ z.2 *
      cexp (I * (orbInt W V z (s₀ + √h * t') : ℂ)) *
      cexp (I * (((orbInt W (fun x => 2 * W x) z (s₀ + √h * t') -
        orbInt W (fun x => 2 * W x) z s₀ +
        ⟪(flow W (s₀ + √h * t') z).2, z.1 - (flow W (s₀ + √h * t') z).1⟫_ℝ) / h : ℝ) : ℂ)) *
      gau (r (s₀ + √h * t')) (cornerP (linFlow W (s₀ + √h * t') z))
        (cornerR (linFlow W (s₀ + √h * t') z)) η
          ((√h)⁻¹ • (z.1 - (flow W (s₀ + √h * t') z).1))) (𝓝[>] 0)
      (𝓝 (conj (f₁ z.2) * f₂ z.2 * cexp (I * (orbInt W V z s₀ : ℂ)) *
        cexp (I * ((-(t' ^ 2 * ⟪z.2, gradient W z.1⟫_ℝ) : ℝ) : ℂ)) *
        gau (r s₀) (cornerP (linFlow W s₀ z)) (cornerR (linFlow W s₀ z)) η
          (-(2 * t') • z.2))) := by
    refine Tendsto.mul (Tendsto.mul (tendsto_const_nhds.mul ?_) ?_) ?_
    · have : Continuous fun s => cexp (I * (orbInt W V z s : ℂ)) := by
        have := continuous_orbInt hP hW.V_smooth.continuous z
        fun_prop
      exact (this.tendsto s₀).comp hst
    · have : Continuous fun a : ℝ => cexp (I * (a : ℂ)) := by fun_prop
      exact (this.tendsto _).comp (phase_return hW hz h0 t')
    · have hlin : Continuous fun s => linFlow W s z :=
        (Dyn.continuous_orbPath hP).comp (by fun_prop : Continuous fun t : ℝ => (z, t))
      have hc : Continuous fun q : ℝ × Pos d => gau (r q.1) (cornerP (linFlow W q.1 z))
          (cornerR (linFlow W q.1 z)) η q.2 :=
        continuous_gau_param (r := fun q : ℝ × Pos d => r q.1)
          (P := fun q : ℝ × Pos d => cornerP (linFlow W q.1 z))
          (R := fun q : ℝ × Pos d => cornerR (linFlow W q.1 z)) (η := fun _ => η)
          (y := fun q : ℝ × Pos d => q.2) (hr.continuous.comp continuous_fst)
          (fun q => isRootAlong_ne_zero hr hsympl q.1)
          (fun i j => (continuous_cornerP_apply i j).comp (hlin.comp continuous_fst))
          (fun i j => (continuous_cornerR_apply i j).comp (hlin.comp continuous_fst))
          (fun q => (hsympl q.1).isLagr.isUnit) continuous_const continuous_snd
      exact (hc.tendsto (s₀, -(2 * t') • z.2)).comp
        (hst.prodMk_nhds (tendsto_position hP h0 t'))
  -- the error
  obtain ⟨E, hE, hb⟩ := exists_bound_linFlow hP hr (|s₀| + |t'|) ‖η‖
  obtain ⟨A, hA⟩ := inner_pt_pk_gauS f₁ E
  have herr : Tendsto (fun h : ℝ => h ^ (d / 4 : ℝ) * ‖⟪pt h z.1 f₁,
      Ug h C.m (fun x => W x + h * V x) (-(s₀ + √h * t')) (pkf h z f₂ (gau0 η)) -
        (f₂ z.2 * cexp (I * ((orbInt W (fun x => 2 * W x) z (s₀ + √h * t') / h +
          orbInt W V z (s₀ + √h * t') : ℝ) : ℂ))) • pk h (flow W (s₀ + √h * t') z)
            (gauS (r (s₀ + √h * t')) (cornerP (linFlow W (s₀ + √h * t') z))
              (cornerR (linFlow W (s₀ + √h * t') z)) η)⟫_ℂ‖ +
        ‖f₂ z.2‖ * (A * (‖(flow W (s₀ + √h * t') z).2 - z.2‖ + √h))) (𝓝[>] 0) (𝓝 0) := by
    have k1 : Tendsto (fun h : ℝ => (flow W (s₀ + √h * t') z).2) (𝓝[>] 0) (𝓝 z.2) := by
      have := ((continuous_snd.comp hflow).tendsto s₀).comp hst
      simpa only [Function.comp_def, h0] using this
    have k2 : Tendsto (fun h : ℝ => ‖(flow W (s₀ + √h * t') z).2 - z.2‖ + √h) (𝓝[>] 0) (𝓝 0) := by
      simpa using (k1.sub_const z.2).norm.add (tendsto_sqrt_right.mono_right nhdsWithin_le_nhds)
    simpa using (return_replace C hW f₁ f₂ hz hr z.1 s₀ η t').add
      ((k2.const_mul A).const_mul ‖f₂ z.2‖)
  -- conclusion
  rw [show -(I * ((t' ^ 2 * ⟪z.2, gradient W z.1⟫_ℝ : ℝ) : ℂ)) =
    I * ((-(t' ^ 2 * ⟪z.2, gradient W z.1⟫_ℝ) : ℝ) : ℂ) by push_cast; ring]
  refine (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun h => dist_nonneg) ?_ herr)).2 hmain
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
    with h hh hh1
  have hh : 0 < h := hh
  have hs : |s₀ + √h * t'| ≤ |s₀| + |t'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg h)]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 hh1)
  set s := s₀ + √h * t'
  obtain ⟨b1, b2, b3⟩ := hb s hs
  have h1 := hA (r s) _ _ η (hsympl s).isLagr (hr.sq s) b1 b2 b3 hE h hh z.1 z.2 (flow W s z)
  set G := gauS (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η
  set u := Ug h C.m (fun x => W x + h * V x) (-s) (pkf h z f₂ (gau0 η))
  set δ₀ := orbInt W (fun x => 2 * W x) z s₀
  set δ := orbInt W (fun x => 2 * W x) z s
  set ν := orbInt W V z s
  set g := gau (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η
    ((√h)⁻¹ • (z.1 - (flow W s z).1))
  set b := ⟪(flow W s z).2, z.1 - (flow W s z).1⟫_ℝ
  have e1 : cexp (I * (((δ - δ₀ + b) / h : ℝ) : ℂ)) * cexp (I * (ν : ℂ)) =
      cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * cexp (I * ((δ / h + ν : ℝ) : ℂ)) *
        cexp (I * ((b / h : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have e2 : cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ⟪pt h z.1 f₁, u⟫_ℂ -
      conj (f₁ z.2) * f₂ z.2 * cexp (I * (ν : ℂ)) * cexp (I * (((δ - δ₀ + b) / h : ℝ) : ℂ)) * g =
      cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * (((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
        ⟪pt h z.1 f₁, u - (f₂ z.2 * cexp (I * ((δ / h + ν : ℝ) : ℂ))) • pk h (flow W s z) G⟫_ℂ) +
      cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * cexp (I * ((δ / h + ν : ℝ) : ℂ)) * (f₂ z.2 *
        (((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ⟪pt h z.1 f₁, pk h (flow W s z) G⟫_ℂ -
          cexp (I * ((b / h : ℝ) : ℂ)) * (conj (f₁ z.2) * g))) := by
    rw [inner_sub_right, inner_smul_right]
    linear_combination (-(conj (f₁ z.2) * f₂ z.2 * g)) * e1
  have n1 (a : ℝ) : ‖cexp (I * (a : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have n2 : ‖cexp (-(I * ((δ₀ / h : ℝ) : ℂ)))‖ = 1 := by
    rw [← mul_neg, ← ofReal_neg, n1]
  rw [dist_eq_norm, e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, n1, n2, one_mul, one_mul, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

end Ret

end NextOrder
