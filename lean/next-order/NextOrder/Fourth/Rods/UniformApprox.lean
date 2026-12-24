module

public import NextOrder.Fourth.Rods.FlowOfCut
public import NextOrder.Returns.Approx

/-!
# The evolved packet is an explicit Gaussian, uniformly near the energy surface (node T3)

Let `z = (q,p)` with the energy `ε = |p|² - W(q)`, not necessarily `0`, `(q_s,p_s) = Φ^s z`.  Then

`‖e^{-isH/h} U_z g - e^{i(δ_s/h + ν_s)} U_{Φ^s z} G_s‖ ≤ A√h`, `δ_s = ∫_0^s (|p|² + W)`,

with `ν_s = ∫_0^s V(q)` and the Gaussian `G_s` of the linearised flow, for all `z` with `|ε| ≤ e₀`,
with one constant `A`.

**Proof.**  The point `z` lies on the energy surface of the potential `W' = W + ε`, which has the
same flow.  The two Hamiltonians differ by the constant `ε`, so the groups differ by the factor
`e^{isε/h}`, and `∫_0^s 2W'(q) = ∫_0^s 2|p|² = act`; this gives the phase `act - sε = actG`.  So
the four steps of `Returns/Approx` can be used for `W'`; only the constants have to be independent
of the point:

1. `|dΦ^s| ≤ e^{K|s|}` with a bound `K` of `W''` (`R7.norm_linFlow_le`).  The symplectic maps of
   norm at most `e^{KM}` are a compact set, and `det(A+iB) ≠ 0` there, so `|r⁻¹|`, `P`, `R` are
   bounded and the Gaussians are one bounded family of Schwartz functions
   (`R7.exists_orbGau_uniform`).
2. `|b(κ)| ≤ Ca⁴|κ|⁴` for the defect of the symbol `m`, now for `|p|² ≤ B + 1 < K²`
   (`R7.exists_symDefect_le`).
3. The defect of the explicit packet in the Schrödinger equation is `O(√h)` with a constant that
   depends on the class of the potentials only (`R7.exists_packetDefect_le`).
4. Duhamel's formula (`R7.exists_approx_shell`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology Laplacian Matrix
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder.Fourth.Rods

variable {d : ℕ} {W V : Pos d → ℝ}

namespace R7

/-! ## 1. The Gaussians are a bounded family, uniformly in the initial point -/

/-- `‖D(∇W)(x)‖ ≤ B₂` for a potential in a bounded set of `C_b^∞`. -/
theorem norm_fderiv_gradient_le {Bn : ℕ → ℝ} (hW : CbB 1 Bn W) (x : Pos d) :
    ‖fderiv ℝ (gradient W) x‖ ≤ Bn 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ Bn 2 := by
    refine le_of_eq_of_le ?_ (hW.norm_iteratedFDeriv_le 2 x)
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (hW.nonneg zero_le_one 2) fun a => ?_
  set b := fderiv ℝ (gradient W) x a with hb
  rcases (norm_nonneg b).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (hW.nonneg zero_le_one 2) (norm_nonneg a)
  · refine le_of_mul_le_mul_right ?_ h
    calc ‖b‖ * ‖b‖ = fderiv ℝ (fderiv ℝ W) x a b := by
          rw [← Ret.inner_fderiv_gradient (contDiff_infty.1 hW.smooth 2), ← hb,
            real_inner_self_eq_norm_mul_norm]
      _ ≤ ‖fderiv ℝ (fderiv ℝ W) x‖ * ‖a‖ * ‖b‖ :=
          (le_abs_self _).trans ((fderiv ℝ (fderiv ℝ W) x).le_opNorm₂ a b)
      _ ≤ _ := by gcongr

/-- **Gronwall** for the linearised flow: `‖dΦ^s(z)‖ ≤ e^{K|s|}`, uniformly in `z`. -/
theorem norm_linFlow_le (hW : IsPotential W) {K : ℝ} (hK2 : 2 ≤ K)
    (hK : ∀ x, ‖fderiv ℝ (gradient W) x‖ ≤ K) (s : ℝ) (z : Phase d) :
    ‖linFlow W s z‖ ≤ Real.exp (K * |s|) := by
  have hv : ContDiff ℝ 2 (hamField W) := by exact_mod_cast Dyn.IsPotential.contDiff_field hW 2
  have hd := fun t => Dyn.hasDerivAt_fderiv_flow (Dyn.isGlobalFlow hW) hv t z
  have hK0 : 0 ≤ K := by linarith
  have h0 : linFlow W 0 z = 1 := Dyn.orbPath_zero hW z
  have h1 : ‖(1 : Phase d →L[ℝ] Phase d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hL (y : Phase d) : ‖fderiv ℝ (hamField W) y‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v => ?_
    rw [Ret.fderiv_hamField_apply hW]
    refine max_le ?_ ?_
    · rw [norm_smul, Real.norm_two]
      exact mul_le_mul hK2 (norm_snd_le v) (norm_nonneg _) hK0
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hK _) (norm_fst_le v) (norm_nonneg _) hK0)
  have key (f f' : ℝ → Phase d →L[ℝ] Phase d) (hf : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 1)
      (hb : ∀ t, ‖f' t‖ ≤ K * ‖f t‖) {t : ℝ} (ht : 0 ≤ t) : ‖f t‖ ≤ Real.exp (K * t) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t) (δ := 1) (ε := 0)
      (K := K) (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).hasDerivWithinAt) (by rw [hf0]; exact h1)
      (fun s _ => by rw [add_zero]; exact hb s) t ⟨ht, le_rfl⟩
    simpa [gronwallBound_ε0] using h
  have hb (t : ℝ) : ‖(fderiv ℝ (hamField W) (flow W t z)).comp (linFlow W t z)‖ ≤
      K * ‖linFlow W t z‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hL _)
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
    exact key _ _ hd h0 hb h
  · rw [abs_of_nonpos h]
    have h2 := key (fun t => linFlow W (-t) z)
      (fun t => -((fderiv ℝ (hamField W) (flow W (-t) z)).comp (linFlow W (-t) z)))
      (fun t => ((hd (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul ℝ _))
      (by simpa using h0)
      (fun t => by rw [norm_neg]; exact hb (-t)) (neg_nonneg.2 h)
    simpa using h2

/-- The symplectic maps of norm at most `R` are a compact set. -/
theorem isCompact_sympl (d : ℕ) (R : ℝ) :
    IsCompact {M : Phase d →L[ℝ] Phase d | IsSympl M ∧ ‖M‖ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded (IsClosed.and ?_ ?_) ?_
  · have e : {M : Phase d →L[ℝ] Phase d | IsSympl M} =
        ⋂ u, ⋂ v, {M | omega (M u) (M v) = omega u v} := by ext M; simp [IsSympl]
    change IsClosed {M : Phase d →L[ℝ] Phase d | IsSympl M}
    rw [e]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq ?_ continuous_const
    unfold omega
    fun_prop
  · exact isClosed_le continuous_norm continuous_const
  · exact (Metric.isBounded_closedBall (x := (0 : Phase d →L[ℝ] Phase d)) (r := R)).subset
      fun M hM => by simpa using hM.2

/-- **The Gaussians of all orbits are one bounded family** of Schwartz functions for `|s| ≤ M`,
uniformly for all potentials with `|W''| ≤ K`, all initial points and all roots. -/
theorem exists_orbGau_uniform (d : ℕ) (K M : ℝ) : ∃ β : ℕ → ℕ → ℝ, ∀ W : Pos d → ℝ,
    IsPotential W → (∀ x, ‖fderiv ℝ (gradient W) x‖ ≤ K) → ∀ (z : Phase d) (r : ℝ → ℂ),
      IsRootAlong (fun t => linFlow W t z) r → ∀ s, |s| ≤ M → ∀ i j x,
        ‖x‖ ^ i * ‖iteratedFDeriv ℝ j (Ret.orbGau W z r 0 s) x‖ ≤ β i j := by
  set K' := max 2 K
  have hK' : 0 ≤ K' := zero_le_two.trans (le_max_left _ _)
  have hdet : Continuous fun M : Phase d →L[ℝ] Phase d => gaussDet M := by
    simp only [gaussDet_eq]
    exact (continuous_matrix fun i j => Ret.continuous_cornerP_apply i j).matrix_det
  obtain ⟨A, hA, h1⟩ := Ret.exists_bound_path (isCompact_sympl d (Real.exp (K' * M)))
    continuousOn_id hdet.continuousOn (fun M hM => hM.1.isLagr.det_ne_zero) 1
  obtain ⟨β, hβ⟩ := Ret.gau_family d A
  refine ⟨β, fun W hW hWK z r hr s hs i j x => ?_⟩
  have hS := Dyn.isSympl_linFlow hW s z
  obtain ⟨h2, h3, h4⟩ := h1 (linFlow W s z) ⟨hS, (norm_linFlow_le hW (le_max_left _ _)
    (fun x => (hWK x).trans (le_max_right _ _)) s z).trans (by gcongr)⟩
  have h5 : ‖(r s)⁻¹‖ ≤ A := by
    rw [← hr.sq s, ← inv_pow, norm_pow] at h2
    rcases le_total ‖(r s)⁻¹‖ 1 with h | h
    · exact h.trans hA
    · exact (le_self_pow₀ h two_ne_zero).trans h2
  exact hβ _ _ _ 0 hS.isLagr (hr.sq s) h5 h3 h4 (by simp; linarith) i j x

/-! ## 2. The defects, uniformly near the energy surface -/

/-- `|b(κ)| ≤ C a⁴|κ|⁴`, uniformly for `|p|² ≤ B + 1 < K²`. -/
theorem exists_symDefect_le {B : ℝ} (C : Cut d B) : ∃ A, 0 ≤ A ∧ ∀ p : Pos d, ‖p‖ ^ 2 ≤ B + 1 →
    ∀ a κ, |Ret.symDefect C.m p a κ| ≤ A * a ^ 4 * ‖κ‖ ^ 4 := by
  obtain ⟨D, hD⟩ := C.m_bounded 0
  have hK := C.K_pos
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hB : √(B + 1) < C.K := by
    rw [Real.sqrt_lt' hK]; linarith [C.gap]
  set r := C.K - √(B + 1) with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  refine ⟨((D + C.K ^ 2) / r ^ 4 + 2 * C.K / r ^ 3 + 1 / r ^ 2) * (2 * Real.pi) ^ 4, by positivity,
    fun p hp a κ => ?_⟩
  have hp1 : ‖p‖ ≤ √(B + 1) := Real.le_sqrt_of_sq_le hp
  have hpK : ‖p‖ ≤ C.K := hp1.trans hB.le
  set η := (2 * Real.pi * a) • κ with hη
  have hη4 : ‖η‖ ^ 4 = (2 * Real.pi) ^ 4 * (a ^ 4 * ‖κ‖ ^ 4) := by
    rw [hη, norm_smul, mul_pow, Real.norm_eq_abs, (show Even 4 by decide).pow_abs]; ring
  have e : Ret.symDefect C.m p a κ = C.m (p + η) - (‖p‖ ^ 2 + 2 * ⟪p, η⟫_ℝ + ‖η‖ ^ 2) := by
    rw [Ret.symDefect]; ring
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
    calc _ ≤ _ := h5
      _ ≤ (D + C.K ^ 2) * (‖η‖ / r) ^ 4 + 2 * C.K * ‖η‖ * (‖η‖ / r) ^ 3 +
          ‖η‖ ^ 2 * (‖η‖ / r) ^ 2 := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · gcongr; exact one_le_pow₀ h6
          · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h6)
          · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h6)
      _ = _ := by field_simp

/-- The defect is `O(√h)` in `L²`, uniformly on bounded families, on the energy surface and for all
potentials of one class with `W ≤ B + 1`. -/
theorem exists_packetDefect_le {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} (hm : CbB 1 Bn C.m)
    (β : ℕ → ℕ → ℝ) : ∃ A, 0 ≤ A ∧ ∀ W V : Pos d → ℝ, CbB 1 Bn W → CbB 1 Bn V →
      (∀ x, W x ≤ B + 1) → ∀ h, 0 < h → h ≤ 1 → ∀ z ∈ shell W, ∀ v : 𝓢(Pos d, ℂ),
      (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) →
        ‖(Ret.packetDefect C.m W V h z v).toLp 2 (volume : Measure (Pos d))‖ ≤ A * √h := by
  obtain ⟨Cb, hCb, hb⟩ := exists_symDefect_le C
  obtain ⟨β', hβ'⟩ := Ret.fourier_family (d := d) β
  obtain ⟨C₁, hC₁, h1⟩ := Ret.exists_norm_toLp_le (d := d) β 3
  obtain ⟨C₂, hC₂, h2⟩ := Ret.exists_norm_toLp_le (d := d) β' 4
  have hB3 := hm.nonneg zero_le_one 3
  have hB1 := hm.nonneg zero_le_one 1
  refine ⟨(Bn 3 + Bn 1) * C₁ + Cb * C₂, by positivity,
    fun W V hBW hBV hup h hh hh1 z hz v hv => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hz' : ‖z.2‖ ^ 2 ≤ B + 1 := (show ‖z.2‖ ^ 2 = W z.1 from hz).trans_le (hup _)
  set b := SchwartzMap.fourierMultiplierCLM ℂ (fun κ => (Ret.symDefect C.m z.2 √h κ : ℂ)) v
    with hbdef
  set u := Ret.packetDefect C.m W V h z v - (I * ((h⁻¹ : ℝ) : ℂ)) • b with hu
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
    rw [hu, hbdef, Ret.packetDefect_apply hm hBW hBV hh hh1 hz, norm_neg, norm_mul,
      Complex.norm_I, one_mul, norm_mul, Complex.norm_real, ← mul_assoc]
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
    rw [hbdef, Ret.fourier_fourierMultiplierCLM (Ret.temperate_symDefect hm _ _), smul_eq_mul,
      norm_mul, Complex.norm_real, ← mul_assoc]
    gcongr
    refine (hb z.2 hz' √h κ).trans ?_
    gcongr
    linarith
  have h6 : (Ret.packetDefect C.m W V h z v).toLp 2 (volume : Measure (Pos d)) =
      u.toLp 2 volume + (I * ((h⁻¹ : ℝ) : ℂ)) • b.toLp 2 volume := by
    have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Pos d))).map_add u
      ((I * ((h⁻¹ : ℝ) : ℂ)) • b)
    rw [map_smul, hu, sub_add_cancel] at this
    exact this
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

/-! ## 3. The estimate on the energy surface, with uniform constants -/

/-- The explicit packet solves the Schrödinger equation up to the defect. -/
theorem hasDerivAt_orbState_defect {m : Pos d → ℝ} {Bn : ℕ → ℝ} (hm : CbB 1 Bn m)
    (hBW : CbB 1 Bn W) (hBV : CbB 1 Bn V) (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W)
    {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r) (η : Pos d) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (s : ℝ) : HasDerivAt (Ret.orbState W V h z r η)
      (I • (-hamh h m fun x => W x + h * V x) (Ret.orbState W V h z r η s) +
        Ret.orbPhase W V h z s • pk h (flow W s z)
          (Ret.packetDefect m W V h (flow W s z) (Ret.orbGau W z r η s))) s := by
  refine (Ret.hasDerivAt_orbState hW hBV.smooth.continuous hz hr η hh s).congr_deriv ?_
  have hU : CbB 1 (fun n => |Bn n| + (Bn n + Bn n)) fun x => W x + h * V x :=
    (hBW.add_mul zero_le_one hBV hh.le hh1).mono fun n => by linarith [abs_nonneg (Bn n)]
  have hm2 : CbB 1 (fun n => |Bn n| + (Bn n + Bn n)) m := hm.mono fun n => by
    linarith [le_abs_self (Bn n), hm.nonneg zero_le_one n]
  obtain ⟨o1, o2, -, -⟩ := Ret.pk_ops hm2 hU hh (flow W s z) (Ret.orbGau W z r η s)
  have e (u : L2 d) : (-hamh h m fun x => W x + h * V x) u =
      -(((h⁻¹ : ℝ) : ℂ) • (opP h m u - opX (fun x => W x + h * V x) u)) := rfl
  rw [e, Ret.orbState, map_smul, map_smul, ← smul_sub, o1, o2, ← Ret.pk_sub hh, Ret.packetDefect,
    Ret.pk_add hh, Ret.pk_smul hh]
  exact Ret.defect_algebra _ _ _ _

/-- **APPROX with uniform constants.**  One constant for all potentials of a class with `W ≤ B+1`,
all points of their energy surfaces and all roots. -/
theorem exists_approx_shell {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} (hm : CbB 1 Bn C.m) (M : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ W V : Pos d → ℝ, CbB 1 Bn W → CbB 1 Bn V → IsPotential W →
      (∀ x, W x ≤ B + 1) → ∀ z ∈ shell W, ∀ r : ℝ → ℂ, IsRootAlong (fun t => linFlow W t z) r →
      ∀ h, 0 < h → h ≤ 1 → ∀ s, |s| ≤ M →
        ‖Ug h C.m (fun x => W x + h * V x) (-s) (pk h z (gau0 0)) - Ret.orbState W V h z r 0 s‖ ≤
          A * √h := by
  obtain ⟨β, hβ⟩ := exists_orbGau_uniform d (Bn 2) M
  obtain ⟨A, hA, hd⟩ := exists_packetDefect_le C hm β
  refine ⟨|M| * A, by positivity, fun W V hBW hBV hW hup z hz r hr h hh hh1 s hs => ?_⟩
  have h1 := Ret.duhamel_error_neg (Op.isSelfAdjoint_hamh h C.m fun x => W x + h * V x)
    (hasDerivAt_orbState_defect hm hBW hBV hW hz hr 0 hh hh1) (s := s) (M := A * √h)
      (fun σ hσ => ?_)
  · rw [Ret.orbState_zero hW z hr] at h1
    calc _ ≤ |s| * (A * √h) := h1
      _ ≤ |M| * (A * √h) := by
          have := hs.trans (le_abs_self M)
          gcongr
      _ = _ := by ring
  · have h2 : ‖Ret.orbPhase W V h z σ‖ = 1 := by
      rw [Ret.orbPhase, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_smul, h2, one_mul, pk, Op.norm_pkt (c := cen h _) (Real.sqrt_pos.2 hh)]
    exact hd W V hBW hBV hup h hh hh1 _ ((Dyn.flow_mem_shell hW σ z).2 hz) _
      (hβ W hW (norm_fderiv_gradient_le hBW) z r hr σ (hσ.trans hs))

/-! ## 4. A constant added to the potential -/

/-- The gradient does not see constants. -/
theorem gradient_sub_const (W : Pos d → ℝ) (c : ℝ) : gradient (fun x => W x - c) = gradient W := by
  funext x; rw [gradient, gradient, fderiv_sub_const]

/-- The flow does not see constants. -/
theorem flow_sub_const {c : ℝ} (hW : IsPotential W) (hW' : IsPotential fun x => W x - c) :
    flow (fun x => W x - c) = flow W := by
  funext t z
  have h1 := Dyn.IsPotential.flow_spec hW z
  have h2 := Dyn.IsPotential.flow_spec hW' z
  have h3 : IsTrajectory W fun t => flow (fun x => W x - c) t z := fun s => by
    have h3 := h2.1 s
    rwa [gradient_sub_const] at h3
  exact congrFun (Dyn.IsPotential.trajectory_unique hW h3 h1.1 (h2.2.trans h1.2.symm)) t

/-- `e^{itH/h}` for the potentials `U - c` and `U`. -/
theorem Ug_sub_const {Bn : ℕ → ℝ} {U : Pos d → ℝ} (hU : CbB 1 Bn U) (h : ℝ) (m : Pos d → ℝ)
    (c t : ℝ) (u : L2 d) : Ug h m (fun x => U x - c) t u =
      cexp (I * ((t * c / h : ℝ) : ℂ)) • Ug h m U t u := by
  have e : hamh h m (fun x => U x - c) = hamh h m U + ((c / h : ℝ) : ℂ) • 1 := by
    rw [hamh, hamh, ham, ham, Op.opX_sub_const hU, ← sub_add, smul_add, smul_smul]
    congr 2
    push_cast; ring
  rw [Ug, e, Op.prop_add_smul_one, smul_apply, Ug]
  congr 2
  push_cast; ring

end R7

/-! ## 5. The estimate near the energy surface -/

/-- T3.  `Ret.approx_packet` with a constant that is uniform for initial points near the energy
surface. -/
theorem approx_packet_uniform {v₀ B : ℝ} {W V : Pos d → ℝ} (C : Cut d B) (hW : Pots W V v₀ B)
    (M : ℝ) : ∃ A e₀, 0 < e₀ ∧ ∀ z : Phase d, |energyH W z| ≤ e₀ → ∀ r : ℝ → ℂ,
      IsRootAlong (fun t => linFlow W t z) r → ∀ h, 0 < h → h ≤ 1 → ∀ s, |s| ≤ M →
      ‖Ug h C.m (fun x => W x + h * V x) (-s) (pk h z (gau0 0)) -
        cexp (I * ((actG W s z / h + orbInt W V z s : ℝ) : ℂ)) • pk h (flow W s z)
          (gauS (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) 0)‖ ≤ A * √h := by
  obtain ⟨Bn, hm, hBW, hBV⟩ := Ret.exists_bounds C hW
  have hP := hW.isPotential
  -- a class for all potentials `W + ε`, `|ε| ≤ 1`
  set Bn' : ℕ → ℝ := fun n => Bn n + 1 with hBn'
  have hm' : CbB 1 Bn' C.m := hm.mono fun n => by simp [hBn']
  have hBV' : CbB 1 Bn' V := hBV.mono fun n => by simp [hBn']
  obtain ⟨A, hA, key⟩ := R7.exists_approx_shell C hm' M
  refine ⟨A, min 1 (v₀ / 2), lt_min one_pos (half_pos hW.v₀_pos), fun z hz r hr h hh hh1 s hs => ?_⟩
  set c := -energyH W z with hc
  have hc1 : |c| ≤ 1 := by rw [hc, abs_neg]; exact hz.trans (min_le_left _ _)
  have hc2 : |c| ≤ v₀ / 2 := by rw [hc, abs_neg]; exact hz.trans (min_le_right _ _)
  have hBW' : CbB 1 Bn' fun x => W x - c := by
    refine (hBW.sub_const zero_le_one c).mono fun n => ?_
    split_ifs
    · linarith
    · linarith
  have hup (x : Pos d) : W x - c ≤ B + 1 := by linarith [hW.upper x, (abs_le.1 hc1).1]
  have hP' : IsPotential fun x => W x - c := by
    refine ⟨hBW'.smooth, fun x => ?_, B + 1, hup⟩
    linarith [hW.lower x, (abs_le.1 hc2).2, hW.v₀_pos]
  have hz' : z ∈ shell fun x => W x - c := by
    change ‖z.2‖ ^ 2 = W z.1 - c
    rw [hc, energyH]; ring
  have eΦ := R7.flow_sub_const hP hP'
  have eL (t : ℝ) (y : Phase d) : linFlow (fun x => W x - c) t y = linFlow W t y := by
    rw [linFlow, linFlow, eΦ]
  have h1 := key _ V hBW' hBV' hP' hup z hz' r (by simpa only [eL] using hr) h hh hh1 s hs
  -- the phases
  have hU : CbB 1 (fun n => |Bn n| + (Bn n + Bn n)) fun x => W x + h * V x :=
    (hBW.add_mul zero_le_one hBV hh.le hh1).mono fun n => by linarith [abs_nonneg (Bn n)]
  have e1 : (fun x => W x - c + h * V x) = fun x => W x + h * V x - c := by funext x; ring
  have e2 : orbInt (fun x => W x - c) (fun x => 2 * (W x - c)) z s = act W s z := by
    rw [orbInt, act]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    rw [R7.norm_sq_flow hP σ z, eΦ, hc]
    ring
  have e3 : orbInt (fun x => W x - c) V z s = orbInt W V z s := by rw [orbInt, orbInt, eΦ]
  have e4 : cexp (I * ((act W s z / h + orbInt W V z s : ℝ) : ℂ)) =
      cexp (I * ((-s * c / h : ℝ) : ℂ)) *
        cexp (I * ((actG W s z / h + orbInt W V z s : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [actG, hc]
    push_cast; ring
  rw [e1, R7.Ug_sub_const hU, Ret.orbState, Ret.orbPhase, e2, e3, Ret.orbGau, eΦ, eL, e4, mul_smul,
    ← smul_sub, norm_smul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
  exact h1

end NextOrder.Fourth.Rods
