module

public import NextOrder.OneTheorem.Local.UnitScale
public import NextOrder.OneTheorem.Stub.B7
public import NextOrder.OneTheorem.Stub.B8

/-!
# The local Weyl law on the whole torus (Lemma 5.1 to 5.3)

`n10`: for every mixed ground state of `-h²Δ - W - hV` on the torus of Lemma 1 the density error
`r` satisfies `|r - hn₀V| ≤ A' fk`, `|∇r| ≤ A' f/l`, `|h²Δr| ≤ A' fWk`, and the kinetic energy
density is at most `A' fW`.  The constant `A'` does not depend on the test space.

The operator is dilated at each point `x₀` (`exists_unit`), and `unit_weyl` is applied at the centre
of the unit ball.  The term `hV` changes the bounds `B n` of the frame for `n ≠ 1` only, and the
remainder of `L₀(W+hV)^{d/2} = f + hn₀V + o(h)` lives in `B_R`, where it is absorbed (`absorb`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper.B6

variable {d : ℕ}

/-! ## 1. Densities under dilations -/

section Dilation

variable {ℓ h : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}

theorem contDiff_rhoT (hE : Eig ℓ h u e φ) (hθ : Occ e θ) : ContDiff ℝ ∞ (rhoT φ θ) := by
  obtain ⟨N, hN⟩ := hE.exists_bound
  have h1 : rhoT φ θ = fun x => ∑ i ∈ Finset.range N, θ i * ‖φ i x‖ ^ 2 := by
    funext x; rw [rhoT, tsum_occ hN hθ]
  rw [h1]
  exact ContDiff.sum fun i _ => contDiff_const.mul ((hE.smooth i).norm_sq ℝ)

theorem sq_rpow_half {l : ℝ} (hl : 0 < l) (d : ℕ) : (l ^ (d / 2 : ℝ)) ^ 2 = l ^ d := by
  rw [← Real.rpow_natCast (l ^ (d / 2 : ℝ)) 2, ← Real.rpow_mul hl.le, ← Real.rpow_natCast l d]
  congr 1
  push_cast
  ring

theorem rhoT_dil (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ) (x₀ : Pos d) {l : ℝ} (hl : 0 < l) :
    rhoT (fun i y => ((l ^ (d / 2 : ℝ) : ℝ) : ℂ) * φ i (x₀ + l • y)) θ =
      fun y => l ^ d * rhoT φ θ (x₀ + l • y) := by
  funext y
  rw [rhoT, rhoT, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq_rpow_half hl]
  ring

theorem hasFDerivAt_dil {G : Pos d → ℝ} (hG : Differentiable ℝ G) (x₀ : Pos d) (c l : ℝ)
    (y : Pos d) : HasFDerivAt (fun y => c * G (x₀ + l • y)) ((c * l) • fderiv ℝ G (x₀ + l • y))
      y := by
  have h1 : HasFDerivAt (fun y : Pos d => x₀ + l • y) (l • ContinuousLinearMap.id ℝ (Pos d)) y :=
    ((hasFDerivAt_id y).const_smul l).const_add x₀
  have h2 := ((hG (x₀ + l • y)).hasFDerivAt.comp y h1).const_mul c
  have h3 : (c * l) • fderiv ℝ G (x₀ + l • y) =
      c • (fderiv ℝ G (x₀ + l • y)).comp (l • ContinuousLinearMap.id ℝ (Pos d)) := by
    ext v
    simp [mul_assoc]
  rw [h3]
  exact h2

theorem pd_dil {G : Pos d → ℝ} (hG : Differentiable ℝ G) (x₀ : Pos d) (c l : ℝ) (i : Fin d) :
    pd i (fun y => c * G (x₀ + l • y)) = fun y => c * l * pd i G (x₀ + l • y) := by
  funext y
  rw [pd, (hasFDerivAt_dil hG x₀ c l y).fderiv]
  simp [pd]

theorem contDiff_pd {G : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) (i : Fin d) :
    ContDiff ℝ ∞ (pd i G) :=
  (hG.fderiv_right (by simp)).clm_apply contDiff_const

theorem lapl_dil {G : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) (x₀ : Pos d) (c l : ℝ) (y : Pos d) :
    lapl (fun y => c * G (x₀ + l • y)) y = c * l ^ 2 * lapl G (x₀ + l • y) := by
  rw [lapl, lapl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_dil (hG.differentiable (by simp)),
    pd_dil ((contDiff_pd hG i).differentiable (by simp))]
  ring

theorem fderiv_dil_orb {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (x₀ : Pos d) {l : ℝ} (hl : 0 < l)
    (v : Pos d) : ‖fderiv ℝ (fun y => ((l ^ (d / 2 : ℝ) : ℝ) : ℂ) * φ (x₀ + l • y)) 0 v‖ ^ 2 =
      l ^ (d + 2) * ‖fderiv ℝ φ x₀ v‖ ^ 2 := by
  have h1 : HasFDerivAt (fun y : Pos d => x₀ + l • y) (l • ContinuousLinearMap.id ℝ (Pos d)) 0 :=
    ((hasFDerivAt_id 0).const_smul l).const_add x₀
  have h0 : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + l • (0 : Pos d)) := by
    rw [smul_zero, add_zero]
    exact (hφ.differentiable (by simp) x₀).hasFDerivAt
  have h2 := (h0.comp (0 : Pos d) h1).const_mul ((l ^ (d / 2 : ℝ) : ℝ) : ℂ)
  have h3 : fderiv ℝ (fun y => ((l ^ (d / 2 : ℝ) : ℝ) : ℂ) * φ (x₀ + l • y)) 0 v =
      ((l ^ (d / 2 : ℝ) : ℝ) : ℂ) * ((l : ℂ) * fderiv ℝ φ x₀ v) := by
    have h4 := congrArg (fun L : Pos d →L[ℝ] ℂ => L v) h2.fderiv
    refine Eq.trans h4 ?_
    simp
  rw [h3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, sq_rpow_half hl]
  ring

theorem kin_dil (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (θ : ℕ → ℝ) (x₀ : Pos d) {l : ℝ} (hl : 0 < l) :
    ∑' i, θ i * ∑ a, ‖fderiv ℝ (fun y => ((l ^ (d / 2 : ℝ) : ℝ) : ℂ) * φ i (x₀ + l • y)) 0
      (eb a)‖ ^ 2 = l ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ i) x₀ (eb a)‖ ^ 2 := by
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp_rw [fderiv_dil_orb (hφ i) x₀ hl]
  rw [← Finset.mul_sum]
  ring

end Dilation

/-! ## 2. Derivatives of the density error -/

theorem fderiv_rT {h : ℝ} {f : Pos d → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (hg : ContDiff ℝ ∞ (rhoT φ θ)) (hf : ContDiff ℝ ∞ f) (x : Pos d) :
    fderiv ℝ (rT h f φ θ) x = h ^ d • fderiv ℝ (rhoT φ θ) x - fderiv ℝ f x := by
  have h1 := ((hg.differentiable (by simp) x).hasFDerivAt.const_mul (h ^ d)).sub
    (hf.differentiable (by simp) x).hasFDerivAt
  exact h1.fderiv

theorem lapl_rT {h : ℝ} {f : Pos d → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (hg : ContDiff ℝ ∞ (rhoT φ θ)) (hf : ContDiff ℝ ∞ f) (x : Pos d) :
    lapl (rT h f φ θ) x = h ^ d * lapl (rhoT φ θ) x - lapl f x := by
  have key : ∀ {G g : Pos d → ℝ} (_ : ContDiff ℝ ∞ G) (_ : ContDiff ℝ ∞ g) (i : Fin d),
      pd i (fun x => h ^ d * G x - g x) = fun x => h ^ d * pd i G x - pd i g x := by
    intro G g hG hg i
    funext x
    have h1 := ((hG.differentiable (by simp) x).hasFDerivAt.const_mul (h ^ d)).sub
      (hg.differentiable (by simp) x).hasFDerivAt
    have h2 := congrArg (fun L : Pos d →L[ℝ] ℝ => L (eb i)) h1.fderiv
    refine Eq.trans h2 ?_
    simp [pd]
  have h3 : rT h f φ θ = fun x => h ^ d * rhoT φ θ x - f x := rfl
  rw [h3, lapl, lapl, lapl, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key hg hf, key (contDiff_pd hg i) (contDiff_pd hf i)]

theorem abs_lapl_le {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (x : Pos d) :
    |lapl f x| ≤ d * ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [lapl, ← h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |pd i (pd i f) x| ≤ ∑ _i : Fin d, ‖fderiv ℝ (fderiv ℝ f) x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Op.pd_pd (hf.of_le (by simp))]
        have h2 := (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ (eb i) (eb i)
        simpa using h2
    _ = _ := by simp

/-! ## 3. The local Planck constant -/

theorem L0_pos' (d : ℕ) : 0 < L0 d := Sphere.L0_pos d

theorem rpow_two_div {F : ℝ} (hd : 1 ≤ d) (hF : 0 < F) :
    ((F / L0 d) ^ (2 / d : ℝ)) ^ (d / 2 : ℝ) = F / L0 d := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul (div_pos hF (L0_pos' d)).le, div_mul_div_cancel₀ hd0]
  simp

theorem sqrt_pow {F : ℝ} (hd : 1 ≤ d) (hF : 0 < F) :
    √((F / L0 d) ^ (2 / d : ℝ)) ^ d = F / L0 d := by
  have h0 : 0 < F / L0 d := div_pos hF (L0_pos' d)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  conv_rhs => rw [← rpow_two_div hd hF]
  congr 1
  ring

/-- `k = (L₀^{1/d}/c₀) h M^{-1/d-δ}`. -/
theorem planck_eq (hd : 1 ≤ d) {f j : Pos d → ℝ} {x : Pos d} (hf : 0 < f x) (hj : 0 < j x)
    {c₀ δ h : ℝ} (hc : 0 < c₀) :
    h / (√((f x / L0 d) ^ (2 / d : ℝ)) * len c₀ δ f j x) =
      L0 d ^ (1 / d : ℝ) / c₀ * (h * Mt f j x ^ (-(1 / d) - δ : ℝ)) := by
  have hL := L0_pos' d
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hM : 0 < Mt f j x := mul_pos (pow_pos hj d) hf
  have h1 : √((f x / L0 d) ^ (2 / d : ℝ)) = f x ^ (1 / d : ℝ) / L0 d ^ (1 / d : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.div_rpow hf.le hL.le]
    congr 1
    ring
  have h2 : Mt f j x ^ (1 / d : ℝ) = j x * f x ^ (1 / d : ℝ) := by
    rw [Mt, Real.mul_rpow (by positivity) hf.le, ← Real.rpow_natCast, ← Real.rpow_mul hj.le,
      mul_one_div_cancel hd0, Real.rpow_one]
  have h3 : Mt f j x ^ (-(1 / d) - δ : ℝ) = (j x * f x ^ (1 / d : ℝ) * Mt f j x ^ δ)⁻¹ := by
    rw [← h2, ← Real.rpow_add hM, ← Real.rpow_neg hM.le]
    congr 1
    ring
  have h4 : 0 < f x ^ (1 / d : ℝ) := by positivity
  have h5 : 0 < Mt f j x ^ δ := by positivity
  rw [h1, h3, len]
  field_simp

/-- `f M^{-1/d-δ} = M^{1-1/d-δ} j^{-d}`. -/
theorem f_mul_rpow {f j : Pos d → ℝ} {x : Pos d} (hf : 0 < f x) (hj : 0 < j x) (δ : ℝ) :
    f x * Mt f j x ^ (-(1 / d) - δ : ℝ) = Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹ := by
  have hM : 0 < Mt f j x := mul_pos (pow_pos hj d) hf
  have h1 : (1 - 1 / d - δ : ℝ) = 1 + (-(1 / d) - δ) := by ring
  rw [h1, Real.rpow_add hM, Real.rpow_one]
  have h2 : Mt f j x * (j x ^ d)⁻¹ = f x := by rw [Mt]; field_simp
  rw [mul_right_comm, h2]

/-! ## 4. The term `h n₀ V` -/

/-- `L₀(W+hV)^{d/2} = f + hn₀V` up to the error that is allowed in Lemma 5.1.  The remainder lives
in `B_R`; it is `O(h²)` with a constant that depends on the test space, and
`h M^{1-1/d-δ} j^{-d} ≥ c_R h` there. -/
theorem absorb (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (ε r₀ δ : ℝ) (A : ℕ → ℝ) {R : ℝ}
    {m : ℕ} {ψ : Fin m → Pos d → ℝ} (hψ : Test R ψ) (A₁ : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
      Mix h ℓ f ψ A₁ c V' e φ θ → ∀ x ∈ centredCell d ℓ,
        |L0 d * pot d f h V' x ^ (d / 2 : ℝ) - f x - h * nz d f x * V' x| ≤
          h * Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨D₁, _, hD₁, hpert⟩ := exists_pert hd hρ ε r₀ δ A hψ A₁
  set r : ℝ := max R 1 with hr
  have hne : (Metric.closedBall (0 : Pos d) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by linarith [le_max_right R 1])⟩
  have hpc : Continuous (potential ρ) := by
    unfold potential
    exact (hρ.smooth.continuous.div_const _).rpow_const fun x =>
      .inl (div_pos (hρ.pos x) (L0_pos' d)).ne'
  have hpp : ∀ x, 0 < potential ρ x := fun x =>
    Real.rpow_pos_of_pos (div_pos (hρ.pos x) (L0_pos' d)) _
  obtain ⟨x₁, -, hx₁⟩ := (isCompact_closedBall (0 : Pos d) r).exists_isMinOn hne hpc.continuousOn
  obtain ⟨x₂, -, hx₂⟩ := (isCompact_closedBall (0 : Pos d) r).exists_isMaxOn hne hpc.continuousOn
  have hMp : ∀ x, 0 < Mr ρ x := fun x => mul_pos (pow_pos (jb_pos x) d) (hρ.pos x)
  have hjc : Continuous (jb : Pos d → ℝ) := by unfold jb; fun_prop
  have hΦc : Continuous fun x => Mr ρ x ^ (1 - 1 / d - δ : ℝ) * (jb x ^ d)⁻¹ :=
    ((cont_Mr hρ.smooth.continuous).rpow_const fun x => .inl (hMp x).ne').mul
      ((hjc.pow d).inv₀ fun x => (pow_pos (jb_pos x) d).ne')
  obtain ⟨x₃, -, hx₃⟩ := (isCompact_closedBall (0 : Pos d) r).exists_isMinOn hne hΦc.continuousOn
  set μ : ℝ := Mr ρ x₃ ^ (1 - 1 / d - δ : ℝ) * (jb x₃ ^ d)⁻¹ with hμ
  have hμ0 : 0 < μ := mul_pos (Real.rpow_pos_of_pos (hMp x₃) _)
    (inv_pos.2 (pow_pos (jb_pos x₃) d))
  have ha0 := hpp x₁
  obtain ⟨C, hC, hT⟩ := B7.exists_density_taylor (d := d) hd1 (half_pos ha0) (potential ρ x₂ + 1)
  filter_upwards [hpert, ev_mul_le D₁ (half_pos ha0), ev_mul_le D₁ one_pos,
    ev_mul_le (C * D₁ ^ 2) hμ0, ball_in_Omega hd1 hρ R, self_mem_nhdsWithin]
    with h h1 e1 e2 e3 h2 (hh : 0 < h) ℓ f j F T c V' e φ θ hM x hx
  obtain ⟨g1, -⟩ := h1 ℓ f j F T c V' e φ θ hM
  have hf := (T.pos x).1
  have hj := (T.pos x).2
  have hM0 : 0 < Mt f j x := mul_pos (pow_pos hj d) hf
  by_cases h0 : V' x = 0
  · have h3 : L0 d * pot d f h V' x ^ (d / 2 : ℝ) = f x := by
      rw [pot, h0, mul_zero, add_zero, rpow_two_div hd1 hf, mul_div_cancel₀ _ (L0_pos' d).ne']
    rw [h3, h0, mul_zero, sub_self, sub_zero, abs_zero]
    positivity
  · have hxR : x ∈ BR d R := by
      rw [hM.eq x hx] at h0
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      exact (hψ.2 i) (subset_tsupport _ (right_ne_zero_of_mul hi))
    have hxr : x ∈ Metric.closedBall (0 : Pos d) r :=
      Metric.closedBall_subset_closedBall (le_max_left _ _) (Metric.ball_subset_closedBall hxR)
    obtain ⟨h4, h5⟩ := T.eq x (h2 x hxR)
    have h6 : Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹ =
        Mr ρ x ^ (1 - 1 / d - δ : ℝ) * (jb x ^ d)⁻¹ := by rw [Mt, Mr, h4, h5]
    have h7 : μ ≤ Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹ := by rw [h6]; exact hx₃ hxr
    have h8 : (f x / L0 d) ^ (2 / d : ℝ) = potential ρ x := by rw [h4]; rfl
    have h9 : potential ρ x₁ ≤ potential ρ x := hx₁ hxr
    have h10 : potential ρ x ≤ potential ρ x₂ := hx₂ hxr
    have h11 : |h * V' x| ≤ h * D₁ := by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (g1 x) hh.le
    obtain ⟨h12, h13⟩ := abs_le.1 h11
    have h14 := hT f x (h * V' x) hf (by rw [h8]; constructor <;> linarith)
      (by rw [h8]; constructor <;> linarith)
    have h15 : (h * V' x) ^ 2 ≤ (h * D₁) ^ 2 := sq_le_sq' h12 h13
    calc _ = |L0 d * ((f x / L0 d) ^ (2 / d : ℝ) + h * V' x) ^ (d / 2 : ℝ) - f x -
          nz d f x * (h * V' x)| := by rw [pot]; congr 1; ring
      _ ≤ C * (h * V' x) ^ 2 := h14
      _ ≤ C * (h * D₁) ^ 2 := by gcongr
      _ = h * (h * (C * D₁ ^ 2)) := by ring
      _ ≤ h * μ := by gcongr
      _ ≤ h * (Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹) := by gcongr
      _ = _ := by ring

/-! ## 5. The estimates at one point -/

/-- **From local units back to `x`**: the four estimates of Lemma 5 at a point `x₀`, from the
estimates of `unit_weyl` at the centre of the unit ball.  `κ = L₀^{1/d}/c₀`. -/
theorem weyl_back (hd : 1 ≤ d) {ρ : Pos d → ℝ} {ε r₀ δ h ℓ c₀ C l W₀ k : ℝ} {A : ℕ → ℝ}
    {f j V' : Pos d → ℝ} (T : TorusD ρ ε r₀ δ A h ℓ f j) (hh : 0 < h) (hc₀ : 0 < c₀)
    {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hg : ContDiff ℝ ∞ (rhoT φ θ))
    {x₀ : Pos d} (hl : l = len c₀ δ f j x₀) (hW₀ : W₀ = (f x₀ / L0 d) ^ (2 / d : ℝ))
    (hk : k = h / (√W₀ * l)) (hk1 : k ≤ 1) (hu : 0 ≤ pot d f h V' x₀ / W₀)
    (hab : |L0 d * pot d f h V' x₀ ^ (d / 2 : ℝ) - f x₀ - h * nz d f x₀ * V' x₀| ≤
      h * Mt f j x₀ ^ (1 - 1 / d - δ : ℝ) * (j x₀ ^ d)⁻¹)
    {φ' : ℕ → Pos d → ℂ}
    (hφ' : φ' = fun i y => ((l ^ (d / 2 : ℝ) : ℝ) : ℂ) * φ i (x₀ + l • y))
    (w1 : |k ^ d * rhoT φ' θ 0 - L0 d * (pot d f h V' x₀ / W₀) ^ (d / 2 : ℝ)| ≤ C * k)
    (w2 : k ^ d * ‖fderiv ℝ (rhoT φ' θ) 0‖ ≤ C)
    (w3 : k ^ (d + 2) * |lapl (rhoT φ' θ) 0| ≤ C * k)
    (w4 : k ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ' i) 0 (eb a)‖ ^ 2 ≤ C) :
    |rT h f φ θ x₀ - h * nz d f x₀ * V' x₀| ≤ (C / L0 d * (L0 d ^ (1 / d : ℝ) / c₀) + 1) *
        (h * Mt f j x₀ ^ (1 - 1 / d - δ : ℝ) * (j x₀ ^ d)⁻¹) ∧
      ‖fderiv ℝ (rT h f φ θ) x₀‖ ≤
        (C / L0 d / c₀ + |A 1|) * f x₀ * (j x₀ * Mt f j x₀ ^ δ)⁻¹ ∧
      |h ^ 2 * lapl (rT h f φ θ) x₀| ≤
        (C / L0 d + d * |A 2| * c₀ ^ 2) * (L0 d ^ (1 / d : ℝ) / c₀) * f x₀ *
          (f x₀ / L0 d) ^ (2 / d : ℝ) * (h * Mt f j x₀ ^ (-(1 / d) - δ : ℝ)) ∧
      h ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ i) x₀ (eb a)‖ ^ 2 ≤
        C / L0 d * f x₀ * (f x₀ / L0 d) ^ (2 / d : ℝ) := by
  have hL := L0_pos' d
  have hf := (T.pos x₀).1
  have hj := (T.pos x₀).2
  have hM0 : 0 < Mt f j x₀ := mul_pos (pow_pos hj d) hf
  have hWp : 0 < W₀ := by rw [hW₀]; positivity
  have hl0 : 0 < l := by rw [hl, len]; positivity
  set s₀ := √W₀ with hs₀
  have hs : 0 < s₀ := Real.sqrt_pos.2 hWp
  have hs2 : s₀ ^ 2 = W₀ := Real.sq_sqrt hWp.le
  have hsd : s₀ ^ d = f x₀ / L0 d := by rw [hs₀, hW₀]; exact sqrt_pow hd hf
  have hWd : W₀ ^ (d / 2 : ℝ) = f x₀ / L0 d := by rw [hW₀]; exact rpow_two_div hd hf
  have hk0 : 0 < k := by rw [hk]; positivity
  have hhk : h = k * s₀ * l := by rw [hk]; field_simp
  have hkM : k = L0 d ^ (1 / d : ℝ) / c₀ * (h * Mt f j x₀ ^ (-(1 / d) - δ : ℝ)) := by
    rw [← planck_eq hd hf hj hc₀, hk, hs₀, hW₀, hl]
  -- the functions in local units
  have r0 : rhoT φ' θ = fun y => l ^ d * rhoT φ θ (x₀ + l • y) := by
    rw [hφ']; exact rhoT_dil φ θ x₀ hl0
  have r1 : rhoT φ' θ 0 = l ^ d * rhoT φ θ x₀ := by rw [r0]; simp
  have r2 : fderiv ℝ (rhoT φ' θ) 0 = (l ^ d * l) • fderiv ℝ (rhoT φ θ) x₀ := by
    rw [r0, (hasFDerivAt_dil (hg.differentiable (by simp)) x₀ (l ^ d) l 0).fderiv]; simp
  have r3 : lapl (rhoT φ' θ) 0 = l ^ d * l ^ 2 * lapl (rhoT φ θ) x₀ := by
    rw [r0, lapl_dil hg]; simp
  have r4 : ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ' i) 0 (eb a)‖ ^ 2 =
      l ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ i) x₀ (eb a)‖ ^ 2 := by
    rw [hφ']; exact kin_dil hφ θ x₀ hl0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : rT h f φ θ x₀ - h * nz d f x₀ * V' x₀ =
        s₀ ^ d * (k ^ d * rhoT φ' θ 0 - L0 d * (pot d f h V' x₀ / W₀) ^ (d / 2 : ℝ)) +
          (L0 d * pot d f h V' x₀ ^ (d / 2 : ℝ) - f x₀ - h * nz d f x₀ * V' x₀) := by
      have h2 : pot d f h V' x₀ ^ (d / 2 : ℝ) =
          s₀ ^ d * (pot d f h V' x₀ / W₀) ^ (d / 2 : ℝ) := by
        rw [hsd, ← hWd, ← Real.mul_rpow hWp.le hu, mul_div_cancel₀ _ hWp.ne']
      have h3 : rT h f φ θ x₀ = h ^ d * rhoT φ θ x₀ - f x₀ := rfl
      rw [h3, r1, h2, hhk, mul_pow, mul_pow]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add ?_ hab
    rw [abs_mul, abs_of_pos (by positivity : 0 < s₀ ^ d)]
    calc s₀ ^ d * _ ≤ s₀ ^ d * (C * k) := by gcongr
      _ = C / L0 d * (L0 d ^ (1 / d : ℝ) / c₀) *
          (h * (f x₀ * Mt f j x₀ ^ (-(1 / d) - δ : ℝ))) := by
          rw [hsd]
          conv_lhs => rw [hkM]
          ring
      _ = _ := by rw [f_mul_rpow hf hj]; ring
  · rw [fderiv_rT hg T.f_smooth]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, add_mul]
    refine add_le_add ?_ ?_
    · rw [r2, norm_smul, Real.norm_of_nonneg (by positivity)] at w2
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : h ^ d * ‖fderiv ℝ (rhoT φ θ) x₀‖ =
          s₀ ^ d * (k ^ d * (l ^ d * l * ‖fderiv ℝ (rhoT φ θ) x₀‖)) * l⁻¹ := by
        rw [hhk, mul_pow, mul_pow]; field_simp
      have h2 : l = c₀ * (j x₀ * Mt f j x₀ ^ δ) := by rw [hl, len]; ring
      rw [h1]
      calc _ ≤ s₀ ^ d * C * l⁻¹ := by gcongr
        _ = _ := by rw [hsd, h2, mul_inv]; ring
    · have h1 := T.deriv 1 x₀
      rw [norm_iteratedFDeriv_one, pow_one] at h1
      refine h1.trans ?_
      calc _ ≤ |A 1| * (j x₀ * Mt f j x₀ ^ δ)⁻¹ * f x₀ := by gcongr; exact le_abs_self _
        _ = _ := by ring
  · rw [lapl_rT hg T.f_smooth, ← hW₀]
    have h1 : h ^ 2 * (h ^ d * lapl (rhoT φ θ) x₀ - lapl f x₀) =
        s₀ ^ d * W₀ * (k ^ (d + 2) * lapl (rhoT φ' θ) 0) - h ^ 2 * lapl f x₀ := by
      rw [r3, ← hs2, hhk]; ring
    have h2 : h ^ 2 * (d * (|A 2| * (j x₀ * Mt f j x₀ ^ δ)⁻¹ ^ 2 * f x₀)) =
        d * |A 2| * c₀ ^ 2 * f x₀ * W₀ * (k * k) := by
      have h3 : l = c₀ * (j x₀ * Mt f j x₀ ^ δ) := by rw [hl, len]; ring
      have h4 : (j x₀ * Mt f j x₀ ^ δ)⁻¹ = c₀ * l⁻¹ := by rw [h3]; field_simp
      rw [h4, ← hs2, hhk]
      field_simp
    have h5 : |h ^ 2 * lapl f x₀| ≤ d * |A 2| * c₀ ^ 2 * f x₀ * W₀ * (1 * k) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < h ^ 2)]
      calc _ ≤ h ^ 2 * (d * (|A 2| * (j x₀ * Mt f j x₀ ^ δ)⁻¹ ^ 2 * f x₀)) := by
            gcongr
            refine (abs_lapl_le T.f_smooth x₀).trans ?_
            gcongr
            refine (T.deriv 2 x₀).trans ?_
            gcongr
            exact le_abs_self _
        _ = _ := h2
        _ ≤ _ := by gcongr
    have h6 : |s₀ ^ d * W₀ * (k ^ (d + 2) * lapl (rhoT φ' θ) 0)| ≤ s₀ ^ d * W₀ * (C * k) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s₀ ^ d * W₀), abs_mul,
        abs_of_pos (by positivity : 0 < k ^ (d + 2))]
      gcongr
    rw [h1]
    refine (abs_sub _ _).trans ((add_le_add h6 h5).trans (le_of_eq ?_))
    rw [hsd]
    conv_lhs => rw [hkM]
    ring
  · rw [r4] at w4
    rw [← hW₀]
    calc _ = s₀ ^ d * W₀ * (k ^ (d + 2) *
          (l ^ (d + 2) * ∑' i, θ i * ∑ a, ‖fderiv ℝ (φ i) x₀ (eb a)‖ ^ 2)) := by
          rw [← hs2, hhk, mul_pow, mul_pow]; ring
      _ ≤ s₀ ^ d * W₀ * C := by gcongr
      _ = _ := by rw [hsd]; ring

end NextOrder.OneTheorem.Upper.B6

namespace NextOrder.OneTheorem.Upper

/-! ## 6. Lemma 5.1 to 5.3 -/

/-- **N10 (Lemma 5.1 to 5.3).** The local Weyl law at every point of the torus, for mixed ground
states of `-h²Δ - W - hV`. -/
theorem n10 : N10 := by
  intro d hd ρ hρ ε r₀ hε hr
  have hd1 : 1 ≤ d := by omega
  have hL := B6.L0_pos' d
  obtain ⟨δ₀, hδ₀, H⟩ := B6.exists_unit hd hρ ε r₀
  refine ⟨δ₀, hδ₀, fun δ hδ hle A => ?_⟩
  obtain ⟨c₀, G, q, hc₀, H⟩ := H δ hδ hle A
  -- the frame
  obtain ⟨C₀, K, χ, B₀, hK, -, hG, -, hfr⟩ :=
    exists_lframe d 3 G (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  obtain ⟨t₀, κ, -, hfr⟩ := hfr 1 one_pos
  obtain ⟨C, hC, hW⟩ := unit_weyl hd1 K (1 / 8) t₀ C₀.m χ κ
  set κ₀ : ℝ := L0 d ^ (1 / d : ℝ) / c₀ with hκ₀
  have hκ : 0 ≤ κ₀ := by positivity
  set a1 : ℝ := C / L0 d * κ₀ + 1 with ha1
  set a2 : ℝ := C / L0 d / c₀ + |A 1| with ha2
  set a3 : ℝ := (C / L0 d + d * |A 2| * c₀ ^ 2) * κ₀ with ha3
  set a4 : ℝ := C / L0 d with ha4
  have p1 : 0 ≤ a1 := by positivity
  have p2 : 0 ≤ a2 := by positivity
  have p3 : 0 ≤ a3 := by positivity
  have p4 : 0 ≤ a4 := by positivity
  refine ⟨a1 + a2 + a3 + a4, fun R m ψ A₁ hψ => ?_⟩
  -- the test space changes the bounds of the frame, but not `B 1`
  obtain ⟨B', hB', hB1, H⟩ := H B₀ K hG (by linarith) R m ψ A₁ hψ
  obtain ⟨k₀, hk₀, hW⟩ := hW B' (hfr B' hB' hB1) q
  have hlim : Tendsto (fun h : ℝ => h ^ (1 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 5) (.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [H, B6.absorb hd hρ ε r₀ δ A hψ A₁, hlim.eventually (gt_mem_nhds hk₀),
    hlim.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin]
    with h h1 h2 h3 h4 (hh : 0 < h) ℓ f j F T c V' e φ θ hM x hx
  have hf := (T.pos x).1
  have hj := (T.pos x).2
  have hMt : 0 < Mt f j x := mul_pos (pow_pos hj d) hf
  have hW0 : 0 < (f x / L0 d) ^ (2 / d : ℝ) := by positivity
  have hl0 : 0 < len c₀ δ f j x := by rw [len]; positivity
  obtain ⟨b1, hloc⟩ := h1 ℓ f j F T c V' e φ θ hM x hx _ _ _ rfl rfl rfl
  have hocc : Occ (fun i => e i / (f x / L0 d) ^ (2 / d : ℝ)) θ :=
    ⟨hM.occ.1, fun i hi => hM.occ.2.1 i (by
      by_contra h5
      exact absurd (div_nonneg (not_lt.1 h5) hW0.le) (not_le.2 hi)), fun i hi =>
      hM.occ.2.2 i (by
        by_contra h5
        exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h5) hW0.le) (not_le.2 hi))⟩
  obtain ⟨w1, w2, w3, w4⟩ := hW _ _ _ _ _ _ _ θ
    (div_pos hh (mul_pos (Real.sqrt_pos.2 hW0) hl0)) (b1.trans h3.le) hloc hocc
  simp only [smul_zero, add_zero] at w1
  have hu : 0 ≤ pot d f h V' x / (f x / L0 d) ^ (2 / d : ℝ) := by
    have h5 := hloc.eq 0 (by simp)
    have h6 := hloc.low 0
    rw [← h5] at h6
    simp only [smul_zero, add_zero] at h6
    linarith
  obtain ⟨g1, g2, g3, g4⟩ := B6.weyl_back hd1 T.toTorusD hh hc₀ hM.eig.smooth
    (B6.contDiff_rhoT hM.eig hM.occ) rfl rfl rfl (b1.trans h4.le) hu
    (h2 ℓ f j F T c V' e φ θ hM x hx) rfl w1 w2 w3 w4
  refine ⟨g1.trans ?_, g2.trans ?_, g3.trans ?_, g4.trans ?_⟩
  · have : a1 ≤ a1 + a2 + a3 + a4 := by linarith
    gcongr
  · have : a2 ≤ a1 + a2 + a3 + a4 := by linarith
    gcongr
  · have : a3 ≤ a1 + a2 + a3 + a4 := by linarith
    gcongr
  · have : a4 ≤ a1 + a2 + a3 + a4 := by linarith
    gcongr

end NextOrder.OneTheorem.Upper
