module

public import NextOrder.OneTheorem.Map.RayMap
public import NextOrder.OneTheorem.Map.ClassM

/-!
# The derivative of the radial map (package E3, second part)

The estimate (5.6) of `notes/onetheorem/PROOF.md` and its two cases, for the map `x ↦ θ(x)x`,
`θ = thF ρ h ℓ`: outside `Ω = {M_ρ ≥ M₀}`

  `|x||∇θ(x)| ≤ C M_ρ(x)^{-3δ} θ(x)`.

* `zetC_deriv`: the cut-off function of the cell satisfies `|z||Dζ(z)v| ≤ C|v|(-z·∇ζ(z))`;
* `rho_dtail_le`, `rho_tail_ge`: the mass of `|·||∇ρ|` beyond `x` is at most `C M_ρ^{1-δ}`, the one
  of `ρ` is at least `c M_ρ^{1+δ}`;
* `Out`: the facts about `ϖ` and `f₁` that are used, for one `h`; `Out.deriv`: the estimate.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.E3

variable {d : ℕ}

/-! ## The cut-off function of the cell -/

/-- One factor of `zetC`. -/
noncomputable def eta (ℓ t : ℝ) : ℝ := Real.smoothTransition (10 - 16 * |t| / ℓ)

theorem eta_nonneg (ℓ t : ℝ) : 0 ≤ eta ℓ t := Real.smoothTransition.nonneg _

theorem eta_le_one (ℓ t : ℝ) : eta ℓ t ≤ 1 := Real.smoothTransition.le_one _

theorem eta_eq_one {ℓ t : ℝ} (hℓ : 0 < ℓ) (h : |t| ≤ 9 / 16 * ℓ) : eta ℓ t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 16 * |t| / ℓ ≤ 9 := by rw [div_le_iff₀ hℓ]; linarith
  linarith

theorem eta_eq_zero {ℓ t : ℝ} (hℓ : 0 < ℓ) (h : 10 / 16 * ℓ ≤ |t|) : eta ℓ t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 10 ≤ 16 * |t| / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  linarith

theorem eta_anti {ℓ t t' : ℝ} (hℓ : 0 < ℓ) (h : |t| ≤ |t'|) : eta ℓ t' ≤ eta ℓ t := by
  refine Real.smoothTransition.monotone ?_
  have : 16 * |t| / ℓ ≤ 16 * |t'| / ℓ := by gcongr
  linarith

theorem contDiff_eta {ℓ : ℝ} (hℓ : 0 < ℓ) : ContDiff ℝ 1 (eta ℓ) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have : ∀ᶠ t : ℝ in 𝓝 0, |t| < 9 / 16 * ℓ :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
    filter_upwards [this] with t ht
    exact eta_eq_one hℓ ht.le
  · have h1 : ContDiffAt ℝ 1 (fun t : ℝ => |t|) t := contDiffAt_abs ht
    exact Real.smoothTransition.contDiffAt.comp t
      (contDiffAt_const.sub ((contDiffAt_const.mul h1).div_const ℓ))

/-- `t η'(t) ≤ 0`, and `η' ≠ 0` only for `9ℓ/16 ≤ |t| ≤ 10ℓ/16`. -/
theorem deriv_eta {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : deriv (eta ℓ) t * t ≤ 0 ∧
    (deriv (eta ℓ) t ≠ 0 → 9 / 16 * ℓ ≤ |t| ∧ |t| ≤ 10 / 16 * ℓ) := by
  refine ⟨?_, fun h => ⟨?_, ?_⟩⟩
  · rcases lt_trichotomy t 0 with h | rfl | h
    · have h1 : MonotoneOn (eta ℓ) (Iio 0) := fun a ha b hb hab =>
        eta_anti hℓ (by rw [abs_of_neg ha, abs_of_neg hb]; linarith)
      have h2 := h1.derivWithin_nonneg (x := t)
      rw [derivWithin_of_mem_nhds (Iio_mem_nhds h)] at h2
      nlinarith
    · simp
    · have h1 : AntitoneOn (eta ℓ) (Ioi 0) := fun a ha b hb hab =>
        eta_anti hℓ (by rw [abs_of_pos ha, abs_of_pos hb]; exact hab)
      have h2 := h1.derivWithin_nonpos (x := t)
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds h)] at h2
      nlinarith
  · by_contra h1
    rw [not_le] at h1
    refine h ?_
    have h2 : eta ℓ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h1)] with s hs
      exact eta_eq_one hℓ hs.le
    rw [h2.deriv_eq, deriv_const]
  · by_contra h1
    rw [not_le] at h1
    refine h ?_
    have h2 : eta ℓ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h1)] with s hs
      exact eta_eq_zero hℓ hs.le
    rw [h2.deriv_eq, deriv_const]

theorem zetC_eq (ℓ : ℝ) (x : Pos d) : zetC ℓ x = ∏ i, eta ℓ (x i) := rfl

theorem zetC_nonneg (ℓ : ℝ) (x : Pos d) : 0 ≤ zetC ℓ x :=
  Finset.prod_nonneg fun _ _ => eta_nonneg _ _

theorem contDiff_zetC {ℓ : ℝ} (hℓ : 0 < ℓ) : ContDiff ℝ 1 (zetC (d := d) ℓ) := by
  refine contDiff_prod fun i _ => (contDiff_eta hℓ).comp (?_ : ContDiff ℝ 1 fun x : Pos d => x i)
  fun_prop

/-- `zetC` decreases along rays. -/
theorem zetC_ray {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Pos d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    zetC ℓ (t • x) ≤ zetC ℓ (s • x) := by
  refine Finset.prod_le_prod₀ (fun _ _ => eta_nonneg _ _) fun i _ => eta_anti hℓ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (hs.trans hst)]
  gcongr

theorem zetC_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {x : Pos d} (i : Fin d) (h : 10 / 16 * ℓ ≤ |x i|) :
    zetC ℓ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (eta_eq_zero hℓ h)

theorem exists_of_zetC_ne_one {ℓ : ℝ} (hℓ : 0 < ℓ) {x : Pos d} (h : zetC ℓ x ≠ 1) :
    ∃ i, 9 / 16 * ℓ < |x i| := by
  by_contra h1
  push Not at h1
  exact h (Finset.prod_eq_one fun i _ => eta_eq_one hℓ (h1 i))

/-- `|z||Dζ(z)v| ≤ (10d/9)|v|(-z·∇ζ(z))`. -/
theorem zetC_deriv {ℓ : ℝ} (hℓ : 0 < ℓ) (z v : Pos d) :
    ‖z‖ * |fderiv ℝ (zetC ℓ) z v| ≤ 10 / 9 * d * ‖v‖ * -fderiv ℝ (zetC ℓ) z z := by
  classical
  set P : Fin d → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, eta ℓ (z j) with hP
  set q : Fin d → ℝ := fun i => deriv (eta ℓ) (z i) with hq
  have hP0 : ∀ i, 0 ≤ P i := fun i => Finset.prod_nonneg fun _ _ => eta_nonneg _ _
  have h1 : ∀ w, fderiv ℝ (zetC ℓ) z w = ∑ i, P i * (q i * w i) := fun w => by
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt (fun x : Pos d => eta ℓ (x i))
        (q i • (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ)) z := fun i _ => by
      have h3 := ((contDiff_eta hℓ).differentiable (by simp) (z i)).hasDerivAt
      exact HasDerivAt.comp_hasFDerivAt (h₂ := eta ℓ) (f := fun x : Pos d => x i) z h3
        (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).hasFDerivAt
    have h4 := HasFDerivAt.finsetProd h2
    have h5 : fderiv ℝ (zetC ℓ) z = _ := HasFDerivAt.fderiv h4
    rw [h5]
    simp [P]
  have h6 : ∀ i, P i * |q i| * ‖z‖ ≤ 10 / 9 * d * -(P i * (q i * z i)) := fun i => by
    obtain ⟨a1, a2⟩ := deriv_eta hℓ (z i)
    have a3 : |q i| * |z i| = -(q i * z i) := by rw [← abs_mul, abs_of_nonpos a1]
    rcases eq_or_ne (q i) 0 with h7 | h7
    · simp [h7]
    rcases (hP0 i).eq_or_lt with h8 | h8
    · simp [← h8]
    obtain ⟨a4, a5⟩ := a2 h7
    have a6 : ‖z‖ ≤ d * (10 / 16 * ℓ) := by
      refine (norm_le_sum z).trans ((Finset.sum_le_card_nsmul _ _ (10 / 16 * ℓ) ?_).trans (by simp))
      intro j _
      rcases eq_or_ne j i with rfl | hj
      · exact a5
      by_contra h9
      rw [not_le] at h9
      exact h8.ne' (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
        (eta_eq_zero hℓ h9.le))
    have a7 : ‖z‖ ≤ 10 / 9 * d * |z i| := by
      refine a6.trans ?_
      have := mul_le_mul_of_nonneg_left a4 (by positivity : (0 : ℝ) ≤ 10 / 9 * d)
      linarith
    calc P i * |q i| * ‖z‖ ≤ P i * |q i| * (10 / 9 * d * |z i|) := by gcongr
      _ = 10 / 9 * d * (P i * (|q i| * |z i|)) := by ring
      _ = _ := by rw [a3]; ring
  rw [h1, h1]
  calc ‖z‖ * |∑ i, P i * (q i * v i)| ≤ ‖z‖ * ∑ i, P i * |q i| * ‖v‖ := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hP0 i), mul_assoc]
        have := hP0 i
        gcongr
        simpa using PiLp.norm_apply_le v i
    _ = ‖v‖ * ∑ i, P i * |q i| * ‖z‖ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ‖v‖ * ∑ i, 10 / 9 * d * -(P i * (q i * z i)) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h6 i) (norm_nonneg v)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_neg_distrib]; ring

/-! ## Decay -/

/-- `ρ` and `Dρ` decay. -/
theorem dec_rho {ρ : Pos d → ℝ} (hρ : ClassD ρ) : ∃ C η, Dec ρ C η := by
  obtain ⟨ε, r₀, hε, -, hr, h⟩ := hρ.decay
  obtain ⟨C, C0, hC⟩ := Mr_bounds hρ hε hr h
  obtain ⟨A, A0, hA⟩ := Mr_deriv hρ 1 (δ := 1 / 2) (by norm_num)
  have e1 : ∀ x, ρ x = jb x ^ (-(d : ℝ)) * Mr ρ x := fun x => by
    have := jb_pos x
    rw [Mr, Real.rpow_neg this.le, Real.rpow_natCast]; field_simp
  refine ⟨C + A * C ^ (1 / 2 : ℝ), ε / 2, by positivity, hρ.smooth.of_le (by simp), fun x => ?_,
    fun x => ?_⟩
  · obtain ⟨-, -, h2, -, -⟩ := hC x
    have hj := jb_pos x
    have hj1 := E1.one_le_jb x
    have h3 : jb x ^ (-ε) ≤ jb x ^ (-(ε / 2)) := Real.rpow_le_rpow_of_exponent_le hj1 (by linarith)
    rw [Real.norm_of_nonneg (hρ.pos x).le, e1]
    calc jb x ^ (-(d : ℝ)) * Mr ρ x ≤ jb x ^ (-(d : ℝ)) * (C * jb x ^ (-(ε / 2))) := by
          gcongr; exact h2.trans (by gcongr)
      _ = C * jb x ^ (-(d + ε / 2)) := by
          rw [neg_add, Real.rpow_add hj]; ring
      _ ≤ _ := by gcongr; nlinarith [Real.rpow_nonneg C0.le (1 / 2)]
  · obtain ⟨h0, -, h2, -, -⟩ := hC x
    have hj := jb_pos x
    have h4 := (hA x).1
    rw [norm_iteratedFDeriv_one, pow_one] at h4
    have h5 : Mr ρ x ^ (-(1 / 2) : ℝ) * ρ x = jb x ^ (-(d : ℝ)) * Mr ρ x ^ (1 / 2 : ℝ) := by
      rw [e1 x]
      nth_rw 2 [← Real.rpow_one (Mr ρ x)]
      rw [mul_left_comm, ← Real.rpow_add h0]; norm_num
    have h6 : Mr ρ x ^ (1 / 2 : ℝ) ≤ C ^ (1 / 2 : ℝ) * jb x ^ (-(ε / 2)) := by
      refine (Real.rpow_le_rpow h0.le h2 (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow C0.le (by positivity), ← Real.rpow_mul hj.le]
      congr 2; ring
    have h7 : jb x * ‖fderiv ℝ ρ x‖ ≤ A * C ^ (1 / 2 : ℝ) * jb x ^ (-(d + ε / 2)) := by
      calc _ ≤ A * (Mr ρ x ^ (-(1 / 2) : ℝ) * ρ x) := by rw [← mul_assoc]; exact h4
        _ ≤ A * (jb x ^ (-(d : ℝ)) * (C ^ (1 / 2 : ℝ) * jb x ^ (-(ε / 2)))) := by
            rw [h5]; gcongr
        _ = _ := by rw [neg_add, Real.rpow_add hj]; ring
    have h8 : jb x ^ (-((d + 1 : ℕ) + ε / 2)) = (jb x)⁻¹ * jb x ^ (-(d + ε / 2)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hj]; congr 1; push_cast; ring
    rw [h8, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ hj, mul_comm]
    refine h7.trans ?_
    gcongr; linarith

/-- A `C¹` function that vanishes outside a cube decays. -/
theorem dec_of_cube {f : Pos d → ℝ} (hf : ContDiff ℝ 1 f) (h0 : ∀ x, 0 ≤ f x) {c : ℝ}
    (hc : ∀ x, 0 < f x → ∀ i, |x i| < c) : ∃ C η, Dec f C η := by
  have h1 : ∀ x, x ∉ Metric.closedBall (0 : Pos d) (d * |c|) → f x = 0 := fun x hx => by
    by_contra h2
    refine hx ?_
    rw [mem_closedBall_zero_iff]
    refine (norm_le_sum x).trans ((Finset.sum_le_card_nsmul _ _ |c| fun i _ => ?_).trans (by simp))
    exact (hc x ((h0 x).lt_of_ne' h2) i).le.trans (le_abs_self c)
  have h2 : ∀ x, f x = 0 → fderiv ℝ f x = 0 := fun x hx =>
    IsLocalMin.fderiv_eq_zero (.of_forall fun y => by rw [hx]; exact h0 y)
  have hK := isCompact_closedBall (0 : Pos d) (d * |c|)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.continuous_fderiv (by simp)).continuousOn
  set J : ℝ := 1 + d * |c| with hJ
  have hJ0 : 0 < J := by positivity
  have h3 : ∀ x ∈ Metric.closedBall (0 : Pos d) (d * |c|), ∀ p : ℝ, 0 ≤ p →
      1 ≤ J ^ p * jb x ^ (-p) := fun x hx p hp => by
    rw [mem_closedBall_zero_iff] at hx
    have h4 := E1.jb_le x
    have hj := jb_pos x
    rw [Real.rpow_neg hj.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hj.le (by linarith) hp
  refine ⟨|A| * J ^ (d + 1 : ℝ) + |B| * J ^ ((d + 1 : ℕ) + 1 : ℝ), 1, one_pos, hf,
    fun x => ?_, fun x => ?_⟩
  · have hj := jb_pos x
    by_cases hx : x ∈ Metric.closedBall (0 : Pos d) (d * |c|)
    · calc ‖f x‖ ≤ |A| * 1 := by rw [mul_one]; exact (hA x hx).trans (le_abs_self A)
        _ ≤ |A| * (J ^ (d + 1 : ℝ) * jb x ^ (-(d + 1 : ℝ))) := by
            gcongr; exact h3 x hx _ (by positivity)
        _ ≤ _ := by
            rw [← mul_assoc]
            gcongr
            have : 0 ≤ |B| * J ^ ((d + 1 : ℕ) + 1 : ℝ) := by positivity
            linarith
    · rw [h1 x hx, norm_zero]; positivity
  · have hj := jb_pos x
    by_cases hx : x ∈ Metric.closedBall (0 : Pos d) (d * |c|)
    · calc ‖fderiv ℝ f x‖ ≤ |B| * 1 := by rw [mul_one]; exact (hB x hx).trans (le_abs_self B)
        _ ≤ |B| * (J ^ ((d + 1 : ℕ) + 1 : ℝ) * jb x ^ (-((d + 1 : ℕ) + 1 : ℝ))) := by
            gcongr; exact h3 x hx _ (by positivity)
        _ ≤ _ := by
            rw [← mul_assoc]
            gcongr
            have : 0 ≤ |A| * J ^ (d + 1 : ℝ) := by positivity
            linarith
    · rw [h2 x (h1 x hx), norm_zero]; positivity

/-! ## The masses of `ρ` and `|·||∇ρ|` on a ray -/

theorem dtail_le {g : Pos d → ℝ} {x : Pos d} {θ : ℝ} {B : ℝ → ℝ} (hθ : 0 < θ)
    (hB : IntegrableOn B (Ioi θ))
    (h : ∀ s, θ < s → ‖s • x‖ ^ (d + 1) * ‖fderiv ℝ g (s • x)‖ ≤ s * B s) :
    ‖x‖ ^ (d + 1) * ‖dtail g x θ‖ ≤ ∫ s in Ioi θ, B s := by
  have h1 : ‖x‖ ^ (d + 1) * ‖dtail g x θ‖ =
      ‖∫ s in Ioi θ, ‖x‖ ^ (d + 1) • (s ^ d • fderiv ℝ g (s • x))‖ := by
    rw [integral_smul, norm_smul, norm_pow, norm_norm, dtail]
  rw [h1]
  refine norm_integral_le_of_norm_le hB (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have hs0 : 0 < s := hθ.trans hs
  have h2 := h s hs
  rw [norm_smul, mul_pow, Real.norm_of_nonneg hs0.le] at h2
  rw [norm_smul, norm_smul, norm_pow, norm_norm, norm_pow, Real.norm_of_nonneg hs0.le]
  refine le_of_mul_le_mul_left ?_ hs0
  calc _ = s ^ (d + 1) * ‖x‖ ^ (d + 1) * ‖fderiv ℝ g (s • x)‖ := by ring
    _ ≤ _ := h2

theorem int_rpow {a : ℝ} (ha : 0 < a) {θ : ℝ} (hθ : 0 < θ) (K : ℝ) :
    IntegrableOn (fun s : ℝ => K * s ^ (-(1 + a))) (Ioi θ) ∧
      ∫ s in Ioi θ, K * s ^ (-(1 + a)) = K * θ ^ (-a) / a := by
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by linarith) hθ).const_mul K, ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hθ,
    show -(1 + a) + 1 = -a by ring, neg_div_neg_eq, mul_div_assoc]

section Rho

variable {ρ : Pos d → ℝ} {ε r₀ : ℝ}

theorem jb_pow_le {x : Pos d} (hx : 1 ≤ ‖x‖) : jb x ^ d ≤ 2 ^ d * ‖x‖ ^ d := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (jb_pos x).le ?_ d
  rw [jb, Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The mass of `|·||∇ρ|` beyond `x`. -/
theorem rho_dtail_le (hρ : ClassD ρ) (hε : 0 < ε) (hr : 1 ≤ r₀)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, r₀ ≤ ‖x‖ →
      ‖x‖ ^ (d + 1) * ‖dtail ρ x 1‖ ≤ C * Mr ρ x ^ (1 - δ) := by
  obtain ⟨A, A0, hA⟩ := Mr_deriv hρ 1 hδ
  have ha : 0 < ε * (1 - δ) := mul_pos hε (by linarith)
  refine ⟨A / (ε * (1 - δ)), by positivity, fun x hx => ?_⟩
  obtain ⟨i1, i2⟩ := int_rpow ha one_pos (A * Mr ρ x ^ (1 - δ))
  refine (dtail_le one_pos i1 fun s hs => ?_).trans
    (by rw [i2, Real.one_rpow]; apply le_of_eq; ring)
  have hs0 : 0 < s := one_pos.trans hs
  have h1 := (hA (s • x)).1
  rw [norm_iteratedFDeriv_one, pow_one] at h1
  have hm := E1.Mr_pos hρ (s • x)
  have hmx := E1.Mr_pos hρ x
  calc ‖s • x‖ ^ (d + 1) * ‖fderiv ℝ ρ (s • x)‖
      ≤ jb (s • x) ^ (d + 1) * ‖fderiv ℝ ρ (s • x)‖ := by
        gcongr; exact E1.norm_le_jb _
    _ = jb (s • x) ^ d * (jb (s • x) * ‖fderiv ℝ ρ (s • x)‖) := by ring
    _ ≤ jb (s • x) ^ d * (A * Mr ρ (s • x) ^ (-δ) * ρ (s • x)) := by
        have := jb_pos (s • x)
        gcongr
    _ = A * Mr ρ (s • x) ^ (1 - δ) := by
        rw [show 1 - δ = -δ + 1 by ring, Real.rpow_add_one hm.ne', Mr]; ring
    _ ≤ A * (s ^ (-ε) * Mr ρ x) ^ (1 - δ) := by
        gcongr
        exact Mr_ray hρ hε hr h hx hs.le
    _ = s * (A * Mr ρ x ^ (1 - δ) * s ^ (-(1 + ε * (1 - δ)))) := by
        rw [Real.mul_rpow (by positivity) hmx.le, ← Real.rpow_mul hs0.le, neg_add,
          Real.rpow_add hs0, Real.rpow_neg_one, neg_mul]
        field_simp

/-- The mass of `ρ` beyond `x`. -/
theorem rho_tail_ge (hd : 1 ≤ d) (hρ : ClassD ρ) (hε : 0 < ε) (hr : 1 ≤ r₀)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, r₀ ≤ ‖x‖ → Mr ρ x ^ (1 + δ) ≤ C * (‖x‖ ^ d * tail ρ x 1) := by
  obtain ⟨A, A0, hA⟩ := Mr_deriv hρ 1 hδ
  obtain ⟨M, M0, hM⟩ := Mr_bounds hρ hε hr h
  obtain ⟨_, _, hD⟩ := dec_rho hρ
  set K : ℝ := (1 + δ) * (d * M ^ δ + A) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(2 ^ d) ^ (1 + δ) * K, by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ ‖x‖ := hr.trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hxd : 0 < ‖x‖ ^ d := by positivity
  -- the function `u = |sx|^d ρ(sx)` and its power
  set u : ℝ → ℝ := fun s => ‖x‖ ^ d * (s ^ d * ρ (s • x)) with hu
  have hu0 : ∀ s, 0 < s → 0 < u s := fun s hs => by
    have := hρ.pos (s • x); positivity
  have huM : ∀ s, 0 < s → u s ≤ Mr ρ (s • x) := fun s hs => by
    have h1 : ‖x‖ ^ d * s ^ d ≤ jb (s • x) ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have := E1.norm_le_jb (s • x)
      rwa [norm_smul, Real.norm_of_nonneg hs.le, mul_comm] at this
    rw [hu, Mr]
    simp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (hρ.pos _).le
  have hder : ∀ s, 0 < s → HasDerivAt u
      (‖x‖ ^ d * (d * s ^ (d - 1) * ρ (s • x) + s ^ d * fderiv ℝ ρ (s • x) x)) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => ρ (s • x)) (fderiv ℝ ρ (s • x) x) s := by
      have := ((hρ.smooth.differentiable (by simp)).differentiableAt (x := s • x)).hasFDerivAt
      exact this.comp_hasDerivAt s (by simpa using (hasDerivAt_id s).smul_const x)
    exact ((hasDerivAt_pow d s).mul h1).const_mul _
  have hG : ∀ s, 0 < s → HasDerivAt (fun s => u s ^ (1 + δ) - K * (‖x‖ ^ d * tail ρ x s))
      (‖x‖ ^ d * (d * s ^ (d - 1) * ρ (s • x) + s ^ d * fderiv ℝ ρ (s • x) x) * (1 + δ) *
        u s ^ (1 + δ - 1) - K * (‖x‖ ^ d * -(ρ (s • x) * s ^ (d - 1)))) s := fun s hs =>
    ((hder s hs).rpow_const (.inl (hu0 s hs).ne')).sub
      (((hD.hasDerivAt_tail hd hx0 s).const_mul _).const_mul _)
  have hmono : MonotoneOn (fun s => u s ^ (1 + δ) - K * (‖x‖ ^ d * tail ρ x s)) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hG t (by linarith [mem_Ici.1 ht])).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun s hs => ?_ <;> rw [interior_Ici] at *
    · exact (hG t (by linarith [mem_Ioi.1 ht])).differentiableAt.differentiableWithinAt
    have hs0 : 0 < s := by linarith [mem_Ioi.1 hs]
    rw [(hG s hs0).deriv]
    have hm := E1.Mr_pos hρ (s • x)
    have hp := hρ.pos (s • x)
    have hus := hu0 s hs0
    have e1 : (1 + δ - 1 : ℝ) = δ := by ring
    have e2 : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hd]
    have h2 : s * |fderiv ℝ ρ (s • x) x| ≤ A * Mr ρ (s • x) ^ (-δ) * ρ (s • x) := by
      have h3 := (hA (s • x)).1
      rw [norm_iteratedFDeriv_one, pow_one] at h3
      refine le_trans ?_ h3
      calc s * |fderiv ℝ ρ (s • x) x| = |fderiv ℝ ρ (s • x) (s • x)| := by
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hs0]
        _ ≤ ‖fderiv ℝ ρ (s • x)‖ * ‖s • x‖ := (fderiv ℝ ρ (s • x)).le_opNorm _
        _ ≤ jb (s • x) * ‖fderiv ℝ ρ (s • x)‖ := by
            rw [mul_comm]; gcongr; exact E1.norm_le_jb _
    have h4 : u s ^ δ ≤ Mr ρ (s • x) ^ δ := Real.rpow_le_rpow hus.le (huM s hs0) hδ.le
    have h5 : u s ^ δ * |fderiv ℝ ρ (s • x) x| * s ≤ A * ρ (s • x) := by
      calc _ ≤ Mr ρ (s • x) ^ δ * (A * Mr ρ (s • x) ^ (-δ) * ρ (s • x)) := by
            rw [mul_assoc, mul_comm (|_|)]; gcongr
        _ = A * (Mr ρ (s • x) ^ δ * Mr ρ (s • x) ^ (-δ)) * ρ (s • x) := by ring
        _ = _ := by rw [← Real.rpow_add hm]; simp
    have h6 : u s ^ δ ≤ M ^ δ := h4.trans (Real.rpow_le_rpow hm.le (hM (s • x)).2.1 hδ.le)
    have h7 : -(A * ρ (s • x)) ≤ u s ^ δ * fderiv ℝ ρ (s • x) x * s := by
      have h8 := neg_abs_le (fderiv ℝ ρ (s • x) x)
      have h9 : 0 ≤ u s ^ δ * s := by positivity
      nlinarith
    rw [e1, e2]
    have h10 : 0 ≤ ‖x‖ ^ d * s ^ (d - 1) * (1 + δ) := by positivity
    have h11 : 0 ≤ (d * (ρ (s • x) * u s ^ δ) + u s ^ δ * fderiv ℝ ρ (s • x) x * s) +
        (d * M ^ δ + A) * ρ (s • x) := by
      have h12 : 0 ≤ d * (ρ (s • x) * u s ^ δ) := by positivity
      have h13 : 0 ≤ d * M ^ δ * ρ (s • x) := by positivity
      linarith
    refine (mul_nonneg h10 h11).trans_eq ?_
    rw [hK]; ring
  have hlim : Tendsto (fun s => u s ^ (1 + δ) - K * (‖x‖ ^ d * tail ρ x s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => u s ^ (1 + δ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ => (s ^ (-ε) * Mr ρ x) ^ (1 + δ)) atTop (𝓝 0) := by
        have h3 := ((tendsto_rpow_neg_atTop hε).mul_const (Mr ρ x)).rpow_const
          (p := 1 + δ) (.inr (by positivity))
        rwa [zero_mul, Real.zero_rpow (by positivity)] at h3
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_ge_atTop 1] with s hs
        have := hu0 s (by linarith); positivity
      · filter_upwards [eventually_ge_atTop 1] with s hs
        exact Real.rpow_le_rpow (hu0 s (by linarith)).le
          ((huM s (by linarith)).trans (Mr_ray hρ hε hr h hx hs)) (by positivity)
    have h4 := ((hD.tendsto_tail hd hx0).const_mul (‖x‖ ^ d)).const_mul K
    simpa using h1.sub h4
  have h1 : u 1 ^ (1 + δ) - K * (‖x‖ ^ d * tail ρ x 1) ≤ 0 :=
    ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop 1] with s hs
      exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs)
  have h2 : Mr ρ x ≤ 2 ^ d * u 1 := by
    simp only [hu, one_pow, one_smul, one_mul]
    rw [Mr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (jb_pow_le hx1) (hρ.pos x).le
  calc Mr ρ x ^ (1 + δ) ≤ (2 ^ d * u 1) ^ (1 + δ) :=
        Real.rpow_le_rpow (E1.Mr_pos hρ x).le h2 (by positivity)
    _ = (2 ^ d) ^ (1 + δ) * u 1 ^ (1 + δ) := Real.mul_rpow (by positivity) (hu0 1 one_pos).le
    _ ≤ (2 ^ d) ^ (1 + δ) * (K * (‖x‖ ^ d * tail ρ x 1)) := by gcongr; linarith
    _ = _ := by ring

end Rho

/-! ## The estimate for one `h` -/

/-- **The facts about `ϖ` and `f₁`, for one value of `h`**, with one constant `K`; `a` is a small
exponent. -/
structure Out (ρ : Pos d → ℝ) (h ℓ r₀ δ a K : ℝ) : Prop where
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  ha : 0 < a
  hr : 1 ≤ r₀
  hK : 0 < K
  m0 : 0 < M0 d h
  m1 : M0 d h ≤ 1
  hℓ : 0 < ℓ
  far : ∀ x, Mr ρ x < M0 d h → r₀ ≤ ‖x‖
  inside : ∀ x, M0 d h / 4 ≤ Mr ρ x → ‖x‖ ≤ ℓ / 8
  pair : Pair ρ (f1 ρ h ℓ) {x | M0 d h ≤ Mr ρ x} (5 / 8 * ℓ)
  vlow : ∀ x, x ≠ 0 → M0 d h ^ (1 + δ) ≤ K * vpi ρ h ℓ x
  vup : ∀ x, x ≠ 0 → vpi ρ h ℓ x ≤ K * M0 d h
  vdiff : ∀ x, x ≠ 0 → DifferentiableAt ℝ (vpi ρ h ℓ) x
  vder : ∀ x, x ≠ 0 → ‖x‖ * ‖fderiv ℝ (vpi ρ h ℓ) x‖ ≤ K * M0 d h ^ (1 - δ)
  vhom : ∀ x, x ≠ 0 → ∀ t : ℝ, 0 < t → vpi ρ h ℓ (t • x) = vpi ρ h ℓ x
  fder : ∀ x, Mr ρ x < M0 d h →
    jb x ^ (d + 1) * ‖fderiv ℝ (f1 ρ h ℓ) x‖ ≤ K * M0 d h ^ (1 - δ)
  flow : ∀ x, Mr ρ x < M0 d h → zetC ℓ x = 1 →
    M0 d h ^ (1 + δ) ≤ K * (jb x ^ d * f1 ρ h ℓ x)
  side : ℓ ^ a ≤ K * M0 d h ^ (-δ)
  rder : ∀ x, r₀ ≤ ‖x‖ → ‖x‖ ^ (d + 1) * ‖dtail ρ x 1‖ ≤ K * Mr ρ x ^ (1 - δ)
  rlow : ∀ x, r₀ ≤ ‖x‖ → Mr ρ x ^ (1 + δ) ≤ K * (‖x‖ ^ d * tail ρ x 1)

namespace Out

variable {ρ : Pos d → ℝ} {h ℓ r₀ δ a K : ℝ} {x : Pos d}

theorem ne_zero (O : Out ρ h ℓ r₀ δ a K) (hx : Mr ρ x < M0 d h) : x ≠ 0 :=
  norm_pos_iff.1 (by linarith [O.far x hx, O.hr])

/-- Beyond a point outside `Ω` all points are outside `Ω`. -/
theorem beyond (O : Out ρ h ℓ r₀ δ a K) (hx : Mr ρ x < M0 d h) {t : ℝ} (ht : 1 ≤ t) :
    Mr ρ (t • x) < M0 d h := by
  by_contra h1
  rw [not_lt] at h1
  have ht0 : 0 < t := by linarith
  have h2 := O.pair.star (t • x) h1 t⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ ht⟩
  rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at h2
  exact absurd hx (not_lt.2 h2)

/-- The image of a point outside `Ω`. -/
theorem image (O : Out ρ h ℓ r₀ δ a K) (hx : Mr ρ x < M0 d h) :
    Mr ρ (thF ρ h ℓ x • x) < M0 d h := by
  have := O.pair.map_notMem (x := x) (not_le.2 hx)
  exact not_le.1 this

theorem norm_le (O : Out ρ h ℓ r₀ δ a K) (hx : 0 < f1 ρ h ℓ x) : ‖x‖ ≤ d * ℓ := by
  have h1 := (O.pair.cube x).1 hx
  refine (norm_le_sum x).trans ((Finset.sum_le_card_nsmul _ _ ℓ fun i _ => ?_).trans (by simp))
  linarith [h1 i, O.hℓ]

theorem f1_zero (O : Out ρ h ℓ r₀ δ a K) (hx : f1 ρ h ℓ x = 0) : fderiv ℝ (f1 ρ h ℓ) x = 0 :=
  IsLocalMin.fderiv_eq_zero (.of_forall fun y => by rw [hx]; exact O.pair.nonneg y)

/-- **First case**: `ζ(y) = 1`. -/
theorem case_one (O : Out ρ h ℓ r₀ δ a K) (hx : Mr ρ x < M0 d h) :
    ‖x‖ ^ (d + 1) * ‖dtail (f1 ρ h ℓ) x (thF ρ h ℓ x)‖ ≤
      K * (d ^ a * K) / a * M0 d h ^ (1 - 2 * δ) := by
  have hx0 := O.ne_zero hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hθ : 0 < thF ρ h ℓ x := O.pair.thG_pos x
  set θ := thF ρ h ℓ x
  have hy := O.image hx
  have hy1 := O.far _ hy
  have hm := O.m0
  have hK := O.hK
  have ha := O.ha
  have hℓ := O.hℓ
  set N : ℝ := d * ℓ with hN
  have hN0 : 0 < N := mul_pos (by exact_mod_cast O.pair.hd) hℓ
  obtain ⟨i1, i2⟩ := int_rpow O.ha hθ (K * M0 d h ^ (1 - δ) * (N / ‖x‖) ^ a)
  refine (dtail_le hθ i1 fun s hs => ?_).trans ?_
  · have hs0 : 0 < s := hθ.trans hs
    have hz : Mr ρ (s • x) < M0 d h := by
      have := O.beyond hy (t := s / θ) ((one_le_div hθ).2 hs.le)
      rwa [smul_smul, div_mul_cancel₀ _ hθ.ne'] at this
    rcases (O.pair.nonneg (s • x)).eq_or_lt with h1 | h1
    · rw [O.f1_zero h1.symm, norm_zero, mul_zero]; positivity
    have h2 := O.norm_le h1
    rw [norm_smul, Real.norm_of_nonneg hs0.le] at h2
    have h3 : 1 ≤ (N / ‖x‖) ^ a * s ^ (-a) := by
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hs0.le ((le_div_iff₀ hxn).2 h2) ha.le
    calc _ ≤ jb (s • x) ^ (d + 1) * ‖fderiv ℝ (f1 ρ h ℓ) (s • x)‖ := by
          gcongr; exact E1.norm_le_jb _
      _ ≤ K * M0 d h ^ (1 - δ) * 1 := by rw [mul_one]; exact O.fder _ hz
      _ ≤ K * M0 d h ^ (1 - δ) * ((N / ‖x‖) ^ a * s ^ (-a)) := by gcongr
      _ = _ := by
          rw [neg_add, Real.rpow_add hs0, Real.rpow_neg_one]
          field_simp
  · rw [i2]
    have h1 : (N / ‖x‖) ^ a * θ ^ (-a) ≤ N ^ a := by
      rw [Real.div_rpow hN0.le hxn.le, Real.rpow_neg hθ.le, ← div_eq_mul_inv, div_div,
        ← Real.mul_rpow hxn.le hθ.le]
      refine div_le_self (by positivity) (Real.one_le_rpow ?_ ha.le)
      rw [norm_smul, Real.norm_of_nonneg hθ.le] at hy1
      linarith [O.hr]
    have h2 : N ^ a ≤ d ^ a * K * M0 d h ^ (-δ) := by
      rw [hN, Real.mul_rpow (by positivity) hℓ.le, mul_assoc]
      gcongr
      exact O.side
    have h3 : M0 d h ^ (1 - 2 * δ) = M0 d h ^ (1 - δ) * M0 d h ^ (-δ) := by
      rw [← Real.rpow_add hm]; congr 1; ring
    calc _ = K * M0 d h ^ (1 - δ) * ((N / ‖x‖) ^ a * θ ^ (-a)) / a := by ring
      _ ≤ K * M0 d h ^ (1 - δ) * (d ^ a * K * M0 d h ^ (-δ)) / a := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h2)
            (by positivity)) ha.le
      _ = _ := by rw [h3]; ring

/-- Where `|z_i| > 9ℓ/16`, `f₁ = ϖζ⟨z⟩^{-d}`. -/
theorem f1_far (O : Out ρ h ℓ r₀ δ a K) {z : Pos d} {i : Fin d} (hi : 9 / 16 * ℓ < |z i|) :
    f1 ρ h ℓ z = vpi ρ h ℓ z * zetC ℓ z * jb z ^ (-(d : ℝ)) := by
  have h1 : Mr ρ z < M0 d h / 4 := by
    by_contra h2
    have h3 := O.inside z (not_lt.1 h2)
    have h4 : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
    linarith [O.hℓ]
  have h2 : tauC ρ h z = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : Mr ρ z / M0 d h ≤ 1 / 4 := by rw [div_le_iff₀ O.m0]; linarith
    linarith
  rw [f1, h2, Real.rpow_neg (jb_pos z).le, Real.rpow_natCast]; ring

/-- The derivative of `f₁` where `|z_i| > 9ℓ/16`. -/
theorem fderiv_far (O : Out ρ h ℓ r₀ δ a K) {CJ : ℝ}
    (hJ : ∀ x : Pos d, ‖fderiv ℝ (fun x : Pos d => jb x ^ (-(d : ℝ))) x‖ ≤
      CJ * jb x ^ (-(d : ℝ) - 1)) {z : Pos d} {i : Fin d} (hi : 9 / 16 * ℓ < |z i|) :
    ‖z‖ ^ (d + 1) * ‖fderiv ℝ (f1 ρ h ℓ) z‖ ≤
      (K * M0 d h ^ (1 - δ) + vpi ρ h ℓ z * CJ) * zetC ℓ z +
        vpi ρ h ℓ z * (10 / 9 * d) * -fderiv ℝ (zetC ℓ) z z := by
  have hℓ := O.hℓ
  have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hi; simp at hi; linarith
  have hzn := norm_pos_iff.2 hz0
  have hj := jb_pos z
  have hjn := E1.norm_le_jb z
  have hV : 0 < vpi ρ h ℓ z :=
    pos_of_mul_pos_right ((Real.rpow_pos_of_pos O.m0 _).trans_le (O.vlow z hz0)) O.hK.le
  set V := vpi ρ h ℓ z with hVdef
  have hζ := zetC_nonneg ℓ z
  -- near `z` the formula of `f1_far` holds
  have e1 : f1 ρ h ℓ =ᶠ[𝓝 z] fun w => vpi ρ h ℓ w * zetC ℓ w * jb w ^ (-(d : ℝ)) := by
    have : ∀ᶠ w : Pos d in 𝓝 z, 9 / 16 * ℓ < |w i| :=
      (by fun_prop : Continuous fun w : Pos d => |w i|).continuousAt.eventually (lt_mem_nhds hi)
    filter_upwards [this] with w hw
    exact O.f1_far hw
  have d1 := (O.vdiff z hz0).hasFDerivAt
  have d2 := ((contDiff_zetC (d := d) hℓ).differentiable (by simp) z).hasFDerivAt
  have d3 := (((jb_deriv d (-(d : ℝ))).1).differentiable (by simp) z).hasFDerivAt
  have d4 := ((d1.mul d2).mul d3).congr_of_eventuallyEq e1
  set J := jb z ^ (-(d : ℝ)) with hJd
  have hJ0 : 0 < J := by positivity
  have j1 : ‖z‖ ^ d * J ≤ 1 := by
    rw [hJd, Real.rpow_neg hj.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
    gcongr
  have j2 : ‖z‖ ^ (d + 1) * jb z ^ (-(d : ℝ) - 1) ≤ 1 := by
    rw [show -(d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hj.le,
      Real.rpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
    gcongr
  have hCJ : 0 ≤ CJ := by
    have := (norm_nonneg _).trans (hJ z)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hD : 0 ≤ -fderiv ℝ (zetC ℓ) z z := by
    have h1 := zetC_deriv hℓ z z
    have h2 : 0 ≤ ‖z‖ * |fderiv ℝ (zetC ℓ) z z| := by positivity
    have hd : (0 : ℝ) < d := by exact_mod_cast O.pair.hd
    exact nonneg_of_mul_nonneg_right (h2.trans h1) (by positivity)
  set Q := -fderiv ℝ (zetC ℓ) z z
  have hR : 0 ≤ (K * M0 d h ^ (1 - δ) + V * CJ) * zetC ℓ z + V * (10 / 9 * d) * Q := by
    have := O.hK
    have := O.m0
    positivity
  rw [d4.fderiv, ← norm_norm z, ← norm_pow, ← norm_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun v => ?_
  have b1 : |fderiv ℝ (vpi ρ h ℓ) z v| ≤ ‖fderiv ℝ (vpi ρ h ℓ) z‖ * ‖v‖ :=
    (fderiv ℝ (vpi ρ h ℓ) z).le_opNorm v
  have b2 := zetC_deriv hℓ z v
  have b3 : |fderiv ℝ (fun x : Pos d => jb x ^ (-(d : ℝ))) z v| ≤
      CJ * jb z ^ (-(d : ℝ) - 1) * ‖v‖ :=
    ((fderiv ℝ (fun x : Pos d => jb x ^ (-(d : ℝ))) z).le_opNorm v).trans (by gcongr; exact hJ z)
  have b0 := O.vder z hz0
  set D1 := fderiv ℝ (vpi ρ h ℓ) z
  set D2 := fderiv ℝ (zetC ℓ) z
  set D3 := fderiv ℝ (fun x : Pos d => jb x ^ (-(d : ℝ))) z
  simp only [smul_apply, add_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have c1 : ‖z‖ ^ (d + 1) * |V * zetC ℓ z * D3 v| ≤ V * CJ * zetC ℓ z * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hV.le hζ)]
    calc _ ≤ ‖z‖ ^ (d + 1) * (V * zetC ℓ z * (CJ * jb z ^ (-(d : ℝ) - 1) * ‖v‖)) := by gcongr
      _ = V * CJ * zetC ℓ z * ‖v‖ * (‖z‖ ^ (d + 1) * jb z ^ (-(d : ℝ) - 1)) := by ring
      _ ≤ V * CJ * zetC ℓ z * ‖v‖ * 1 := by gcongr
      _ = _ := mul_one _
  have c2 : ‖z‖ ^ (d + 1) * |J * (V * D2 v)| ≤ V * (10 / 9 * d) * Q * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_pos hJ0, abs_of_pos hV]
    calc _ = ‖z‖ ^ d * J * V * (‖z‖ * |D2 v|) := by ring
      _ ≤ 1 * V * (10 / 9 * d * ‖v‖ * Q) := by gcongr
      _ = _ := by ring
  have c3 : ‖z‖ ^ (d + 1) * |J * (zetC ℓ z * D1 v)| ≤
      K * M0 d h ^ (1 - δ) * zetC ℓ z * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_pos hJ0, abs_of_nonneg hζ]
    calc _ ≤ ‖z‖ ^ (d + 1) * (J * (zetC ℓ z * (‖D1‖ * ‖v‖))) := by gcongr
      _ = ‖z‖ ^ d * J * (‖z‖ * ‖D1‖) * zetC ℓ z * ‖v‖ := by ring
      _ ≤ 1 * (K * M0 d h ^ (1 - δ)) * zetC ℓ z * ‖v‖ := by gcongr
      _ = _ := by ring
  have c4 : |V * zetC ℓ z * D3 v + J * (V * D2 v + zetC ℓ z * D1 v)| ≤
      |V * zetC ℓ z * D3 v| + (|J * (V * D2 v)| + |J * (zetC ℓ z * D1 v)|) := by
    rw [mul_add J]
    exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  calc _ ≤ ‖z‖ ^ (d + 1) * (|V * zetC ℓ z * D3 v| +
        (|J * (V * D2 v)| + |J * (zetC ℓ z * D1 v)|)) :=
        mul_le_mul_of_nonneg_left c4 (by positivity)
    _ ≤ _ := by linarith

/-- **Second case**: `ζ(y) ≠ 1`. -/
theorem case_two (O : Out ρ h ℓ r₀ δ a K) {CJ : ℝ}
    (hJ : ∀ x : Pos d, ‖fderiv ℝ (fun x : Pos d => jb x ^ (-(d : ℝ))) x‖ ≤
      CJ * jb x ^ (-(d : ℝ) - 1)) (hx : Mr ρ x < M0 d h)
    (hζ : zetC ℓ (thF ρ h ℓ x • x) ≠ 1) :
    ‖x‖ ^ d * tail (f1 ρ h ℓ) x (thF ρ h ℓ x) ≤
      jb (thF ρ h ℓ x • x) ^ d * f1 ρ h ℓ (thF ρ h ℓ x • x) ∧
    ‖x‖ ^ (d + 1) * ‖dtail (f1 ρ h ℓ) x (thF ρ h ℓ x)‖ ≤
      (K ^ 2 + CJ + 10 / 9 * d) * M0 d h ^ (-2 * δ) *
        (jb (thF ρ h ℓ x • x) ^ d * f1 ρ h ℓ (thF ρ h ℓ x • x)) := by
  have hx0 := O.ne_zero hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hθ : 0 < thF ρ h ℓ x := O.pair.thG_pos x
  set θ := thF ρ h ℓ x
  have hm := O.m0
  have hK := O.hK
  have hℓ := O.hℓ
  obtain ⟨i, hi⟩ := exists_of_zetC_ne_one hℓ hζ
  set V := vpi ρ h ℓ x with hVd
  have hV : 0 < V :=
    pos_of_mul_pos_right ((Real.rpow_pos_of_pos O.m0 _).trans_le (O.vlow x hx0)) hK.le
  have hCJ : 0 ≤ CJ := by
    have := (norm_nonneg _).trans (hJ x)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (jb_pos x) _)
  set Z := zetC ℓ (θ • x) with hZd
  have hZ : 0 ≤ Z := zetC_nonneg _ _
  have hyi : |(θ • x) i| = θ * |x i| := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hθ]
  have hfar : ∀ s, θ ≤ s → 9 / 16 * ℓ < |(s • x) i| := fun s hs => by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hθ.trans_le hs)]
    rw [hyi] at hi
    nlinarith [abs_nonneg (x i)]
  have hvan : ∀ s, 10 / 9 * θ ≤ s → zetC ℓ (s • x) = 0 := fun s hs => by
    refine zetC_eq_zero hℓ i ?_
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith)]
    rw [hyi] at hi
    nlinarith [abs_nonneg (x i)]
  have hZs : ∀ s, θ ≤ s → zetC ℓ (s • x) ≤ Z := fun s hs => zetC_ray hℓ x hθ.le hs
  have hX : jb (θ • x) ^ d * f1 ρ h ℓ (θ • x) = V * Z := by
    have hj := jb_pos (θ • x)
    rw [O.f1_far (hfar θ le_rfl), O.vhom x hx0 θ hθ, Real.rpow_neg hj.le, Real.rpow_natCast,
      mul_comm, inv_mul_cancel_right₀ (by positivity)]
  rw [hX]
  constructor
  · -- the mass of `f₁` beyond `y`
    obtain ⟨_, _, hf⟩ := O.pair.df
    have h1 := hf.tail_sub O.pair.hd hx0 θ (10 / 9 * θ)
    have h2 : tail (f1 ρ h ℓ) x (10 / 9 * θ) = 0 := by
      refine O.pair.tail_eq_zero (by positivity) ?_
      rw [O.f1_far (hfar _ (by linarith)), hvan _ le_rfl]; ring
    rw [h2, sub_zero] at h1
    have hcf := hf.smooth.continuous
    have h3 : ∫ s in θ..10 / 9 * θ, f1 ρ h ℓ (s • x) * s ^ (d - 1) ≤
        ∫ _s in θ..10 / 9 * θ, V * Z * (‖x‖ ^ d)⁻¹ * θ⁻¹ := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) (by simp) fun s hs => ?_
      have hs0 : 0 < s := hθ.trans_le hs.1
      have hj := jb_pos (s • x)
      have h4 : jb (s • x) ^ (-(d : ℝ)) ≤ (‖x‖ ^ d)⁻¹ * (s ^ d)⁻¹ := by
        rw [Real.rpow_neg hj.le, Real.rpow_natCast, ← mul_inv, ← mul_pow]
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ d)
        have := E1.norm_le_jb (s • x)
        rwa [norm_smul, Real.norm_of_nonneg hs0.le, mul_comm] at this
      rw [O.f1_far (hfar s hs.1), O.vhom x hx0 s hs0]
      have e : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel O.pair.hd]
      calc V * zetC ℓ (s • x) * jb (s • x) ^ (-(d : ℝ)) * s ^ (d - 1)
          ≤ V * Z * ((‖x‖ ^ d)⁻¹ * (s ^ d)⁻¹) * s ^ (d - 1) := by
            have := zetC_nonneg ℓ (s • x)
            gcongr
            exact hZs s hs.1
        _ = V * Z * (‖x‖ ^ d)⁻¹ * s⁻¹ := by rw [e]; field_simp
        _ ≤ _ := by gcongr; exact hs.1
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have e : ‖x‖ ^ d * ((10 / 9 * θ - θ) * (V * Z * (‖x‖ ^ d)⁻¹ * θ⁻¹)) = 1 / 9 * (V * Z) := by
      field_simp; ring
    rw [e]
    nlinarith [mul_nonneg hV.le hZ]
  · -- the mass of `|·||∇f₁|` beyond `y`
    set E := K * M0 d h ^ (1 - δ) + V * CJ with hE
    have hE0 : 0 ≤ E := by positivity
    set D := V * (10 / 9 * d) with hD
    have hD0 : 0 ≤ D := by positivity
    set b : ℝ → ℝ := fun s => E * Z / θ + D * -fderiv ℝ (zetC ℓ) (s • x) x with hb
    have hcd := (contDiff_zetC (d := d) hℓ).continuous_fderiv (by simp)
    have hbc : Continuous b := by fun_prop
    have hdz : ∀ s, HasDerivAt (fun s : ℝ => zetC ℓ (s • x)) (fderiv ℝ (zetC ℓ) (s • x) x) s :=
      fun s => by
        have := ((contDiff_zetC (d := d) hℓ).differentiable (by simp) (s • x)).hasFDerivAt
        exact this.comp_hasDerivAt s (by simpa using (hasDerivAt_id s).smul_const x)
    have hle : θ ≤ 10 / 9 * θ := by linarith
    have hB : IntegrableOn ((Ioc θ (10 / 9 * θ)).indicator b) (Ioi θ) :=
      ((hbc.integrableOn_Ioc).integrable_indicator measurableSet_Ioc).integrableOn
    refine (dtail_le hθ hB fun s hs => ?_).trans ?_
    · have hs0 : 0 < s := hθ.trans hs
      refine (O.fderiv_far hJ (hfar s hs.le)).trans ?_
      rw [O.vhom x hx0 s hs0]
      by_cases h1 : s ≤ 10 / 9 * θ
      · rw [indicator_of_mem (mem_Ioc.2 ⟨hs, h1⟩), hb]
        simp only [map_smul, smul_eq_mul]
        have h2 : E * zetC ℓ (s • x) ≤ s * (E * Z / θ) := by
          have h3 : 1 ≤ s / θ := (one_le_div hθ).2 hs.le
          calc E * zetC ℓ (s • x) ≤ E * Z * 1 := by rw [mul_one]; gcongr; exact hZs s hs.le
            _ ≤ E * Z * (s / θ) := by gcongr
            _ = _ := by ring
        have e : D * -(s * fderiv ℝ (zetC ℓ) (s • x) x) =
          s * (D * -fderiv ℝ (zetC ℓ) (s • x) x) := by ring
        rw [e, mul_add]
        linarith
      · rw [indicator_of_notMem (fun h2 : s ∈ Ioc θ (10 / 9 * θ) => h1 h2.2), mul_zero,
          hvan s (not_le.1 h1).le]
        have h3 : fderiv ℝ (zetC ℓ) (s • x) = 0 := IsLocalMin.fderiv_eq_zero
          (.of_forall fun y => by rw [hvan s (not_le.1 h1).le]; exact zetC_nonneg _ _)
        rw [h3]; simp
    · rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hle]
      have hci : Continuous fun s : ℝ => fderiv ℝ (zetC ℓ) (s • x) x := by fun_prop
      have h1 : ∫ s in θ..10 / 9 * θ, b s = E * Z / 9 + D * Z := by
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := θ) (b := 10 / 9 * θ)
          (fun s _ => hdz s) (hci.intervalIntegrable _ _)
        rw [hvan _ le_rfl, zero_sub] at h2
        have h3 : ∫ s in θ..10 / 9 * θ, D * -fderiv ℝ (zetC ℓ) (s • x) x = D * Z := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, h2, neg_neg]
        have h4 : Continuous fun s : ℝ => D * -fderiv ℝ (zetC ℓ) (s • x) x :=
          continuous_const.mul hci.neg
        have h5 := intervalIntegral.integral_add (μ := volume) (a := θ) (b := 10 / 9 * θ)
          (intervalIntegrable_const (c := E * Z / θ)) (h4.intervalIntegrable _ _)
        rw [h3, intervalIntegral.integral_const, smul_eq_mul] at h5
        refine h5.trans ?_
        field_simp; ring
      rw [h1]
      have hmp : 1 ≤ M0 d h ^ (-2 * δ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm O.m1 (by linarith [O.hδ])
      have h2 : M0 d h ^ (1 - δ) ≤ K * V * M0 d h ^ (-2 * δ) := by
        rw [show 1 - δ = (1 + δ) + -2 * δ by ring, Real.rpow_add hm]
        gcongr
        exact O.vlow x hx0
      have h3 : E ≤ (K ^ 2 + CJ) * M0 d h ^ (-2 * δ) * V := by
        calc E ≤ K * (K * V * M0 d h ^ (-2 * δ)) + V * CJ * M0 d h ^ (-2 * δ) := by
              exact add_le_add (mul_le_mul_of_nonneg_left h2 hK.le)
                (le_mul_of_one_le_right (by positivity) hmp)
          _ = _ := by ring
      have h4 : D ≤ 10 / 9 * d * M0 d h ^ (-2 * δ) * V := by
        calc D ≤ D * M0 d h ^ (-2 * δ) := le_mul_of_one_le_right hD0 hmp
          _ = _ := by rw [hD]; ring
      have h5 : E * Z / 9 ≤ E * Z := by nlinarith [mul_nonneg hE0 hZ]
      calc E * Z / 9 + D * Z ≤ (E + D) * Z := by linarith
        _ ≤ ((K ^ 2 + CJ) * M0 d h ^ (-2 * δ) * V + 10 / 9 * d * M0 d h ^ (-2 * δ) * V) * Z := by
            gcongr
        _ = _ := by ring

/-- **The derivative of `θ` outside `Ω`**: `|x||∇θ(x)| ≤ C M_ρ(x)^{-3δ} θ(x)`. -/
theorem deriv (d : ℕ) (δ a K : ℝ) : ∃ C : ℝ, ∀ (ρ : Pos d → ℝ) (h ℓ r₀ : ℝ),
    Out ρ h ℓ r₀ δ a K → ∀ x, Mr ρ x < M0 d h →
      ‖x‖ * ‖fderiv ℝ (thF ρ h ℓ) x‖ ≤ C * Mr ρ x ^ (-3 * δ) * thF ρ h ℓ x := by
  obtain ⟨CJ, hCJ, hJ⟩ := (jb_deriv d (-(d : ℝ))).2 1
  have hJ' : ∀ x : Pos d, ‖fderiv ℝ (fun x : Pos d => jb x ^ (-(d : ℝ))) x‖ ≤
      CJ * jb x ^ (-(d : ℝ) - 1) := fun x => by
    have := hJ x
    rwa [norm_iteratedFDeriv_one, Nat.cast_one] at this
  set C₁ := K * (d ^ a * K) / a * K + K * K with hC₁
  set C₂ := K ^ 2 + CJ + 10 / 9 * d + K * K with hC₂
  refine ⟨2 ^ d * max C₁ C₂, fun ρ h ℓ r₀ O x hx => ?_⟩
  have hx0 := O.ne_zero hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr := O.far x hx
  have hθ : 0 < thF ρ h ℓ x := O.pair.thG_pos x
  have hm := O.m0
  have hK := O.hK
  have ha := O.ha
  have hδ := O.hδ
  have hMx : 0 < Mr ρ x := mul_pos (pow_pos (jb_pos x) d) (O.pair.pos x)
  have hy := O.image hx
  have hyr := O.far _ hy
  have hfy : 0 < f1 ρ h ℓ (thF ρ h ℓ x • x) := O.pair.f_map_pos x
  have hc1 := O.case_one hx
  have hc2 := O.case_two hJ' hx
  have hr := O.rder x hxr
  have hl := O.rlow x hxr
  have hs : tail (f1 ρ h ℓ) x (thF ρ h ℓ x) = tail ρ x 1 := (O.pair.spec hx0).2.1
  have hd' := fun v => O.pair.fderiv_thG hx0 v
  change ∀ v, f1 ρ h ℓ (thF ρ h ℓ x • x) * thF ρ h ℓ x ^ (d - 1) * fderiv ℝ (thF ρ h ℓ) x v =
    dtail (f1 ρ h ℓ) x (thF ρ h ℓ x) v - dtail ρ x 1 v at hd'
  set θ := thF ρ h ℓ x
  set f := f1 ρ h ℓ
  set X := jb (θ • x) ^ d * f (θ • x) with hX
  have hX0 : 0 < X := mul_pos (pow_pos (jb_pos _) d) hfy
  -- the powers of `M_ρ(x) ≤ M₀ ≤ 1`
  have p1 : M0 d h ^ (-3 * δ) ≤ Mr ρ x ^ (-3 * δ) :=
    Real.rpow_le_rpow_of_nonpos hMx hx.le (by linarith)
  have p2 : M0 d h ^ (-2 * δ) ≤ Mr ρ x ^ (-3 * δ) :=
    (Real.rpow_le_rpow_of_exponent_ge hm O.m1 (by linarith)).trans p1
  have p3 : Mr ρ x ^ (-2 * δ) ≤ Mr ρ x ^ (-3 * δ) :=
    Real.rpow_le_rpow_of_exponent_ge hMx (hx.le.trans O.m1) (by linarith)
  -- the right side of (5.6)
  have key : ‖x‖ ^ (d + 1) * ‖dtail f x θ‖ + ‖x‖ ^ (d + 1) * ‖dtail ρ x 1‖ ≤
      max C₁ C₂ * Mr ρ x ^ (-3 * δ) * X := by
    have hMp : 0 < Mr ρ x ^ (-3 * δ) := by positivity
    by_cases hζ : zetC ℓ (θ • x) = 1
    · have h1 := O.flow _ hy hζ
      have h2 : M0 d h ^ (1 - 2 * δ) ≤ K * Mr ρ x ^ (-3 * δ) * X := by
        calc M0 d h ^ (1 - 2 * δ) = M0 d h ^ (-3 * δ) * M0 d h ^ (1 + δ) := by
              rw [← Real.rpow_add hm]; congr 1; ring
          _ ≤ Mr ρ x ^ (-3 * δ) * (K * X) := by gcongr
          _ = _ := by ring
      have h3 : Mr ρ x ^ (1 - δ) ≤ K * Mr ρ x ^ (-3 * δ) * X := by
        refine le_trans ?_ h2
        exact (Real.rpow_le_rpow hMx.le hx.le (by linarith [O.hδ1])).trans
          (Real.rpow_le_rpow_of_exponent_ge hm O.m1 (by linarith))
      calc _ ≤ K * (d ^ a * K) / a * (K * Mr ρ x ^ (-3 * δ) * X) +
            K * (K * Mr ρ x ^ (-3 * δ) * X) := by
              refine add_le_add (hc1.trans ?_) (hr.trans ?_)
              · gcongr
              · gcongr
        _ = C₁ * Mr ρ x ^ (-3 * δ) * X := by rw [hC₁]; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · obtain ⟨h1, h2⟩ := hc2 hζ
      rw [hs] at h1
      have h3 : Mr ρ x ^ (1 - δ) ≤ K * Mr ρ x ^ (-3 * δ) * X := by
        calc Mr ρ x ^ (1 - δ) = Mr ρ x ^ (-2 * δ) * Mr ρ x ^ (1 + δ) := by
              rw [← Real.rpow_add hMx]; congr 1; ring
          _ ≤ Mr ρ x ^ (-3 * δ) * (K * X) := by
              gcongr
              exact hl.trans (by gcongr)
          _ = _ := by ring
      calc _ ≤ (K ^ 2 + CJ + 10 / 9 * d) * Mr ρ x ^ (-3 * δ) * X +
            K * (K * Mr ρ x ^ (-3 * δ) * X) := by
              refine add_le_add (h2.trans ?_) (hr.trans ?_)
              · gcongr
              · gcongr
        _ = C₂ * Mr ρ x ^ (-3 * δ) * X := by rw [hC₂]; ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  -- (5.6)
  have hF : f (θ • x) * θ ^ (d - 1) * ‖fderiv ℝ (thF ρ h ℓ) x‖ ≤
      ‖dtail f x θ‖ + ‖dtail ρ x 1‖ := by
    have h1 : (f (θ • x) * θ ^ (d - 1)) • fderiv ℝ (thF ρ h ℓ) x = dtail f x θ - dtail ρ x 1 := by
      ext v
      simpa using hd' v
    have h2 := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    rw [h2]
    exact norm_sub_le _ _
  have hjy : X ≤ 2 ^ d * (θ ^ d * ‖x‖ ^ d) * f (θ • x) := by
    have h1 := jb_pow_le (x := θ • x) (O.hr.trans hyr)
    rw [norm_smul, Real.norm_of_nonneg hθ.le, mul_pow] at h1
    rw [hX]; gcongr
  have e : θ ^ d = θ ^ (d - 1) * θ := by rw [← pow_succ, Nat.sub_add_cancel O.pair.hd]
  have hfin : (‖x‖ * ‖fderiv ℝ (thF ρ h ℓ) x‖) * X ≤
      (2 ^ d * max C₁ C₂ * Mr ρ x ^ (-3 * δ) * θ) * X := by
    calc _ ≤ (‖x‖ * ‖fderiv ℝ (thF ρ h ℓ) x‖) * (2 ^ d * (θ ^ d * ‖x‖ ^ d) * f (θ • x)) := by
          gcongr
      _ = 2 ^ d * θ * (‖x‖ ^ (d + 1) *
          (f (θ • x) * θ ^ (d - 1) * ‖fderiv ℝ (thF ρ h ℓ) x‖)) := by rw [e]; ring
      _ ≤ 2 ^ d * θ * (‖x‖ ^ (d + 1) * (‖dtail f x θ‖ + ‖dtail ρ x 1‖)) := by gcongr
      _ = 2 ^ d * θ * (‖x‖ ^ (d + 1) * ‖dtail f x θ‖ + ‖x‖ ^ (d + 1) * ‖dtail ρ x 1‖) := by ring
      _ ≤ 2 ^ d * θ * (max C₁ C₂ * Mr ρ x ^ (-3 * δ) * X) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin hX0

end Out

end NextOrder.OneTheorem.Upper.E3
