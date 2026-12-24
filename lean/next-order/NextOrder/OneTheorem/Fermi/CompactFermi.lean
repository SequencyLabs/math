module

public import NextOrder.OneTheorem.Fermi.Reduction
public import NextOrder.OneTheorem.Stub.C6
public import NextOrder.Op.PointVec

/-!
# Lemma 6: compactness at the Fermi level

`n13 : N13`, from Lemma 7 (`n11`), the limit of the kernels on `ℝ^d` (`kernel_limit`), and the
comparison of the kernel of `Q²(H_V/h)` on the torus with the one on `ℝ^d` (`C7.compare_forms`):
for `|x-y| < 1/16` the two agree up to `O(h)` (`ker_near`), and for `|x-y| ≥ 1/16` both are small,
the one on the torus in `L²` only.  This is enough by Schur's test (`C7.schur`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

namespace C7

variable {d : ℕ}

/-! ## 1. Quadratic forms with a kernel -/

theorem ae_ball_prod (d : ℕ) (R : ℝ) :
    ∀ᵐ z : Pos d × Pos d ∂((volume.restrict (BR d R)).prod (volume.restrict (BR d R))),
      z.1 ∈ BR d R ∧ z.2 ∈ BR d R := by
  rw [Measure.prod_restrict]
  exact (ae_restrict_iff' (measurableSet_ball.prod measurableSet_ball)).2
    (.of_forall fun z hz => hz)

/-- `g(x)g(y)K(x,y)` is integrable for a continuous kernel. -/
theorem integrable_gg {R : ℝ} (g : LR d R) {K : Pos d × Pos d → ℝ} (hK : Continuous K) :
    Integrable (fun z : Pos d × Pos d => g z.1 * g z.2 * K z)
      ((volume.restrict (BR d R)).prod (volume.restrict (BR d R))) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Pos d) R).prod
    (isCompact_closedBall (0 : Pos d) R)).exists_bound_of_continuousOn hK.continuousOn
  refine ((integrable_LR g).mul_prod (integrable_LR g)).mul_bdd (c := C) hK.aestronglyMeasurable ?_
  filter_upwards [ae_ball_prod d R] with z hz
  exact hC z ⟨Metric.ball_subset_closedBall hz.1, Metric.ball_subset_closedBall hz.2⟩

/-- **Schur's test** for a kernel that is bounded by a symmetric function `D`. -/
theorem schur {R : ℝ} (g : LR d R) {K D : Pos d × Pos d → ℝ} (hK : Continuous K)
    (hD : Measurable D) (hD0 : ∀ z, 0 ≤ D z) (hDs : ∀ z, D z.swap = D z) {C M : ℝ}
    (hDC : ∀ z, D z ≤ C) (hKD : ∀ x ∈ BR d R, ∀ y ∈ BR d R, |K (x, y)| ≤ D (x, y))
    (hM : ∀ x ∈ BR d R, ∫ y in BR d R, D (x, y) ≤ M) :
    |∫ x in BR d R, ∫ y in BR d R, g x * g y * K (x, y)| ≤ M * ‖g‖ ^ 2 := by
  set μ := volume.restrict (BR d R) with hμ
  have i0 := integrable_gg g hK
  have i1 : Integrable (fun z : Pos d × Pos d => g z.1 ^ 2 * D z) (μ.prod μ) :=
    ((integrable_sq_LR g).comp_fst μ).mul_bdd (c := C) hD.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hD0 z)]; exact hDC z)
  have i2 : Integrable (fun z : Pos d × Pos d => g z.2 ^ 2 * D z) (μ.prod μ) := by
    refine i1.swap.congr (.of_forall fun z => ?_)
    simp [hDs]
  have e1 : ∫ z, g z.2 ^ 2 * D z ∂(μ.prod μ) = ∫ z, g z.1 ^ 2 * D z ∂(μ.prod μ) := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [hDs]
  have e2 : ∫ z, g z.1 ^ 2 * D z ∂(μ.prod μ) ≤ M * ‖g‖ ^ 2 := by
    rw [integral_prod _ i1, norm_sq_LR, ← integral_const_mul]
    refine integral_mono_ae i1.integral_prod_left ((integrable_sq_LR g).const_mul M) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun x hx => ?_)
    dsimp only
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x hx) (sq_nonneg _)
  have e3 := integral_prod _ i0
  dsimp only at e3
  rw [← e3, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i1.add i2).const_mul (1 / 2)) ?_).trans ?_
  · filter_upwards [ae_ball_prod d R] with z hz
    have h1 := hKD z.1 hz.1 z.2 hz.2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
    have h2 : |g z.1 * g z.2| ≤ 1 / 2 * (g z.1 ^ 2 + g z.2 ^ 2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (g z.1 - g z.2), sq_nonneg (g z.1 + g z.2)]
    refine (mul_le_mul_of_nonneg_right h2 (hD0 _)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add i1 i2, e1]
    linarith

/-! ## 2. The ball and the cell -/

/-- The points whose distance on the torus from `y` is at least `1/16`. -/
def farS (ℓ : ℝ) (y : Pos d) : Set (Pos d) :=
  {x | ∀ a : Fin d → ℤ, 1 / 16 ≤ ‖x - y - latticeVec ℓ a‖}

theorem isClosed_farS (ℓ : ℝ) (y : Pos d) : IsClosed (farS ℓ y) := by
  rw [farS, ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)

theorem farS_add (ℓ : ℝ) (y : Pos d) (a : Fin d → ℤ) (x : Pos d) :
    x + latticeVec ℓ a ∈ farS ℓ y ↔ x ∈ farS ℓ y := by
  have h1 : ∀ b : Fin d → ℤ, x + latticeVec ℓ a - y - latticeVec ℓ b =
      x - y - latticeVec ℓ (b - a) := fun b => by
    change x + latt ℓ a - y - latt ℓ b = x - y - latt ℓ (b - a)
    rw [map_sub]; abel
  simp only [farS, mem_ofPred_eq, h1]
  exact ⟨fun h b => by simpa using h (b + a), fun h b => h _⟩

theorem setIntegral_ball_le {ℓ R : ℝ} (hℓ : 0 < ℓ) (hRℓ : 2 * R ≤ ℓ) {F : Pos d → ℝ}
    (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) (hFp : Geom.Invariant F (.periodic ℓ))
    {S : Set (Pos d)} (hS : MeasurableSet S)
    (hSp : ∀ (a : Fin d → ℤ) (x : Pos d), x + latticeVec ℓ a ∈ S ↔ x ∈ S) :
    ∫ x in BR d R ∩ S, F x ≤ ∫ x in tcell d ℓ ∩ S, F x := by
  classical
  have h1 := lintegral_ball_le hℓ (g := S.indicator fun x => ENNReal.ofReal (F x))
    (hF.measurable.ennreal_ofReal.indicator hS) (fun a x => by
      simp only [indicator_apply, hSp, hFp a x]) 0 hRℓ
  rw [setLIntegral_indicator hS, setLIntegral_indicator hS, inter_comm S, inter_comm S] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hF.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hF.aestronglyMeasurable]
  refine ENNReal.toReal_mono (ne_of_lt ?_) h1
  obtain ⟨r, hr⟩ := (Loc.isBounded_geomCell (d := d) ℓ).subset_closedBall 0
  have h2 : IntegrableOn F (tcell d ℓ ∩ S) :=
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      (inter_subset_left.trans hr)
  exact h2.lintegral_lt_top

/-! ## 3. The comparison of the two kernels -/

theorem continuous_wker (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (F : ℝ → ℝ) :
    Continuous fun z : Pos d × Pos d => wker h m U χ F z.1 z.2 := by
  have h1 := Op.Point.continuous_pt (d := d) h χ
  exact (h1.comp continuous_fst).inner
    ((fcal F (hamh h m U)).continuous.comp (h1.comp continuous_snd))

/-- `||a|² - |b|²| ≤ |a-b| (2|a| + |a-b|)`. -/
theorem abs_sq_sub_sq_le (a b : ℂ) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (2 * ‖a‖ + ‖a - b‖) := by
  have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h2 : ‖a‖ + ‖b‖ ≤ 2 * ‖a‖ + ‖a - b‖ := by linarith [(abs_le.1 h1).1]
  rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

variable {ρ : Pos d → ℝ} {R : ℝ} {W : Pos d → ℝ} {v₀ V₁ : ℝ} {B₁ B : ℕ → ℝ} {K t₀ : ℝ}
  {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

/-- The two kernels near and far from the diagonal. -/
theorem compare_kernels (hd : 2 ≤ d) (hρ : ClassD ρ) (hR : 0 < R) (S : Setting ρ R W v₀ V₁ B₁ B K)
    (hF : LFrame B K v₀ t₀ m χ κ) {Q : ℝ → ℝ} (hQ : Band Q) (hQR : Rapid Q)
    (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) (ε r₀ δ : ℝ) (A : ℕ → ℝ) {n : ℕ} {ψ : Fin n → Pos d → ℝ}
    (hψ : Test R ψ) (A₁ : ℝ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
      Mix h ℓ f ψ A₁ c V' e φ θ → ∀ x y, ‖y‖ ≤ R + 1 →
        (‖x - y‖ ≤ 1 / 16 → ‖tker h e φ Q x y -
          wker h m (fun z => W z + h * ∑ i, c i * ψ i z) χ Q x y‖ ≤ D * h) ∧
        (1 / 16 ≤ ‖x - y‖ →
          ‖wker h m (fun z => W z + h * ∑ i, c i * ψ i z) χ Q x y‖ ≤ D * h) := by
  obtain ⟨B', q, hB', hB1', hloc⟩ := fixed_local hd hρ hR S.hv S.hW S.hW1 S.hW2 S.hK S.hB S.hB1
    ε r₀ δ A hψ A₁
  have hF' := hF.mono hB' hB1'
  obtain ⟨D₁, hD₁, h1⟩ := ker_near hF' (by lia : 1 ≤ d) hQ hQR hs q 1
  obtain ⟨D₂, hD₂, h2⟩ := wker_far hF' hQ hQR hs 1
  refine ⟨D₁ + D₂, by positivity, ?_⟩
  filter_upwards [hloc, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with h h3 h4 h5 ℓ f j F T c V'
    e φ θ M x y hy
  have h4 : 0 < h := h4
  have L := h3 ℓ f j F T c V' e φ θ M y hy
  refine ⟨fun h6 => ?_, fun h6 => ?_⟩
  · have h7 := h1 0 (by norm_num) ℓ h y _ _ e φ h4 h5.2.le L x y h6 (by simp)
    simp only [zero_div, sub_zero, pow_one] at h7
    exact h7.trans (by gcongr; linarith)
  · have h7 := h2 0 _ L.pot h h4 h5.2.le x y h6
    simp only [zero_div, sub_zero, pow_one] at h7
    exact h7.trans (by gcongr; linarith)

/-- **The forms on the torus and on `ℝ^d`** agree up to `O(h)`. -/
theorem compare_forms (hd : 2 ≤ d) (hρ : ClassD ρ) (hR : 0 < R) (S : Setting ρ R W v₀ V₁ B₁ B K)
    (hF : LFrame B K v₀ t₀ m χ κ) {Q : ℝ → ℝ} (hQ0 : ∀ s, 0 ≤ Q s) (hQ : Band Q) (hQR : Rapid Q)
    (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) (ε r₀ δ : ℝ) (A : ℕ → ℝ) {n : ℕ} {ψ : Fin n → Pos d → ℝ}
    (hψ : Test R ψ) (A₁ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
      Mix h ℓ f ψ A₁ c V' e φ θ → ∀ g : LR d R,
        |(∫ x in BR d R, ∫ y in BR d R, g x * g y * (h ^ (d - 1) * ‖tker h e φ Q x y‖ ^ 2)) -
          ∫ x in BR d R, ∫ y in BR d R, g x * g y * (h ^ (d - 1) *
            ‖wker h m (fun z => W z + h * ∑ i, c i * ψ i z) χ Q x y‖ ^ 2)| ≤ M * h * ‖g‖ ^ 2 := by
  obtain ⟨D₁, hD₁, h1⟩ := compare_kernels hd hρ hR S hF hQ hQR hs ε r₀ δ A hψ A₁
  obtain ⟨D₂, hD₂, h2⟩ := far_ball hd hρ hR S hF hQ hQR hs ε r₀ δ A hψ A₁ 1
  obtain ⟨C, hC, hw⟩ := window_ball hd hρ hR S hF
  obtain ⟨a, ha⟩ := hQR.exists_window hQ0
  set G := C * ∑' n, a n with hG
  have hG0 : 0 ≤ G := mul_nonneg hC (tsum_window_nonneg ha)
  set V := volume.real (BR d R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set c₁ := D₁ * (2 * G + D₁) + D₁ ^ 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨c₁ * V + D₂, by positivity, ?_⟩
  filter_upwards [h1, h2, hw _ _ ha ε r₀ δ A hψ A₁, torus_facts hd hρ hR ε r₀ δ A hψ A₁] with
    h h1 h2 h3 h4 ℓ f j F T c V' e φ θ M g
  obtain ⟨hh, hh1, hℓ, -, hu, hup⟩ := h4 ℓ f j F T c V' e φ θ M
  have h1 := h1 ℓ f j F T c V' e φ θ M
  have h2 := h2 ℓ f j F T c V' e φ θ M
  have h3 := h3 ℓ f j F T c V' e φ θ M
  have hℓ0 : 0 < ℓ := by linarith
  set η := h ^ (d - 1) with hη
  have hη0 : 0 < η := pow_pos hh _
  have hη1 : η ≤ 1 := pow_le_one₀ hh.le hh1
  obtain ⟨β, hβ, hβs⟩ := exists_beta M.eig (by lia : 1 ≤ d) hℓ0 hh hu hup
  have hφ : ∀ i, Continuous (φ i) := fun i => (M.eig.smooth i).continuous
  have hq : ∀ i, 0 ≤ Q (e i / h) := fun i => hQ0 _
  have hsum : Summable fun i => Q (e i / h) * β i ^ 2 := by
    simpa [abs_of_nonneg (hQ0 _)] using hβs Q hQR
  set t : Pos d → Pos d → ℂ := tker h e φ Q with ht
  set w : Pos d → Pos d → ℂ := wker h m (fun z => W z + h * ∑ i, c i * ψ i z) χ Q with hwdef
  have htc : Continuous fun z : Pos d × Pos d => t z.1 z.2 := continuous_kq hφ hβ hq hsum
  have hwc : Continuous fun z : Pos d × Pos d => w z.1 z.2 := continuous_wker h _ _ χ Q
  have hts : ∀ x y, ‖t y x‖ = ‖t x y‖ := fun x y => by
    rw [ht, tker_eq_kq, kq_symm, RCLike.norm_conj]
  -- the pointwise bound for the kernel on the torus
  have htb : ∀ x ∈ BR d R, ∀ y ∈ BR d R, η * ‖t x y‖ ≤ G := fun x hx y hy => by
    have e1 : ∀ x ∈ BR d R, η * ∑' i, Q (e i / h) * ‖φ i x‖ ^ 2 ≤ G := fun x hx =>
      h3 x (by have := mem_ball_zero_iff.1 hx; linarith)
    have e2 : ‖t x y‖ ≤ ∑' i, 1 / 2 * (Q (e i / h) * ‖φ i x‖ ^ 2 + Q (e i / h) * ‖φ i y‖ ^ 2) := by
      refine tsum_of_norm_bounded (((summable_dens hβ hq hsum x).add
        (summable_dens hβ hq hsum y)).mul_left (1 / 2)).hasSum fun i => ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hq i)]
      nlinarith [mul_nonneg (hq i) (sq_nonneg (‖φ i x‖ - ‖φ i y‖))]
    rw [tsum_mul_left, (summable_dens hβ hq hsum x).tsum_add (summable_dens hβ hq hsum y)] at e2
    have := mul_le_mul_of_nonneg_left e2 hη0.le
    linarith [e1 x hx, e1 y hy]
  -- the majorant
  let fs : Set (Pos d × Pos d) := {z | 1 / 16 ≤ ‖z.1 - z.2‖}
  have hfs : MeasurableSet fs := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  let D : Pos d × Pos d → ℝ := fun z =>
    c₁ * h + η * fs.indicator (fun z => ‖t z.1 z.2‖ ^ 2) z
  have hind0 : ∀ z, 0 ≤ fs.indicator (fun z => ‖t z.1 z.2‖ ^ 2) z := fun z =>
    indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hc₁h : 0 ≤ c₁ * h := mul_nonneg hc₁0 hh.le
  have hgoal := schur g (K := fun z => η * ‖t z.1 z.2‖ ^ 2 - η * ‖w z.1 z.2‖ ^ 2) (D := D)
    (C := c₁ * h + η * (∑' i, Q (e i / h) * β i ^ 2) ^ 2) (M := (c₁ * V + D₂) * h)
    (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · have i1 := integrable_gg g (K := fun z => η * ‖t z.1 z.2‖ ^ 2) (by fun_prop)
    have i2 := integrable_gg g (K := fun z => η * ‖w z.1 z.2‖ ^ 2) (by fun_prop)
    have i3 := integrable_gg g (K := fun z => η * ‖t z.1 z.2‖ ^ 2 - η * ‖w z.1 z.2‖ ^ 2)
      (by fun_prop)
    have e1 := integral_prod _ i1
    have e2 := integral_prod _ i2
    have e3 := integral_prod _ i3
    dsimp only at e1 e2 e3 hgoal
    rw [← e3] at hgoal
    rw [← e1, ← e2, ← integral_sub i1 i2]
    simpa only [mul_sub] using hgoal
  · exact measurable_const.add
      (measurable_const.mul ((htc.norm.pow 2).measurable.indicator hfs))
  · exact fun z => add_nonneg hc₁h (mul_nonneg hη0.le (hind0 z))
  · intro z
    have e1 : z.swap ∈ fs ↔ z ∈ fs := by
      simp only [fs, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1]
    by_cases h5 : z ∈ fs
    · simp only [D, indicator_of_mem h5, indicator_of_mem (e1.2 h5), Prod.fst_swap, Prod.snd_swap,
        hts]
    · simp only [D, indicator_of_notMem h5, indicator_of_notMem (fun h => h5 (e1.1 h))]
  · intro z
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hη0.le)
    refine (indicator_le_self' (fun _ _ => sq_nonneg _) z).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_kq_le hβ hq hsum _ _) 2
  · -- the pointwise estimate
    intro x hx y hy
    have hy1 : ‖y‖ ≤ R + 1 := by have := mem_ball_zero_iff.1 hy; linarith
    obtain ⟨n1, n2⟩ := h1 x y hy1
    dsimp only [D]
    rw [← mul_sub, abs_mul, abs_of_pos hη0]
    by_cases h5 : 1 / 16 ≤ ‖x - y‖
    · rw [indicator_of_mem (show (x, y) ∈ fs from h5)]
      have h6 := n2 h5
      have h7 : ‖w x y‖ ^ 2 ≤ D₁ ^ 2 * h := by
        calc ‖w x y‖ ^ 2 ≤ (D₁ * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
          _ = D₁ ^ 2 * h * h := by ring
          _ ≤ D₁ ^ 2 * h * 1 := by gcongr
          _ = _ := mul_one _
      have h8 : |‖t x y‖ ^ 2 - ‖w x y‖ ^ 2| ≤ ‖t x y‖ ^ 2 + ‖w x y‖ ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖t x y‖, sq_nonneg ‖w x y‖]
      have h9 : D₁ ^ 2 * h ≤ c₁ * h := by
        refine mul_le_mul_of_nonneg_right ?_ hh.le
        rw [hc₁]; have : 0 ≤ D₁ * (2 * G + D₁) := by positivity
        linarith
      calc η * |‖t x y‖ ^ 2 - ‖w x y‖ ^ 2| ≤ η * (‖t x y‖ ^ 2 + ‖w x y‖ ^ 2) := by gcongr
        _ = η * ‖w x y‖ ^ 2 + η * ‖t x y‖ ^ 2 := by ring
        _ ≤ 1 * ‖w x y‖ ^ 2 + η * ‖t x y‖ ^ 2 := by gcongr
        _ ≤ _ := by linarith
    · rw [indicator_of_notMem (show (x, y) ∉ fs from h5), mul_zero, add_zero]
      have h6 := n1 (not_le.1 h5).le
      have h7 := htb x hx y hy
      have h8 : D₁ * h ≤ D₁ := mul_le_of_le_one_right hD₁ hh1
      calc η * |‖t x y‖ ^ 2 - ‖w x y‖ ^ 2|
          ≤ η * (‖t x y - w x y‖ * (2 * ‖t x y‖ + ‖t x y - w x y‖)) := by
            gcongr; exact abs_sq_sub_sq_le _ _
        _ = ‖t x y - w x y‖ * (2 * (η * ‖t x y‖) + η * ‖t x y - w x y‖) := by ring
        _ ≤ D₁ * h * (2 * G + 1 * D₁) := by
            have := h6.trans h8
            gcongr
        _ = D₁ * (2 * G + D₁) * h := by ring
        _ ≤ c₁ * h := by
            refine mul_le_mul_of_nonneg_right ?_ hh.le
            rw [hc₁]; linarith [sq_nonneg D₁]
  · -- the integral over one variable
    intro y hy
    have hy1 := mem_ball_zero_iff.1 hy
    have hyc : Continuous fun x => t x y := htc.comp (by fun_prop : Continuous fun x => (x, y))
    have hl0 : latticeVec ℓ (0 : Fin d → ℤ) = 0 := map_zero (latt ℓ)
    have e1 : ∀ x ∈ BR d R, D (y, x) = c₁ * h +
        η * (farS ℓ y).indicator (fun x => ‖t x y‖ ^ 2) x := fun x hx => by
      have hx1 := mem_ball_zero_iff.1 hx
      have e2 : (y, x) ∈ fs ↔ x ∈ farS ℓ y := by
        constructor
        · intro h5 a
          have h5 : 1 / 16 ≤ ‖y - x‖ := h5
          by_cases h6 : a = 0
          · rw [h6, hl0, sub_zero, norm_sub_rev]
            exact h5
          · have h7 : ℓ ≤ ‖latticeVec ℓ a‖ := Loc.le_norm_latt hℓ0 h6
            have h8 : ‖latticeVec ℓ a‖ ≤ ‖x - y - latticeVec ℓ a‖ + ‖x - y‖ := by
              have := norm_sub_le (x - y) (x - y - latticeVec ℓ a)
              rw [sub_sub_cancel] at this
              linarith
            have h9 := norm_sub_le x y
            linarith
        · intro h5
          have h6 := h5 0
          change 1 / 16 ≤ ‖y - x‖
          rw [hl0, sub_zero] at h6
          rwa [norm_sub_rev]
      by_cases h5 : x ∈ farS ℓ y
      · simp only [D, indicator_of_mem h5, indicator_of_mem (e2.2 h5), hts]
      · simp only [D, indicator_of_notMem h5, indicator_of_notMem (fun h => h5 (e2.1 h))]
    have hm := (isClosed_farS ℓ y).measurableSet
    have i1 : Integrable (fun x => η * (farS ℓ y).indicator (fun x => ‖t x y‖ ^ 2) x)
        (volume.restrict (BR d R)) := ((intB (hyc.norm.pow 2)).indicator hm).const_mul η
    rw [setIntegral_congr_fun measurableSet_ball e1, integral_add (integrable_const _) i1,
      integral_const_mul η,
      setIntegral_indicator hm, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    have e3 := setIntegral_ball_le hℓ0 (by linarith : 2 * R ≤ ℓ) (F := fun x => ‖t x y‖ ^ 2)
      (hyc.norm.pow 2) (fun x => sq_nonneg _) (fun a x => by
        simp only [ht, tker, fun i => M.eig.per i a x]) hm (farS_add ℓ y)
    have e4 := h2 y (by linarith)
    rw [pow_one] at e4
    have e5 := e3.trans e4
    have e6 : 0 ≤ ∫ x in BR d R ∩ farS ℓ y, ‖t x y‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    calc V * (c₁ * h) + η * ∫ x in BR d R ∩ farS ℓ y, ‖t x y‖ ^ 2
        ≤ V * (c₁ * h) + 1 * (D₂ * h) := by gcongr
      _ = _ := by ring

end C7

open C7 in
/-- **N13 (Lemma 6)**: compactness at the Fermi level. -/
theorem n13 : N13 := by
  intro d hd ρ hρ ε r₀ hε hr₀
  obtain ⟨δ₀, hδ₀, H11⟩ := n11 d hd ρ hρ ε r₀ hε hr₀
  refine ⟨δ₀, hδ₀, fun δ hδ hδ1 A R lam hR hlam => ?_⟩
  obtain ⟨t₁, ht₁, H⟩ := H11 δ hδ hδ1 A R hR
  obtain ⟨W, v₀, V₁, B₁, B, K, C₀, χ, S, hT⟩ := exists_setting (by lia : 1 ≤ d) hρ R
  obtain ⟨t₂, ht₂, KL⟩ := kernel_limit hd S.hv C₀ S.hW S.hW1 R
  obtain ⟨t₀, κ, ht, hF⟩ := hT (min t₁ t₂) (lt_min ht₁ ht₂)
  have ht₀ : 0 < t₀ := hF.frame.ht₀
  obtain ⟨Q, hQ0, hQe, hQB, hQR, hQs, hQl⟩ := exists_band_majorant hlam (half_pos ht₀)
  obtain ⟨KK, hKK, hlim⟩ := KL K t₀ χ κ B (ht.trans (min_le_right _ _)) S.hK S.hB S.hB1 hF Q hQB hQR
    hQs
  obtain ⟨AR, hAR, H2⟩ := H Q hQ0 hQe hQB hQR fun t h1 => hQs t (by
    have := ht.trans (min_le_left _ _); linarith)
  refine ⟨KK, AR, hKK, fun m ψ A₁ e' hψ he' => ?_⟩
  obtain ⟨C, h1⟩ := H2 m ψ A₁ 1 hψ
  obtain ⟨M, hM, h2⟩ := compare_forms hd hρ hR S hF (fun s => sq_nonneg (Q s)) (band_sq hQB hQR hQs)
    (rapid_pow hQR 1) (hatR_sq_eq_zero hQB hQs) ε r₀ δ A hψ A₁
  have he : 0 < e' / (4 * (AR + 1)) := by positivity
  have h3 := hlim m ψ A₁ _ hψ he
  have h4 : Tendsto (fun h : ℝ => AR * (M * h) + C * h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => AR * (M * h) + C * h) (𝓝 0) (𝓝 (AR * (M * 0) + C * 0)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [mul_zero, mul_zero, mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1, h2, h3, h4.eventually (gt_mem_nhds (half_pos he'))] with h h1 h2 h3 h4 ℓ f j F
    T c V' e φ θ Mx y hy g
  have k1 := h1 ℓ f j F T c V' e φ θ Mx y (fun i => (hy i).trans ((le_abs_self _).trans (hQl _))) g
  have k2 := (abs_le.1 (h2 ℓ f j F T c V' e φ θ Mx g)).2
  have k3 := (abs_le.1 (h3 c Mx.bd g)).2
  rw [pow_one] at k1
  refine k1.trans ?_
  set I₁ := ∫ x in BR d R, ∫ y in BR d R, g x * g y *
    (h ^ (d - 1) * ‖tker h e φ (fun s => Q s ^ 2) x y‖ ^ 2)
  have k4 : I₁ ≤ ⟪g, KK g⟫_ℝ + (M * h + e' / (4 * (AR + 1))) * ‖g‖ ^ 2 := by linarith
  have k5 := mul_le_mul_of_nonneg_left k4 hAR
  have k6 : AR * (e' / (4 * (AR + 1))) ≤ e' / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have k7 : AR * (M * h + e' / (4 * (AR + 1))) + C * h ≤ e' := by linarith
  have k8 := mul_le_mul_of_nonneg_right k7 (sq_nonneg ‖g‖)
  linarith

end NextOrder.OneTheorem.Upper
