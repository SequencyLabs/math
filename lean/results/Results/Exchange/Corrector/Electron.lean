import Results.Exchange.Corrector.Calc
import Results.Exchange.Corrector.Pay
import Results.Exchange.Residence

/-! One moving electron: the parts of `h` and of the corrector that depend on its position. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Cor

/-- The part of the corrector that depends on one moving electron; `z` is the smoothed position of
the other one. -/
def Kone (C5 a : ℝ) (c c' z u : E3) : ℝ :=
  kc C5 a (tau (R0 a) ‖u - c‖)
    + (∫ s in (⟪z - star a c u, a⁻¹ • (c' - c)⟫_ℝ)..a, ks1 C5 a s)
    + A0 a * tau (Rs a) ‖u - c‖

/-- The part of `h` that depends on one moving electron; `t` is `τ` of the other one. -/
def Hone (a : ℝ) (c c' z : E3) (t : ℝ) (u : E3) : ℝ :=
  Real.log (frep (‖z - star a c u‖ + ⟪z - star a c u, a⁻¹ • (c' - c)⟫_ℝ))
    - Real.log (1 + xij c c' a (star a c u)) + Fpq a (tau (R0 a) ‖u - c‖) t

/-- The situation of one moving electron of `D_f`. -/
structure Elec (a t : ℝ) (c c' z y : E3) : Prop where
  hc : ‖c - c'‖ = a
  ne : y ≠ c
  ex : exc c c' a y ≤ Lam a
  far : mm a / 2 ≤ ‖y - c'‖
  hz : mm a / 2 - Lam a ≤ ⟪z - c, a⁻¹ • (c' - c)⟫_ℝ
  hd : z - star a c y ≠ 0
  hq : |tau (R0 a) ‖y - c‖ - t| ≤ a - mm a / 6

variable {a U A t C5 : ℝ} {c c' z y : E3}

/-- The bound on `τ` from `tau_size`, as a hypothesis on the constant `A`. -/
def TauA (A : ℝ) : Prop := ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧
    -cR R * max (r - R) 0 - A ≤ tau R r - max (r - R) 0 ∧
    tau R r - max (r - R) 0 ≤ A + Real.log (max 1 (r / R)) ∧
    (r ≤ R → tau R r ≤ 40 * Real.exp (r - R))

/-- The size conditions used for one electron. -/
structure Fine (a u C5 A : ℝ) : Prop where
  sc : Sc a u
  C1 : 1 ≤ C5
  big : 10000000 * C5 ≤ u
  lg : 10000 ≤ Real.log a
  hA : A ≤ Real.log a
  hL : 48 * Real.log a ≤ Lam a
  am : 16 * mm a ≤ a
  hA0 : A0 a ≤ 1 / 10000000
  tau : TauA A

/-- The consequences of `Fine` used in linear arithmetic. -/
theorem Fine.facts {u : ℝ} (F : Fine a u C5 A) :
    0 < a ∧ R0 a = 3 * Real.log a ∧ 30000 ≤ R0 a ∧ 16 * R0 a ≤ Lam a ∧ 40 * Lam a ≤ mm a ∧
      16 * mm a ≤ a ∧ 0 < Lam a ∧ 10000000 ≤ mm a ∧ 10000000 ≤ Lam a := by
  have hR : R0 a = 3 * Real.log a := rfl
  have hlg := F.lg
  have hu : 10000000 ≤ u := le_trans (by have := F.C1; linarith) F.big
  have hL : 10000000 ≤ Lam a := by
    rw [F.sc.L]; exact hu.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hm : 40 * Lam a ≤ mm a := by
    rw [F.sc.L, F.sc.m, show u ^ 8 = u ^ 6 * u ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_trans (by linarith : (40 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num))
  refine ⟨F.sc.ha, hR, by rw [hR]; linarith, ?_, hm, F.am, by linarith, by linarith, hL⟩
  have := F.hL
  rw [hR]; linarith

/-- The unit vector towards the other nucleus. -/
theorem norm_axis (ha : 0 < a) (hc : ‖c - c'‖ = a) : ‖a⁻¹ • (c' - c)‖ = 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, norm_sub_rev, hc, inv_mul_cancel₀ ha.ne']

/-- The geometry of one electron: (5.2) and the direction `n`. -/
theorem Elec.geom {u : ℝ} (E : Elec a t c c' z y) (F : Fine a u C5 A) :
    0 < ‖y - c‖ ∧ ‖y - c‖ ≤ a ∧ a - ‖y - c‖ ≤ ‖y - c'‖ ∧
    (‖y - c‖ ≤ 8 * Lam a → mm a / 4 ≤ ⟪z - star a c y, a⁻¹ • (c' - c)⟫_ℝ) ∧
    (⟪z - star a c y, a⁻¹ • (c' - c)⟫_ℝ < mm a / 4 → mm a / 5 ≤ ‖y - c‖) ∧
    ‖‖y - c‖⁻¹ • (y - c) - a⁻¹ • (c' - c)‖ ≤ min 2 √(2 * Lam a / ‖y - c‖) ∧
    (8 * Lam a ≤ ‖y - c‖ → 7 / 8 ≤ ⟪‖y - c‖⁻¹ • (y - c), a⁻¹ • (c' - c)⟫_ℝ) := by
  obtain ⟨ha, _, _, _, hmL, ham, hL0, _, _⟩ := F.facts
  set e := a⁻¹ • (c' - c) with he
  have e1 : ‖e‖ = 1 := norm_axis ha E.hc
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 E.ne)
  set r := ‖y - c‖ with hr_def
  set R := ‖y - c'‖ with hR_def
  have hex : r + R - a ≤ Lam a := E.ex
  have hfar : mm a / 2 ≤ R := E.far
  have hra : r ≤ a := by linarith
  have htri : a - r ≤ R := by
    have h := norm_sub_le_norm_sub_add_norm_sub c y c'
    rw [E.hc, norm_sub_rev c y] at h
    linarith
  have hs : ⟪z - star a c y, e⟫_ℝ = ⟪z - c, e⟫_ℝ - ⟪star a c y - c, e⟫_ℝ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have hstar : |⟪star a c y - c, e⟫_ℝ| ≤ r := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e1, mul_one]
    exact star_dist a c y
  obtain ⟨s1, s2⟩ := abs_le.1 hstar
  have hz := E.hz
  rw [← he] at hz
  have hn : ‖r⁻¹ • (y - c)‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← hr_def, inv_mul_cancel₀ hr.ne']
  have hne : Lam a / 2 ≤ r → 1 - Lam a / r ≤ ⟪r⁻¹ • (y - c), e⟫_ℝ := by
    intro hr2
    have hR0 : 0 ≤ R := norm_nonneg _
    have hR2 : R ^ 2 = r ^ 2 - 2 * (a * ⟪y - c, e⟫_ℝ) + a ^ 2 := by
      have h1 : y - c' = (y - c) - a • e := by
        rw [he, smul_inv_smul₀ ha.ne']; abel
      rw [hR_def, h1, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ha.le, e1, mul_one]
    have h2 : R ^ 2 ≤ (a + Lam a - r) ^ 2 := pow_le_pow_left₀ hR0 (by linarith) 2
    have h3 : Lam a ^ 2 ≤ 2 * r * Lam a := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
    have h4 : 2 * r * Lam a ≤ 2 * a * Lam a :=
      mul_le_mul_of_nonneg_right (by linarith) hL0.le
    have key : a * (r - Lam a) ≤ a * ⟪y - c, e⟫_ℝ := by
      have h5 : 0 ≤ a * Lam a := mul_nonneg ha.le hL0.le
      nlinarith
    have key' := le_of_mul_le_mul_left key ha
    rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ hr, sub_mul, one_mul,
      div_mul_cancel₀ _ hr.ne']
    exact key'
  refine ⟨hr, hra, htri, fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩
  · rw [hs]; linarith
  · rw [hs] at h; linarith
  · refine le_min ((norm_sub_le _ _).trans (by rw [hn, e1]; norm_num)) ?_
    refine Real.le_sqrt_of_sq_le ?_
    rcases le_total (Lam a / 2) r with h | h
    · have h1 := hne h
      rw [norm_sub_sq_real, hn, e1]
      have h2 : 2 * Lam a / r = 2 * (Lam a / r) := by ring
      linarith
    · have h1 : ‖r⁻¹ • (y - c) - e‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hn, e1]; norm_num)
      have h2 : (4 : ℝ) ≤ 2 * Lam a / r := by
        rw [le_div_iff₀ hr]; linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_trans (by norm_num) h2)
  · have h1 := hne (by linarith)
    have h2 : Lam a / r ≤ 1 / 8 := by
      rw [div_le_iff₀ hr]; linarith
    linarith

/-- The smoothed position is far from the other nucleus, in the coordinate `ξ`. -/
theorem Elec.xi_low {u : ℝ} (E : Elec a t c c' z y) (F : Fine a u C5 A) :
    mm a / 2 ≤ xij c c' a (star a c y) ∧ star a c y ≠ c' := by
  obtain ⟨ha, _, hR, hRL, hmL, ham, hL0, hm7, _⟩ := F.facts
  obtain ⟨_, hra, htri, _⟩ := E.geom F
  have main : mm a / 2 ≤ xij c c' a (star a c y) := by
    rcases le_total (2 * R0 a) ‖y - c‖ with h | h
    · have es : star a c y = y := by
        have h1 := (B_high (by linarith) h).1
        unfold B0 at h1
        unfold star
        rw [h1, one_smul, add_sub_cancel]
      rw [es]
      have hex : ‖y - c‖ + ‖y - c'‖ - a ≤ Lam a := E.ex
      have hfar := E.far
      unfold xij
      linarith
    · have h1 : ‖star a c y - c‖ ≤ 2 * R0 a := (star_dist a c y).trans h
      have h2 := norm_sub_le_norm_sub_add_norm_sub c (star a c y) c'
      rw [E.hc, norm_sub_rev c (star a c y)] at h2
      unfold xij
      linarith
  refine ⟨main, fun h => ?_⟩
  rw [h] at main
  unfold xij at main
  rw [sub_self, norm_zero, norm_sub_rev c' c, E.hc] at main
  linarith

/-- `0 ≤ τ`, and `τ` differs from `(r - R₀)₊` by at most `2 log a`. -/
theorem tau_near {u r : ℝ} (F : Fine a u C5 A) (hr : 0 ≤ r) (hra : r ≤ a) :
    0 ≤ tau (R0 a) r ∧ max (r - R0 a) 0 - 2 * Real.log a ≤ tau (R0 a) r ∧
      tau (R0 a) r ≤ max (r - R0 a) 0 + 2 * Real.log a := by
  obtain ⟨ha, hR0, hR, _, _, ham, _, hm7, _⟩ := F.facts
  have hlg := F.lg
  obtain ⟨t0, tlo, thi, _⟩ := F.tau (R0 a) r (by linarith) hr
  have ha1 : 1 ≤ a := by linarith
  have hmax : max (r - R0 a) 0 ≤ a := max_le (by linarith) ha.le
  have hmax0 : 0 ≤ max (r - R0 a) 0 := le_max_right _ _
  have hcR : cR (R0 a) * max (r - R0 a) 0 ≤ 1 := by
    have h1 := (cR_bounds (R := R0 a) (by linarith)).2
    have h2 : Real.exp (-R0 a) = (a ^ 3)⁻¹ := by
      rw [Real.exp_neg, hR0, show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num,
        Real.exp_natCast_mul, Real.exp_log ha]
    rw [h2] at h1
    refine (mul_le_mul h1 hmax hmax0 (by positivity)).trans ?_
    have h3 : 8 ≤ a * a := by nlinarith
    have e : 8 * (a ^ 3)⁻¹ * a = 8 / (a * a) := by field_simp
    rw [e, div_le_one (by positivity)]
    exact h3
  have hlog : Real.log (max 1 (r / R0 a)) ≤ Real.log a := by
    refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ha1 ?_)
    rw [div_le_iff₀ (by linarith)]
    exact hra.trans (le_mul_of_one_le_right ha.le (by linarith))
  have hA := F.hA
  rw [neg_mul] at tlo
  exact ⟨t0, by linarith, by linarith⟩

/-- `τ_R` is `C²` away from `0`. -/
theorem contDiffAt_tau {R r : ℝ} (hR : 5 ≤ R) (hr : 0 < r) : ContDiffAt ℝ 2 (tau R) r := by
  refine contDiffAt_two (s := Set.Ioi (0 : ℝ)) isOpen_Ioi (f1 := tau1 R)
    (f2 := fun r => 2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R))
    (fun y hy => (tau_deriv hR hy).1) (fun y hy => (tau_deriv hR hy).2) ?_ hr
  have h1 : ContinuousOn (tau1 R) (Set.Ioi 0) := fun y hy =>
    (tau_deriv hR hy).2.continuousAt.continuousWithinAt
  have h2 : Continuous (wR R) := by unfold wR; fun_prop
  refine ((h1.const_mul 2).sub ((h1.const_mul 2).div continuousOn_id fun y hy =>
    ne_of_gt hy)).sub ?_
  exact ((h2.sub continuous_const).const_smul (2 : ℝ)).continuousOn

/-- The radial term `g(τ(|y - c|))`: gradient and drift minus half the Laplacian. -/
theorem radial_tau {R : ℝ} (hR : 5 ≤ R) (hy : y ≠ c) {k : ℝ → ℝ} {k' k'' : ℝ}
    (hk : ContDiffAt ℝ 2 k (tau R ‖y - c‖)) (d1 : deriv k (tau R ‖y - c‖) = k')
    (d2 : deriv (deriv k) (tau R ‖y - c‖) = k'') :
    ContDiffAt ℝ 2 (fun u => k (tau R ‖u - c‖)) y ∧
    gradient (fun u => k (tau R ‖u - c‖)) y
      = (k' * tau1 R ‖y - c‖) • (‖y - c‖⁻¹ • (y - c)) ∧
    ⟪‖y - c‖⁻¹ • (y - c), gradient (fun u => k (tau R ‖u - c‖)) y⟫_ℝ
        - 1 / 2 * Laplacian.laplacian (fun u => k (tau R ‖u - c‖)) y
      = k' * (wR R ‖y - c‖ - cR R) - 1 / 2 * k'' * tau1 R ‖y - c‖ ^ 2 := by
  have h0 : y - c ≠ 0 := sub_ne_zero.2 hy
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 h0
  have hn : ContDiffAt ℝ 2 (fun u : E3 => ‖u - c‖) y :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ h0
  have hg : ContDiffAt ℝ 2 (fun r => k (tau R r)) ‖y - c‖ :=
    hk.comp ‖y - c‖ (contDiffAt_tau hR hr)
  have hC : ContDiffAt ℝ 2 (fun u => k (tau R ‖u - c‖)) y :=
    ContDiffAt.comp (g := fun r => k (tau R r)) (f := fun u : E3 => ‖u - c‖) y hg hn
  have hder : HasDerivAt (fun r => k (tau R r)) (k' * tau1 R ‖y - c‖) ‖y - c‖ := by
    have h1 := (hk.differentiableAt (by simp)).hasDerivAt
    rw [d1] at h1
    exact h1.comp ‖y - c‖ (tau_deriv hR hr).1
  have hgrad : gradient (fun u => k (tau R ‖u - c‖)) y
      = (k' * tau1 R ‖y - c‖) • (‖y - c‖⁻¹ • (y - c)) := by
    rw [smul_smul]
    exact gradient_of (hasFDerivAt_radial (g := fun r => k (tau R r)) hy hder)
  refine ⟨hC, hgrad, ?_⟩
  have h := L3_tau hR hy hk
  rw [d1, d2] at h
  have hnn : ‖‖y - c‖⁻¹ • (y - c)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hsq : ‖gradient (fun u => k (tau R ‖u - c‖)) y‖ ^ 2 = (k' * tau1 R ‖y - c‖) ^ 2 := by
    rw [hgrad, norm_smul, hnn, mul_one, Real.norm_eq_abs, sq_abs]
  unfold L3 at h
  rw [hsq] at h
  linear_combination h

/-- The slab term `∫_{(z - y_*)·e}^a k_s'`. -/
theorem slab_facts (ha : 0 < a) (C5 : ℝ) (hy : y ≠ c) (e : E3) :
    let S := fun u => ∫ x in (⟪z - star a c u, e⟫_ℝ)..a, ks1 C5 a x
    let s := ⟪z - star a c y, e⟫_ℝ
    ContDiffAt ℝ 2 S y ∧ gradient S y = ks1 C5 a s • Pm a c y e ∧
    Laplacian.laplacian S y
      = ks1 C5 a s * lw a c e y - ks2 C5 a s * ‖Pm a c y e‖ ^ 2 := by
  intro S s
  set Φ : ℝ → ℝ := fun v => ∫ x in v..a, ks1 C5 a x with hΦ
  have hc := continuous_ks1 ha C5
  have d1 : ∀ v, HasDerivAt Φ (-ks1 C5 a v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have d2 : ∀ v, HasDerivAt (fun v => -ks1 C5 a v) (-ks2 C5 a v) v := fun v =>
    (hasDerivAt_ks1 ha C5 v).neg
  have hΦ2 : ∀ v, ContDiffAt ℝ 2 Φ v := fun v =>
    contDiffAt_two isOpen_univ (fun x _ => d1 x) (fun x _ => d2 x)
      (continuous_ks2 ha C5).neg.continuousOn (Set.mem_univ v)
  have e1 : deriv Φ = fun v => -ks1 C5 a v := funext fun v => (d1 v).deriv
  have e2 : deriv (deriv Φ) = fun v => -ks2 C5 a v := by
    rw [e1]; exact funext fun v => (d2 v).deriv
  set g : E3 → ℝ := fun u => ⟪z - c, e⟫_ℝ - wf a c e u with hg
  obtain ⟨w1, w2, w3⟩ := wf_facts (a := a) (e := e) hy
  have g1 : ContDiffAt ℝ 2 g y := contDiffAt_const.sub w1
  have g2 : gradient g y = -Pm a c y e := by
    refine gradient_of ?_
    have h := (w1.differentiableAt (by simp)).hasFDerivAt.const_sub ⟪z - c, e⟫_ℝ
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [neg_apply, ← inner_gradient_left, w2, innerSL_apply_apply, inner_neg_left]
  have g3 : Laplacian.laplacian g y = -lw a c e y := by
    have e3 : g = (fun _ => ⟪z - c, e⟫_ℝ) - wf a c e := rfl
    rw [e3, ContDiffAt.laplacian_sub contDiffAt_const w1, w3]
    have l0 : Laplacian.laplacian (fun _ : E3 => ⟪z - c, e⟫_ℝ) y = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      simp [iteratedFDeriv_const_of_ne]
    rw [l0, zero_sub]
  have hS : S = fun u => Φ (g u) := by
    funext u
    show Φ (⟪z - star a c u, e⟫_ℝ) = Φ (g u)
    rw [inner_star]
  have hgy : g y = s := by
    show g y = ⟪z - star a c y, e⟫_ℝ
    rw [inner_star]
  have h := comp_E3 (k := Φ) (g := g) (y := y) (hΦ2 _) g1
  rw [e2, e1] at h
  rw [hS]
  refine ⟨(hΦ2 _).comp y g1, ?_, ?_⟩
  · rw [h.1, g2, hgy, smul_neg, neg_smul, neg_neg]
  · rw [h.2, g2, g3, hgy, norm_neg]
    ring

/-- The part of the corrector of one electron: smoothness, gradient and `n·∇ - ½Δ`. -/
theorem K_facts (ha : 0 < a) (hR : 5 ≤ R0 a) (hRs : 5 ≤ Rs a) (hy : y ≠ c) (C5 : ℝ) :
    let r := ‖y - c‖
    let n := ‖y - c‖⁻¹ • (y - c)
    let e := a⁻¹ • (c' - c)
    let s := ⟪z - star a c y, e⟫_ℝ
    let τ := tau (R0 a) r
    let kt := kc1 C5 a τ * tau1 (R0 a) r + A0 a * tau1 (Rs a) r
    ContDiffAt ℝ 2 (Kone C5 a c c' z) y ∧
    gradient (Kone C5 a c c' z) y = kt • n + ks1 C5 a s • Pm a c y e ∧
    ⟪n, gradient (Kone C5 a c c' z) y⟫_ℝ - 1 / 2 * Laplacian.laplacian (Kone C5 a c c' z) y
      = (kc1 C5 a τ * (wR (R0 a) r - cR (R0 a))
          - 1 / 2 * (C5 * kr1 a (τ + R0 a)) * tau1 (R0 a) r ^ 2)
        + A0 a * (wR (Rs a) r - cR (Rs a))
        + (ks1 C5 a s * ⟪n, Pm a c y e⟫_ℝ - 1 / 2 * (ks1 C5 a s * lw a c e y)
          + 1 / 2 * (ks2 C5 a s * ‖Pm a c y e‖ ^ 2)) := by
  intro r n e s τ kt
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hR0 : 0 < R0 a := by linarith
  have hτ : -R0 a < tau (R0 a) ‖y - c‖ := by
    have h0 : tau (R0 a) 0 = 0 := intervalIntegral.integral_same
    have hmono : 0 ≤ tau (R0 a) ‖y - c‖ := by
      refine intervalIntegral.integral_nonneg hr.le fun q hq => ?_
      rcases eq_or_lt_of_le hq.1 with h | h
      · rw [← h]; simp [tau1]
      · exact (tau1_bounds hR h).1
    linarith
  obtain ⟨d1, d2⟩ := deriv_kc (C5 := C5) ha hR0 hτ
  obtain ⟨T1, T2, T3⟩ := radial_tau hR hy (contDiffAt_kc ha hR0 hτ) d1 d2
  have did : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun x => (hasDerivAt_id x).deriv
  obtain ⟨V1, V2, V3⟩ := radial_tau (c := c) (y := y) hRs hy (k := id) (k' := 1) (k'' := 0)
    contDiffAt_id (by rw [did]) (by rw [did]; simp)
  simp only [id_eq] at V1 V2 V3
  obtain ⟨S1, S2, S3⟩ := slab_facts (z := z) ha C5 hy e
  set T : E3 → ℝ := fun u => kc C5 a (tau (R0 a) ‖u - c‖) with hT
  set S : E3 → ℝ := fun u => ∫ x in (⟪z - star a c u, e⟫_ℝ)..a, ks1 C5 a x with hS
  set V : E3 → ℝ := fun u => tau (Rs a) ‖u - c‖ with hV
  have eK : Kone C5 a c c' z = (T + S) + (A0 a) • V := rfl
  have hTS : ContDiffAt ℝ 2 (T + S) y := T1.add S1
  have hAV : ContDiffAt ℝ 2 ((A0 a) • V) y := V1.const_smul (A0 a)
  have hC : ContDiffAt ℝ 2 (Kone C5 a c c' z) y := by rw [eK]; exact hTS.add hAV
  have hg : gradient (Kone C5 a c c' z) y
      = gradient T y + gradient S y + A0 a • gradient V y := by
    refine gradient_of ?_
    have h1 : ∀ f : E3 → ℝ, ContDiffAt ℝ 2 f y → HasFDerivAt f (innerSL ℝ (gradient f y)) y := by
      intro f hf
      have h := (hf.differentiableAt (by simp)).hasFDerivAt
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      rw [innerSL_apply_apply, inner_gradient_left]
    rw [eK, map_add, map_add, map_smul]
    exact ((h1 T T1).add (h1 S S1)).add ((h1 V V1).const_smul (A0 a))
  have hl : Laplacian.laplacian (Kone C5 a c c' z) y
      = Laplacian.laplacian T y + Laplacian.laplacian S y + A0 a * Laplacian.laplacian V y := by
    rw [eK, hTS.laplacian_add hAV, T1.laplacian_add S1,
      InnerProductSpace.laplacian_smul (A0 a) V1, smul_eq_mul]
  have T3' : ⟪n, gradient T y⟫_ℝ - 1 / 2 * Laplacian.laplacian T y
      = kc1 C5 a τ * (wR (R0 a) r - cR (R0 a))
        - 1 / 2 * (C5 * kr1 a (τ + R0 a)) * tau1 (R0 a) r ^ 2 := T3
  have V3' : ⟪n, gradient V y⟫_ℝ - 1 / 2 * Laplacian.laplacian V y
      = 1 * (wR (Rs a) r - cR (Rs a)) - 1 / 2 * 0 * tau1 (Rs a) r ^ 2 := V3
  have T2' : gradient T y = (kc1 C5 a τ * tau1 (R0 a) r) • n := T2
  have V2' : gradient V y = (1 * tau1 (Rs a) r) • n := V2
  refine ⟨hC, ?_, ?_⟩
  · rw [hg, T2', S2, V2', one_mul]
    show _ = (kc1 C5 a τ * tau1 (R0 a) r + A0 a * tau1 (Rs a) r) • n
        + ks1 C5 a s • Pm a c y e
    rw [add_smul, mul_smul (A0 a)]
    abel
  · rw [hg, hl, inner_add_right, inner_add_right, real_inner_smul_right]
    have S2' : ⟪n, gradient S y⟫_ℝ = ks1 C5 a s * ⟪n, Pm a c y e⟫_ℝ := by
      rw [S2, real_inner_smul_right]
    have S3' : Laplacian.laplacian S y
        = ks1 C5 a s * lw a c e y - ks2 C5 a s * ‖Pm a c y e‖ ^ 2 := S3
    rw [S2', S3']
    linear_combination T3' + A0 a * V3'

/-- The attraction part after smoothing: smoothness and size of the gradient. -/
theorem attr_star {u : ℝ} (E : Elec a t c c' z y) (F : Fine a u C5 A) :
    ContDiffAt ℝ 2 (fun w => Real.log (1 + xij c c' a (star a c w))) y ∧
    ‖gradient (fun w => Real.log (1 + xij c c' a (star a c w))) y‖
      ≤ if ‖y - c‖ ≤ R0 a then 0 else 20 / mm a := by
  obtain ⟨ha, _, hR, _, _, _, hL0, hm7, _⟩ := F.facts
  obtain ⟨hxi, hc'⟩ := E.xi_low F
  have hR0 : 0 < R0 a := by linarith
  have h0 : y - c ≠ 0 := sub_ne_zero.2 E.ne
  have hn : ContDiffAt ℝ 2 (fun w : E3 => ‖w - c‖) y :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ h0
  have hB : ContDiffAt ℝ 2 (fun w => B0 a ‖w - c‖) y :=
    ContDiffAt.comp (g := B0 a) (f := fun w : E3 => ‖w - c‖) y (contDiff_B0 a).contDiffAt hn
  have hstar : ContDiffAt ℝ 2 (star a c) y := by
    have e : star a c = fun w => c + B0 a ‖w - c‖ • (w - c) := rfl
    rw [e]
    exact contDiffAt_const.add (hB.smul (contDiffAt_id.sub contDiffAt_const))
  have own : (fun w => ‖star a c w - c‖) = fun w => B0 a ‖w - c‖ * ‖w - c‖ := by
    funext w
    have e : star a c w - c = B0 a ‖w - c‖ • (w - c) := by
      unfold star B0; rw [add_sub_cancel_left]
    rw [e, norm_smul, Real.norm_of_nonneg (show 0 ≤ B0 a ‖w - c‖ from (sig_bounds _).1)]
  have hown : ContDiffAt ℝ 2 (fun w => ‖star a c w - c‖) y := by
    rw [own]; exact hB.mul hn
  have hoth : ContDiffAt ℝ 2 (fun w => ‖star a c w - c'‖) y :=
    (hstar.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hc')
  have hx : ContDiffAt ℝ 2 (fun w => 1 + xij c c' a (star a c w)) y :=
    contDiffAt_const.add ((hoth.sub hown).add contDiffAt_const)
  have hp : 0 < 1 + xij c c' a (star a c y) := by linarith
  have hC : ContDiffAt ℝ 2 (fun w => Real.log (1 + xij c c' a (star a c w))) y := hx.log hp.ne'
  refine ⟨hC, ?_⟩
  set G := fun w => Real.log (1 + xij c c' a (star a c w)) with hG
  have hGd : DifferentiableAt ℝ G y := hC.differentiableAt (by simp)
  have eg : ‖gradient G y‖ = ‖fderiv ℝ G y‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  rw [eg]
  split_ifs with h
  · -- below `R₀` the smoothed position has no derivative
    have hs0 : Pm a c y = 0 := ContinuousLinearMap.ext fun v => by
      rw [Pm_low hR0 h]; rfl
    have hs := hasFDerivAt_star (a := a) E.ne
    rw [hs0] at hs
    have esy : star a c y = c := by
      have h1 := (B_low hR0 h).1
      unfold B0 at h1
      unfold star; rw [h1, zero_smul, add_zero]
    have hG0 : HasFDerivAt G (0 : E3 →L[ℝ] ℝ) y := by
      have hbig : (fun w => G w - G y) =O[𝓝 y] fun w => star a c w - star a c y := by
        refine Asymptotics.IsBigO.of_bound 4 ?_
        have hnear : ∀ᶠ w in 𝓝 y, ‖star a c w - c‖ < 1 := by
          have hcont : ContinuousAt (fun w => ‖star a c w - c‖) y :=
            (hstar.continuousAt.sub continuousAt_const).norm
          refine hcont.eventually_lt_const ?_
          show ‖star a c y - c‖ < 1
          rw [esy, sub_self, norm_zero]; exact one_pos
        filter_upwards [hnear] with w hw
        have low : ∀ v : E3, ‖v - c‖ < 1 → 1 ≤ 1 + xij c c' a v := by
          intro v _
          have h2 := norm_sub_le_norm_sub_add_norm_sub c v c'
          rw [E.hc, norm_sub_rev c v] at h2
          unfold xij; linarith
        have p1 := low _ hw
        have p2 := low (star a c y) (by rw [esy, sub_self, norm_zero]; exact one_pos)
        have lip : |xij c c' a (star a c w) - xij c c' a (star a c y)|
            ≤ 2 * ‖star a c w - star a c y‖ := by
          have h2 := abs_norm_sub_norm_le (star a c w - c') (star a c y - c')
          have h3 := abs_norm_sub_norm_le (star a c w - c) (star a c y - c)
          rw [sub_sub_sub_cancel_right] at h2 h3
          have e : xij c c' a (star a c w) - xij c c' a (star a c y)
              = (‖star a c w - c'‖ - ‖star a c y - c'‖)
                - (‖star a c w - c‖ - ‖star a c y - c‖) := by unfold xij; ring
          rw [e, two_mul]
          exact (abs_sub _ _).trans (add_le_add h2 h3)
        have loglip : ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → |Real.log X - Real.log Y| ≤ |X - Y| := by
          have one : ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → Real.log X - Real.log Y ≤ |X - Y| := by
            intro X Y hX hY
            have hX0 : 0 < X := by linarith
            have hY0 : 0 < Y := by linarith
            rw [← Real.log_div hX0.ne' hY0.ne']
            refine (Real.log_le_sub_one_of_pos (div_pos hX0 hY0)).trans ?_
            rw [div_sub_one hY0.ne', div_le_iff₀ hY0]
            exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hY)
          intro X Y hX hY
          refine abs_le.2 ⟨?_, one X Y hX hY⟩
          have := one Y X hY hX
          rw [abs_sub_comm] at this
          linarith
        rw [Real.norm_eq_abs]
        refine (loglip _ _ p1 p2).trans ?_
        rw [add_sub_add_left_eq_sub]
        refine lip.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
      have ho : (fun w => star a c w - star a c y) =o[𝓝 y] fun w => w - y := by
        have := hasFDerivAt_iff_isLittleO.1 hs
        simpa using this
      rw [hasFDerivAt_iff_isLittleO]
      simpa using hbig.trans_isLittleO ho
    rw [hG0.fderiv, norm_zero]
  · have hsy : star a c y ≠ c := by
      intro hcon
      have e : star a c y - c = B0 a ‖y - c‖ • (y - c) := by
        unfold star B0; rw [add_sub_cancel_left]
      rw [hcon, sub_self] at e
      have hpos : 0 < B0 a ‖y - c‖ := by
        refine sig_pos ?_
        rw [sub_pos, one_lt_div hR0]
        exact not_le.1 h
      rcases smul_eq_zero.1 e.symm with h1 | h1
      · exact hpos.ne' h1
      · exact h0 h1
    set X := fun v => Real.log (1 + xij c c' a v) with hX
    have hXd : DifferentiableAt ℝ (xij c c' a) (star a c y) := by
      refine (DifferentiableAt.sub ?_ ?_).add_const a
      · exact (differentiableAt_id.sub_const c').norm ℝ (sub_ne_zero.2 hc')
      · exact (differentiableAt_id.sub_const c).norm ℝ (sub_ne_zero.2 hsy)
    have hL : LipschitzWith 2 (xij c c' a) := by
      refine LipschitzWith.of_dist_le_mul fun u v => ?_
      rw [Real.dist_eq, dist_eq_norm]
      have h2 := abs_norm_sub_norm_le (u - c') (v - c')
      have h3 := abs_norm_sub_norm_le (u - c) (v - c)
      rw [sub_sub_sub_cancel_right] at h2 h3
      have e : xij c c' a u - xij c c' a v
          = (‖u - c'‖ - ‖v - c'‖) - (‖u - c‖ - ‖v - c‖) := by unfold xij; ring
      rw [e, show ((2 : NNReal) : ℝ) * ‖u - v‖ = ‖u - v‖ + ‖u - v‖ by push_cast; ring]
      exact (abs_sub _ _).trans (add_le_add h2 h3)
    have hXf := (hXd.hasFDerivAt.const_add 1).log hp.ne'
    have hXn : ‖(1 + xij c c' a (star a c y))⁻¹ • fderiv ℝ (xij c c' a) (star a c y)‖
        ≤ 4 / mm a := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_eq_div]
      have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := star a c y) hL
      refine (div_le_div₀ (by norm_num) (h1.trans (le_of_eq (by norm_num : ((2 : NNReal) : ℝ) = 2)))
        (show 0 < mm a / 2 by linarith) (by linarith)).trans (le_of_eq ?_)
      field_simp
      ring
    have hcomp : HasFDerivAt G (((1 + xij c c' a (star a c y))⁻¹
        • fderiv ℝ (xij c c' a) (star a c y)).comp (Pm a c y)) y :=
      hXf.comp y (hasFDerivAt_star E.ne)
    rw [hcomp.fderiv]
    have hPm : ‖Pm a c y‖ ≤ 5 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => Pm_norm (by linarith) v
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hXn hPm (norm_nonneg _) (div_nonneg (by norm_num) (by linarith))).trans
      (le_of_eq (by ring))

/-- The part of `h` of one electron: smoothness and the form of its gradient. -/
theorem H_facts {u : ℝ} (E : Elec a t c c' z y) (F : Fine a u C5 A) :
    let r := ‖y - c‖
    let n := ‖y - c‖⁻¹ • (y - c)
    let e := a⁻¹ • (c' - c)
    let d := z - star a c y
    ContDiffAt ℝ 2 (Hone a c c' z t) y ∧
    ∃ gA : E3, ‖gA‖ ≤ (if r ≤ R0 a then 0 else 20 / mm a) ∧
      gradient (Hone a c c' z t) y
        = -(L1 (‖d‖ + ⟪d, e⟫_ℝ) • Pm a c y (‖d‖⁻¹ • d + e)) - gA
          + (k1 a t (tau (R0 a) r) * tau1 (R0 a) r) • n := by
  intro r n e d
  obtain ⟨ha, _, hR, _, _, _, hL0, hm7, _⟩ := F.facts
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 E.ne)
  have h5 : 5 ≤ R0 a := by linarith
  have e1 : ‖e‖ = 1 := norm_axis ha E.hc
  have hd : d ≠ 0 := E.hd
  obtain ⟨g1, _⟩ := gE_facts e1 hd
  have gC : ContDiffAt ℝ 2 (fun d => Real.log (frep (‖d‖ + ⟪d, e⟫_ℝ))) d := (frep_E3 e1 hd).1
  have h0 : y - c ≠ 0 := sub_ne_zero.2 E.ne
  have hn : ContDiffAt ℝ 2 (fun w : E3 => ‖w - c‖) y :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ h0
  have hstar : ContDiffAt ℝ 2 (star a c) y := by
    have e' : star a c = fun w => c + B0 a ‖w - c‖ • (w - c) := rfl
    rw [e']
    exact contDiffAt_const.add ((ContDiffAt.comp (g := B0 a) (f := fun w : E3 => ‖w - c‖) y
      (contDiff_B0 a).contDiffAt hn).smul (contDiffAt_id.sub contDiffAt_const))
  set P := fun w => Real.log (frep (‖z - star a c w‖ + ⟪z - star a c w, e⟫_ℝ)) with hP
  have PC : ContDiffAt ℝ 2 P y :=
    ContDiffAt.comp (g := fun d => Real.log (frep (‖d‖ + ⟪d, e⟫_ℝ)))
      (f := fun w => z - star a c w) y gC (contDiffAt_const.sub hstar)
  obtain ⟨AC, An⟩ := attr_star E F
  set Q := fun w => Real.log (1 + xij c c' a (star a c w)) with hQ
  have hqa : |tau (R0 a) ‖y - c‖ - t| < a := lt_of_le_of_lt E.hq (by linarith)
  set W := fun w => Fpq a (tau (R0 a) ‖w - c‖) t with hW
  obtain ⟨W1, W2, _⟩ := radial_tau (c := c) (y := y) h5 E.ne (k := fun x => Fpq a x t)
    (k' := k1 a t (tau (R0 a) ‖y - c‖))
    (k'' := deriv (deriv fun x => Fpq a x t) (tau (R0 a) ‖y - c‖))
    (contDiffAt_Fpq ha hqa) (hasDerivAt_Fpq ha hqa).deriv rfl
  have eH : Hone a c c' z t = fun w => P w - Q w + W w := rfl
  refine ⟨by rw [eH]; exact (PC.sub AC).add W1, gradient Q y, An, ?_⟩
  have hPg : HasFDerivAt P
      (innerSL ℝ (-(L1 (‖d‖ + ⟪d, e⟫_ℝ) • Pm a c y (‖d‖⁻¹ • d + e)))) y := by
    have h := g1.comp y ((hasFDerivAt_star (a := a) E.ne).const_sub z)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_neg_right, inner_neg_left, real_inner_smul_left, real_inner_smul_left, Pm_sym]
  have h1 : ∀ f : E3 → ℝ, ContDiffAt ℝ 2 f y → HasFDerivAt f (innerSL ℝ (gradient f y)) y := by
    intro f hf
    have h := (hf.differentiableAt (by simp)).hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [innerSL_apply_apply, inner_gradient_left]
  have W2' : gradient W y = (k1 a t (tau (R0 a) r) * tau1 (R0 a) r) • n := W2
  rw [← W2', eH]
  refine gradient_of ?_
  rw [map_add, map_sub]
  exact (hPg.sub (h1 Q AC)).add (h1 W W1)

end Results.Exchange.Cor
