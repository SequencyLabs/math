module

public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Stub.G3

/-!
# The moments of the area (node S4 of Theorem G, first part)

`A_δ(λ) = (1/3π) ∫ (τ e^{-τ} - δ τ - λ)₊^{3/2} τ^{-2} dτ` over the half line (`aa_half`), so
`∫ L^n A_δ(L²) dL` is a Beta integral times `∫ τ^{n/2} (e^{-τ} - δ)₊^{n/2+2} dτ` (`moment`), a Gamma
integral up to the shift.  The main theorem is `moment_area`.  The tools `beta_real`, `swap_pos`,
`swap`, `ftc`, `gam` are used again in `MomentSecond.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G7

/-! ### Beta integrals -/

/-- The Beta integral over the reals. -/
theorem beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
        Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hc := Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc
  have e : ∀ x ∈ Ioo (0 : ℝ) 1, (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
      ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := fun x hx => by
    push_cast [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.2 hx.2.le)]
    rfl
  have hc' := (integrableOn_congr_fun e measurableSet_Ioo).1 hc
  refine ⟨by simpa using hc'.re, ?_⟩
  have h1 : Complex.betaIntegral a b =
      ((∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo e]
    exact integral_ofReal
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a) (t := b) (by simpa) (by simpa)
  rw [h1, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h2
  have h3 := Real.Gamma_pos_of_pos (add_pos ha hb)
  rw [eq_div_iff h3.ne', mul_comm]
  exact_mod_cast h2.symm

/-- `∫₀¹ uⁿ (1-u²)^r du`. -/
noncomputable def bet (n : ℕ) (r : ℝ) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (r + 1) /
    Real.Gamma (((n : ℝ) + 1) / 2 + (r + 1)) / 2

theorem int_unit (n : ℕ) {r : ℝ} (hr : -1 < r) (hr0 : r ≠ 0) :
    IntegrableOn (fun u : ℝ => u ^ n * max 0 (1 - u ^ 2) ^ r) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u ^ n * max 0 (1 - u ^ 2) ^ r = bet n r := by
  obtain ⟨b1, b2⟩ := beta_real (a := ((n : ℝ) + 1) / 2) (b := r + 1) (by positivity) (by linarith)
  set g : ℝ → ℝ := fun v => v ^ (((n : ℝ) + 1) / 2 - 1) * max 0 (1 - v) ^ r with hg
  have e1 : EqOn (fun x : ℝ => x ^ (((n : ℝ) + 1) / 2 - 1) * (1 - x) ^ (r + 1 - 1)) g (Ioo 0 1) :=
    fun x hx => by
      simp only [hg, add_sub_cancel_right]
      rw [max_eq_right (sub_nonneg.2 hx.2.le)]
  have e2 : ∀ x ∈ Ioi (0 : ℝ) \ Ioo 0 1, g x = 0 := fun x hx => by
    have : 1 ≤ x := not_lt.1 fun h => hx.2 ⟨hx.1, h⟩
    simp only [hg]
    rw [max_eq_left (by linarith), Real.zero_rpow hr0, mul_zero]
  have g1 : IntegrableOn g (Ioi 0) :=
    ((integrableOn_congr_fun e1 measurableSet_Ioo).1 b1).of_forall_sdiff_eq_zero
      measurableSet_Ioi e2
  have g2 : ∫ v in Ioi (0 : ℝ), g v = 2 * bet n r := by
    have h1 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) measurableSet_Ioi
      (fun x hx => hx.1 : Ioo (0 : ℝ) 1 ⊆ Ioi 0) e2
    rw [h1, ← setIntegral_congr_fun measurableSet_Ioo e1, b2, bet]
    ring
  have e3 : EqOn (fun x : ℝ => (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)))
      (fun u : ℝ => 2 * (u ^ n * max 0 (1 - u ^ 2) ^ r)) (Ioi 0) := fun x hx => by
    have hx : 0 < x := hx
    simp only [hg, smul_eq_mul]
    rw [← Real.rpow_mul hx.le, abs_two, Real.rpow_two,
      show (2 : ℝ) * (((n : ℝ) + 1) / 2 - 1) = n - 1 by ring, ← Real.rpow_natCast x n,
      show (n : ℝ) = (2 - 1) + (n - 1) by ring, Real.rpow_add hx]
    ring_nf
  have h1 := (integrableOn_Ioi_comp_rpow_iff g two_ne_zero).2 g1
  have h2 := integral_comp_rpow_Ioi g two_ne_zero
  rw [setIntegral_congr_fun measurableSet_Ioi e3, g2, integral_const_mul] at h2
  rw [integrableOn_congr_fun e3 measurableSet_Ioi] at h1
  refine ⟨?_, by linarith⟩
  have := h1.const_mul (1 / 2)
  exact this.congr (ae_of_all _ fun x => by ring)

/-- `g₊^e`, with the value `0` for `g ≤ 0` and every exponent. -/
noncomputable def pw (g e : ℝ) : ℝ := if 0 < g then g ^ e else 0

theorem pw_nonneg (g e : ℝ) : 0 ≤ pw g e := by
  unfold pw; split_ifs <;> positivity

theorem int_scaled (n : ℕ) {r : ℝ} (hr : -1 < r) (hr0 : r ≠ 0) (g : ℝ) :
    IntegrableOn (fun L : ℝ => L ^ n * max 0 (g - L ^ 2) ^ r) (Ioi 0) ∧
      ∫ L in Ioi (0 : ℝ), L ^ n * max 0 (g - L ^ 2) ^ r =
        bet n r * pw g (((n : ℝ) + 1) / 2 + r) := by
  by_cases h : 0 < g
  · obtain ⟨h1, h2⟩ := int_unit n hr hr0
    have hs : 0 < √g := Real.sqrt_pos.2 h
    have hc : 0 < (√g)⁻¹ := inv_pos.2 hs
    have e : EqOn (fun L : ℝ => L ^ n * max 0 (g - L ^ 2) ^ r)
        (fun L => g ^ ((n : ℝ) / 2 + r) *
          (((√g)⁻¹ * L) ^ n * max 0 (1 - ((√g)⁻¹ * L) ^ 2) ^ r)) (Ioi 0) := fun L _ => by
      have a1 : max 0 (g - L ^ 2) = g * max 0 (1 - ((√g)⁻¹ * L) ^ 2) := by
        rw [mul_max_of_nonneg _ _ h.le, mul_zero, mul_pow, inv_pow, Real.sq_sqrt h.le]
        field_simp
      have a2 : g ^ ((n : ℝ) / 2 + r) = √g ^ n * g ^ r := by
        rw [Real.rpow_add h, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
        congr 2; ring
      simp only
      rw [a1, a2, Real.mul_rpow h.le (le_max_left _ _), mul_pow (√g)⁻¹ L n, inv_pow]
      have : √g ^ n ≠ 0 := by positivity
      field_simp
    have k1 := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => u ^ n * max 0 (1 - u ^ 2) ^ r) 0 hc).2 (by rwa [mul_zero])
    have k2 := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ n * max 0 (1 - u ^ 2) ^ r) 0 hc
    rw [mul_zero, h2, inv_inv, smul_eq_mul] at k2
    refine ⟨(integrableOn_congr_fun e measurableSet_Ioi).2 (k1.const_mul _), ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, k2, pw, ite_eq_left h,
      show ((n : ℝ) + 1) / 2 + r = (n : ℝ) / 2 + r + 1 / 2 by ring, Real.rpow_add h _ (1 / 2),
      Real.sqrt_eq_rpow]
    ring
  · have e : EqOn (fun L : ℝ => L ^ n * max 0 (g - L ^ 2) ^ r) (fun _ => 0) (Ioi 0) :=
      fun L _ => by
        simp only
        rw [max_eq_left (by nlinarith [sq_nonneg L]), Real.zero_rpow hr0, mul_zero]
    refine ⟨(integrableOn_congr_fun e measurableSet_Ioi).2 integrableOn_zero, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_zero, pw, ite_eq_right h, mul_zero]

/-! ### Exchange of the integrals -/

/-- Tonelli for nonnegative functions with a known inner integral. -/
theorem swap_pos {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {f : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν))
    (h0 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ f x y)
    (h : ∀ᵐ y ∂ν, Integrable (fun x => f x y) μ ∧ ∫ x, f x y ∂μ = F y) (hF : Integrable F ν) :
    Integrable (Function.uncurry f) (μ.prod ν) ∧ ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, F y ∂ν := by
  have h1 : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_prod_iff' hf).2 ⟨h.mono fun y hy => hy.1, hF.congr ?_⟩
    filter_upwards [h, h0] with y hy hy0
    rw [← hy.2]
    refine integral_congr_ae (hy0.mono fun x hx => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg hx]
  refine ⟨h1, ?_⟩
  rw [integral_integral_swap h1]
  exact integral_congr_ae (h.mono fun y hy => hy.2)

theorem swap (n : ℕ) {r : ℝ} (hr : -1 < r) (hr0 : r ≠ 0) {w g : ℝ → ℝ} (hw : Measurable w)
    (hg : Measurable g) (h0 : ∀ τ > 0, 0 ≤ w τ)
    (hi : IntegrableOn (fun τ => w τ * pw (g τ) (((n : ℝ) + 1) / 2 + r)) (Ioi 0)) :
    Integrable (Function.uncurry fun L τ => L ^ n * (w τ * max 0 (g τ - L ^ 2) ^ r))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ∧
    ∫ L in Ioi (0 : ℝ), L ^ n * ∫ τ in Ioi (0 : ℝ), w τ * max 0 (g τ - L ^ 2) ^ r =
      bet n r * ∫ τ in Ioi (0 : ℝ), w τ * pw (g τ) (((n : ℝ) + 1) / 2 + r) := by
  have hm : Measurable (Function.uncurry fun L τ : ℝ =>
      L ^ n * (w τ * max 0 (g τ - L ^ 2) ^ r)) := by
    unfold Function.uncurry
    fun_prop
  have H := swap_pos (μ := volume.restrict (Ioi 0)) (ν := volume.restrict (Ioi 0))
    hm.aestronglyMeasurable
    (F := fun τ => bet n r * (w τ * pw (g τ) (((n : ℝ) + 1) / 2 + r)))
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun τ hτ =>
      (ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun L hL => by
        have := h0 τ hτ
        have hL : 0 < L := hL
        positivity)
    (ae_of_all _ fun τ => by
      obtain ⟨h1, h2⟩ := int_scaled n hr hr0 (g τ)
      refine ⟨(h1.const_mul (w τ)).congr (ae_of_all _ fun L => by ring), ?_⟩
      rw [mul_left_comm, ← h2, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun L => by ring))
    (hi.const_mul _)
  refine ⟨H.1, ?_⟩
  rw [← integral_const_mul, ← H.2]
  exact integral_congr_ae (ae_of_all _ fun L => (integral_const_mul _ _).symm)

/-! ### Elementary integrals -/

/-- The fundamental theorem of calculus for a nonnegative function that vanishes after `c`. -/
theorem ftc {h H : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) (hH : ContinuousOn H (Icc a c))
    (hd : ∀ x ∈ Ioo a c, HasDerivAt H (h x) x) (h0 : ∀ x ∈ Ioo a c, 0 ≤ h x)
    (h1 : ∀ x ∈ Ioi c, h x = 0) :
    IntegrableOn h (Ioi a) ∧ ∫ x in Ioi a, h x = H c - H a := by
  have i1 := intervalIntegral.integrableOn_deriv_of_nonneg hH hd h0
  have e2 : ∀ x ∈ Ioi a \ Ioc a c, h x = 0 := fun x hx =>
    h1 x (not_le.1 fun h => hx.2 ⟨hx.1, h⟩)
  refine ⟨i1.of_forall_sdiff_eq_zero measurableSet_Ioi e2, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) measurableSet_Ioi
    (fun x hx => hx.1 : Ioc a c ⊆ Ioi a) e2, ← intervalIntegral.integral_of_le hac]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hH hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac).2 i1)

/-- The integral over the energy. -/
theorem int_energy {τ : ℝ} (hτ : 0 < τ) (b δ : ℝ) :
    IntegrableOn (fun κ => √(b - κ * τ)) (Ioi δ) ∧
      ∫ κ in Ioi δ, √(b - κ * τ) = 2 / (3 * τ) * max 0 (b - δ * τ) ^ (3 / 2 : ℝ) := by
  rcases le_total δ (b / τ) with h | h
  · have hd : ∀ κ ∈ Ioo δ (b / τ),
        HasDerivAt (fun κ => -(2 / (3 * τ)) * (b - κ * τ) ^ (3 / 2 : ℝ)) √(b - κ * τ) κ := by
      intro κ hκ
      have h1 : 0 < b - κ * τ := by have := (lt_div_iff₀ hτ).1 hκ.2; linarith
      have h2 := ((((hasDerivAt_id κ).mul_const τ).const_sub b).rpow_const (p := 3 / 2)
        (Or.inl h1.ne')).const_mul (-(2 / (3 * τ)))
      refine h2.congr_deriv ?_
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      simp only [id]
      field_simp
    obtain ⟨h1, h2⟩ := ftc h (Continuous.continuousOn (by
      exact continuous_const.mul
        (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num))))
      hd (fun _ _ => Real.sqrt_nonneg _) (fun κ hκ => Real.sqrt_eq_zero_of_nonpos (by
        have := (div_lt_iff₀ hτ).1 hκ; linarith))
    refine ⟨h1, h2.trans ?_⟩
    have h3 : 0 ≤ b - δ * τ := by have := (le_div_iff₀ hτ).1 h; linarith
    rw [max_eq_right h3, div_mul_cancel₀ _ hτ.ne', sub_self, Real.zero_rpow (by norm_num)]
    ring
  · have h3 : b - δ * τ ≤ 0 := by have := (div_le_iff₀ hτ).1 h; linarith
    have e : EqOn (fun κ => √(b - κ * τ)) (fun _ => 0) (Ioi δ) := fun κ hκ =>
      Real.sqrt_eq_zero_of_nonpos (by nlinarith [show δ < κ from hκ])
    refine ⟨(integrableOn_congr_fun e measurableSet_Ioi).2 integrableOn_zero, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_zero, max_eq_left h3,
      Real.zero_rpow (by norm_num), mul_zero]

theorem gam {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ => τ ^ (a - 1) * Real.exp (-(r * τ))) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), τ ^ (a - 1) * Real.exp (-(r * τ)) = (1 / r) ^ a * Real.Gamma a := by
  refine ⟨?_, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr⟩
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (by linarith) one_pos hr).congr
    (ae_of_all _ fun τ => ?_)
  simp only [Real.rpow_one, neg_mul]

/-- Substitution `τ = e^{2y}`. -/
theorem half_int (f : ℝ → ℝ) :
    ∫ y : ℝ, f (Real.exp (2 * y)) = 1 / 2 * ∫ τ in Ioi (0 : ℝ), f τ / τ := by
  rw [Measure.integral_comp_mul_left (fun y => f (Real.exp y)) 2, ← integral_comp_exp]
  simp only [smul_eq_mul]
  congr 1
  · norm_num
  · exact integral_congr_ae (ae_of_all _ fun y => by
      have := (Real.exp_pos y).ne'
      field_simp)

/-! ### The action as an integral over the half line -/

/-- `τ (e^{-τ} - κ)`. -/
noncomputable def ga (κ τ : ℝ) : ℝ := τ * (Real.exp (-τ) - κ)

theorem measurable_ga (κ : ℝ) : Measurable (ga κ) := by unfold ga; fun_prop

theorem ga_le_zero {κ lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 < τ) (h : kmax lam ≤ κ) :
    ga κ τ - lam ≤ 0 := by
  have := kmax_facts.2.2.2.1 lam κ τ hl hτ h
  unfold ga
  linarith

theorem integrable_sqrt {κ lam : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ lam) :
    (∀ τ ∈ Ioi (0 : ℝ), ‖√(ga κ τ - lam) / τ‖ ≤ τ ^ (1 / 2 - 1 : ℝ) * Real.exp (-(1 / 2 * τ))) := by
  intro τ hτ
  have hτ : 0 < τ := hτ
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ga κ τ - lam ≤ τ * Real.exp (-τ) := by unfold ga; nlinarith
  calc √(ga κ τ - lam) / τ ≤ √(τ * Real.exp (-τ)) / τ := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul hτ.le, ← Real.exp_half, Real.rpow_sub_one hτ.ne', Real.sqrt_eq_rpow]
      ring_nf

theorem act_half {κ lam : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ lam) (h0 : 0 < κ + lam) (h : κ < kmax lam) :
    act κ lam = 1 / (2 * Real.pi) * ∫ τ in Ioi (0 : ℝ), √(ga κ τ - lam) / τ := by
  have key : ∀ lam > 0, κ < kmax lam →
      act κ lam = 1 / (2 * Real.pi) * ∫ τ in Ioi (0 : ℝ), √(ga κ τ - lam) / τ := by
    intro lam hl h
    rw [act_real hκ hl h, half_int fun τ => √(τ * (Real.exp (-τ) - κ) - lam)]
    unfold ga
    ring
  rcases hl.eq_or_lt with rfl | hl
  · have hκ0 : 0 < κ := by simpa using h0
    have hκ1 : κ < 1 := by rwa [kmax_facts.1] at h
    have t1 : Tendsto (fun lam => act κ lam) (𝓝[>] 0) (𝓝 (act κ 0)) := by
      have h1 := per_cont 0 0 1 (κ, 0) ⟨hκ, by linarith, le_rfl, zero_le_one, h0⟩
      have h2 : Tendsto (fun lam : ℝ => (κ, lam)) (𝓝[>] 0)
          (𝓝[{q | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ 0 < q.1 + q.2}] (κ, 0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
          exact ⟨hκ, by linarith, hx.1.le, hx.2.le, by linarith [hx.1]⟩
      have h3 : Tendsto (fun lam : ℝ => √lam / 2) (𝓝[>] 0) (𝓝 (√0 / 2)) :=
        (Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simp only [act_eq]
      exact (h1.tendsto.comp h2).neg.sub h3
    have t2 : Tendsto (fun lam => ∫ τ in Ioi (0 : ℝ), √(ga κ τ - lam) / τ) (𝓝[>] 0)
        (𝓝 (∫ τ in Ioi (0 : ℝ), √(ga κ τ - 0) / τ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun τ => τ ^ (1 / 2 - 1 : ℝ) * Real.exp (-(1 / 2 * τ))) ?_ ?_
        (gam (by norm_num) (by norm_num)).1 ?_
      · refine Eventually.of_forall fun lam => Measurable.aestronglyMeasurable ?_
        have := measurable_ga κ
        fun_prop
      · filter_upwards [self_mem_nhdsWithin] with lam hl
        exact (ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ (integrable_sqrt hκ (le_of_lt hl)))
      · refine ae_of_all _ fun τ => ?_
        exact (Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 ((t2.const_mul (1 / (2 * Real.pi))).congr' ?_)
    have h4 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), κ < kmax lam :=
      ((kmax_continuousOn 0 self_mem_Ici).mono Ioi_subset_Ici_self).eventually_const_lt h
    filter_upwards [h4, self_mem_nhdsWithin] with lam h5 h6
    exact (key lam h6 h5).symm
  · exact key lam hl h

/-! ### The area as an integral over the half line -/

theorem area_dom {δ lam : ℝ} (hδ : 0 ≤ δ) (hl : 0 ≤ lam) :
    IntegrableOn (fun τ => max 0 (ga δ τ - lam) ^ (3 / 2 : ℝ) / τ ^ 2) (Ioi 0) := by
  refine Integrable.mono' (gam (a := 1 / 2) (r := 3 / 2) (by norm_num) (by norm_num)).1
    (Measurable.aestronglyMeasurable (by have := measurable_ga δ; fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_))
  have hτ : 0 < τ := hτ
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : max 0 (ga δ τ - lam) ≤ τ * Real.exp (-τ) :=
    max_le (by positivity) (by unfold ga; nlinarith)
  calc max 0 (ga δ τ - lam) ^ (3 / 2 : ℝ) / τ ^ 2
      ≤ (τ * Real.exp (-τ)) ^ (3 / 2 : ℝ) / τ ^ 2 := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hτ.le (Real.exp_pos _).le, ← Real.exp_mul,
        show (1 / 2 - 1 : ℝ) = 3 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub_natCast hτ.ne']
      ring_nf

theorem aa_half {δ lam : ℝ} (hδ : 0 ≤ δ) (hl : 0 ≤ lam) :
    aa δ lam = 1 / (3 * Real.pi) *
      ∫ τ in Ioi (0 : ℝ), max 0 (ga δ τ - lam) ^ (3 / 2 : ℝ) / τ ^ 2 := by
  have H := swap_pos (μ := volume.restrict (Ioi δ)) (ν := volume.restrict (Ioi 0))
    (f := fun κ τ => √(ga κ τ - lam) / τ)
    (F := fun τ => 2 / 3 * (max 0 (ga δ τ - lam) ^ (3 / 2 : ℝ) / τ ^ 2))
    (Measurable.aestronglyMeasurable (by unfold ga Function.uncurry; fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun τ hτ => ae_of_all _ fun κ =>
      div_nonneg (Real.sqrt_nonneg _) (le_of_lt hτ))
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun τ hτ => by
      have hτ : 0 < τ := hτ
      obtain ⟨h1, h2⟩ := int_energy hτ (τ * Real.exp (-τ) - lam) δ
      have e : ∀ κ, ga κ τ - lam = τ * Real.exp (-τ) - lam - κ * τ := fun κ => by unfold ga; ring
      simp only [e]
      refine ⟨h1.div_const τ, ?_⟩
      rw [integral_div, h2]
      field_simp)
    ((area_dom hδ hl).const_mul _)
  have h1 : ∀ κ ∈ Ioo δ (max δ (kmax lam)), act κ lam =
      1 / (2 * Real.pi) * ∫ τ in Ioi (0 : ℝ), √(ga κ τ - lam) / τ := fun κ hκ => by
    have hκ0 : 0 < κ := hδ.trans_lt hκ.1
    exact act_half hκ0.le hl (by linarith) ((lt_max_iff.1 hκ.2).resolve_left hκ.1.not_gt)
  have h2 : ∀ κ ∈ Ioi δ \ Ioo δ (max δ (kmax lam)),
      1 / (2 * Real.pi) * ∫ τ in Ioi (0 : ℝ), √(ga κ τ - lam) / τ = 0 := fun κ hκ => by
    have h3 : kmax lam ≤ κ := (le_max_right _ _).trans (not_lt.1 fun h => hκ.2 ⟨hκ.1, h⟩)
    rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun τ hτ => by
      simp only
      rw [Real.sqrt_eq_zero_of_nonpos (ga_le_zero hl hτ h3), zero_div], integral_zero, mul_zero]
  rw [aa, intervalIntegral.integral_of_le (le_max_left _ _), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h1,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) measurableSet_Ioi
      (fun x hx => hx.1 : Ioo δ (max δ (kmax lam)) ⊆ Ioi δ) h2, integral_const_mul, H.2,
    integral_const_mul]
  field_simp

theorem aa_eq_zero {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 1 ≤ L) : aa δ (L ^ 2) = 0 := by
  have h1 : ¬ 0 < kmax (L ^ 2) := by
    rw [kmax_facts.2.1 _ (sq_nonneg L)]
    have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    nlinarith
  rw [aa, max_eq_left (by linarith), intervalIntegral.integral_same]

/-- `∫ τ^{n/2} (e^{-τ} - δ)₊^{n/2+2} dτ`. -/
noncomputable def ar (n : ℕ) (δ : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), τ ^ ((n : ℝ) / 2) * max 0 (Real.exp (-τ) - δ) ^ ((n : ℝ) / 2 + 2)

theorem max_le_exp {δ : ℝ} (hδ : 0 ≤ δ) (τ : ℝ) : max 0 (Real.exp (-τ) - δ) ≤ Real.exp (-τ) :=
  max_le (Real.exp_pos _).le (by linarith)

theorem ar_dom (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : IntegrableOn (fun τ : ℝ =>
    τ ^ ((n : ℝ) / 2) * max 0 (Real.exp (-τ) - δ) ^ ((n : ℝ) / 2 + 2)) (Ioi 0) := by
  refine Integrable.mono' (gam (a := (n : ℝ) / 2 + 1) (r := (n : ℝ) / 2 + 2) (by positivity)
    (by positivity)).1 (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_))
  have hτ : 0 < τ := hτ
  rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right]
  gcongr
  calc _ ≤ Real.exp (-τ) ^ ((n : ℝ) / 2 + 2) := by gcongr; exact max_le_exp hδ τ
    _ = _ := by rw [← Real.exp_mul]; ring_nf

/-- **The moments of the area.** -/
theorem moment (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ L in (0 : ℝ)..1, L ^ n * aa δ (L ^ 2) =
      1 / (3 * Real.pi) * (bet n (3 / 2) * ar n δ) := by
  have e : EqOn (fun τ : ℝ => (τ ^ 2)⁻¹ * pw (ga δ τ) (((n : ℝ) + 1) / 2 + 3 / 2))
      (fun τ => τ ^ ((n : ℝ) / 2) * max 0 (Real.exp (-τ) - δ) ^ ((n : ℝ) / 2 + 2)) (Ioi 0) := by
    intro τ hτ
    have hτ : 0 < τ := hτ
    have hg : ga δ τ = τ * (Real.exp (-τ) - δ) := rfl
    simp only [pw]
    by_cases h : 0 < Real.exp (-τ) - δ
    · rw [ite_eq_left (hg ▸ mul_pos hτ h), hg, max_eq_right h.le, Real.mul_rpow hτ.le h.le,
        show ((n : ℝ) + 1) / 2 + 3 / 2 = (n : ℝ) / 2 + (2 : ℕ) by push_cast; ring,
        Real.rpow_add_natCast hτ.ne']
      push_cast
      field_simp
    · rw [ite_eq_right (by rw [hg]; nlinarith), max_eq_left (not_lt.1 h),
        Real.zero_rpow (by positivity)]
      ring
  have H := swap n (r := 3 / 2) (by norm_num) (by norm_num) (w := fun τ => (τ ^ 2)⁻¹) (g := ga δ)
    (by fun_prop) (measurable_ga δ) (fun _ _ => by positivity)
    ((integrableOn_congr_fun e measurableSet_Ioi).2 (ar_dom n hδ))
  have e2 : ∀ L ∈ Ioi (0 : ℝ) \ Ioc 0 1, L ^ n * aa δ (L ^ 2) = 0 := fun L hL => by
    rw [aa_eq_zero hδ (le_of_not_ge fun h => hL.2 ⟨hL.1, h⟩), mul_zero]
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) measurableSet_Ioi
      (fun x hx => hx.1 : Ioc (0 : ℝ) 1 ⊆ Ioi 0) e2, ar,
    ← setIntegral_congr_fun measurableSet_Ioi e, ← H.2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun L _ => ?_
  rw [aa_half hδ (sq_nonneg L), mul_left_comm]
  congr 3
  exact funext fun τ => by ring

/-! ### The dependence on the shift -/

/-- Taylor's formula for `(1-x)₊^p` with the remainder `x^{9/5}`. -/
theorem taylor {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    |max 0 (1 - x) ^ p - (1 - p * x)| ≤ (p + p ^ 2) * x ^ (9 / 5 : ℝ) := by
  rcases le_total x 1 with h | h
  · have b1 := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith) hp
    rw [max_eq_right (by linarith), abs_of_nonneg (by
      rw [sub_eq_add_neg 1 x]; linarith)]
    have b2 : (1 - x) ^ p ≤ 1 - p * x + (p * x) ^ 2 := by
      have h1 : (1 - x) ^ p ≤ Real.exp (-(p * x)) := by
        rw [show -(p * x) = -x * p by ring, Real.exp_mul]
        exact Real.rpow_le_rpow (by linarith) (Real.one_sub_le_exp_neg x) (by linarith)
      have h0 : 0 ≤ p * x := by positivity
      rcases le_total (p * x) 1 with h2 | h2
      · have := Real.abs_exp_sub_one_sub_id_le (x := -(p * x)) (by rwa [abs_neg, abs_of_nonneg h0])
        have := (abs_le.1 this).2
        nlinarith
      · have : Real.exp (-(p * x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith
    have b3 : x ^ 2 ≤ x ^ (9 / 5 : ℝ) := by
      rcases hx.eq_or_lt with rfl | hx
      · simp [Real.zero_rpow (by norm_num : (9 / 5 : ℝ) ≠ 0)]
      · rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num)
    have b4 : 0 ≤ x ^ (9 / 5 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left b3 (sq_nonneg p)]
  · have b1 : x ≤ x ^ (9 / 5 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 : ℝ) ≤ 9 / 5)
    rw [max_eq_left (by linarith), Real.zero_rpow (by linarith), abs_of_nonneg (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ p), sq_nonneg p,
      mul_nonneg (sq_nonneg p) (by linarith : 0 ≤ x ^ (9 / 5 : ℝ))]

theorem taylor' {p δ E : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ) (hE : 0 < E) :
    |max 0 (E - δ) ^ p - (E ^ p - p * δ * E ^ (p - 1))| ≤
      (p + p ^ 2) * (δ ^ (9 / 5 : ℝ) * E ^ (p - 9 / 5)) := by
  have h1 := mul_le_mul_of_nonneg_left (taylor hp (div_nonneg hδ hE.le)) (Real.rpow_nonneg hE.le p)
  have h2 : max 0 (E - δ) = E * max 0 (1 - δ / E) := by
    rw [mul_max_of_nonneg _ _ hE.le, mul_zero]
    congr 1
    field_simp
  rw [h2, Real.mul_rpow hE.le (le_max_left _ _), Real.rpow_sub_one hE.ne', Real.rpow_sub hE]
  rw [Real.div_rpow hδ hE.le, ← abs_of_nonneg (Real.rpow_nonneg hE.le p), ← abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hE.le p)] at h1
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq (by ring)))
  congr 1; ring

/-- The expansion of the moments in the shift. -/
theorem ar_expand (n : ℕ) : ∃ C : ℝ, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
    |ar n δ - Real.Gamma ((n : ℝ) / 2 + 1) * ((1 / ((n : ℝ) / 2 + 2)) ^ ((n : ℝ) / 2 + 1) -
      δ * ((n : ℝ) / 2 + 2) * (1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1))| ≤
      C * δ ^ (9 / 5 : ℝ) := by
  set q : ℝ := (n : ℝ) / 2 with hq
  have q0 : 0 ≤ q := by positivity
  obtain ⟨i1, v1⟩ := gam (a := q + 1) (r := q + 2) (by positivity) (by positivity)
  obtain ⟨i2, v2⟩ := gam (a := q + 1) (r := q + 1) (by positivity) (by positivity)
  obtain ⟨i3, v3⟩ := gam (a := q + 1) (r := q + 2 - 9 / 5) (by positivity) (by linarith)
  refine ⟨((q + 2) + (q + 2) ^ 2) *
    ∫ τ in Ioi (0 : ℝ), τ ^ (q + 1 - 1) * Real.exp (-((q + 2 - 9 / 5) * τ)), fun δ hδ => ?_⟩
  have e : ar n δ - Real.Gamma (q + 1) * ((1 / (q + 2)) ^ (q + 1) -
      δ * (q + 2) * (1 / (q + 1)) ^ (q + 1)) =
      ∫ τ in Ioi (0 : ℝ), (τ ^ q * max 0 (Real.exp (-τ) - δ) ^ (q + 2) -
        (τ ^ (q + 1 - 1) * Real.exp (-((q + 2) * τ)) -
          (q + 2) * δ * (τ ^ (q + 1 - 1) * Real.exp (-((q + 1) * τ))))) := by
    have a0 : IntegrableOn (fun τ : ℝ => τ ^ q * max 0 (Real.exp (-τ) - δ) ^ (q + 2)) (Ioi 0) :=
      ar_dom n hδ.1.le
    have a1 : IntegrableOn (fun τ : ℝ => τ ^ (q + 1 - 1) * Real.exp (-((q + 2) * τ)) -
        (q + 2) * δ * (τ ^ (q + 1 - 1) * Real.exp (-((q + 1) * τ)))) (Ioi 0) :=
      i1.sub (i2.const_mul _)
    rw [integral_sub a0 a1, integral_sub i1 (i2.const_mul _), integral_const_mul, v1, v2, ar]
    ring
  rw [e, ← Real.norm_eq_abs, mul_assoc, mul_comm (∫ τ in Ioi (0 : ℝ), _), ← mul_assoc,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i3.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_))
  have hτ : 0 < τ := hτ
  have h1 := mul_le_mul_of_nonneg_left
    (taylor' (p := q + 2) (by linarith) hδ.1.le (Real.exp_pos (-τ))) (Real.rpow_nonneg hτ.le q)
  rw [← abs_of_nonneg (Real.rpow_nonneg hτ.le q), ← abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hτ.le q), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul] at h1
  rw [Real.norm_eq_abs, add_sub_cancel_right]
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
  · congr 1; ring_nf
  · rw [show -((q + 2 - 9 / 5) * τ) = -τ * (q + 2 - 9 / 5) by ring]; ring

/-! ### The constants -/

/-- Legendre's duplication formula. -/
theorem dupl (n : ℕ) : Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) =
    n.factorial * (2 ^ n)⁻¹ * √Real.pi := by
  have h := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + 1) / 2)
  rw [show ((n : ℝ) + 1) / 2 + 1 / 2 = (n : ℝ) / 2 + 1 by ring,
    show 2 * (((n : ℝ) + 1) / 2) = n + 1 by ring, Real.Gamma_nat_eq_factorial,
    show 1 - ((n : ℝ) + 1) = -n by ring, Real.rpow_neg zero_le_two, Real.rpow_natCast] at h
  exact h

theorem gamma_five_half : Real.Gamma (3 / 2 + 1) = 3 / 4 * √Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

theorem const_area (n : ℕ) : 2 / (n.factorial : ℝ) * (1 / (3 * Real.pi) * (bet n (3 / 2) *
    Real.Gamma ((n : ℝ) / 2 + 1))) =
      1 / (((n : ℝ) / 2 + 2) * 2 ^ (n + 2) * Real.Gamma ((n : ℝ) / 2 + 2)) := by
  have h1 := dupl n
  have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h3 : Real.Gamma (((n : ℝ) + 1) / 2 + (3 / 2 + 1)) =
      ((n : ℝ) / 2 + 2) * Real.Gamma ((n : ℝ) / 2 + 2) := by
    rw [← Real.Gamma_add_one (by positivity)]; ring_nf
  have h4 : 0 < Real.Gamma ((n : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have h5 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h6 : (0 : ℝ) < (n : ℝ) / 2 + 2 := by positivity
  rw [bet, h3, gamma_five_half, show ∀ a b c g : ℝ, a * b / c / 2 * g = a * g * b / (2 * c) by
    intros; ring, h1, show ∀ a b s : ℝ, a * b * s * (3 / 4 * s) = 3 / 4 * a * b * (s * s) by
    intros; ring, h5]
  have := Real.pi_pos
  field_simp
  ring

theorem cl_eq (n : ℕ) : cl (n + 2) =
    1 / (((n : ℝ) / 2 + 2) * 2 ^ (n + 2) * Real.Gamma ((n : ℝ) / 2 + 2)) *
      (1 / ((n : ℝ) / 2 + 2)) ^ ((n : ℝ) / 2 + 1) := by
  have h1 : 2 * Real.pi / (((n + 2 : ℕ) : ℝ) + 2) = Real.pi * (1 / ((n : ℝ) / 2 + 2)) := by
    push_cast; field_simp; ring
  have h2 : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have h3 : 0 < Real.Gamma ((n : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) := Real.rpow_pos_of_pos Real.pi_pos _
  rw [cl, h1, h2, Real.mul_rpow Real.pi_pos.le (by positivity),
    show (n : ℝ) / 2 + 1 + 1 = (n : ℝ) / 2 + 2 by ring]
  push_cast
  field_simp
  ring

theorem mas_eq (n : ℕ) : mas (n + 2) =
    1 / (2 ^ (n + 2) * Real.Gamma ((n : ℝ) / 2 + 2)) *
      (1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1) := by
  have h1 : 2 * Real.pi / ((n + 2 : ℕ) : ℝ) = Real.pi * (1 / ((n : ℝ) / 2 + 1)) := by
    push_cast; field_simp
  have h2 : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have h3 : 0 < Real.Gamma ((n : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) := Real.rpow_pos_of_pos Real.pi_pos _
  rw [mas, h1, h2, Real.mul_rpow Real.pi_pos.le (by positivity),
    show (n : ℝ) / 2 + 1 + 1 = (n : ℝ) / 2 + 2 by ring]
  field_simp

end NextOrder.Fourth.G7

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G7

/-- S4.  The main term. -/
theorem moment_area (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
    |2 / (d - 2).factorial * (∫ L in (0 : ℝ)..1, L ^ (d - 2) * aa δ (L ^ 2)) -
      (cl d - mas d * δ)| ≤ C * δ ^ (9 / 5 : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  obtain ⟨C, hC⟩ := ar_expand n
  set k : ℝ := 2 / (n.factorial : ℝ) * (1 / (3 * Real.pi) * bet n (3 / 2)) with hk
  refine ⟨|k| * C, fun δ hδ => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hC δ hδ) (abs_nonneg k)
  have h2 : k * Real.Gamma ((n : ℝ) / 2 + 1) =
      1 / (((n : ℝ) / 2 + 2) * 2 ^ (n + 2) * Real.Gamma ((n : ℝ) / 2 + 2)) := by
    rw [← const_area, hk]; ring
  have h3 : mas (n + 2) = k * Real.Gamma ((n : ℝ) / 2 + 1) * ((n : ℝ) / 2 + 2) *
      (1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1) := by
    have h4 : 0 < Real.Gamma ((n : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [h2, mas_eq]
    field_simp
  rw [← abs_mul] at h1
  rw [Nat.add_sub_cancel, moment n hδ.1.le, cl_eq, ← h2, h3, mul_assoc]
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq (by ring)))
  congr 1
  rw [hk]; ring

end NextOrder.Fourth.Gauss
