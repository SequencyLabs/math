module

public import NextOrder.Fourth.Gauss.NonResonant

/-!
# The resonant terms (package G10)

Paper: `notes/plan4/GAUSS-A.md`, Section 2.7, "The resonant part".

After the substitution `s = ν/L` the sum over the angular momenta is, for fixed `L`, a Riemann sum
`Rs ω b N h y = h ∑_{n<N} ω(h(n+b)) e^{2πi h(n+b) y}` with `ω(u) = u^{-2} w(u)`, `h = 1/(s₀L)`,
`y = s₀ L θ(L)`.

* `Rs_bound`: it is `O(1/(1+|y|))`, by summation by parts;
* `Rs_sub_integral`: it converges to the integral;
* `th_le`, `th_limit`: `θ ≤ -c (L-L₀)²`, and `θ(L₀+v/r) r² → -c₁ v²`;
* `resonant_limit`: the limit of the integral over `|L - L₀| < η`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Complex (I)
open scoped Interval

namespace NextOrder.Fourth.G10

section Sums

/-- `∑_{n<N} h ω(h(n+b)) e^{2πi h(n+b) y}`. -/
noncomputable def Rs (ω : ℝ → ℝ) (b : ℝ) (N : ℕ) (h y : ℝ) : ℂ :=
  h * ∑ n ∈ Finset.range N, (ω (h * (n + b)) : ℂ) *
    Complex.exp (2 * Real.pi * I * (h * (n + b)) * y)

/-- A bounded Lipschitz function with support in `[1,2]`. -/
structure Bump (ω : ℝ → ℝ) (Ω K : ℝ) : Prop where
  b0 : ∀ u, |ω u| ≤ Ω
  lip : ∀ u v, |ω u - ω v| ≤ K * |u - v|
  supp : ∀ u, u ∉ Ioo (1 : ℝ) 2 → ω u = 0

variable {ω : ℝ → ℝ} {Ω K : ℝ}

theorem Bump.Ω_nonneg (hω : Bump ω Ω K) : 0 ≤ Ω := (abs_nonneg _).trans (hω.b0 0)

theorem Bump.K_nonneg (hω : Bump ω Ω K) : 0 ≤ K := by
  have := (abs_nonneg _).trans (hω.lip 1 0)
  simpa using this

theorem Bump.cont (hω : Bump ω Ω K) : Continuous ω := by
  have : LipschitzWith K.toNNReal ω := LipschitzWith.of_dist_le_mul fun u v => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hω.K_nonneg]; exact hω.lip u v
  exact this.continuous

theorem norm_e (x y : ℝ) : ‖Complex.exp (2 * Real.pi * I * x * y)‖ = 1 := by
  rw [show 2 * Real.pi * I * x * y = ((2 * Real.pi * x * y : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem four_mul_le {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    4 * |θ| ≤ ‖1 - Complex.exp (2 * Real.pi * I * θ)‖ := by
  rw [norm_sub_rev, show 2 * Real.pi * I * θ = I * ((2 * Real.pi * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * θ / 2 = Real.pi * θ by ring]
  have pp := Real.pi_pos
  have h := Real.mul_abs_le_abs_sin (x := Real.pi * θ) (by
    rw [abs_mul, abs_of_pos pp]; nlinarith)
  rw [abs_mul, abs_of_pos pp] at h
  have : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by field_simp
  linarith

theorem Rs_bound (hω : Bump ω Ω K) {b h y B : ℝ} {N : ℕ} (h0 : 0 < h) (hb : h * b ≤ 1)
    (hN : 2 ≤ h * (N + b)) (hB : N * h ≤ B) (hy : |h * y| ≤ 1 / 2) :
    ‖Rs ω b N h y‖ ≤ (B * Ω + B * K) * (1 + |y|)⁻¹ := by
  have hΩ := hω.Ω_nonneg
  have hK := hω.K_nonneg
  have b1 : ‖Rs ω b N h y‖ ≤ B * Ω := by
    rw [Rs, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have : ‖∑ n ∈ Finset.range N, (ω (h * (n + b)) : ℂ) *
        Complex.exp (2 * Real.pi * I * (h * (n + b)) * y)‖ ≤ N * Ω := by
      refine (norm_sum_le_of_le (n := fun _ => Ω) _ fun n _ => ?_).trans (le_of_eq ?_)
      · have := norm_e (h * (n + b)) y
        push_cast at this
        rw [norm_mul, this, mul_one, Complex.norm_real]
        exact hω.b0 _
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ ≤ h * (N * Ω) := by gcongr
      _ = N * h * Ω := by ring
      _ ≤ _ := by gcongr
  have b2 : ‖Rs ω b N h y‖ * |y| ≤ B * K := by
    have g := Gauss.geom_sbp (N := N) (fun n => ω (h * (n + b))) (fun n hn => hω.supp _ fun hh => by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        have : h * (N + b) ≤ h * (n + b) := by gcongr
        linarith [hh.2]) (hω.supp _ fun hh => by
        have := hh.1; rw [Nat.cast_zero, zero_add] at this; linarith) (V := N * (K * h)) (by
        refine (Finset.sum_le_sum (g := fun _ => K * h) fun n _ => ?_).trans (by simp)
        refine (hω.lip _ _).trans (le_of_eq ?_)
        rw [show h * (((n + 1 : ℕ) : ℝ) + b) - h * (n + b) = h by push_cast; ring,
          abs_of_pos h0]) (h * y)
    have e : Rs ω b N h y = h * Complex.exp (2 * Real.pi * I * ((h * b : ℝ) : ℂ) * y) *
        ∑ n ∈ Finset.range N, (ω (h * (n + b)) : ℂ) *
          Complex.exp (2 * Real.pi * I * n * ((h * y : ℝ) : ℂ)) := by
      rw [Rs, mul_assoc (h : ℂ)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    have f := four_mul_le hy
    rw [abs_mul, abs_of_pos h0] at f
    rw [e, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    set S := ‖∑ n ∈ Finset.range N, (ω (h * (n + b)) : ℂ) *
          Complex.exp (2 * Real.pi * I * n * ((h * y : ℝ) : ℂ))‖
    have S0 : 0 ≤ S := norm_nonneg _
    have g1 : S * (4 * (h * |y|)) ≤ N * (K * h) := (mul_le_mul_of_nonneg_left f S0).trans g
    have g2 : N * (K * h) ≤ B * K := by nlinarith
    have g3 : 0 ≤ S * (h * |y|) := by positivity
    nlinarith
  rw [le_mul_inv_iff₀ (by positivity)]
  linarith

/-- The limit of the Riemann sums. -/
noncomputable def Rl (ω : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ u, (ω u : ℂ) * Complex.exp (2 * Real.pi * I * u * y)

theorem Rs_sub_integral (hω : Bump ω Ω K) {b h y B : ℝ} {N : ℕ} (h0 : 0 < h) (hb : h * b ≤ 1)
    (hN : 2 ≤ h * (N + b)) (hB : N * h ≤ B) :
    ‖Rs ω b N h y - Rl ω y‖ ≤ B * (K + 2 * Real.pi * |y| * Ω) * h := by
  have hΩ := hω.Ω_nonneg
  have hK := hω.K_nonneg
  have pp := Real.pi_pos
  let Ψ : ℝ → ℂ := fun u => (ω u : ℂ) * Complex.exp (2 * Real.pi * I * u * y)
  have cΨ : Continuous Ψ := by
    have := hω.cont
    fun_prop
  have lΨ (u v : ℝ) : ‖Ψ u - Ψ v‖ ≤ (K + 2 * Real.pi * |y| * Ω) * |u - v| := by
    have e1 : Ψ u - Ψ v = ((ω u - ω v : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * u * y) +
        ω v * (Complex.exp (2 * Real.pi * I * v * y) *
          (Complex.exp (I * (2 * Real.pi * (u - v) * y : ℝ)) - 1)) := by
      rw [mul_sub, ← Complex.exp_add]
      have : 2 * Real.pi * I * v * y + I * (2 * Real.pi * (u - v) * y : ℝ) =
        2 * Real.pi * I * u * y := by push_cast; ring
      rw [this]; simp only [Ψ]; push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_e, norm_e, one_mul, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have e2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (u - v) * y)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at e2
    calc _ ≤ K * |u - v| + Ω * (2 * Real.pi * |u - v| * |y|) := by
          gcongr
          · exact hω.lip u v
          · exact hω.b0 v
      _ = _ := by ring
  have zΨ (u : ℝ) (hu : u ∉ Ioo (1 : ℝ) 2) : Ψ u = 0 := by simp [Ψ, hω.supp u hu]
  have e1 : Rl ω y = ∑ n ∈ Finset.range N, ∫ u in h * (n + b)..h * ((n + 1 : ℕ) + b), Ψ u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => h * (n + b))
      fun k _ => cΨ.intervalIntegrable _ _, Nat.cast_zero, zero_add,
      intervalIntegral.integral_of_le (hb.trans (one_le_two.trans hN))]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => zΨ u fun h1 => hu ?_).symm
    exact ⟨hb.trans_lt h1.1, h1.2.le.trans hN⟩
  have e2 : Rs ω b N h y = ∑ n ∈ Finset.range N, (h : ℂ) * Ψ (h * (n + b)) := by
    rw [Rs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Ψ]; push_cast; ring
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun _ => (K + 2 * Real.pi * |y| * Ω) * h * h) _
    fun n _ => ?_).trans ?_
  · have e3 : (h : ℂ) * Ψ (h * (n + b)) =
        ∫ _ in h * (n + b)..h * ((n + 1 : ℕ) + b), Ψ (h * (n + b)) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      congr 2; push_cast; ring
    rw [e3, ← intervalIntegral.integral_sub intervalIntegrable_const (cΨ.intervalIntegrable _ _)]
    have hle : h * (n + b) ≤ h * ((n + 1 : ℕ) + b) := by gcongr; simp
    have hd : h * ((n + 1 : ℕ) + b) - h * (n + b) = h := by push_cast; ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := h * (n + b))
      (b := h * ((n + 1 : ℕ) + b)) (f := fun u => Ψ (h * (n + b)) - Ψ u)
      (C := (K + 2 * Real.pi * |y| * Ω) * h) fun u hu => by
        rw [uIoc_of_le hle] at hu
        refine (lΨ _ _).trans ?_
        gcongr
        rw [abs_sub_comm, abs_of_pos (by linarith [hu.1])]
        linarith [hu.2]
    rwa [hd, abs_of_pos h0] at this
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ = N * h * (K + 2 * Real.pi * |y| * Ω) * h := by ring
      _ ≤ _ := by gcongr

theorem Bump.integrable (hω : Bump ω Ω K) : Integrable ω :=
  hω.cont.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ))
    (b := 2)) fun u hu => hω.supp u fun h => hu ⟨h.1.le, h.2.le⟩)

theorem continuous_Rl (hω : Bump ω Ω K) : Continuous (Rl ω) := by
  have := hω.cont
  refine continuous_of_dominated (bound := fun u => |ω u|) (fun y => ?_) (fun y => ?_)
    hω.integrable.abs (Eventually.of_forall fun u => by fun_prop)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem Rl_eq_F0 (c v : ℝ) : Rl ω (-(c * v ^ 2)) = Gauss.F0 ω (2 * Real.pi * c) v := by
  rw [Rl, Gauss.F0]
  congr 1; ext u; congr 2; push_cast; ring

end Sums

section Phase

variable {F A A' G G' : ℝ → ℝ} {Λ C : ℝ}

/-- The phase of the resonant terms, `θ(L) = (3F(L) - a)/L + 2`. -/
noncomputable def th (F : ℝ → ℝ) (a L : ℝ) : ℝ := (3 * F L - a) / L + 2

theorem hasDerivAt_th (H : Amp F A A' G G' Λ C) (a : ℝ) {L : ℝ} (hL : L ∈ Ioc 0 Λ) :
    HasDerivAt (th F a) ((a - 3 * A L) / L ^ 2) L := by
  have L0 : L ≠ 0 := hL.1.ne'
  have h := ((((H.hF L hL).const_mul 3).sub_const a).div (hasDerivAt_id L) L0).add_const 2
  refine HasDerivAt.congr_deriv (f := th F a) h ?_
  simp only [id]
  field_simp
  ring

theorem th_zero {a L₀ : ℝ} (h0 : L₀ ≠ 0) (ha' : a = 3 * F L₀ + 2 * L₀) : th F a L₀ = 0 := by
  rw [th, ha']; field_simp; ring

/-- Near the resonance `θ ≤ -c (L - L₀)²`. -/
theorem th_le (H : Amp F A A' G G' Λ C) {L₀ a : ℝ} (h0 : L₀ ∈ Ioo 0 Λ) (ha : a = 3 * A L₀)
    (ha' : a = 3 * F L₀ + 2 * L₀) (hA : 0 < A' L₀) :
    ∃ η > 0, η ≤ L₀ / 2 ∧ L₀ + η ≤ Λ ∧ ∃ c > 0, ∀ L ∈ Icc (L₀ - η) (L₀ + η),
      c * (L - L₀) ^ 2 ≤ |th F a L| ∧ |th F a L| ≤ 1 / 2 := by
  have h0' : L₀ ∈ Ioc 0 Λ := ⟨h0.1, h0.2.le⟩
  have t0 := th_zero h0.1.ne' ha'
  have e1 := (hasDerivAt_iff_isLittleO.1 (H.hA L₀ h0')).def (half_pos hA)
  have e2 : ∀ᶠ L in 𝓝 L₀, |th F a L| < 1 / 2 := by
    have := (hasDerivAt_th H a h0').continuousAt.abs
    rw [ContinuousAt, t0, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have e3 : ∀ᶠ L in 𝓝 L₀, L ∈ Ioo (L₀ / 2) Λ := Ioo_mem_nhds (half_lt_self h0.1) h0.2
  obtain ⟨η, η0, hη⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (e1.and (e2.and e3))
  rw [Real.closedBall_eq_Icc] at hη
  have m1 := (hη ⟨le_rfl, by linarith⟩).2.2.1
  have m2 := (hη ⟨by linarith, le_rfl⟩).2.2.2
  refine ⟨η, η0, by linarith, m2.le, A' L₀ / 2, half_pos hA, fun L hL => ?_⟩
  refine ⟨?_, (hη hL).2.1.le⟩
  set q := A' L₀ / 2 with hq
  have q0 : 0 < q := half_pos hA
  have mem (x : ℝ) (hx : x ∈ Icc (L₀ - η) (L₀ + η)) : x ∈ Ioc 0 Λ :=
    ⟨(half_pos h0.1).trans (hη hx).2.2.1, (hη hx).2.2.2.le⟩
  let ψ : ℝ → ℝ := fun L => th F a L + q * (L - L₀) ^ 2
  have dψ (x : ℝ) (hx : x ∈ Icc (L₀ - η) (L₀ + η)) :
      HasDerivAt ψ ((a - 3 * A x) / x ^ 2 + 2 * q * (x - L₀)) x := by
    have := (hasDerivAt_th H a (mem x hx)).add
      ((((hasDerivAt_id x).sub_const L₀).pow 2).const_mul q)
    refine HasDerivAt.congr_deriv (f := ψ) this ?_
    simp; ring
  have near (x : ℝ) (hx : x ∈ Icc (L₀ - η) (L₀ + η)) :
      |A x - A L₀ - (x - L₀) * (2 * q)| ≤ q * |x - L₀| := by
    have := (hη hx).1
    simpa [hq, mul_div_cancel₀] using this
  have le1 : ψ L ≤ 0 := by
    have p0 : ψ L₀ = 0 := by simp [ψ, t0]
    rw [← p0]
    rcases le_total L₀ L with h | h
    · have sub : Icc L₀ (L₀ + η) ⊆ Icc (L₀ - η) (L₀ + η) := Icc_subset_Icc_left (by linarith)
      refine antitoneOn_of_deriv_nonpos (convex_Icc L₀ (L₀ + η))
        (fun x hx => (dψ x (sub hx)).continuousAt.continuousWithinAt)
        (fun x hx => (dψ x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨le_rfl, by linarith⟩ ⟨h, hL.2⟩ h
      have hx' := interior_subset hx
      rw [(dψ x (sub hx')).deriv]
      have n1 := near x (sub hx')
      rw [abs_of_nonneg (sub_nonneg.2 hx'.1)] at n1
      have n2 := (abs_le.1 n1).1
      have x0 := (mem x (sub hx')).1
      have x1 : x ≤ 1 := (mem x (sub hx')).2.trans H.lt.le
      have u0 : 0 ≤ q * (x - L₀) := mul_nonneg q0.le (sub_nonneg.2 hx'.1)
      have n3 : (a - 3 * A x) / x ^ 2 ≤ -(3 * (q * (x - L₀))) := by
        rw [div_le_iff₀ (pow_pos x0 2), ha]
        have : x ^ 2 ≤ 1 := pow_le_one₀ x0.le x1
        nlinarith
      nlinarith
    · have sub : Icc (L₀ - η) L₀ ⊆ Icc (L₀ - η) (L₀ + η) := Icc_subset_Icc_right (by linarith)
      refine monotoneOn_of_deriv_nonneg (convex_Icc (L₀ - η) L₀)
        (fun x hx => (dψ x (sub hx)).continuousAt.continuousWithinAt)
        (fun x hx => (dψ x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨hL.1, h⟩ ⟨by linarith, le_rfl⟩ h
      have hx' := interior_subset hx
      rw [(dψ x (sub hx')).deriv]
      have n1 := near x (sub hx')
      rw [abs_of_nonpos (sub_nonpos.2 hx'.2)] at n1
      have n2 := (abs_le.1 n1).2
      have x0 := (mem x (sub hx')).1
      have x1 : x ≤ 1 := (mem x (sub hx')).2.trans H.lt.le
      have u0 : 0 ≤ q * (L₀ - x) := mul_nonneg q0.le (sub_nonneg.2 hx'.2)
      have n3 : 3 * (q * (L₀ - x)) ≤ (a - 3 * A x) / x ^ 2 := by
        rw [le_div_iff₀ (pow_pos x0 2), ha]
        have : x ^ 2 ≤ 1 := pow_le_one₀ x0.le x1
        nlinarith
      nlinarith
  have : q * (L - L₀) ^ 2 ≤ -th F a L := by simp only [ψ] at le1; linarith
  exact this.trans (neg_le_abs _)

/-- The second order of `θ` at the resonance. -/
theorem th_limit (H : Amp F A A' G G' Λ C) {L₀ a : ℝ} (h0 : L₀ ∈ Ioo 0 Λ) (ha : a = 3 * A L₀)
    (ha' : a = 3 * F L₀ + 2 * L₀) (v : ℝ) :
    Tendsto (fun r : ℝ => r ^ 2 * th F a (L₀ + v / r)) atTop
      (𝓝 (-(3 * A' L₀ / (2 * L₀ ^ 2) * v ^ 2))) := by
  have h0' : L₀ ∈ Ioc 0 Λ := ⟨h0.1, h0.2.le⟩
  have t0 := th_zero h0.1.ne' ha'
  rcases eq_or_ne v 0 with rfl | hv
  · simp [t0]
  have ev : ∀ᶠ L in 𝓝[≠] L₀, L ∈ Ioo 0 Λ := nhdsWithin_le_nhds (Ioo_mem_nhds h0.1 h0.2)
  have k1 : Tendsto (fun L => th F a L / (L - L₀) ^ 2) (𝓝[≠] L₀)
      (𝓝 (-(3 * A' L₀ / (2 * L₀ ^ 2)))) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun L => (a - 3 * A L) / L ^ 2)
      (g' := fun L => 2 * (L - L₀)) (ev.mono fun L hL => hasDerivAt_th H a ⟨hL.1, hL.2.le⟩)
      (Eventually.of_forall fun L => ?_) ?_ ?_ ?_ ?_
    · have := ((hasDerivAt_id L).sub_const L₀).pow 2
      exact this.congr_deriv (by simp)
    · filter_upwards [self_mem_nhdsWithin] with L hL
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hL)
    · have := (hasDerivAt_th H a h0').continuousAt.tendsto
      rw [t0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have : ContinuousAt (fun L => (L - L₀) ^ 2) L₀ := by fun_prop
      have := this.tendsto
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have s1 := (H.hA L₀ h0').tendsto_slope
      have s2 : Tendsto (fun L : ℝ => -(3 / (2 * L ^ 2))) (𝓝[≠] L₀) (𝓝 (-(3 / (2 * L₀ ^ 2)))) := by
        have : ContinuousAt (fun L : ℝ => -(3 / (2 * L ^ 2))) L₀ :=
          (continuousAt_const.div (by fun_prop) (by have := h0.1; positivity)).neg
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have s3 := s2.mul s1
      rw [show -(3 / (2 * L₀ ^ 2)) * A' L₀ = -(3 * A' L₀ / (2 * L₀ ^ 2)) by ring] at s3
      refine s3.congr' ?_
      filter_upwards [self_mem_nhdsWithin, ev] with L hL hL'
      have n1 : L - L₀ ≠ 0 := sub_ne_zero.2 hL
      have n2 : L ≠ 0 := hL'.1.ne'
      rw [slope_def_field, ha]
      field_simp
      ring
  have k2 : Tendsto (fun r : ℝ => L₀ + v / r) atTop (𝓝[≠] L₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := v)).div_atTop tendsto_id |>.const_add L₀
    · filter_upwards [eventually_gt_atTop 0] with r hr
      simp [hv, hr.ne']
  have k3 := (k1.comp k2).mul_const (v ^ 2)
  rw [neg_mul] at k3
  refine k3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp_apply, add_sub_cancel_left]
  field_simp

end Phase

section Limit

variable {F A A' G G' ω : ℝ → ℝ} {Λ C Ω K : ℝ}

/-- The Riemann sum with `h = 1/(s₀L)`, `y = s₀ L θ(L)`. -/
noncomputable def Kr (F ω : ℝ → ℝ) (a b s₀ L : ℝ) : ℂ :=
  Rs ω b ⌈2 * s₀⌉₊ (s₀ * L)⁻¹ (s₀ * L * th F a L)

theorem step_facts {b s₀ L L₀ Λ : ℝ} (hb : 0 ≤ b) (hL₀ : 0 < L₀) (hΛ : Λ < 1)
    (hs : 1 ≤ s₀) (hs' : 2 * b / L₀ ≤ s₀) (hL : L ∈ Icc (L₀ / 2) Λ) :
    0 < (s₀ * L)⁻¹ ∧ (s₀ * L)⁻¹ * b ≤ 1 ∧ 2 ≤ (s₀ * L)⁻¹ * (⌈2 * s₀⌉₊ + b) ∧
      ⌈2 * s₀⌉₊ * (s₀ * L)⁻¹ ≤ 6 / L₀ := by
  have s0 : 0 < s₀ := by linarith
  have L0 : 0 < L := by linarith [hL.1]
  have p : 0 < s₀ * L := mul_pos s0 L0
  have q : s₀ * L₀ / 2 ≤ s₀ * L := by nlinarith [hL.1]
  have n1 := Nat.le_ceil (2 * s₀)
  have n2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * s₀)
  refine ⟨inv_pos.2 p, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ p, mul_one]
    rw [div_le_iff₀ hL₀] at hs'
    linarith
  · rw [le_inv_mul_iff₀ p]
    nlinarith [hL.2]
  · rw [← div_eq_mul_inv, div_le_div_iff₀ p hL₀]
    nlinarith

/-- **The limit of the resonant part.** -/
theorem resonant_limit (H : Amp F A A' G G' Λ C) (hω : Bump ω Ω K) {L₀ a η c b : ℝ}
    (h0 : L₀ ∈ Ioo 0 Λ) (ha : a = 3 * A L₀) (ha' : a = 3 * F L₀ + 2 * L₀) (η0 : 0 < η)
    (hη : η ≤ L₀ / 2) (hη' : L₀ + η ≤ Λ) (c0 : 0 < c)
    (hth : ∀ L ∈ Icc (L₀ - η) (L₀ + η), c * (L - L₀) ^ 2 ≤ |th F a L| ∧ |th F a L| ≤ 1 / 2)
    (hb : 0 ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (L₀ - η) (L₀ + η))) :
    Integrable (Gauss.F0 ω (2 * Real.pi * (L₀ * (3 * A' L₀ / (2 * L₀ ^ 2))))) ∧
    Tendsto (fun s₀ : ℝ => (√s₀ : ℂ) * ∫ L in (L₀ - η)..(L₀ + η), (g L : ℂ) * Kr F ω a b s₀ L)
      atTop (𝓝 (g L₀ * ∫ v, Gauss.F0 ω (2 * Real.pi * (L₀ * (3 * A' L₀ / (2 * L₀ ^ 2)))) v)) := by
  have hL₀ := h0.1
  have hΩ := hω.Ω_nonneg
  have hK := hω.K_nonneg
  set c₁ := L₀ * (3 * A' L₀ / (2 * L₀ ^ 2)) with hc₁
  set J : Set ℝ := Icc (L₀ - η) (L₀ + η) with hJ
  have memJ (L : ℝ) (hL : L ∈ J) : L ∈ Icc (L₀ / 2) Λ := ⟨by linarith [hL.1], hL.2.trans hη'⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hJ0 : L₀ ∈ J := ⟨by linarith, by linarith⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM L₀ hJ0)
  set c₂ := L₀ / 2 * c with hc₂
  have c₂0 : 0 < c₂ := by positivity
  set B := 6 / L₀ * Ω + 6 / L₀ * K with hB
  have B0 : 0 ≤ B := by positivity
  let bd : ℝ → ℝ := fun v => B * (1 + c₂ * v ^ 2)⁻¹
  have ibd : Integrable bd := by
    have := (integrable_inv_one_add_sq.comp_mul_left' (Real.sqrt_pos.2 c₂0).ne').const_mul B
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [bd, mul_pow, Real.sq_sqrt c₂0.le]
  -- the set where the scaled variable lives
  let U : ℝ → Set ℝ := fun s₀ => Ioc (-(η * √s₀)) (η * √s₀)
  have memU (s₀ v : ℝ) (hs : 1 ≤ s₀) (hv : v ∈ Icc (-(η * √s₀)) (η * √s₀)) :
      L₀ + v / √s₀ ∈ J := by
    have r0 : 0 < √s₀ := Real.sqrt_pos.2 (by linarith)
    have h1 : -η ≤ v / √s₀ := by rw [le_div_iff₀ r0]; linarith [hv.1]
    have h2 : v / √s₀ ≤ η := by rw [div_le_iff₀ r0]; exact hv.2
    exact ⟨by linarith, by linarith⟩
  have bound (s₀ v : ℝ) (hs : 1 ≤ s₀) (hs' : 2 * b / L₀ ≤ s₀) (hL : L₀ + v / √s₀ ∈ J) :
      ‖Kr F ω a b s₀ (L₀ + v / √s₀)‖ ≤ bd v := by
    have s0 : 0 < s₀ := by linarith
    have r0 : 0 < √s₀ := Real.sqrt_pos.2 s0
    obtain ⟨f1, f2, f3, f4⟩ := step_facts hb hL₀ H.lt hs hs' (memJ _ hL)
    obtain ⟨t1, t2⟩ := hth _ hL
    set L := L₀ + v / √s₀
    have L0 : L₀ / 2 ≤ L := (memJ _ hL).1
    have Lp : 0 < L := by linarith
    have e : (s₀ * L)⁻¹ * (s₀ * L * th F a L) = th F a L := by field_simp
    refine (Rs_bound hω f1 f2 f3 f4 (by rw [e]; exact t2)).trans ?_
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) B0
    have e2 : L - L₀ = v / √s₀ := by simp [L]
    rw [e2, div_pow, Real.sq_sqrt s0.le] at t1
    rw [abs_mul, abs_of_pos (by positivity)]
    have : c₂ * v ^ 2 ≤ s₀ * L * |th F a L| := by
      calc c₂ * v ^ 2 = s₀ * (L₀ / 2) * (c * (v ^ 2 / s₀)) := by rw [hc₂]; field_simp
        _ ≤ s₀ * L * |th F a L| := by gcongr
    linarith
  -- pointwise limits
  have hthc : ContinuousOn (th F a) J := fun L hL =>
    (hasDerivAt_th H a ⟨by linarith [(memJ L hL).1],
      (memJ L hL).2⟩).continuousAt.continuousWithinAt
  have sq : Tendsto (fun s₀ : ℝ => √s₀) atTop atTop := Real.tendsto_sqrt_atTop
  have tL (v : ℝ) : Tendsto (fun s₀ : ℝ => L₀ + v / √s₀) atTop (𝓝 L₀) := by
    simpa using ((tendsto_const_nhds (x := v)).div_atTop sq).const_add L₀
  have evJ (v : ℝ) : ∀ᶠ s₀ : ℝ in atTop, v ∈ Ioo (-(η * √s₀)) (η * √s₀) := by
    have := sq.eventually_gt_atTop (|v| / η)
    filter_upwards [this] with s₀ h
    rw [div_lt_iff₀ η0] at h
    have := abs_lt.1 h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have lim (v : ℝ) : Tendsto (fun s₀ : ℝ => Kr F ω a b s₀ (L₀ + v / √s₀)) atTop
      (𝓝 (Gauss.F0 ω (2 * Real.pi * c₁) v)) := by
    have ty : Tendsto (fun s₀ : ℝ => s₀ * (L₀ + v / √s₀) * th F a (L₀ + v / √s₀)) atTop
        (𝓝 (-(c₁ * v ^ 2))) := by
      have := (tL v).mul ((th_limit H h0 ha ha' v).comp sq)
      rw [show L₀ * -(3 * A' L₀ / (2 * L₀ ^ 2) * v ^ 2) = -(c₁ * v ^ 2) by rw [hc₁]; ring] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s₀ hs
      simp only [Function.comp_apply, Real.sq_sqrt hs]
      ring
    rw [← Rl_eq_F0]
    have t1 := ((continuous_Rl hω).tendsto _).comp ty
    have t2 : Tendsto (fun s₀ : ℝ => Kr F ω a b s₀ (L₀ + v / √s₀) -
        Rl ω (s₀ * (L₀ + v / √s₀) * th F a (L₀ + v / √s₀))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s₀ : ℝ => (s₀ * (L₀ + v / √s₀))⁻¹) atTop (𝓝 0) :=
        (tendsto_id.atTop_mul_pos hL₀ (tL v)).inv_tendsto_atTop
      have h2 := (((((ty.abs.const_mul (2 * Real.pi)).mul_const Ω).const_add K).const_mul
        (6 / L₀)).mul h1)
      rw [mul_zero] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * b / L₀), evJ v]
        with s₀ hs hs' hv
      obtain ⟨f1, f2, f3, f4⟩ := step_facts hb hL₀ H.lt hs hs'
        (memJ _ (memU s₀ v hs ⟨hv.1.le, hv.2.le⟩))
      exact Rs_sub_integral hω f1 f2 f3 f4
    have := t2.add t1
    simpa using this
  -- the limit function is integrable
  have cF0 : Continuous (Gauss.F0 ω (2 * Real.pi * c₁)) := by
    have : Gauss.F0 ω (2 * Real.pi * c₁) = fun v => Rl ω (-(c₁ * v ^ 2)) :=
      funext fun v => (Rl_eq_F0 c₁ v).symm
    rw [this]
    exact (continuous_Rl hω).comp (by fun_prop)
  have iF0 : Integrable (Gauss.F0 ω (2 * Real.pi * c₁)) := by
    refine ibd.mono' cF0.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    refine le_of_tendsto (lim v).norm ?_
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * b / L₀), evJ v]
      with s₀ hs hs' hv
    exact bound s₀ v hs hs' (memU s₀ v hs ⟨hv.1.le, hv.2.le⟩)
  refine ⟨iF0, ?_⟩
  -- the scaled integrand
  let Φ : ℝ → ℝ → ℂ := fun s₀ L => (g L : ℂ) * Kr F ω a b s₀ L
  have e1 (s₀ : ℝ) (hs : 1 ≤ s₀) : (√s₀ : ℂ) * ∫ L in (L₀ - η)..(L₀ + η), Φ s₀ L =
      ∫ v, (U s₀).indicator (fun v => Φ s₀ (L₀ + v / √s₀)) v := by
    have r0 : 0 < √s₀ := Real.sqrt_pos.2 (by linarith)
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by
      have := mul_pos η0 r0; linarith), intervalIntegral.integral_comp_add_div _ r0.ne',
      Complex.real_smul]
    congr 2 <;> field_simp
    ring
  rw [← integral_const_mul]
  refine Tendsto.congr' (f₁ := fun s₀ : ℝ => ∫ v, (U s₀).indicator
    (fun v => Φ s₀ (L₀ + v / √s₀)) v) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with s₀ hs using (e1 s₀ hs).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun v => M * bd v) ?_ ?_
    (ibd.const_mul M) (Eventually.of_forall fun v => ?_)
  · filter_upwards [eventually_ge_atTop 1] with s₀ hs
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    have c1 : ContinuousOn (fun v => L₀ + v / √s₀) (U s₀) := by fun_prop
    have m1 : MapsTo (fun v => L₀ + v / √s₀) (U s₀) J := fun v hv =>
      memU s₀ v hs ⟨hv.1.le, hv.2⟩
    have c2 : ContinuousOn (Φ s₀) J := by
      have cω := hω.cont
      have c3 : ContinuousOn (fun L : ℝ => (s₀ * L)⁻¹) J := ContinuousOn.inv₀ (by fun_prop)
        fun L hL => (mul_pos (by linarith) (by linarith [(memJ L hL).1])).ne'
      have c4 : ContinuousOn (fun L : ℝ => s₀ * L * th F a L) J :=
        ContinuousOn.mul (by fun_prop) hthc
      refine (Complex.continuous_ofReal.comp_continuousOn hg).mul ?_
      refine (Complex.continuous_ofReal.comp_continuousOn c3).mul
        (continuousOn_finsetSum _ fun n _ => ?_)
      refine (Complex.continuous_ofReal.comp_continuousOn (cω.comp_continuousOn
        (c3.mul_const _))).mul (Complex.continuous_exp.comp_continuousOn ?_)
      exact (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn c3).mul_const
        _)).mul (Complex.continuous_ofReal.comp_continuousOn c4)
    exact (c2.comp c1 m1).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * b / L₀)] with s₀ hs hs'
    refine Eventually.of_forall fun v => ?_
    have bd0 : 0 ≤ bd v := by simp only [bd]; positivity
    by_cases hv : v ∈ U s₀
    · rw [indicator_of_mem hv]
      have m := memU s₀ v hs ⟨hv.1.le, hv.2⟩
      simp only [Φ]
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hM _ m) (bound s₀ v hs hs' m) (norm_nonneg _) M0
    · rw [indicator_of_notMem hv, norm_zero]; positivity
  · have t1 : Tendsto (fun s₀ : ℝ => (g (L₀ + v / √s₀) : ℂ)) atTop (𝓝 (g L₀)) := by
      have : ContinuousAt g L₀ := hg.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      exact (Complex.continuous_ofReal.tendsto _).comp (this.tendsto.comp (tL v))
    refine (t1.mul (lim v)).congr' ?_
    filter_upwards [evJ v] with s₀ hv
    rw [indicator_of_mem (show v ∈ U s₀ from ⟨hv.1, hv.2.le⟩)]

end Limit

end NextOrder.Fourth.G10
