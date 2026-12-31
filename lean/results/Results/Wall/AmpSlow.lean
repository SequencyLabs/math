import Results.Wall.AmpSlow.Markov

/-! Package A52: slow variation of bounded holomorphic functions (PROOF-2, Lemma 12.1). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.AmpSlow

variable {𝒦 : Type*} [NormedAddCommGroup 𝒦] [NormedSpace ℂ 𝒦] [CompleteSpace 𝒦]

/-- The Taylor polynomial of degree `d` approximates a bounded holomorphic function and its
derivative geometrically well on smaller discs. -/
theorem taylor_approx {Φ : ℂ → 𝒦} {C r₂ : ℝ} (hr : 0 < r₂)
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 r₂)) (hb : ∀ t ∈ Metric.ball (0 : ℂ) r₂, ‖Φ t‖ ≤ C) :
    ∃ a : ℕ → 𝒦, ∀ d : ℕ, ∀ t : ℝ, |t| ≤ r₂ / 4 →
      ‖Φ t - ∑ k ∈ Finset.range (d + 1), (t : ℂ) ^ k • a k‖ ≤ 3 * C * (3 / 4) ^ d ∧
      ‖deriv Φ t - ∑ k ∈ Finset.range (d + 1), ((k : ℂ) * (t : ℂ) ^ (k - 1)) • a k‖
        ≤ 24 * C / r₂ * (3 / 4) ^ d := by
  set R : ℝ := r₂ / 2 with hR
  have hR0 : 0 < R := by positivity
  have hRr : R < r₂ := by rw [hR]; linarith
  set a : ℕ → 𝒦 := fun k => (k.factorial : ℂ)⁻¹ • iteratedDeriv k Φ 0 with ha
  refine ⟨a, fun d => ?_⟩
  have hcl : DiffContOnCl ℂ Φ (Metric.ball 0 R) :=
    DifferentiableOn.diffContOnCl
      (hΦ.mono (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hRr)))
  have han : ∀ k, ‖a k‖ ≤ C / R ^ k := by
    intro k
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0 hcl (C := C)
      (fun z hz => hb z (Metric.closedBall_subset_ball hRr (Metric.sphere_subset_closedBall hz)))
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [ha]
    simp only [norm_smul, norm_inv, RCLike.norm_natCast]
    rw [inv_mul_le_iff₀ hk, ← mul_div_assoc]
    exact h
  have htail : ∀ z : ℂ, ‖z‖ ≤ 3 * R / 4 →
      ‖Φ z - ∑ k ∈ Finset.range (d + 1), z ^ k • a k‖ ≤ 3 * C * (3 / 4) ^ d := by
    intro z hz
    have hzm : z ∈ Metric.ball (0 : ℂ) r₂ := by
      rw [mem_ball_zero_iff]; linarith
    have hs : HasSum (fun k => z ^ k • a k) (Φ z) := by
      have h := Complex.hasSum_taylorSeries_on_ball hΦ hzm
      refine h.congr_fun fun k => ?_
      rw [sub_zero, ha, smul_comm]
    have hterm : ∀ k, ‖z ^ k • a k‖ ≤ C * (3 / 4) ^ k := by
      intro k
      rw [norm_smul, norm_pow]
      calc ‖z‖ ^ k * ‖a k‖ ≤ (3 * R / 4) ^ k * (C / R ^ k) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) (han k) (norm_nonneg _)
              (by positivity)
        _ = C * (3 / 4) ^ k := by
            rw [show 3 * R / 4 = R * (3 / 4) by ring, mul_pow]
            field_simp
    have hgeo : HasSum (fun k => C * (3 / 4 : ℝ) ^ (k + (d + 1))) (3 * C * (3 / 4) ^ d) := by
      have h := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
        (by norm_num)).mul_left (C * (3 / 4) ^ (d + 1))
      have e : C * (3 / 4 : ℝ) ^ (d + 1) * (1 - 3 / 4)⁻¹ = 3 * C * (3 / 4) ^ d := by
        rw [pow_succ]; ring
      rw [e] at h
      refine h.congr_fun fun k => ?_
      rw [pow_add]; ring
    have hs' := (hasSum_nat_add_iff' (d + 1)).2 hs
    rw [← hs'.tsum_eq]
    exact tsum_of_norm_bounded hgeo fun k => hterm _
  intro t ht
  have htR : ‖(t : ℂ)‖ ≤ R / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hR]; linarith
  refine ⟨htail _ (by linarith), ?_⟩
  set P : ℂ → 𝒦 := fun z => ∑ k ∈ Finset.range (d + 1), z ^ k • a k with hP
  have hPd : ∀ z : ℂ, HasDerivAt P
      (∑ k ∈ Finset.range (d + 1), ((k : ℂ) * z ^ (k - 1)) • a k) z := by
    intro z
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k z).smul_const (a k)
  have htm : (t : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
    rw [mem_ball_zero_iff]; linarith
  have hΦd : DifferentiableAt ℂ Φ t := hΦ.differentiableAt (Metric.isOpen_ball.mem_nhds htm)
  have hsub : Metric.closedBall (t : ℂ) (R / 4) ⊆ Metric.closedBall 0 (3 * R / 4) := by
    refine Metric.closedBall_subset_closedBall' ?_
    rw [dist_zero_right]; linarith
  have hE : DiffContOnCl ℂ (fun z => Φ z - P z) (Metric.ball (t : ℂ) (R / 4)) := by
    refine DifferentiableOn.diffContOnCl (DifferentiableOn.sub (hΦ.mono ?_) ?_)
    · refine Metric.closure_ball_subset_closedBall.trans (hsub.trans ?_)
      exact Metric.closedBall_subset_ball (by linarith)
    · exact fun z _ => (hPd z).differentiableAt.differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 3 * C * (3 / 4) ^ d)
    (by positivity : 0 < R / 4) hE (fun z hz => by
      have hz' := hsub (Metric.sphere_subset_closedBall hz)
      rw [mem_closedBall_zero_iff] at hz'
      exact htail z hz')
  have hd : deriv (fun z => Φ z - P z) t
      = deriv Φ t - ∑ k ∈ Finset.range (d + 1), ((k : ℂ) * (t : ℂ) ^ (k - 1)) • a k :=
    (hΦd.hasDerivAt.sub (hPd t)).deriv
  rw [hd] at h
  refine h.trans (le_of_eq ?_)
  rw [hR]; field_simp; ring

/-- There is a degree of order `log (1/h)` for which `K (3/4)^d ≤ h^m`. -/
theorem exists_degree (m : ℕ) {K h : ℝ} (hK : 1 ≤ K) (hh : 0 < h) (hL : 1 ≤ Real.log (1 / h)) :
    ∃ d : ℕ, K * (3 / 4) ^ d ≤ h ^ m ∧
      (d : ℝ) ≤ ((Real.log K + m) / Real.log (4 / 3) + 1) * Real.log (1 / h) := by
  set L := Real.log (1 / h) with hLdef
  have hl : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  set x : ℝ := (Real.log K + m * L) / Real.log (4 / 3) with hx
  have hx0 : 0 ≤ x := by
    have : 0 ≤ L := le_trans zero_le_one hL
    positivity
  refine ⟨⌈x⌉₊, ?_, ?_⟩
  · have h1 : Real.log K + m * L ≤ ⌈x⌉₊ * Real.log (4 / 3) := by
      rw [← div_le_iff₀ hl]; exact Nat.le_ceil x
    have h2 : Real.log (K * (3 / 4) ^ ⌈x⌉₊) ≤ Real.log (h ^ m) := by
      have e : Real.log (3 / 4) = -Real.log (4 / 3) := by
        rw [← Real.log_inv]; norm_num
      have e' : L = -Real.log h := by rw [hLdef, one_div, Real.log_inv]
      rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow, Real.log_pow, e]
      rw [e'] at h1
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 h2
  · have h1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
    have h2 : x ≤ (Real.log K + m) / Real.log (4 / 3) * L := by
      rw [hx, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hl.le
      nlinarith [mul_nonneg hlK (sub_nonneg.2 hL)]
    rw [add_mul, one_mul]
    linarith

end Results.Wall.AmpSlow

namespace Results.Wall

/-- A bounded holomorphic function that is not tiny at `0` varies slowly near its real maximum:
there are eight well separated real points at which it takes almost the same value. -/
theorem slow_variation (m : ℕ) {C r₂ : ℝ} (hC : 0 ≤ C) (hr : 0 < r₂) :
    ∃ ε₀ h₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ 1 / 3 ∧ ∀ (𝒦 : Type) [NormedAddCommGroup 𝒦]
      [NormedSpace ℂ 𝒦] [CompleteSpace 𝒦] (Φ : ℂ → 𝒦) (h : ℝ), 0 < h → h ≤ h₀ →
        DifferentiableOn ℂ Φ (Metric.ball 0 r₂) → (∀ t ∈ Metric.ball (0 : ℂ) r₂, ‖Φ t‖ ≤ C) →
          h ^ m ≤ ‖Φ 0‖ → ∃ t : Fin 8 → ℝ, (∀ i, |t i| ≤ r₂ / 4) ∧
            (∀ i j, i ≠ j → ε₀ / Real.log (1 / h) ^ 3 ≤ |t i - t j|) ∧ ‖Φ 0‖ ≤ ‖Φ (t 0)‖ ∧
              ∀ i, ‖Φ (t i) - Φ (t 0)‖ ≤ ‖Φ (t 0)‖ / 100 := by
  set ρ : ℝ := r₂ / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set K : ℝ := 3 * C + 24 * C / r₂ + 1 with hK
  have hC1 : 0 ≤ 24 * C / r₂ := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  set A : ℝ := (Real.log K + m) / Real.log (4 / 3) + 1 with hA
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ Real.log K := Real.log_nonneg hK1
    have h2 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    positivity
  set B : ℝ := 8 * A ^ 3 / ρ + 1 with hB
  have hB0 : 0 < B := by positivity
  set ε₀ : ℝ := min 1 (min (ρ / 7) (1 / (700 * B))) with hε
  have hε0 : 0 < ε₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε₀ ≤ 1 := min_le_left _ _
  have hε2 : ε₀ ≤ ρ / 7 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε₀ ≤ 1 / (700 * B) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀, 1 / 3, hε0, hε1, by norm_num, le_rfl, ?_⟩
  intro 𝒦 _ _ _ Φ h hh hh₀ hΦ hb hlow
  set L := Real.log (1 / h) with hLdef
  have hL : 1 ≤ L := by
    have h3 : (3 : ℝ) ≤ 1 / h := by
      rw [le_div_iff₀ hh]; linarith
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans h3
  obtain ⟨d, hd, hdL⟩ := AmpSlow.exists_degree m hK1 hh hL
  rw [← hA, ← hLdef] at hdL
  obtain ⟨a, ha⟩ := AmpSlow.taylor_approx hr hΦ hb
  have hpow : (0 : ℝ) ≤ (3 / 4) ^ d := by positivity
  have herr1 : 3 * C * (3 / 4) ^ d ≤ h ^ m :=
    (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hpow).trans hd
  have herr2 : 24 * C / r₂ * (3 / 4) ^ d ≤ h ^ m :=
    (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hpow).trans hd
  have hmem : ∀ x : ℝ, |x| ≤ ρ → (x : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    rw [hρ] at hx; linarith
  have hderΦ : ∀ x : ℝ, |x| ≤ ρ → HasDerivAt (fun y : ℝ => Φ y) (deriv Φ x) x := by
    intro x hx
    have h : HasDerivAt Φ (deriv Φ x) (x : ℂ) :=
      (hΦ.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem x hx))).hasDerivAt
    have h' := HasDerivAt.scomp (𝕜 := ℝ) x h Complex.ofRealCLM.hasDerivAt
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h'
    exact h'
  have hcont : ContinuousOn (fun y : ℝ => ‖Φ y‖) (Set.Icc (-ρ) ρ) := fun x hx =>
    (hderΦ x (abs_le.2 hx)).continuousAt.norm.continuousWithinAt
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : -ρ ≤ ρ)) hcont
  set v := ‖Φ t₀‖ with hv
  have hle : ∀ x : ℝ, |x| ≤ ρ → ‖Φ x‖ ≤ v := fun x hx => hmax (abs_le.1 hx)
  have h0v : ‖Φ 0‖ ≤ v := by
    have := hle 0 (by rw [abs_zero]; exact hρ0.le)
    rwa [Complex.ofReal_zero] at this
  have hmv : h ^ m ≤ v := hlow.trans h0v
  have hv0 : 0 ≤ v := norm_nonneg _
  have hP : ∀ s : ℝ, |s| ≤ ρ → ‖∑ k ∈ Finset.range (d + 1), (s : ℂ) ^ k • a k‖ ≤ 2 * v := by
    intro s hs
    have h1 := (ha d s hs).1
    have h2 := norm_le_norm_add_norm_sub (Φ s) (∑ k ∈ Finset.range (d + 1), (s : ℂ) ^ k • a k)
    have h3 := hle s hs
    linarith
  have hderiv : ∀ x : ℝ, |x| ≤ ρ → ‖deriv Φ x‖ ≤ B * L ^ 3 * v := by
    intro x hx
    have h1 := (ha d x hx).2
    have h2 := AmpSlow.norm_deriv_sum_le a d hρ0 hP hx
    have h3 := norm_le_norm_add_norm_sub'
      (deriv Φ x) (∑ k ∈ Finset.range (d + 1), ((k : ℂ) * (x : ℂ) ^ (k - 1)) • a k)
    have h4 : (d : ℝ) ^ 3 ≤ (A * L) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdL 3
    have h5 : 4 * (2 * v) * (d : ℝ) ^ 3 / ρ ≤ 4 * (2 * v) * (A * L) ^ 3 / ρ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hρ0.le
    have h6 : v ≤ L ^ 3 * v := le_mul_of_one_le_left hv0 (one_le_pow₀ hL)
    have e : B * L ^ 3 * v = 4 * (2 * v) * (A * L) ^ 3 / ρ + L ^ 3 * v := by
      rw [hB]; ring
    rw [e]
    linarith
  set σ : ℝ := ε₀ / L ^ 3 with hσ
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hL0 : 0 < L ^ 3 := lt_of_lt_of_le one_pos hL3
  have hσ0 : 0 < σ := div_pos hε0 hL0
  have hσε : σ ≤ ε₀ := div_le_self hε0.le hL3
  set s : ℝ := if t₀ ≤ 0 then 1 else -1 with hs
  set t : Fin 8 → ℝ := fun i => t₀ + s * ((i : ℕ) * σ) with ht
  have hi7 : ∀ i : Fin 8, ((i : ℕ) : ℝ) * σ ≤ 7 * σ := by
    intro i
    refine mul_le_mul_of_nonneg_right ?_ hσ0.le
    exact_mod_cast Nat.lt_succ_iff.1 i.isLt
  have hiσ : ∀ i : Fin 8, 0 ≤ ((i : ℕ) : ℝ) * σ := fun i => by positivity
  have htρ : ∀ i, |t i| ≤ ρ := by
    intro i
    have h1 := hi7 i
    have h2 := hiσ i
    have h3 : 7 * σ ≤ ρ := by linarith
    rw [abs_le]
    simp only [ht, hs]
    split
    · constructor <;> linarith [ht₀.1, ht₀.2]
    · constructor <;> linarith [ht₀.1, ht₀.2]
  have hsabs : |s| = 1 := by
    rw [hs]; split <;> simp
  have ht0 : t 0 = t₀ := by simp [ht]
  refine ⟨t, htρ, ?_, ?_, ?_⟩
  · intro i j hij
    have e : t i - t j = s * ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * σ) := by
      simp only [ht]; ring
    rw [e, abs_mul, hsabs, one_mul, abs_mul, abs_of_pos hσ0]
    refine le_mul_of_one_le_left hσ0.le ?_
    have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast Fin.val_ne_of_ne hij
    exact_mod_cast Int.one_le_abs hne
  · rw [ht0]; exact h0v
  · intro i
    rw [ht0, ← hv]
    have hmv' := (convex_Icc (-ρ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => Φ y) (f' := fun y : ℝ => deriv Φ y) (C := B * L ^ 3 * v)
      (x := t₀) (y := t i)
      (fun x hx => (hderΦ x (abs_le.2 hx)).hasDerivWithinAt)
      (fun x hx => hderiv x (abs_le.2 hx)) ht₀ (abs_le.1 (htρ i))
    refine hmv'.trans ?_
    have hdist : ‖t i - t₀‖ ≤ 7 * σ := by
      have e : t i - t₀ = s * (((i : ℕ) : ℝ) * σ) := by
        simp only [ht]; ring
      rw [Real.norm_eq_abs, e, abs_mul, hsabs, one_mul, abs_of_nonneg (hiσ i)]
      exact hi7 i
    refine (mul_le_mul_of_nonneg_left hdist (by positivity)).trans ?_
    have e : B * L ^ 3 * v * (7 * σ) = 7 * (B * ε₀) * v := by
      rw [hσ]; field_simp
    have h700 : B * ε₀ ≤ 1 / 700 := by
      refine (mul_le_mul_of_nonneg_left hε3 hB0.le).trans (le_of_eq ?_)
      field_simp
    have := mul_le_mul_of_nonneg_right h700 hv0
    rw [e]
    linarith

end Results.Wall
