import Results.Exchange.Limit.Step

/-! Package B23: Cauchy-Schwarz on the slab with the weight `ω`, and Caccioppoli for `D φ`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Limit

variable {n : ℕ} {C : Fin n → E3} {a : ℝ} {p q : Fin n}

/-- The slab `|s| ≤ 2`. -/
def Sl (C : Fin n → E3) (a : ℝ) (p q : Fin n) : Set (Pos n) := {x | |slab C a p q x| ≤ 2}

/-- The slab coordinate is continuous. -/
theorem continuous_slab (C : Fin n → E3) (a : ℝ) (p q : Fin n) :
    Continuous fun x : Pos n => slab C a p q x := by
  simp only [← Flux.slabL_apply]
  exact (Flux.slabL C a p q).continuous

/-- The slab is measurable. -/
theorem measurableSet_Sl (C : Fin n → E3) (a : ℝ) (p q : Fin n) : MeasurableSet (Sl C a p q) :=
  (isClosed_le (continuous_slab C a p q).abs continuous_const).measurableSet

/-- `ω` is positive. -/
theorem omg_pos (C : Fin n → E3) (p q : Fin n) (x : Pos n) : 0 < omg C p q x := Real.exp_pos _

/-- `ω` is continuous. -/
theorem continuous_omg (C : Fin n → E3) (p q : Fin n) : Continuous (omg C p q) := by
  unfold omg
  fun_prop

/-- `ω` is bounded. -/
theorem omg_le (C : Fin n → E3) (p q : Fin n) (x : Pos n) :
    omg C p q x ≤ Real.exp (2 * ‖C q - C p‖) := by
  refine Real.exp_le_exp.2 ?_
  have h1 := norm_sub_le_norm_sub_add_norm_sub (x p) (C q) (C p)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (x q) (C p) (C q)
  rw [norm_sub_rev (C p) (C q)] at h2
  linarith

/-- Exchanging `p` and `q` inverts `ω`. -/
theorem omg_swap (C : Fin n → E3) (p q : Fin n) (x : Pos n) :
    omg C p q x * omg C p q (x ∘ Equiv.swap p q) = 1 := by
  unfold omg
  rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← Real.exp_add, ← Real.exp_zero]
  congr 1
  ring

/-- A finite value of `N` gives an `L²` function. -/
theorem weighted {g : Pos n → ℝ} (hg : AEStronglyMeasurable g volume) {T : Set (Pos n)}
    (hT : MeasurableSet T) {t : ℝ} (ht : 0 ≤ t)
    (h : Nsl C a p q g T ≤ ENNReal.ofReal t) :
    MemLp ((T ∩ Sl C a p q).indicator fun x => g x * √(omg C p q x)) 2 volume ∧
      ∫ x, ((T ∩ Sl C a p q).indicator (fun x => g x * √(omg C p q x)) x) ^ 2 ≤ t := by
  set F := (T ∩ Sl C a p q).indicator fun x => g x * √(omg C p q x) with hF
  have hm : AEStronglyMeasurable F volume :=
    (hg.mul (continuous_omg C p q).sqrt.aestronglyMeasurable).indicator
      (hT.inter (measurableSet_Sl C a p q))
  have hl : ∫⁻ x, ENNReal.ofReal (F x ^ 2) = Nsl C a p q g T := by
    unfold Nsl
    change _ = ∫⁻ x in T ∩ Sl C a p q, ENNReal.ofReal (g x ^ 2 * omg C p q x)
    rw [← lintegral_indicator (hT.inter (measurableSet_Sl C a p q))]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ T ∩ Sl C a p q
    · rw [hF, Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_pow,
        Real.sq_sqrt (omg_pos C p q x).le]
    · rw [hF, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  have h0 : 0 ≤ᵐ[volume] fun x => F x ^ 2 := Eventually.of_forall fun x => sq_nonneg _
  have hi : Integrable fun x => F x ^ 2 := by
    refine ⟨hm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, hl]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 (hm.pow 2), hl]
  exact ENNReal.toReal_le_of_le_ofReal ht h

/-- Cauchy-Schwarz on the slab, (9.1). -/
theorem cs_slab {g g' : Pos n → ℝ}
    (hg : AEStronglyMeasurable g volume) (hg' : AEStronglyMeasurable g' volume)
    (h0 : ∀ x, 0 ≤ g x) (h0' : ∀ x, 0 ≤ g' x) {T : Set (Pos n)} (hT : MeasurableSet T) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : Nsl C a p q g T ≤ ENNReal.ofReal t)
    (h' : Nsl C a p q g' Set.univ ≤ ENNReal.ofReal u) :
    Integrable ((T ∩ Sl C a p q).indicator fun x => g x * g' (x ∘ Equiv.swap p q)) ∧
      ∫ x, (T ∩ Sl C a p q).indicator (fun x => g x * g' (x ∘ Equiv.swap p q)) x
        ≤ √t * √u := by
  set σ := Equiv.swap p q with hσ
  obtain ⟨m1, i1⟩ := weighted hg hT ht h
  obtain ⟨m2, i2⟩ := weighted hg' MeasurableSet.univ hu h'
  set F := (T ∩ Sl C a p q).indicator fun x => g x * √(omg C p q x) with hF
  set H := (Set.univ ∩ Sl C a p q).indicator fun x => g' x * √(omg C p q x) with hH
  have m3 : MemLp (fun x => H (x ∘ σ)) 2 volume :=
    m2.comp_measurePreserving (measurePreserving_comp_perm σ)
  have key : ∀ x, F x * H (x ∘ σ)
      = (T ∩ Sl C a p q).indicator (fun x => g x * g' (x ∘ σ)) x := by
    intro x
    by_cases hx : x ∈ T ∩ Sl C a p q
    · have hx' : x ∘ σ ∈ Set.univ ∩ Sl C a p q := by
        refine ⟨Set.mem_univ _, ?_⟩
        have e : slab C a p q (x ∘ σ) = -slab C a p q x := by
          simp only [slab, hσ, Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          rw [← inner_neg_left, neg_sub]
        change |slab C a p q (x ∘ σ)| ≤ 2
        rw [e, abs_neg]
        exact hx.2
      rw [hF, hH, Set.indicator_of_mem hx, Set.indicator_of_mem hx', Set.indicator_of_mem hx,
        mul_mul_mul_comm, ← Real.sqrt_mul (omg_pos C p q x).le, omg_swap, Real.sqrt_one, mul_one]
    · rw [hF, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  refine ⟨(m1.integrable_mul m3).congr (Eventually.of_forall key), ?_⟩
  have F0 : ∀ x, 0 ≤ F x := fun x =>
    Set.indicator_nonneg (fun y _ => mul_nonneg (h0 y) (Real.sqrt_nonneg _)) x
  have H0 : ∀ x, 0 ≤ H x := fun x =>
    Set.indicator_nonneg (fun y _ => mul_nonneg (h0' y) (Real.sqrt_nonneg _)) x
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (p := 2) (q := 2)
    (f := F) (g := fun x => H (x ∘ σ)) Real.HolderConjugate.two_two
    (Eventually.of_forall F0) (Eventually.of_forall fun x => H0 _)
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  rw [← integral_congr_ae (Eventually.of_forall key)]
  refine hcs.trans (mul_le_mul (Real.sqrt_le_sqrt i1) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Flux.integral_perm σ fun x => H x ^ 2]
  exact i2

/-- `(D φ)² ≤ 2 |∇φ|²`. -/
theorem Dgr_sq_le (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q) (G : Ground C a) (x : Pos n) :
    Dgr G p q x ^ 2 ≤ 2 * ∑ j, ∑ b, G.dφ j b x ^ 2 := by
  have he := Flux.norm_ax ha hC hpq
  have h1 : ∑ b, ax C a p q b ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, he, one_pow]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ax C a p q b)
    (fun b => G.dφ q b x - G.dφ p b x)
  rw [h1, one_mul] at h2
  refine h2.trans ?_
  have h3 : ∑ b, G.dφ p b x ^ 2 + ∑ b, G.dφ q b x ^ 2 ≤ ∑ j, ∑ b, G.dφ j b x ^ 2 :=
    Finset.add_le_sum (f := fun j => ∑ b, G.dφ j b x ^ 2)
      (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
      (Finset.mem_univ q) hpq
  have h4 : ∑ b, (G.dφ q b x - G.dφ p b x) ^ 2
      ≤ 2 * (∑ b, G.dφ p b x ^ 2 + ∑ b, G.dφ q b x ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    nlinarith [sq_nonneg (G.dφ q b x + G.dφ p b x)]
  linarith

/-- `D φ` is measurable. -/
theorem memLp_Dgr (G : Ground C a) (p q : Fin n) : MemLp (fun x => Dgr G p q x) 2 volume := by
  unfold Dgr
  exact memLp_finsetSum _ fun b _ =>
    ((Flux.memLp_dphi G q b).sub (Flux.memLp_dphi G p b)).const_mul _

/-- Caccioppoli's inequality and Cauchy-Schwarz for `∫ θ |D φ| φ_q`. -/
theorem drift_bound (ha : 1 ≤ a) (hC : Equi a C) (hpq : p ≠ q) (G : Ground C a) {A : ℝ}
    (hA : 0 ≤ A) (hE : |E1 C a| ≤ n)
    (cac : |E1 C a| ≤ n → ∀ (G : Ground C a) (p q : Fin n) (θ θ₁ : Pos n → ℝ), ContDiff ℝ 1 θ →
      Continuous θ₁ → (∀ x, ‖fderiv ℝ θ x‖ ≤ θ₁ x) → (∃ M, ∀ x, |θ x| ≤ M ∧ θ₁ x ≤ M) →
      Integrable (fun x => θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2) ∧
      ∫ x, θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2
        ≤ A * ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2)
    {θ : Pos n → ℝ} {K : ℝ} (hθ : Nice θ K) {T : Set (Pos n)} (hT : MeasurableSet T)
    (hsupp : ∀ x, θ x ≠ 0 → x ∈ T ∩ Sl C a p q) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : Nsl C a p q G.φ T ≤ ENNReal.ofReal t)
    (h' : Nsl C a p q G.φ Set.univ ≤ ENNReal.ofReal u) :
    Integrable (fun x => θ x * |Dgr G p q x| * G.φ (x ∘ Equiv.swap p q)) ∧
      ∫ x, θ x * |Dgr G p q x| * G.φ (x ∘ Equiv.swap p q)
        ≤ √(2 * (A * ((1 + K ^ 2) * t))) * √u := by
  have ha0 : 0 < a := by linarith
  have hK : 0 ≤ K := (norm_nonneg _).trans (hθ.deriv_le 0)
  set θ₁ : Pos n → ℝ := fun x => ‖fderiv ℝ θ x‖ with hθ₁
  have hθ1 : ContDiff ℝ 1 θ := hθ.smooth.of_le (by norm_cast)
  have hc1 : Continuous θ₁ := (hθ1.continuous_fderiv one_ne_zero).norm
  have habs : ∀ x, |θ x| = θ x := fun x => abs_of_nonneg (hθ.nonneg x)
  obtain ⟨ci, cb⟩ := cac hE G p q θ θ₁ hθ1 hc1 (fun x => le_rfl)
    ⟨max 1 K, fun x => ⟨by rw [habs]; exact (hθ.le_one x).trans (le_max_left _ _),
      (hθ.deriv_le x).trans (le_max_right _ _)⟩⟩
  -- the right side of Caccioppoli
  obtain ⟨m1, i1⟩ := weighted (Flux.memLp_phi G).aestronglyMeasurable hT ht h
  have hR : ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2 ≤ (1 + K ^ 2) * t := by
    have hi := m1.integrable_sq
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (by positivity) (omg_pos C p q x).le) (sq_nonneg _))
      (hi.const_mul (1 + K ^ 2)) (Eventually.of_forall fun x => ?_)) ?_
    · beta_reduce
      by_cases h0 : θ x = 0
      · have hmin : IsLocalMin θ x := Eventually.of_forall fun y => h0 ▸ hθ.nonneg y
        have h1 : θ₁ x = 0 := by rw [hθ₁]; simp [hmin.fderiv_eq_zero]
        rw [h0, h1]
        have : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
        rw [this, zero_mul, zero_mul]
        positivity
      · rw [Set.indicator_of_mem (hsupp x h0), mul_pow, Real.sq_sqrt (omg_pos C p q x).le,
          mul_assoc, mul_comm (omg C p q x)]
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_)
          (mul_nonneg (sq_nonneg _) (omg_pos C p q x).le)
        · exact pow_le_one₀ (hθ.nonneg x) (hθ.le_one x)
        · exact pow_le_pow_left₀ (norm_nonneg _) (hθ.deriv_le x) 2
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left i1 (by positivity)
  have hcac : ∫ x, θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2 ≤ A * ((1 + K ^ 2) * t) :=
    cb.trans (mul_le_mul_of_nonneg_left hR hA)
  -- the weighted norm of θ |D φ|
  set g : Pos n → ℝ := fun x => θ x * |Dgr G p q x| with hg
  have hgm : AEStronglyMeasurable g volume :=
    hθ1.continuous.aestronglyMeasurable.mul (memLp_Dgr G p q).aestronglyMeasurable.norm
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (hθ.nonneg x) (abs_nonneg _)
  have ht2 : 0 ≤ 2 * (A * ((1 + K ^ 2) * t)) := by positivity
  have hN : Nsl C a p q g Set.univ ≤ ENNReal.ofReal (2 * (A * ((1 + K ^ 2) * t))) := by
    have hpt : ∀ x, g x ^ 2 * omg C p q x
        ≤ 2 * (θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2) := by
      intro x
      have h := mul_le_mul_of_nonneg_left (Dgr_sq_le ha0 hC hpq G x)
        (mul_nonneg (sq_nonneg (θ x)) (omg_pos C p q x).le)
      rw [hg]
      beta_reduce
      rw [mul_pow, sq_abs]
      linarith
    refine le_trans (setLIntegral_le_lintegral _ _) ?_
    refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (ci.const_mul 2)
      (Eventually.of_forall fun x => mul_nonneg zero_le_two (mul_nonneg
        (mul_nonneg (sq_nonneg _) (omg_pos C p q x).le)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcac zero_le_two)
  obtain ⟨j1, j2⟩ := cs_slab hgm (Flux.memLp_phi G).aestronglyMeasurable hg0 G.nonneg
    MeasurableSet.univ ht2 hu hN h'
  have e : (Set.univ ∩ Sl C a p q).indicator (fun x => g x * G.φ (x ∘ Equiv.swap p q))
      = fun x => θ x * |Dgr G p q x| * G.φ (x ∘ Equiv.swap p q) := by
    funext x
    by_cases h0 : θ x = 0
    · rw [h0]
      simp [hg, h0]
    · rw [Set.indicator_of_mem (Set.mem_inter (Set.mem_univ x) (hsupp x h0).2)]
  rw [e] at j1 j2
  exact ⟨j1, j2⟩

end Results.Exchange.Limit
