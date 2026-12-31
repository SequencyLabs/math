import Results.Exchange.Limit.Psi
import Results.Exchange.Limit.Identity
import Results.Exchange.Uniform
import Results.Exchange.Integral
import Results.Exchange.Imports

/-! Package B23 of `notes/B/PLAN.md`: the limit of the exchange integrals (section 10). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

open Limit

variable {n : ℕ}

/-- For large `a` the nuclei are far from the core of `M_d`. -/
theorem Limit.eventually_far {d : ℝ} (hd : 0 < d) :
    ∀ᶠ a in atTop, 1 + 1 / d + √a / d < d * a := by
  have h1 : Tendsto (fun a : ℝ => (1 + 1 / d) / a + (1 / d) / √a) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add
      (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  rw [add_zero] at h1
  filter_upwards [h1.eventually_lt_const hd, eventually_gt_atTop 0] with a ha ha0
  have hs : 0 < √a := Real.sqrt_pos.2 ha0
  have h2 : ((1 + 1 / d) / a + (1 / d) / √a) * a = 1 + 1 / d + √a / d := by
    have hss : √a * √a = a := Real.mul_self_sqrt ha0.le
    have e : (1 / d) / √a * a = √a / d := by
      calc (1 / d) / √a * a = (1 / d) / √a * (√a * √a) := by rw [hss]
        _ = √a / d := by field_simp
    rw [add_mul, div_mul_cancel₀ _ ha0.ne', e]
  rw [← h2]
  exact mul_lt_mul_of_pos_right ha ha0

/-- `D` of a differentiable function, written with the gradients of the electrons. -/
theorem Limit.inner_gradi {C : Fin n → E3} {a : ℝ} {p q : Fin n} {f : Pos n → ℝ} {x : Pos n}
    (hf : DifferentiableAt ℝ f x) :
    inner ℝ (ax C a p q) (gradi q f x - gradi p f x) = fderiv ℝ f x (vdir C a p q) := by
  have key : ∀ i : Fin n, inner ℝ (ax C a p q) (gradi i f x)
      = fderiv ℝ f x (Pi.single i (ax C a p q)) := by
    intro i
    have hu := hasFDerivAt_update (𝕜 := ℝ) x (i := i) (x i)
    have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact hf.hasFDerivAt
    have hc := hf'.comp (x i) hu
    unfold gradi gradient
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ (f ∘ Function.update x i) (x i) (ax C a p q) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [inner_sub_right, key, key, vdir, map_sub]

/-- The second derivative of `zet` lives in `[-1, 1]`. -/
theorem Limit.abs_le_of_deriv2_zet {s : ℝ} (h : deriv (deriv zet) s ≠ 0) : |s| ≤ 1 := by
  by_contra hs
  rw [not_le] at hs
  refine h ?_
  have e : deriv zet =ᶠ[𝓝 s] fun _ => 0 := by
    have ho : IsOpen {t : ℝ | 1 < |t|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [ho.mem_nhds hs] with t ht
    by_contra hne
    exact absurd (abs_le_of_deriv_zet hne) (not_le.2 ht)
  rw [e.deriv_eq, deriv_const]

/-- The cut-off in the slab coordinate. -/
theorem Limit.nice_eta {C : Fin n → E3} {a : ℝ} {p q : Fin n} (ha : 0 < a) (hC : Equi a C)
    (hpq : p ≠ q) : Nice (bump (Flux.slabL C a p q) (0 : ℝ) 1 2) (4 * Bst) := by
  refine nice_factor _ _ zero_le_one one_lt_two zero_le_two (fun x => ?_) (by norm_num)
  rw [Flux.slabL_apply, slab, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Flux.norm_ax ha hC hpq, mul_one, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm x q) (norm_le_pi_norm x p))

/-- Section 10 for one ground state, with all the inputs at one value of `a`. -/
theorem Limit.limit_at {C : Fin n → E3} {a d δ A A0 M1 M2 Ad S I : ℝ} {p q : Fin n}
    (ha : 8 < a) (hC : Equi a C) (hpq : p ≠ q) (G : Ground C a) (hd : 0 < d) (hd' : d ≤ 1 / 32)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hA : 0 ≤ A) (hA0 : 0 ≤ A0) (hS : 0 < S)
    (hM1 : ∀ s, |deriv zet s| ≤ M1) (hM2 : ∀ s, |deriv (deriv zet) s| ≤ M2)
    (had : 4 / (d / 4) ^ 2 ≤ a) (hfar : 1 + 1 / d + √a / d < d * a)
    (hfar4 : 1 + 1 / (d / 4) + √a / (d / 4) < d / 4 * a) (hE : |E1 C a| ≤ n)
    (cac : |E1 C a| ≤ n → ∀ (G : Ground C a) (p q : Fin n) (θ θ₁ : Pos n → ℝ), ContDiff ℝ 1 θ →
      Continuous θ₁ → (∀ x, ‖fderiv ℝ θ x‖ ≤ θ₁ x) → (∃ M, ∀ x, |θ x| ≤ M ∧ θ₁ x ≤ M) →
      Integrable (fun x => θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2) ∧
      ∫ x, θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2
        ≤ A * ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2)
    (hall : Nsl C a p q G.φ Set.univ ≤ ENNReal.ofReal (A0 * S))
    (hout2 : Nsl C a p q G.φ (Mdel C a p q (2 * d))ᶜ ≤ ENNReal.ofReal (δ ^ 2 * S))
    (hout4 : Nsl C a p q G.φ (Mdel C a p q (4 * d))ᶜ ≤ ENNReal.ofReal (δ ^ 2 * S))
    (huni : ∀ᵐ x, x ∈ Mdel C a p q d → |G.φ x - Phi C a p q x| ≤ δ ^ 2 * Phi C a p q x)
    (hreg : ∀ y ∈ Mdel C a p q (d / 4), y ∉ sing C → ContDiffAt ℝ 2 (Phi C a p q) y)
    (hdr : ∀ x ∈ Mdel C a p q d, x ∉ sing C → ContDiffAt ℝ 2 (Phi C a p q) x ∧
      |inner ℝ (ax C a p q) (gradi q (Phi C a p q) x - gradi p (Phi C a p q) x)
        - 2 * Phi C a p q x| ≤ Ad / √a * Phi C a p q x)
    (hAd : Ad / √a ≤ δ ^ 2)
    (hI : |2 * (∫ x in Mdel C a p q (2 * d), deriv zet (slab C a p q x) * Phi C a p q x
        * Phi C a p q (x ∘ Equiv.swap p q)) - I| ≤ δ ^ 2 * S) :
    |tex C a G.φ p q - I|
      ≤ (M1 * (√(2 * (A * (1 + (4 * Bst + Kc n) ^ 2))) * √A0) + 8 * M1 * √A0) * δ * S
        + (10 * M1 * A0 + 1
          + 2 * M1 * (√(2 * (A * (1 + (4 * Bst + Kc n) ^ 2))) * √A0) * √A0
          + 4 * M2 * A0) * δ ^ 2 * S := by
  set σ := Equiv.swap p q with hσ
  set K0 : ℝ := 4 * Bst + Kc n with hK0
  set Q : ℝ := √(2 * (A * (1 + K0 ^ 2))) * √A0 with hQ
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hd4 : d < 1 / 4 := by linarith
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hδh : δ ^ 2 ≤ 1 / 2 := by nlinarith
  have had' : 4 / d ^ 2 ≤ a :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)) had
  have had2 : 4 / (2 * d) ^ 2 ≤ a :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hd.le (by linarith) 2)) had'
  have hxx : ∀ x : Pos n, (x ∘ σ) ∘ σ = x := fun x => funext fun i => by
    simp [hσ, Equiv.swap_apply_self]
  have mp := measurePreserving_comp_perm (N := n) σ
  -- the cut-offs
  have hΘ := nice_cut (d := d) hd hd4 had' hC hpq
  have hΘ2 := nice_cut (d := 2 * d) (by positivity) (by linarith) had2 hC hpq
  set Θ := cut C a p q d with hΘdef
  set η : Pos n → ℝ := bump (Flux.slabL C a p q) (0 : ℝ) 1 2 with hηdef
  have hη : Nice η (4 * Bst) := nice_eta ha0 hC hpq
  set θ : Pos n → ℝ := fun x => η x * (1 - cut C a p q (2 * d) x) with hθdef
  have hθ : Nice θ K0 := hη.mul hΘ2.one_sub
  have hηK : Nice η K0 := hη.mono (le_add_of_nonneg_right (Kc_nonneg n))
  have η1 : ∀ x, |slab C a p q x| ≤ 1 → η x = 1 := fun x hx =>
    bump_eq_one _ _ zero_le_one one_lt_two
      (by rw [sub_zero, Real.norm_eq_abs, Flux.slabL_apply]; exact hx)
  have ηS : ∀ x, η x ≠ 0 → x ∈ Sl C a p q := fun x hx => by
    have h := lt_of_bump_ne_zero _ _ zero_le_one one_lt_two hx
    rw [sub_zero, Real.norm_eq_abs, Flux.slabL_apply] at h
    exact h.le
  have ησ : ∀ x, η (x ∘ σ) = η x := fun x => by
    simp only [hηdef, bump, Flux.slabL_apply, hσ, slab_swap, sub_zero, norm_neg]
  have Mm : ∀ e, MeasurableSet (Mdel C a p q e) := fun e =>
    (isClosed_core C a p q e).measurableSet
  have hSl := measurableSet_Sl C a p q
  have hu : 0 ≤ A0 * S := mul_nonneg hA0 hS.le
  have ht : 0 ≤ δ ^ 2 * S := mul_nonneg hδ2.le hS.le
  -- the functions
  have hφ := Flux.memLp_phi G
  have hφσ : MemLp (fun x => G.φ (x ∘ σ)) 2 volume := hφ.comp_measurePreserving mp
  have hL := locallyLipschitz_Psi ha0 hC hpq hd (by linarith) had hfar4 hreg
  have hc := hasCompactSupport_Psi (d := d) ha0 hC hpq hd (by linarith)
  set Ψ := Psi C a p q d with hΨdef
  set Φ := Phi C a p q with hΦdef
  have Φpos : ∀ x, 0 < Φ x := fun x => mul_pos
    (Finset.prod_pos fun _ _ => div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos))
    (Real.exp_pos _)
  have hz1c : Continuous fun x : Pos n => deriv zet (slab C a p q x) :=
    contDiff_deriv_zet.continuous.comp (continuous_slab C a p q)
  obtain ⟨J1, J2, J3, J4, hparts⟩ := parts ha0 hC hpq G hd hd4 hΘ.smooth hL hc
  -- the whole integral
  have i0 : Integrable fun x => deriv zet (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ) :=
    (Flux.integrable_bdd3 hz1c ⟨M1, fun x => hM1 _⟩ (memLp_Dgr G p q) hφσ).congr
      (Eventually.of_forall fun x => by ring)
  have htex : tex C a G.φ p q
      = (∫ x, (1 - Θ x) * deriv zet (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ))
        + ∫ x, Fz C a p q d x * Dgr G p q x * G.φ (x ∘ σ) := by
    have i1 : Integrable fun x =>
        (1 - Θ x) * deriv zet (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ) :=
      (i0.sub J1).congr (Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, Fz, ← hΘdef, ← hσ]; ring)
    rw [tex_eq ha hC G hpq, ← integral_add i1 J1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Fz, ← hΘdef, ← hσ]
    ring
  -- part 1: outside the cut-off
  obtain ⟨k1, b1⟩ := drift_bound ha1 hC hpq G hA hE cac hθ (Mm (4 * d)).compl
    (fun x hx => by
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hx
      refine ⟨fun hm => h2 ?_, ηS x h1⟩
      have e : (4 : ℝ) * d = 2 * (2 * d) := by ring
      rw [e] at hm
      rw [cut_eq_one ha0 (by positivity) (by linarith) hm.2, sub_self])
    ht hu hout4 hall
  have P1 : |∫ x, (1 - Θ x) * deriv zet (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ)|
      ≤ M1 * Q * δ * S := by
    have h : ∀ x, ‖(1 - Θ x) * deriv zet (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ)‖
        ≤ M1 * (θ x * |Dgr G p q x| * G.φ (x ∘ σ)) := by
      intro x
      have hr : 0 ≤ θ x * |Dgr G p q x| * G.φ (x ∘ σ) :=
        mul_nonneg (mul_nonneg (hθ.nonneg x) (abs_nonneg _)) (G.nonneg _)
      by_cases h0 : (1 - Θ x) * deriv zet (slab C a p q x) = 0
      · rw [h0, zero_mul, zero_mul, norm_zero]
        exact mul_nonneg hM10 hr
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
      have hθ1 : θ x = 1 := by
        have h3 : cut C a p q (2 * d) x = 0 := by
          by_contra h3
          refine h1 ?_
          have hc := core_of_cut ha0 (by positivity) (by linarith) h3
          rw [hΘdef, cut_eq_one ha0 hd hd4 hc, sub_self]
        rw [hθdef]
        simp only [h3, sub_zero, mul_one]
        exact η1 x (abs_le_of_deriv_zet h2)
      have h4 : |1 - Θ x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 (hΘ.le_one x))]
        exact sub_le_self _ (hΘ.nonneg x)
      rw [hθ1, one_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (G.nonneg (x ∘ σ)), ← mul_assoc M1]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        (G.nonneg _)
      exact (mul_le_mul h4 (hM1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (k1.const_mul M1) (Eventually.of_forall h)).trans ?_
    rw [integral_const_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (b1.trans_eq ?_) hM10
    have e : 2 * (A * ((1 + K0 ^ 2) * (δ ^ 2 * S)))
        = 2 * (A * (1 + K0 ^ 2)) * δ ^ 2 * S := by ring
    have h0 : 0 ≤ 2 * (A * (1 + K0 ^ 2)) := by positivity
    rw [e, Real.sqrt_mul (mul_nonneg h0 hδ2.le), Real.sqrt_mul h0, Real.sqrt_sq hδ.le,
      Real.sqrt_mul hA0, hQ]
    linear_combination (√(2 * (A * (1 + K0 ^ 2))) * √A0 * δ) * Real.mul_self_sqrt hS.le
  -- the pointwise facts on the support of `F`
  have core : ∀ᵐ x, Θ x ≠ 0 → |slab C a p q x| ≤ 1 →
      (Ψ x = Φ x ∧ Ψ (x ∘ σ) = Φ (x ∘ σ) ∧ fderiv ℝ Ψ x = fderiv ℝ Φ x) ∧
      (|G.φ x - Φ x| ≤ δ ^ 2 * Φ x ∧ |G.φ (x ∘ σ) - Φ (x ∘ σ)| ≤ δ ^ 2 * Φ (x ∘ σ)) ∧
      |fderiv ℝ Φ x (vdir C a p q) - 2 * Φ x| ≤ δ ^ 2 * Φ x := by
    have hne : ∀ᵐ x : Pos n, ∀ k, x k ≠ C k := by
      rw [ae_all_iff]
      exact fun k => Measure.ae_eval_ne (μ := fun _ : Fin n => (volume : Measure E3)) k (C k)
    filter_upwards [huni, mp.quasiMeasurePreserving.ae huni, hne] with x h1 h2 h3 hΘx hs
    have hcore : Core C a p q d x := core_of_cut ha0 hd hd4 hΘx
    have hcoreσ : Core C a p q d (x ∘ σ) :=
      core_of_cut ha0 hd hd4 (by rw [hσ, cut_swap]; exact hΘx)
    have hsσ : |slab C a p q (x ∘ σ)| ≤ 1 := by rwa [hσ, slab_swap, abs_neg]
    have hm : x ∈ Mdel C a p q d := ⟨hs.trans one_le_two, hcore⟩
    have hmσ : x ∘ σ ∈ Mdel C a p q d := ⟨hsσ.trans one_le_two, hcoreσ⟩
    have e := Psi_eventuallyEq ha0 hd hd4 hs hcore
    have eσ := Psi_eventuallyEq ha0 hd hd4 hsσ hcoreσ
    have hns : x ∉ sing C :=
      not_sing ha0 hC hpq hd hfar (hs.trans one_le_two) hcore fun k _ _ => h3 k
    obtain ⟨hcd, hdd⟩ := hdr x hm hns
    refine ⟨⟨e.eq_of_nhds, eσ.eq_of_nhds, e.fderiv_eq⟩, ⟨h1 hm, h2 hmσ⟩, ?_⟩
    rw [inner_gradi (hcd.differentiableAt two_ne_zero)] at hdd
    exact hdd.trans (mul_le_mul_of_nonneg_right hAd (Φpos x).le)
  have dbl : ∀ x, |G.φ x - Φ x| ≤ δ ^ 2 * Φ x → Φ x ≤ 2 * G.φ x := fun x h => by
    have h1 := (abs_le.1 h).1
    have h2 := mul_le_mul_of_nonneg_right hδh (Φpos x).le
    linarith
  -- the two integrals of `φ φ_q`
  obtain ⟨hi, hb⟩ := cs_slab (C := C) (a := a) (p := p) (q := q) hφ.aestronglyMeasurable
    hφ.aestronglyMeasurable G.nonneg G.nonneg MeasurableSet.univ hu hu hall hall
  obtain ⟨oi, ob⟩ := cs_slab (C := C) (a := a) (p := p) (q := q) hφ.aestronglyMeasurable
    hφ.aestronglyMeasurable G.nonneg G.nonneg (Mm (2 * d)).compl ht hu hout2 hall
  set h1f := (Set.univ ∩ Sl C a p q).indicator fun x => G.φ x * G.φ (x ∘ σ) with h1def
  set h2f := ((Mdel C a p q (2 * d))ᶜ ∩ Sl C a p q).indicator
    fun x => G.φ x * G.φ (x ∘ σ) with h2def
  have h1v : ∀ x, x ∈ Sl C a p q → h1f x = G.φ x * G.φ (x ∘ σ) := fun x hx =>
    Set.indicator_of_mem (Set.mem_inter (Set.mem_univ x) hx) _
  have h10 : ∀ x, 0 ≤ h1f x := fun x =>
    Set.indicator_nonneg (fun y _ => mul_nonneg (G.nonneg _) (G.nonneg _)) x
  have h20 : ∀ x, 0 ≤ h2f x := fun x =>
    Set.indicator_nonneg (fun y _ => mul_nonneg (G.nonneg _) (G.nonneg _)) x
  have hb' : ∫ x, h1f x ≤ A0 * S := hb.trans_eq (Real.mul_self_sqrt hu)
  have ob' : ∫ x, h2f x ≤ δ * √A0 * S := by
    refine ob.trans_eq ?_
    rw [Real.sqrt_mul hδ2.le, Real.sqrt_sq hδ.le, Real.sqrt_mul hA0]
    linear_combination (δ * √A0) * Real.mul_self_sqrt hS.le
  -- part 2: the main term
  set g : Pos n → ℝ := fun x => deriv zet (slab C a p q x) * Φ x * Φ (x ∘ σ) with hgdef
  set m : Pos n → ℝ := (Mdel C a p q (2 * d)).indicator g with hmdef
  have mem2 : ∀ x ∈ Mdel C a p q (2 * d), Θ x = 1 := fun x hx =>
    cut_eq_one ha0 hd hd4 hx.2
  have im : Integrable m := by
    have hΨ2 : MemLp Ψ 2 volume := hL.continuous.memLp_of_hasCompactSupport hc
    have i : Integrable fun x => deriv zet (slab C a p q x) * (Ψ x * Ψ (x ∘ σ)) :=
      Flux.integrable_bdd3 hz1c ⟨M1, fun x => hM1 _⟩ hΨ2 (hΨ2.comp_measurePreserving mp)
    refine (i.indicator (Mm (2 * d))).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Mdel C a p q (2 * d)
    swap
    · rw [hmdef, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rw [hmdef, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    by_cases hz : deriv zet (slab C a p q x) = 0
    · simp only [hgdef, hz, zero_mul]
    have hs := abs_le_of_deriv_zet hz
    have hsσ : |slab C a p q (x ∘ σ)| ≤ 1 := by rwa [hσ, slab_swap, abs_neg]
    have hcore : Core C a p q d x := core_of_cut ha0 hd hd4
      (show Θ x ≠ 0 by rw [mem2 x hx]; exact one_ne_zero)
    have hcoreσ : Core C a p q d (x ∘ σ) := core_of_cut ha0 hd hd4
      (by rw [hσ, cut_swap, ← hΘdef, mem2 x hx]; exact one_ne_zero)
    have e1 : Ψ x = Φ x := (Psi_eventuallyEq ha0 hd hd4 hs hcore).eq_of_nhds
    have e2 : Ψ (x ∘ σ) = Φ (x ∘ σ) := (Psi_eventuallyEq ha0 hd hd4 hsσ hcoreσ).eq_of_nhds
    simp only [hgdef, e1, e2, mul_assoc]
  have P2 : |(∫ x, Fz C a p q d x * fderiv ℝ Ψ x (vdir C a p q) * G.φ (x ∘ σ))
        - 2 * ∫ x, m x|
      ≤ 10 * M1 * δ ^ 2 * (A0 * S) + 8 * M1 * (δ * √A0 * S) := by
    have h : ∀ᵐ x, ‖Fz C a p q d x * fderiv ℝ Ψ x (vdir C a p q) * G.φ (x ∘ σ) - 2 * m x‖
        ≤ 10 * M1 * δ ^ 2 * h1f x + 8 * M1 * h2f x := by
      filter_upwards [core] with x hx
      have hr : 0 ≤ 10 * M1 * δ ^ 2 * h1f x + 8 * M1 * h2f x :=
        add_nonneg (mul_nonneg (by positivity) (h10 x)) (mul_nonneg (by positivity) (h20 x))
      by_cases h0 : Θ x * deriv zet (slab C a p q x) = 0
      · have hF : Fz C a p q d x = 0 := h0
        have hm0 : m x = 0 := by
          by_cases hx2 : x ∈ Mdel C a p q (2 * d)
          · rw [mem2 x hx2, one_mul] at h0
            rw [hmdef, Set.indicator_of_mem hx2]
            simp only [hgdef, h0, zero_mul]
          · rw [hmdef, Set.indicator_of_notMem hx2]
        rw [hF, hm0, zero_mul, zero_mul, mul_zero, sub_zero, norm_zero]
        exact hr
      obtain ⟨hΘx, hz⟩ := mul_ne_zero_iff.1 h0
      have hs := abs_le_of_deriv_zet hz
      obtain ⟨⟨e1, e2, e3⟩, ⟨u1, u2⟩, u3⟩ := hx hΘx hs
      have hs2 : x ∈ Sl C a p q := hs.trans one_le_two
      have d1 := dbl x u1
      have d2 := dbl (x ∘ σ) u2
      have p1 := (Φpos x).le
      have p2 := (Φpos (x ∘ σ)).le
      have q1 := G.nonneg x
      have q2 := G.nonneg (x ∘ σ)
      have hF : |Fz C a p q d x| ≤ M1 := by
        rw [Fz, abs_mul, ← hΘdef, abs_of_nonneg (hΘ.nonneg x)]
        exact (mul_le_mul (hΘ.le_one x) (hM1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      set D := fderiv ℝ Φ x (vdir C a p q) with hD
      have t1 : |Fz C a p q d x * (D - 2 * Φ x) * G.φ (x ∘ σ)|
          ≤ M1 * (2 * δ ^ 2) * h1f x := by
        rw [abs_mul, abs_mul, abs_of_nonneg q2, h1v x hs2]
        have h3 : |D - 2 * Φ x| ≤ 2 * δ ^ 2 * G.φ x := by
          have := mul_le_mul_of_nonneg_left d1 hδ2.le
          linarith
        refine (mul_le_mul_of_nonneg_right (mul_le_mul hF h3 (abs_nonneg _) hM10) q2).trans_eq ?_
        ring
      have t2 : |2 * Fz C a p q d x * Φ x * (G.φ (x ∘ σ) - Φ (x ∘ σ))|
          ≤ 8 * M1 * δ ^ 2 * h1f x := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg p1, h1v x hs2]
        have h3 : |G.φ (x ∘ σ) - Φ (x ∘ σ)| ≤ δ ^ 2 * (2 * G.φ (x ∘ σ)) :=
          u2.trans (mul_le_mul_of_nonneg_left d2 hδ2.le)
        refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hF zero_le_two) d1 p1
          (by positivity)) h3 (abs_nonneg _) (by positivity)).trans_eq ?_
        ring
      have t3 : |2 * (Fz C a p q d x * Φ x * Φ (x ∘ σ) - m x)| ≤ 8 * M1 * h2f x := by
        by_cases hx2 : x ∈ Mdel C a p q (2 * d)
        · have e : Fz C a p q d x * Φ x * Φ (x ∘ σ) = m x := by
            rw [hmdef, Set.indicator_of_mem hx2, Fz, ← hΘdef, mem2 x hx2, one_mul]
          rw [e, sub_self, mul_zero, abs_zero]
          exact mul_nonneg (by positivity) (h20 x)
        · have e : h2f x = G.φ x * G.φ (x ∘ σ) :=
            Set.indicator_of_mem (Set.mem_inter (Set.mem_compl hx2) hs2) _
          have em : m x = 0 := by rw [hmdef, Set.indicator_of_notMem hx2]
          rw [em, sub_zero, e, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg p1,
            abs_of_nonneg p2]
          refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hF d1 p1 hM10) d2 p2
            (by positivity)) zero_le_two).trans_eq ?_
          ring
      have split : Fz C a p q d x * fderiv ℝ Ψ x (vdir C a p q) * G.φ (x ∘ σ) - 2 * m x
          = Fz C a p q d x * (D - 2 * Φ x) * G.φ (x ∘ σ)
            + 2 * Fz C a p q d x * Φ x * (G.φ (x ∘ σ) - Φ (x ∘ σ))
            + 2 * (Fz C a p q d x * Φ x * Φ (x ∘ σ) - m x) := by
        rw [e3, ← hD]; ring
      rw [split, Real.norm_eq_abs]
      refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans_eq ?_)
      ring
    have J2' := J2
    rw [← integral_const_mul, ← integral_sub J2' (im.const_mul 2), ← Real.norm_eq_abs]
    have ib : Integrable fun x => 10 * M1 * δ ^ 2 * h1f x + 8 * M1 * h2f x :=
      (hi.const_mul _).add (oi.const_mul _)
    refine (norm_integral_le_of_norm_le ib h).trans ?_
    rw [integral_add (hi.const_mul _) (oi.const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb' (by positivity))
      (mul_le_mul_of_nonneg_left ob' (by positivity))
  -- part 2: the error with `D φ_q`
  obtain ⟨k2, b2⟩ := drift_bound ha1 hC hpq G hA hE cac hηK MeasurableSet.univ
    (fun x hx => ⟨Set.mem_univ _, ηS x hx⟩) hu hu hall hall
  have P3 : |∫ x, Fz C a p q d x * (G.φ x - Ψ x) * Dgr G p q (x ∘ σ)|
      ≤ 2 * M1 * δ ^ 2 * (Q * √A0 * S) := by
    set k : Pos n → ℝ := fun x => η x * |Dgr G p q x| * G.φ (x ∘ σ) with hkdef
    have h : ∀ᵐ x, ‖Fz C a p q d x * (G.φ x - Ψ x) * Dgr G p q (x ∘ σ)‖
        ≤ 2 * M1 * δ ^ 2 * k (x ∘ σ) := by
      filter_upwards [core] with x hx
      have ek : k (x ∘ σ) = η x * |Dgr G p q (x ∘ σ)| * G.φ x := by
        simp only [hkdef, ησ, hxx]
      have hr : 0 ≤ k (x ∘ σ) := by
        rw [ek]
        exact mul_nonneg (mul_nonneg (hη.nonneg x) (abs_nonneg _)) (G.nonneg _)
      by_cases h0 : Θ x * deriv zet (slab C a p q x) = 0
      · have hF : Fz C a p q d x = 0 := h0
        rw [hF, zero_mul, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) hr
      obtain ⟨hΘx, hz⟩ := mul_ne_zero_iff.1 h0
      have hs := abs_le_of_deriv_zet hz
      obtain ⟨⟨e1, -, -⟩, ⟨u1, -⟩, -⟩ := hx hΘx hs
      have d1 := dbl x u1
      have hF : |Fz C a p q d x| ≤ M1 := by
        rw [Fz, abs_mul, ← hΘdef, abs_of_nonneg (hΘ.nonneg x)]
        exact (mul_le_mul (hΘ.le_one x) (hM1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h3 : |G.φ x - Ψ x| ≤ δ ^ 2 * (2 * G.φ x) := by
        rw [e1]
        exact u1.trans (mul_le_mul_of_nonneg_left d1 hδ2.le)
      rw [ek, η1 x hs, one_mul, Real.norm_eq_abs, abs_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hF h3 (abs_nonneg _) hM10)
        (abs_nonneg _)).trans_eq ?_
      ring
    have k2' : Integrable k := k2
    have ik : Integrable fun x => k (x ∘ σ) :=
      mp.integrable_comp_of_integrable (g := k) k2'
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (ik.const_mul _) h).trans ?_
    rw [integral_const_mul, Flux.integral_perm σ k]
    refine mul_le_mul_of_nonneg_left (b2.trans_eq ?_) (by positivity)
    have e : 2 * (A * ((1 + K0 ^ 2) * (A0 * S))) = 2 * (A * (1 + K0 ^ 2)) * A0 * S := by ring
    have h0 : 0 ≤ 2 * (A * (1 + K0 ^ 2)) := by positivity
    rw [e, Real.sqrt_mul (mul_nonneg h0 hA0), Real.sqrt_mul h0, Real.sqrt_mul hA0, hQ]
    linear_combination (√(2 * (A * (1 + K0 ^ 2))) * √A0 * √A0) * Real.mul_self_sqrt hS.le
  -- part 2: the term with `ζ''`
  have P4 : |∫ x, Θ x * deriv (deriv zet) (slab C a p q x) * (G.φ x - Ψ x) * G.φ (x ∘ σ)|
      ≤ 2 * M2 * δ ^ 2 * (A0 * S) := by
    have h : ∀ᵐ x,
        ‖Θ x * deriv (deriv zet) (slab C a p q x) * (G.φ x - Ψ x) * G.φ (x ∘ σ)‖
        ≤ 2 * M2 * δ ^ 2 * h1f x := by
      filter_upwards [core] with x hx
      by_cases h0 : Θ x * deriv (deriv zet) (slab C a p q x) = 0
      · rw [h0, zero_mul, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (h10 x)
      obtain ⟨hΘx, hz⟩ := mul_ne_zero_iff.1 h0
      have hs := abs_le_of_deriv2_zet hz
      obtain ⟨⟨e1, -, -⟩, ⟨u1, -⟩, -⟩ := hx hΘx hs
      have d1 := dbl x u1
      have h3 : |G.φ x - Ψ x| ≤ δ ^ 2 * (2 * G.φ x) := by
        rw [e1]
        exact u1.trans (mul_le_mul_of_nonneg_left d1 hδ2.le)
      have h4 : |Θ x * deriv (deriv zet) (slab C a p q x)| ≤ M2 := by
        rw [abs_mul, abs_of_nonneg (hΘ.nonneg x)]
        exact (mul_le_mul (hΘ.le_one x) (hM2 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [h1v x (hs.trans one_le_two), Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (G.nonneg (x ∘ σ))]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul h4 h3 (abs_nonneg _) hM20)
        (G.nonneg _)).trans_eq ?_
      ring
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul _) h).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  -- assembly
  have hI' : |2 * (∫ x, m x) - I| ≤ δ ^ 2 * S := by
    rw [hmdef, integral_indicator (Mm (2 * d))]
    exact hI
  rw [htex, hparts]
  rw [abs_le] at P1 P2 P3 P4 hI' ⊢
  constructor
  · linarith [P1.1, P2.1, P3.1, P4.2, hI'.1]
  · linarith [P1.2, P2.2, P3.2, P4.1, hI'.2]

/-- Section 10: every exchange integral has the limit `γ/2`. -/
theorem limit_tex (hn : n = 2 ∨ n = 3) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ a in atTop,
    ∀ C : Fin n → E3, Equi a C → ∀ G : Ground C a, ∀ p q, p ≠ q →
      |tex C a G.φ p q - exchangeConst / 2 * exchangeScale a| ≤ ε * exchangeScale a := by
  obtain ⟨A₁, hcac⟩ := caccioppoli n
  obtain ⟨⟨B₁, hall⟩, hout, huni⟩ := ground_slab (n := n) hn
  obtain ⟨E, hgap⟩ := form_gap (n := n) hn
  obtain ⟨-, ⟨M1, hM1⟩, ⟨M2, hM2⟩⟩ := Flux.step_bounds isStep_zet
  set A : ℝ := max A₁ 0 with hAdef
  set A0 : ℝ := max B₁ 0 with hA0def
  have hA : 0 ≤ A := le_max_right _ _
  have hA0 : 0 ≤ A0 := le_max_right _ _
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  set Q : ℝ := √(2 * (A * (1 + (4 * Bst + Kc n) ^ 2))) * √A0 with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set X : ℝ := M1 * Q + 8 * M1 * √A0 with hX
  set Y : ℝ := 10 * M1 * A0 + 1 + 2 * M1 * Q * √A0 + 4 * M2 * A0 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set δ : ℝ := min (1 / 2) (ε / (X + Y + 1)) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hsum : X * δ + Y * δ ^ 2 ≤ ε := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (X + Y + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_left h1 hY0
    nlinarith
  obtain ⟨d1, hd1, hout'⟩ := hout (δ ^ 2) hδ2
  obtain ⟨d2, hd2, hint⟩ := main_integral (n := n) hn isStep_zet (δ ^ 2) hδ2
  set d : ℝ := min d1 (min d2 (1 / 4)) / 8 with hddef
  have hd : 0 < d := div_pos (lt_min hd1 (lt_min hd2 (by norm_num))) (by norm_num)
  have m1 : min d1 (min d2 (1 / 4)) ≤ d1 := min_le_left _ _
  have m2 : min d1 (min d2 (1 / 4)) ≤ d2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min d1 (min d2 (1 / 4)) ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hd32 : d ≤ 1 / 32 := by rw [hddef]; linarith
  have h2d1 : 2 * d ≤ d1 := by rw [hddef] at hd ⊢; linarith
  have h4d1 : 4 * d ≤ d1 := by rw [hddef] at hd ⊢; linarith
  have h2d2 : 2 * d ≤ d2 := by rw [hddef] at hd ⊢; linarith
  obtain ⟨Ad, hdr⟩ := main_drift (n := n) hn hd (by linarith)
  obtain ⟨Ae, hreg⟩ := main_drift (n := n) hn (d := d / 4) (by positivity) (by linarith)
  have hsmall : ∀ᶠ a : ℝ in atTop, Ad / √a ≤ δ ^ 2 :=
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).eventually_le_const hδ2
  have hEs : ∀ᶠ a : ℝ in atTop, E * a ^ (-(4 / 3) : ℝ) ≤ 1 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).const_mul E
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  filter_upwards [hall, hout' (2 * d) (by positivity) h2d1, hout' (4 * d) (by positivity) h4d1,
    huni d hd (by linarith) (δ ^ 2) hδ2, hint (2 * d) (by positivity) h2d2, hdr, hreg, hgap,
    hsmall, hEs, eventually_gt_atTop (8 : ℝ), eventually_ge_atTop (4 / (d / 4) ^ 2),
    eventually_far hd, eventually_far (d := d / 4) (by positivity)]
    with a a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 C hC G p q hpq
  have hS : 0 < exchangeScale a := exchangeScale_pos (by linarith)
  have hE : |E1 C a| ≤ n := by
    have h := (abs_le.1 ((a8 C hC).1.trans a10))
    have hn2 : (2 : ℝ) ≤ n := by
      have : 2 ≤ n := by omega
      exact_mod_cast this
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hu : A0 = max B₁ 0 := hA0def
  have cac : |E1 C a| ≤ n → ∀ (G : Ground C a) (p q : Fin n) (θ θ₁ : Pos n → ℝ), ContDiff ℝ 1 θ →
      Continuous θ₁ → (∀ x, ‖fderiv ℝ θ x‖ ≤ θ₁ x) → (∃ M, ∀ x, |θ x| ≤ M ∧ θ₁ x ≤ M) →
      Integrable (fun x => θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2) ∧
      ∫ x, θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2
        ≤ A * ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2 := by
    intro hE G p q θ θ₁ h1 h2 h3 h4
    obtain ⟨i, b⟩ := hcac a (by linarith) C hC hE G p q θ θ₁ h1 h2 h3 h4
    refine ⟨i, b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩
    exact integral_nonneg fun x => mul_nonneg
      (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (omg_pos C p q x).le) (sq_nonneg _)
  have h := limit_at (C := C) (a := a) (d := d) (δ := δ) (A := A) (A0 := A0) (M1 := M1) (M2 := M2)
    (Ad := Ad) (S := exchangeScale a) (I := exchangeConst / 2 * exchangeScale a) (p := p) (q := q)
    a11 hC hpq G hd hd32 hδ hδ1 hA hA0 hS hM1 hM2 a12 a13 a14 hE cac
    ((a1 C hC G p q hpq).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS.le)))
    (a2 C hC G p q hpq) (a3 C hC G p q hpq) (a4 C hC G p q hpq) (a7 C hC p q hpq |> fun h y hy hn =>
      (h y hy hn).1) (a6 C hC p q hpq) a9 (a5 C hC p q hpq)
  rw [← hQ, ← hX, ← hY] at h
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right hsum hS.le
  linarith

end Results.Exchange
