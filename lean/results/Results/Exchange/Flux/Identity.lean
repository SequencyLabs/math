import Results.Exchange.Flux.Basic

/-! Package B19: the flux identity (Lemma 7). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange

variable {n : ℕ}

/-- `D φ = e·(∇_q - ∇_p) φ` for the ground state. -/
def Dgr {C : Fin n → E3} {a : ℝ} (G : Ground C a) (p q : Fin n) (x : Pos n) : ℝ :=
  ∑ b, ax C a p q b * (G.dφ q b x - G.dφ p b x)

namespace Flux

/-! ### The slab coordinate and functions of it -/

/-- `s` as a continuous linear map. -/
def slabL (C : Fin n → E3) (a : ℝ) (p q : Fin n) : Pos n →L[ℝ] ℝ :=
  (innerSL ℝ (ax C a p q)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) q
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p)

/-- The linear map is the slab coordinate. -/
theorem slabL_apply (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    slabL C a p q x = slab C a p q x := by
  change inner ℝ (ax C a p q) (x q - x p) = inner ℝ (x q - x p) (ax C a p q)
  exact real_inner_comm _ _

/-- The derivatives of the slab coordinate. -/
def sd (C : Fin n → E3) (a : ℝ) (p q j : Fin n) (b : Fin 3) : ℝ :=
  slabL C a p q (Pi.single j (EuclideanSpace.single b 1))

/-- The chain rule for a function of the slab coordinate. -/
theorem hasFDerivAt_slab (C : Fin n → E3) (a : ℝ) (p q : Fin n) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (x : Pos n) :
    HasFDerivAt (fun x => g (slab C a p q x))
      (deriv g (slab C a p q x) • slabL C a p q) x := by
  have h := ((hg.differentiable one_ne_zero) (slabL C a p q x)).hasDerivAt.comp_hasFDerivAt x
    (slabL C a p q).hasFDerivAt
  simpa only [Function.comp_def, slabL_apply] using h

/-- The partial derivatives of a function of the slab coordinate. -/
theorem rd_slab (C : Fin n → E3) (a : ℝ) (p q : Fin n) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (j : Fin n) (b : Fin 3) (x : Pos n) :
    rd (fun x => g (slab C a p q x)) j b x = deriv g (slab C a p q x) * sd C a p q j b := by
  rw [rd, (hasFDerivAt_slab C a p q hg x).fderiv]
  rfl

/-- A bounded `C¹` function with bounded derivative, of the slab coordinate, is a multiplier. -/
theorem isC1Mult_slab (C : Fin n → E3) (a : ℝ) (p q : Fin n) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (h0 : ∃ M, ∀ s, |g s| ≤ M) (h1 : ∃ M, ∀ s, |deriv g s| ≤ M) :
    IsC1Mult fun x : Pos n => g (slab C a p q x) := by
  obtain ⟨M, hM⟩ := h0
  obtain ⟨M', hM'⟩ := h1
  refine ⟨?_, ⟨M, fun x => hM _⟩,
    ⟨M' * ∑ j : Fin n, ∑ b : Fin 3, |sd C a p q j b|, fun j b x => ?_⟩⟩
  · have e : (fun x : Pos n => g (slab C a p q x)) = g ∘ slabL C a p q := by
      funext x
      simp [slabL_apply]
    rw [e]
    exact hg.comp (slabL C a p q).contDiff
  · rw [rd_slab C a p q hg, abs_mul]
    refine mul_le_mul (hM' _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hM' 0))
    exact (Finset.single_le_sum (f := fun b => |sd C a p q j b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun j => ∑ b, |sd C a p q j b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))

/-- Sum against the derivatives of the slab coordinate. -/
theorem sum_sd (C : Fin n → E3) (a : ℝ) (p q : Fin n) (h : Fin n → Fin 3 → ℝ) :
    ∑ j, ∑ b, sd C a p q j b * h j b = ∑ b, ax C a p q b * (h q b - h p b) := by
  have e : ∀ j b, sd C a p q j b
      = (if q = j then ax C a p q b else 0) - (if p = j then ax C a p q b else 0) := by
    intro j b
    have hs : ∀ i : Fin n, (Pi.single j (EuclideanSpace.single b (1 : ℝ)) : Pos n) i
        = if i = j then EuclideanSpace.single b (1 : ℝ) else 0 := fun i => Pi.single_apply _ _ _
    simp only [sd, slabL_apply, slab, hs, inner_sub_left]
    split_ifs <;> simp [PiLp.inner_apply]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The unit vector has length one. -/
theorem norm_ax {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) : ‖ax C a p q‖ = 1 := by
  rw [ax, norm_smul, hC q p hpq.symm, norm_inv, Real.norm_eq_abs, abs_of_pos ha,
    inv_mul_cancel₀ ha.ne']

/-- The squares of the derivatives of the slab coordinate add up to `2`. -/
theorem sum_sd_sq {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) : ∑ j, ∑ b, sd C a p q j b * sd C a p q j b = 2 := by
  have hn : ∑ b, ax C a p q b * ax C a p q b = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (ax C a p q)
    rw [norm_ax ha hC hpq] at h
    rw [one_pow] at h
    simpa only [sq] using h.symm
  have h1 : ∀ b, sd C a p q q b - sd C a p q p b = 2 * ax C a p q b := by
    intro b
    have hs : ∀ j i : Fin n, (Pi.single j (EuclideanSpace.single b (1 : ℝ)) : Pos n) i
        = if i = j then EuclideanSpace.single b (1 : ℝ) else 0 := fun j i => Pi.single_apply _ _ _
    simp only [sd, slabL_apply, slab, hs, ite_eq_right hpq, ite_eq_right hpq.symm, ite_true,
      zero_sub, sub_zero, inner_neg_left]
    simp [PiLp.inner_apply]
    ring
  rw [sum_sd C a p q (sd C a p q)]
  simp only [h1]
  calc ∑ b, ax C a p q b * (2 * ax C a p q b) = 2 * ∑ b, ax C a p q b * ax C a p q b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = 2 := by rw [hn, mul_one]

/-! ### The step function -/

/-- A step function and its first two derivatives are bounded. -/
theorem step_bounds {ζ : ℝ → ℝ} (hζ : IsStep ζ) :
    (∃ M, ∀ s, |ζ s| ≤ M) ∧ (∃ M, ∀ s, |deriv ζ s| ≤ M) ∧ ∃ M, ∀ s, |deriv (deriv ζ) s| ≤ M := by
  obtain ⟨hs, h0, h1⟩ := hζ
  have hd : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 hs).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv ζ)) := (contDiff_infty_iff_deriv.1 hd).2
  have hz : ∀ s ∉ Set.Icc (-1 : ℝ) 1, deriv ζ s = 0 := by
    intro s hs'
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs'
    rcases hs' with h | h
    · have e : ζ =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with t ht using h0 t (le_of_lt ht)
      rw [e.deriv_eq, deriv_const]
    · have e : ζ =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with t ht using h1 t (le_of_lt ht)
      rw [e.deriv_eq, deriv_const]
  have hc : HasCompactSupport (deriv ζ) := HasCompactSupport.intro isCompact_Icc hz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hs.continuous.continuousOn
    refine ⟨max M 1, fun s => ?_⟩
    by_cases h : s ∈ Set.Icc (-1 : ℝ) 1
    · exact (hM s h).trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · rw [h0 s h.le, abs_zero]
        exact zero_le_one.trans (le_max_right _ _)
      · rw [h1 s h.le, abs_one]
        exact le_max_right _ _
  · exact hc.exists_bound_of_continuous hd.continuous
  · exact hc.deriv.exists_bound_of_continuous hdd.continuous

/-! ### The potential under the exchange -/

/-- The attraction and repulsion potential is symmetric in the electrons. -/
theorem pot_perm (C : Fin n → E3) (a : ℝ) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (x : Pos n) : pot C a (x ∘ σ) = pot C a x := by
  unfold pot labPot
  congr 1
  congr 1
  · congr 1
    exact Equiv.sum_comp σ fun j => ∑ c ∈ Finset.univ.image C, 1 / ‖x j - c‖
  · have key : ∀ i j : Fin n, i < j →
        (if σ i < σ j then ((σ i, σ j) : Fin n × Fin n) else (σ j, σ i)) ∈ allPairs n := by
      intro i j h
      split_ifs with h'
      · simpa [allPairs] using h'
      · simpa [allPairs] using lt_of_le_of_ne (not_lt.1 h') (σ.injective.ne h.ne').symm.symm
    have hmem : ∀ p ∈ allPairs n, p.1 < p.2 := fun p hp => by simpa [allPairs] using hp
    have inv : ∀ p ∈ allPairs n,
        (fun p : Fin n × Fin n => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1))
          ((fun p : Fin n × Fin n => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)) p)
          = p := by
      intro p hp
      have h := hmem p hp
      by_cases h' : σ p.1 < σ p.2
      · simp only [ite_eq_left h', hσ, ite_eq_left h]
      · simp only [ite_eq_right h', hσ, ite_eq_right (not_lt.2 h.le)]
    refine Finset.sum_bij'
      (fun p _ => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1))
      (fun p _ => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1))
      (fun p hp => key _ _ (hmem p hp)) (fun p hp => key _ _ (hmem p hp)) inv inv
      (fun p _ => ?_)
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · rw [norm_sub_rev]

variable {C : Fin n → E3} {a : ℝ}

/-- The sets `N_q` are disjoint. -/
theorem InN_unique (ha : 0 < a) (hC : Equi a C) {q r : Equiv.Perm (Fin n)} {x : Pos n}
    (hq : InN C a q x) (hr : InN C a r x) : q = r := by
  refine Equiv.ext fun i => ?_
  by_contra h
  have h1 := hC _ _ h
  have h2 : ‖C (q i) - C (r i)‖ ≤ ‖x i - C (q i)‖ + ‖x i - C (r i)‖ := by
    have e : C (q i) - C (r i) = (x i - C (r i)) - (x i - C (q i)) := by abel
    rw [e, add_comm]
    exact norm_sub_le _ _
  have h3 := hq i
  have h4 := hr i
  linarith

/-- Exchanging two electrons moves `N_r` to `N_(r σ)`. -/
theorem InN_comp (σ : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin n)) (x : Pos n) :
    InN C a q (x ∘ σ) ↔ InN C a (q * σ⁻¹) x := by
  constructor
  · intro h i
    simpa using h (σ⁻¹ i)
  · intro h i
    simpa using h (σ i)

/-- On `N_1` the slab coordinate is at least `1`, on `N_(pq)` at most `-1`. -/
theorem slab_InN (ha : 8 < a) (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) (x : Pos n) :
    (InN C a 1 x → 1 ≤ slab C a p q x) ∧
      (InN C a (Equiv.swap p q) x → slab C a p q x ≤ -1) := by
  have ha0 : 0 < a := by linarith
  have he := norm_ax ha0 hC hpq
  have hee : inner ℝ (C q - C p) (ax C a p q) = a := by
    have e : C q - C p = a • ax C a p q := by
      rw [ax, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  have bound : ∀ u v : E3, ‖u‖ < a / 8 → ‖v‖ < a / 8 → |inner ℝ (u - v) (ax C a p q)| ≤ a / 4 := by
    intro u v hu hv
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, mul_one]
    exact (norm_sub_le _ _).trans (by linarith)
  constructor
  · intro h
    have hp : ‖x p - C p‖ < a / 8 := by simpa using h p
    have hq : ‖x q - C q‖ < a / 8 := by simpa using h q
    have e : x q - x p = (C q - C p) + ((x q - C q) - (x p - C p)) := by abel
    rw [slab, e, inner_add_left, hee]
    have := (abs_le.1 (bound _ _ hq hp)).1
    linarith
  · intro h
    have hp : ‖x p - C q‖ < a / 8 := by simpa using h p
    have hq : ‖x q - C p‖ < a / 8 := by simpa using h q
    have e : x q - x p = -(C q - C p) + ((x q - C p) - (x p - C q)) := by abel
    rw [slab, e, inner_add_left, inner_neg_left, hee]
    have := (abs_le.1 (bound _ _ hq hp)).2
    linarith

open Classical in
/-- The penalty is a quarter of the indicator of the union of the `N_r`, `r ≠ 1`. -/
theorem pen_diff (ha : 0 < a) (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) (x : Pos n) :
    pen C a x - pen C a (x ∘ Equiv.swap p q)
      = (if InN C a (Equiv.swap p q) x then 1 / 4 else 0)
        - (if InN C a 1 x then 1 / 4 else 0) := by
  set σ := Equiv.swap p q with hσ
  have hσ1 : σ ≠ 1 := fun h => by
    have := congrArg (fun τ : Equiv.Perm (Fin n) => τ p) h
    simp [hσ] at this
    exact hpq this.symm
  have hinv : σ⁻¹ = σ := by rw [hσ, Equiv.swap_inv]
  have hsw : (∃ r : Equiv.Perm (Fin n), r ≠ 1 ∧ InN C a r (x ∘ σ))
      ↔ ∃ r : Equiv.Perm (Fin n), r ≠ σ ∧ InN C a r x := by
    constructor
    · rintro ⟨r, hr, h⟩
      refine ⟨r * σ, fun e => hr ?_, by simpa only [InN_comp, hinv] using h⟩
      exact mul_right_cancel (e.trans (one_mul σ).symm)
    · rintro ⟨r, hr, h⟩
      refine ⟨r * σ, fun e => hr ?_, ?_⟩
      · have h1 : r = σ⁻¹ := eq_inv_of_mul_eq_one_left e
        rw [h1, hinv]
      · rw [InN_comp, hinv, mul_assoc]
        have h2 : σ * σ = 1 := by rw [hσ, Equiv.swap_mul_self]
        rwa [h2, mul_one]
  unfold pen
  simp only [hsw]
  by_cases h : ∃ r : Equiv.Perm (Fin n), InN C a r x
  · obtain ⟨r, hr⟩ := h
    have key' : ∀ τ : Equiv.Perm (Fin n), InN C a τ x ↔ r = τ := by
      intro τ
      exact ⟨fun h => InN_unique ha hC hr h, fun h => h ▸ hr⟩
    simp only [key']
    by_cases h1 : r = 1
    · subst h1
      simp [Ne.symm hσ1]
    · by_cases h2 : r = σ
      · subst h2
        simp [hσ1]
      · simp [h1, h2]
  · have h' : ∀ r : Equiv.Perm (Fin n), ¬InN C a r x := fun r hr => h ⟨r, hr⟩
    simp [h']

end Flux

end Results.Exchange
