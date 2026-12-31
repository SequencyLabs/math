import Results.DiluteGas.Defs

/-! Package C7, diagonal case: a quadratic potential on a compact convex set, in coordinates in
which the quadratic form is diagonal. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace Results.DiluteGas

namespace Osc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A continuous function vanishing off the support of a compactly supported one is integrable. -/
theorem integrable_of_zero_off {g : (ι → ℝ) → ℂ} (hs : HasCompactSupport g)
    {F : (ι → ℝ) → ℝ} (hF : Continuous F) (h0 : ∀ y, y ∉ tsupport g → F y = 0) :
    Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hs.isCompact h0)

/-- One mode: `h w ∫|g|² ≤ ∫ (h²|∂_i g|² + w² (y_i - p)² |g|²)`. -/
theorem one_mode {g : (ι → ℝ) → ℂ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (i : ι)
    (p h wf : ℝ) (_hh : 0 ≤ h) (_hwf : 0 ≤ wf) :
    h * wf * ∫ y, ‖g y‖ ^ 2
      ≤ ∫ y, (h ^ 2 * ‖fderiv ℝ g y (Pi.single i 1)‖ ^ 2 + wf ^ 2 * (y i - p) ^ 2 * ‖g y‖ ^ 2)
    := by
  set D : (ι → ℝ) → ℂ := fun y => fderiv ℝ g y (Pi.single i 1) with hD
  have hDc : Continuous D := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : Continuous g := hg.continuous
  have hg0 : ∀ y, y ∉ tsupport g → g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hD0 : ∀ y, y ∉ tsupport g → D y = 0 := fun y hy => by
    simp [hD, fderiv_of_notMem_tsupport ℝ hy]
  have hdu : ∀ y, HasFDerivAt (fun y => ‖g y‖ ^ 2)
      (2 • (innerSL ℝ (g y)).comp (fderiv ℝ g y)) y := fun y =>
    ((hg.differentiable one_ne_zero) y).hasFDerivAt.norm_sq
  have hdv : ∀ y : ι → ℝ, HasFDerivAt (fun y : ι → ℝ => y i - p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) y := fun y =>
    (hasFDerivAt_apply i y).sub_const p
  have hu' : ∀ y, fderiv ℝ (fun y => ‖g y‖ ^ 2) y (Pi.single i 1) = 2 * inner ℝ (g y) (D y) := by
    intro y
    rw [(hdu y).fderiv, two_smul, two_mul]
    rfl
  have hv' : ∀ y : ι → ℝ, fderiv ℝ (fun y : ι → ℝ => y i - p) y (Pi.single i 1) = 1 := by
    intro y
    rw [(hdv y).fderiv]
    simp
  have i1 : Integrable fun y => ‖g y‖ ^ 2 :=
    integrable_of_zero_off hs (hgc.norm.pow 2) fun y hy => by simp [hg0 y hy]
  have i2 : Integrable fun y => (y i - p) * (2 * inner ℝ (g y) (D y)) :=
    integrable_of_zero_off hs (by fun_prop) fun y hy => by simp [hg0 y hy]
  have i3 : Integrable fun y => (y i - p) * ‖g y‖ ^ 2 :=
    integrable_of_zero_off hs (by fun_prop) fun y hy => by simp [hg0 y hy]
  have i4 : Integrable fun y => h ^ 2 * ‖D y‖ ^ 2 + wf ^ 2 * (y i - p) ^ 2 * ‖g y‖ ^ 2 :=
    integrable_of_zero_off hs (by fun_prop) fun y hy => by simp [hg0 y hy, hD0 y hy]
  have ibp : ∫ y, (y i - p) * (2 * inner ℝ (g y) (D y)) = -∫ y, ‖g y‖ ^ 2 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
      (f := fun y : ι → ℝ => y i - p) (g := fun y => ‖g y‖ ^ 2) (v := Pi.single i 1)
      (by simpa only [hv', one_mul] using i1) (by simpa only [hu'] using i2) i3
      (fun y _ => (hdv y).differentiableAt) (fun y _ => (hdu y).differentiableAt)
    simpa only [hu', hv', one_mul] using this
  have pos : 0 ≤ ∫ y, ((h ^ 2 * ‖D y‖ ^ 2 + wf ^ 2 * (y i - p) ^ 2 * ‖g y‖ ^ 2)
      + h * wf * ((y i - p) * (2 * inner ℝ (g y) (D y)))) := by
    refine integral_nonneg fun y => ?_
    have e : ‖h • D y + (wf * (y i - p)) • g y‖ ^ 2
        = (h ^ 2 * ‖D y‖ ^ 2 + wf ^ 2 * (y i - p) ^ 2 * ‖g y‖ ^ 2)
          + h * wf * ((y i - p) * (2 * inner ℝ (g y) (D y))) := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (g y) (D y), mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      ring
    rw [Pi.zero_apply, ← e]
    positivity
  rw [integral_add i4 (i2.const_mul _), integral_const_mul, ibp] at pos
  linarith

/-- On one slice: if the potential exceeds `m` by the harmonic terms where `G ≠ 0`, the energy of
`G` is at least `m + h ∑ w` times its mass. -/
theorem slice {G : (ι → ℝ) → ℂ} (hG : ContDiff ℝ 1 G) (hs : HasCompactSupport G)
    {V : (ι → ℝ) → ℝ} (hV : Continuous V) (p0 wf : ι → ℝ) (m h : ℝ) (hh : 0 ≤ h)
    (hwf : ∀ i, 0 ≤ wf i)
    (hb : ∀ p, G p ≠ 0 → m + ∑ i, wf i ^ 2 * (p i - p0 i) ^ 2 ≤ V p) :
    0 ≤ ∫ p, (h ^ 2 * ∑ i, ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2 + V p * ‖G p‖ ^ 2
      - (m + h * ∑ i, wf i) * ‖G p‖ ^ 2) := by
  have hGc : Continuous G := hG.continuous
  have hDc : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hG0 : ∀ p, p ∉ tsupport G → G p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have hD0 : ∀ p, p ∉ tsupport G → fderiv ℝ G p = 0 := fun p hp => fderiv_of_notMem_tsupport ℝ hp
  have jg : Integrable fun p => ‖G p‖ ^ 2 :=
    integrable_of_zero_off hs (by fun_prop) fun p hp => by simp [hG0 p hp]
  have jm : ∀ i, Integrable fun p =>
      h ^ 2 * ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2 + wf i ^ 2 * (p i - p0 i) ^ 2 * ‖G p‖ ^ 2 :=
    fun i => integrable_of_zero_off hs (by fun_prop) fun p hp => by simp [hG0 p hp, hD0 p hp]
  have jt : ∀ i, Integrable fun p =>
      h ^ 2 * ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2 + wf i ^ 2 * (p i - p0 i) ^ 2 * ‖G p‖ ^ 2
        - h * wf i * ‖G p‖ ^ 2 := fun i => (jm i).sub (jg.const_mul _)
  have jF : Integrable fun p => h ^ 2 * ∑ i, ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2
      + V p * ‖G p‖ ^ 2 - (m + h * ∑ i, wf i) * ‖G p‖ ^ 2 :=
    integrable_of_zero_off hs (by fun_prop) fun p hp => by simp [hG0 p hp, hD0 p hp]
  have nonneg : 0 ≤ ∫ p, ∑ i,
      (h ^ 2 * ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2 + wf i ^ 2 * (p i - p0 i) ^ 2 * ‖G p‖ ^ 2
        - h * wf i * ‖G p‖ ^ 2) := by
    rw [integral_finsetSum _ fun i _ => jt i]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [integral_sub (jm i) (jg.const_mul _), integral_const_mul, sub_nonneg]
    exact one_mode hG hs i (p0 i) h (wf i) hh (hwf i)
  refine nonneg.trans (integral_mono (integrable_finsetSum _ fun i _ => jt i) jF fun p => ?_)
  have hbound : (m + ∑ i, wf i ^ 2 * (p i - p0 i) ^ 2) * ‖G p‖ ^ 2 ≤ V p * ‖G p‖ ^ 2 := by
    by_cases h0 : G p = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hb p h0) (by positivity)
  have e1 : ∑ i,
      (h ^ 2 * ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2 + wf i ^ 2 * (p i - p0 i) ^ 2 * ‖G p‖ ^ 2
        - h * wf i * ‖G p‖ ^ 2)
      = h ^ 2 * ∑ i, ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2
        + (∑ i, wf i ^ 2 * (p i - p0 i) ^ 2) * ‖G p‖ ^ 2 - (h * ∑ i, wf i) * ‖G p‖ ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  change (∑ i, (h ^ 2 * ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2
      + wf i ^ 2 * (p i - p0 i) ^ 2 * ‖G p‖ ^ 2 - h * wf i * ‖G p‖ ^ 2))
    ≤ h ^ 2 * ∑ i, ‖fderiv ℝ G p (Pi.single i 1)‖ ^ 2 + V p * ‖G p‖ ^ 2
      - (m + h * ∑ i, wf i) * ‖G p‖ ^ 2
  rw [e1]
  linarith

omit [DecidableEq ι] in
/-- A convex diagonal quadratic function on a compact convex set grows quadratically away from a
minimiser. -/
theorem convex_min {K : Set (ι → ℝ)} (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (a : ℝ) (g l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) :
    ∃ p0 ∈ K, ∀ p ∈ K,
      a + ∑ i, g i * p0 i + (∑ i, l i * p0 i ^ 2) / 2 + ∑ i, l i / 2 * (p i - p0 i) ^ 2
        ≤ a + ∑ i, g i * p i + (∑ i, l i * p i ^ 2) / 2 := by
  set Q : (ι → ℝ) → ℝ := fun p => a + ∑ i, g i * p i + (∑ i, l i * p i ^ 2) / 2 with hQ
  have hQc : Continuous Q := by fun_prop
  obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne hQc.continuousOn
  refine ⟨p0, hp0, fun p hp => ?_⟩
  set T := ∑ i, l i / 2 * (p i - p0 i) ^ 2 with hT
  set L := ∑ i, (g i + l i * p0 i) * (p i - p0 i) with hL
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hl i) zero_le_two) (sq_nonneg _)
  have hexp : ∀ t : ℝ, Q (p0 + t • (p - p0)) = Q p0 + t * L + t ^ 2 * T := by
    intro t
    have e : ∑ i, g i * (p0 + t • (p - p0)) i + (∑ i, l i * (p0 + t • (p - p0)) i ^ 2) / 2
        = ∑ i, g i * p0 i + (∑ i, l i * p0 i ^ 2) / 2 + t * L + t ^ 2 * T := by
      simp only [hL, hT, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    simp only [hQ]
    linear_combination e
  have hL0 : 0 ≤ L := by
    by_contra hneg
    rw [not_le] at hneg
    set t : ℝ := min 1 (-L / (T + 1)) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos (neg_pos.2 hneg) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htT : t * (T + 1) ≤ -L :=
      (le_div_iff₀ (by linarith : (0:ℝ) < T + 1)).1 (min_le_right _ _)
    have hle : Q p0 ≤ Q (p0 + t • (p - p0)) :=
      hmin (hc.add_smul_sub_mem hp0 hp ⟨ht0.le, ht1⟩)
    rw [hexp] at hle
    have : t * (L + t * T) < 0 := mul_neg_of_pos_of_neg ht0 (by nlinarith)
    nlinarith
  have h1 := hexp 1
  rw [one_smul, add_sub_cancel] at h1
  change Q p0 + T ≤ Q p
  rw [h1]
  linarith

/-- The inequality on one slice of the diagonal problem: the coordinates with `l ≤ 0` are fixed. -/
theorem fibre {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → Prop) [DecidablePred S]
    (l g : κ → ℝ) (hl : ∀ i : {k // S k}, 0 ≤ l i) (c m h : ℝ) (hh : 0 ≤ h) {K : Set (κ → ℝ)}
    (hK : IsCompact K) (hc : Convex ℝ K) {f : (κ → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : ∀ y, f y ≠ 0 → y ∈ K)
    (hm : ∀ y ∈ K, m ≤ c + ∑ k, g k * y k + (∑ k, l k * y k ^ 2) / 2)
    (n : {k // ¬S k} → ℝ) (merge : ({k // S k} → ℝ) → (κ → ℝ))
    (a : ∀ p (i : {k // S k}), merge p i = p i)
    (b : ∀ p (i : {k // ¬S k}), merge p i = n i) :
    0 ≤ ∫ p, (h ^ 2 * ∑ i : {k // S k}, ‖fderiv ℝ f (merge p) (Pi.single i.1 1)‖ ^ 2
      + (c + ∑ k, g k * merge p k + (∑ k, l k * merge p k ^ 2) / 2) * ‖f (merge p)‖ ^ 2
      - (m + h * ∑ i : {k // S k}, √(l i / 2)) * ‖f (merge p)‖ ^ 2) := by
  let E : ({k // S k} → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun p k => if hk : S k then p ⟨k, hk⟩ else 0
      map_add' := fun p p' => by
        funext k
        by_cases hk : S k <;> simp [hk]
      map_smul' := fun a p => by
        funext k
        by_cases hk : S k <;> simp [hk] }
  let E' := E.toContinuousLinearMap
  have hE : merge = fun p => merge 0 + E' p := by
    funext p k
    change merge p k = merge 0 k + E p k
    by_cases hk : S k
    · have e1 := a p ⟨k, hk⟩
      have e2 := a 0 ⟨k, hk⟩
      simp only [Pi.zero_apply] at e2
      simp [E, hk, e1, e2]
    · have e1 := b p ⟨k, hk⟩
      have e2 := b 0 ⟨k, hk⟩
      simp only at e1 e2
      simp [E, hk, e1, e2]
  have hEs : ∀ i : {k // S k}, E' (Pi.single i 1) = Pi.single i.1 1 := by
    intro i
    funext k
    change E (Pi.single i 1) k = _
    by_cases hk : S k
    · simp only [E, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hk, Pi.single_apply,
        Subtype.ext_iff]
    · have : k ≠ i.1 := fun h => hk (h ▸ i.2)
      simp [E, hk, this]
  have hmc : ContDiff ℝ 1 merge := by
    rw [hE]
    exact contDiff_const.add E'.contDiff
  set G : ({k // S k} → ℝ) → ℂ := fun p => f (merge p) with hG
  have hGd : ContDiff ℝ 1 G := hf.comp hmc
  have hGD : ∀ p (i : {k // S k}),
      fderiv ℝ G p (Pi.single i 1) = fderiv ℝ f (merge p) (Pi.single i.1 1) := by
    intro p i
    have h1 : HasFDerivAt merge E' p := by
      have := E'.hasFDerivAt.const_add (merge 0) (x := p)
      rwa [← hE] at this
    have h2 := ((hf.differentiable one_ne_zero) (merge p)).hasFDerivAt.comp p h1
    have h3 : fderiv ℝ G p = (fderiv ℝ f (merge p)).comp E' := h2.fderiv
    rw [h3, ContinuousLinearMap.comp_apply, hEs]
  set Kn : Set ({k // S k} → ℝ) := merge ⁻¹' K with hKn
  have hKnc : IsCompact Kn := by
    refine IsCompact.of_isClosed_subset
      (hK.image (f := fun (y : κ → ℝ) (i : {k // S k}) => y i.1) (by fun_prop))
      (hK.isClosed.preimage hmc.continuous) fun p hp => ⟨merge p, hp, ?_⟩
    funext i
    exact a p i
  have hKnv : Convex ℝ Kn := by
    have e : Kn = E' ⁻¹' ((fun y => merge 0 + y) ⁻¹' K) := by
      rw [hKn]
      conv_lhs => rw [hE]
      rfl
    rw [e]
    exact (hc.translate_preimage_right _).linear_preimage E'.toLinearMap
  have hGs : HasCompactSupport G := HasCompactSupport.intro hKnc fun p hp => by
    by_contra h0
    exact hp (hs _ h0)
  have hsplit : ∀ p : {k // S k} → ℝ,
      c + ∑ k, g k * merge p k + (∑ k, l k * merge p k ^ 2) / 2
        = (c + ∑ i : {k // ¬S k}, g i * n i + (∑ i : {k // ¬S k}, l i * n i ^ 2) / 2)
          + ∑ i : {k // S k}, g i * p i + (∑ i : {k // S k}, l i * p i ^ 2) / 2 := by
    intro p
    rw [← Fintype.sum_subtype_add_sum_subtype S (fun k => g k * merge p k),
      ← Fintype.sum_subtype_add_sum_subtype S (fun k => l k * merge p k ^ 2)]
    simp only [a, b]
    ring
  have hex : ∃ p0 : {k // S k} → ℝ, ∀ p, G p ≠ 0 →
      m + ∑ i : {k // S k}, √(l i / 2) ^ 2 * (p i - p0 i) ^ 2
        ≤ c + ∑ k, g k * merge p k + (∑ k, l k * merge p k ^ 2) / 2 := by
    rcases Kn.eq_empty_or_nonempty with hempty | hne
    · refine ⟨0, fun p h0 => ?_⟩
      have : p ∈ Kn := hs _ h0
      simp [hempty] at this
    obtain ⟨p0, hp0, hmin⟩ := convex_min hKnc hKnv hne
      (c + ∑ i : {k // ¬S k}, g i * n i + (∑ i : {k // ¬S k}, l i * n i ^ 2) / 2)
      (fun i : {k // S k} => g i) (fun i : {k // S k} => l i) hl
    refine ⟨p0, fun p h0 => ?_⟩
    have h1 := hmin p (hs _ h0)
    have h2 := hm _ hp0
    rw [hsplit] at h2
    rw [hsplit]
    have e : ∑ i : {k // S k}, √(l i / 2) ^ 2 * (p i - p0 i) ^ 2
        = ∑ i : {k // S k}, l i / 2 * (p i - p0 i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (div_nonneg (hl i) zero_le_two)]
    rw [e]
    linarith
  obtain ⟨p0, hb⟩ := hex
  have hVc : Continuous fun p =>
      c + ∑ k, g k * merge p k + (∑ k, l k * merge p k ^ 2) / 2 := by
    have := hmc.continuous
    fun_prop
  have := slice hGd hGs hVc p0 (fun i => √(l i / 2)) m h hh (fun _ => Real.sqrt_nonneg _) hb
  simpa only [hGD] using this

/-- The oscillator on a compact convex set in diagonal coordinates: the nonpositive modes are
frozen, each positive one gives its zero-point energy.  This is the contract's `oscillator_diag`
with the kinetic integrals closed by parentheses (see `Counterexample.lean`). -/
theorem diag {κ : Type} [Fintype κ] [DecidableEq κ] (l g : κ → ℝ) (c m h : ℝ)
    (hh : 0 ≤ h) {K : Set (κ → ℝ)} (hK : IsCompact K) (hc : Convex ℝ K) {f : (κ → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : ∀ y, f y ≠ 0 → y ∈ K)
    (hm : ∀ y ∈ K, m ≤ c + ∑ k, g k * y k + (∑ k, l k * y k ^ 2) / 2) :
    (m + h * ∑ k, √(max (l k) 0 / 2)) * ∫ y, ‖f y‖ ^ 2
      ≤ h ^ 2 * (∑ k, ∫ y, ‖fderiv ℝ f y (Pi.single k 1)‖ ^ 2)
        + ∫ y, (c + ∑ k, g k * y k + (∑ k, l k * y k ^ 2) / 2) * ‖f y‖ ^ 2 := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : (κ → ℝ) → ℝ,
      Q = fun y => c + ∑ k, g k * y k + (∑ k, l k * y k ^ 2) / 2 := ⟨_, rfl⟩
  have hQc : Continuous Q := by
    rw [hQ]
    fun_prop
  have hfc : Continuous f := hf.continuous
  have hfs : HasCompactSupport f := HasCompactSupport.intro hK fun y hy => by
    by_contra h0
    exact hy (hs y h0)
  have hf0 : ∀ y, y ∉ tsupport f → f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  obtain ⟨D, hD⟩ : ∃ D : κ → (κ → ℝ) → ℂ, D = fun k y => fderiv ℝ f y (Pi.single k 1) :=
    ⟨_, rfl⟩
  have hDc : ∀ k, Continuous (D k) := fun k => by
    rw [hD]
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD0 : ∀ k y, y ∉ tsupport f → D k y = 0 := fun k y hy => by
    simp [hD, fderiv_of_notMem_tsupport ℝ hy]
  obtain ⟨S, hS⟩ : ∃ S : κ → Prop, S = fun k => 0 < l k := ⟨_, rfl⟩
  have hSpos : ∀ i : {k // S k}, 0 < l i := fun i => by
    have := i.2
    simpa only [hS] using this
  have hSneg : ∀ i : {k // ¬S k}, l i ≤ 0 := fun i => by
    have := i.2
    simpa only [hS, not_lt] using this
  have hsum : ∑ k, √(max (l k) 0 / 2) = ∑ i : {k // S k}, √(l i / 2) := by
    rw [← Fintype.sum_subtype_add_sum_subtype S (fun k => √(max (l k) 0 / 2))]
    have z : ∑ i : {k // ¬S k}, √(max (l i) 0 / 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [max_eq_right (hSneg i), zero_div, Real.sqrt_zero]
    rw [z, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (le_of_lt (hSpos i))]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = m + h * ∑ i : {k // S k}, √(l i / 2) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (κ → ℝ) → ℝ, F = fun y =>
    h ^ 2 * ∑ i : {k // S k}, ‖D i.1 y‖ ^ 2 + Q y * ‖f y‖ ^ 2 - W * ‖f y‖ ^ 2 := ⟨_, rfl⟩
  have ik : ∀ k, Integrable fun y => ‖D k y‖ ^ 2 := fun k =>
    integrable_of_zero_off hfs ((hDc k).norm.pow 2) fun y hy => by simp [hD0 k y hy]
  have iQ : Integrable fun y => Q y * ‖f y‖ ^ 2 :=
    integrable_of_zero_off hfs (hQc.mul (hfc.norm.pow 2)) fun y hy => by simp [hf0 y hy]
  have i1 : Integrable fun y => ‖f y‖ ^ 2 :=
    integrable_of_zero_off hfs (hfc.norm.pow 2) fun y hy => by simp [hf0 y hy]
  have iT : Integrable fun y => ∑ i : {k // S k}, ‖D i.1 y‖ ^ 2 :=
    integrable_finsetSum (Finset.univ : Finset {k // S k})
      (f := fun i y => ‖D i.1 y‖ ^ 2) fun i _ => ik i.1
  have iS : Integrable fun y => h ^ 2 * ∑ i : {k // S k}, ‖D i.1 y‖ ^ 2 :=
    Integrable.const_mul iT (h ^ 2)
  have iSQ : Integrable fun y =>
      h ^ 2 * ∑ i : {k // S k}, ‖D i.1 y‖ ^ 2 + Q y * ‖f y‖ ^ 2 := Integrable.fun_add iS iQ
  have iF : Integrable F := by
    rw [hF]
    exact iSQ.sub (i1.const_mul W)
  have key : 0 ≤ ∫ y, F y := by
    set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) S with he
    have mp : MeasurePreserving e.symm :=
      (volume_preserving_piEquivPiSubtypeProd (fun _ : κ => ℝ) S).symm _
    have iF' : Integrable (fun z => F (e.symm z)) :=
      (mp.integrable_comp_emb e.symm.measurableEmbedding).2 iF
    rw [← mp.integral_comp' F]
    rw [Measure.volume_eq_prod] at iF' ⊢
    rw [integral_prod_symm _ iF']
    refine integral_nonneg fun n => ?_
    simp only [Pi.zero_apply, hF, hW, hD, hQ]
    exact fibre S l g (fun i => le_of_lt (hSpos i)) c m h hh hK hc hf hs hm n
      (fun p => e.symm (p, n))
      (fun p i => by
        change (if hk : S i.1 then p ⟨i.1, hk⟩ else n ⟨i.1, hk⟩) = p i
        exact dite_eq_left i.2)
      (fun p i => by
        change (if hk : S i.1 then p ⟨i.1, hk⟩ else n ⟨i.1, hk⟩) = n i
        exact dite_eq_right i.2)
  have hle : ∑ i : {k // S k}, ∫ y, ‖D i.1 y‖ ^ 2 ≤ ∑ k, ∫ y, ‖D k y‖ ^ 2 := by
    rw [← Fintype.sum_subtype_add_sum_subtype S (fun k => ∫ y, ‖D k y‖ ^ 2)]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => integral_nonneg fun y => by positivity)
  have eF : ∫ y, F y = h ^ 2 * (∑ i : {k // S k}, ∫ y, ‖D i.1 y‖ ^ 2)
      + (∫ y, Q y * ‖f y‖ ^ 2) - W * ∫ y, ‖f y‖ ^ 2 := by
    simp only [hF]
    rw [integral_sub iSQ (i1.const_mul W), integral_add iS iQ, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ => ik i.1]
  rw [eF] at key
  rw [hsum]
  have h1 := mul_le_mul_of_nonneg_left hle (sq_nonneg h)
  have h2 : W * ∫ y, ‖f y‖ ^ 2 ≤ h ^ 2 * (∑ k, ∫ y, ‖D k y‖ ^ 2) + ∫ y, Q y * ‖f y‖ ^ 2 := by
    linarith
  simp only [hW, hD, hQ] at h2
  exact h2

end Osc

end Results.DiluteGas
