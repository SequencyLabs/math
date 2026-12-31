import Results.Wall.Defs

/-! The convex part of package A23: a minimax theorem for weights and a set of points. -/

set_option autoImplicit false

open MeasureTheory Filter Topology

noncomputable section

namespace Results.Wall.Minimax

variable {k m : ℕ}

/-- The pairing of a weight with a point `(e, x)`. -/
def pay (γ : ℝ) (v : Fin m → Fin k → ℝ) (c : ℝ × (Fin m → Fin k → ℝ)) : ℝ :=
  c.1 + γ * ∑ j, ∑ α, v j α * c.2 j α

/-- The maximum of `γ x_{jα}` over `α` and `0`. -/
def siteTop (γ : ℝ) (j : Fin m) (x : Fin m → Fin k → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun o : Option (Fin k) => o.elim 0 fun α => γ * x j α

/-- The sum over the sites of these maxima. -/
def tops (γ : ℝ) (x : Fin m → Fin k → ℝ) : ℝ := ∑ j, siteTop γ j x

/-- The pairing with a fixed weight as a linear map. -/
def payL (γ : ℝ) (v : Fin m → Fin k → ℝ) : ℝ × (Fin m → Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun c := pay γ v c
  map_add' c d := by
    simp only [pay, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t c := by
    simp only [pay, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ t, ← Finset.mul_sum]
    ring

/-- The maximum is at least `0`. -/
theorem siteTop_nonneg (γ : ℝ) (j : Fin m) (x : Fin m → Fin k → ℝ) : 0 ≤ siteTop γ j x :=
  Finset.le_sup' (fun o : Option (Fin k) => o.elim 0 fun α => γ * x j α) (Finset.mem_univ none)

/-- The maximum is at least each entry. -/
theorem le_siteTop (γ : ℝ) (j : Fin m) (x : Fin m → Fin k → ℝ) (α : Fin k) :
    γ * x j α ≤ siteTop γ j x :=
  Finset.le_sup' (fun o : Option (Fin k) => o.elim 0 fun α => γ * x j α)
    (Finset.mem_univ (some α))

/-- A bound for the maximum. -/
theorem siteTop_le {γ : ℝ} {j : Fin m} {x : Fin m → Fin k → ℝ} {b : ℝ} (h0 : 0 ≤ b)
    (h : ∀ α, γ * x j α ≤ b) : siteTop γ j x ≤ b :=
  Finset.sup'_le _ _ fun o _ => by cases o with
    | none => exact h0
    | some α => exact h α

/-- The maximum is convex. -/
theorem siteTop_convex (γ : ℝ) (j : Fin m) (x y : Fin m → Fin k → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : siteTop γ j (a • x + b • y) ≤ a * siteTop γ j x + b * siteTop γ j y := by
  refine siteTop_le (add_nonneg (mul_nonneg ha (siteTop_nonneg _ _ _))
    (mul_nonneg hb (siteTop_nonneg _ _ _))) fun α => ?_
  have h1 := mul_le_mul_of_nonneg_left (le_siteTop γ j x α) ha
  have h2 := mul_le_mul_of_nonneg_left (le_siteTop γ j y α) hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [show γ * (a * x j α + b * y j α) = a * (γ * x j α) + b * (γ * y j α) by ring]

/-- The sum of maxima is continuous. -/
theorem continuous_tops (γ : ℝ) : Continuous (tops γ : (Fin m → Fin k → ℝ) → ℝ) := by
  unfold tops siteTop
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun o _ => ?_
  cases o with
  | none => exact continuous_const
  | some α =>
    exact continuous_const.mul ((continuous_apply α).comp (continuous_apply j))

/-- A weight pairs below the sum of maxima. -/
theorem pay_le (γ : ℝ) {v : Fin m → Fin k → ℝ} (hv : IsWeight v)
    (c : ℝ × (Fin m → Fin k → ℝ)) : pay γ v c ≤ c.1 + tops γ c.2 := by
  unfold pay tops
  rw [Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  calc ∑ α, γ * (v j α * c.2 j α) ≤ ∑ α, v j α * siteTop γ j c.2 := by
        refine Finset.sum_le_sum fun α _ => ?_
        have h := mul_le_mul_of_nonneg_left (le_siteTop γ j c.2 α) (hv.1 j α)
        linarith [show γ * (v j α * c.2 j α) = v j α * (γ * c.2 j α) by ring]
    _ = (∑ α, v j α) * siteTop γ j c.2 := by rw [Finset.sum_mul]
    _ ≤ 1 * siteTop γ j c.2 := mul_le_mul_of_nonneg_right (hv.2 j) (siteTop_nonneg _ _ _)
    _ = siteTop γ j c.2 := one_mul _

/-- The set of weights is compact. -/
theorem isCompact_weights : IsCompact {w : Fin m → Fin k → ℝ | IsWeight w} := by
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin m =>
      Set.pi Set.univ fun _ : Fin k => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset ?_ fun w hw j _ α _ => ⟨hw.1 j α, ?_⟩
  · have : {w : Fin m → Fin k → ℝ | IsWeight w}
        = (⋂ j, ⋂ α, {w | 0 ≤ w j α}) ∩ ⋂ j, {w | ∑ α, w j α ≤ 1} := by
      ext w
      simp [IsWeight]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun α => ?_)
      (isClosed_iInter fun j => ?_)
    · exact isClosed_le continuous_const ((continuous_apply α).comp (continuous_apply j))
    · exact isClosed_le (continuous_finsetSum _ fun α _ =>
        (continuous_apply α).comp (continuous_apply j)) continuous_const
  · exact (Finset.single_le_sum (fun a _ => hw.1 j a) (Finset.mem_univ α)).trans (hw.2 j)

/-- The zero weight. -/
theorem isWeight_zero : IsWeight (0 : Fin m → Fin k → ℝ) :=
  ⟨fun _ _ => le_rfl, fun _ => by simp⟩

/-- A linear form on weights-shaped data is the sum over the coordinates. -/
theorem linear_expand (L : (Fin m → Fin k → ℝ) →ₗ[ℝ] ℝ) (x : Fin m → Fin k → ℝ) :
    L x = ∑ j, ∑ α, x j α * L (Pi.single j (Pi.single α 1)) := by
  have h : x = ∑ j, ∑ α, x j α • (Pi.single j (Pi.single α (1 : ℝ)) :
      Fin m → Fin k → ℝ) := by
    funext i β
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single β]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hb.symm, mul_zero]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Pi.single_eq_of_ne hb.symm, Pi.zero_apply, mul_zero]
    · simp
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A linear form below the sum of maxima is `γ` times a weight. -/
theorem exists_weight (γ : ℝ) (L : (Fin m → Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ x, L x ≤ tops γ x) :
    ∃ w : Fin m → Fin k → ℝ, IsWeight w ∧ ∀ x, L x = γ * ∑ j, ∑ α, w j α * x j α := by
  by_cases hγ : γ = 0
  · refine ⟨0, isWeight_zero, fun x => ?_⟩
    have h0 : ∀ y, L y ≤ 0 := fun y => (hL y).trans (le_of_eq (by
      refine Finset.sum_eq_zero fun j _ => le_antisymm (siteTop_le le_rfl fun α => ?_)
        (siteTop_nonneg _ _ _)
      rw [hγ, zero_mul]))
    have h1 := h0 x
    have h2 := h0 (-x)
    rw [map_neg] at h2
    rw [hγ, zero_mul]
    linarith
  set w : Fin m → Fin k → ℝ := fun j α => L (Pi.single j (Pi.single α 1)) / γ with hw
  have hzero : ∀ (x : Fin m → Fin k → ℝ) (i : Fin m), x i = 0 → siteTop γ i x = 0 := by
    intro x i hi
    refine le_antisymm (siteTop_le le_rfl fun α => ?_) (siteTop_nonneg _ _ _)
    rw [hi, Pi.zero_apply, mul_zero]
  have hrow : ∀ (j : Fin m) (r : Fin k → ℝ) (b : ℝ), 0 ≤ b → (∀ α, γ * r α ≤ b) →
      L (Pi.single j r) ≤ b := by
    intro j r b hb h
    refine (hL _).trans ?_
    unfold tops
    rw [Finset.sum_eq_single j]
    · refine siteTop_le hb fun α => ?_
      rw [Pi.single_eq_same]
      exact h α
    · intro i _ hi
      exact hzero _ _ (Pi.single_eq_of_ne hi _)
    · simp
  refine ⟨w, ⟨fun j α => ?_, fun j => ?_⟩, fun x => ?_⟩
  · have h := hrow j ((-γ⁻¹) • Pi.single α 1) 0 le_rfl fun β => by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_neg, mul_inv_cancel₀ hγ, neg_one_mul,
        neg_nonpos]
      exact (Pi.single_nonneg.2 zero_le_one : (0 : Fin k → ℝ) ≤ Pi.single α 1) β
    rw [Pi.single_smul, map_smul, smul_eq_mul, neg_mul, neg_nonpos, inv_mul_eq_div] at h
    exact h
  · have h := hrow j (fun _ => γ⁻¹) 1 zero_le_one fun β => (mul_inv_cancel₀ hγ).le
    rw [linear_expand L, Finset.sum_eq_single j] at h
    · simp only [Pi.single_eq_same] at h
      refine le_of_eq_of_le (Finset.sum_congr rfl fun α _ => ?_) h
      rw [hw, inv_mul_eq_div]
    · intro i _ hi
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Pi.single_eq_of_ne hi, Pi.zero_apply, zero_mul]
    · simp
  · rw [linear_expand L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have : γ * w j α = L (Pi.single j (Pi.single α 1)) := by
      rw [hw]
      exact mul_div_cancel₀ _ hγ
    rw [← this]
    ring

/-- The open set of points whose best pairing is below `F`. -/
def below (γ F : ℝ) : Set (ℝ × (Fin m → Fin k → ℝ)) := {c | c.1 + tops γ c.2 < F}

/-- This set is open. -/
theorem isOpen_below (γ F : ℝ) : IsOpen (below (k := k) (m := m) γ F) :=
  isOpen_lt (continuous_fst.add ((continuous_tops γ).comp continuous_snd)) continuous_const

/-- This set is convex. -/
theorem convex_below (γ F : ℝ) : Convex ℝ (below (k := k) (m := m) γ F) := by
  intro c hc d hd a b ha hb hab
  have h1 : tops γ (a • c.2 + b • d.2) ≤ a * tops γ c.2 + b * tops γ d.2 := by
    unfold tops
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => siteTop_convex γ j c.2 d.2 ha hb
  have h2 : a * (c.1 + tops γ c.2) + b * (d.1 + tops γ d.2) < F := by
    have := convex_Iio (𝕜 := ℝ) F hc hd ha hb hab
    simpa only [Set.mem_Iio, smul_eq_mul] using this
  change a * c.1 + b * d.1 + tops γ (a • c.2 + b • d.2) < F
  linarith

/-- If all weights can be paired up to `F` against the set `C`, then `C` meets `below`; otherwise
one weight pairs to at least `F` with all of `C`. -/
theorem separate (γ F : ℝ) {C : Set (ℝ × (Fin m → Fin k → ℝ))} (hC : Convex ℝ C)
    (hne : C.Nonempty) (hd : Disjoint (below γ F) C) :
    ∃ w : Fin m → Fin k → ℝ, IsWeight w ∧ ∀ c ∈ C, F ≤ pay γ w c := by
  obtain ⟨φ, u, hlt, hle⟩ :=
    geometric_hahn_banach_open (convex_below γ F) (isOpen_below γ F) hC hd
  set a : ℝ := φ (1, 0) with ha
  set L : (Fin m → Fin k → ℝ) →ₗ[ℝ] ℝ :=
    φ.toLinearMap.comp (LinearMap.inr ℝ ℝ (Fin m → Fin k → ℝ)) with hL
  have hφ : ∀ (e : ℝ) (x : Fin m → Fin k → ℝ), φ (e, x) = a * e + L x := by
    intro e x
    have : ((e, x) : ℝ × (Fin m → Fin k → ℝ)) = e • (1, 0) + (0, x) := by
      simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hb : ∀ (x : Fin m → Fin k → ℝ) (t : ℝ), 0 < t → a * (F - tops γ x - t) + L x < u := by
    intro x t ht
    rw [← hφ]
    refine hlt _ ?_
    change F - tops γ x - t + tops γ x < F
    linarith
  have htops0 : tops γ (0 : Fin m → Fin k → ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => le_antisymm (siteTop_le le_rfl fun α => ?_)
      (siteTop_nonneg _ _ _)
    simp
  have ha0 : 0 ≤ a := by
    by_contra h
    have h : a < 0 := not_le.1 h
    set t : ℝ := |u - a * F| / (-a) + 1 with ht
    have htpos : 0 < t := by
      have : 0 ≤ |u - a * F| / (-a) := div_nonneg (abs_nonneg _) (by linarith)
      linarith
    have h1 := hb 0 t htpos
    rw [htops0, map_zero] at h1
    have h2 : (-a) * t = |u - a * F| + (-a) := by
      rw [ht, mul_add, mul_one, mul_div_cancel₀ _ (by linarith : -a ≠ 0)]
    have h3 := le_abs_self (u - a * F)
    have h4 : a * (F - 0 - t) + 0 = a * F + (-a) * t := by ring
    linarith
  obtain ⟨c₀, hc₀⟩ := hne
  have ha1 : 0 < a := by
    refine lt_of_le_of_ne ha0 fun h => ?_
    have hLu : ∀ x, L x < u := by
      intro x
      have := hb x 1 one_pos
      rwa [← h, zero_mul, zero_add] at this
    have hu : 0 < u := by simpa using hLu 0
    have hL0 : ∀ x, L x ≤ 0 := by
      intro x
      by_contra hx
      have hx : 0 < L x := not_le.1 hx
      have := hLu ((u / L x) • x)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx.ne'] at this
      exact lt_irrefl _ this
    have := hle c₀ hc₀
    rw [← Prod.mk.eta (p := c₀), hφ, ← h, zero_mul, zero_add] at this
    linarith [hL0 c₀.2]
  have hb' : ∀ x, F - tops γ x + a⁻¹ * L x ≤ u / a := by
    intro x
    rw [le_div_iff₀ ha1]
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have h1 := hb x (δ / a) (div_pos hδ ha1)
    have h2 : a * (F - tops γ x - δ / a) = a * (F - tops γ x) - δ := by
      rw [mul_sub, mul_div_cancel₀ _ ha1.ne']
    have h3 : (F - tops γ x + a⁻¹ * L x) * a = a * (F - tops γ x) + L x := by
      rw [add_mul, mul_comm (a⁻¹ * L x), mul_inv_cancel_left₀ ha1.ne', mul_comm]
    linarith
  have hF : F ≤ u / a := by simpa [htops0] using hb' 0
  have hsub : ∀ x, (a⁻¹ • L) x ≤ tops γ x := by
    intro x
    rw [LinearMap.smul_apply, smul_eq_mul]
    by_contra h
    have h : tops γ x < a⁻¹ * L x := not_le.1 h
    set d := a⁻¹ * L x - tops γ x with hd'
    have hd0 : 0 < d := by linarith
    set s := (u / a - F) / d + 1 with hs
    have hs0 : 0 ≤ s := by
      have : 0 ≤ (u / a - F) / d := div_nonneg (by linarith) hd0.le
      linarith
    have h1 := hb' (s • x)
    have h2 : tops γ (s • x) ≤ s * tops γ x := by
      unfold tops
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := siteTop_convex γ j x x hs0 le_rfl
      simpa using this
    rw [map_smul, smul_eq_mul] at h1
    have h3 : s * d = u / a - F + d := by
      rw [hs, add_mul, one_mul, div_mul_cancel₀ _ hd0.ne']
    have h4 : s * d = a⁻¹ * (s * L x) - s * tops γ x := by
      rw [hd']
      ring
    linarith
  obtain ⟨w, hw, hwL⟩ := exists_weight γ (a⁻¹ • L) hsub
  refine ⟨w, hw, fun c hc => ?_⟩
  have h1 := hle c hc
  rw [← Prod.mk.eta (p := c), hφ] at h1
  have h2 : u / a ≤ c.1 + a⁻¹ * L c.2 := by
    rw [div_le_iff₀ ha1, add_mul, mul_comm (a⁻¹ * L c.2), mul_inv_cancel_left₀ ha1.ne',
      mul_comm]
    exact h1
  have h3 : a⁻¹ * L c.2 = γ * ∑ j, ∑ α, w j α * c.2 j α := hwL c.2
  unfold pay
  linarith

/-- The minimax theorem for weights and a family of points. -/
theorem minimax_points (γ : ℝ) {I : Type*} [Nonempty I] (P : I → ℝ × (Fin m → Fin k → ℝ))
    (hbdd : ∀ w, BddBelow (Set.range fun i => pay γ w (P i))) :
    ∃ w : Fin m → Fin k → ℝ, IsWeight w ∧ ∀ ε > 0, ∃ c ∈ convexHull ℝ (Set.range P),
      ∀ v, IsWeight v → pay γ v c ≤ (⨅ i, pay γ w (P i)) + ε := by
  set f : (Fin m → Fin k → ℝ) → ℝ := fun w => ⨅ i, pay γ w (P i) with hf
  have husc : UpperSemicontinuous f := by
    refine upperSemicontinuous_ciInf hbdd fun i => Continuous.upperSemicontinuous ?_
    unfold pay
    fun_prop
  obtain ⟨w, hw, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (s := {w : Fin m → Fin k → ℝ | IsWeight w}) ⟨0, isWeight_zero⟩ isCompact_weights
    (husc.upperSemicontinuousOn _)
  refine ⟨w, hw, fun ε hε => ?_⟩
  by_contra hcon
  have hd : Disjoint (below γ (f w + ε)) (convexHull ℝ (Set.range P)) := by
    refine Set.disjoint_left.2 fun c hc hcC => hcon ⟨c, hcC, fun v hv => ?_⟩
    exact (pay_le γ hv c).trans (le_of_lt hc)
  obtain ⟨w', hw', h⟩ := separate γ (f w + ε) (convex_convexHull ℝ _)
    ((Set.range_nonempty P).convexHull) hd
  have h1 : f w + ε ≤ f w' :=
    le_ciInf fun i => h _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have h2 : f w' ≤ f w := hmax hw'
  linarith

end Results.Wall.Minimax
