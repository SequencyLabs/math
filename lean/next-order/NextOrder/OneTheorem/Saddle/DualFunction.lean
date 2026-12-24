module

public import NextOrder.Statement

/-!
# The dual function on a space of finite dimension (proof of Lemma 10)

`E` is a Euclidean space of finite dimension, the space of the potentials `c`.  For every `c` there
is a set `G c` of points `(T, s, N)`; in `Solutions.lean` they are the energy, the density error
tested with the functions `ψ_i`, and the trace of the ground states for the potential `c`.  The
structure `DualData` lists what is used: the one-sided comparison with the case of equality,
convexity, compactness, and the sign of `⟨c, s - μb⟩` on the sphere `|c| = A`.

The dual function is `D_μ(c) = T + Hμ⟨b, c⟩`, `(T, s, N) ∈ G c`.  A solution for `μ` is a point
`(T, s, N) ∈ G c` with `|c| < A` and `s = μb`.  There is no minimax theorem here: `D_μ` has a
maximum on the ball, and at a maximum point the convex set of the `s - μb` contains `0`.

* `DualData.exists_sol`: for `|μ| ≤ 1` there is a solution;
* `DualData.between`: all numbers between the traces `N` of two solutions occur;
* `DualData.closed`: the set of the `μ` with a solution whose trace lies in a closed set is closed.
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology Set
open scoped InnerProductSpace

namespace NextOrder.OneTheorem.Upper.D2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The properties of the ground states that the proof of Lemma 10 uses. -/
structure DualData (H A : ℝ) (b : E) (G : E → Set (ℝ × E × ℝ)) : Prop where
  H_pos : 0 < H
  A_pos : 0 < A
  nonempty : ∀ c, (G c).Nonempty
  /-- The state of `c'` is a trial state for `c`. -/
  min : ∀ (c c' : E) (p p' : ℝ × E × ℝ), p ∈ G c → p' ∈ G c' → p.1 ≤ p'.1 - H * ⟪c - c', p'.2.1⟫_ℝ
  /-- The case of equality. -/
  eq_case : ∀ (c c' : E) (p p' : ℝ × E × ℝ), p ∈ G c → p' ∈ G c' →
    p'.1 - H * ⟪c - c', p'.2.1⟫_ℝ ≤ p.1 → ∃ q ∈ G c, q.2 = p'.2
  convex : ∀ (c : E) (p p' : ℝ × E × ℝ), p ∈ G c → p' ∈ G c → ∀ t ∈ Icc (0 : ℝ) 1,
    ∃ q ∈ G c, q.2 = t • p.2 + (1 - t) • p'.2
  compact : ∀ (c : ℕ → E) (c₀ : E) (p : ℕ → ℝ × E × ℝ), Tendsto c atTop (𝓝 c₀) →
    (∀ n, p n ∈ G (c n)) → ∃ q ∈ G c₀, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun j => p (ns j)) atTop (𝓝 q)
  /-- The a priori bound. -/
  sphere : ∀ (c : E) (p : ℝ × E × ℝ) (μ : ℝ), ‖c‖ = A → p ∈ G c → |μ| ≤ 1 → 0 < ⟪c, p.2.1 - μ • b⟫_ℝ

namespace DualData

variable {H A : ℝ} {b : E} {G : E → Set (ℝ × E × ℝ)}

/-- All ground states for `c` have the same energy. -/
theorem energy_eq (D : DualData H A b G) {c : E} {p q : ℝ × E × ℝ} (hp : p ∈ G c) (hq : q ∈ G c) :
    p.1 = q.1 := by
  have h1 := D.min c c p q hp hq
  have h2 := D.min c c q p hq hp
  simp only [sub_self, inner_zero_left, mul_zero, sub_zero] at h1 h2
  exact le_antisymm h1 h2

/-- The dual function is continuous (along sequences). -/
theorem tendsto_energy (D : DualData H A b G) {c : ℕ → E} {c₀ : E} (hc : Tendsto c atTop (𝓝 c₀))
    {p : ℕ → ℝ × E × ℝ} (hp : ∀ n, p n ∈ G (c n)) {q : ℝ × E × ℝ} (hq : q ∈ G c₀) :
    Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨q', hq', ms, -, h⟩ := D.compact (fun n => c (ns n)) c₀ (fun n => p (ns n))
    (hc.comp hns) fun n => hp _
  refine ⟨ms, ?_⟩
  rw [D.energy_eq hq hq']
  exact (continuous_fst.tendsto q').comp h

/-- The dual function has a maximum on the ball `|c| ≤ A`. -/
theorem exists_max [FiniteDimensional ℝ E] (D : DualData H A b G) (μ : ℝ) :
    ∃ c, ‖c‖ ≤ A ∧ ∀ c', ‖c'‖ ≤ A → ∀ p ∈ G c, ∀ p' ∈ G c',
      p'.1 + H * μ * ⟪b, c'⟫_ℝ ≤ p.1 + H * μ * ⟪b, c⟫_ℝ := by
  choose P hP using D.nonempty
  have hcont : Continuous fun c => (P c).1 + H * μ * ⟪b, c⟫_ℝ := by
    refine Continuous.add ?_ (by fun_prop)
    refine continuous_iff_seqContinuous.2 fun c c₀ hc => ?_
    exact D.tendsto_energy hc (fun n => hP (c n)) (hP c₀)
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : E) A).exists_isMaxOn
    ⟨0, by simpa using D.A_pos.le⟩ hcont.continuousOn
  refine ⟨c, by simpa using hc, fun c' hc' p hp p' hp' => ?_⟩
  have h1 : (P c').1 + H * μ * ⟪b, c'⟫_ℝ ≤ (P c).1 + H * μ * ⟪b, c⟫_ℝ :=
    hmax (by simpa using hc')
  rwa [D.energy_eq hp (hP c), D.energy_eq hp' (hP c')]

/-- **The one-sided derivative at a maximum point.**  If the points `c - εv` with small `ε > 0`
belong to the ball, then some ground state for `c` satisfies `⟨v, s - μb⟩ ≤ 0`. -/
theorem one_sided (D : DualData H A b G) {μ : ℝ} {c v : E}
    (hmax : ∀ c', ‖c'‖ ≤ A → ∀ p ∈ G c, ∀ p' ∈ G c',
      p'.1 + H * μ * ⟪b, c'⟫_ℝ ≤ p.1 + H * μ * ⟪b, c⟫_ℝ)
    (hv : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖c - ε • v‖ ≤ A) : ∃ p ∈ G c, ⟪v, p.2.1 - μ • b⟫_ℝ ≤ 0 := by
  obtain ⟨p₀, hp₀⟩ := D.nonempty c
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h0.eventually hv)
  set ε : ℕ → ℝ := fun n => 1 / (((n + n₀ : ℕ) : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by rw [hε]; positivity
  have hεl : Tendsto ε atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat n₀)
  choose P hP using D.nonempty
  have hc : Tendsto (fun n => c - ε n • v) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub (hεl.smul_const v)
  obtain ⟨q, hq, ns, -, hlim⟩ := D.compact _ c (fun n => P (c - ε n • v)) hc fun n => hP _
  refine ⟨q, hq, ?_⟩
  have h1 : ∀ n, ⟪v, (P (c - ε n • v)).2.1 - μ • b⟫_ℝ ≤ 0 := fun n => by
    have h2 := D.min c _ p₀ _ hp₀ (hP (c - ε n • v))
    have h3 := hmax _ (hn₀ (n + n₀) (by omega)) p₀ hp₀ _ (hP (c - ε n • v))
    have h4 : c - (c - ε n • v) = ε n • v := by abel
    change (P (c - ε n • v)).1 + H * μ * ⟪b, c - ε n • v⟫_ℝ ≤ _ at h3
    rw [h4, real_inner_smul_left] at h2
    rw [inner_sub_right, real_inner_smul_right] at h3
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm b v]
    have h5 : H * ε n * (⟪v, (P (c - ε n • v)).2.1⟫_ℝ - μ * ⟪b, v⟫_ℝ) ≤ 0 := by nlinarith
    by_contra h6
    exact absurd h5 (not_le.2 (mul_pos (mul_pos D.H_pos (hε0 n)) (not_le.1 h6)))
  have hc2 : Continuous fun q : ℝ × E × ℝ => ⟪v, q.2.1 - μ • b⟫_ℝ := by fun_prop
  exact le_of_tendsto' ((hc2.tendsto q).comp hlim) fun j => h1 _

/-- **Existence of solutions**: Lemma 10, part one. -/
theorem exists_sol [FiniteDimensional ℝ E] (D : DualData H A b G) {μ : ℝ} (hμ : |μ| ≤ 1) :
    ∃ c, ‖c‖ < A ∧ ∃ p ∈ G c, p.2.1 = μ • b := by
  obtain ⟨c, hcA, hmax⟩ := D.exists_max μ
  have hlt : ‖c‖ < A := by
    refine hcA.lt_of_ne fun h => ?_
    obtain ⟨p, hp, h1⟩ := D.one_sided (v := c) hmax <| by
      have : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
      filter_upwards [this, self_mem_nhdsWithin] with ε h2 (h3 : 0 < ε)
      have h4 : c - ε • c = (1 - ε) • c := by rw [sub_smul, one_smul]
      rw [h4, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [norm_nonneg c]
    exact absurd h1 (not_le.2 (D.sphere c p μ h hp hμ))
  refine ⟨c, hlt, ?_⟩
  -- the convex closed set of the `s - μb`
  set S : Set E := {s | ∃ p ∈ G c, s = p.2.1 - μ • b} with hS
  have hne : S.Nonempty := by
    obtain ⟨p, hp⟩ := D.nonempty c
    exact ⟨_, p, hp, rfl⟩
  have hconv : Convex ℝ S := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ s t hs ht hst
    obtain ⟨r, hr, h1⟩ := D.convex c p q hp hq s ⟨hs, by linarith⟩
    refine ⟨r, hr, ?_⟩
    have h2 : t = 1 - s := by linarith
    rw [h1, h2]
    simp only [Prod.fst_add, Prod.smul_fst]
    module
  have hclosed : IsClosed S := by
    refine IsSeqClosed.isClosed fun x x₀ hx hlim => ?_
    choose p hp hxp using hx
    obtain ⟨q, hq, ns, hns, h1⟩ := D.compact (fun _ => c) c p tendsto_const_nhds hp
    refine ⟨q, hq, tendsto_nhds_unique (hlim.comp hns.tendsto_atTop) ?_⟩
    have hc2 : Continuous fun q : ℝ × E × ℝ => q.2.1 - μ • b := by fun_prop
    exact ((hc2.tendsto q).comp h1).congr fun j => (hxp _).symm
  obtain ⟨s₀, hs₀, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hconv hs₀).1 hmin
  -- the direction `s₀` is allowed
  obtain ⟨p, hp, h1⟩ := D.one_sided (v := s₀) hmax <| by
    have h2 : Tendsto (fun ε : ℝ => ‖c - ε • s₀‖) (𝓝 0) (𝓝 ‖c‖) := by
      have : Continuous fun ε : ℝ => ‖c - ε • s₀‖ := by fun_prop
      simpa using this.tendsto 0
    exact nhdsWithin_le_nhds ((h2.eventually (gt_mem_nhds hlt)).mono fun ε h => h.le)
  have h3 := hproj _ ⟨p, hp, rfl⟩
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h3
  have h4 : s₀ = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    exact le_antisymm (by linarith) (sq_nonneg _)
  obtain ⟨q, hq, h5⟩ := hs₀
  exact ⟨q, hq, by rw [h4] at h5; exact (sub_eq_zero.1 h5.symm)⟩

/-- **All traces between two solutions occur**: Lemma 10, part two. -/
theorem between (D : DualData H A b G) {μ : ℝ} {c₁ c₂ : E} {p₁ p₂ : ℝ × E × ℝ}
    (h1 : p₁ ∈ G c₁) (h2 : p₂ ∈ G c₂) (s1 : p₁.2.1 = μ • b) (s2 : p₂.2.1 = μ • b) {t : ℝ}
    (ht : t ∈ Icc p₁.2.2 p₂.2.2) : ∃ p ∈ G c₁, p.2.1 = μ • b ∧ p.2.2 = t := by
  have h3 := D.min c₂ c₁ p₂ p₁ h2 h1
  rw [s1] at h3
  obtain ⟨q, hq, h4⟩ := D.eq_case c₁ c₂ p₁ p₂ h1 h2 (by
    rw [s2]
    have h5 : ⟪c₁ - c₂, μ • b⟫_ℝ = -⟪c₂ - c₁, μ • b⟫_ℝ := by rw [← inner_neg_left, neg_sub]
    rw [h5]; linarith)
  obtain ⟨s, t', hs, ht', hst, h6⟩ := (Convex.mem_Icc (ht.1.trans ht.2)).1 ht
  obtain ⟨r, hr, h7⟩ := D.convex c₁ p₁ q h1 hq s ⟨hs, by linarith⟩
  have h8 : 1 - s = t' := by linarith
  rw [h4, h8] at h7
  refine ⟨r, hr, ?_, ?_⟩
  · rw [h7, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, s1, s2, ← add_smul, hst, one_smul]
  · rw [h7, Prod.snd_add, Prod.smul_snd, Prod.smul_snd]; exact h6

/-- **Closed sets of `μ`**: Lemma 10, part three. -/
theorem closed [FiniteDimensional ℝ E] (D : DualData H A b G) {I : Set ℝ} (hI : IsClosed I) :
    IsClosed {μ : ℝ | |μ| ≤ 1 ∧ ∃ c, ‖c‖ < A ∧ ∃ p ∈ G c, p.2.1 = μ • b ∧ p.2.2 ∈ I} := by
  refine IsSeqClosed.isClosed fun μ μ₀ hμ hlim => ?_
  choose h1 c hcA p hp hs hN using hμ
  have h2 : |μ₀| ≤ 1 := le_of_tendsto' ((continuous_abs.tendsto μ₀).comp hlim) h1
  obtain ⟨c₀, hc₀, ns, hns, hc⟩ := (isCompact_closedBall (0 : E) A).tendsto_subseq
    (x := c) fun n => by simpa using (hcA n).le
  obtain ⟨q, hq, ms, hms, h3⟩ := D.compact _ c₀ (fun j => p (ns j)) hc fun j => hp _
  have h4 : q.2.1 = μ₀ • b := by
    refine tendsto_nhds_unique ((((continuous_fst.comp continuous_snd).tendsto q).comp h3).congr
      fun j => hs _) ?_
    exact ((hlim.comp hns.tendsto_atTop).comp hms.tendsto_atTop).smul_const b
  refine ⟨h2, c₀, ?_, q, hq, h4,
    hI.mem_of_tendsto (((continuous_snd.comp continuous_snd).tendsto q).comp h3)
      (.of_forall fun j => hN _)⟩
  refine lt_of_le_of_ne (by simpa using hc₀) fun h => ?_
  have := D.sphere c₀ q μ₀ h hq h2
  rw [h4, sub_self, inner_zero_right] at this
  exact lt_irrefl _ this

end DualData

end NextOrder.OneTheorem.Upper.D2
