module

public import NextOrder.Returns.Metaplectic

/-!
# Unitary propagators from solutions with test vectors as values

Let `𝒮` be a set of test vectors in a Hilbert space `E` (`j : 𝒮 → E`), and let `a(t) : 𝒮 → E` be
symmetric, `⟨a(t)φ, ψ⟩ = ⟨φ, a(t)ψ⟩`.  Assume that for every time `t₀` and every vector `g i` of a
family with dense span there is a solution `G : ℝ → 𝒮` of `G' = -i a(t) G` with `G(t₀) = g i`.
Then there is a strongly continuous family of unitary operators `U(t)` with `U(0) = 1` and
`d/dt ⟨φ, U(t)u⟩ = -i ⟨a(t)φ, U(t)u⟩` for `φ ∈ 𝒮`, `u ∈ E` (`exists_unitary_of_solutions`).

* `inner_solution_eq`: the scalar product of two solutions is constant.
* `exists_isometry`: so `g i ↦ G i t` extends to an isometry `U(t)`.
* `continuous_of_dense`, `weak_of_dense`: strong continuity and the weak equation hold on the span
  and pass to the closure.
* `surjective_of_weak`: if `G(t₀) = g i`, then `⟨g i, U(t₀)u⟩ = ⟨G(0), u⟩` and `‖G(0)‖ = ‖g i‖`, so
  `U(t₀)G(0) = g i`.  The range is closed and contains the span of the `g i`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace NextOrder

namespace Propagators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {𝒮 κ : Type*}

/-- `G : ℝ → 𝒮` is a solution of `G' = -i a(t) G`, in the norm of `E`. -/
def IsSolution (j : 𝒮 → E) (a : ℝ → 𝒮 → E) (G : ℝ → 𝒮) : Prop :=
  ∀ t, HasDerivAt (fun s => j (G s)) (-I • a t (G t)) t

variable {j : 𝒮 → E} {a : ℝ → 𝒮 → E}

/-- The scalar product of a solution `G` and of a curve `u(t)` that solves the equation in the weak
sense is constant. -/
theorem inner_weak_eq {G : ℝ → 𝒮} (hG : IsSolution j a G) {u : ℝ → E} (hu : Continuous u)
    (hw : ∀ φ t, HasDerivAt (fun s => ⟪j φ, u s⟫_ℂ) (-I * ⟪a t φ, u t⟫_ℂ) t) (s t : ℝ) :
    ⟪j (G s), u s⟫_ℂ = ⟪j (G t), u t⟫_ℂ := by
  have h : ∀ t, HasDerivAt (fun s => ⟪j (G s), u s⟫_ℂ) 0 t := fun t => by
    refine (Ret.hasDerivAt_inner_of_weak (hG t) hu.continuousAt (hw (G t) t)).congr_deriv ?_
    rw [inner_smul_left, map_neg, Complex.conj_I]; ring
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t

/-- A solution solves the equation in the weak sense, because `a(t)` is symmetric. -/
theorem weak_solution (hs : ∀ t φ ψ, ⟪a t φ, j ψ⟫_ℂ = ⟪j φ, a t ψ⟫_ℂ) {G : ℝ → 𝒮}
    (hG : IsSolution j a G) (φ : 𝒮) (t : ℝ) :
    HasDerivAt (fun s => ⟪j φ, j (G s)⟫_ℂ) (-I * ⟪a t φ, j (G t)⟫_ℂ) t := by
  refine ((hasDerivAt_const t (j φ)).inner ℂ (hG t)).congr_deriv ?_
  rw [inner_zero_left, add_zero, inner_smul_right, hs]

/-- The scalar product of two solutions is constant. -/
theorem inner_solution_eq (hs : ∀ t φ ψ, ⟪a t φ, j ψ⟫_ℂ = ⟪j φ, a t ψ⟫_ℂ) {G H : ℝ → 𝒮}
    (hG : IsSolution j a G) (hH : IsSolution j a H) (s t : ℝ) :
    ⟪j (G s), j (H s)⟫_ℂ = ⟪j (G t), j (H t)⟫_ℂ :=
  inner_weak_eq hG (continuous_iff_continuousAt.2 fun t => (hH t).continuousAt)
    (weak_solution hs hH) s t

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- A map of a family with dense span that preserves the scalar products extends to an isometry. -/
theorem exists_isometry [CompleteSpace E] {v w : κ → E} (h : ∀ i k, ⟪v i, v k⟫_ℂ = ⟪w i, w k⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (range v) : Set E)) : ∃ T : E →ₗᵢ[ℂ] E, ∀ i, T (v i) = w i := by
  set e := Finsupp.linearCombination ℂ v with he
  set f := Finsupp.linearCombination ℂ w with hf
  have h1 : DenseRange e := by
    rw [← Finsupp.range_linearCombination] at hd
    exact hd
  have h2 : ∀ x, ‖f x‖ = ‖e x‖ := fun x => by
    have h3 : ⟪f x, f x⟫_ℂ = ⟪e x, e x⟫_ℂ := by
      simp only [he, hf, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, h]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h3]
  refine ⟨f.extendOfIsometry h1 h2, fun i => ?_⟩
  have h4 := f.extendOfIsometry_eq h1 h2 (Finsupp.single i 1)
  simpa [he, hf] using h4

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Strong continuity of isometries passes from a dense set to the whole space. -/
theorem continuous_of_dense {U : ℝ → (E →ₗᵢ[ℂ] E)} {D : Submodule ℂ E} (hD : Dense (D : Set E))
    (h : ∀ u ∈ D, Continuous fun t => U t u) (u : E) : Continuous fun t => U t u := by
  refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
  obtain ⟨ε, hε, hV⟩ := Metric.mem_uniformity_dist.1 hV
  obtain ⟨u', hu', h'⟩ := hD.exists_dist_lt u hε
  exact ⟨fun t => U t u', h u' hu', fun t => hV (by rwa [(U t).dist_map])⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The weak equation for a fixed `φ` passes from a dense set to the whole space, if `a(t)φ` is
locally bounded in `t`. -/
theorem weak_of_dense {U : ℝ → (E →ₗᵢ[ℂ] E)} {D : Submodule ℂ E} (hD : Dense (D : Set E))
    {x : E} {y : ℝ → E} (hy : ∀ t, ∃ C, ∀ᶠ s in 𝓝 t, ‖y s‖ ≤ C)
    (h : ∀ u ∈ D, ∀ t, HasDerivAt (fun s => ⟪x, U s u⟫_ℂ) (-I * ⟪y t, U t u⟫_ℂ) t) (u : E) (t : ℝ) :
    HasDerivAt (fun s => ⟪x, U s u⟫_ℂ) (-I * ⟪y t, U t u⟫_ℂ) t := by
  obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.1 (hD u)
  obtain ⟨C, hC⟩ := hy t
  obtain ⟨s, hs, hso, hts⟩ := eventually_nhds_iff.1 hC
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun n s => ⟪x, U s (v n)⟫_ℂ)
    (f' := fun n s => -I * ⟪y s, U s (v n)⟫_ℂ) (g' := fun s => -I * ⟪y s, U s u⟫_ℂ) hso ?_
    (.of_forall fun n r _ => h (v n) (hv n) r) (fun r _ => ?_) hts
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n => |C| * ‖u - v n‖) atTop (𝓝 0) := by
      have h2 := ((tendsto_const_nhds (x := u)).sub hvu).norm.const_mul |C|
      simpa using h2
    filter_upwards [h1.eventually_lt_const hε] with n hn r hr
    refine lt_of_le_of_lt ?_ hn
    rw [dist_eq_norm, ← mul_sub, ← inner_sub_right, ← map_sub, norm_mul, norm_neg, Complex.norm_I,
      one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(U r).norm_map]
    gcongr
    exact (hs r hr).trans (le_abs_self C)
  · exact ((continuous_const.inner (U r).continuous).tendsto u).comp hvu

/-- The operators of the propagator are surjective, if the equation can be solved backwards for a
family of initial values with dense span. -/
theorem surjective_of_weak [CompleteSpace E] (hs : ∀ t φ ψ, ⟪a t φ, j ψ⟫_ℂ = ⟪j φ, a t ψ⟫_ℂ)
    {U : ℝ → (E →ₗᵢ[ℂ] E)} (h0 : ∀ u, U 0 u = u) (hc : ∀ u, Continuous fun t => U t u)
    (hw : ∀ u φ t, HasDerivAt (fun s => ⟪j φ, U s u⟫_ℂ) (-I * ⟪a t φ, U t u⟫_ℂ) t) {g : κ → E}
    (hd : Dense (Submodule.span ℂ (range g) : Set E)) {t : ℝ}
    (hG : ∀ i, ∃ G : ℝ → 𝒮, IsSolution j a G ∧ j (G t) = g i) : Function.Surjective (U t) := by
  have h1 : ∀ i, g i ∈ LinearMap.range (U t).toLinearMap := fun i => by
    obtain ⟨G, hG, e⟩ := hG i
    refine ⟨j (G 0), ?_⟩
    change U t (j (G 0)) = g i
    have h2 : ⟪g i, U t (j (G 0))⟫_ℂ = ⟪j (G 0), j (G 0)⟫_ℂ := by
      rw [← e, inner_weak_eq hG (hc _) (hw _) t 0, h0]
    have h3 : ⟪g i, g i⟫_ℂ = ⟪j (G 0), j (G 0)⟫_ℂ := by
      rw [← e]; exact inner_solution_eq hs hG hG t 0
    have h4 : ⟪U t (j (G 0)), g i⟫_ℂ = ⟪j (G 0), j (G 0)⟫_ℂ := by
      rw [← inner_conj_symm, h2, inner_conj_symm]
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ, inner_sub_left, inner_sub_right, inner_sub_right,
      LinearIsometry.inner_map_map, h2, h3, h4]
    ring
  have h2 : IsClosed (range (U t)) := (U t).isometry.isClosedEmbedding.isClosed_range
  have h3 : (Submodule.span ℂ (range g) : Set E) ⊆ range (U t) := by
    have h4 : Submodule.span ℂ (range g) ≤ LinearMap.range (U t).toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
    exact fun x hx => h4 hx
  exact fun x => h2.closure_subset_iff.2 h3 (hd x)

/-- **Existence of the propagator.**  If the generators `a(t)` are symmetric and `a(t)φ` is locally
bounded in `t`, and if the equation `G' = -i a(t) G` has solutions with test vectors as values for
the initial values `g i` at every time `t₀`, where the `g i` have a dense span, then there is a
unitary propagator. -/
theorem exists_unitary_of_solutions [CompleteSpace E]
    (hs : ∀ t φ ψ, ⟪a t φ, j ψ⟫_ℂ = ⟪j φ, a t ψ⟫_ℂ)
    (hb : ∀ φ t, ∃ C, ∀ᶠ s in 𝓝 t, ‖a s φ‖ ≤ C) {g : κ → E}
    (hd : Dense (Submodule.span ℂ (range g) : Set E))
    (hG : ∀ t₀ i, ∃ G : ℝ → 𝒮, IsSolution j a G ∧ j (G t₀) = g i) :
    ∃ U : ℝ → (E ≃ₗᵢ[ℂ] E), (∀ u, U 0 u = u) ∧ (∀ u, Continuous fun t => U t u) ∧
      ∀ u φ t, HasDerivAt (fun s => ⟪j φ, U s u⟫_ℂ) (-I * ⟪a t φ, U t u⟫_ℂ) t := by
  choose G hG0' using hG 0
  have hG' := fun i => (hG0' i).1
  have hG0 := fun i => (hG0' i).2
  have h1 : ∀ t, ∃ T : E →ₗᵢ[ℂ] E, ∀ i, T (g i) = j (G i t) := fun t =>
    exists_isometry (fun i k => by
      rw [← hG0 i, ← hG0 k]; exact inner_solution_eq hs (hG' i) (hG' k) 0 t) hd
  choose T hT using h1
  -- the three properties on the span
  have h0 : ∀ u, T 0 u = u := fun u => by
    have h2 := ContinuousLinearMap.ext_on hd (f := (T 0).toContinuousLinearMap)
      (g := ContinuousLinearMap.id ℂ E)
      (by rintro _ ⟨i, rfl⟩; exact (hT 0 i).trans (hG0 i))
    exact congrArg (fun S : E →L[ℂ] E => S u) h2
  have hc : ∀ u, Continuous fun t => T t u := continuous_of_dense hd fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simp only [hT]
      exact continuous_iff_continuousAt.2 fun t => (hG' i t).continuousAt
    | zero => simpa using continuous_const
    | add x y _ _ hx hy => simpa using! hx.add hy
    | smul c x _ hx => simpa using! hx.const_smul c
  have hw : ∀ u φ t, HasDerivAt (fun s => ⟪j φ, T s u⟫_ℂ) (-I * ⟪a t φ, T t u⟫_ℂ) t :=
    fun u φ t => weak_of_dense hd (hb φ) (fun u hu => by
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        simp only [hT]
        exact weak_solution hs (hG' i) φ
      | zero => simpa using fun t => hasDerivAt_const t (0 : ℂ)
      | add x y _ _ hx hy =>
        intro t
        simp only [map_add, inner_add_right, mul_add]
        exact (hx t).fun_add (hy t)
      | smul c x _ hx =>
        intro t
        simp only [map_smul, inner_smul_right, mul_left_comm (-I) c]
        exact (hx t).const_mul c) u t
  have hsur := fun t => surjective_of_weak hs h0 hc hw hd (hG t)
  exact ⟨fun t => LinearIsometryEquiv.ofSurjective (T t) (hsur t), h0, hc, hw⟩

end Propagators

end NextOrder
