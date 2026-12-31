/-
D69N formalization, the route to `WitnessHartree`: auxiliary facts for node H4
(`D69N/Route/HydrogenGap.lean`): from a bound on the operator domain to a gap of the form.
Pure functional analysis.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Spectrum.FormOperator
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# A gap of a nonnegative form from a quadratic bound on its operator

Let `ι : V → H` be a bounded map of complex Hilbert spaces and `a ≥ 0` a bounded Hermitian form on
`V` with Gårding's inequality; write `T u = g` for `a(u, v) = ⟪g, ι v⟫` (all `v`).

* `FormGap.norm_sq_le`: the Cauchy–Schwarz inequality for `a`.
* `FormGap.tendsto_inner_of_form_tendsto_zero`: if `f` is orthogonal to the kernel of `a`, `ι z_n`
  is bounded and `a(z_n, z_n) → 0`, then `⟪f, ι z_n⟫ → 0`.
* `FormGap.gap_of_operator_bound`: if `γ a(u, u) ≤ ‖T u‖²` on the operator domain, then
  `γ ‖ι f‖² ≤ a(f, f)` for `f` orthogonal to the kernel.  Hypothesis and conclusion are
  restricted to the vectors that are fixed by a family of symmetries `R_i` of `(ι, a)`.
* `FormGap.gap_of_parity`: the bound for all vectors, if the kernel is spanned by a unit vector `e`,
  and `γ ‖ι f‖² ≤ a(f, f)` is known for the vectors with `R_i f = -f` for some `i`.

Neither the spectral theorem nor weak compactness is used: `(T + δ) z = δ f` is solved for small
`δ > 0`, the bound is applied to `T (δ⁻¹ z) = f - z`, and `z → 0` weakly because the range of `T` is
dense in the orthogonal complement of the kernel.
-/

set_option autoImplicit false

@[expose] public section

open scoped ComplexConjugate

namespace D69N

namespace FormGap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ}

/-- Cauchy–Schwarz for a nonnegative Hermitian form: `|a(u,v)|² ≤ a(u,u) a(v,v)`. -/
theorem norm_sq_le (ha : ∀ u v, a u v = conj (a v u)) (h0 : ∀ u, 0 ≤ (a u u).re) (u v : V) :
    ‖a u v‖ ^ 2 ≤ (a u u).re * (a v v).re := by
  let c : PreInnerProductSpace.Core ℂ V :=
    { inner := fun x y => a x y
      conj_inner_symm := fun x y => (ha x y).symm
      re_inner_nonneg := h0
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ V _ _ _ c u v
  have e : ‖a v u‖ = ‖a u v‖ := by rw [ha u v, RCLike.norm_conj]
  change ‖a u v‖ * ‖a v u‖ ≤ (a u u).re * (a v v).re at h
  rwa [e, ← sq] at h

/-- A vector with `a(e,e) = 0` is in the kernel of a nonnegative form. -/
theorem apply_eq_zero (ha : ∀ u v, a u v = conj (a v u)) (h0 : ∀ u, 0 ≤ (a u u).re) {e : V}
    (he : (a e e).re = 0) (v : V) : a e v = 0 := by
  have h := norm_sq_le ha h0 e v
  rw [he, zero_mul] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- `a(u - v, u - v) = a(u,u) - 2 Re a(u,v) + a(v,v)`. -/
theorem re_sub_self (ha : ∀ u v, a u v = conj (a v u)) (u v : V) :
    (a (u - v) (u - v)).re = (a u u).re - 2 * (a u v).re + (a v v).re := by
  have h := congrArg Complex.re (ha v u)
  rw [Complex.conj_re] at h
  simp only [map_sub, sub_apply, Complex.sub_re, h]
  ring

/-- `a(u + v, u + v) = a(u,u) + 2 Re a(u,v) + a(v,v)`. -/
theorem re_add_self (ha : ∀ u v, a u v = conj (a v u)) (u v : V) :
    (a (u + v) (u + v)).re = (a u u).re + 2 * (a u v).re + (a v v).re := by
  have h := congrArg Complex.re (ha v u)
  rw [Complex.conj_re] at h
  simp only [map_add, add_apply, Complex.add_re, h]
  ring

theorem re_inner_self (x : H) : (inner ℂ x x : ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The range `{T u}` of the operator of the form. -/
def range (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) : Submodule ℂ H where
  carrier := {g | ∃ u : V, ∀ v : V, a u v = inner ℂ g (ι v)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro p q ⟨u, hu⟩ ⟨w, hw⟩
    exact ⟨u + w, fun v => by simp [hu, hw, inner_add_left]⟩
  smul_mem' := by
    rintro z p ⟨u, hu⟩
    exact ⟨z • u, fun v => by simp [hu, inner_smul_left]⟩

variable [CompleteSpace H] [CompleteSpace V]

/-- Solution of `(T + δ) z = g` for every `δ > 0`, for a nonnegative form with Gårding's
inequality. -/
theorem exists_solution (h0 : ∀ u, 0 ≤ (a u u).re)
    (hG : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2)
    {δ : ℝ} (hδ : 0 < δ) (g : H) :
    ∃ z : V, ∀ v : V, a z v + (δ : ℂ) * inner ℂ (ι z) (ι v) = inner ℂ g (ι v) := by
  obtain ⟨c, hc, C, hC⟩ := hG
  have hM : 0 < |C| + δ := by positivity
  refine exists_forall_form_add_eq_inner ι a (c := δ / (|C| + δ) * c) (by positivity)
    (fun u => ?_) g
  have h1 := hC u
  have h2 := h0 u
  have h3 : C * ‖ι u‖ ^ 2 ≤ (|C| + δ) * ‖ι u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
  have h4 : δ / (|C| + δ) ≤ 1 := (div_le_one hM).2 (by linarith [abs_nonneg C])
  have h5 : 0 ≤ δ / (|C| + δ) := by positivity
  calc δ / (|C| + δ) * c * ‖u‖ ^ 2 = δ / (|C| + δ) * (c * ‖u‖ ^ 2) := by ring
    _ ≤ δ / (|C| + δ) * ((a u u).re + (|C| + δ) * ‖ι u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h5
    _ = δ / (|C| + δ) * (a u u).re + δ * ‖ι u‖ ^ 2 := by field_simp
    _ ≤ (a u u).re + δ * ‖ι u‖ ^ 2 := by nlinarith

omit [CompleteSpace H] [CompleteSpace V] in
/-- The solution of `(T + δ) z = g` is unique. -/
theorem eq_zero_of_solution (h0 : ∀ u, 0 ≤ (a u u).re) (hι : Function.Injective ι) {δ : ℝ}
    (hδ : 0 < δ) {z : V} (hz : ∀ v : V, a z v + (δ : ℂ) * inner ℂ (ι z) (ι v) = 0) : z = 0 := by
  have h := congrArg Complex.re (hz z)
  rw [Complex.add_re, Complex.re_ofReal_mul, re_inner_self, Complex.zero_re] at h
  have h1 := h0 z
  have h2 : ‖ι z‖ ^ 2 ≤ 0 := by
    have : δ * ‖ι z‖ ^ 2 ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this hδ
  have h3 : ι z = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h2 (sq_nonneg _)))
  exact hι (by rw [h3, map_zero])

/-- A vector orthogonal to the kernel of `a` is in the closure of the range of `T`. -/
theorem mem_closure_range (h0 : ∀ u, 0 ≤ (a u u).re)
    (hG : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2)
    {f : H} (hf : ∀ u, (a u u).re = 0 → inner ℂ (ι u) f = 0) :
    f ∈ (range ι a).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).2 fun h hh => ?_
  obtain ⟨u, hu⟩ := exists_solution h0 hG one_pos h
  simp only [Complex.ofReal_one, one_mul] at hu
  -- `T u = h - u` is orthogonal to `h`
  have h1 : inner ℂ (h - ι u) h = 0 :=
    (Submodule.mem_orthogonal _ _).1 hh _ ⟨u, fun v => by
      rw [inner_sub_left, ← hu v, add_sub_cancel_right]⟩
  have h2 : ‖h‖ ^ 2 = (inner ℂ (ι u) h : ℂ).re := by
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [← re_inner_self, h1]
  have h3 := congrArg Complex.re (hu u)
  rw [Complex.add_re, re_inner_self, ← inner_conj_symm, Complex.conj_re, ← h2] at h3
  have h4 : ‖h - ι u‖ ^ 2 = ‖h‖ ^ 2 - 2 * (inner ℂ (ι u) h : ℂ).re + ‖ι u‖ ^ 2 := by
    rw [← inner_conj_symm, Complex.conj_re]
    exact norm_sub_sq (𝕜 := ℂ) h (ι u)
  have h5 := h0 u
  have h6 := sq_nonneg ‖h - ι u‖
  have h7 : ‖h - ι u‖ ^ 2 = 0 := by linarith
  have h8 : h = ι u := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7))
  rw [h8]
  exact hf u (by linarith)

/-- If `f` is orthogonal to the kernel, `ι z_n` is bounded and `a(z_n,z_n) → 0`, then
`⟪f, ι z_n⟫ → 0`. -/
theorem tendsto_inner_of_form_tendsto_zero (ha : ∀ u v, a u v = conj (a v u))
    (h0 : ∀ u, 0 ≤ (a u u).re)
    (hG : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2)
    {f : H} (hf : ∀ u, (a u u).re = 0 → inner ℂ (ι u) f = 0) {z : ℕ → V} {M : ℝ}
    (hM : ∀ n, ‖ι (z n)‖ ≤ M)
    (hz : Filter.Tendsto (fun n => (a (z n) (z n)).re) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => (inner ℂ f (ι (z n)) : ℂ)) Filter.atTop (nhds 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨g, ⟨u, hu⟩, hg⟩ := Metric.mem_closure_iff.1 (mem_closure_range h0 hG hf)
    (ε / (2 * (M + 1))) (by positivity)
  have h1 : Filter.Tendsto (fun n => (a u u).re * (a (z n) (z n)).re) Filter.atTop (nhds 0) := by
    simpa using hz.const_mul (a u u).re
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 h1 ((ε / 2) ^ 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_zero_right]
  have h2 : ‖a u (z n)‖ < ε / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ((norm_sq_le ha h0 u (z n)).trans_lt ?_)
    have := hn₀ n hn
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have h3 : ‖(inner ℂ (f - g) (ι (z n)) : ℂ)‖ ≤ ε / 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [dist_eq_norm] at hg
    calc ‖f - g‖ * ‖ι (z n)‖ ≤ ε / (2 * (M + 1)) * (M + 1) :=
          mul_le_mul hg.le ((hM n).trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have h4 : (inner ℂ f (ι (z n)) : ℂ) = inner ℂ (f - g) (ι (z n)) + a u (z n) := by
    rw [hu, inner_sub_left, sub_add_cancel]
  rw [h4]
  linarith [norm_add_le (inner ℂ (f - g) (ι (z n)) : ℂ) (a u (z n))]

/-- **From the operator to the form.**  Let `a ≥ 0` be a Hermitian form with Gårding's inequality,
invariant, like the inner product of `H`, under the involutions `R_i`.  If `γ a(u,u) ≤ ‖g‖²`
whenever `T u = g` and `u` is invariant, then `γ ‖ι f‖² ≤ a(f,f)` for all invariant `f` orthogonal
to the kernel of `a`. -/
theorem gap_of_operator_bound (ha : ∀ u v, a u v = conj (a v u)) (h0 : ∀ u, 0 ≤ (a u u).re)
    (hG : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2)
    (hι : Function.Injective ι) {J : Type*} {R : J → V →ₗ[ℂ] V}
    (hRa : ∀ i u v, a (R i u) (R i v) = a u v)
    (hRι : ∀ i u v, (inner ℂ (ι (R i u)) (ι (R i v)) : ℂ) = inner ℂ (ι u) (ι v))
    (hRR : ∀ i u, R i (R i u) = u) {γ : ℝ} (hγ : 0 < γ)
    (hop : ∀ (u : V) (g : H), (∀ i, R i u = u) → (∀ v, a u v = inner ℂ g (ι v)) →
      γ * (a u u).re ≤ ‖g‖ ^ 2)
    {f : V} (hRf : ∀ i, R i f = f) (hf : ∀ u, (a u u).re = 0 → inner ℂ (ι u) (ι f) = 0) :
    γ * ‖ι f‖ ^ 2 ≤ (a f f).re := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  -- `(T + δ) z = δ f`
  have hsol : ∀ n, ∃ z : V, ∀ v : V,
      a z v + (δ n : ℂ) * inner ℂ (ι z) (ι v) = (δ n : ℂ) * inner ℂ (ι f) (ι v) := fun n => by
    obtain ⟨z, hz⟩ := exists_solution h0 hG (hδ n) ((δ n : ℂ) • ι f)
    exact ⟨z, fun v => by rw [hz v, inner_smul_left, Complex.conj_ofReal]⟩
  choose z hz using hsol
  -- `z` is invariant
  have hRz : ∀ n i, R i (z n) = z n := fun n i => by
    refine sub_eq_zero.1 (eq_zero_of_solution h0 hι (hδ n) fun v => ?_)
    have h1 := hz n (R i v)
    have h2 := hz n v
    rw [← hRa i, ← hRι i (z n), ← hRι i f, hRR, hRf] at h1
    rw [map_sub, map_sub, sub_apply, inner_sub_left, mul_sub]
    linear_combination h1 - h2
  -- the size of `z`
  have hen : ∀ n, (a (z n) (z n)).re + δ n * ‖ι (z n)‖ ^ 2
      = δ n * (inner ℂ (ι f) (ι (z n)) : ℂ).re := fun n => by
    have h := congrArg Complex.re (hz n (z n))
    rwa [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_inner_self] at h
  have hcs : ∀ n, (inner ℂ (ι f) (ι (z n)) : ℂ).re ≤ ‖ι f‖ * ‖ι (z n)‖ := fun n =>
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hzM : ∀ n, ‖ι (z n)‖ ≤ ‖ι f‖ := fun n => by
    have h1 : δ n * ‖ι (z n)‖ ^ 2 ≤ δ n * (‖ι f‖ * ‖ι (z n)‖) := by
      have := mul_le_mul_of_nonneg_left (hcs n) (hδ n).le
      linarith [hen n, h0 (z n)]
    have h2 := le_of_mul_le_mul_left h1 (hδ n)
    rcases (norm_nonneg (ι (z n))).eq_or_lt with h | h
    · rw [← h]
      exact norm_nonneg _
    · rw [sq] at h2
      exact le_of_mul_le_mul_right h2 h
  have hza : ∀ n, (a (z n) (z n)).re ≤ δ n * ‖ι f‖ ^ 2 := fun n => by
    have h1 := mul_le_mul_of_nonneg_left (hcs n) (hδ n).le
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hzM n) (norm_nonneg (ι f))) (hδ n).le
    have h3 : 0 ≤ δ n * ‖ι (z n)‖ ^ 2 := by have := hδ n; positivity
    rw [sq]
    linarith [hen n]
  have hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Filter.Tendsto (fun n => (a (z n) (z n)).re) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => h0 _) hza ?_
    simpa using hδ0.mul_const (‖ι f‖ ^ 2)
  -- three limits
  have l1 : Filter.Tendsto (fun n => (inner ℂ (ι f) (ι (z n)) : ℂ).re) Filter.atTop (nhds 0) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_inner_of_form_tendsto_zero ha h0 hG hf hzM hlim)
  have l2 : Filter.Tendsto (fun n => (a f (z n)).re) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n => Real.sqrt ((a f f).re * (a (z n) (z n)).re)) Filter.atTop
        (nhds 0) := by
      simpa using (hlim.const_mul (a f f).re).sqrt
    exact squeeze_zero_norm (fun n => (Complex.abs_re_le_norm _).trans
      (Real.le_sqrt_of_sq_le (norm_sq_le ha h0 f (z n)))) h1
  -- the bound for `w = f - z = T (δ⁻¹ z)`
  have hw : ∀ n, γ * ‖ι (f - z n)‖ ^ 2 ≤ (a (f - z n) (f - z n)).re := fun n => by
    have hne : (δ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hδ n).ne'
    have hu : ∀ v, a (((δ n)⁻¹ : ℂ) • z n) v = inner ℂ (ι (f - z n)) (ι v) := fun v => by
      have h1 := hz n v
      rw [map_smulₛₗ, smul_apply, smul_eq_mul, map_sub, inner_sub_left, map_inv₀,
        Complex.conj_ofReal]
      field_simp
      linear_combination h1
    have h1 := hop _ _ (fun i => by rw [map_smul, hRz]) hu
    have h2 := norm_sq_le ha h0 (((δ n)⁻¹ : ℂ) • z n) (f - z n)
    have h3 : ‖a (((δ n)⁻¹ : ℂ) • z n) (f - z n)‖ = ‖ι (f - z n)‖ ^ 2 := by
      rw [hu, inner_self_eq_norm_sq_to_K]
      simp
    rw [h3] at h2
    rcases (sq_nonneg ‖ι (f - z n)‖).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact h0 _
    · refine le_of_mul_le_mul_right ?_ h
      calc γ * ‖ι (f - z n)‖ ^ 2 * ‖ι (f - z n)‖ ^ 2
          = γ * (‖ι (f - z n)‖ ^ 2) ^ 2 := by ring
        _ ≤ γ * ((a (((δ n)⁻¹ : ℂ) • z n) (((δ n)⁻¹ : ℂ) • z n)).re
              * (a (f - z n) (f - z n)).re) := mul_le_mul_of_nonneg_left h2 hγ.le
        _ = γ * (a (((δ n)⁻¹ : ℂ) • z n) (((δ n)⁻¹ : ℂ) • z n)).re
              * (a (f - z n) (f - z n)).re := by ring
        _ ≤ ‖ι (f - z n)‖ ^ 2 * (a (f - z n) (f - z n)).re :=
            mul_le_mul_of_nonneg_right h1 (h0 _)
        _ = (a (f - z n) (f - z n)).re * ‖ι (f - z n)‖ ^ 2 := mul_comm _ _
  have hfin : ∀ n, γ * ‖ι f‖ ^ 2 ≤ (a f f).re - 2 * (a f (z n)).re + (a (z n) (z n)).re
      + 2 * γ * (inner ℂ (ι f) (ι (z n)) : ℂ).re := fun n => by
    have h1 := hw n
    have h2 : ‖ι (f - z n)‖ ^ 2
        = ‖ι f‖ ^ 2 - 2 * (inner ℂ (ι f) (ι (z n)) : ℂ).re + ‖ι (z n)‖ ^ 2 := by
      rw [map_sub]
      exact norm_sub_sq (𝕜 := ℂ) (ι f) (ι (z n))
    rw [re_sub_self ha, h2] at h1
    have h3 : 0 ≤ γ * ‖ι (z n)‖ ^ 2 := by positivity
    linarith
  refine ge_of_tendsto (x := Filter.atTop) ?_ (Filter.Eventually.of_forall hfin)
  simpa using ((l2.const_mul 2).const_sub (a f f).re |>.add hlim).add (l1.const_mul (2 * γ))

/-- **The gap from parity.**  In addition to the hypotheses of `gap_of_operator_bound` let the
kernel of `a` be spanned by an invariant vector `e` with `‖ι e‖ = 1`, let `R_0, R_1, R_2` commute,
and let `γ ‖ι f‖² ≤ a(f,f)` for all `f` with `R_i f = -f` for some `i`.  Then
`γ (‖ι f‖² - |⟪ι e, ι f⟫|²) ≤ a(f,f)` for all `f`. -/
theorem gap_of_parity (ha : ∀ u v, a u v = conj (a v u)) (h0 : ∀ u, 0 ≤ (a u u).re)
    (hG : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2)
    (hι : Function.Injective ι) {R : Fin 3 → V →ₗ[ℂ] V}
    (hRa : ∀ i u v, a (R i u) (R i v) = a u v)
    (hRι : ∀ i u v, (inner ℂ (ι (R i u)) (ι (R i v)) : ℂ) = inner ℂ (ι u) (ι v))
    (hRR : ∀ i u, R i (R i u) = u) (hRc : ∀ i j u, R i (R j u) = R j (R i u))
    {γ : ℝ} (hγ : 0 < γ)
    (hop : ∀ (u : V) (g : H), (∀ i, R i u = u) → (∀ v, a u v = inner ℂ g (ι v)) →
      γ * (a u u).re ≤ ‖g‖ ^ 2)
    (hodd : ∀ (i : Fin 3) (u : V), R i u = -u → γ * ‖ι u‖ ^ 2 ≤ (a u u).re)
    {e : V} (he0 : (a e e).re = 0) (he1 : ‖ι e‖ = 1) (hRe : ∀ i, R i e = e)
    (hker : ∀ u, (a u u).re = 0 → ∃ c : ℂ, u = c • e) (f : V) :
    γ * (‖ι f‖ ^ 2 - ‖(inner ℂ (ι e) (ι f) : ℂ)‖ ^ 2) ≤ (a f f).re := by
  -- the bound for invariant vectors
  have heven : ∀ g : V, (∀ i, R i g = g) →
      γ * (‖ι g‖ ^ 2 - ‖(inner ℂ (ι e) (ι g) : ℂ)‖ ^ 2) ≤ (a g g).re := fun g hg => by
    obtain ⟨k, hk⟩ : ∃ k : ℂ, k = inner ℂ (ι e) (ι g) := ⟨_, rfl⟩
    have hee : (inner ℂ (ι e) (ι e) : ℂ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he1]
      simp
    have h1 : (inner ℂ (ι e) (ι (g - k • e)) : ℂ) = 0 := by
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hee, ← hk, mul_one, sub_self]
    have h2 := gap_of_operator_bound ha h0 hG hι hRa hRι hRR hγ hop (f := g - k • e)
      (fun i => by rw [map_sub, map_smul, hg, hRe]) fun u hu => by
        obtain ⟨c, rfl⟩ := hker u hu
        rw [map_smul, inner_smul_left, h1, mul_zero]
    have h3 := apply_eq_zero ha h0 he0
    have h4 : (a (g - k • e) (g - k • e)).re = (a g g).re := by
      have h5 : a g e = 0 := by rw [ha, h3, map_zero]
      rw [re_sub_self ha]
      simp [h3, h5]
    have h5 : ‖ι (g - k • e)‖ ^ 2 = ‖ι g‖ ^ 2 - ‖k‖ ^ 2 := by
      have h6 : ‖ι g‖ ^ 2 = ‖ι (g - k • e)‖ ^ 2 + ‖k • ι e‖ ^ 2 := by
        have h7 : ι g = ι (g - k • e) + k • ι e := by rw [map_sub, map_smul, sub_add_cancel]
        rw [h7, norm_add_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm, h1]
        simp
      rw [h6, norm_smul, he1, mul_one, add_sub_cancel_right]
    rw [h4, h5, hk] at h2
    exact h2
  -- averaging over one involution
  have hstep : ∀ (i : Fin 3) (g : V),
      γ * (‖ι ((1 / 2 : ℂ) • (g + R i g))‖ ^ 2
        - ‖(inner ℂ (ι e) (ι ((1 / 2 : ℂ) • (g + R i g))) : ℂ)‖ ^ 2)
          ≤ (a ((1 / 2 : ℂ) • (g + R i g)) ((1 / 2 : ℂ) • (g + R i g))).re →
      γ * (‖ι g‖ ^ 2 - ‖(inner ℂ (ι e) (ι g) : ℂ)‖ ^ 2) ≤ (a g g).re := fun i g h => by
    obtain ⟨p, hp⟩ : ∃ p : V, p = (1 / 2 : ℂ) • (g + R i g) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : V, q = (1 / 2 : ℂ) • (g - R i g) := ⟨_, rfl⟩
    rw [← hp] at h
    have hRp : R i p = p := by rw [hp, map_smul, map_add, hRR, add_comm]
    have hRq : R i q = -q := by rw [hq, map_smul, map_sub, hRR, ← smul_neg, neg_sub]
    have hpq : g = p + q := by rw [hp, hq]; module
    have h1 := hodd i q hRq
    have h2 : a p q = 0 := by
      have := hRa i p q
      rw [hRp, hRq, map_neg] at this
      exact self_eq_neg.1 this.symm
    have h3 : ∀ x : V, R i x = x → (inner ℂ (ι x) (ι q) : ℂ) = 0 := fun x hx => by
      have := hRι i x q
      rw [hx, hRq, map_neg, inner_neg_right] at this
      exact self_eq_neg.1 this.symm
    have h4 : ‖ι g‖ ^ 2 = ‖ι p‖ ^ 2 + ‖ι q‖ ^ 2 := by
      rw [hpq, map_add, norm_add_sq (𝕜 := ℂ), h3 p hRp]
      simp
    have h5 : (inner ℂ (ι e) (ι g) : ℂ) = inner ℂ (ι e) (ι p) := by
      rw [hpq, map_add, inner_add_right, h3 e (hRe i), add_zero]
    have h6 : (a g g).re = (a p p).re + (a q q).re := by
      rw [hpq, re_add_self ha, h2]
      simp
    rw [h4, h5, h6]
    linarith
  refine hstep 0 f (hstep 1 _ (hstep 2 _ (heven _ fun i => ?_)))
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_smul, map_add, hRR,
      hRc 0 1, hRc 0 2, hRc 1 2] <;> module

end FormGap

end D69N
