/-
D69N formalization, the route to `WitnessHartree`: node F1, the ground space of a closed form.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# F1, ground space

`F1_GroundSpace_holds` proves `F1_GroundSpace` (`D69N/Route/Statements.lean`).  This is abstract
theory of Hermitian forms; no other node is used.

Let `ι : V → H` be continuous and injective, `a` a continuous Hermitian form on `V` with a Gårding
inequality, `E` its infimum, and `q(u) = a(u, u) - E ‖ι u‖² ≥ 0` (`F1.q`).  By hypothesis
`q(u) ≥ γ ‖ι u‖² - K ∑_{i<r} |⟨ξ_i, ι u⟩|²` with `γ > 0`.

* `F1.exists_tendsto_of_q_tendsto_zero` (compactness): if `‖ι f_n‖ = 1` and `q(f_n) → 0`, then a
  subsequence converges in `V`, to a vector `g` with `‖ι g‖ = 1` and `q(g) = 0`.
* `F1.groundSpace`: the space of all `u` with `a(u, ·) = E ⟨ι u, ι ·⟩`; it is `{q = 0}`
  (`F1.mem_groundSpace_iff_q`), and its dimension is at most `r` (`F1.injective_coords`).
* `F1.exists_orthonormal`: a nonzero ground space has a basis `u_i` with orthonormal `ι u_i`.
* The gap: if there were none, the parts of suitable vectors orthogonal to the ground space, after
  normalisation, would converge to a unit vector in the ground space and orthogonal to it.
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology
open scoped ComplexConjugate

namespace D69N

namespace F1

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## The form `q = a - E` -/

/-- `q(u) = a(u, u) - E ‖ι u‖²`. -/
noncomputable def q (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) (E : ℝ) (u : V) : ℝ :=
  (a u u).re - E * ‖ι u‖ ^ 2

variable {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ} {E : ℝ}

/-- `q(u + v) = q(u) + q(v) + 2 Re (a(u, v) - E ⟨ι u, ι v⟩)`. -/
theorem q_add (h : ∀ u v, a u v = conj (a v u)) (u v : V) :
    q ι a E (u + v) = q ι a E u + q ι a E v
      + 2 * (a u v - (E : ℂ) * inner ℂ (ι u) (ι v)).re := by
  have h1 : (a v u).re = (a u v).re := by rw [h v u, Complex.conj_re]
  have h2 : ‖ι (u + v)‖ ^ 2 = ‖ι u‖ ^ 2 + 2 * (inner ℂ (ι u) (ι v)).re + ‖ι v‖ ^ 2 := by
    rw [map_add]; exact norm_add_sq (𝕜 := ℂ) _ _
  unfold q
  rw [h2]
  simp only [map_add, add_apply, Complex.add_re, Complex.sub_re, h1, Complex.re_ofReal_mul]
  ring

theorem q_smul (c : ℂ) (u : V) : q ι a E (c • u) = ‖c‖ ^ 2 * q ι a E u := by
  have h : a (c • u) (c • u) = ((‖c‖ ^ 2 : ℝ) : ℂ) * a u u := by
    rw [map_smul, map_smulₛₗ, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm c,
      Complex.conj_mul', Complex.ofReal_pow]
  unfold q
  rw [h, map_smul, norm_smul, Complex.re_ofReal_mul]
  ring

theorem q_neg (u : V) : q ι a E (-u) = q ι a E u := by
  simp only [q, map_neg, neg_apply, neg_neg, norm_neg]

theorem continuous_q : Continuous (q ι a E) := by
  have h : Continuous fun u => a u u := a.continuous.clm_apply continuous_id
  unfold q
  fun_prop

/-- `q(u - v) ≤ 2 q(u) + 2 q(v)` if `q ≥ 0`. -/
theorem q_sub_le (h : ∀ u v, a u v = conj (a v u)) (hq : ∀ u, 0 ≤ q ι a E u) (u v : V) :
    q ι a E (u - v) ≤ 2 * q ι a E u + 2 * q ι a E v := by
  have h1 := q_add (ι := ι) (E := E) h u v
  have h2 := q_add (ι := ι) (E := E) h u (-v)
  rw [q_neg, ← sub_eq_add_neg] at h2
  have h3 := hq (u + v)
  simp only [map_neg, inner_neg_right, mul_neg, sub_neg_eq_add, Complex.add_re, Complex.neg_re,
    Complex.sub_re] at h1 h2
  linarith

/-- If `t² Q + 2 t β ≥ 0` for all real `t`, then `β = 0`. -/
theorem eq_zero_of_quadratic_nonneg {Q β : ℝ} (h : ∀ t : ℝ, 0 ≤ t ^ 2 * Q + 2 * t * β) :
    β = 0 := by
  have h1 : discrim Q (2 * β) 0 ≤ 0 := discrim_le_zero fun t => by linarith [h t]
  rw [discrim] at h1
  nlinarith

/-- If `q ≥ 0` and `q(u) = 0`, then `a(u, v) = E ⟨ι u, ι v⟩` for all `v`. -/
theorem apply_eq_of_q_eq_zero (h : ∀ u v, a u v = conj (a v u)) (hq : ∀ u, 0 ≤ q ι a E u) {u : V}
    (hu : q ι a E u = 0) (v : V) : a u v = (E : ℂ) * inner ℂ (ι u) (ι v) := by
  have key : ∀ w : V, (a u w - (E : ℂ) * inner ℂ (ι u) (ι w)).re = 0 := by
    intro w
    refine eq_zero_of_quadratic_nonneg (Q := q ι a E w) fun t => ?_
    have h1 := hq (u + (t : ℂ) • w)
    have h2 : a u ((t : ℂ) • w) - (E : ℂ) * inner ℂ (ι u) (ι ((t : ℂ) • w))
        = (t : ℂ) * (a u w - (E : ℂ) * inner ℂ (ι u) (ι w)) := by
      rw [map_smul, map_smul, inner_smul_right, smul_eq_mul]
      ring
    rw [q_add h, hu, q_smul, h2, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at h1
    linarith
  have h1 := key (Complex.I • v)
  have h2 : a u (Complex.I • v) - (E : ℂ) * inner ℂ (ι u) (ι (Complex.I • v))
      = Complex.I * (a u v - (E : ℂ) * inner ℂ (ι u) (ι v)) := by
    rw [map_smul, map_smul, inner_smul_right, smul_eq_mul]
    ring
  rw [h2, Complex.I_mul_re, neg_eq_zero] at h1
  exact sub_eq_zero.1 (Complex.ext (key v) h1)

/-! ## Compactness -/

/-- The Gårding inequality and the bound with the gap `γ` control the norm of `V`:
`c ‖u‖² ≤ (1 + |E + C|/γ) q(u) + (|E + C|/γ) |K| ∑_i |⟨ξ_i, ι u⟩|²`. -/
theorem norm_sq_le {γ K c C : ℝ} {r : ℕ} {ξ : Fin r → H} (hγ : 0 < γ)
    (hC : ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2)
    (hK : ∀ u, (E + γ) * ‖ι u‖ ^ 2 - K * ∑ i, ‖(inner ℂ (ξ i) (ι u) : ℂ)‖ ^ 2 ≤ (a u u).re)
    (u : V) : c * ‖u‖ ^ 2 ≤ (1 + |E + C| / γ) * q ι a E u
      + |E + C| / γ * |K| * ∑ i, ‖(inner ℂ (ξ i) (ι u) : ℂ)‖ ^ 2 := by
  have h1 := hC u
  have h2 := hK u
  set S := ∑ i, ‖(inner ℂ (ξ i) (ι u) : ℂ)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (a u u).re = q ι a E u + E * ‖ι u‖ ^ 2 := by unfold q; ring
  rw [e] at h1 h2
  have h3 : ‖ι u‖ ^ 2 ≤ (q ι a E u + |K| * S) / γ := by
    rw [le_div_iff₀ hγ]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self K) hS]
  have h4 : (E + C) * ‖ι u‖ ^ 2 ≤ |E + C| * ((q ι a E u + |K| * S) / γ) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  have h5 : |E + C| * ((q ι a E u + |K| * S) / γ)
      = |E + C| / γ * q ι a E u + |E + C| / γ * |K| * S := by ring
  linarith

/-- **Compactness.**  If `‖ι f_n‖ = 1` and `q(f_n) → 0`, then a subsequence converges in `V` to a
vector `g` with `‖ι g‖ = 1` and `q(g) = 0`. -/
theorem exists_tendsto_of_q_tendsto_zero [CompleteSpace V] {γ K : ℝ} {r : ℕ} {ξ : Fin r → H}
    (h : ∀ u v, a u v = conj (a v u)) (hq : ∀ u, 0 ≤ q ι a E u)
    (hg : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2) (hγ : 0 < γ)
    (hK : ∀ u, (E + γ) * ‖ι u‖ ^ 2 - K * ∑ i, ‖(inner ℂ (ξ i) (ι u) : ℂ)‖ ^ 2 ≤ (a u u).re)
    (f : ℕ → V) (hf : ∀ n, ‖ι (f n)‖ = 1)
    (hf0 : Tendsto (fun n => q ι a E (f n)) atTop (𝓝 0)) :
    ∃ g : V, ∃ φ : ℕ → ℕ, Tendsto (fun n => f (φ n)) atTop (𝓝 g) ∧ ‖ι g‖ = 1 ∧ q ι a E g = 0 := by
  obtain ⟨c, hc, C, hC⟩ := hg
  -- the coordinates `⟨ξ_i, ι f_n⟩` are bounded; pass to a convergent subsequence
  let x : ℕ → (Fin r → ℂ) := fun n i => inner ℂ (ξ i) (ι (f n))
  have hxb : ∀ n, x n ∈ Metric.closedBall (0 : Fin r → ℂ) (∑ i, ‖ξ i‖) := by
    intro n
    rw [mem_closedBall_zero_iff,
      pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    intro i
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hf, mul_one]
    exact Finset.single_le_sum (f := fun i => ‖ξ i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨x0, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hxb
  have hq' : Tendsto (fun n => q ι a E (f (φ n))) atTop (𝓝 0) := hf0.comp hφ.tendsto_atTop
  -- the subsequence is a Cauchy sequence in `V`
  have hcau : CauchySeq fun n => f (φ n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hsq : Tendsto (fun p : ℕ × ℕ => c * ‖f (φ p.1) - f (φ p.2)‖ ^ 2) atTop (𝓝 0) := by
      have t1 : Tendsto (fun p : ℕ × ℕ => q ι a E (f (φ p.1))) atTop (𝓝 0) := by
        rw [← prod_atTop_atTop_eq]; exact hq'.comp tendsto_fst
      have t2 : Tendsto (fun p : ℕ × ℕ => q ι a E (f (φ p.2))) atTop (𝓝 0) := by
        rw [← prod_atTop_atTop_eq]; exact hq'.comp tendsto_snd
      have t3 : Tendsto (fun p : ℕ × ℕ => ∑ i, ‖x (φ p.1) i - x (φ p.2) i‖ ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun p : ℕ × ℕ => ∑ i, ‖x (φ p.1) i - x (φ p.2) i‖ ^ 2) atTop
            (𝓝 (∑ i, ‖x0 i - x0 i‖ ^ 2)) := by
          refine tendsto_finsetSum _ fun i _ => ?_
          rw [← prod_atTop_atTop_eq]
          have hi := tendsto_pi_nhds.1 hlim i
          exact (((hi.comp tendsto_fst).sub (hi.comp tendsto_snd)).norm).pow 2
        simpa using h0
      have t4 := ((t1.const_mul (2 * (1 + |E + C| / γ))).add
        (t2.const_mul (2 * (1 + |E + C| / γ)))).add (t3.const_mul (|E + C| / γ * |K|))
      simp only [mul_zero, add_zero] at t4
      refine squeeze_zero (fun p => mul_nonneg hc.le (sq_nonneg _)) (fun p => ?_) t4
      refine (norm_sq_le hγ hC hK _).trans ?_
      have h1 : (0 : ℝ) ≤ 1 + |E + C| / γ := by positivity
      have h2 := mul_le_mul_of_nonneg_left
        (q_sub_le (ι := ι) (E := E) h hq (f (φ p.1)) (f (φ p.2))) h1
      have h3 : ∀ i, (inner ℂ (ξ i) (ι (f (φ p.1) - f (φ p.2))) : ℂ)
          = x (φ p.1) i - x (φ p.2) i := fun i => by rw [map_sub, inner_sub_right]
      simp only [h3]
      linarith
    have h1 := (hsq.const_mul c⁻¹).sqrt
    simp only [mul_zero, Real.sqrt_zero] at h1
    refine h1.congr fun p => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  obtain ⟨g, hgl⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨g, φ, hgl, tendsto_nhds_unique ((ι.continuous.tendsto g).comp hgl).norm
      (tendsto_const_nhds.congr fun n => (hf _).symm),
    tendsto_nhds_unique ((continuous_q.tendsto g).comp hgl) hq'⟩

/-! ## The ground space -/

/-- The ground space: all `u` with `a(u, v) = E ⟨ι u, ι v⟩` for every `v`. -/
def groundSpace (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) (E : ℝ) : Submodule ℂ V where
  carrier := {u | ∀ v, a u v = (E : ℂ) * inner ℂ (ι u) (ι v)}
  zero_mem' := fun v => by
    rw [map_zero, map_zero, zero_apply, inner_zero_left, mul_zero]
  add_mem' := fun {u w} hu hw v => by
    rw [map_add, add_apply, hu v, hw v, map_add, inner_add_left, mul_add]
  smul_mem' := fun c u hu v => by
    rw [map_smulₛₗ, smul_apply, hu v, map_smul, inner_smul_left, smul_eq_mul, mul_left_comm]

theorem mem_groundSpace {u : V} :
    u ∈ groundSpace ι a E ↔ ∀ v, a u v = (E : ℂ) * inner ℂ (ι u) (ι v) := Iff.rfl

theorem q_eq_zero_of_mem {u : V} (hu : u ∈ groundSpace ι a E) : q ι a E u = 0 := by
  have h1 : (inner ℂ (ι u) (ι u) : ℂ).re = ‖ι u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ι u)
  rw [q, mem_groundSpace.1 hu u, Complex.re_ofReal_mul, h1, sub_self]

/-- The ground space is the set of zeros of `q`, if `q ≥ 0`. -/
theorem mem_groundSpace_iff_q (h : ∀ u v, a u v = conj (a v u)) (hq : ∀ u, 0 ≤ q ι a E u) {u : V} :
    u ∈ groundSpace ι a E ↔ q ι a E u = 0 :=
  ⟨q_eq_zero_of_mem, fun hu => apply_eq_of_q_eq_zero h hq hu⟩

/-- The coordinates `u ↦ (⟨ξ_i, ι u⟩)_i` on the ground space. -/
noncomputable def coords (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) (E : ℝ) {r : ℕ}
    (ξ : Fin r → H) : groundSpace ι a E →ₗ[ℂ] (Fin r → ℂ) :=
  LinearMap.pi fun i =>
    ((innerSL ℂ (ξ i)).comp ι).toLinearMap.comp (groundSpace ι a E).subtype

/-- The coordinates determine the vectors of the ground space, so its dimension is at most `r`. -/
theorem injective_coords {γ K : ℝ} {r : ℕ} {ξ : Fin r → H} (hinj : Function.Injective ι)
    (hγ : 0 < γ)
    (hK : ∀ u, (E + γ) * ‖ι u‖ ^ 2 - K * ∑ i, ‖(inner ℂ (ξ i) (ι u) : ℂ)‖ ^ 2 ≤ (a u u).re) :
    Function.Injective (coords ι a E ξ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h1 : ∀ i, (inner ℂ (ξ i) (ι u) : ℂ) = 0 := fun i => congrFun hu i
  have h2 := hK u
  have h3 := q_eq_zero_of_mem u.2
  simp only [h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, sub_zero] at h2
  rw [q] at h3
  have h4 : γ * ‖ι (u : V)‖ ^ 2 ≤ 0 := by linarith
  have h5 : ‖ι (u : V)‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h4 hγ) (sq_nonneg _)
  have h6 : ι (u : V) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  exact Subtype.ext (hinj (h6.trans (map_zero ι).symm))

/-- If the ground space is not zero, it has a basis `u_0, …, u_p`, `p + 1 ≤ r`, with orthonormal
`ι u_i`: a vector `g` of the ground space with `⟨ι u_i, ι g⟩ = 0` for all `i` is mapped to `0`. -/
theorem exists_orthonormal {r : ℕ} {L : groundSpace ι a E →ₗ[ℂ] (Fin r → ℂ)}
    (hL : Function.Injective L) (hinj : Function.Injective ι)
    (hne : ∃ g ∈ groundSpace ι a E, ‖ι g‖ = 1) :
    ∃ p : ℕ, p + 1 ≤ r ∧ ∃ u : Fin (p + 1) → V, (∀ i, u i ∈ groundSpace ι a E) ∧
      Orthonormal ℂ (fun i => ι (u i)) ∧
      ∀ g ∈ groundSpace ι a E, (∀ i, (inner ℂ (ι (u i)) (ι g) : ℂ) = 0) → ι g = 0 := by
  have hfin : FiniteDimensional ℂ (groundSpace ι a E) := FiniteDimensional.of_injective L hL
  have hdim : Module.finrank ℂ (groundSpace ι a E) ≤ r := by
    simpa using LinearMap.finrank_le_finrank_of_injective hL
  let W : Submodule ℂ H := (groundSpace ι a E).map (ι : V →ₗ[ℂ] H)
  have hWdim : Module.finrank ℂ W = Module.finrank ℂ (groundSpace ι a E) :=
    (Submodule.equivMapOfInjective (ι : V →ₗ[ℂ] H) hinj _).finrank_eq.symm
  have hWpos : 0 < Module.finrank ℂ W := by
    obtain ⟨g, hgG, hg1⟩ := hne
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨ι g, Submodule.mem_map_of_mem hgG⟩, fun h0 => ?_⟩
    have h1 : ι g = 0 := congrArg Subtype.val h0
    rw [h1, norm_zero] at hg1
    exact zero_ne_one hg1
  obtain ⟨p, hp⟩ : ∃ p, Module.finrank ℂ W = p + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hWpos).symm⟩
  let B : OrthonormalBasis (Fin (p + 1)) ℂ W := (stdOrthonormalBasis ℂ W).reindex (finCongr hp)
  have hB : ∀ i, ∃ u ∈ groundSpace ι a E, ι u = (B i : H) := fun i => (B i).2
  choose u huG hu using hB
  refine ⟨p, by omega, u, huG, ?_, fun g hg hgo => ?_⟩
  · rw [show (fun i => ι (u i)) = fun i => (B i : H) from funext hu]
    exact B.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  · have hw : (⟨ι g, Submodule.mem_map_of_mem hg⟩ : W) = 0 := by
      refine InnerProductSpace.ext_inner_left_basis B.toBasis fun i => ?_
      rw [inner_zero_right, OrthonormalBasis.coe_toBasis]
      have h1 := hgo i
      rwa [hu i] at h1
    exact congrArg Subtype.val hw

/-! ## Projection to an orthonormal family -/

section Projection

variable {p : ℕ} {u : Fin p → V}

/-- `P w = ∑_i ⟨ι u_i, ι w⟩ u_i`. -/
noncomputable def proj (ι : V →L[ℂ] H) (u : Fin p → V) (w : V) : V :=
  ∑ i, (inner ℂ (ι (u i)) (ι w) : ℂ) • u i

theorem map_proj (w : V) : ι (proj ι u w) = ∑ i, (inner ℂ (ι (u i)) (ι w) : ℂ) • ι (u i) := by
  simp only [proj, map_sum, map_smul]

/-- `ι (w - P w)` is orthogonal to all `ι u_i`. -/
theorem inner_sub_proj (ho : Orthonormal ℂ fun i => ι (u i)) (w : V) (i : Fin p) :
    (inner ℂ (ι (u i)) (ι (w - proj ι u w)) : ℂ) = 0 := by
  rw [map_sub, map_proj, inner_sub_right, ho.inner_right_fintype, sub_self]

/-- `‖ι (w - P w)‖² = ‖ι w‖² - ∑_i |⟨ι u_i, ι w⟩|²`. -/
theorem norm_sub_proj_sq (ho : Orthonormal ℂ fun i => ι (u i)) (w : V) :
    ‖ι (w - proj ι u w)‖ ^ 2
      = ‖ι w‖ ^ 2 - ∑ i, ‖(inner ℂ (ι (u i)) (ι w) : ℂ)‖ ^ 2 := by
  have h0 : (inner ℂ (ι (proj ι u w)) (ι (w - proj ι u w)) : ℂ) = 0 := by
    rw [map_proj, sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, inner_sub_proj ho, mul_zero]
  have h1 : ‖ι w‖ ^ 2 = ‖ι (proj ι u w)‖ ^ 2 + ‖ι (w - proj ι u w)‖ ^ 2 := by
    have h2 := norm_add_sq (𝕜 := ℂ) (ι (proj ι u w)) (ι (w - proj ι u w))
    rwa [← map_add, add_sub_cancel, h0, map_zero, mul_zero, add_zero] at h2
  have h2 : ‖ι (proj ι u w)‖ ^ 2 = ∑ i, ‖(inner ℂ (ι (u i)) (ι w) : ℂ)‖ ^ 2 := by
    have h3 := ho.inner_sum (fun i => (inner ℂ (ι (u i)) (ι w) : ℂ))
      (fun i => (inner ℂ (ι (u i)) (ι w) : ℂ)) Finset.univ
    rw [← map_proj, inner_self_eq_norm_sq_to_K] at h3
    simp only [Complex.conj_mul'] at h3
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    exact h3
  linarith

/-- `q(w - P w) = q(w)` if the `u_i` are in the ground space. -/
theorem q_sub_proj (h : ∀ u v, a u v = conj (a v u)) (hu : ∀ i, u i ∈ groundSpace ι a E) (w : V) :
    q ι a E (w - proj ι u w) = q ι a E w := by
  have hP : proj ι u w ∈ groundSpace ι a E :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
  have h1 := q_add (ι := ι) (E := E) h (proj ι u w) (w - proj ι u w)
  rw [add_sub_cancel, q_eq_zero_of_mem hP, mem_groundSpace.1 hP, sub_self, Complex.zero_re,
    mul_zero, add_zero, zero_add] at h1
  exact h1.symm

end Projection

end F1

open F1 in
/-- **F1, ground space.**  Let `ι : V → H` be an injective continuous linear map of Hilbert spaces,
`a` a continuous Hermitian form on `V` with a Gårding inequality, `E` the infimum of `a(u, u)` over
`‖ι u‖ = 1`, and `a(u, u) ≥ (E + γ) ‖ι u‖² - K ∑_{i<r} |⟨ξ_i, ι u⟩|²` with `γ > 0`.  Then there are
`u_0, …, u_p` in `V`, `1 ≤ p + 1 ≤ r`, with `ι u_i` orthonormal and `a(u_i, ·) = E ⟨ι u_i, ι ·⟩`,
and `g > 0` with `a(f, f) ≥ E ‖ι f‖² + g (‖ι f‖² - ∑_i |⟨ι u_i, ι f⟩|²)` for all `f ∈ V`. -/
theorem F1_GroundSpace_holds : F1_GroundSpace := by
  intro V H _ _ _ _ _ _ ι a E γ K r ξ hinj h hg hγ hE hinf hK
  have hq : ∀ u, 0 ≤ q ι a E u := fun u => sub_nonneg.2 (hE u)
  -- a minimising sequence gives a nonzero element of the ground space
  have hne : ∃ g ∈ groundSpace ι a E, ‖ι g‖ = 1 := by
    choose f hf1 hf2 using fun n : ℕ => hinf (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨g, φ, -, hg1, hg2⟩ := exists_tendsto_of_q_tendsto_zero h hq hg hγ hK f hf1 (by
      refine squeeze_zero (fun n => hq _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [q, hf1]
      linarith [hf2 n])
    exact ⟨g, (mem_groundSpace_iff_q h hq).2 hg2, hg1⟩
  obtain ⟨p, hp, u, huG, ho, hmax⟩ := exists_orthonormal (injective_coords hinj hγ hK) hinj hne
  refine ⟨p, hp, u, ho, fun i v => huG i v, ?_⟩
  -- without a gap there are `f_n` with `q(f_n) < d_n / (n + 1)`, `d_n = ‖ι (f_n - P f_n)‖²`
  by_contra hcon
  push Not at hcon
  choose f hf using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let d : ℕ → ℝ := fun n => ‖ι (f n - proj ι u (f n))‖
  have hqd : ∀ n, q ι a E (f n) < 1 / ((n : ℝ) + 1) * d n ^ 2 := by
    intro n
    have h1 := hf n
    rw [← norm_sub_proj_sq ho] at h1
    exact sub_lt_iff_lt_add'.2 h1
  have hd : ∀ n, 0 < d n := by
    intro n
    refine (norm_nonneg _).lt_of_ne' fun h0 : d n = 0 => ?_
    have h1 := (hq (f n)).trans_lt (hqd n)
    rw [h0, zero_pow two_ne_zero, mul_zero] at h1
    exact lt_irrefl _ h1
  -- normalise `f_n - P f_n` and pass to a limit
  let k : ℕ → V := fun n => (((d n)⁻¹ : ℝ) : ℂ) • (f n - proj ι u (f n))
  have hk : ∀ n, ‖(((d n)⁻¹ : ℝ) : ℂ)‖ = (d n)⁻¹ := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hd n).le)]
  have hk1 : ∀ n, ‖ι (k n)‖ = 1 := by
    intro n
    rw [map_smul, norm_smul, hk]
    exact inv_mul_cancel₀ (hd n).ne'
  have hk2 : Tendsto (fun n => q ι a E (k n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => hq _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [q_smul, q_sub_proj h huG, hk, inv_pow, inv_mul_le_iff₀ (pow_pos (hd n) 2), mul_comm]
    exact (hqd n).le
  obtain ⟨g, φ, hlim, hg1, hg2⟩ := exists_tendsto_of_q_tendsto_zero h hq hg hγ hK k hk1 hk2
  -- the limit is in the ground space and orthogonal to it
  have hgo : ∀ i, (inner ℂ (ι (u i)) (ι g) : ℂ) = 0 := by
    intro i
    have h1 : Tendsto (fun n => (inner ℂ (ι (u i)) (ι (k (φ n))) : ℂ)) atTop
        (𝓝 (inner ℂ (ι (u i)) (ι g))) :=
      tendsto_const_nhds.inner ((ι.continuous.tendsto g).comp hlim)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    rw [map_smul, inner_smul_right, inner_sub_proj ho, mul_zero]
  rw [hmax g ((mem_groundSpace_iff_q h hq).2 hg2) hgo, norm_zero] at hg1
  exact zero_ne_one hg1

end D69N
