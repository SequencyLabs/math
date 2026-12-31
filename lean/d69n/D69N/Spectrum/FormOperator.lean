/-
D69N formalization, bridge B0: the self-adjoint operator of a closed semibounded form.
Pure functional analysis; no project import.
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Resolvent

/-!
# The self-adjoint operator of a closed form bounded from below

Let `ι : V → H` be a bounded injective map with dense range between complex Hilbert spaces and let
`a` be a bounded Hermitian form on `V` with Gårding's inequality
`c ‖u‖² ≤ a(u, u) + C ‖ι u‖²`, `c > 0`.  In textbook language, `a` is a closed, densely defined
Hermitian form on `H`, bounded from below, whose form domain is `V`.  This file proves the first
representation theorem for it, and identifies the bottom of the spectrum with the infimum of the
form on the unit sphere of `H`:

* `D69N.IsClosedForm.exists_formOperator`: there is an operator `T` with `f ∈ D(T)`, `T f = g` iff
  `f = ι u` with `a(u, v) = ⟪g, ι v⟫` for all `v`;
* `D69N.IsFormOperator.unique`: there is only one;
* `D69N.IsClosedForm.isSelfAdjoint`: it is self-adjoint;
* `D69N.IsClosedForm.isLeast_spectrum`: the infimum of `a(u, u)` over `‖ι u‖ = 1` is the least real
  number outside the resolvent set of `T`.

Neither the spectral theorem nor the compactness of anything is used.  Inner products are
conjugate-linear in the first argument, and so is `a`.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- `(ι, a)` is a closed, densely defined, Hermitian form on `H`, bounded from below. -/
structure IsClosedForm (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) : Prop where
  injective : Function.Injective ι
  denseRange : DenseRange ι
  hermitian : ∀ u v, a u v = starRingEnd ℂ (a v u)
  garding : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2

/-- `T` is the operator of the form: `f ∈ D(T)` and `T f = g` iff `f = ι u` with
`a(u, v) = ⟪g, ι v⟫` for all `v`. -/
def IsFormOperator (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) (T : H →ₗ.[ℂ] H) : Prop :=
  ∀ f g : H, (∃ hf : f ∈ T.domain, T ⟨f, hf⟩ = g) ↔
    ∃ u : V, ι u = f ∧ ∀ v : V, a u v = inner ℂ g (ι v)

section General

omit [CompleteSpace H] in
/-- The resolvent set in terms of the map `x ↦ z x - T x` on the domain of `T`. -/
theorem mem_resolventSet_iff_bijective_sub (T : H →ₗ.[ℂ] H) (z : ℂ) :
    z ∈ T.resolventSet ↔ Function.Bijective (fun x : T.domain ↦ z • (x : H) - T x) := by
  have : (fun x : T.domain ↦ z • (x : H) - T x) = (z • LinearMap.id (R := ℂ) (M := H) +ᵥ -T) := by
    funext x
    exact sub_eq_add_neg _ _
  rw [this]
  exact Iff.rfl

/-- A self-adjoint operator has no proper self-adjoint extension. -/
theorem eq_of_le_of_isSelfAdjoint {S T : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) (hST : S ≤ T) : S = T := by
  refine le_antisymm hST ?_
  have hfa : S.IsFormalAdjoint T := by
    intro x y
    have hx : S x = T ⟨x, hST.1 x.2⟩ := hST.2 rfl
    have hadj := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hT] at hadj
    rw [hx]
    exact hadj ⟨x, hST.1 x.2⟩ y
  have h := hfa.le_adjoint hS.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hS] at h

end General

variable {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ} {T : H →ₗ.[ℂ] H}

/-- Lax–Milgram for a shifted form: if `c ‖u‖² ≤ a(u, u) + s ‖ι u‖²` with `c > 0`, then for every
`g ∈ H` there is a `u` with `a(u, v) + s ⟪ι u, ι v⟫ = ⟪g, ι v⟫` for all `v`. -/
theorem exists_forall_form_add_eq_inner (ι : V →L[ℂ] H) (a : V →L⋆[ℂ] V →L[ℂ] ℂ) {c s : ℝ}
    (hc : 0 < c) (h : ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + s * ‖ι u‖ ^ 2) (g : H) :
    ∃ u : V, ∀ v : V, a u v + (s : ℂ) * inner ℂ (ι u) (ι v) = inner ℂ g (ι v) := by
  set B : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin a +
    (s : ℂ) • (ContinuousLinearMap.adjoint ι ∘L ι) with hB
  have hBv : ∀ u v, inner ℂ (B u) v = a u v + (s : ℂ) * inner ℂ (ι u) (ι v) := by
    intro u v
    rw [hB, add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, Complex.conj_ofReal,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
  have hunit : IsUnit B := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map B (c := ⟨c, hc.le⟩) hc fun u ↦ ?_
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hBv, inner_self_eq_norm_sq_to_K]
    simp only [Complex.add_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact (mul_comm _ _).trans_le (h u)
  obtain ⟨u, hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2
    (ContinuousLinearMap.adjoint ι g)
  exact ⟨u, fun v ↦ by rw [← hBv, hu, ContinuousLinearMap.adjoint_inner_left]⟩

omit [CompleteSpace H] [CompleteSpace V] in
/-- A vector of the domain of the form operator comes from the form domain. -/
theorem IsFormOperator.exists_rep (hT : IsFormOperator ι a T) (x : T.domain) :
    ∃ u : V, ι u = x ∧ ∀ v : V, a u v = inner ℂ (T x) (ι v) :=
  (hT x (T x)).1 ⟨x.2, rfl⟩

omit [CompleteSpace H] [CompleteSpace V] in
/-- If `a(u, v) = ⟪g, ι v⟫` for all `v`, then `ι u ∈ D(T)` and `T (ι u) = g`. -/
theorem IsFormOperator.exists_apply_eq (hT : IsFormOperator ι a T) {u : V} {g : H}
    (h : ∀ v : V, a u v = inner ℂ g (ι v)) : ∃ hf : ι u ∈ T.domain, T ⟨ι u, hf⟩ = g :=
  (hT (ι u) g).2 ⟨u, rfl, h⟩

omit [CompleteSpace H] [CompleteSpace V] in
/-- The form determines its operator. -/
theorem IsFormOperator.unique {T' : H →ₗ.[ℂ] H} (hT : IsFormOperator ι a T)
    (hT' : IsFormOperator ι a T') : T = T' := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun p ↦ ?_)
  have key : ∀ S : H →ₗ.[ℂ] H, p ∈ S.graph ↔ ∃ hf : p.1 ∈ S.domain, S ⟨p.1, hf⟩ = p.2 := by
    intro S
    simp only [LinearPMap.mem_graph_iff, Subtype.exists, exists_and_left, exists_eq_left]
  rw [key, key, hT, hT']

omit [CompleteSpace H] [CompleteSpace V] in
/-- The form operator is symmetric. -/
theorem IsFormOperator.isFormalAdjoint (hT : IsFormOperator ι a T)
    (ha : ∀ u v, a u v = starRingEnd ℂ (a v u)) : T.IsFormalAdjoint T := by
  intro x y
  obtain ⟨u, hu, hu'⟩ := hT.exists_rep x
  obtain ⟨w, hw, hw'⟩ := hT.exists_rep y
  rw [← hw, ← hu' w, ha, hw' u, hu, inner_conj_symm]

omit [CompleteSpace H] [CompleteSpace V] in
/-- **The operator of a form exists.**  For a closed, densely defined Hermitian form there is a
linear operator `T` with `f ∈ D(T)`, `T f = g` iff `f = ι u` and `a(u, v) = ⟪g, ι v⟫` for
all `v`. -/
theorem IsClosedForm.exists_formOperator {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (h : IsClosedForm ι a) : ∃ T : H →ₗ.[ℂ] H, IsFormOperator ι a T := by
  let G : Submodule ℂ (H × H) :=
    { carrier := {p | ∃ u : V, ι u = p.1 ∧ ∀ v : V, a u v = inner ℂ p.2 (ι v)}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro p q ⟨u, hu, hu'⟩ ⟨w, hw, hw'⟩
        exact ⟨u + w, by simp [hu, hw], fun v ↦ by simp [hu', hw', inner_add_left]⟩
      smul_mem' := by
        rintro z p ⟨u, hu, hu'⟩
        exact ⟨z • u, by simp [hu], fun v ↦ by simp [hu', inner_smul_left]⟩ }
  have hG : ∀ p ∈ G, p.1 = 0 → p.2 = 0 := by
    rintro p ⟨u, hu, hu'⟩ hp
    have hu0 : u = 0 := h.injective (by rw [hu, hp, map_zero])
    refine h.denseRange.eq_zero_of_inner_left ℂ fun v ↦ ?_
    rw [← hu' v, hu0]
    simp
  refine ⟨G.toLinearPMap, fun f g ↦ ?_⟩
  have h1 : (f, g) ∈ G.toLinearPMap.graph ↔ (f, g) ∈ G := by
    rw [Submodule.toLinearPMap_graph_eq G hG]
  rw [LinearPMap.mem_graph_iff] at h1
  simp only [Subtype.exists, exists_and_left, exists_eq_left] at h1
  exact h1

/-- **The operator of a closed semibounded form is self-adjoint.** -/
theorem IsClosedForm.isSelfAdjoint {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (h : IsClosedForm ι a) {T : H →ₗ.[ℂ] H} (hT : IsFormOperator ι a T) : IsSelfAdjoint T := by
  obtain ⟨c, hc, s, hs⟩ := h.garding
  -- `T + s` is onto
  have honto : ∀ g : H, ∃ x : T.domain, T x + (s : ℂ) • (x : H) = g := by
    intro g
    obtain ⟨u, hu⟩ := exists_forall_form_add_eq_inner ι a hc hs g
    obtain ⟨hf, hTf⟩ := hT.exists_apply_eq (u := u) (g := g - (s : ℂ) • ι u) fun v ↦ by
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, ← hu v, add_sub_cancel_right]
    exact ⟨⟨ι u, hf⟩, by rw [hTf]; exact sub_add_cancel _ _⟩
  have hsymm := hT.isFormalAdjoint h.hermitian
  -- the shifted operator is symmetric too, because the shift is real
  have hsymm' : ∀ x y : T.domain, inner ℂ (T x + (s : ℂ) • (x : H)) (y : H) =
      inner ℂ (x : H) (T y + (s : ℂ) • (y : H)) := by
    intro x y
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hsymm x y]
  -- the domain is dense
  have hdense : Dense (T.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro g hg
    obtain ⟨u, hu⟩ := exists_forall_form_add_eq_inner ι a hc hs g
    obtain ⟨hf, -⟩ := hT.exists_apply_eq (u := u) (g := g - (s : ℂ) • ι u) fun v ↦ by
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, ← hu v, add_sub_cancel_right]
    have h0 : a u u + (s : ℂ) * inner ℂ (ι u) (ι u) = 0 :=
      (hu u).trans (Submodule.inner_left_of_mem_orthogonal hf hg)
    have h1 := congrArg Complex.re h0
    rw [inner_self_eq_norm_sq_to_K] at h1
    simp only [Complex.add_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h1
    have h2 : ‖u‖ ^ 2 ≤ 0 := by
      have := hs u
      rw [h1] at this
      exact nonpos_of_mul_nonpos_right this hc
    have hu0 : u = 0 := by
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _))
    refine h.denseRange.eq_zero_of_inner_left ℂ fun v ↦ ?_
    rw [← hu v, hu0]
    simp
  rw [LinearPMap.isSelfAdjoint_def]
  refine (LinearPMap.eq_of_le_of_domain_eq (hsymm.le_adjoint hdense) ?_).symm
  refine le_antisymm (hsymm.le_adjoint hdense).1 fun y hy ↦ ?_
  have hadj := LinearPMap.adjoint_isFormalAdjoint hdense
  obtain ⟨x, hx⟩ := honto (T.adjoint ⟨y, hy⟩ + (s : ℂ) • y)
  have hyx : y - x = 0 := by
    obtain ⟨z, hz⟩ := honto (y - x)
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    nth_rewrite 2 [← hz]
    rw [inner_sub_left, ← hsymm' x z, hx, inner_add_left, inner_add_right, hadj ⟨y, hy⟩ z,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, sub_self]
  rw [sub_eq_zero.mp hyx]
  exact x.2

omit [CompleteSpace H] [CompleteSpace V] in
/-- Lower bound of the form by its infimum on the unit sphere of `H`. -/
theorem mul_norm_sq_le_form (hinj : Function.Injective ι) {m : ℝ}
    (hm : m ∈ lowerBounds {e : ℝ | ∃ u : V, ‖ι u‖ = 1 ∧ (a u u).re = e}) (u : V) :
    m * ‖ι u‖ ^ 2 ≤ (a u u).re := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖ι u‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hu (hinj (by rw [h0, map_zero]))
  have h1 : ‖ι (((‖ι u‖⁻¹ : ℝ) : ℂ) • u)‖ = 1 := by
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 := hm ⟨_, h1, rfl⟩
  have h3 : (a (((‖ι u‖⁻¹ : ℝ) : ℂ) • u) (((‖ι u‖⁻¹ : ℝ) : ℂ) • u)).re =
      (a u u).re / ‖ι u‖ ^ 2 := by
    rw [map_smul, map_smulₛₗ, smul_apply, smul_eq_mul, smul_eq_mul, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    field_simp
  rw [h3] at h2
  exact (le_div_iff₀ (by positivity)).mp h2

omit [CompleteSpace V] in
/-- If a real number `m` with `m ‖ι u‖² ≤ a(u, u)` for all `u` is in the resolvent set of the form
operator, then the form has a gap above `m`: `‖ι v‖² ≤ K (a(v, v) - m ‖ι v‖²)` for some `K > 0`. -/
theorem IsFormOperator.exists_gap (hT : IsFormOperator ι a T)
    (ha : ∀ u v, a u v = starRingEnd ℂ (a v u)) {m : ℝ} (hm : (m : ℂ) ∈ T.resolventSet)
    (hlow : ∀ u, m * ‖ι u‖ ^ 2 ≤ (a u u).re) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, ‖ι v‖ ^ 2 ≤ K * ((a v v).re - m * ‖ι v‖ ^ 2) := by
  have hR := LinearPMap.smul_resolventLM_apply_sub_apply hm
  have hRs : (T.resolventLM m).IsSymmetric := by
    intro y z
    have h1 := hT.isFormalAdjoint ha ⟨_, LinearPMap.resolventLM_apply_mem_domain hm y⟩
      ⟨_, LinearPMap.resolventLM_apply_mem_domain hm z⟩
    have h2 : ∀ w : H, w = (m : ℂ) • T.resolventLM m w -
        T ⟨_, LinearPMap.resolventLM_apply_mem_domain hm w⟩ := fun w ↦ (hR w).symm
    conv_lhs => rw [h2 z]
    conv_rhs => rw [h2 y]
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h1]
  -- the resolvent is bounded, by the Hellinger–Toeplitz theorem
  let R : H →L[ℂ] H := ⟨T.resolventLM m, hRs.continuous⟩
  refine ⟨‖R‖ + 1, by positivity, fun v ↦ ?_⟩
  set K : ℝ := ‖R‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  -- `u` solves `a(u, w) - m ⟪ι u, ι w⟫ = -⟪ι v, ι w⟫`
  obtain ⟨u, hu, hu'⟩ := hT.exists_rep ⟨_, LinearPMap.resolventLM_apply_mem_domain hm (ι v)⟩
  have hu2 : ι u = R (ι v) := hu
  have hform : ∀ w, a u w = (m : ℂ) * inner ℂ (ι u) (ι w) - inner ℂ (ι v) (ι w) := by
    intro w
    have h3 := hR (ι v)
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add] at h3
    rw [hu' w, ← h3, inner_sub_left, inner_smul_left, Complex.conj_ofReal, hu]
  have hself : ∀ x : H, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) x
  have huv : (a u v).re = m * (inner ℂ (ι u) (ι v)).re - ‖ι v‖ ^ 2 := by
    rw [hform, Complex.sub_re, Complex.re_ofReal_mul, hself]
  have huu : (a u u).re = m * ‖ι u‖ ^ 2 - (inner ℂ (ι v) (ι u)).re := by
    rw [hform, Complex.sub_re, Complex.re_ofReal_mul, hself]
  have hvu : (a v u).re = (a u v).re := by rw [ha v u, Complex.conj_re]
  have hsw : (inner ℂ (ι u) (ι v)).re = (inner ℂ (ι v) (ι u)).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hbound : -(inner ℂ (ι v) (ι u)).re ≤ K * ‖ι v‖ ^ 2 := by
    calc -(inner ℂ (ι v) (ι u)).re ≤ ‖inner ℂ (ι v) (ι u)‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖ι v‖ * ‖R (ι v)‖ := by rw [← hu2]; exact norm_inner_le_norm _ _
      _ ≤ ‖ι v‖ * (‖R‖ * ‖ι v‖) := by gcongr; exact R.le_opNorm _
      _ ≤ K * ‖ι v‖ ^ 2 := by nlinarith [sq_nonneg ‖ι v‖]
  -- the form of `a - m` at `v + K⁻¹ u` is nonnegative
  have hpos := hlow (v + ((K⁻¹ : ℝ) : ℂ) • u)
  have hexp : (a (v + ((K⁻¹ : ℝ) : ℂ) • u) (v + ((K⁻¹ : ℝ) : ℂ) • u)).re =
      (a v v).re + K⁻¹ * (a v u).re + (K⁻¹ * (a u v).re + K⁻¹ * (K⁻¹ * (a u u).re)) := by
    simp only [map_add, add_apply, map_smulₛₗ, smul_apply, smul_eq_mul, Complex.conj_ofReal,
      Complex.add_re, Complex.re_ofReal_mul, RingHom.id_apply]
    ring
  have hnorm : ‖ι (v + ((K⁻¹ : ℝ) : ℂ) • u)‖ ^ 2 =
      ‖ι v‖ ^ 2 + 2 * (K⁻¹ * (inner ℂ (ι v) (ι u)).re) + (K⁻¹ * ‖ι u‖) ^ 2 := by
    rw [map_add, map_smul, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hK0.le)]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [hexp, hnorm, hvu, huv, huu, hsw] at hpos
  have h4 : K⁻¹ * (K⁻¹ * -(inner ℂ (ι v) (ι u)).re) ≤ K⁻¹ * ‖ι v‖ ^ 2 := by
    gcongr
    rw [inv_mul_le_iff₀ hK0]
    exact hbound
  rw [← inv_mul_le_iff₀ hK0]
  linarith

/-- The operator is bounded from below by the infimum of the form, and the infimum is the least
real number outside the resolvent set. -/
theorem IsClosedForm.isLeast_spectrum {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (h : IsClosedForm ι a) {T : H →ₗ.[ℂ] H} (hT : IsFormOperator ι a T) {m : ℝ}
    (hm : IsGLB {e : ℝ | ∃ u : V, ‖ι u‖ = 1 ∧ (a u u).re = e} m)
    (hne : {e : ℝ | ∃ u : V, ‖ι u‖ = 1 ∧ (a u u).re = e}.Nonempty) :
    IsLeast {t : ℝ | (t : ℂ) ∉ T.resolventSet} m := by
  -- `hne` is not needed: it follows from `hm`, as the empty set has no infimum in `ℝ`
  have _ := hne
  have hlow := mul_norm_sq_le_form h.injective hm.1
  constructor
  · -- `m` is not in the resolvent set
    intro hmem
    obtain ⟨K, hK, hgap⟩ := hT.exists_gap h.hermitian hmem hlow
    have hlb : m + K⁻¹ ≤ m := by
      refine hm.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      have := hgap v
      rw [hv, one_pow, mul_one, ← inv_le_iff_one_le_mul₀' hK] at this
      linarith
    linarith [inv_pos.mpr hK]
  · -- every real `t < m` is in the resolvent set
    intro t ht
    by_contra hlt
    rw [not_le] at hlt
    refine ht ?_
    obtain ⟨c, hc, s, hs⟩ := h.garding
    set d : ℝ := m - t with hd
    have hd0 : 0 < d := sub_pos.mpr hlt
    set q : ℝ := d + |m + s| with hq
    have hq0 : 0 < q := by positivity
    have hcoer : ∀ u, d / q * c * ‖u‖ ^ 2 ≤ (a u u).re + (-t) * ‖ι u‖ ^ 2 := by
      intro u
      have h1 := hs u
      have h2 := hlow u
      have hn := sq_nonneg ‖ι u‖
      have hr0 : 0 < d / q := by positivity
      have hrq : d / q * q = d := div_mul_cancel₀ _ hq0.ne'
      have hr1 : d / q ≤ 1 := (div_le_one hq0).mpr (le_add_of_nonneg_right (abs_nonneg _))
      have h3 : d / q * (m + s) ≤ d := by
        calc d / q * (m + s) ≤ d / q * q := by
              gcongr
              exact (le_abs_self _).trans (le_add_of_nonneg_left hd0.le)
          _ = d := hrq
      generalize d / q = r at *
      have h4 := mul_le_mul_of_nonneg_left h1 hr0.le
      have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hr1)
      have h6 := mul_le_mul_of_nonneg_right h3 hn
      rw [hd] at h6
      linarith
    rw [mem_resolventSet_iff_bijective_sub]
    constructor
    · intro x y hxy
      obtain ⟨u, hu, hu'⟩ := hT.exists_rep (x - y)
      have h1 : T (x - y) = (t : ℂ) • ι u := by
        rw [hu, LinearPMap.map_sub, Submodule.coe_sub, smul_sub]
        exact (sub_eq_sub_iff_sub_eq_sub.mp hxy).symm
      have h2 : (a u u).re = t * ‖ι u‖ ^ 2 := by
        rw [hu', h1, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
        exact congrArg (t * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (ι u))
      have h3 := hcoer u
      rw [h2, ← add_mul, add_neg_cancel, zero_mul] at h3
      have h4 := nonpos_of_mul_nonpos_right h3 (by positivity)
      have hu0 : u = 0 := by
        rw [← norm_eq_zero]
        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _))
      rw [hu0, map_zero] at hu
      exact sub_eq_zero.mp (Subtype.ext hu.symm)
    · intro g
      obtain ⟨u, hu⟩ := exists_forall_form_add_eq_inner ι a (by positivity) hcoer (-g)
      obtain ⟨hf, hTf⟩ := hT.exists_apply_eq (u := u) (g := (t : ℂ) • ι u - g) fun v ↦ by
        have := hu v
        rw [inner_neg_left] at this
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
        push_cast at this
        linear_combination this
      exact ⟨⟨ι u, hf⟩, by simp only [hTf]; exact sub_sub_cancel _ _⟩

end D69N
