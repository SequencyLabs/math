module

public import NextOrder.Defs
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The weighted balls

`c.InW k C u` says that `‖A_{i₁}⋯A_{i_l}u‖ ≤ C` in the weak sense for all products of `l ≤ k` of the
centred operators `A_i = c.op i`, that is `(x_j-q_j)/a` and `(hD_j-ξ_j)/b` with `h = ab`.

* `InW_zero_iff`, `InW_succ_iff`: the inductive description.  `InW (k+1) C u` holds if and only if
  `‖u‖ ≤ C` and all `A_iu` exist in `L²` and are in `InW k C`.
* `InW_integral`: integrals over the time stay in the ball; `isClosed_InW`.
* `Cen.Rel.ae_inl`, `Cen.InW.exists_ae_pow`: position operators act by multiplication.
* `op_symm`, `InW_toLp`: for a Schwartz function the products can be computed directly.
* `isClosed_relSub`: the graph of `A_i` is closed.
* `Cen.Rel.recenter_inl`, `Cen.Rel.recenter_inr`: change of the centre.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos testC testC_apply)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder

variable {d : ℕ}

namespace Op

/-! ## The map from Schwartz functions to `L²` -/

/-- The map `𝓢 → L²`. -/
def sL (d : ℕ) : 𝓢(Pos d, ℂ) →L[ℂ] L2 d := SchwartzMap.toLpCLM ℂ ℂ 2 volume

theorem sL_apply (φ : 𝓢(Pos d, ℂ)) : sL d φ = φ.toLp 2 := rfl

theorem dense_sL : DenseRange (sL d) := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

theorem toLp_add (f g : 𝓢(Pos d, ℂ)) :
    (f + g).toLp 2 volume = f.toLp 2 volume + g.toLp 2 volume := by
  simp only [← sL_apply, map_add]

theorem toLp_sub (f g : 𝓢(Pos d, ℂ)) :
    (f - g).toLp 2 volume = f.toLp 2 volume - g.toLp 2 volume := by
  simp only [← sL_apply, map_sub]

theorem toLp_neg (f : 𝓢(Pos d, ℂ)) : (-f).toLp 2 volume = -f.toLp 2 volume := by
  simp only [← sL_apply, map_neg]

theorem toLp_smul (z : ℂ) (f : 𝓢(Pos d, ℂ)) : (z • f).toLp 2 volume = z • f.toLp 2 volume := by
  simp only [← sL_apply, map_smul]

/-- The scalar product of two Schwartz functions. -/
theorem inner_toLp (f g : 𝓢(Pos d, ℂ)) :
    ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp two_ne_zero volume, g.coeFn_toLp two_ne_zero volume] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

theorem norm_le_of_forall_inner {u : L2 d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ : 𝓢(Pos d, ℂ), ‖⟪φ.toLp 2, u⟫_ℂ‖ ≤ C * ‖φ.toLp 2 (volume : Measure (Pos d))‖) :
    ‖u‖ ≤ C := by
  have h1 : ‖⟪u, u⟫_ℂ‖ ≤ C * ‖u‖ := dense_sL.induction_on (p := fun f => ‖⟪f, u⟫_ℂ‖ ≤ C * ‖f‖) u
    (isClosed_le (by fun_prop) (by fun_prop)) h
  rw [inner_self_eq_norm_sq_to_K] at h1
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using hC
  · have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h2 : ‖u‖ * ‖u‖ ≤ C * ‖u‖ := by simpa [sq] using h1
    exact le_of_mul_le_mul_right h2 hu'

/-- Two vectors with the same scalar products with Schwartz functions are equal. -/
theorem eq_of_forall_inner {u v : L2 d}
    (h : ∀ φ : 𝓢(Pos d, ℂ), ⟪φ.toLp 2, u⟫_ℂ = ⟪φ.toLp 2, v⟫_ℂ) : u = v := by
  have h1 : ‖u - v‖ ≤ 0 := norm_le_of_forall_inner le_rfl fun φ => by
    rw [inner_sub_right, h, sub_self, norm_zero, zero_mul]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-! ## The relation `v = A_i u` -/

theorem temp_pos (c : Cen d) (j : Fin d) :
    (fun x : Pos d => (((x j - c.q j) / c.a : ℝ) : ℂ)).HasTemperateGrowth := by
  refine Complex.hasTemperateGrowth_ofReal.comp (f := fun x : Pos d => (x j - c.q j) / c.a) ?_
  simp_rw [div_eq_mul_inv]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth.sub (.const _))).mul (.const _)

theorem op_inl_apply (c : Cen d) (j : Fin d) (φ : 𝓢(Pos d, ℂ)) (x : Pos d) :
    c.op (.inl j) φ x = (((x j - c.q j) / c.a : ℝ) : ℂ) * φ x := by
  rw [Cen.op, SchwartzMap.smulLeftCLM_apply_apply (temp_pos c j), smul_eq_mul]

theorem op_inr_eq (c : Cen d) (j : Fin d) (φ : 𝓢(Pos d, ℂ)) :
    c.op (.inr j) φ = (-(I * c.a)) • ∂_{eb j} φ - ((c.ξ j / c.b : ℝ) : ℂ) • φ := rfl

theorem op_inr_apply (c : Cen d) (j : Fin d) (φ : 𝓢(Pos d, ℂ)) (x : Pos d) :
    c.op (.inr j) φ x = -(I * c.a) * fderiv ℝ φ x (eb j) - ((c.ξ j / c.b : ℝ) : ℂ) * φ x := by
  rw [op_inr_eq, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl

/-- A bounded functional on the image of `A_i` gives an element of `L²`. -/
theorem exists_rel {c : Cen d} {i : Fin d ⊕ Fin d} {u : L2 d} {C : ℝ}
    (h : ∀ φ : 𝓢(Pos d, ℂ),
      ‖⟪(c.op i φ).toLp 2, u⟫_ℂ‖ ≤ C * ‖φ.toLp 2 (volume : Measure (Pos d))‖) :
    ∃ v, c.Rel i u v := by
  let f : 𝓢(Pos d, ℂ) →ₗ[ℂ] ℂ := ((innerSL ℂ u).comp ((sL d).comp (c.op i))).toLinearMap
  have hf : ∀ φ, ‖f φ‖ ≤ C * ‖(sL d).toLinearMap φ‖ := fun φ => by
    have := h φ
    rw [← norm_inner_symm] at this
    exact this
  let F := f.extendOfNorm (sL d).toLinearMap
  refine ⟨(InnerProductSpace.toDual ℂ (L2 d)).symm F, fun φ => ?_⟩
  have h1 : F (sL d φ) = f φ := LinearMap.extendOfNorm_eq dense_sL ⟨C, hf⟩ φ
  rw [← inner_conj_symm (φ.toLp 2 volume), InnerProductSpace.toDual_symm_apply]
  change _ = conj (F (sL d φ))
  rw [h1]
  exact (inner_conj_symm _ _).symm

end Op

open Op

section Rel

variable {c : Cen d} {i : Fin d ⊕ Fin d} {u v u' v' : L2 d}

/-- `A_iu` is unique. -/
theorem Cen.Rel.unique (h : c.Rel i u v) (h' : c.Rel i u v') : v = v' :=
  eq_of_forall_inner fun φ => by rw [← h φ, ← h' φ]

theorem Cen.Rel.zero (c : Cen d) (i : Fin d ⊕ Fin d) : c.Rel i 0 0 := fun φ => by
  rw [inner_zero_right, inner_zero_right]

theorem Cen.Rel.add (h : c.Rel i u v) (h' : c.Rel i u' v') :
    c.Rel i (u + u') (v + v') := fun φ => by
  rw [inner_add_right, inner_add_right, h, h']

theorem Cen.Rel.smul (h : c.Rel i u v) (z : ℂ) : c.Rel i (z • u) (z • v) := fun φ => by
  rw [inner_smul_right, inner_smul_right, h]

theorem Cen.Rel.neg (h : c.Rel i u v) : c.Rel i (-u) (-v) := fun φ => by
  rw [inner_neg_right, inner_neg_right, h]

theorem Cen.Rel.sub (h : c.Rel i u v) (h' : c.Rel i u' v') :
    c.Rel i (u - u') (v - v') := fun φ => by
  rw [inner_sub_right, inner_sub_right, h, h']

/-- Change of the centre in position: `(x_j-q'_j)/a = (x_j-q_j)/a - (q'_j-q_j)/a`. -/
theorem Cen.Rel.recenter_inl {c c' : Cen d} (ha : c'.a = c.a) {j : Fin d} (h : c.Rel (.inl j) u v) :
    c'.Rel (.inl j) u (v - (((c'.q j - c.q j) / c.a : ℝ) : ℂ) • u) := fun φ => by
  have e : c'.op (.inl j) φ = c.op (.inl j) φ - (((c'.q j - c.q j) / c.a : ℝ) : ℂ) • φ := by
    ext x
    rw [op_inl_apply, sub_apply, op_inl_apply, smul_apply, ha, smul_eq_mul]
    push_cast
    ring
  rw [e, toLp_sub, toLp_smul, inner_sub_left, inner_smul_left, conj_ofReal, inner_sub_right,
    inner_smul_right, h]

/-- Change of the centre in momentum: `(hD_j-ξ'_j)/b = (hD_j-ξ_j)/b - (ξ'_j-ξ_j)/b`. -/
theorem Cen.Rel.recenter_inr {c c' : Cen d} (ha : c'.a = c.a) (hb : c'.b = c.b) {j : Fin d}
    (h : c.Rel (.inr j) u v) :
    c'.Rel (.inr j) u (v - (((c'.ξ j - c.ξ j) / c.b : ℝ) : ℂ) • u) := fun φ => by
  have e : c'.op (.inr j) φ = c.op (.inr j) φ - (((c'.ξ j - c.ξ j) / c.b : ℝ) : ℂ) • φ := by
    rw [op_inr_eq, op_inr_eq, ha, hb, sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  rw [e, toLp_sub, toLp_smul, inner_sub_left, inner_smul_left, conj_ofReal, inner_sub_right,
    inner_smul_right, h]

/-- The relation depends on `ξ` and `b` only through `ξ/b`. -/
theorem Cen.Rel.congr {c c' : Cen d} (hq : c'.q = c.q) (ha : c'.a = c.a)
    (hξ : ∀ j, c'.ξ j / c'.b = c.ξ j / c.b) (h : c.Rel i u v) : c'.Rel i u v := fun φ => by
  have e : c'.op i φ = c.op i φ := by
    rcases i with j | j
    · ext x; rw [op_inl_apply, op_inl_apply, hq, ha]
    · rw [op_inr_eq, op_inr_eq, ha, hξ]
  rw [e, h]

end Rel

namespace Op

/-- The graph of `A_i`, a subspace of `L² × L²`. -/
def relSub (c : Cen d) (i : Fin d ⊕ Fin d) : Submodule ℂ (L2 d × L2 d) where
  carrier := {p | c.Rel i p.1 p.2}
  zero_mem' := .zero c i
  add_mem' := fun h h' => h.add h'
  smul_mem' := fun z _ h => h.smul z

theorem mem_relSub {c : Cen d} {i : Fin d ⊕ Fin d} {p : L2 d × L2 d} :
    p ∈ relSub c i ↔ c.Rel i p.1 p.2 := Iff.rfl

/-- `A_i` is a closed operator. -/
theorem isClosed_relSub (c : Cen d) (i : Fin d ⊕ Fin d) :
    IsClosed (relSub c i : Set (L2 d × L2 d)) := by
  have e : (relSub c i : Set (L2 d × L2 d)) = ⋂ φ : 𝓢(Pos d, ℂ),
      {p | ⟪(c.op i φ).toLp 2 volume, p.1⟫_ℂ = ⟪φ.toLp 2 volume, p.2⟫_ℂ} := by
    ext p; simp only [mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun φ => isClosed_eq (by fun_prop) (by fun_prop)

/-! ## Products of the operators -/

theorem word_append (c : Cen d) (l l' : List (Fin d ⊕ Fin d)) (φ : 𝓢(Pos d, ℂ)) :
    c.word (l ++ l') φ = c.word l (c.word l' φ) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (c.op i) ih

/-- The operators `A_i` are symmetric on Schwartz functions. -/
theorem op_symm (c : Cen d) (i : Fin d ⊕ Fin d) (φ ψ : 𝓢(Pos d, ℂ)) :
    ⟪(c.op i φ).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, (c.op i ψ).toLp 2 volume⟫_ℂ := by
  rcases i with j | j
  · rw [inner_toLp, inner_toLp]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [op_inl_apply, map_mul, conj_ofReal]
    ring
  · have h1 := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) φ ψ
      ((ContinuousLinearMap.mul ℝ ℂ).comp (conjCLE : ℂ →L[ℝ] ℂ)) (eb j)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      ContinuousLinearMap.mul_apply'] at h1
    have h2 : ⟪(∂_{eb j} φ : 𝓢(Pos d, ℂ)).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
        -⟪φ.toLp 2 volume, (∂_{eb j} ψ : 𝓢(Pos d, ℂ)).toLp 2 volume⟫_ℂ := by
      rw [inner_toLp, inner_toLp, h1, neg_neg]
    rw [op_inr_eq, op_inr_eq, toLp_sub, toLp_sub, toLp_smul, toLp_smul, toLp_smul, toLp_smul,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, h2]
    simp

/-- For Schwartz functions the relation `v = A_iu` is what it should be. -/
theorem rel_toLp (c : Cen d) (i : Fin d ⊕ Fin d) (ψ : 𝓢(Pos d, ℂ)) :
    c.Rel i (ψ.toLp 2) ((c.op i ψ).toLp 2) := fun φ => op_symm c i φ ψ

theorem word_symm (c : Cen d) (l : List (Fin d ⊕ Fin d)) (φ ψ : 𝓢(Pos d, ℂ)) :
    ⟪(c.word l φ).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, (c.word l.reverse ψ).toLp 2 volume⟫_ℂ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, word_append]
    exact (op_symm c i _ ψ).trans (ih _)

/-- A Schwartz function is in the ball if all products applied to it have norm `≤ C`. -/
theorem InW_toLp {c : Cen d} {k : ℕ} {C : ℝ} {ψ : 𝓢(Pos d, ℂ)}
    (h : ∀ l : List (Fin d ⊕ Fin d), l.length ≤ k →
      ‖(c.word l ψ).toLp 2 (volume : Measure (Pos d))‖ ≤ C) : c.InW k C (ψ.toLp 2) := by
  intro l hl φ
  rw [word_symm, mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h _ (by simpa using hl)) (norm_nonneg _))

end Op

/-! ## The balls -/

section InW

variable {c : Cen d} {k k' : ℕ} {C C' : ℝ} {u v : L2 d}

theorem Cen.InW.mono (h : c.InW k C u) (hk : k' ≤ k) (hC : C ≤ C') : c.InW k' C' u :=
  fun l hl φ => (h l (hl.trans hk) φ).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem Cen.InW.norm_le (h : c.InW k C u) (hC : 0 ≤ C) : ‖u‖ ≤ C :=
  norm_le_of_forall_inner hC fun φ => h [] (Nat.zero_le _) φ

namespace Op

theorem InW_zero_of_norm_le (h : ‖u‖ ≤ C) : c.InW 0 C u := fun l hl φ => by
  obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem InW_zero_iff (hC : 0 ≤ C) : c.InW 0 C u ↔ ‖u‖ ≤ C :=
  ⟨fun h => h.norm_le hC, InW_zero_of_norm_le⟩

/-- **The inductive description of the balls.** -/
theorem InW_succ_iff : c.InW (k + 1) C u ↔ c.InW 0 C u ∧ ∀ i, ∃ v, c.Rel i u v ∧ c.InW k C v := by
  constructor
  · intro h
    refine ⟨fun l hl => h l (hl.trans (Nat.zero_le _)), fun i => ?_⟩
    obtain ⟨v, hv⟩ := exists_rel (c := c) (i := i) (u := u) (C := C) (h [i] (by simp))
    exact ⟨v, hv, fun l hl φ => by rw [← hv]; exact h (i :: l) (by simpa using hl) φ⟩
  · rintro ⟨h0, h1⟩ l hl φ
    cases l with
    | nil => exact h0 [] le_rfl φ
    | cons i l =>
      obtain ⟨v, hv, hk⟩ := h1 i
      have := hk l (by simpa using hl) φ
      rw [← hv] at this
      exact this

end Op

/-- The vector `A_iu` of the inductive description. -/
theorem Cen.InW.exists_rel (h : c.InW (k + 1) C u) (i : Fin d ⊕ Fin d) :
    ∃ v, c.Rel i u v ∧ c.InW k C v := (InW_succ_iff.1 h).2 i

theorem Cen.InW.rel (h : c.InW (k + 1) C u) {i : Fin d ⊕ Fin d} (hv : c.Rel i u v) :
    c.InW k C v := by
  obtain ⟨v', h1, h2⟩ := h.exists_rel i
  rwa [hv.unique h1]

theorem Cen.InW.add (hu : c.InW k C u) (hv : c.InW k C' v) : c.InW k (C + C') (u + v) :=
  fun l hl φ => by
    rw [inner_add_right, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hu l hl φ) (hv l hl φ))

theorem Cen.InW.smul (hu : c.InW k C u) (z : ℂ) : c.InW k (‖z‖ * C) (z • u) := fun l hl φ => by
  rw [inner_smul_right, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu l hl φ) (norm_nonneg _)

theorem Cen.InW.neg (hu : c.InW k C u) : c.InW k C (-u) := by
  simpa using hu.smul (-1)

theorem Cen.InW.sub (hu : c.InW k C u) (hv : c.InW k C' v) : c.InW k (C + C') (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem Cen.InW.of_forall_gt (h : ∀ ε > 0, c.InW k (C + ε) u) : c.InW k C u := fun l hl φ => by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set N := ‖φ.toLp 2 (volume : Measure (Pos d))‖
  have hN : 0 ≤ N := norm_nonneg _
  have h1 := h (δ / (N + 1)) (by positivity) l hl φ
  have h2 : δ / (N + 1) * N ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  calc _ ≤ (C + δ / (N + 1)) * N := h1
    _ = C * N + δ / (N + 1) * N := by ring
    _ ≤ _ := by gcongr

/-- The balls depend on `ξ` and `b` only through `ξ/b`. -/
theorem Cen.InW.congr {c c' : Cen d} (hq : c'.q = c.q) (ha : c'.a = c.a)
    (hξ : ∀ j, c'.ξ j / c'.b = c.ξ j / c.b) (h : c.InW k C u) : c'.InW k C u := by
  induction k generalizing u with
  | zero =>
    intro l hl φ
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact h [] le_rfl φ
  | succ k ih =>
    refine InW_succ_iff.2 ⟨fun l hl φ => ?_, fun i => ?_⟩
    · obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
      exact h [] (Nat.zero_le _) φ
    · obtain ⟨v, h1, h2⟩ := h.exists_rel i
      exact ⟨v, h1.congr hq ha hξ, ih h2⟩

namespace Op

theorem isClosed_InW (c : Cen d) (k : ℕ) (C : ℝ) : IsClosed {u : L2 d | c.InW k C u} := by
  have e : {u : L2 d | c.InW k C u} = ⋂ (l : List (Fin d ⊕ Fin d)) (_ : l.length ≤ k)
      (φ : 𝓢(Pos d, ℂ)), {u | ‖⟪(c.word l φ).toLp 2 volume, u⟫_ℂ‖ ≤
        C * ‖φ.toLp 2 (volume : Measure (Pos d))‖} := by
    ext u; simp only [mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun φ =>
    isClosed_le (by fun_prop) continuous_const

/-- Integrals over the time stay in the ball. -/
theorem InW_integral {f : ℝ → L2 d} (hf : Continuous f) {s : ℝ}
    (h : ∀ r ∈ uIcc 0 s, c.InW k C (f r)) : c.InW k (|s| * C) (∫ r in (0 : ℝ)..s, f r) := by
  intro l hl φ
  have h1 := ((innerSL ℂ ((c.word l φ).toLp 2 volume)).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 s)).symm
  simp only [innerSL_apply_apply] at h1
  rw [h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * ‖φ.toLp 2 (volume : Measure (Pos d))‖) fun r hr =>
      h r (uIoc_subset_uIcc hr) l hl φ).trans ?_
  rw [sub_zero]; apply le_of_eq; ring

end Op

end InW

/-! ## Position operators act by multiplication -/

/-- `v = ((x_j-q_j)/a)u` almost everywhere. -/
theorem Cen.Rel.ae_inl {c : Cen d} {j : Fin d} {u v : L2 d} (h : c.Rel (.inl j) u v) :
    ∀ᵐ x, v x = (((x j - c.q j) / c.a : ℝ) : ℂ) * u x := by
  have hw : Continuous fun x : Pos d => (((x j - c.q j) / c.a : ℝ) : ℂ) := by fun_prop
  have hu : LocallyIntegrable (u : Pos d → ℂ) volume :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hv : LocallyIntegrable (v : Pos d → ℂ) volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  have hwu : LocallyIntegrable (fun x => (((x j - c.q j) / c.a : ℝ) : ℂ) * u x) volume := by
    rw [← locallyIntegrableOn_univ] at hu ⊢
    exact hu.continuousOn_mul hw.continuousOn isOpen_univ.isLocallyClosed
  have key : ∀ᵐ x, v x - (((x j - c.q j) / c.a : ℝ) : ℂ) * u x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hv.sub hwu) fun g hg hc => ?_
    -- the test function `g`, as a Schwartz function
    have h1 := h (testC g hg hc)
    rw [L2.inner_def, L2.inner_def] at h1
    have i1 : Integrable (fun x => ⟪(testC g hg hc).toLp 2 volume x, v x⟫_ℂ) :=
      L2.integrable_inner _ _
    have i2 : Integrable (fun x => ⟪(c.op (.inl j) (testC g hg hc)).toLp 2 volume x, u x⟫_ℂ) :=
      L2.integrable_inner _ _
    have h2 := (integral_sub i1 i2).trans (sub_eq_zero.2 h1.symm)
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [(testC g hg hc).coeFn_toLp two_ne_zero volume,
      (c.op (.inl j) (testC g hg hc)).coeFn_toLp two_ne_zero volume] with x e1 e2
    rw [e1, e2, op_inl_apply]
    simp only [RCLike.inner_apply, testC_apply, map_mul, Complex.conj_ofReal, Complex.real_smul]
    ring
  filter_upwards [key] with x hx using sub_eq_zero.1 hx

/-- Powers of a position operator: `((x_j-q_j)/a)^l u` is in `L²`, and in a ball of lower order. -/
theorem Cen.InW.exists_ae_pow {c : Cen d} {k : ℕ} {C : ℝ} (j : Fin d) (l : ℕ) {u : L2 d}
    (h : c.InW (k + l) C u) : ∃ v, c.InW k C v ∧
      ∀ᵐ x, v x = ((((x j - c.q j) / c.a) ^ l : ℝ) : ℂ) * u x := by
  induction l generalizing u with
  | zero => exact ⟨u, h, .of_forall fun x => by simp⟩
  | succ l ih =>
    obtain ⟨v, h1, h2⟩ := Cen.InW.exists_rel (k := k + l) h (.inl j)
    obtain ⟨w, h3, h4⟩ := ih h2
    refine ⟨w, h3, ?_⟩
    filter_upwards [h4, h1.ae_inl] with x h5 h6
    rw [h5, h6, ← mul_assoc, pow_succ, ofReal_mul]

end NextOrder
