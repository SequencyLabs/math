import Results.Wall.Defs

/-! Package A55: the Hilbert space inequality behind Lemma 12.2. -/

set_option autoImplicit false

open scoped ComplexConjugate

noncomputable section

namespace Results.Wall.PolyApx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `‖(1 - Π)v‖ ≤ ‖𝖥v‖ + 2 ‖(1 - 𝖭)v‖` when `ran 𝖥` is orthogonal to `ran Π` and contains
`(1 - Π) ran 𝖭`. -/
theorem proj_bound (E N F : Submodule ℂ H) [E.HasOrthogonalProjection]
    [N.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (hF1 : F ≤ Eᗮ) (hF2 : ∀ w ∈ N, w - E.starProjection w ∈ F) (v : H) :
    ‖v - E.starProjection v‖ ≤ ‖F.starProjection v‖ + 2 * ‖v - N.starProjection v‖ := by
  set w := N.starProjection v with hw
  set z := w - E.starProjection w with hz
  have hzF : z ∈ F := hF2 w (Submodule.starProjection_apply_mem _ _)
  have contr : ∀ (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x : H),
      ‖x - K.starProjection x‖ ≤ ‖x‖ := by
    intro K _ x
    have h := Kᗮ.norm_starProjection_apply_le x
    rwa [K.starProjection_orthogonal_val] at h
  have h1 : v - E.starProjection v = z + ((v - w) - E.starProjection (v - w)) := by
    rw [hz, map_sub]; abel
  have h2 : F.starProjection z = F.starProjection w := by
    have h0 : F.starProjection (E.starProjection w) = 0 := by
      rw [F.starProjection_apply_eq_zero_iff]
      exact (Submodule.le_orthogonal_orthogonal E).trans (Submodule.orthogonal_le hF1)
        (Submodule.starProjection_apply_mem _ _)
    rw [hz, map_sub, h0, sub_zero]
  have h3 : ‖z‖ ≤ ‖F.starProjection v‖ + ‖v - w‖ := by
    have h4 : z = F.starProjection v - F.starProjection (v - w) := by
      rw [map_sub, sub_sub_cancel, ← h2, Submodule.starProjection_eq_self_iff.2 hzF]
    calc ‖z‖ ≤ ‖F.starProjection v‖ + ‖F.starProjection (v - w)‖ := by
          conv_lhs => rw [h4]
          exact norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl (F.norm_starProjection_apply_le _)
  calc ‖v - E.starProjection v‖
      ≤ ‖z‖ + ‖(v - w) - E.starProjection (v - w)‖ := by rw [h1]; exact norm_add_le _ _
    _ ≤ (‖F.starProjection v‖ + ‖v - w‖) + ‖v - w‖ := add_le_add h3 (contr E _)
    _ = _ := by ring

/-- The projection onto the span of an orthonormal family. -/
theorem starProjection_span {ι : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e)
    [(Submodule.span ℂ (Set.range e)).HasOrthogonalProjection] (v : H) :
    (Submodule.span ℂ (Set.range e)).starProjection v = ∑ i, (inner ℂ (e i) v : ℂ) • e i := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [inner_sub_left, he.inner_left_fintype, inner_conj_symm, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- The norm of an orthonormal combination. -/
theorem norm_sq_sum {ι : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e) (c : ι → ℂ) :
    ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    he.inner_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_mul]
  push_cast
  rfl

/-- The finite family `f` which carries `(1 - Π)𝖭`. -/
theorem fam_bound {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → H} {χ : κ → H}
    (he : Orthonormal ℂ e) (hχ : Orthonormal ℂ χ) :
    ∃ (r : ℕ) (f : Fin r → H), Orthonormal ℂ f ∧ r ≤ Fintype.card κ ∧
      (∀ j i, (inner ℂ (e i) (f j) : ℂ) = 0) ∧
      ∀ v : H, ‖v - ∑ i, (inner ℂ (e i) v : ℂ) • e i‖ ^ 2
        ≤ 2 * ∑ j, ‖(inner ℂ (f j) v : ℂ)‖ ^ 2
          + 8 * ‖v - ∑ k, (inner ℂ (χ k) v : ℂ) • χ k‖ ^ 2 := by
  set E := Submodule.span ℂ (Set.range e) with hE
  set N := Submodule.span ℂ (Set.range χ) with hN
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have : FiniteDimensional ℂ N := FiniteDimensional.span_of_finite ℂ (Set.finite_range χ)
  set g : κ → H := fun k => χ k - E.starProjection (χ k) with hg
  set F := Submodule.span ℂ (Set.range g) with hF
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  set b := stdOrthonormalBasis ℂ F with hb
  have hf : Orthonormal ℂ fun j => ((b j : F) : H) :=
    b.orthonormal.comp_linearIsometry F.subtypeₗᵢ
  have hsp : Submodule.span ℂ (Set.range fun j => ((b j : F) : H)) = F := by
    have h : (Set.range fun j => ((b j : F) : H)) = F.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [h, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_subtype_top]
  have hFE : F ≤ Eᗮ := by
    rw [hF, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.sub_starProjection_mem_orthogonal (χ k)
  refine ⟨_, fun j => ((b j : F) : H), hf, ?_, fun j i => ?_, fun v => ?_⟩
  · exact finrank_range_le_card (R := ℂ) g
  · exact (Submodule.mem_orthogonal E _).1 (hFE (b j).2) _
      (Submodule.subset_span (Set.mem_range_self i))
  · have hF2 : ∀ w ∈ N, w - E.starProjection w ∈ F := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact Submodule.subset_span (Set.mem_range_self k)
      | zero => simp
      | add x y _ _ hx hy =>
        have h := F.add_mem hx hy
        rw [map_add]
        convert h using 1
        abel
      | smul c x _ hx =>
        rw [map_smul, ← smul_sub]
        exact F.smul_mem _ hx
    have h := proj_bound E N F hFE hF2 v
    have e1 : E.starProjection v = ∑ i, (inner ℂ (e i) v : ℂ) • e i := starProjection_span he v
    have e2 : N.starProjection v = ∑ k, (inner ℂ (χ k) v : ℂ) • χ k := starProjection_span hχ v
    have e3 : ‖F.starProjection v‖ ^ 2 = ∑ j, ‖(inner ℂ ((b j : F) : H) v : ℂ)‖ ^ 2 := by
      have h4 : F.starProjection v
          = ∑ j, (inner ℂ ((b j : F) : H) v : ℂ) • ((b j : F) : H) := by
        rw [F.starProjection_apply, ← b.sum_repr' (F.orthogonalProjectionOnto v),
          AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rw [h4, norm_sq_sum hf]
    rw [e1, e2] at h
    rw [← e3]
    set a := ‖F.starProjection v‖ with ha
    set d := ‖v - ∑ k, (inner ℂ (χ k) v : ℂ) • χ k‖ with hd
    have h0 := norm_nonneg (v - ∑ i, (inner ℂ (e i) v : ℂ) • e i)
    nlinarith [sq_nonneg (a - 2 * d), mul_self_le_mul_self h0 h]

end Results.Wall.PolyApx
