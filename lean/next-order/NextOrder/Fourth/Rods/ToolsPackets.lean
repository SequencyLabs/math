module

public import NextOrder.Fourth.DefsRods

/-!
# Tools for packets, roots and frames

Finished proofs of the referee of `notes/plan4/PERIODIC.md`: two vectors concentrated at different
points, continuity of the root, one frame for the potentials `(1+τ)W`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace NextOrder.Fourth.Rods

section Pair

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace SchwartzMap ComplexConjugate

variable {d : ℕ}

/-- The distance of two centres in the coordinate `i`, in the units of the centre. -/
def cenDist (c c' : Cen d) : Fin d ⊕ Fin d → ℝ
  | .inl j => (c'.q j - c.q j) / c.a
  | .inr j => (c'.ξ j - c.ξ j) / c.b

theorem op_sub_op {c c' : Cen d} (ha : c'.a = c.a) (hb : c'.b = c.b) (i : Fin d ⊕ Fin d)
    (ψ : 𝓢(Pos d, ℂ)) : c.op i ψ - c'.op i ψ = ((cenDist c c' i : ℝ) : ℂ) • ψ := by
  ext x
  cases i with
  | inl j =>
    simp only [_root_.sub_apply, _root_.smul_apply, Op.op_inl_apply, cenDist, ha, smul_eq_mul]
    push_cast; ring
  | inr j =>
    simp only [_root_.sub_apply, _root_.smul_apply, Op.op_inr_apply, cenDist, ha, hb, smul_eq_mul]
    push_cast; ring

/-- **Two vectors concentrated at different points of phase space.**  Only the definition of the
classes is used. -/
theorem inner_InW_decay {c c' : Cen d} (ha : c'.a = c.a) (hb : c'.b = c.b) (i : Fin d ⊕ Fin d)
    (k : ℕ) : ∀ (C C' : ℝ) (ψ : 𝓢(Pos d, ℂ)) (u : L2 d), 0 ≤ C → 0 ≤ C' →
      c.InW k C (ψ.toLp 2) → c'.InW k C' u →
      |cenDist c c' i| ^ k * ‖⟪ψ.toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ ≤ 2 ^ k * (C * C') := by
  induction k with
  | zero =>
    intro C C' ψ u hC hC' h h'
    simp only [pow_zero, one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (h.norm_le hC) (h'.norm_le hC')
      (norm_nonneg _) hC)
  | succ k ih =>
    intro C C' ψ u hC hC' h h'
    obtain ⟨v, hv, hv'⟩ := h'.exists_rel i
    have h1 := ih C C' (c.op i ψ) u hC hC' (h.rel (Op.rel_toLp c i ψ))
      (h'.mono (Nat.le_succ k) le_rfl)
    have h2 := ih C C' ψ v hC hC' (h.mono (Nat.le_succ k) le_rfl) hv'
    have e : ((cenDist c c' i : ℝ) : ℂ) * ⟪ψ.toLp 2 (volume : Measure (Pos d)), u⟫_ℂ =
        ⟪(c.op i ψ).toLp 2 volume, u⟫_ℂ - ⟪ψ.toLp 2 volume, v⟫_ℂ := by
      rw [← hv ψ, ← inner_sub_left, ← Op.toLp_sub, op_sub_op ha hb, Op.toLp_smul,
        inner_smul_left, conj_ofReal]
    have e2 : |cenDist c c' i| * ‖⟪ψ.toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ ≤
        ‖⟪(c.op i ψ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ +
          ‖⟪ψ.toLp 2 (volume : Measure (Pos d)), v⟫_ℂ‖ := by
      have h3 := congrArg norm e
      rw [norm_mul, norm_real, Real.norm_eq_abs] at h3
      rw [h3]; exact norm_sub_le _ _
    calc _ = |cenDist c c' i| ^ k *
          (|cenDist c c' i| * ‖⟪ψ.toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖) := by ring
      _ ≤ |cenDist c c' i| ^ k * (‖⟪(c.op i ψ).toLp 2 (volume : Measure (Pos d)), u⟫_ℂ‖ +
          ‖⟪ψ.toLp 2 (volume : Measure (Pos d)), v⟫_ℂ‖) := by gcongr
      _ ≤ 2 ^ k * (C * C') + 2 ^ k * (C * C') := by rw [mul_add]; exact add_le_add h1 h2
      _ = _ := by ring

end Pair

section RootCont

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ContDiff Matrix

variable {d : ℕ} {W : Pos d → ℝ}

/-- **The root of `det(A+iB)` is jointly continuous in the initial point and the time.** -/
theorem continuous_root (hW : IsPotential W) {r : Phase d → ℝ → ℂ}
    (hr : ∀ z, IsRootAlong (fun t => linFlow W t z) (r z)) :
    Continuous fun q : Phase d × ℝ => r q.1 q.2 := by
  have hf := Dyn.isGlobalFlow hW
  have hv : ContDiff ℝ 2 (hamField W) := Dyn.contDiff_hamField (hW.smooth.of_le (by norm_cast))
  have hM : ∀ z t, HasDerivAt (fun t => linFlow W t z)
      ((fderiv ℝ (hamField W) (flow W t z)).comp (linFlow W t z)) t := fun z t =>
    Dyn.hasDerivAt_fderiv_flow hf hv t z
  have cM : Continuous fun q : Phase d × ℝ => linFlow W q.2 q.1 :=
    (Dyn.continuous_fderiv_flow hf (hv.of_le one_le_two)).comp continuous_swap
  have cF : Continuous fun q : Phase d × ℝ => flow W q.2 q.1 := hf.cont.comp continuous_swap
  have cM' : Continuous fun q : Phase d × ℝ =>
      (fderiv ℝ (hamField W) (flow W q.2 q.1)).comp (linFlow W q.2 q.1) :=
    ((hv.continuous_fderiv two_ne_zero).comp cF).clm_comp cM
  have h0 : ∀ z, linFlow W 0 z = 1 := fun z => by
    have : flow W 0 = id := funext hf.zero
    rw [linFlow, this, fderiv_id]; rfl
  have hs : ∀ z t, IsSympl (linFlow W t z) := fun z t => Dyn.isSympl_linFlow hW t z
  have e : ∀ z, r z = Ret.rootOf (fun t => cornerP (linFlow W t z)) fun t =>
      cornerP ((fderiv ℝ (hamField W) (flow W t z)).comp (linFlow W t z)) := fun z =>
    Ret.isRootAlong_unique (hs z) (hr z) (Ret.isRootAlong_rootOf (hM z)
      (cM'.comp (Continuous.prodMk_right z)) (h0 z) (hs z))
  simp only [e, Ret.rootOf]
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (q : Phase d × ℝ) s => ((cornerP (linFlow W s q.1))⁻¹ *
      cornerP ((fderiv ℝ (hamField W) (flow W s q.1)).comp (linFlow W s q.1))).trace)
    ?_ continuous_snd
  have cs : Continuous fun x : (Phase d × ℝ) × ℝ => (x.1.1, x.2) := by fun_prop
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (Ret.continuous_inv_apply (P := fun x : (Phase d × ℝ) × ℝ => cornerP (linFlow W x.2 x.1.1))
    (fun i j => (Ret.continuous_cornerP_apply i j).comp (cM.comp cs))
    (fun x => (hs _ _).isLagr.isUnit) i j).mul
      ((Ret.continuous_cornerP_apply j i).comp (cM'.comp cs))

end RootCont

section Frames

open Set
open Kinetic (Pos)
open scoped ContDiff

variable {d : ℕ} {W : Pos d → ℝ}

/-- One frame for all potentials `(1+τ)W`, `0 < |τ| ≤ h₀`: `exists_frame` for `V = W` and `V = -W`.
-/
theorem frame_family {Λ : ℝ} (hW : Adm (.periodic Λ) W) {B : ℝ} (hB : ∀ x, W x ≤ B) (C : Cut d B) :
    ∃ v₀ t₁ : ℝ, 0 < v₀ ∧ 0 < t₁ ∧ ∀ t₀, 0 < t₀ → t₀ ≤ t₁ → ∃ (Bn : ℕ → ℝ) (h₀ : ℝ), 0 < h₀ ∧
      (∀ τ : ℝ, τ ≠ 0 → |τ| ≤ h₀ → IsPot Bn C.K v₀ fun x => (1 + τ) * W x) ∧
        ∀ k, IsSmoother t₀ k → IsFrame Bn C.K v₀ t₀ C.m C.χS k := by
  obtain ⟨v₀, t₁, hv, ht₁, h⟩ := exists_frame hW hB C
  refine ⟨v₀, t₁, hv, ht₁, fun t₀ h0 h1 => ?_⟩
  have s1 : SmoothPer (latt Λ) W := ⟨hW.smooth, fun a x => hW.invariant a x⟩
  have s2 : SmoothPer (latt Λ) fun x => -W x := ⟨hW.smooth.neg, fun a x => by
    rw [show W (x + latt Λ a) = W x from hW.invariant a x]⟩
  obtain ⟨B₁, h₁, e1, -, p1, f1⟩ := h t₀ h0 h1 _ s1
  obtain ⟨B₂, h₂, e2, -, p2, f2⟩ := h t₀ h0 h1 _ s2
  refine ⟨fun n => max (B₁ n) (B₂ n), min h₁ h₂, lt_min e1 e2, fun τ hτ hle => ?_, fun k hk => ?_⟩
  · rcases lt_or_gt_of_ne hτ with hn | hp
    · have q := p2 (-τ) (neg_pos.2 hn) (by
        rw [abs_of_neg hn] at hle; exact hle.trans (min_le_right _ _))
      have e : (fun x => (1 + τ) * W x) = fun x => W x + -τ * -W x := by funext x; ring
      rw [e]
      exact ⟨q.cb.mono fun n => le_max_right _ _, q.lower, q.upper⟩
    · have q := p1 τ hp (by rw [abs_of_pos hp] at hle; exact hle.trans (min_le_left _ _))
      have e : (fun x => (1 + τ) * W x) = fun x => W x + τ * W x := by funext x; ring
      rw [e]
      exact ⟨q.cb.mono fun n => le_max_left _ _, q.lower, q.upper⟩
  · have g1 := f1 k hk
    have g2 := f2 k hk
    refine ⟨g1.hv, g1.hK, g1.ht₀, g1.ht₀', ?_, ⟨g1.hm.cb.mono fun n => le_max_left _ _,
      g1.hm.eq_sq, g1.hm.ge⟩, g1.hχ, hk⟩
    rcases max_choice (B₁ 1) (B₂ 1) with e | e
    · simpa only [e] using g1.small
    · simpa only [e] using g2.small

end Frames

end NextOrder.Fourth.Rods
