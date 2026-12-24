module

public import NextOrder.Det.Periodic.Characters

/-!
# Traces over a cell (Step 1, A and B)

For a bounded operator `X` on `L²(ℝ^d)`, a set `E` and an orthonormal basis `(b_k)` let
`μ_X(E) = ∑_k ‖X 1_E b_k‖² ∈ [0,∞]` (`mu b X E`), the trace of `1_E X*X 1_E`.  It does not depend on
the basis.

* `mu_adjoint`: if `X` intertwines two lattices with the cells `Q₁`, `Q₂`, then
  `μ_X(Q₁) = μ_{X*}(Q₂)`;
* `mu_pieces`: if `‖X T_a f‖ = ‖X f‖` for the lattice vectors `a`, then `μ_X(E)` is the sum of
  `μ_X((E - a) ∩ Q)` over `a`;
* `mu_side`: so a box that consists of `R` cells `Q` has `R μ_X(Q)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace NextOrder.PerDet

open Loc (L2 latt IsTiling cut inner_cut_left enorm_cut_sq tsum_cut_shift)

variable {d : ℕ} {κ : Type}

/-- `μ_X(E) = ∑_k ‖X 1_E b_k‖²`. -/
def mu (b : HilbertBasis κ ℂ (L2 d)) (X : L2 d →L[ℂ] L2 d) (E : Set (Pos d)) : ℝ≥0∞ :=
  ∑' k, ‖X (cut E (b k))‖ₑ ^ 2

theorem mu_congr (b : HilbertBasis κ ℂ (L2 d)) {X Y : L2 d →L[ℂ] L2 d}
    (h : ∀ f, ‖X f‖ₑ = ‖Y f‖ₑ) (E : Set (Pos d)) : mu b X E = mu b Y E :=
  tsum_congr fun k => by rw [h]

/-- `X` intertwines two lattices with the cells `Q₁`, `Q₂`: then `μ_X(Q₁) = μ_{X*}(Q₂)`. -/
theorem mu_adjoint {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂] {v₁ : A₁ →+ Pos d}
    {v₂ : A₂ →+ Pos d} {Q₁ Q₂ : Set (Pos d)} (hQ₁ : IsTiling v₁ Q₁) (hQ₂ : IsTiling v₂ Q₂)
    (e : A₁ ≃ A₂) (X : L2 d →L[ℂ] L2 d)
    (hX : ∀ a f, X (Kinetic.shift (v₁ a) f) = Kinetic.shift (v₂ (e a)) (X f))
    (b : HilbertBasis κ ℂ (L2 d)) : mu b X Q₁ = mu b (ContinuousLinearMap.adjoint X) Q₂ := by
  set X' := ContinuousLinearMap.adjoint X with hX'
  let S : A₁ → L2 d →L[ℂ] L2 d := fun a =>
    cut Q₂ ∘L X ∘L (Kinetic.shift (K := ℂ) (v₁ a)).toLinearIsometry.toContinuousLinearMap ∘L cut Q₁
  have hS : ∀ a f, S a f = cut Q₂ (X (Kinetic.shift (v₁ a) (cut Q₁ f))) := fun _ _ => rfl
  have hS' : ∀ a f, ContinuousLinearMap.adjoint (S a) f =
      cut Q₁ (Kinetic.shift (v₁ (-a)) (X' (cut Q₂ f))) := fun a f => by
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hS, inner_cut_left,
      inner_shift_left, map_neg, neg_neg, hX', ContinuousLinearMap.adjoint_inner_left,
      inner_cut_left]
  calc ∑' k, ‖X (cut Q₁ (b k))‖ₑ ^ 2 = ∑' k, ∑' a, ‖S a (b k)‖ₑ ^ 2 := by
        refine tsum_congr fun k => ?_
        rw [← tsum_cut_shift hQ₂, ← e.tsum_eq]
        exact tsum_congr fun a => by rw [hS, hX]
    _ = ∑' a, ∑' k, ‖S a (b k)‖ₑ ^ 2 := tsum_comm
    _ = ∑' a, ∑' k, ‖cut Q₁ (Kinetic.shift (v₁ (-a)) (X' (cut Q₂ (b k))))‖ₑ ^ 2 :=
        tsum_congr fun a => by
        rw [tsum_sq_eq_adjoint (S a) b b]
        exact tsum_congr fun k => by rw [hS']
    _ = ∑' k, ‖X' (cut Q₂ (b k))‖ₑ ^ 2 := by
        rw [tsum_comm]
        refine tsum_congr fun k => ?_
        rw [← tsum_cut_shift hQ₁ (X' (cut Q₂ (b k)))]
        exact (Equiv.neg A₁).tsum_eq fun a =>
          ‖cut Q₁ (Kinetic.shift (v₁ a) (X' (cut Q₂ (b k))))‖ₑ ^ 2

/-- `X` commutes with the lattice: `μ_X(Q) = μ_{X*}(Q)`. -/
theorem mu_adjoint_cell {Λ : ℝ} (hΛ : 0 < Λ) {X : L2 d →L[ℂ] L2 d} (hX : CommLatt Λ X)
    (b : HilbertBasis κ ℂ (L2 d)) : mu b X (Geom.cell d (.periodic Λ)) =
      mu b (ContinuousLinearMap.adjoint X) (Geom.cell d (.periodic Λ)) :=
  mu_adjoint (Loc.isTiling_geomCell hΛ) (Loc.isTiling_geomCell hΛ) (Equiv.refl _) X hX b

/-- The part of `E` in the translate `Q + v a`, moved to `Q`. -/
def piece {A : Type} [AddCommGroup A] (v : A →+ Pos d) (Q E : Set (Pos d)) (a : A) : Set (Pos d) :=
  {x | x ∈ Q ∧ x + v a ∈ E}

theorem measurableSet_piece {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q E : Set (Pos d)}
    (hQ : MeasurableSet Q) (hE : MeasurableSet E) (a : A) : MeasurableSet (piece v Q E a) :=
  hQ.inter ((measurable_id.add_const (v a)) hE)

theorem adjoint_comp_cut (X : L2 d →L[ℂ] L2 d) (E : Set (Pos d)) (f : L2 d) :
    ContinuousLinearMap.adjoint (X ∘L cut E) f = cut E (ContinuousLinearMap.adjoint X f) := by
  refine ext_inner_right ℂ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, inner_cut_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- `μ_X(E) = ∑_k ∫_E |X* b_k|²`. -/
theorem mu_eq_cut_adjoint (b : HilbertBasis κ ℂ (L2 d)) (X : L2 d →L[ℂ] L2 d) (E : Set (Pos d)) :
    mu b X E = ∑' k, ‖cut E (ContinuousLinearMap.adjoint X (b k))‖ₑ ^ 2 :=
  (tsum_sq_eq_adjoint (X ∘L cut E) b b).trans (tsum_congr fun k => by rw [adjoint_comp_cut])

/-- `μ_X` is additive over the cells, if `‖X T_a f‖ = ‖X f‖`. -/
theorem mu_pieces {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    (hQ : IsTiling v Q) (X : L2 d →L[ℂ] L2 d) (hX : ∀ a f, ‖X (Kinetic.shift (v a) f)‖ₑ = ‖X f‖ₑ)
    (b : HilbertBasis κ ℂ (L2 d)) {E : Set (Pos d)} (hE : MeasurableSet E) :
    mu b X E = ∑' a, mu b X (piece v Q E a) := by
  have h2 : ∀ a, mu b X (piece v Q E a) = ∑' k, ‖cut (piece v Q E a)
      (Kinetic.shift (-v a) (ContinuousLinearMap.adjoint X (b k)))‖ₑ ^ 2 := fun a => by
    let U : L2 d →L[ℂ] L2 d :=
      (Kinetic.shift (K := ℂ) (v a)).toLinearIsometry.toContinuousLinearMap
    rw [← mu_congr b (X := X ∘L U) (hX a), mu_eq_cut_adjoint]
    refine tsum_congr fun k => ?_
    congr 3
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_shift_left, neg_neg,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  simp_rw [h2]
  rw [mu_eq_cut_adjoint, tsum_comm]
  refine tsum_congr fun k => ?_
  set g := ContinuousLinearMap.adjoint X (b k)
  rw [enorm_cut_sq hE, ← lintegral_indicator hE, hQ.lintegral_eq]
  refine tsum_congr fun a => ?_
  rw [enorm_cut_sq (measurableSet_piece hQ.measurableSet hE a), ← lintegral_indicator
    hQ.measurableSet, ← lintegral_indicator (measurableSet_piece hQ.measurableSet hE a)]
  refine lintegral_congr_ae ?_
  filter_upwards [shift_ae (-v a) g] with x hx
  by_cases h : x ∈ piece v Q E a
  · rw [indicator_of_mem h, indicator_of_mem h.1, indicator_of_mem h.2, hx, sub_neg_eq_add]
  · rw [indicator_of_notMem h]
    by_cases hq : x ∈ Q
    · rw [indicator_of_mem hq, indicator_of_notMem fun h' => h ⟨hq, h'⟩]
    · rw [indicator_of_notMem hq]

/-! ## Boxes -/

/-- The lattice with the sides `ℓ`. -/
def boxv (ℓ : Fin d → ℝ) : (Fin d → ℤ) →+ Pos d where
  toFun a := WithLp.toLp 2 fun i => ℓ i * (a i : ℝ)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [mul_add]

/-- Its cell. -/
def boxQ (ℓ : Fin d → ℝ) : Set (Pos d) := {x | ∀ i, 0 ≤ x i ∧ x i < ℓ i}

theorem isTiling_box {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 < ℓ i) : IsTiling (boxv ℓ) (boxQ ℓ) := by
  refine ⟨?_, fun x => ?_, fun r => ?_⟩
  · have : boxQ ℓ = ⋂ i, (fun x : Pos d => x i) ⁻¹' Ico 0 (ℓ i) := by
      ext x; simp [boxQ]
    rw [this]
    exact .iInter fun i => (by fun_prop : Measurable fun x : Pos d => x i) measurableSet_Ico
  · refine ⟨fun i => -⌊x i / ℓ i⌋, fun i => ?_, fun b hb => ?_⟩
    · have h1 := Int.floor_le (x i / ℓ i)
      have h2 := Int.lt_floor_add_one (x i / ℓ i)
      have h3 := hℓ i
      have e : x i = x i / ℓ i * ℓ i := by field_simp
      simp only [boxv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply, Int.cast_neg]
      constructor <;> nlinarith
    · funext i
      have h1 := hb i
      have h3 := hℓ i
      simp only [boxv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply] at h1
      have e : x i = x i / ℓ i * ℓ i := by field_simp
      have : ⌊x i / ℓ i⌋ = -b i := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> nlinarith [h1.1, h1.2]
      omega
  · refine (Set.finite_Icc (fun i => -⌈r / ℓ i⌉) (fun i => ⌈r / ℓ i⌉)).subset fun a ha => ?_
    have h1 (i : Fin d) : |ℓ i * (a i : ℝ)| ≤ r := (PiLp.norm_apply_le (boxv ℓ a) i).trans ha
    have h2 (i : Fin d) : |(a i : ℝ)| ≤ r / ℓ i := by
      rw [le_div_iff₀ (hℓ i)]
      have := h1 i
      rw [abs_mul, abs_of_pos (hℓ i)] at this
      linarith
    constructor <;> intro i
    · have := (abs_le.1 (h2 i)).1
      have h3 := Int.le_ceil (r / ℓ i)
      have : (-⌈r / ℓ i⌉ : ℝ) ≤ a i := by linarith
      exact_mod_cast this
    · exact_mod_cast (abs_le.1 (h2 i)).2.trans (Int.le_ceil _)

/-- The sides `Λ`, and `RΛ` in the direction `i₀`. -/
def side (i₀ : Fin d) (Λ : ℝ) (R : ℕ) : Fin d → ℝ := fun i => if i = i₀ then R * Λ else Λ

theorem side_pos (i₀ : Fin d) {Λ : ℝ} (hΛ : 0 < Λ) {R : ℕ} (hR : 0 < R) (i : Fin d) :
    0 < side i₀ Λ R i := by
  unfold side; split
  · positivity
  · exact hΛ

/-- The long box consists of `R` cells. -/
theorem mu_side (i₀ : Fin d) {Λ : ℝ} (hΛ : 0 < Λ) {R : ℕ} (hR : 0 < R) (X : L2 d →L[ℂ] L2 d)
    (hX : ∀ a f, ‖X (Kinetic.shift (latt Λ a) f)‖ₑ = ‖X f‖ₑ) (b : HilbertBasis κ ℂ (L2 d)) :
    mu b X (boxQ (side i₀ Λ R)) = R * mu b X (Geom.cell d (.periodic Λ)) := by
  classical
  have hQ := Loc.isTiling_geomCell (d := d) hΛ
  rw [mu_pieces hQ X hX b (isTiling_box (side_pos i₀ hΛ hR)).measurableSet]
  set Q := Geom.cell d (.periodic Λ)
  let s : Finset (Fin d → ℤ) := (Finset.range R).image fun r : ℕ => Pi.single i₀ (r : ℤ)
  have hs : s.card = R := by
    rw [Finset.card_image_of_injective _ fun r r' h => ?_, Finset.card_range]
    have := congrFun h i₀
    simpa using this
  have yes : ∀ a ∈ s, piece (latt Λ) Q (boxQ (side i₀ Λ R)) a = Q := fun a ha => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.1 hr
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
    have h1 := h i
    by_cases hi : i = i₀
    · subst hi
      simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply, Pi.single_eq_same,
        side, ite_true, Int.cast_natCast]
      have hr0 : (0 : ℝ) ≤ r := by positivity
      constructor <;> nlinarith [h1.1, h1.2]
    · simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply,
        Pi.single_eq_of_ne hi, side, hi, ite_false, Int.cast_zero, mul_zero, add_zero]
      exact h1
  have no : ∀ a ∉ s, piece (latt Λ) Q (boxQ (side i₀ Λ R)) a = ∅ := fun a ha => by
    refine eq_empty_of_forall_notMem fun x h => ha ?_
    have h1 : ∀ i, 0 ≤ x i ∧ x i < Λ := h.1
    have h2 : ∀ i, 0 ≤ x i + Λ * (a i : ℝ) ∧ x i + Λ * (a i : ℝ) < side i₀ Λ R i := h.2
    have a0 : ∀ i, i ≠ i₀ → a i = 0 := fun i hi => by
      have h3 := h1 i; have h4 := h2 i
      simp only [side, hi, ite_false] at h4
      have b1 : (a i : ℝ) < 1 := by
        by_contra hc
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hΛ.le]
      have b2 : (-1 : ℝ) < a i := by
        by_contra hc
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hΛ.le]
      have b1' : a i < 1 := by exact_mod_cast b1
      have b2' : -1 < a i := by exact_mod_cast b2
      omega
    have h3 := h1 i₀; have h4 := h2 i₀
    simp only [side, ite_true] at h4
    have b2 : (-1 : ℝ) < a i₀ := by
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hΛ.le]
    have b1 : (a i₀ : ℝ) < R := by
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hΛ.le]
    have b2' : -1 < a i₀ := by exact_mod_cast b2
    have b1' : a i₀ < R := by exact_mod_cast b1
    refine Finset.mem_image.2 ⟨(a i₀).toNat, Finset.mem_range.2 (by omega), ?_⟩
    funext i
    by_cases hi : i = i₀
    · subst hi; simp; omega
    · rw [Pi.single_eq_of_ne hi, a0 i hi]
  have e : ∀ f : L2 d, cut (∅ : Set (Pos d)) f = 0 := fun f => by
    rw [cut]
    have : ((∅ : Set (Pos d)).indicator fun _ => (1 : ℂ)) = fun _ => 0 := by simp
    rw [this, mulFn_zero]; rfl
  rw [tsum_eq_sum (s := s) fun a ha => by simp [mu, no a ha, e],
    Finset.sum_congr rfl fun a ha => by rw [yes a ha], Finset.sum_const, hs, nsmul_eq_mul]

end NextOrder.PerDet
