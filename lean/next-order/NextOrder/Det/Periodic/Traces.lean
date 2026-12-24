module

public import NextOrder.Det.Periodic.Family
public import NextOrder.Det.Periodic.Cells

/-!
# Traces per cell of `Y W_l` (Steps 3 and 5)

`W_0, W_1, …` as in `Family.lean`, `q_l = 2^{-(l+1)}`, `Q = [0,Λ)^d`, `μ_X(E) = ∑_k ‖X 1_E b_k‖²`.

* `IsSpread.trace`: if `Y` commutes with the lattice, then `μ_{Y W_l}(Q) = q_l μ_Y(Q)`.
* `IsSpread.density`: then `μ_{Y W_l}(E) = q_l μ_Y(E)` for **every** Borel set `E`.

So `W_l* D W_l` has the density of `D`, multiplied by `q_l`.  This is the reason why the density of
the projection in `Rounding.lean` is exact.

Proof of the first formula.  `Y W_l` intertwines the translations by `a` and by `b`, where
`a_{i₀} ∈ 2^{l+1}MΛℤ`, `b_{i₀} = q_l a_{i₀}`, and the other coordinates of `b` are those of `a`
(`IsSpread.shift_box`).  The cells of these two lattices consist of `2^{l+1}M` and of `M` cells `Q`.
By `mu_adjoint`, `W_l W_l* = 1` and again `mu_adjoint`, `μ_{Y W_l}` of the first box is `μ_Y` of the
second one; so `2^{l+1}M μ_{Y W_l}(Q) = M μ_Y(Q)`.

Proof of the second formula.  By `mu_pieces` it is enough to consider `E ⊂ Q`.  Let `u` be the
indicator function of `E + Λℤ^d`, so `1_E = u 1_Q`.  `W_l` commutes with `u`, and `Y u` commutes
with the lattice.  So the first formula for `Y u` is the claim.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder.PerDet

open Loc (L2 latt cut)

variable {d : ℕ}

/-- The vectors of the lattice of the box `boxQ (side i₀ Λ R)`. -/
theorem boxv_side (i₀ : Fin d) (Λ : ℝ) (R : ℕ) (a : Fin d → ℤ) :
    boxv (side i₀ Λ R) a = latt Λ (fun i => if i = i₀ then R * a i else a i) := by
  ext i
  simp only [boxv, latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, side]
  split <;> push_cast <;> ring

/-- An operator that commutes with the lattice commutes with the lattices of the boxes. -/
theorem CommLatt.box {Λ : ℝ} {Y : L2 d →L[ℂ] L2 d} (hY : CommLatt Λ Y) (i₀ : Fin d) (R : ℕ)
    (a : Fin d → ℤ) (f : L2 d) : Y (Kinetic.shift (boxv (side i₀ Λ R) a) f) =
      Kinetic.shift (boxv (side i₀ Λ R) a) (Y f) := by rw [boxv_side, hY]

/-- `Y` does not change the norm of translates. -/
theorem CommLatt.enorm {Λ : ℝ} {Y : L2 d →L[ℂ] L2 d} (hY : CommLatt Λ Y) (a : Fin d → ℤ)
    (f : L2 d) : ‖Y (Kinetic.shift (latt Λ a) f)‖ₑ = ‖Y f‖ₑ := by
  rw [hY, ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]

/-- The adjoint of a coisometry preserves norms. -/
theorem enorm_adjoint_of_co {W : L2 d →L[ℂ] L2 d}
    (hW : ∀ g, W (ContinuousLinearMap.adjoint W g) = g) (g : L2 d) :
    ‖ContinuousLinearMap.adjoint W g‖ₑ = ‖g‖ₑ := by
  have h1 : ⟪ContinuousLinearMap.adjoint W g, ContinuousLinearMap.adjoint W g⟫_ℂ = ⟪g, g⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hW]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖ContinuousLinearMap.adjoint W g‖ ^ 2 = ‖g‖ ^ 2 := by exact_mod_cast h1
  rw [← ofReal_norm, ← ofReal_norm]
  exact congrArg _ ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2)

/-! ## The union of the translates of a set -/

/-- `E + Λℤ^d`. -/
def perSet (Λ : ℝ) (E : Set (Pos d)) : Set (Pos d) := ⋃ a : Fin d → ℤ, {x | x + latt Λ a ∈ E}

theorem measurableSet_perSet (Λ : ℝ) {E : Set (Pos d)} (hE : MeasurableSet E) :
    MeasurableSet (perSet Λ E) :=
  .iUnion fun a => (measurable_id.add_const (latt Λ a)) hE

theorem perSet_add (Λ : ℝ) (E : Set (Pos d)) (a : Fin d → ℤ) (x : Pos d) :
    x + latt Λ a ∈ perSet Λ E ↔ x ∈ perSet Λ E := by
  simp only [perSet, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨a + c, by rwa [map_add, ← add_assoc]⟩
  · rintro ⟨c, hc⟩; exact ⟨c - a, by rwa [map_sub, add_assoc, add_sub_cancel]⟩

/-- Its indicator function. -/
def perInd (Λ : ℝ) (E : Set (Pos d)) : Pos d → ℂ := (perSet Λ E).indicator fun _ => 1

theorem measurable_perInd (Λ : ℝ) {E : Set (Pos d)} (hE : MeasurableSet E) :
    Measurable (perInd Λ E) := measurable_const.indicator (measurableSet_perSet Λ hE)

theorem norm_perInd_le (Λ : ℝ) (E : Set (Pos d)) (x : Pos d) : ‖perInd Λ E x‖ ≤ 1 := by
  by_cases hx : x ∈ perSet Λ E
  · rw [perInd, indicator_of_mem hx]; simp
  · rw [perInd, indicator_of_notMem hx]; simp

theorem perInd_add (Λ : ℝ) (E : Set (Pos d)) (a : Fin d → ℤ) (x : Pos d) :
    perInd Λ E (x + latt Λ a) = perInd Λ E x := by
  by_cases hx : x ∈ perSet Λ E
  · rw [perInd, indicator_of_mem hx, indicator_of_mem ((perSet_add Λ E a x).2 hx)]
  · rw [perInd, indicator_of_notMem hx,
      indicator_of_notMem fun h' => hx ((perSet_add Λ E a x).1 h')]

theorem memLp_perInd (Λ : ℝ) {E : Set (Pos d)} (hE : MeasurableSet E) :
    MemLp (perInd Λ E) ∞ (volume : Measure (Pos d)) :=
  memLp_top_of_bound (measurable_perInd Λ hE).aestronglyMeasurable 1
    (.of_forall (norm_perInd_le Λ E))

/-- `1_E = u 1_Q` for a subset `E` of the cell `Q`; `u` is the indicator function of `E + Λℤ^d`. -/
theorem cut_eq_perInd {Λ : ℝ} (hΛ : 0 < Λ) {E : Set (Pos d)} (hE : MeasurableSet E)
    (hEQ : E ⊆ Geom.cell d (.periodic Λ)) (f : L2 d) :
    cut E f = mulFn (perInd Λ E) (cut (Geom.cell d (.periodic Λ)) f) := by
  have hQ := Loc.isTiling_geomCell (d := d) hΛ
  rw [cut, cut, ← ContinuousLinearMap.comp_apply]
  have e := mulFn_mul (K := ℂ) (memLp_perInd Λ hE) (Loc.memLp_cut hQ.measurableSet)
  refine Eq.trans ?_ (congrArg (fun T : L2 d →L[ℂ] L2 d => T f) e)
  congr 2
  funext x
  by_cases hx : x ∈ E
  · have hx' : x ∈ perSet Λ E := mem_iUnion.2 ⟨0, by
      change x + latt Λ 0 ∈ E
      rwa [map_zero, add_zero]⟩
    rw [indicator_of_mem hx, perInd, indicator_of_mem hx', indicator_of_mem (hEQ hx), one_mul]
  · rw [indicator_of_notMem hx]
    by_cases hq : x ∈ Geom.cell d (.periodic Λ)
    · rw [perInd, indicator_of_notMem, zero_mul]
      intro h'
      obtain ⟨c, hc⟩ := mem_iUnion.1 h'
      have hc' : x + latt Λ c ∈ E := hc
      obtain ⟨e₀, -, huniq⟩ := hQ.existsUnique x
      have c0 : c = 0 := (huniq c (hEQ hc')).trans (huniq 0 (by simpa using hq)).symm
      rw [c0, map_zero, add_zero] at hc'
      exact hx hc'
    · rw [indicator_of_notMem hq, mul_zero]

/-! ## The two formulas -/

namespace IsSpread

variable {i₀ : Fin d} {Λ : ℝ} {M : ℕ} {W : ℕ → L2 d →L[ℂ] L2 d}

/-- `W_l T_a = T_b W_l`, if `a_{i₀} ∈ 2^{l+1}MΛℤ`, `b_{i₀} = q_l a_{i₀}`, and the other coordinates
of `b` are those of `a`. -/
theorem shift_box (h : IsSpread i₀ Λ M W) (l : ℕ) (a : Fin d → ℤ) (f : L2 d) :
    W l (Kinetic.shift (boxv (side i₀ Λ (2 ^ (l + 1) * M)) a) f) =
      Kinetic.shift (boxv (side i₀ Λ M) a) (W l f) := by
  classical
  have hΛ := h.lam_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.parts_pos
  have hP' : (0 : ℝ) < ((2 ^ (l + 1) : ℕ) : ℝ) := by positivity
  have hq := ql_eq l
  rw [h.shift]
  generalize 2 ^ (l + 1) = P at hP' hq ⊢
  have hε0 := h.eps_pos
  set ε : ℝ := 1 / (Λ * M) with hε
  have h1 : wChar i₀ ε (ql l) (boxv (side i₀ Λ (P * M)) a) =
      fun ζ => (Real.fourierChar (-inner ℝ (boxv (side i₀ Λ M) a) ζ) : ℂ) := by
    funext ζ
    -- the difference of the phases is an integer
    have h2 : inner ℝ (boxv (side i₀ Λ (P * M)) a) (sig i₀ ε (ql l) ζ) =
        inner ℝ (boxv (side i₀ Λ M) a) ζ +
          ((a i₀ * (P * ⌊ζ i₀ / ε⌋ + 1 - ⌊ζ i₀ / ε⌋) : ℤ) : ℝ) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h3 : ∑ i ∈ Finset.univ.erase i₀, inner ℝ ((boxv (side i₀ Λ (P * M)) a : Pos d) i)
          (sig i₀ ε (ql l) ζ i) = ∑ i ∈ Finset.univ.erase i₀,
            inner ℝ ((boxv (side i₀ Λ M) a : Pos d) i) (ζ i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.ne_of_mem_erase hi
        rw [sig_ne _ _ _ _ hi']
        simp [boxv, side, hi']
      rw [h3, add_right_comm]
      congr 1
      simp only [boxv, side, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_true, RCLike.inner_apply,
        conj_trivial]
      rw [sig_same, sg]
      have h4 : (ζ i₀ : ℝ) = ε * (⌊ζ i₀ / ε⌋ + Int.fract (ζ i₀ / ε)) := by
        rw [Int.floor_add_fract]; field_simp
      generalize Int.fract (ζ i₀ / ε) = t at h4 ⊢
      generalize ⌊ζ i₀ / ε⌋ = m at h4 ⊢
      rw [h4, hε, hq]
      push_cast
      field_simp
      ring
    rw [wChar, h2, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, ← Int.cast_neg,
      fourierChar_int, mul_one]
  rw [h1, fourierMul_char]

/-- **The trace per cell**: `μ_{Y W_l}(Q) = q_l μ_Y(Q)`, if `Y` commutes with the lattice. -/
theorem trace (h : IsSpread i₀ Λ M W) (l : ℕ) {Y : L2 d →L[ℂ] L2 d} (hY : CommLatt Λ Y)
    {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) :
    mu b (Y ∘L W l) (Geom.cell d (.periodic Λ)) =
      (2 : ℝ≥0∞)⁻¹ ^ (l + 1) * mu b Y (Geom.cell d (.periodic Λ)) := by
  have hΛ := h.lam_pos
  have hM := h.parts_pos
  set P : ℕ := 2 ^ (l + 1) with hP
  have hPM : 0 < P * M := by positivity
  have t₁ := isTiling_box (side_pos (d := d) i₀ hΛ hPM)
  have t₂ := isTiling_box (side_pos (d := d) i₀ hΛ hM)
  have e1 : mu b (Y ∘L W l) (boxQ (side i₀ Λ (P * M))) = mu b Y (boxQ (side i₀ Λ M)) := by
    rw [mu_adjoint t₁ t₂ (Equiv.refl _) (Y ∘L W l) (fun a f => by
        rw [ContinuousLinearMap.comp_apply, h.shift_box, hY.box]; rfl) b,
      mu_adjoint t₂ t₂ (Equiv.refl _) Y (fun a f => hY.box i₀ M a f) b]
    refine mu_congr b (fun f => ?_) _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    exact enorm_adjoint_of_co (h.coisometry l).apply_adjoint _
  rw [mu_side i₀ hΛ hPM _ (h.enorm_shift l hY) b, mu_side i₀ hΛ hM Y hY.enorm b] at e1
  push_cast at e1
  rw [mul_comm (P : ℝ≥0∞) M, mul_assoc] at e1
  have e2 := (ENNReal.mul_right_inj (by exact_mod_cast hM.ne') (by finiteness)).1 e1
  rw [← e2, ← mul_assoc, hP]
  push_cast
  rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero (by finiteness), one_pow, one_mul]

/-- **The density**: `μ_{D W_l}(E) = q_l μ_D(E)` for every Borel set `E`, if `D` commutes with the
lattice. -/
theorem density (h : IsSpread i₀ Λ M W) (l : ℕ) {D : L2 d →L[ℂ] L2 d} (hD : CommLatt Λ D)
    {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) {E : Set (Pos d)} (hE : MeasurableSet E) :
    mu b (D ∘L W l) E = (2 : ℝ≥0∞)⁻¹ ^ (l + 1) * mu b D E := by
  have hΛ := h.lam_pos
  have hQ := Loc.isTiling_geomCell (d := d) hΛ
  rw [mu_pieces hQ (D ∘L W l) (h.enorm_shift l hD) b hE, mu_pieces hQ D hD.enorm b hE,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  -- one piece, a subset of the cell
  set F := piece (latt Λ) (Geom.cell d (.periodic Λ)) E a
  have mF : MeasurableSet F := measurableSet_piece hQ.measurableSet hE a
  have cu := cut_eq_perInd hΛ mF fun x hx => hx.1
  have hY : CommLatt Λ (D ∘L mulFn (perInd Λ F)) := fun a f => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hD,
      shift_mulFn (memLp_perInd Λ mF)]
    congr 3
    funext x
    have := perInd_add Λ F a (x - latt Λ a)
    rwa [sub_add_cancel] at this
  have t := h.trace l hY b
  have e1 : mu b (D ∘L W l) F =
      mu b ((D ∘L mulFn (perInd Λ F)) ∘L W l) (Geom.cell d (.periodic Λ)) :=
    tsum_congr fun k => by
      simp only [ContinuousLinearMap.comp_apply]
      rw [cu, mulFn_comm_of_chr hΛ (h.mulFn_chr l) (measurable_perInd Λ mF) (norm_perInd_le Λ F)
        (perInd_add Λ F)]
  have e2 : mu b D F = mu b (D ∘L mulFn (perInd Λ F)) (Geom.cell d (.periodic Λ)) :=
    tsum_congr fun k => by rw [ContinuousLinearMap.comp_apply, cu]
  rw [e1, e2, t]

end IsSpread

end NextOrder.PerDet
