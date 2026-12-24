module

public import NextOrder.Fourth.DefsRods

/-!
# Polar coordinates around a rod (first part of T8a)

`integral_circTube`: the integral of a function `F(x,p)` over the tube around the circles of radius
`√r₀`, `x` in the centred cell, for `F` invariant under the isometries that fix the axis and under
the translations along the axis.

The integral over `p` for fixed `x` depends only on `ρ = |x'|` (`integral_tubeP_eq`), because an
isometry moves `x'` to `(ρ,0)`.  Over the point `(ρ,0)` the momenta fill two boxes, one for each
direction of rotation, and a reflection exchanges them (`integral_tubeP_axis`): the factor `2`.  The
integral over `x` gives `6^{d-2}` for the axis and `2π ∫ ρ dρ` for the plane
(`integral_cell_radial`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder.Fourth.Rods.R10

variable {d n : ℕ}

/-! ### Elementary facts about the tube -/

theorem near_eq_self {t : ℝ} (h : t ∈ Ico (-6 / 2) (6 / 2)) : near t = t := by
  have e : round (t / 6) = 0 := round_eq_zero_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [near, e]; simp

theorem sum_plane (f : Fin (n + 2) → ℝ) :
    ∑ i : Fin (n + 2), (if (i : ℕ) < 2 then f i else 0) = f 0 + f 1 := by
  simp [Fin.sum_univ_succ]

/-- The momenta in the tube are bounded. -/
theorem norm_sq_le_of_mem {r₀ ε : ℝ} (hε : 0 < ε) {z : Phase d} (hz : z ∈ circTube d r₀ ε) :
    ‖z.2‖ ^ 2 ≤ (√(FB r₀ / r₀) + ε) ^ 2 + (d + 1) * ε ^ 2 := by
  obtain ⟨-, h2, h3, h4⟩ := hz
  set v := √(FB r₀ / r₀)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hR : 0 ≤ planR d z.1 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have h5 : planX z ^ 2 / planR d z.1 ≤ ε ^ 2 := by
    rw [← Real.sq_sqrt hR, ← div_pow, sq_le_sq, abs_of_pos hε]
    exact h2.le
  have h6 : planP z - planX z ^ 2 / planR d z.1 ≤ (v + ε) ^ 2 :=
    (Real.sqrt_le_left (by positivity)).1 (by linarith [(abs_lt.1 h3).2])
  have h7 : ‖z.2‖ ^ 2 ≤ planP z + ∑ _i : Fin d, ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, planP, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    split_ifs with hi
    · nlinarith
    · rw [zero_add, sq_le_sq, abs_of_pos hε]
      exact (h4 i (by omega)).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  linarith

/-- Continuous functions are integrable over a bounded part of the tube. -/
theorem integrableOn_tube {r₀ ε : ℝ} (hε : 0 < ε) {F : Phase d → ℂ} (hF : Continuous F)
    {A : Set (Pos d)} (hA : Bornology.IsBounded A) :
    IntegrableOn F ((A ×ˢ univ) ∩ circTube d r₀ ε) := by
  have hc : IsCompact (closure A ×ˢ Metric.closedBall (0 : Pos d)
      √((√(FB r₀ / r₀) + ε) ^ 2 + (d + 1) * ε ^ 2)) :=
    hA.isCompact_closure.prod (isCompact_closedBall _ _)
  refine (hF.continuousOn.integrableOn_compact hc).mono_set fun z hz => ⟨subset_closure hz.1.1, ?_⟩
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le (norm_sq_le_of_mem hε hz.2)

/-! ### Polar coordinates in the cell -/

theorem isBounded_centredCell (d : ℕ) (Λ : ℝ) : Bornology.IsBounded (centredCell d Λ) := by
  have h : centredCell d Λ ⊆ WithLp.toLp 2 '' (univ.pi fun _ : Fin d => Icc (-Λ / 2) (Λ / 2)) :=
    fun x hx => ⟨x.ofLp, fun i _ => Ico_subset_Icc_self (hx i), rfl⟩
  exact ((isCompact_univ_pi fun _ => isCompact_Icc).image
    (PiLp.continuous_toLp 2 _)).isBounded.subset h

/-- The integral over the cell of a function of the distance to the axis. -/
theorem integral_cell_radial (n : ℕ) (k : ℝ → ℂ) (hk : ∀ ρ, 3 ≤ ρ → k ρ = 0) :
    ∫ x in centredCell (n + 2) 6, k √(x 0 ^ 2 + x 1 ^ 2) =
      ((2 * Real.pi * 6 ^ n : ℝ) : ℂ) * ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * k ρ := by
  set J : Set ℝ := Ico (-6 / 2) (6 / 2) with hJ
  -- the coordinates
  have h1 : ∫ x in centredCell (n + 2) 6, k √(x 0 ^ 2 + x 1 ^ 2) =
      ∫ y in (univ.pi fun _ : Fin (n + 2) => J), k √(y 0 ^ 2 + y 1 ^ 2) := by
    have := (PiLp.volume_preserving_ofLp (Fin (n + 2))).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 2) → ℝ)).symm.measurableEmbedding
      (fun y => k √(y 0 ^ 2 + y 1 ^ 2)) (univ.pi fun _ => J)
    rw [← this]
    congr 2
    ext x; simp [centredCell, hJ]
  have h2 : ∫ y in (univ.pi fun _ : Fin (n + 2) => J), k √(y 0 ^ 2 + y 1 ^ 2) =
      ∫ y in J ×ˢ (univ.pi fun _ : Fin (n + 1) => J), k √(y.1 ^ 2 + y.2 0 ^ 2) := by
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _)]
    congr 2
    ext y; simp [Fin.forall_fin_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  have h3 : ∫ y in J ×ˢ (univ.pi fun _ : Fin (n + 1) => J), k √(y.1 ^ 2 + y.2 0 ^ 2) =
      ∫ y in J ×ˢ (J ×ˢ (univ.pi fun _ : Fin n => J)), k √(y.1 ^ 2 + y.2.1 ^ 2) := by
    have hm : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)) volume volume :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
    rw [← hm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
    congr 2
    ext y; simp only [mem_prod, mem_univ_pi, Fin.forall_fin_succ, mem_preimage]; rfl
  have h4 : ∫ y in J ×ˢ (J ×ˢ (univ.pi fun _ : Fin n => J)), k √(y.1 ^ 2 + y.2.1 ^ 2) =
      ∫ y in (J ×ˢ J) ×ˢ (univ.pi fun _ : Fin n => J), k √(y.1.1 ^ 2 + y.1.2 ^ 2) := by
    rw [← volume_preserving_prodAssoc.setIntegral_preimage_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding]
    congr 2
    ext ⟨⟨a, b⟩, y⟩; simp [MeasurableEquiv.prodAssoc, and_assoc]
  have h5 : ∫ y in (J ×ˢ J) ×ˢ (univ.pi fun _ : Fin n => J), k √(y.1.1 ^ 2 + y.1.2 ^ 2) =
      (∫ y in J ×ˢ J, k √(y.1 ^ 2 + y.2 ^ 2)) * ((6 ^ n : ℝ) : ℂ) := by
    have := setIntegral_prod_mul (μ := (volume : Measure (ℝ × ℝ)))
      (ν := (volume : Measure (Fin n → ℝ))) (fun y : ℝ × ℝ => k √(y.1 ^ 2 + y.2 ^ 2))
      (fun _ => (1 : ℂ)) (J ×ˢ J) (univ.pi fun _ : Fin n => J)
    simp only [mul_one, ← Measure.volume_eq_prod] at this
    rw [this]
    congr 1
    rw [setIntegral_const, measureReal_def, Real.volume_pi_Ico]
    norm_num
  have h6 : ∫ y in J ×ˢ J, k √(y.1 ^ 2 + y.2 ^ 2) = ∫ y : ℝ × ℝ, k √(y.1 ^ 2 + y.2 ^ 2) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hk _ ?_
    by_contra hcon
    push Not at hcon
    rw [Real.sqrt_lt' (by norm_num)] at hcon
    have h7 := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg y.2] : y.1 ^ 2 < 3 ^ 2)
      (by norm_num))
    have h8 := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg y.1] : y.2 ^ 2 < 3 ^ 2)
      (by norm_num))
    exact hy ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h7 : ∫ y : ℝ × ℝ, k √(y.1 ^ 2 + y.2 ^ 2) =
      (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * k ρ) * ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← integral_comp_polarCoord_symm, polarCoord_target]
    have := setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun ρ : ℝ => (ρ : ℂ) * k ρ)
      (fun _ => (1 : ℂ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)
    simp only [mul_one, ← Measure.volume_eq_prod] at this
    have e : ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul, mul_one]
      push_cast; ring
    rw [← e, ← this]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun y hy => ?_
    have hy0 : 0 < y.1 := hy.1
    simp only [polarCoord_symm_apply, Complex.real_smul]
    congr 3
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hy0.le]
  rw [h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring


/-! ### The symmetries -/

section symm

variable {R : Pos d ≃ₗᵢ[ℝ] Pos d} (hR : ∀ i : Fin d, 2 ≤ (i : ℕ) → R (eb i) = eb i)

include hR

/-- An isometry that fixes the axis does not change the coordinates along the axis. -/
theorem fix_coord {i : Fin d} (hi : 2 ≤ (i : ℕ)) (x : Pos d) : R x i = x i := by
  have h := R.inner_map_map (eb i) x
  rw [hR i hi] at h
  simpa [EuclideanSpace.inner_single_left] using h

/-- It does not change the scalar products in the plane. -/
theorem fix_plane (x y : Pos d) : ∑ i : Fin d, (if (i : ℕ) < 2 then R x i * R y i else 0) =
    ∑ i : Fin d, (if (i : ℕ) < 2 then x i * y i else 0) := by
  have e : ∀ x y : Pos d, ⟪x, y⟫_ℝ = ∑ i : Fin d, (if (i : ℕ) < 2 then x i * y i else 0) +
      ∑ i : Fin d, (if (i : ℕ) < 2 then 0 else x i * y i) := fun x y => by
    rw [← Finset.sum_add_distrib, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_comm]
  have h := R.inner_map_map x y
  rw [e, e] at h
  have h2 : ∑ i : Fin d, (if (i : ℕ) < 2 then 0 else R x i * R y i) =
      ∑ i : Fin d, (if (i : ℕ) < 2 then 0 else x i * y i) :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs with hi
      · rfl
      · rw [fix_coord hR (by omega), fix_coord hR (by omega)]
  linarith

end symm

/-- A rotation of the plane into the first coordinate axis. -/
theorem exists_rotation (x : Pos (n + 2)) : ∃ R : Pos (n + 2) ≃ₗᵢ[ℝ] Pos (n + 2),
    (∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → R (eb i) = eb i) ∧
      R (√(x 0 ^ 2 + x 1 ^ 2) • eb 0) = x 0 • eb 0 + x 1 • eb 1 := by
  set v : Pos (n + 2) := √(x 0 ^ 2 + x 1 ^ 2) • eb 0
  set w : Pos (n + 2) := x 0 • eb 0 + x 1 • eb 1
  have h01 : ⟪(eb 0 : Pos (n + 2)), eb 1⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have hv : ‖v‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    simp
  have hw : ‖w‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h01]
    simp
  have h : ‖v‖ = ‖w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hv.trans hw.symm)
  refine ⟨_, fun i hi => ?_, Submodule.reflection_sub h⟩
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  have h0 : i ≠ 0 := fun h => by simp [h] at hi
  have h1 : i ≠ 1 := fun h => by simp [h] at hi
  simp [v, w, inner_sub_right, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left,
    h0, h1]

/-- The reflection of the second coordinate. -/
theorem exists_flip (n : ℕ) : ∃ R : Pos (n + 2) ≃ₗᵢ[ℝ] Pos (n + 2),
    (∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → R (eb i) = eb i) ∧
      R (eb 0) = eb 0 ∧ R (eb 1) = -eb 1 := by
  refine ⟨(ℝ ∙ (eb 1 : Pos (n + 2)))ᗮ.reflection, fun i hi => ?_, ?_,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _⟩
  · refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have h1 : i ≠ 1 := fun h => by simp [h] at hi
    simp [EuclideanSpace.inner_single_left, h1]
  · refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [EuclideanSpace.inner_single_left]

/-- Invariance under all translations along the axis. -/
theorem translate_axis {F : Phase d → ℂ}
    (hT : ∀ i : Fin d, 2 ≤ (i : ℕ) → ∀ (s : ℝ) z, F (z.1 + s • eb i, z.2) = F z)
    {a : Pos d} (ha : ∀ i : Fin d, (i : ℕ) < 2 → a i = 0) (z : Phase d) :
    F (z.1 + a, z.2) = F z := by
  have h : ∀ s : Finset (Fin d), F (z.1 + ∑ i ∈ s, a i • eb i, z.2) = F z := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (a i • eb i), ← add_assoc]
      rcases lt_or_ge (i : ℕ) 2 with h | h
      · rw [ha i h, zero_smul, add_zero, ih]
      · rw [← ih]
        exact hT i h (a i) (z.1 + ∑ i ∈ s, a i • eb i, z.2)
  have e : a = ∑ i, a i • eb i := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact h Finset.univ


/-! ### The momenta over one point -/

/-- The momenta `p` of the points `(x,p)` of the tube around the axis `x' = 0`. -/
def tubeP (r₀ ε : ℝ) (x : Pos (n + 2)) : Set (Pos (n + 2)) :=
  {p | |√(x 0 ^ 2 + x 1 ^ 2) - √r₀| < ε ∧ |(x 0 * p 0 + x 1 * p 1) / √(x 0 ^ 2 + x 1 ^ 2)| < ε ∧
    |√(p 0 ^ 2 + p 1 ^ 2 - (x 0 * p 0 + x 1 * p 1) ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) -
      √(FB r₀ / r₀)| < ε ∧ ∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → |p i| < ε}

theorem mem_tube_iff {r₀ ε : ℝ} {z : Phase (n + 2)} (hz : z.1 ∈ centredCell (n + 2) 6) :
    z ∈ circTube (n + 2) r₀ ε ↔ z.2 ∈ tubeP r₀ ε z.1 := by
  have h : ∀ i, near (z.1 i) = z.1 i := fun i => near_eq_self (hz i)
  simp only [circTube, tubeP, planR, planX, planP, h, mem_ofPred_eq, sum_plane]

theorem measurableSet_tube' (r₀ ε : ℝ) :
    MeasurableSet {z : Phase (n + 2) | z.1 ∈ centredCell (n + 2) 6 ∧ z.2 ∈ tubeP r₀ ε z.1} := by
  have h0 : ∀ i, Measurable fun z : Phase (n + 2) => z.1 i := fun i => by fun_prop
  simp only [tubeP, mem_ofPred_eq]
  simp only [ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (.inter ?_ (.inter ?_ ?_)))
  · have e : {z : Phase (n + 2) | z.1 ∈ centredCell (n + 2) 6} =
        ⋂ i, (fun z : Phase (n + 2) => z.1 i) ⁻¹' Ico (-6 / 2) (6 / 2) := by
      ext z; simp [centredCell]
    rw [e]
    exact .iInter fun i => h0 i measurableSet_Ico
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

/-- The tube has the symmetries of the rod. -/
theorem mem_tubeP_iff {R : Pos (n + 2) ≃ₗᵢ[ℝ] Pos (n + 2)}
    (hR : ∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → R (eb i) = eb i) (r₀ ε : ℝ) (x p : Pos (n + 2)) :
    R p ∈ tubeP r₀ ε (R x) ↔ p ∈ tubeP r₀ ε x := by
  have h1 := fix_plane hR x x
  have h2 := fix_plane hR x p
  have h3 := fix_plane hR p p
  simp only [sum_plane, ← sq] at h1 h2 h3
  simp only [tubeP, mem_ofPred_eq, h1, h2, h3]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => by rw [fix_coord hR hi]

theorem measurableSet_tubeP (r₀ ε : ℝ) (x : Pos (n + 2)) : MeasurableSet (tubeP r₀ ε x) := by
  simp only [tubeP, ofPred_and]
  refine MeasurableSet.inter ?_ (.inter ?_ (.inter ?_ ?_))
  · exact .const _
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

/-- The box around the momentum `v e₂`. -/
def boxP (ε v : ℝ) : Set (Pos (n + 2)) := {p | ∀ i, |(p - v • eb 1 : Pos (n + 2)) i| < ε}

theorem measurableSet_boxP (ε v : ℝ) : MeasurableSet (boxP (n := n) ε v) := by
  simp only [boxP, ofPred_forall]
  exact .iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)

/-- Over the point `(ρ,0)` the momenta fill two boxes. -/
theorem tubeP_axis {r₀ ε : ℝ} (hε : 0 < ε) (hε3 : ε < √(FB r₀ / r₀)) {ρ : ℝ} (hρ : 0 < ρ)
    (h : |ρ - √r₀| < ε) : tubeP (n := n) r₀ ε (ρ • eb 0) =
      boxP ε √(FB r₀ / r₀) ∪ boxP ε (-√(FB r₀ / r₀)) := by
  set v := √(FB r₀ / r₀) with hv
  have hv0 : 0 < v := hε.trans hε3
  ext p
  have c0 : (ρ • eb 0 : Pos (n + 2)) 0 = ρ := by simp
  have c1 : (ρ • eb 0 : Pos (n + 2)) 1 = 0 := by simp
  have c2 : √(ρ ^ 2 + 0 ^ 2) = ρ := by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hρ.le]
  have c3 : (ρ * p 0 + 0 * p 1) / ρ = p 0 := by field_simp; ring
  have c4 : √(p 0 ^ 2 + p 1 ^ 2 - (ρ * p 0 + 0 * p 1) ^ 2 / (ρ ^ 2 + 0 ^ 2)) = |p 1| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    field_simp
    ring
  have c5 : |(|p 1| - v)| < ε ↔ |p 1 - v| < ε ∨ |p 1 + v| < ε := by
    simp only [abs_lt]
    rcases abs_cases (p 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    · exact ⟨fun h => .inl h, fun h => h.elim id fun h => by constructor <;> linarith [h.2]⟩
    · exact ⟨fun h => .inr (by constructor <;> linarith [h.1, h.2]),
        fun h => h.elim (fun h => by constructor <;> linarith [h.1])
          fun h => by constructor <;> linarith [h.1, h.2]⟩
  simp only [tubeP, mem_ofPred_eq, c0, c1, c2, c3, c4, h, true_and, ← hv, c5, boxP, mem_union]
  have c6 : ∀ v : ℝ, (∀ i, |(p - v • eb 1 : Pos (n + 2)) i| < ε) ↔
      |p 0| < ε ∧ |p 1 - v| < ε ∧ ∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → |p i| < ε := fun v => by
    have c7 : ∀ i : Fin n, i.succ.succ ≠ (1 : Fin (n + 2)) := fun i h => by
      simpa using congrArg Fin.val h
    simp [Fin.forall_fin_succ, c7]
  rw [c6, c6, sub_neg_eq_add]
  tauto

/-- The reflection exchanges the two boxes. -/
theorem flip_mem_boxP {R : Pos (n + 2) ≃ₗᵢ[ℝ] Pos (n + 2)}
    (h1 : ∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → R (eb i) = eb i) (h2 : R (eb 0) = eb 0)
    (h3 : R (eb 1) = -eb 1) (ε v : ℝ) (p : Pos (n + 2)) :
    R p ∈ boxP ε (-v) ↔ p ∈ boxP ε v := by
  have c : R p - -v • eb 1 = R (p - v • eb 1) := by
    rw [map_sub, map_smul, h3, smul_neg, neg_smul]
  simp only [boxP, mem_ofPred_eq, c]
  generalize p - v • eb 1 = q
  have c0 := R.inner_map_map (eb 0) q
  have c1 := R.inner_map_map (eb 1) q
  rw [h2] at c0
  rw [h3] at c1
  simp only [inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul] at c0 c1
  refine forall_congr' fun i => ?_
  rcases i with ⟨_ | _ | i, hi⟩
  · exact iff_of_eq (congrArg (|·| < ε) c0)
  · have c2 : |R q 1| = |q 1| := by rw [← c1, abs_neg]
    exact iff_of_eq (congrArg (· < ε) c2)
  · rw [fix_coord h1 (by simp)]

theorem circPt_two (n : ℕ) (r₀ : ℝ) :
    circPt (n + 2) r₀ = (√r₀ • eb 0, √(FB r₀ / r₀) • eb 1) := by
  refine Prod.ext ?_ ?_
  · ext i
    by_cases hi : i = 0
    · subst hi; simp [circPt]
    · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [circPt, hi]
  · ext i
    by_cases hi : i = 1
    · subst hi; simp [circPt]
    · have : (i : ℕ) ≠ 1 := fun h => hi (Fin.ext h)
      simp [circPt, hi, this]

/-- **Normal form**: every point of the tube over the cell is the image of a point near `circPt`
under an isometry that fixes the axis and a translation along the axis. -/
theorem exists_normal_form (hd : 2 ≤ d) {r₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε < √r₀)
    (hε3 : ε < √(FB r₀ / r₀)) {z : Phase d} (hz : z.1 ∈ centredCell d 6)
    (hzT : z ∈ circTube d r₀ ε) : ∃ R : Pos d ≃ₗᵢ[ℝ] Pos d,
      (∀ i : Fin d, 2 ≤ (i : ℕ) → R (eb i) = eb i) ∧ ∃ a : Pos d,
        (∀ i : Fin d, (i : ℕ) < 2 → a i = 0) ∧ ∃ y : Phase d, z.1 = R y.1 + a ∧ z.2 = R y.2 ∧
          ‖y - circPt d r₀‖ ≤ d * ε := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  obtain ⟨R, h1, h2⟩ := exists_rotation z.1
  have hp := (mem_tube_iff hz).1 hzT
  set ρ := √(z.1 0 ^ 2 + z.1 1 ^ 2) with hρdef
  set x : Pos (n + 2) := z.1 0 • eb 0 + z.1 1 • eb 1 with hx
  have h3 : x 0 = z.1 0 := by simp [x]
  have h4 : x 1 = z.1 1 := by simp [x]
  have e1 : tubeP r₀ ε x = tubeP r₀ ε z.1 := by simp only [tubeP, h3, h4]
  have hρ1 : |ρ - √r₀| < ε := hp.1
  have hρ : 0 < ρ := by linarith [(abs_lt.1 hρ1).1]
  have ha : ∀ i : Fin (n + 2), (i : ℕ) < 2 → (z.1 - x) i = 0 := fun i hi => by
    have : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi'⟩
      · exact .inl rfl
      · exact .inr rfl
      · simp at hi
    rcases this with rfl | rfl <;> simp [h3, h4]
  -- the distance from the base point
  have hdist : ∀ p ∈ boxP ε √(FB r₀ / r₀), ‖((ρ • eb 0, p) : Phase (n + 2)) -
      circPt (n + 2) r₀‖ ≤ ((n + 2 : ℕ) : ℝ) * ε := fun p hp => by
    rw [circPt_two, Prod.mk_sub_mk, Prod.norm_mk]
    refine max_le ?_ ?_
    · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have e : ‖(eb 0 : Pos (n + 2))‖ = 1 := by simp
      rw [e, mul_one]
      refine hρ1.le.trans (le_mul_of_one_le_left hε.le ?_)
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · refine (Op.norm_le_sum_abs _).trans ?_
      calc ∑ j, |(p - √(FB r₀ / r₀) • eb 1 : Pos (n + 2)) j| ≤ ∑ _j : Fin (n + 2), ε :=
            Finset.sum_le_sum fun j _ => (hp j).le
        _ = _ := by simp
  have hq : R.symm z.2 ∈ tubeP r₀ ε (ρ • eb 0) := by
    rw [← mem_tubeP_iff h1, R.apply_symm_apply, h2, e1]
    exact hp
  rw [tubeP_axis hε hε3 hρ hρ1] at hq
  rcases hq with hq | hq
  · exact ⟨R, h1, z.1 - x, ha, (ρ • eb 0, R.symm z.2), by rw [h2, add_sub_cancel],
      (R.apply_symm_apply _).symm, hdist _ hq⟩
  · obtain ⟨R', k1, k2, k3⟩ := exists_flip n
    refine ⟨R'.trans R, fun i hi => ?_, z.1 - x, ha, (ρ • eb 0, R'.symm (R.symm z.2)), ?_, ?_,
      hdist _ ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, k1 i hi, h1 i hi]
    · rw [LinearIsometryEquiv.trans_apply, map_smul, k2, h2, add_sub_cancel]
    · rw [LinearIsometryEquiv.trans_apply, R'.apply_symm_apply, R.apply_symm_apply]
    · rwa [← flip_mem_boxP k1 k2 k3, R'.apply_symm_apply]

section fibre

variable {F : Phase (n + 2) → ℂ}
  (hR : ∀ R : Pos (n + 2) ≃ₗᵢ[ℝ] Pos (n + 2),
    (∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → R (eb i) = eb i) → ∀ z, F (R z.1, R z.2) = F z)
  (hT : ∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → ∀ (s : ℝ) z, F (z.1 + s • eb i, z.2) = F z)

include hR in
/-- The integral over the momenta does not change under the isometries. -/
theorem integral_tubeP_rotate {R : Pos (n + 2) ≃ₗᵢ[ℝ] Pos (n + 2)}
    (h : ∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → R (eb i) = eb i) (r₀ ε : ℝ) (x : Pos (n + 2)) :
    ∫ p in tubeP r₀ ε (R x), F (R x, p) = ∫ p in tubeP r₀ ε x, F (x, p) := by
  rw [← R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding]
  have e : R ⁻¹' tubeP r₀ ε (R x) = tubeP r₀ ε x := Set.ext fun p => mem_tubeP_iff h r₀ ε x p
  rw [e]
  exact integral_congr_ae (.of_forall fun p => hR R h (x, p))

include hR hT in
/-- It depends only on the distance to the axis. -/
theorem integral_tubeP_eq (r₀ ε : ℝ) (x : Pos (n + 2)) :
    ∫ p in tubeP r₀ ε x, F (x, p) =
      ∫ p in tubeP r₀ ε (√(x 0 ^ 2 + x 1 ^ 2) • eb 0),
        F (√(x 0 ^ 2 + x 1 ^ 2) • eb 0, p) := by
  obtain ⟨R, h1, h2⟩ := exists_rotation x
  rw [← integral_tubeP_rotate hR h1 r₀ ε (√(x 0 ^ 2 + x 1 ^ 2) • eb 0), h2]
  set y : Pos (n + 2) := x 0 • eb 0 + x 1 • eb 1 with hy
  have h3 : y 0 = x 0 := by simp [y]
  have h4 : y 1 = x 1 := by simp [y]
  have e1 : tubeP r₀ ε y = tubeP r₀ ε x := by simp only [tubeP, h3, h4]
  rw [e1]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h5 := translate_axis hT (a := x - y) (fun i hi => ?_) (y, p)
  · simpa using h5
  · have : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi'⟩
      · exact .inl rfl
      · exact .inr rfl
      · simp at hi
    rcases this with rfl | rfl <;> simp [h3, h4]

include hR in
/-- At a point of the first axis: two boxes, one for each direction of rotation. -/
theorem integral_tubeP_axis (hF : Continuous F) {r₀ ε : ℝ} (hε : 0 < ε)
    (hε3 : ε < √(FB r₀ / r₀)) {ρ : ℝ} (hρ : 0 < ρ) (h : |ρ - √r₀| < ε) :
    ∫ p in tubeP r₀ ε (ρ • eb 0), F (ρ • eb 0, p) =
      2 * ∫ q in {q : Pos (n + 2) | ∀ i, |q i| < ε},
        F (ρ • eb 0, q + √(FB r₀ / r₀) • eb 1) := by
  set v := √(FB r₀ / r₀) with hv
  have hb0 : IsCompact (WithLp.toLp 2 '' (univ.pi fun _ : Fin (n + 2) => Icc (-ε) ε)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have hcF : Continuous fun p => F (ρ • eb 0, p) := hF.comp (by fun_prop)
  have hbi : ∀ v, IntegrableOn (fun p => F (ρ • eb 0, p)) (boxP ε v) := fun v => by
    refine (hcF.continuousOn.integrableOn_compact
      (hb0.image (f := fun q => q + v • eb 1) (by fun_prop))).mono_set fun p hp => ?_
    exact ⟨p - v • eb 1, ⟨(p - v • eb 1).ofLp, fun i _ => abs_le.1 (hp i).le, rfl⟩,
      sub_add_cancel _ _⟩
  have hv0 : 0 < v := hε.trans hε3
  have hdis : Disjoint (boxP (n := n) ε v) (boxP ε (-v)) := by
    rw [Set.disjoint_left]
    intro p h1 h2
    have h3 := abs_lt.1 (h1 1)
    have h4 := abs_lt.1 (h2 1)
    simp at h3 h4
    linarith
  have h5 : ∫ p in boxP ε v, F (ρ • eb 0, p) =
      ∫ q in {q : Pos (n + 2) | ∀ i, |q i| < ε}, F (ρ • eb 0, q + v • eb 1) := by
    rw [← (measurePreserving_add_right volume (v • eb 1)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _)]
    congr 2
    ext q; simp [boxP]
  have h6 : ∫ p in boxP ε (-v), F (ρ • eb 0, p) = ∫ p in boxP ε v, F (ρ • eb 0, p) := by
    obtain ⟨R, h1, h2, h3⟩ := exists_flip n
    rw [← R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding]
    have e : R ⁻¹' boxP ε (-v) = boxP ε v := Set.ext fun p => flip_mem_boxP h1 h2 h3 ε v p
    rw [e]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have := hR R h1 (ρ • eb 0, p)
    simpa [h2] using this
  rw [tubeP_axis hε hε3 hρ h, setIntegral_union hdis (measurableSet_boxP _ _) (hbi _) (hbi _), h6,
    h5]
  ring

end fibre


/-- The integral over the section. -/
theorem integral_section {F : Phase (n + 2) → ℂ} (hF : Continuous F) (r₀ ε : ℝ) :
    ∫ σ in {σ : Fin (n + 2 + 1) → ℝ | ‖σ‖ < ε}, ((√r₀ + σ 0 : ℝ) : ℂ) *
        F (circPt (n + 2) r₀ + secL (n + 2) σ) =
      ∫ s in Ioo (-ε) ε, ((√r₀ + s : ℝ) : ℂ) * ∫ q in {q : Pos (n + 2) | ∀ i, |q i| < ε},
        F ((√r₀ + s) • eb 0, q + √(FB r₀ / r₀) • eb 1) := by
  rcases le_or_gt ε 0 with h | hε
  · have e : {σ : Fin (n + 2 + 1) → ℝ | ‖σ‖ < ε} = ∅ := by
      ext σ; simpa using h.trans (norm_nonneg σ)
    rw [e, Ioo_eq_empty (by linarith)]; simp
  set v := √(FB r₀ / r₀) with hv
  set box : Set (Fin (n + 2) → ℝ) := univ.pi fun _ => Ioo (-ε) ε with hbox
  let f : ℝ × (Fin (n + 2) → ℝ) → ℂ := fun y => ((√r₀ + y.1 : ℝ) : ℂ) *
    F ((√r₀ + y.1) • eb 0, WithLp.toLp 2 y.2 + v • eb 1)
  have hf : Continuous f := by
    refine Continuous.mul (by fun_prop) (hF.comp ?_)
    exact Continuous.prodMk (by fun_prop)
      (((PiLp.continuous_toLp 2 _).comp continuous_snd).add continuous_const)
  have hK : IntegrableOn f (Ioo (-ε) ε ×ˢ box) (volume.prod volume) := by
    refine (hf.continuousOn.integrableOn_compact ((isCompact_Icc (a := -ε) (b := ε)).prod
      (isCompact_univ_pi fun _ : Fin (n + 2) => isCompact_Icc (a := -ε) (b := ε)))).mono_set ?_
    exact prod_mono Ioo_subset_Icc_self (pi_mono fun _ _ => Ioo_subset_Icc_self)
  have h1 : ∫ σ in {σ : Fin (n + 2 + 1) → ℝ | ‖σ‖ < ε}, ((√r₀ + σ 0 : ℝ) : ℂ) *
        F (circPt (n + 2) r₀ + secL (n + 2) σ) = ∫ y in Ioo (-ε) ε ×ˢ box, f y := by
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2 + 1) => ℝ)
      0).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
    have e : {σ : Fin (n + 2 + 1) → ℝ | ‖σ‖ < ε} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2 + 1) => ℝ) 0) ⁻¹'
          (Ioo (-ε) ε ×ˢ box) := by
      ext σ
      rw [mem_ofPred_eq, pi_norm_lt_iff hε, Fin.forall_fin_succ, mem_preimage, mem_prod, hbox,
        mem_univ_pi]
      simp only [Real.norm_eq_abs, abs_lt]
      rfl
    rw [e]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have e2 : circPt (n + 2) r₀ + secL (n + 2) σ = ((√r₀ + σ 0) • eb 0,
        WithLp.toLp 2 (fun i : Fin (n + 2) => σ i.succ) + v • eb 1) := by
      refine Prod.ext ?_ ?_
      · ext i
        by_cases hi : i = 0
        · subst hi; simp [circPt, secL]
        · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
          simp [circPt, secL, hi]
      · ext i
        by_cases hi : i = 1
        · subst hi; simp [circPt, secL, hv, add_comm]
        · have : (i : ℕ) ≠ 1 := fun h => hi (Fin.ext h)
          simp [circPt, secL, hi, this]
    change ((√r₀ + σ 0 : ℝ) : ℂ) * F (circPt (n + 2) r₀ + secL (n + 2) σ) = _
    rw [e2]
    rfl
  rw [h1, Measure.volume_eq_prod, setIntegral_prod _ hK]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [f]
  rw [integral_const_mul]
  congr 1
  rw [← (PiLp.volume_preserving_ofLp (Fin (n + 2))).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin (n + 2) → ℝ)).symm.measurableEmbedding]
  congr 2
  ext q; simp [hbox, abs_lt]

end NextOrder.Fourth.Rods.R10

namespace NextOrder.Fourth.Rods

open R10

variable {d : ℕ}

/-- T8a.  Polar coordinates around the axis, for a function with the symmetries.  The factor `2`:
the two directions of rotation. -/
theorem integral_circTube (hd : 2 ≤ d) {r₀ ε : ℝ} (h0 : 0 < r₀) (hε : 0 < ε) (hε1 : ε < √r₀ / 2)
    (hε2 : √r₀ + ε < 3) (hε3 : ε < √(FB r₀ / r₀)) {F : Phase d → ℂ} (hF : Continuous F)
    (hR : ∀ R : Pos d ≃ₗᵢ[ℝ] Pos d, (∀ i : Fin d, 2 ≤ (i : ℕ) → R (eb i) = eb i) →
      ∀ z, F (R z.1, R z.2) = F z)
    (hT : ∀ i : Fin d, 2 ≤ (i : ℕ) → ∀ (s : ℝ) z, F (z.1 + s • eb i, z.2) = F z) :
    ∫ z in (centredCell d 6 ×ˢ univ) ∩ circTube d r₀ ε, F z =
      ((2 * (2 * Real.pi) * 6 ^ (d - 2) : ℝ) : ℂ) *
        ∫ σ in {σ : Fin (d + 1) → ℝ | ‖σ‖ < ε}, ((√r₀ + σ 0 : ℝ) : ℂ) *
          F (circPt d r₀ + secL d σ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hs0 : 0 < √r₀ := Real.sqrt_pos.2 h0
  have hcell : MeasurableSet (centredCell (n + 2) 6) := by
    have e : centredCell (n + 2) 6 =
        ⋂ i, (fun x : Pos (n + 2) => x i) ⁻¹' Ico (-6 / 2) (6 / 2) := by
      ext z; simp [centredCell]
    rw [e]
    exact .iInter fun i => (by fun_prop : Measurable fun x : Pos (n + 2) => x i) measurableSet_Ico
  let G : ℝ → ℂ := fun ρ => ∫ q in {q : Pos (n + 2) | ∀ i, |q i| < ε},
    F (ρ • eb 0, q + √(FB r₀ / r₀) • eb 1)
  let k : ℝ → ℂ := fun ρ => ∫ p in tubeP r₀ ε (ρ • eb 0), F (ρ • eb 0, p)
  have eS : (centredCell (n + 2) 6 ×ˢ univ) ∩ circTube (n + 2) r₀ ε =
      {z | z.1 ∈ centredCell (n + 2) 6 ∧ z.2 ∈ tubeP r₀ ε z.1} := by
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
    exact and_congr_right fun h => mem_tube_iff h
  have hi := integrableOn_tube (r₀ := r₀) hε hF (isBounded_centredCell (n + 2) 6)
  -- Fubini
  have h1 : ∫ z in (centredCell (n + 2) 6 ×ˢ univ) ∩ circTube (n + 2) r₀ ε, F z =
      ∫ x in centredCell (n + 2) 6, k √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [eS] at hi ⊢
    have hm := measurableSet_tube' (n := n) r₀ ε
    rw [← integral_indicator hm, Measure.volume_eq_prod, integral_prod _
      ((integrable_indicator_iff hm).2 hi), ← integral_indicator hcell]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ centredCell (n + 2) 6
    · simp only [indicator_of_mem hx, k]
      rw [← integral_tubeP_eq hR hT, ← integral_indicator (measurableSet_tubeP r₀ ε x)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      by_cases hp : p ∈ tubeP r₀ ε x
      · rw [indicator_of_mem hp]
        exact indicator_of_mem (s := {z : Phase (n + 2) | z.1 ∈ centredCell (n + 2) 6 ∧
          z.2 ∈ tubeP r₀ ε z.1}) (a := (x, p)) ⟨hx, hp⟩ F
      · rw [indicator_of_notMem hp]
        exact indicator_of_notMem (fun h : (x, p) ∈ {z : Phase (n + 2) | _} => hp h.2) F
    · rw [indicator_of_notMem hx]
      refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
      exact indicator_of_notMem (fun h : (x, p) ∈ {z : Phase (n + 2) | _} => hx h.1) F
  -- the fibre is empty if the distance to the axis is wrong
  have hk : ∀ ρ, 0 < ρ → ε ≤ |ρ - √r₀| → k ρ = 0 := fun ρ hρ h => by
    have e : tubeP r₀ ε (ρ • eb 0 : Pos (n + 2)) = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => h.not_gt ?_
      have h2 := hp.1
      have e1 : (ρ • eb 0 : Pos (n + 2)) 0 = ρ := by simp
      have e2 : (ρ • eb 0 : Pos (n + 2)) 1 = 0 := by simp
      rwa [e1, e2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hρ.le] at h2
    simp only [k, e, setIntegral_empty]
  have h2 : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * k ρ =
      2 * ∫ s in Ioo (-ε) ε, ((√r₀ + s : ℝ) : ℂ) * G (√r₀ + s) := by
    have hsub : Ioo (√r₀ - ε) (√r₀ + ε) ⊆ Ioi 0 := fun ρ hρ => by
      have := hρ.1
      rw [mem_Ioi]; linarith
    have hz : ∀ ρ ∈ Ioi (0 : ℝ) \ Ioo (√r₀ - ε) (√r₀ + ε), (ρ : ℂ) * k ρ = 0 := fun ρ hρ => by
      rw [hk ρ hρ.1, mul_zero]
      by_contra hcon
      have := abs_lt.1 (not_le.1 hcon)
      exact hρ.2 ⟨by linarith, by linarith⟩
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hz,
      ← (measurePreserving_add_left volume √r₀).setIntegral_preimage_emb
      (measurableEmbedding_addLeft _), ← integral_const_mul]
    have e : (fun s => √r₀ + s) ⁻¹' Ioo (√r₀ - ε) (√r₀ + ε) = Ioo (-ε) ε := by
      ext s; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h3 : |√r₀ + s - √r₀| < ε := by rw [add_sub_cancel_left]; exact abs_lt.2 hs
    have h4 : 0 < √r₀ + s := by linarith [hs.1]
    simp only [k, integral_tubeP_axis hR hF hε hε3 h4 h3, G]
    ring
  rw [h1, integral_cell_radial n k fun ρ hρ => hk ρ (by linarith) ?_, h2, integral_section hF]
  · rw [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [abs_of_nonneg (by linarith)]; linarith

end NextOrder.Fourth.Rods
