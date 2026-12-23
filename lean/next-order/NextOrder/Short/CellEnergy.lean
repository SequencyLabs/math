module

public import NextOrder.Short.Defs
public import NextOrder.Locality.Nodes
public import NextOrder.Stub.O1
public import NextOrder.Stub.T3

/-!
# The energy per cell

Node P24 of `notes/plan/PACKETS.md`.  `Q` is a bounded cell of a lattice, and `U` is invariant.

* `Cell.setIntegral_translate`, `Cell.integral_fderiv_eq_zero`: the integral over the cell of an
  invariant function does not change under translations, so `∫_Q ∂_e F = 0`;
* `Cell.cell_ibp`: `∫_Q ΔU n(U) = -∫_Q |∇U|² n'(U)`, where `n = dos d`;
* `Cell.continuous_dens`: the densities are continuous functions of `x`;
* `energy_cell`: the energy per cell, with the coefficient `β_d = (d-2)/(3d)` of the gradient term.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder

variable {d : ℕ}

namespace Op

namespace Cell

/-! ## Invariant functions and translations of the cell -/

section Tiling

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q Q' : Set (Pos d)} {F : Pos d → ℝ}

/-- A translate of a cell is a cell. -/
theorem isTiling_translate (hQ : IsTiling v Q) (y : Pos d) : IsTiling v {x | x + y ∈ Q} where
  measurableSet := measurable_add_const y hQ.measurableSet
  existsUnique x := by simpa only [mem_ofPred_eq, add_right_comm] using hQ.existsUnique (x + y)
  finite := hQ.finite

/-- Integrals of real invariant functions do not depend on the cell. -/
theorem setIntegral_eq (hQ : IsTiling v Q) (hQ' : IsTiling v Q')
    (hF : ∀ a x, F (x + v a) = F x) (hi : IntegrableOn F Q) (hi' : IntegrableOn F Q') :
    ∫ x in Q, F x = ∫ x in Q', F x := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi',
    hQ.setLIntegral_eq hQ' fun a x => by rw [hF],
    hQ.setLIntegral_eq hQ' (F := fun x => ENNReal.ofReal (-F x)) fun a x => by rw [hF]]

theorem integrableOn_of_isBounded (hF : Continuous F) (hQ : Bornology.IsBounded Q) :
    IntegrableOn F Q :=
  (hF.continuousOn.integrableOn_compact hQ.isCompact_closure).mono_set subset_closure

theorem isBounded_preimage_add (hQ : Bornology.IsBounded Q) (y : Pos d) :
    Bornology.IsBounded {x | x + y ∈ Q} := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hQ
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R + ‖y‖, fun x hx => ?_⟩
  have h1 := hR hx
  rw [mem_closedBall_zero_iff] at h1 ⊢
  calc ‖x‖ = ‖x + y - y‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ R + ‖y‖ := by gcongr

/-- `∫_Q F(x + y) dx = ∫_Q F(x) dx` for continuous invariant `F`. -/
theorem setIntegral_translate (hQ : IsTiling v Q) (hQb : Bornology.IsBounded Q)
    (hF : ∀ a x, F (x + v a) = F x) (hc : Continuous F) (y : Pos d) :
    ∫ x in Q, F (x + y) = ∫ x in Q, F x := by
  have h1 := (measurePreserving_add_right (volume : Measure (Pos d)) y).setIntegral_preimage_emb
    (measurableEmbedding_addRight y) F {x | x + -y ∈ Q}
  have e : (fun x => x + y) ⁻¹' {x | x + -y ∈ Q} = Q := by
    ext x; simp only [mem_preimage, mem_ofPred_eq, add_neg_cancel_right]
  rw [e] at h1
  rw [h1]
  exact setIntegral_eq (isTiling_translate hQ (-y)) hQ hF
    (integrableOn_of_isBounded hc (isBounded_preimage_add hQb _)) (integrableOn_of_isBounded hc hQb)

/-- `∫_Q ∂_e F = 0` for invariant `C¹` functions. -/
theorem integral_fderiv_eq_zero (hQ : IsTiling v Q) (hQb : Bornology.IsBounded Q)
    (hF : ∀ a x, F (x + v a) = F x) (hc : ContDiff ℝ 1 F) (e : Pos d) :
    ∫ x in Q, fderiv ℝ F x e = 0 := by
  have hc' : Continuous fun x => fderiv ℝ F x e :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hK : IsCompact ((fun p : ℝ × Pos d => p.2 + p.1 • e) '' (Icc (-1) 1 ×ˢ closure Q)) :=
    (isCompact_Icc.prod hQb.isCompact_closure).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc'.continuousOn
  have hfin : IsFiniteMeasure ((volume : Measure (Pos d)).restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQb.measure_lt_top⟩
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Pos d)).restrict Q) (F := fun (t : ℝ) x => F (x + t • e))
    (F' := fun t x => fderiv ℝ F (x + t • e) e) (x₀ := 0) (bound := fun _ => M)
    (s := Icc (-1) 1) (Icc_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun t => (hc.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (by simpa [IntegrableOn] using integrableOn_of_isBounded hc.continuous hQb)
    (hc'.comp (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' hQ.measurableSet).2 (.of_forall fun x hx t ht =>
      hM _ ⟨(t, x), ⟨ht, subset_closure hx⟩, rfl⟩))
    (integrable_const M) (.of_forall fun x t _ => by
      have h2 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add x
      exact ((hc.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h2)).2
  simp only [setIntegral_translate hQ hQb hF hc.continuous, zero_smul, add_zero] at h1
  exact h1.unique (hasDerivAt_const _ _)

end Tiling

/-! ## The density of states -/

theorem hasDerivAt_dos {w : ℝ} (hw : 0 < w) : HasDerivAt (dos d) (dos' d w) w := by
  have h := (Real.hasDerivAt_rpow_const (x := w) (p := (d / 2 - 1 : ℝ)) (.inl hw.ne')).const_mul
    ((d : ℝ) / 2 * volB d)
  refine h.congr_deriv ?_
  rw [dos', show (d / 2 - 2 : ℝ) = d / 2 - 1 - 1 by ring]; ring

theorem continuous_dos_comp {U : Pos d → ℝ} (hU : Continuous U) (h0 : ∀ x, 0 < U x) :
    Continuous fun x => dos d (U x) :=
  continuous_const.mul (hU.rpow_const fun x => .inl (h0 x).ne')

theorem continuous_dos'_comp {U : Pos d → ℝ} (hU : Continuous U) (h0 : ∀ x, 0 < U x) :
    Continuous fun x => dos' d (U x) :=
  continuous_const.mul (hU.rpow_const fun x => .inl (h0 x).ne')

/-- The coefficient `β_d = (d-2)/(3d)`. -/
theorem coefficient (hd : 1 ≤ d) (w g2 : ℝ) :
    g2 * dos' d w / 6 - g2 / 12 * dos' d w =
      expectedCoeff d * (d ^ 2 / 16 * volB d * w ^ (d / 2 - 2 : ℝ) * g2) := by
  have : (d : ℝ) ≠ 0 := by positivity
  unfold dos' expectedCoeff
  field_simp
  ring

/-! ## Integration by parts over the cell -/

theorem sum_pd_sq (U : Pos d → ℝ) (x : Pos d) : ∑ j, pd j U x ^ 2 = ‖gradient U x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [gradient_coord, Real.norm_eq_abs, sq_abs]

theorem contDiff_pd {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (j : Fin d) : ContDiff ℝ ∞ (pd j U) :=
  (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem continuous_lapl {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) : Continuous (lapl U) :=
  continuous_finsetSum _ fun j _ => (contDiff_pd (contDiff_pd hU j) j).continuous

/-- `∫_Q ΔU n(U) = -∫_Q |∇U|² n'(U)`. -/
theorem cell_ibp {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    (hQ : IsTiling v Q) (hQb : Bornology.IsBounded Q) {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U)
    (h0 : ∀ x, 0 < U x) (hp : ∀ a x, U (x + v a) = U x) :
    ∫ x in Q, lapl U x * dos d (U x) = -∫ x in Q, ‖gradient U x‖ ^ 2 * dos' d (U x) := by
  have hpd : ∀ (j : Fin d) a x, pd j U (x + v a) = pd j U x := fun j a x => by
    have h1 : fderiv ℝ U (x + v a) = fderiv ℝ U x := by
      rw [← fderiv_comp_add_right]
      congr 1; funext y; exact hp a y
    simp only [pd, h1]
  have hn : ContDiff ℝ ∞ fun x => dos d (U x) :=
    contDiff_const.mul (hU.rpow_const_of_ne fun x => (h0 x).ne')
  have h1 : ∀ j x, fderiv ℝ (fun x => pd j U x * dos d (U x)) x (eb j) =
      pd j (pd j U) x * dos d (U x) + pd j U x ^ 2 * dos' d (U x) := fun j x => by
    have h2 := (((contDiff_pd hU j).differentiable (by simp)) x).hasFDerivAt
    have h3 := (hasDerivAt_dos (d := d) (h0 x)).comp_hasFDerivAt x
      ((hU.differentiable (by simp)) x).hasFDerivAt
    have h4 : HasFDerivAt (fun x => pd j U x * dos d (U x)) _ x := h2.mul h3
    rw [h4.fderiv]
    change pd j U x * (dos' d (U x) * pd j U x) + dos d (U x) * pd j (pd j U) x = _
    ring
  have hc1 : ∀ j, Continuous fun x => pd j (pd j U) x * dos d (U x) := fun j =>
    (contDiff_pd (contDiff_pd hU j) j).continuous.mul hn.continuous
  have hc2 : ∀ j, Continuous fun x => pd j U x ^ 2 * dos' d (U x) := fun j =>
    ((contDiff_pd hU j).continuous.pow 2).mul (continuous_dos'_comp hU.continuous h0)
  have h2 : ∀ j, ∫ x in Q, pd j (pd j U) x * dos d (U x) =
      -∫ x in Q, pd j U x ^ 2 * dos' d (U x) := fun j => by
    have h3 := integral_fderiv_eq_zero hQ hQb (F := fun x => pd j U x * dos d (U x))
      (fun a x => by rw [hpd, hp]) (((contDiff_pd hU j).mul hn).of_le (by simp)) (eb j)
    simp only [h1] at h3
    rw [integral_add (integrableOn_of_isBounded (hc1 j) hQb)
      (integrableOn_of_isBounded (hc2 j) hQb)] at h3
    linarith
  simp only [lapl, ← sum_pd_sq, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => integrableOn_of_isBounded (hc1 j) hQb,
    integral_finsetSum _ fun j _ => integrableOn_of_isBounded (hc2 j) hQb,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => h2 j

/-- The densities are continuous. -/
theorem continuous_dens (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (f : ℝ → ℝ) :
    Continuous (dens h m U χ f) := by
  have h1 : Continuous fun x => pt h x χ := Kinetic.continuous_shift _
  exact Complex.continuous_re.comp (h1.inner ((fcal f (hamh h m U)).continuous.comp h1))

end Cell

/-! ## The energy per cell -/

section
variable {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {k : ℝ → ℝ}

/-- P24, (F2) per cell. -/
theorem energy_cell (hF : IsFrame B K v₀ t₀ m χ k) (hd : 1 ≤ d) {A : Type} [AddCommGroup A]
    [Countable A] {v : A →+ Pos d} {Q : Set (Pos d)} (hQ : IsTiling v Q)
    (hQb : Bornology.IsBounded Q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ U, IsPot B K v₀ U → (∀ a x, U (x + v a) = U x) → ∀ h, 0 < h → h ≤ 1 →
      |(∫ x in Q, eneSm k m χ U h x) + (∫ x in Q, 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ))
        - h ^ 2 * (expectedCoeff d *
            (∫ x in Q, d ^ 2 / 16 * volB d * U x ^ (d / 2 - 2 : ℝ) * ‖gradient U x‖ ^ 2) +
          vSm k / 2 * ∫ x in Q, d / 2 * volB d * U x ^ (d / 2 - 1 : ℝ))| ≤ C * h ^ (5 / 2 : ℝ) := by
  obtain ⟨C, hC, hE⟩ := energy_density_formula hF hd
  refine ⟨C * volume.real Q, by positivity, fun U hU hp h hh hh1 => ?_⟩
  have h0 : ∀ x, 0 < U x := fun x => hF.hv.trans_le (hU.lower x)
  have hs := hU.cb.smooth
  have cE : Continuous (eneSm k m χ U h) :=
    continuous_const.mul (continuous_const.mul (Cell.continuous_dens _ _ _ _ _))
  have cG : Continuous fun x => ‖gradient U x‖ ^ 2 := by
    simp only [Op.norm_gradient]
    exact (hs.continuous_fderiv (by simp)).norm.pow 2
  have c1 : Continuous fun x => 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ) :=
    continuous_const.mul (hs.continuous.rpow_const fun x => .inl (h0 x).ne')
  have c2 := Cell.continuous_dos_comp (d := d) hs.continuous h0
  have c3 : Continuous fun x => lapl U x * dos d (U x) := (Cell.continuous_lapl hs).mul c2
  have c4 : Continuous fun x => ‖gradient U x‖ ^ 2 * dos' d (U x) :=
    cG.mul (Cell.continuous_dos'_comp hs.continuous h0)
  have iE := Cell.integrableOn_of_isBounded cE hQb
  have i1 := Cell.integrableOn_of_isBounded c1 hQb
  have i2 := Cell.integrableOn_of_isBounded c2 hQb
  have i3 := Cell.integrableOn_of_isBounded c3 hQb
  have i4 := Cell.integrableOn_of_isBounded c4 hQb
  -- the integral of the pointwise error
  let D : Pos d → ℝ := fun x => eneSm k m χ U h x + 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ) -
    h ^ 2 * (vSm k / 2 * dos d (U x) - 1 / 6 * (lapl U x * dos d (U x)) -
      1 / 12 * (‖gradient U x‖ ^ 2 * dos' d (U x)))
  have hD : ∀ x ∈ Q, ‖D x‖ ≤ C * h ^ (5 / 2 : ℝ) := fun x _ => by
    refine le_of_eq_of_le (congrArg abs ?_) (hE U hU h hh hh1 x)
    simp only [D]; ring
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) hQb.measure_lt_top hD
  have h2 : ∫ x in Q, D x = (∫ x in Q, eneSm k m χ U h x) +
      (∫ x in Q, 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ)) -
      h ^ 2 * (vSm k / 2 * (∫ x in Q, dos d (U x)) - 1 / 6 * (∫ x in Q, lapl U x * dos d (U x)) -
        1 / 12 * ∫ x in Q, ‖gradient U x‖ ^ 2 * dos' d (U x)) := by
    have i5 : IntegrableOn (fun x => vSm k / 2 * dos d (U x) -
        1 / 6 * (lapl U x * dos d (U x))) Q := (i2.const_mul _).sub (i3.const_mul _)
    have i6 : IntegrableOn (fun x => vSm k / 2 * dos d (U x) - 1 / 6 * (lapl U x * dos d (U x)) -
        1 / 12 * (‖gradient U x‖ ^ 2 * dos' d (U x))) Q := i5.sub (i4.const_mul _)
    have i7 : IntegrableOn (fun x => eneSm k m χ U h x +
        2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ)) Q := iE.add i1
    simp only [D]
    rw [integral_sub i7 (i6.const_mul _), integral_add iE i1, integral_const_mul (h ^ 2),
      integral_sub i5 (i4.const_mul _), integral_sub (i2.const_mul _) (i3.const_mul _)]
    simp only [integral_const_mul]
  have h3 : expectedCoeff d *
      (∫ x in Q, d ^ 2 / 16 * volB d * U x ^ (d / 2 - 2 : ℝ) * ‖gradient U x‖ ^ 2) =
      1 / 12 * ∫ x in Q, ‖gradient U x‖ ^ 2 * dos' d (U x) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← Cell.coefficient hd]; ring
  have h4 : ∫ x in Q, d / 2 * volB d * U x ^ (d / 2 - 1 : ℝ) = ∫ x in Q, dos d (U x) := rfl
  rw [h2, Cell.cell_ibp hQ hQb hs h0 hp, Real.norm_eq_abs] at h1
  rw [h3, h4]
  refine le_of_eq_of_le (congrArg abs ?_) (h1.trans_eq (by ring))
  ring

end

end Op

end NextOrder
