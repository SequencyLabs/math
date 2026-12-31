import Results.Exchange.Defs
import D69N.Route.Newton

/-! Coordinates along the axis of the two nuclei, and the integrals over them (part of
package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

/-- The coordinates: `z.1` along the axis, `z.2` across. -/
abbrev Cyl := ℝ × EuclideanSpace ℝ (Fin 2)

/-- Cylindrical coordinates with origin `c` and axis `e`; the other nucleus is `c + a e`. -/
theorem exists_frame (c e : E3) (he : ‖e‖ = 1) (a : ℝ) :
    ∃ φ : Cyl → E3, MeasurePreserving φ volume volume ∧
      (∀ z, ‖φ z - c‖ = √(z.1 ^ 2 + ‖z.2‖ ^ 2)) ∧
      (∀ z, ‖φ z - (c + a • e)‖ = √((a - z.1) ^ 2 + ‖z.2‖ ^ 2)) ∧
      (∀ z, inner ℝ (φ z - c) e = z.1) ∧
      (∀ z, ‖perp c e (φ z)‖ = ‖z.2‖) ∧
      (∀ z z', ‖perp c e (φ z) - perp c e (φ z')‖ = ‖z.2 - z'.2‖) := by
  set e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  have hon : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => e) := by
    refine ⟨fun _ => he, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨B, hB⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  set R : E3 ≃ₗᵢ[ℝ] E3 := B.repr.symm with hR
  have Re : R e0 = e := by
    rw [hR, he0, B.repr_symm_single]
    exact hB 0 rfl
  set w : Cyl → E3 := fun z => K8.split.symm z with hw
  set φ : Cyl → E3 := fun z => c + R (w z) with hφ
  have hsp : ∀ z, K8.split (w z) = z := fun z => K8.split.apply_symm_apply z
  have hnorm : ∀ z, ‖w z‖ ^ 2 = z.1 ^ 2 + ‖z.2‖ ^ 2 := fun z => by
    rw [K8.norm_sq_eq_split, hsp]
  have hfst : ∀ z, w z 0 = z.1 := fun z => by
    rw [← K8.split_fst, hsp]
  have hin : ∀ z, inner ℝ (R (w z)) e = z.1 := by
    intro z
    rw [← Re, R.inner_map_map, he0, EuclideanSpace.inner_single_right]
    simp [hfst]
  have hsub : ∀ z, φ z - c = R (w z) := fun z => by simp [hφ]
  have hperp : ∀ z, perp c e (φ z) = R (w z - z.1 • e0) := by
    intro z
    rw [perp, hsub, hin, map_sub, map_smul, Re]
  have hsnd : ∀ v : E3, ‖v‖ ^ 2 = v 0 ^ 2 + ‖(K8.split v).2‖ ^ 2 := fun v => by
    rw [K8.norm_sq_eq_split, K8.split_fst]
  have hsnd2 : ∀ z z' : Cyl, ‖(w z - z.1 • e0) - (w z' - z'.1 • e0)‖ = ‖z.2 - z'.2‖ := by
    intro z z'
    set v := (w z - z.1 • e0) - (w z' - z'.1 • e0) with hv
    have v0 : v 0 = 0 := by
      simp [hv, he0, hfst]
    have v2 : (K8.split v).2 = z.2 - z'.2 := by
      have h1 : (K8.split v).2 = (K8.split (w z)).2 - (K8.split (w z')).2 := by
        ext i
        have : ∀ u : E3, (K8.split u).2 i = u i.succ := fun u => rfl
        rw [PiLp.sub_apply, this, this, this]
        simp [hv, he0, Fin.succ_ne_zero]
      rw [h1, hsp, hsp]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hsnd, v0, v2]; ring
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurePreserving_add_left volume c).comp
      (R.measurePreserving.comp (K8.measurePreserving_split.symm K8.split))
  · intro z
    rw [hsub, R.norm_map, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
  · intro z
    have h1 : φ z - (c + a • e) = R (w z - a • e0) := by
      rw [map_sub, map_smul, Re, hφ]; module
    rw [h1, R.norm_map, norm_sub_rev, he0]
    have h2 := K8.norm_axis_sub_sq a (w z)
    rw [hsp] at h2
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  · intro z
    rw [hsub, hin]
  · intro z
    rw [hperp, R.norm_map]
    have h := hsnd2 z 0
    have w0 : w 0 = 0 := by
      have hn := hnorm 0
      simp only [Prod.fst_zero, Prod.snd_zero, norm_zero] at hn
      have : ‖w 0‖ ^ 2 = 0 := by rw [hn]; ring
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    rw [w0] at h
    simpa using h
  · intro z z'
    rw [hperp, hperp, ← map_sub, R.norm_map, hsnd2]

/-- An integral over space in the coordinates. -/
theorem lintegral_frame {φ : Cyl → E3} (hφ : MeasurePreserving φ volume volume)
    {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ l, ∫⁻ ρ, F (φ (l, ρ)) := by
  rw [← hφ.lintegral_comp hF, Measure.volume_eq_prod,
    lintegral_prod _ (show AEMeasurable (fun z => F (φ z)) _ from
      (hF.comp hφ.measurable).aemeasurable)]

/-- The integral over two points, one of which is within a window of width four of the other. -/
theorem pair_le (F : Cyl → Cyl → ℝ≥0∞) (Q : Cyl → ℝ≥0∞)
    (h0 : ∀ z z' : Cyl, 2 < |z'.1 - z.1| → F z z' = 0)
    (hQ : ∀ (z : Cyl) (l' : ℝ), |l' - z.1| ≤ 2 → ∫⁻ ρ', F z (l', ρ') ≤ Q z) :
    ∫⁻ l, ∫⁻ ρ, ∫⁻ l', ∫⁻ ρ', F (l, ρ) (l', ρ') ≤ ∫⁻ l, ∫⁻ ρ, 4 * Q (l, ρ) := by
  refine lintegral_mono fun l => lintegral_mono fun ρ => ?_
  have h1 : ∀ l', ∫⁻ ρ', F (l, ρ) (l', ρ')
      ≤ (Icc (l - 2) (l + 2)).indicator (fun _ => Q (l, ρ)) l' := by
    intro l'
    by_cases h : l' ∈ Icc (l - 2) (l + 2)
    · rw [indicator_of_mem h]
      exact hQ (l, ρ) l' (abs_le.2 ⟨by have := h.1; simp; linarith,
        by have := h.2; simp; linarith⟩)
    · rw [indicator_of_notMem h]
      have : ∀ ρ', F (l, ρ) (l', ρ') = 0 := by
        intro ρ'
        refine h0 _ _ (lt_of_not_ge fun hc => h ?_)
        obtain ⟨a1, a2⟩ := abs_le.1 hc
        simp only at a1 a2
        exact ⟨by linarith, by linarith⟩
      simp [this]
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
  congr 1
  rw [show l + 2 - (l - 2) = 4 by ring]
  norm_num

/-- The integral of a product of functions of one point each. -/
theorem lintegral_pi_prod : ∀ (m : ℕ) (g : Fin m → E3 → ℝ≥0∞), (∀ k, Measurable (g k)) →
    ∫⁻ y : Fin m → E3, ∏ k, g k (y k) = ∏ k, ∫⁻ z, g k z
  | 0, g, _ => by
    simp [volume_pi]
  | m + 1, g, hg => by
    have e := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0
    have hm : Measurable (fun w : E3 × (Fin m → E3) => g 0 w.1 * ∏ k, g k.succ (w.2 k)) := by
      fun_prop
    have h1 : ∀ y : Fin (m + 1) → E3, ∏ k, g k (y k)
        = (fun w : E3 × (Fin m → E3) => g 0 w.1 * ∏ k, g k.succ (w.2 k))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0 y) := by
      intro y
      rw [Fin.prod_univ_succ]
      rfl
    rw [lintegral_congr h1, e.lintegral_comp hm, Measure.volume_eq_prod,
      lintegral_prod_mul (f := g 0) (g := fun y : Fin m → E3 => ∏ k, g k.succ (y k))
        (hg 0).aemeasurable (Finset.measurable_prod _ fun k _ =>
          (hg k.succ).comp (measurable_pi_apply k)).aemeasurable,
      lintegral_pi_prod m _ fun k => hg k.succ, Fin.prod_univ_succ]

/-- The integral over all electrons of a function of the two moving ones times a product over
the others. -/
theorem lintegral_two {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (G : E3 → E3 → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) (g : Fin n → E3 → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Pos n, G (x p) (x q) * ∏ i ∈ (Finset.univ.erase p).erase q, g i (x i)
      = (∫⁻ y, ∫⁻ z, G y z) * ∏ i ∈ (Finset.univ.erase p).erase q, ∫⁻ z, g i z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    refine ⟨n - 2, ?_⟩
    have h1 : p.val ≠ q.val := Fin.val_ne_of_ne hpq
    have := p.isLt
    have := q.isLt
    omega
  obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hpq.symm
  set s : Fin m → Fin (m + 2) := fun k => p.succAbove (q'.succAbove k) with hs
  have sinj : Function.Injective s := fun a b h =>
    Fin.succAbove_right_injective (Fin.succAbove_right_injective h)
  have himg : (Finset.univ.erase p).erase (p.succAbove q') = Finset.univ.image s := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h2
      have h3 : j ≠ q' := fun h => h1 (by rw [h])
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h3
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨fun h => Fin.succAbove_ne q' k (Fin.succAbove_right_injective h),
        Fin.succAbove_ne _ _⟩
  have hprod : ∀ f : Fin (m + 2) → ℝ≥0∞,
      ∏ i ∈ (Finset.univ.erase p).erase (p.succAbove q'), f i = ∏ k, f (s k) := by
    intro f
    rw [himg, Finset.prod_image fun a _ b _ h => sinj h]
  simp only [hprod]
  have e1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => E3) p
  have e2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) q'
  have e := ((MeasurePreserving.id (volume : Measure E3)).prod e2).comp e1
  set H : E3 × E3 × (Fin m → E3) → ℝ≥0∞ :=
    fun w => G w.1 w.2.1 * ∏ k, g (s k) (w.2.2 k) with hH
  have Hm : Measurable H := by
    have : Measurable (fun w : E3 × E3 × (Fin m → E3) => G w.1 w.2.1) :=
      hG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    refine this.mul (Finset.measurable_prod _ fun k _ => ?_)
    exact (hg _).comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have h1 : ∀ x : Pos (m + 2), G (x p) (x (p.succAbove q')) * ∏ k, g (s k) (x (s k))
      = H (Prod.map id (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) q')
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => E3) p x)) := fun x => rfl
  have e' : MeasurePreserving (fun x : Pos (m + 2) =>
      Prod.map id (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) q')
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => E3) p x)) volume volume := e
  rw [lintegral_congr h1, e'.lintegral_comp Hm, Measure.volume_eq_prod,
    lintegral_prod _ Hm.aemeasurable]
  have h2 : ∀ y : E3, ∫⁻ w : E3 × (Fin m → E3), H (y, w)
      = (∫⁻ z, G y z) * ∏ k, ∫⁻ z, g (s k) z := by
    intro y
    have gm : Measurable (G y) := hG.comp measurable_prodMk_left
    rw [Measure.volume_eq_prod, ← lintegral_pi_prod m _ fun k => hg (s k)]
    exact lintegral_prod_mul (f := G y) (g := fun r : Fin m → E3 => ∏ k, g (s k) (r k))
      gm.aemeasurable (Finset.measurable_prod _ fun k _ =>
        (hg (s k)).comp (measurable_pi_apply k)).aemeasurable
  have hm2 : Measurable (fun y => ∫⁻ z, G y z) := hG.lintegral_prod_right'
  rw [lintegral_congr h2, lintegral_mul_const _ hm2]

end Slab
end Results.Exchange
