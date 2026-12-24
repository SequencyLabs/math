module

public import NextOrder.Fourth.Checks.Order

/-!
# Densities that do not depend on all coordinates

If `W` does not depend on `x_i`, then `p_i` is constant along the orbits, and
`x_i(t) = x_i + 2 t p_i`.  So `p_i = 0` on every closed orbit, and the closed orbits are a null set
in `Σ`:

* `snd_eq_zero_of_closed`, `closedPts_null_of_indep`;
* `expectedTerm_of_indep`: the second term is right for such densities;
* `closedPts_eq_empty_of_oneVariable`: if the density depends on one coordinate only, there are no
  closed orbits at all.  So Theorems E and R are about different densities.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Fourth.Checks

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- If `W` does not depend on `x_i`, then `∂_i W = 0`. -/
theorem gradient_coord_eq_zero (i : Fin d) (hi : ∀ (s : ℝ) x, W (x + s • eb i) = W x) (x : Pos d) :
    gradient W x i = 0 := by
  by_cases hd : DifferentiableAt ℝ W x
  · have h1 : HasDerivAt (fun s : ℝ => W (x + s • eb i)) (fderiv ℝ W x (eb i)) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => x + s • eb i) (eb i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb i)).const_add x
      have h3 : HasFDerivAt W (fderiv ℝ W x) (x + (0 : ℝ) • eb i) := by simpa using hd.hasFDerivAt
      exact h3.comp_hasDerivAt 0 h2
    simp only [hi] at h1
    have h4 : fderiv ℝ W x (eb i) = 0 := (hasDerivAt_const (0 : ℝ) (W x)).unique h1 |>.symm
    have h5 := inner_gradient_left (𝕜 := ℝ) (f := W) (x := x) (y := eb i)
    rw [h4, EuclideanSpace.inner_single_right] at h5
    simpa using h5
  · simp [gradient, fderiv_zero_of_not_differentiableAt hd]

/-- If `W` does not depend on `x_i`, then `p_i = 0` on every closed orbit. -/
theorem snd_eq_zero_of_closed (hW : IsPotential W) (i : Fin d)
    (hi : ∀ (s : ℝ) x, W (x + s • eb i) = W x) {z : Phase d} (hz : z ∈ closedPts W) :
    z.2 i = 0 := by
  obtain ⟨-, T, hT, e⟩ := hz
  have hf := Dyn.isGlobalFlow hW
  have h2 : ∀ t, HasDerivAt (fun t => (flow W t z).2 i) 0 t := fun t => by
    have h := (hf.hasDerivAt t z).snd
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
    refine h3.congr_deriv ?_
    exact gradient_coord_eq_zero i hi _
  have h3 : ∀ t, (flow W t z).2 i = z.2 i := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
      (fun t => (h2 t).deriv) t 0
    rwa [hf.zero] at this
  have h1 : ∀ t, HasDerivAt (fun t => (flow W t z).1 i - 2 * t * z.2 i) 0 t := fun t => by
    have h := (hf.hasDerivAt t z).fst
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
    have h5 := h4.sub (((hasDerivAt_id t).const_mul 2).mul_const (z.2 i))
    refine h5.congr_deriv ?_
    change 2 * (flow W t z).2 i - 2 * 1 * z.2 i = 0
    rw [h3]; ring
  have h4 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) T 0
  simp only [e, hf.zero] at h4
  have : 2 * T * z.2 i = 0 := by linarith
  simpa [hT.ne'] using this

/-- **The closed orbits are a null set if `W` does not depend on all coordinates.** -/
theorem closedPts_null_of_indep {g : Geom} (hW : Adm g W) (i : Fin d)
    (hi : ∀ (s : ℝ) x, W (x + s • eb i) = W x) : liouville g W (closedPts W) = 0 := by
  have hP := hW.toIsPotential
  have hd : 0 < d := i.pos
  rw [Dyn.liouville_eq_zero_iff hW (Dyn.closedPts_invariant hW)]
  have key : ∀ᵐ z ∂liouvilleOn W univ, z ∉ closedPts W := by
    refine (Dyn.ae_liouvilleOn_iff_ae hd hP.smooth.continuous.measurable hP.pos
      (Dyn.measurableSet_closedPts hP).compl).2 ?_
    have h1 : ∀ᵐ v : Pos d, v i ≠ 0 := by
      have h2 : volume ((LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ).toLinearMap
          : Submodule ℝ (Pos d)) : Set (Pos d)) = 0 := by
        refine Measure.addHaar_submodule _ _ fun h => ?_
        have h3 : eb i ∈
            (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ).toLinearMap) :=
          h ▸ Submodule.mem_top
        simp at h3
      rw [ae_iff]
      convert h2 using 2
      ext v; simp
    have h2 : ∀ᵐ y : Phase d, y.2 i ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h1
    filter_upwards [h2] with y hy hy0 hc
    have h3 := snd_eq_zero_of_closed hP i hi hc
    have h4 : (√(W y.1) / ‖y.2‖) * y.2 i = 0 := h3
    have h5 : 0 < √(W y.1) / ‖y.2‖ := div_pos (Real.sqrt_pos.2 (hP.pos _)) (norm_pos_iff.2 hy0)
    exact hy ((mul_eq_zero.1 h4).resolve_left h5.ne')
  simpa [ae_iff] using key

/-- **The second term is right for densities that do not depend on all coordinates.** -/
theorem expectedTerm_of_indep (hd : 2 ≤ d) {g : Geom} {ρ : Pos d → ℝ} (hρ : InClass g ρ)
    (i : Fin d) (hi : ∀ (s : ℝ) x, ρ (x + s • eb i) = ρ x) : ExpectedTerm g ρ :=
  expectedTerm_of_null hd hρ (closedPts_null_of_indep (hρ.adm hd) i fun s x => by
    simp only [potential, hi])

/-- **For a density of one variable there are no closed orbits.** -/
theorem closedPts_eq_empty_of_oneVariable (hd : 2 ≤ d) {g : Geom} {ρ : Pos d → ℝ}
    (hρ : InClass g ρ) (h : ∃ (i : Fin d) (r : ℝ → ℝ), ∀ x, ρ x = r (x i)) :
    closedPts (potential ρ) = ∅ := by
  obtain ⟨i, r, hr⟩ := h
  have hP := (hρ.adm hd).toIsPotential
  have hf := Dyn.isGlobalFlow hP
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz1, T, hT, hzT⟩ := hz
  -- there is a time with `p_i = 0`
  have h1 : ∀ t, HasDerivAt (fun t => (flow (potential ρ) t z).1 i)
      (2 * (flow (potential ρ) t z).2 i) t := fun t => by
    have h := (hf.hasDerivAt t z).fst
    exact (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero hT
    (fun x _ => (h1 x).continuousAt.continuousWithinAt) (by rw [hzT, hf.zero]) fun x _ => h1 x
  -- the point at this time lies on the same closed orbit
  have h2 : flow (potential ρ) t z ∈ closedPts (potential ρ) := by
    refine ⟨(Dyn.flow_mem_shell hP t z).2 hz1, T, hT, ?_⟩
    rw [← hf.add, add_comm, hf.add, hzT]
  have h3 : (flow (potential ρ) t z).2 = 0 := by
    ext j
    by_cases hj : j = i
    · subst hj; simpa using ht
    · refine snd_eq_zero_of_closed hP j (fun s x => ?_) h2
      simp [potential, hr, Ne.symm hj]
  have h4 : ‖(flow (potential ρ) t z).2‖ ^ 2 = potential ρ (flow (potential ρ) t z).1 := h2.1
  rw [h3, norm_zero, zero_pow two_ne_zero] at h4
  exact (hP.pos _).ne h4

end NextOrder.Fourth.Checks
