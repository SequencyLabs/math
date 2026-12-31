import Results.DiluteGas.Oscillator.Basis
import Results.DiluteGas.Oscillator.Diag

/-! Package C7 of `notes/C/PLAN.md`: the oscillator on a convex set (PROOF-2, second half of
Lemma 3).

The proof of `oscillator_diag` is in `Oscillator/Diag.lean`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- Lemma 3, second half, in coordinates that diagonalise the quadratic form. -/
theorem oscillator_diag {κ : Type} [Fintype κ] [DecidableEq κ] (l g : κ → ℝ) (c m h : ℝ)
    (hh : 0 ≤ h) {K : Set (κ → ℝ)} (hK : IsCompact K) (hc : Convex ℝ K) {f : (κ → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : ∀ y, f y ≠ 0 → y ∈ K)
    (hm : ∀ y ∈ K, m ≤ c + ∑ k, g k * y k + (∑ k, l k * y k ^ 2) / 2) :
    (m + h * ∑ k, √(max (l k) 0 / 2)) * ∫ y, ‖f y‖ ^ 2
      ≤ h ^ 2 * (∑ k, ∫ y, ‖fderiv ℝ f y (Pi.single k 1)‖ ^ 2)
        + ∫ y, (c + ∑ k, g k * y k + (∑ k, l k * y k ^ 2) / 2) * ‖f y‖ ^ 2 :=
  Osc.diag l g c m h hh hK hc hf hs hm

/-- The quadratic form of a matrix on `(ℝ³)^N`. -/
def quad {N : ℕ} (A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ) (u : Pos N) : ℝ :=
  ∑ p, ∑ r, A p r * u p.1 p.2 * u r.1 r.2

/-- A particle in the quadratic potential `c + L (y - X) + quad A (y - X) / 2`, supported in a
compact convex set where the potential is at least `m`, has energy at least `m` plus `h` times the
sum of the zero-point energies of the positive modes. -/
theorem oscillator {N : ℕ} {A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ} (hA : A.IsHermitian)
    (L : Pos N →ₗ[ℝ] ℝ) (X : Pos N) (c m h : ℝ) (hh : 0 ≤ h) {K : Set (Pos N)} (hK : IsCompact K)
    (hc : Convex ℝ K) {f : Pos N → ℂ} (hf : Unit1 f) (hs : ∀ y, f y ≠ 0 → y ∈ K)
    (hm : ∀ y ∈ K, m ≤ c + L (y - X) + quad A (y - X) / 2) :
    m + h * (cfc (fun t : ℝ => √(max t 0 / 2)) A).trace
      ≤ en h (fun y => c + L (y - X) + quad A (y - X) / 2) Finset.univ f := by
  set U : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
    (hA.eigenvectorUnitary : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ) with hUdef
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hU : Uᵀ * U = 1 := hstar ▸ Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U * Uᵀ = 1 := hstar ▸ Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : Uᵀ * A * U = diagonal hA.eigenvalues := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simp only [Unitary.coe_star, ← hUdef, hstar] at this
    exact this
  -- the trace is the sum over the eigenvalues
  have htr : (cfc (fun t : ℝ => √(max t 0 / 2)) A).trace
      = ∑ k, √(max (hA.eigenvalues k) 0 / 2) := by
    rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← hUdef, hstar,
      trace_mul_cycle, hU, one_mul, trace_diagonal]
    rfl
  -- the change of coordinates
  set Φ : (Fin N × Fin 3 → ℝ) → Pos N := fun z => X + Osc.rot U z with hΦ
  have mp : MeasurePreserving Φ volume volume :=
    (measurePreserving_add_left volume X).comp (Osc.measurePreserving_rot U hU)
  have hΦc : ContDiff ℝ 1 Φ :=
    contDiff_const.add (Osc.rot U).toContinuousLinearMap.contDiff
  have hcomp : ∀ F : Pos N → ℝ, Continuous F → ∫ z, F (Φ z) = ∫ y, F y := fun F hF => by
    have := integral_map (μ := volume) mp.measurable.aemeasurable (f := F)
      (by rw [mp.map_eq]; exact hF.aestronglyMeasurable)
    rw [mp.map_eq] at this
    exact this.symm
  have hsub : ∀ z, Φ z - X = Osc.rot U z := fun z => add_sub_cancel_left _ _
  have hq : ∀ u : Pos N, quad A u = Osc.flat u ⬝ᵥ (A *ᵥ Osc.flat u) := by
    intro u
    simp only [quad, dotProduct, mulVec, Finset.mul_sum, Osc.flat]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  have hquad : ∀ z, quad A (Osc.rot U z) = ∑ k, hA.eigenvalues k * z k ^ 2 := fun z => by
    rw [hq, Osc.flat_rot, Osc.dot_rot U A _ hdiag z]
  set gl : Fin N × Fin 3 → ℝ := fun k => L (Osc.rot U (Pi.single k 1)) with hgl
  have hlin : ∀ z, L (Osc.rot U z) = ∑ k, gl k * z k := by
    intro z
    have := (L.comp (Osc.rot U)).pi_apply_eq_sum_univ z
    rw [LinearMap.comp_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun j => if k = j then (1:ℝ) else 0) = Pi.single k 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [e, smul_eq_mul, mul_comm]
    rfl
  set W : Pos N → ℝ := fun y => c + L (y - X) + quad A (y - X) / 2 with hW
  have hWc : Continuous W := by
    have hL : Continuous L := L.continuous_of_finiteDimensional
    have hq : Continuous (quad A) := by
      unfold quad
      fun_prop
    exact (continuous_const.add (hL.comp (continuous_id.sub continuous_const))).add
      ((hq.comp (continuous_id.sub continuous_const)).div_const 2)
  have hWΦ : ∀ z, W (Φ z)
      = c + ∑ k, gl k * z k + (∑ k, hA.eigenvalues k * z k ^ 2) / 2 := fun z => by
    simp only [hW, hsub, hlin, hquad]
  -- the pulled-back function and its domain
  set K' : Set (Fin N × Fin 3 → ℝ) := Φ ⁻¹' K with hK'
  have hK'c : IsCompact K' := by
    refine IsCompact.of_isClosed_subset
      (hK.image (f := fun y => Uᵀ *ᵥ Osc.flat (y - X)) ?_)
      (hK.isClosed.preimage hΦc.continuous) fun z hz => ⟨Φ z, hz, ?_⟩
    · have : Continuous fun y : Pos N => Osc.flat (y - X) := by
        unfold Osc.flat
        fun_prop
      exact continuous_const.matrix_mulVec this
    · change Uᵀ *ᵥ Osc.flat (Φ z - X) = z
      rw [hsub, Osc.transpose_mulVec_flat_rot U hU]
  have hK'v : Convex ℝ K' :=
    (hc.translate_preimage_right X).linear_preimage (Osc.rot U)
  have hfd : ContDiff ℝ ∞ f := hf.test.1
  have hf1 : ContDiff ℝ 1 f := hfd.of_le (by exact_mod_cast le_top)
  have hdiagIneq := Osc.diag hA.eigenvalues gl c m h hh hK'c hK'v (f := fun z => f (Φ z))
    (hf1.comp hΦc) (fun z hz => hs _ hz) (fun z hz => by rw [← hWΦ]; exact hm _ hz)
  -- mass and potential
  have hmass : ∫ z, ‖f (Φ z)‖ ^ 2 = 1 := by
    rw [hcomp (fun y => ‖f y‖ ^ 2) (hf1.continuous.norm.pow 2)]
    exact hf.mass
  have hpot : ∫ z, (c + ∑ k, gl k * z k + (∑ k, hA.eigenvalues k * z k ^ 2) / 2) * ‖f (Φ z)‖ ^ 2
      = ∫ y, W y * ‖f y‖ ^ 2 := by
    rw [← hcomp (fun y => W y * ‖f y‖ ^ 2) (hWc.mul (hf1.continuous.norm.pow 2))]
    simp only [hWΦ]
  -- kinetic energy
  obtain ⟨d, hd⟩ : ∃ d : Fin N × Fin 3 → Pos N → ℂ,
      d = fun p y => fderiv ℝ f y (unit p) := ⟨_, rfl⟩
  have hdc : ∀ p, Continuous (d p) := fun p => by
    rw [hd]
    exact (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD : ∀ z k, fderiv ℝ (fun z => f (Φ z)) z (Pi.single k 1) = ∑ p, U p k • d p (Φ z) := by
    intro z k
    have h1 : HasFDerivAt Φ (Osc.rot U).toContinuousLinearMap z :=
      (Osc.rot U).toContinuousLinearMap.hasFDerivAt.const_add X
    have h2 : HasFDerivAt (fun z => f (Φ z))
        ((fderiv ℝ f (Φ z)).comp (Osc.rot U).toContinuousLinearMap) z :=
      ((hf1.differentiable one_ne_zero) (Φ z)).hasFDerivAt.comp z h1
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Osc.rot_single, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, hd]
  have hfs : HasCompactSupport f := hf.test.2
  have id' : ∀ p, Integrable fun y => ‖d p y‖ ^ 2 := by
    intro p
    have c1 : Continuous fun y => ‖d p y‖ ^ 2 := (hdc p).norm.pow 2
    have c2 : HasCompactSupport fun y => ‖d p y‖ ^ 2 := by
      rw [hd]
      exact (hfs.fderiv_apply ℝ (unit p)).comp_left (g := fun w : ℂ => ‖w‖ ^ 2) (by simp)
    exact c1.integrable_of_hasCompactSupport c2
  have hg1 : ContDiff ℝ 1 fun z => f (Φ z) := hf1.comp hΦc
  have hgs : HasCompactSupport fun z => f (Φ z) := HasCompactSupport.intro hK'c fun z hz => by
    by_contra h0
    exact hz (hs _ h0)
  have ig : ∀ k, Integrable fun z => ‖fderiv ℝ (fun z => f (Φ z)) z (Pi.single k 1)‖ ^ 2 := by
    intro k
    have c1 : Continuous fun z => ‖fderiv ℝ (fun z => f (Φ z)) z (Pi.single k 1)‖ ^ 2 :=
      ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
    have c2 : HasCompactSupport fun z => ‖fderiv ℝ (fun z => f (Φ z)) z (Pi.single k 1)‖ ^ 2 :=
      (hgs.fderiv_apply ℝ (Pi.single k 1)).comp_left (g := fun w : ℂ => ‖w‖ ^ 2) (by simp)
    exact c1.integrable_of_hasCompactSupport c2
  have hkin : ∑ k, ∫ z, ‖fderiv ℝ (fun z => f (Φ z)) z (Pi.single k 1)‖ ^ 2
      = kinS Finset.univ f := by
    have hsumc : Continuous fun y => ∑ p, ‖d p y‖ ^ 2 :=
      continuous_finsetSum _ fun p _ => (hdc p).norm.pow 2
    rw [← integral_finsetSum _ fun k _ => ig k]
    simp only [hD, Osc.sum_norm_sq_rot U hU']
    rw [hcomp _ hsumc, integral_finsetSum _ fun p _ => id' p, Fintype.sum_prod_type, hd]
    rfl
  rw [hmass, mul_one, hkin, hpot] at hdiagIneq
  rw [htr]
  exact hdiagIneq

end Results.DiluteGas
