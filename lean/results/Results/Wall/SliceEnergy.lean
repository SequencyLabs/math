import Results.Wall.SliceEnergy.Kin
import Results.Wall.SliceEnergy.Pol
import Results.Wall.Slices

/-! Package A27: the energy pulled through the field. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace SliceE

/-- A bounded operator maps `L²` functions to `L²` functions. -/
theorem memLp_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    {u : E3 → E} (hu : MemLp u 2 volume) : MemLp (fun x => T (u x)) 2 volume :=
  T.comp_memLp' hu

/-- A difference of `L²` functions. -/
theorem memLp_diff {E : Type*} [NormedAddCommGroup E] {u v : E3 → E} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) : MemLp (fun x => u x - v x) 2 volume :=
  hu.sub hv

/-- The expectation of a real multiple of an operator. -/
theorem re_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (γ : ℝ)
    (T : E →L[ℂ] E) (a b : E) :
    (inner ℂ a (((γ : ℂ) • T) b) : ℂ).re = γ * (inner ℂ a (T b) : ℂ).re := by
  rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul]

/-- The expectation of `a - b` on the right. -/
theorem re_inner_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b c : E) :
    (inner ℂ a (b - c) : ℂ).re = (inner ℂ a b : ℂ).re - (inner ℂ a c : ℂ).re := by
  rw [inner_sub_right, Complex.sub_re]

/-- The inner product of a state with a multiple of another one, componentwise. -/
theorem re_inner_toL2 {n : ℕ} (Φ Φ' : H1State n) (m : Pos n → ℝ)
    (h : ∀ s x, Φ'.ψ s x = (m x : ℂ) * Φ.ψ s x) (Θ : Sec n) :
    (inner ℂ Φ'.toL2 Θ : ℂ).re = ∑ s, ∫ x, m x * (conj (wf Φ.toL2 s x) * wf Θ s x).re := by
  change (inner ℂ (Φ'.toL2 : L2Spin n) (Θ : L2Spin n) : ℂ).re = _
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  have e1 : ∀ᵐ x, wf Φ'.toL2 s x = Φ'.ψ s x := Φ'.coeFn_toL2 s
  have e2 : ∀ᵐ x, wf Φ.toL2 s x = Φ.ψ s x := Φ.coeFn_toL2 s
  filter_upwards [e1, e2] with x a b
  change (inner ℂ (wf Φ'.toL2 s x) (wf Θ s x) : ℂ).re = _
  rw [a, h, ← b, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  rw [show wf Θ s x * ((m x : ℂ) * conj (wf Φ.toL2 s x))
    = (m x : ℂ) * (conj (wf Φ.toL2 s x) * wf Θ s x) by ring, Complex.re_ofReal_mul]

end SliceE

open SliceE

theorem slice_energy {P : Par} (A : Adm P) (hA : A.extra = none) {n : ℕ} (Φ : H1State (n + 1))
    {Ξ : E3 → Fin 2 → H1State n} (hΞ : ∀ σ, ∀ᵐ x, IsSlice Φ x σ (Ξ x σ)) {χ : E3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C ∧ ‖fderiv ℝ χ x‖ ≤ C) :
    (∀ σ, Integrable (fun x => χ x ^ 2 * (A.hamAt x n).en (Ξ x σ)) ∧
      Integrable (fun x => χ x ^ 2 *
        avg (fun y => ∑ i, (A.G x (y i) - P.σ.g (x - y i))) (Ξ x σ).ψ) ∧
      Integrable (fun x => χ x ^ 2 * (npot P.σ.g0 A.mol x * (Ξ x σ).normSq))) ∧
    ∃ Φ' : H1State (n + 1), (∀ s x, Φ'.ψ s x = ((∑ i, χ (x i) ^ 2 : ℝ) : ℂ) * Φ.ψ s x) ∧
      ((A.ham (n + 1)).form Φ' Φ).re
        = (∑ σ, ∫ x, χ x ^ 2 * (A.hamAt x n).en (Ξ x σ))
          + ((n : ℝ) + 1) * (∑ s, ∑ a, ∫ x, A.α (x 0) / 2 * (χ (x 0) ^ 2 * ‖Φ.grad 0 a s x‖ ^ 2
              + 2 * χ (x 0) * fderiv ℝ χ (x 0) (EuclideanSpace.single a 1)
                * (starRingEnd ℂ (Φ.ψ s x) * Φ.grad 0 a s x).re))
          + (∑ σ, ∫ x, χ x ^ 2 * avg (fun y => ∑ i, (A.G x (y i) - P.σ.g (x - y i))) (Ξ x σ).ψ)
          - (∑ σ, ∫ x, χ x ^ 2 * (npot P.σ.g0 A.mol x * (Ξ x σ).normSq))
          + A.γ * ∑ σ, ∫ x, χ x ^ 2 * (inner ℂ (fld Φ.toL2 x σ)
              (fld (A.W.tot (n + 1) Φ.toL2) x σ - A.W.tot n (fld Φ.toL2 x σ)) : ℂ).re := by
  have hχsq : Measurable fun y : E3 => χ y ^ 2 := hχ.continuous.measurable.pow_const 2
  have hχb : ∀ y : E3, |χ y ^ 2| ≤ C ^ 2 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_of hC y
  have hgm : Measurable P.σ.g := P.σ.g_smooth.continuous.measurable
  have hψ : ∀ s, Integrable fun z => ‖Φ.ψ s z‖ ^ 2 := fun s => Φ.integrable_norm_sq s
  -- the three potentials
  set V : Pos (n + 1) → ℝ := (A.ham (n + 1)).V with hVd
  have eV : ∀ z, V z = -(∑ i, npot cou A.mol (z i)) + (∑ i, ∑ j with i < j, A.G (z i) (z j))
      + nuclearRepulsion A.mol := fun z => by
    simp only [hVd, Adm.ham, hA, Option.elim_none, add_zero]
  have hnpm : ∀ φ : E3 → ℝ, Measurable φ → Measurable (npot φ A.mol) := fun φ hφ =>
    Finset.measurable_sum _ fun m _ => (hφ.comp (measurable_id.sub measurable_const)).const_mul _
  have hcoum : Measurable cou := measurable_const.div measurable_norm
  have hg0m : Measurable P.σ.g0 := (measurable_const.div measurable_norm).sub hgm
  have hGm : ∀ i j : Fin (n + 1), Measurable fun z : Pos (n + 1) => A.G (z i) (z j) :=
    fun i j => A.G_meas.comp (Measurable.prodMk (measurable_pi_apply (X := fun _ => E3) i)
      (measurable_pi_apply (X := fun _ => E3) j))
  have hVm : Measurable V := by
    have h1 : Measurable fun z : Pos (n + 1) => ∑ i, npot cou A.mol (z i) :=
      Finset.measurable_sum _ fun i _ => (hnpm _ hcoum).comp (measurable_pi_apply i)
    have h2 : Measurable fun z : Pos (n + 1) => ∑ i, ∑ j with i < j, A.G (z i) (z j) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hGm i j
    rw [show V = _ from funext eV]
    exact (h1.neg.add h2).add_const _
  have hVsym : ∀ (π : Equiv.Perm (Fin (n + 1))) z, V (z ∘ π) = V z := fun π z => by
    have e1 : ∑ i, npot cou A.mol ((z ∘ π) i) = ∑ i, npot cou A.mol (z i) :=
      Equiv.sum_comp π fun i => npot cou A.mol (z i)
    rw [eV, eV, e1, sum_lt_perm A.G A.G_symm]
  have hVi : ∀ s, Integrable fun z => V z * ‖Φ.ψ s z‖ ^ 2 := by
    intro s
    obtain ⟨w₁, w₂, h1, h2, h⟩ := (Hole.ham_nice' A (n + 1)).split
    refine ((h1.integrable Φ s).sub (h2.integrable Φ s)).congr (h.mono fun z hz => ?_)
    simp only [Pi.sub_apply]
    rw [hVd, hz, sub_mul]
  set F1 : Pos (n + 1) → ℝ := fun z =>
    χ (z 0) ^ 2 * (A.hamAt (z 0) n).V (fun i => z i.succ) with hF1d
  set F2 : Pos (n + 1) → ℝ := fun z =>
    χ (z 0) ^ 2 * ∑ i : Fin n, (A.G (z 0) (z i.succ) - P.σ.g (z 0 - z i.succ)) with hF2d
  set F3 : Pos (n + 1) → ℝ := fun z => χ (z 0) ^ 2 * npot P.σ.g0 A.mol (z 0) with hF3d
  have hsplit : ∀ z, χ (z 0) ^ 2 * V z = F1 z + F2 z - F3 z := by
    intro z
    have e1 : (A.hamAt (z 0) n).V (fun i => z i.succ)
        = -(∑ i : Fin n, npot cou A.mol (z i.succ))
          + (∑ i : Fin n, ∑ j with i < j, A.G (z i.succ) (z j.succ)) + nuclearRepulsion A.mol
          + (∑ i : Fin n, P.σ.g (z 0 - z i.succ)) - npot P.σ.g A.mol (z 0) := by
      simp only [Adm.hamAt, Adm.ham, hA, Option.elim_none, add_zero]
    have e2 : npot P.σ.g0 A.mol (z 0) = npot cou A.mol (z 0) - npot P.σ.g A.mol (z 0) := by
      simp only [npot, cou, Smear.g0, mul_sub, Finset.sum_sub_distrib]
    simp only [hF1d, hF2d, hF3d]
    rw [eV, e1, e2, Fin.sum_univ_succ (fun i => npot cou A.mol (z i)),
      sum_lt_succ fun i j => A.G (z i) (z j), Finset.sum_sub_distrib]
    ring
  have hz0 : Measurable fun z : Pos (n + 1) => z 0 := measurable_pi_apply 0
  have hF2m : Measurable F2 := (hχsq.comp hz0).mul (Finset.measurable_sum _ fun i _ =>
    (hGm 0 i.succ).sub (hgm.comp (hz0.sub (measurable_pi_apply i.succ))))
  have hF3m : Measurable F3 := (hχsq.comp hz0).mul ((hnpm _ hg0m).comp hz0)
  have hF1m : Measurable F1 := by
    have e : F1 = fun z => χ (z 0) ^ 2 * V z - F2 z + F3 z := funext fun z => by
      rw [hsplit]
      ring
    rw [e]
    exact (((hχsq.comp hz0).mul hVm).sub hF2m).add hF3m
  -- integrability against `|Φ|²`
  have hWV : ∀ s, Integrable fun z => χ (z 0) ^ 2 * V z * ‖Φ.ψ s z‖ ^ 2 := fun s => by
    simp only [mul_assoc]
    exact integrable_mul_bdd (hVi s) (hχsq.comp hz0) fun z => hχb (z 0)
  have hF2i : ∀ s, Integrable fun z => F2 z * ‖Φ.ψ s z‖ ^ 2 := by
    intro s
    have hterm : ∀ i : Fin n, Integrable fun z : Pos (n + 1) =>
        (A.G (z 0) (z i.succ) - P.σ.g (z 0 - z i.succ)) * ‖Φ.ψ s z‖ ^ 2 := by
      intro i
      have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      refine ((Φ.coulomb_integrable s).2 0 i.succ hne).mono'
        (((hGm 0 i.succ).sub (hgm.comp (hz0.sub (measurable_pi_apply i.succ)))
          ).aestronglyMeasurable.mul (hψ s).aestronglyMeasurable) ?_
      filter_upwards [D69N.ae_coulomb_denominators_ne_zero A.mol (n + 1)] with z hz
      have hz' : z 0 ≠ z i.succ := fun h => hz.2 0 i.succ hne (by rw [h, sub_self, norm_zero])
      have h1 := A.G_ge _ _ hz'
      have h2 : A.G (z 0) (z i.succ) ≤ 1 / ‖z 0 - z i.succ‖ := A.G_le _ _ hz'
      have h3 := (P.σ.g_bounds (z 0 - z i.succ)).1
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _)), div_eq_inv_mul,
        inv_eq_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h := integrable_mul_bdd (integrable_finsetSum Finset.univ fun i _ => hterm i)
      (hχsq.comp hz0) fun z => hχb (z 0)
    refine h.congr (.of_forall fun z => ?_)
    simp only [hF2d, Function.comp_apply, Finset.sum_mul, mul_assoc]
  have hF3i : ∀ s, Integrable fun z => F3 z * ‖Φ.ψ s z‖ ^ 2 := by
    intro s
    have hterm : ∀ m : Fin A.mol.M, Integrable fun z : Pos (n + 1) =>
        P.σ.g0 (z 0 - A.mol.pos m) * ‖Φ.ψ s z‖ ^ 2 := by
      intro m
      refine (((Φ.coulomb_integrable s).1 0 (A.mol.pos m)).add ((hψ s).const_mul (P.σ.g 0))).mono'
        ((hg0m.comp (hz0.sub measurable_const)).aestronglyMeasurable.mul
          (hψ s).aestronglyMeasurable) (.of_forall fun z => ?_)
      have h1 := P.σ.g_bounds (z 0 - A.mol.pos m)
      have h2 : |P.σ.g0 (z 0 - A.mol.pos m)| ≤ 1 / ‖z 0 - A.mol.pos m‖ + P.σ.g 0 := by
        have h3 : (0 : ℝ) ≤ 1 / ‖z 0 - A.mol.pos m‖ := by positivity
        unfold Smear.g0
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    have h := integrable_mul_bdd (integrable_finsetSum Finset.univ fun m _ =>
      (hterm m).const_mul (A.mol.charge m : ℝ)) (hχsq.comp hz0) fun z => hχb (z 0)
    refine h.congr (.of_forall fun z => ?_)
    simp only [hF3d, npot, Function.comp_apply, Finset.sum_mul, mul_assoc]
  have hF1i : ∀ s, Integrable fun z => F1 z * ‖Φ.ψ s z‖ ^ 2 := by
    intro s
    refine (((hWV s).sub (hF2i s)).add (hF3i s)).congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hsplit]
    ring
  obtain ⟨hI1, hS1⟩ := avg_slice hΞ hF1m hF1i
  obtain ⟨hI2, hS2⟩ := avg_slice hΞ hF2m hF2i
  obtain ⟨hI3, hS3⟩ := avg_slice hΞ hF3m hF3i
  -- the kinetic energy of the other electrons
  set Fk : Fin n → Pos (n + 1) → ℝ := fun j z => A.α (z j.succ) * χ (z 0) ^ 2 / 2 with hFkd
  have hαm : Measurable A.α := A.α_smooth.continuous.measurable
  have hFkm : ∀ j, Measurable (Fk j) := fun j =>
    ((hαm.comp (measurable_pi_apply j.succ)).mul (hχsq.comp hz0)).div_const 2
  have hFkb : ∀ j z, |Fk j z| ≤ C ^ 2 := by
    intro j z
    have h1 := A.α_ge (z j.succ)
    have h2 := A.α_le (z j.succ)
    have h3 := sq_le_of hC (z 0)
    have h4 := sq_nonneg (χ (z 0))
    rw [abs_of_nonneg (by simp only [hFkd]; positivity)]
    simp only [hFkd]
    nlinarith
  obtain ⟨hIk, hSk⟩ := kin_slice hΞ hFkm hFkb
  -- the energy of a slice
  have hkin : ∀ x σ, χ x ^ 2 * Hole.kin A.α (Ξ x σ)
      = ∑ s, ∑ j, ∑ a, ∫ y, Fk j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2 := by
    intro x σ
    unfold Hole.kin
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hFkd, Fin.cons_succ, Fin.cons_zero]
    ring
  have havg : ∀ (x : E3) (σ : Fin 2) (f : Pos n → ℝ) (F : Pos (n + 1) → ℝ),
      (∀ y, F (Fin.cons x y) = χ x ^ 2 * f y) →
        χ x ^ 2 * avg f (Ξ x σ).ψ = avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ := by
    intro x σ f F hF
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hF, mul_assoc]
  have e1 : ∀ x σ, χ x ^ 2 * avg (A.hamAt x n).V (Ξ x σ).ψ
      = avg (fun y => F1 (Fin.cons x y)) (Ξ x σ).ψ := fun x σ =>
    havg x σ _ F1 fun y => by simp only [hF1d, Fin.cons_succ, Fin.cons_zero]
  have e2 : ∀ x σ, χ x ^ 2 * avg (fun y => ∑ i, (A.G x (y i) - P.σ.g (x - y i))) (Ξ x σ).ψ
      = avg (fun y => F2 (Fin.cons x y)) (Ξ x σ).ψ := fun x σ =>
    havg x σ _ F2 fun y => by simp only [hF2d, Fin.cons_succ, Fin.cons_zero]
  have e3 : ∀ x σ, χ x ^ 2 * (npot P.σ.g0 A.mol x * (Ξ x σ).normSq)
      = avg (fun y => F3 (Fin.cons x y)) (Ξ x σ).ψ := fun x σ => by
    rw [← havg x σ (fun _ => npot P.σ.g0 A.mol x) F3 fun y => by
      simp only [hF3d, Fin.cons_zero]]
    congr 1
    unfold avg H1State.normSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => (integral_const_mul _ _).symm
  set T : Sec n →L[ℂ] Sec n := A.W.tot n with hT
  set Θ : Sec (n + 1) := A.W.tot (n + 1) Φ.toL2 with hΘ
  have hfm : ∀ σ, MemLp (fun x => fld Φ.toL2 x σ) 2 volume := fun σ => (isFld_fld Φ.toL2).memLp σ
  have hTm : ∀ σ, MemLp (fun x => T (fld Φ.toL2 x σ)) 2 volume := fun σ => memLp_op T (hfm σ)
  have hΘm : ∀ σ, MemLp (fun x => fld Θ x σ) 2 volume := fun σ => (isFld_fld Θ).memLp σ
  have hI4 : ∀ σ, Integrable fun x => χ x ^ 2
      * (inner ℂ (fld Φ.toL2 x σ) (T (fld Φ.toL2 x σ)) : ℂ).re := fun σ =>
    integrable_weight_inner hχsq hχb (hfm σ) (hTm σ)
  have hI5 : ∀ σ, Integrable fun x => χ x ^ 2
      * (inner ℂ (fld Φ.toL2 x σ) (fld Θ x σ) : ℂ).re := fun σ =>
    integrable_weight_inner hχsq hχb (hfm σ) (hΘm σ)
  have hen : ∀ σ, ∀ᵐ x, χ x ^ 2 * (A.hamAt x n).en (Ξ x σ)
      = (∑ s, ∑ j, ∑ a, ∫ y, Fk j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2)
        + avg (fun y => F1 (Fin.cons x y)) (Ξ x σ).ψ
        + A.γ * (χ x ^ 2 * (inner ℂ (fld Φ.toL2 x σ) (T (fld Φ.toL2 x σ)) : ℂ).re) := by
    intro σ
    filter_upwards [slice_toL2 hΞ σ] with x hx
    have eB : (A.hamAt x n).B = (A.γ : ℂ) • T := rfl
    have eα : (A.hamAt x n).α = A.α := rfl
    rw [Hole.en_eq, eB, eα, re_inner_smul, hx, ← hkin, ← e1]
    ring
  have hIen : ∀ σ, Integrable fun x => χ x ^ 2 * (A.hamAt x n).en (Ξ x σ) := fun σ =>
    (((hIk σ).add (hI1 σ)).add ((hI4 σ).const_mul A.γ)).congr ((hen σ).mono fun x hx => hx.symm)
  refine ⟨fun σ => ⟨hIen σ, (hI2 σ).congr (.of_forall fun x => (e2 x σ).symm),
    (hI3 σ).congr (.of_forall fun x => (e3 x σ).symm)⟩, ?_⟩
  obtain ⟨Φ', hψ', hg'⟩ := exists_cut hχ hC Φ
  refine ⟨Φ', hψ', ?_⟩
  -- the right side
  have R1 : ∑ σ, ∫ x, χ x ^ 2 * (A.hamAt x n).en (Ξ x σ)
      = ((n : ℝ) + 1) * (∑ s, ∑ j : Fin n, ∑ a, ∫ x, Fk j x * ‖Φ.grad j.succ a s x‖ ^ 2)
        + ((n : ℝ) + 1) * avg F1 Φ.ψ
        + A.γ * ∑ σ, ∫ x, χ x ^ 2
            * (inner ℂ (fld Φ.toL2 x σ) (T (fld Φ.toL2 x σ)) : ℂ).re := by
    have h : ∀ σ, ∫ x, χ x ^ 2 * (A.hamAt x n).en (Ξ x σ)
        = (∫ x, ∑ s, ∑ j, ∑ a, ∫ y, Fk j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2)
          + (∫ x, avg (fun y => F1 (Fin.cons x y)) (Ξ x σ).ψ)
          + A.γ * ∫ x, χ x ^ 2
              * (inner ℂ (fld Φ.toL2 x σ) (T (fld Φ.toL2 x σ)) : ℂ).re := by
      intro σ
      have i1 : Integrable fun x =>
          (∑ s, ∑ j, ∑ a, ∫ y, Fk j (Fin.cons x y) * ‖(Ξ x σ).grad j a s y‖ ^ 2)
            + avg (fun y => F1 (Fin.cons x y)) (Ξ x σ).ψ := (hIk σ).add (hI1 σ)
      rw [integral_congr_ae (hen σ), integral_add i1 ((hI4 σ).const_mul A.γ),
        integral_add (hIk σ) (hI1 σ), integral_const_mul]
    rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_add_distrib, Finset.sum_add_distrib, hSk,
      hS1, ← Finset.mul_sum]
  have R2 : ∑ σ, ∫ x, χ x ^ 2 * avg (fun y => ∑ i, (A.G x (y i) - P.σ.g (x - y i))) (Ξ x σ).ψ
      = ((n : ℝ) + 1) * avg F2 Φ.ψ := by
    rw [← hS2]
    exact Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun x => e2 x σ)
  have R3 : ∑ σ, ∫ x, χ x ^ 2 * (npot P.σ.g0 A.mol x * (Ξ x σ).normSq)
      = ((n : ℝ) + 1) * avg F3 Φ.ψ := by
    rw [← hS3]
    exact Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun x => e3 x σ)
  have R4 : ∑ σ, ∫ x, χ x ^ 2 * (inner ℂ (fld Φ.toL2 x σ)
        (fld Θ x σ - T (fld Φ.toL2 x σ)) : ℂ).re
      = (∑ σ, ∫ x, χ x ^ 2 * (inner ℂ (fld Φ.toL2 x σ) (fld Θ x σ) : ℂ).re)
        - ∑ σ, ∫ x, χ x ^ 2
            * (inner ℂ (fld Φ.toL2 x σ) (T (fld Φ.toL2 x σ)) : ℂ).re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_sub (hI5 σ) (hI4 σ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [re_inner_diff, mul_sub]
  -- the potential
  have L2 : (∑ s, ∫ x, (V x : ℂ) * (conj (Φ'.ψ s x) * Φ.ψ s x)).re
      = ((n : ℝ) + 1) * (avg F1 Φ.ψ + avg F2 Φ.ψ - avg F3 Φ.ψ) := by
    have h : ∀ s, (∫ x, (V x : ℂ) * (conj (Φ'.ψ s x) * Φ.ψ s x)).re
        = ∫ x, V x * (msum χ x * ‖Φ.ψ s x‖ ^ 2) := by
      intro s
      have e : ∀ x, (V x : ℂ) * (conj (Φ'.ψ s x) * Φ.ψ s x)
          = ((V x * (msum χ x * ‖Φ.ψ s x‖ ^ 2) : ℝ) : ℂ) := by
        intro x
        rw [hψ', map_mul, Complex.conj_ofReal, mul_assoc (msum χ x : ℂ), Complex.conj_mul']
        push_cast
        ring
      simp only [e, integral_complex_ofReal, Complex.ofReal_re]
    have hi : ∀ (i : Fin (n + 1)) (s : Spin (n + 1)),
        Integrable fun x => V x * (χ (x i) ^ 2 * ‖Φ.ψ s x‖ ^ 2) := fun i s => by
      refine (integrable_mul_bdd (hVi s) (hχsq.comp (measurable_pi_apply i))
        fun x => hχb (x i)).congr (.of_forall fun x => ?_)
      simp only [Function.comp_apply]
      ring
    rw [Complex.re_sum, Finset.sum_congr rfl fun s _ => h s, sum_potential Φ hVsym hi]
    congr 1
    unfold avg
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have i12 : Integrable fun x => F1 x * ‖Φ.ψ s x‖ ^ 2 + F2 x * ‖Φ.ψ s x‖ ^ 2 :=
      (hF1i s).add (hF2i s)
    rw [← integral_add (hF1i s) (hF2i s), ← integral_sub i12 (hF3i s)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← add_mul, ← sub_mul, ← hsplit]
    ring
  -- the operator
  have L3 : (inner ℂ Φ'.toL2 (((A.γ : ℂ) • A.W.tot (n + 1)) Φ.toL2) : ℂ).re
      = A.γ * ∑ σ, ∫ x, χ x ^ 2 * (inner ℂ (fld Φ.toL2 x σ) (fld Θ x σ) : ℂ).re := by
    rw [re_inner_smul, ← hΘ]
    congr 1
    rw [sum_integral_fld_inner Φ.toL2 Θ hχsq hχb]
    exact re_inner_toL2 Φ Φ' (msum χ) hψ' Θ
  have L1 := sum_kinetic Φ hαm A.α_ge A.α_le hχ hC hg'
  have eform : ((A.ham (n + 1)).form Φ' Φ).re
      = (∑ s, ∑ j, ∑ a, ∫ x, ((A.α (x j) / 2 : ℝ) : ℂ)
            * (conj (Φ'.grad j a s x) * Φ.grad j a s x)).re
        + (∑ s, ∫ x, (V x : ℂ) * (conj (Φ'.ψ s x) * Φ.ψ s x)).re
        + (inner ℂ Φ'.toL2 (((A.γ : ℂ) • A.W.tot (n + 1)) Φ.toL2) : ℂ).re := by
    rw [← Complex.add_re, ← Complex.add_re]
    rfl
  rw [eform, L1, L2, L3, R1, R2, R3, R4]
  ring

end Results.Wall
