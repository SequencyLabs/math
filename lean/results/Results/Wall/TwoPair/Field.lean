import Results.Wall.ConjField
import Results.Wall.TwoKin.Abstract
import Results.Wall.Fields
import Results.Wall.Filters
import Results.Wall.Locality

/-! Package A15: fields of rotated vectors, and the anticommutator of the field with `B`.

The three contracts are imported because `ConjField` still imports them; the real files cannot be
imported beside them.  Replace these three imports together with those of `ConjField`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoPairAux

open ConjFieldAux TwoKinAux

/-! ### Linearity of the field -/

/-- `conj (f x) F x` is integrable. -/
theorem integrable_conj_smul {n : ℕ} (f : Orbital) (σ : Fin 2) {F : E3 → Sec n}
    (hF : MemLp F 2 volume) : Integrable (fun x => (starRingEnd ℂ ((f x) σ)) • F x) := by
  have h : MemLp (fun x => starRingEnd ℂ ((f x) σ)) 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp'
      ((EuclideanSpace.proj (𝕜 := ℂ) σ).comp_memLp' (Lp.memLp f))
  exact memLp_one_iff_integrable.1 (h.smul hF)

/-- The field is linear. -/
theorem fld_add_sum {n : ℕ} {ι : Type*} [Fintype ι] (v : Sec (n + 1)) (c : ι → ℂ)
    (b : ι → Sec (n + 1)) (σ : Fin 2) :
    ∀ᵐ x, fld (v + ∑ k, c k • b k) x σ = fld v x σ + ∑ k, c k • fld (b k) x σ := by
  have h : IsFld (v + ∑ k, c k • b k) (fun x σ => fld v x σ + ∑ k, c k • fld (b k) x σ) := by
    have m : ∀ (u : Sec (n + 1)) σ, MemLp (fun x => fld u x σ) 2 volume :=
      fun u σ => (isFld_fld u).memLp σ
    have m1 : ∀ σ, MemLp (fun x => ∑ k, c k • fld (b k) x σ) 2 volume := fun σ =>
      memLp_finsetSum _ fun k _ => (m (b k) σ).const_smul (c k)
    refine ⟨fun σ => (m v σ).add (m1 σ), fun f => ?_⟩
    have e : ∀ σ, ∫ x, (starRingEnd ℂ ((f x) σ)) • (fld v x σ + ∑ k, c k • fld (b k) x σ)
        = (∫ x, (starRingEnd ℂ ((f x) σ)) • fld v x σ)
          + ∑ k, c k • ∫ x, (starRingEnd ℂ ((f x) σ)) • fld (b k) x σ := by
      intro σ
      have i1 := integrable_conj_smul f σ (m v σ)
      have i2 : ∀ k, Integrable (fun x => c k • ((starRingEnd ℂ ((f x) σ)) • fld (b k) x σ)) :=
        fun k => (integrable_conj_smul f σ (m (b k) σ)).smul (c k)
      simp only [← integral_smul]
      rw [← integral_finsetSum _ (fun k _ => i2 k), ← integral_add i1
        (integrable_finsetSum _ fun k _ => i2 k)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_add, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    simp only [e, Finset.sum_add_distrib]
    rw [map_add, map_sum, (isFld_fld v).ann_eq f, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, (isFld_fld (b k)).ann_eq f, Finset.smul_sum]
  filter_upwards [h.ae_eq σ] with x hx
  exact hx.symm

/-- The field of a difference. -/
theorem fld_sub {n : ℕ} (u v : Sec (n + 1)) (σ : Fin 2) :
    ∀ᵐ x, fld (u - v) x σ = fld u x σ - fld v x σ := by
  have h := fld_add_sum (ι := Fin 1) u (fun _ => -1) (fun _ => v) σ
  simpa [← sub_eq_add_neg] using h

/-- `a(g) a(h) = -a(h) a(g)` on vectors. -/
theorem ann_ann {n : ℕ} (g h : Orbital) (u : Sec (n + 2)) :
    ann g (ann h u) = -(ann h (ann g u) : Sec n) := by
  have e := congrArg (fun A : Sec (n + 2) →L[ℂ] Sec n => A u) (two_anti h g n)
  exact e

/-- `a(g) a(x) = -a(x) a(g)`. -/
theorem ann_fld {n : ℕ} (g : Orbital) (Ψ : Sec (n + 2)) (σ : Fin 2) :
    ∀ᵐ x, ann g (fld Ψ x σ) = -fld (ann g Ψ) x σ := by
  have h : IsFld (ann g Ψ : Sec (n + 1)) (fun x σ => -(ann g (fld Ψ x σ) : Sec n)) := by
    have m : ∀ σ, MemLp (fun x => fld Ψ x σ) 2 volume := fun σ => (isFld_fld Ψ).memLp σ
    refine ⟨fun σ => ((ann g : Sec (n + 1) →L[ℂ] Sec n).comp_memLp' (m σ)).neg, fun f => ?_⟩
    have e : ∀ σ, ∫ x, (starRingEnd ℂ ((f x) σ)) • -(ann g (fld Ψ x σ) : Sec n)
        = -(ann g (∫ x, (starRingEnd ℂ ((f x) σ)) • fld Ψ x σ) : Sec n) := by
      intro σ
      rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_conj_smul f σ (m σ)),
        ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_neg, map_smul]
    simp only [e, Finset.sum_neg_distrib]
    rw [← map_sum, ← (isFld_fld Ψ).ann_eq f, ann_ann]
  filter_upwards [h.ae_eq σ] with x hx
  rw [← hx, neg_neg]

/-! ### Conjugated annihilators -/

variable {ρ : ℝ} {k q m : ℕ} {T : Fin k → Test ρ} {e : Fin q → Orbital} {p : Fin m → E3}
  {w : Fin m → Fin k → ℝ}

/-- `e^{-tM} a(g) e^{tM}`. -/
def cj (T : Fin k → Test ρ) (p : Fin m → E3) (w : Fin m → Fin k → ℝ) (t : ℝ) (g : Orbital)
    (n : ℕ) : Sec (n + 1) →L[ℂ] Sec n :=
  expOp (-t) (siteOp T p w) n ∘L ann g ∘L expOp t (siteOp T p w) (n + 1)

/-- `B = cj - a`. -/
theorem rotB_apply (t : ℝ) (j : Fin m) (i : Fin q) (n : ℕ) (v : Sec (n + 1)) :
    rotB T e p w t j i n v
      = cj T p w t (shiftOrb (p j) (e i)) n v - ann (shiftOrb (p j) (e i)) v := rfl

/-- `e^{tM} e^{-tM} = 1`. -/
theorem expOp_cancel (t : ℝ) (n : ℕ) (v : Sec n) :
    expOp t (siteOp T p w) n (expOp (-t) (siteOp T p w) n v) = v :=
  exp_cancel (siteOp T p w n) t v

/-- Conjugated annihilators anticommute. -/
theorem cj_anti (t : ℝ) (g h : Orbital) (n : ℕ) (v : Sec (n + 2)) :
    cj T p w t g n (cj T p w t h (n + 1) v) = -cj T p w t h n (cj T p w t g (n + 1) v) := by
  simp only [cj, ContinuousLinearMap.comp_apply, expOp_cancel]
  rw [ann_ann, map_neg]

/-- Only the operator of the site of the mode acts. -/
theorem cj_site (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) (t : ℝ)
    (j : Fin m) (i : Fin q) (n : ℕ) (v : Sec (n + 1)) :
    cj T p w t (shiftOrb (p j) (e i)) n v
      = NormedSpace.exp (((-t : ℝ) : ℂ) • siteM T p w j n) (ann (shiftOrb (p j) (e i))
          (NormedSpace.exp ((t : ℂ) • siteM T p w j (n + 1)) v)) := by
  have h := congrArg (fun A : Sec (n + 1) →L[ℂ] Sec n => A v)
    (rotB_eq_rot (w := w) he hp t j i n)
  simp only [rot, sub_apply, ContinuousLinearMap.comp_apply] at h
  rw [rotB_apply] at h
  exact sub_left_inj.1 h

/-- A mode of another site passes through the exponential of a site. -/
theorem ann_exp_site (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
    {j l : Fin m} (hjl : l ≠ j) (i : Fin q) (s : ℝ) (n : ℕ) (v : Sec (n + 1)) :
    ann (shiftOrb (p l) (e i)) (NormedSpace.exp ((s : ℂ) • siteM T p w j (n + 1)) v)
      = NormedSpace.exp ((s : ℂ) • siteM T p w j n) (ann (shiftOrb (p l) (e i)) v) := by
  have h : (ann (shiftOrb (p l) (e i)) : Sec (n + 1) →L[ℂ] Sec n)
      ∘L ((s : ℂ) • siteM T p w j (n + 1))
      = ((s : ℂ) • siteM T p w j n) ∘L ann (shiftOrb (p l) (e i)) := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    refine congrArg _ (ann_siteM he j (fun i' => ?_) n)
    exact (orth_sites he hp).2 (i := (l, i)) (j := (j, i'))
      (fun hc => hjl (Prod.ext_iff.1 hc).1)
  exact congrArg (fun A : Sec (n + 1) →L[ℂ] Sec n => A v) (exp_intertwine _ _ _ h)

/-- A mode of another site anticommutes with the conjugated annihilator of a site. -/
theorem cj_far (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) (t : ℝ)
    {j l : Fin m} (hjl : l ≠ j) (i i' : Fin q) (n : ℕ) (v : Sec (n + 2)) :
    ann (shiftOrb (p l) (e i')) (cj T p w t (shiftOrb (p j) (e i)) (n + 1) v)
      = -cj T p w t (shiftOrb (p j) (e i)) n (ann (shiftOrb (p l) (e i')) v) := by
  rw [cj_site he hp, cj_site he hp, ann_exp_site he hp hjl, ann_ann, map_neg,
    ann_exp_site he hp hjl]

/-- `{a(e_{jl}), B_{ji}(t)}`. -/
def rop (T : Fin k → Test ρ) (e : Fin q → Orbital) (p : Fin m → E3) (w : Fin m → Fin k → ℝ)
    (t : ℝ) (j : Fin m) (i l : Fin q) (n : ℕ) : Sec (n + 2) →L[ℂ] Sec n :=
  ann (shiftOrb (p j) (e l)) ∘L rotB T e p w t j i (n + 1)
    + rotB T e p w t j i n ∘L ann (shiftOrb (p j) (e l))

/-- The sum of the two orderings of `a~(e_{ji})` and `B_{j'l}`. -/
theorem cj_B (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) (t : ℝ)
    (j l : Fin m) (i i' : Fin q) (n : ℕ) (v : Sec (n + 2)) :
    cj T p w t (shiftOrb (p j) (e i)) n (rotB T e p w t l i' (n + 1) v)
        + rotB T e p w t l i' n (cj T p w t (shiftOrb (p j) (e i)) (n + 1) v)
      = if l = j then -rop T e p w t j i i' n v else 0 := by
  have key : cj T p w t (shiftOrb (p j) (e i)) n (rotB T e p w t l i' (n + 1) v)
        + rotB T e p w t l i' n (cj T p w t (shiftOrb (p j) (e i)) (n + 1) v)
      = -(cj T p w t (shiftOrb (p j) (e i)) n (ann (shiftOrb (p l) (e i')) v)
        + ann (shiftOrb (p l) (e i')) (cj T p w t (shiftOrb (p j) (e i)) (n + 1) v)) := by
    rw [rotB_apply, rotB_apply, map_sub, cj_anti t (shiftOrb (p l) (e i'))]
    abel
  rw [key]
  split_ifs with h
  · subst h
    refine congrArg Neg.neg ?_
    simp only [rop, add_apply, ContinuousLinearMap.comp_apply, rotB_apply,
      map_sub]
    rw [ann_ann (shiftOrb (p l) (e i)) (shiftOrb (p l) (e i')) v]
    abel
  · rw [cj_far he hp t h, add_neg_cancel, neg_zero]

/-- The field of a rotated vector. -/
theorem fld_rot (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
    (hw : IsWeight w) (t : ℝ) {n : ℕ} (Φ : Sec (n + 1)) (σ : Fin 2) :
    ∀ᵐ x, fld (expOp t (siteOp T p w) (n + 1) Φ) x σ
      = expOp t (siteOp T p w) n (fld Φ x σ
          + ∑ j, ∑ i, ((shiftOrb (p j) (e i)) x σ) • rotB T e p w t j i n Φ) := by
  filter_upwards [conj_fld he hp hw t Φ σ] with x hx
  rw [← hx, expOp_cancel]

/-- The field of `B Ψ`: `a(x) B_{ji} = -B_{ji} a(x) + Σ_l e_{jl}(x) {a(e_{jl}), B_{ji}}`. -/
theorem fld_rotB (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
    (hw : IsWeight w) (t : ℝ) {n : ℕ} (Ψ : Sec (n + 2)) (j : Fin m) (i : Fin q) (σ : Fin 2) :
    ∀ᵐ x, fld (rotB T e p w t j i (n + 1) Ψ) x σ
      = -rotB T e p w t j i n (fld Ψ x σ)
        + ∑ l, ((shiftOrb (p j) (e l)) x σ) • rop T e p w t j i l n Ψ := by
  set g := shiftOrb (p j) (e i) with hg
  set Ξ : Sec (n + 1) := ann g (expOp t (siteOp T p w) (n + 2) Ψ) with hΞ
  have h0 : rotB T e p w t j i (n + 1) Ψ
      = expOp (-t) (siteOp T p w) (n + 1) Ξ - ann g Ψ := rfl
  have h1 := fld_sub (expOp (-t) (siteOp T p w) (n + 1) Ξ) (ann g Ψ) σ
  have h2 := ann_fld g Ψ σ
  have h3 := fld_rot he hp hw (-t) Ξ σ
  have h4 := ann_fld g (expOp t (siteOp T p w) (n + 2) Ψ) σ
  have h5 := fld_rot he hp hw t Ψ σ
  filter_upwards [h1, h2, h3, h4, h5] with x c1 c2 c3 c4 c5
  have d2 : fld (ann g Ψ : Sec (n + 1)) x σ = -ann g (fld Ψ x σ) := by rw [c2, neg_neg]
  have d4 : fld Ξ x σ = -ann g (fld (expOp t (siteOp T p w) (n + 2) Ψ) x σ) := by
    rw [hΞ, c4, neg_neg]
  -- the first part
  have A : expOp (-t) (siteOp T p w) n (fld Ξ x σ)
      = -cj T p w t g n (fld Ψ x σ)
        - ∑ l, ∑ i', ((shiftOrb (p l) (e i')) x σ)
          • cj T p w t g n (rotB T e p w t l i' (n + 1) Ψ) := by
    rw [d4, c5, map_neg,
      show expOp (-t) (siteOp T p w) n (ann g (expOp t (siteOp T p w) (n + 1)
          (fld Ψ x σ + ∑ l, ∑ i', ((shiftOrb (p l) (e i')) x σ)
            • rotB T e p w t l i' (n + 1) Ψ)))
        = cj T p w t g n (fld Ψ x σ + ∑ l, ∑ i', ((shiftOrb (p l) (e i')) x σ)
            • rotB T e p w t l i' (n + 1) Ψ) from rfl]
    simp only [map_add, map_sum, map_smul]
    abel
  have B : ∀ l i', expOp (-t) (siteOp T p w) n (rotB T e p w (-t) l i' n Ξ)
      = -rotB T e p w t l i' n (cj T p w t g (n + 1) Ψ) := by
    intro l i'
    set g' := shiftOrb (p l) (e i') with hg'
    have e1 : expOp (-t) (siteOp T p w) n (rotB T e p w (-t) l i' n Ξ)
        = ann g' (expOp (-t) (siteOp T p w) (n + 1) Ξ)
          - expOp (-t) (siteOp T p w) n (ann g' Ξ) := by
      rw [rotB_apply, map_sub]
      simp only [cj, ContinuousLinearMap.comp_apply, neg_neg, ← hg']
      refine congrArg (· - _) ?_
      have := expOp_cancel (T := T) (p := p) (w := w) (-t) n
      simp only [neg_neg] at this
      exact this _
    have e2 : expOp (-t) (siteOp T p w) (n + 1) Ξ = cj T p w t g (n + 1) Ψ := rfl
    have e3 : expOp (-t) (siteOp T p w) n (ann g' Ξ)
        = cj T p w t g' n (cj T p w t g (n + 1) Ψ) := by
      simp only [cj, ContinuousLinearMap.comp_apply, expOp_cancel, hΞ]
    rw [e1, e2, e3, rotB_apply, ← hg']
    abel
  have C : expOp (-t) (siteOp T p w) n (fld Ξ x σ
        + ∑ l, ∑ i', ((shiftOrb (p l) (e i')) x σ) • rotB T e p w (-t) l i' n Ξ)
      = -cj T p w t g n (fld Ψ x σ)
        - ∑ l, ∑ i', ((shiftOrb (p l) (e i')) x σ)
          • (cj T p w t g n (rotB T e p w t l i' (n + 1) Ψ)
            + rotB T e p w t l i' n (cj T p w t g (n + 1) Ψ)) := by
    rw [map_add, A]
    simp only [map_sum, map_smul, B, smul_neg, smul_add, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    abel
  have D : ∑ l, ∑ i', ((shiftOrb (p l) (e i')) x σ)
        • (cj T p w t g n (rotB T e p w t l i' (n + 1) Ψ)
          + rotB T e p w t l i' n (cj T p w t g (n + 1) Ψ))
      = -∑ i', ((shiftOrb (p j) (e i')) x σ) • rop T e p w t j i i' n Ψ := by
    simp only [hg, cj_B he hp]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, smul_neg, Finset.sum_neg_distrib]
    · intro l _ hl
      simp only [ite_eq_right hl, smul_zero, Finset.sum_const_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [h0, c1, c3, C, D, d2, rotB_apply, ← hg]
  abel

end Results.Wall.TwoPairAux
