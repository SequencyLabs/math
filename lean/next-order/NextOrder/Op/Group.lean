module

public import NextOrder.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The group `e^{isA}` of a bounded operator

`prop A s = e^{isA}` is `Kinetic.evol` with another normalisation of the time.  This file translates
the facts about `Kinetic.evol` and proves

* `duhamel_mem`: commutators with the group.  If a closed subspace `R` of `H × H` (the graph of an
  unbounded operator `L`) satisfies `(u,v) ∈ R → (Au, Av + Bu) ∈ R`, that is `LA = AL + B`, then
  `L e^{isA}u = e^{isA}Lu + i∫_0^s e^{i(s-r)A} B e^{irA}u dr`;
* `duhamel_error`: an approximate solution of `ψ' = iAψ` is close to `e^{isA}ψ(0)`.

The last section contains the same facts for the Hamiltonians `ham h m U` and the groups `Ug h m U`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos evol fourierMul mulFn evol_add evol_smul hasDerivAt_evol hasDerivAt_evol_apply
  eq_evol_apply_of_hasDerivAt evol_apply_of_intertwine norm_evol_apply inner_evol_left
  norm_evol_le_one evol_add_smul_one evol_apply_of_apply_eq_smul commute_evol_right
  hasDerivAt_clm_apply isSelfAdjoint_mulFn isSelfAdjoint_fourierMul fourierMul_const mulFn_const
  exp_smul_fourierMul exp_eq_fourierChar)
open scoped InnerProductSpace ENNReal

namespace NextOrder.Op

/-! ## The group -/

section Banach

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

@[simp] theorem prop_zero (A : H →L[ℂ] H) : prop A 0 = 1 := by simp [prop]

/-- `e^{is(cA)} = e^{i(cs)A}`. -/
theorem prop_smul (c : ℝ) (A : H →L[ℂ] H) (s : ℝ) : prop ((c : ℂ) • A) s = prop A (c * s) := by
  rw [prop, prop, evol_smul]; congr 1; ring

theorem prop_neg (A : H →L[ℂ] H) (s : ℝ) : prop (-A) s = prop A (-s) := by
  simpa using prop_smul (-1) A s

/-- What commutes with `A` commutes with `e^{isA}`. -/
theorem commute_prop {X A : H →L[ℂ] H} (h : Commute X A) (s : ℝ) : Commute X (prop A s) :=
  commute_evol_right h _

variable [CompleteSpace H]

/-- The group law. -/
theorem prop_add (A : H →L[ℂ] H) (s t : ℝ) : prop A (s + t) = prop A s * prop A t := by
  rw [prop, prop, prop, ← evol_add]; congr 1; ring

theorem prop_add_apply (A : H →L[ℂ] H) (s t : ℝ) (u : H) :
    prop A (s + t) u = prop A s (prop A t u) := by rw [prop_add]; rfl

theorem prop_prop_neg (A : H →L[ℂ] H) (s : ℝ) (u : H) : prop A s (prop A (-s) u) = u := by
  rw [← prop_add_apply, add_neg_cancel, prop_zero]; rfl

theorem prop_neg_prop (A : H →L[ℂ] H) (s : ℝ) (u : H) : prop A (-s) (prop A s u) = u := by
  rw [← prop_add_apply, neg_add_cancel, prop_zero]; rfl

/-- `e^{is(A+c)} = e^{isc} e^{isA}`. -/
theorem prop_add_smul_one (A : H →L[ℂ] H) (c : ℂ) (s : ℝ) :
    prop (A + c • 1) s = cexp (I * s * c) • prop A s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [prop, prop, evol_add_smul_one]
  congr 2
  push_cast
  field_simp

/-- Eigenvectors. -/
theorem prop_apply_of_apply_eq_smul {A : H →L[ℂ] H} {f : H} {c : ℂ} (h : A f = c • f) (s : ℝ) :
    prop A s f = cexp (I * s * c) • f := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [prop, evol_apply_of_apply_eq_smul h]
  congr 2
  push_cast
  field_simp

@[fun_prop] theorem continuous_prop (A : H →L[ℂ] H) : Continuous (prop A) := by
  unfold prop; fun_prop

theorem continuous_prop_apply (A : H →L[ℂ] H) (u : H) : Continuous fun s => prop A s u :=
  (continuous_prop A).clm_apply continuous_const

/-- `d/ds e^{isA} = iA e^{isA}` in norm. -/
theorem hasDerivAt_prop (A : H →L[ℂ] H) (s : ℝ) :
    HasDerivAt (prop A) (I • (A * prop A s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => -(s / (2 * Real.pi))) (-(1 / (2 * Real.pi))) s :=
    ((hasDerivAt_id s).div_const _).neg
  refine ((hasDerivAt_evol A _).scomp s h1).congr_deriv ?_
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- `d/ds e^{isA}u = iA e^{isA}u`. -/
theorem hasDerivAt_prop_apply (A : H →L[ℂ] H) (u : H) (s : ℝ) :
    HasDerivAt (fun s => prop A s u) (I • A (prop A s u)) s := by
  simpa using hasDerivAt_clm_apply (hasDerivAt_prop A s) (hasDerivAt_const s u)

omit [CompleteSpace H] in
/-- `A e^{isA}u = e^{isA}Au`. -/
theorem apply_prop_apply (A : H →L[ℂ] H) (s : ℝ) (u : H) : A (prop A s u) = prop A s (A u) :=
  congrArg (fun T : H →L[ℂ] H => T u) (commute_prop (Commute.refl A) s).eq

/-- Uniqueness: `ψ' = iAψ` has only the solutions `ψ(s) = e^{isA}ψ(0)`. -/
theorem eq_prop_apply {A : H →L[ℂ] H} {ψ : ℝ → H} (h : ∀ s, HasDerivAt ψ (I • A (ψ s)) s)
    (s : ℝ) : ψ s = prop A s (ψ 0) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ψ (-(2 * Real.pi * t)))
      ((-(2 * Real.pi * I) : ℂ) • A (ψ (-(2 * Real.pi * t)))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(2 * Real.pi * t)) (-(2 * Real.pi)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * Real.pi)).fun_neg
    refine ((h _).scomp t h1).congr_deriv ?_
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have h3 := eq_evol_apply_of_hasDerivAt h2 (-(s / (2 * Real.pi)))
  have h4 : -(2 * Real.pi * -(s / (2 * Real.pi))) = s := by field_simp
  simp only [mul_zero, neg_zero, h4] at h3
  exact h3

/-- Intertwining: `A V = V B` implies `e^{isA}V = V e^{isB}`. -/
theorem prop_apply_of_intertwine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {A : H →L[ℂ] H} {B : F →L[ℂ] F} {V : F →L[ℂ] H}
    (h : ∀ f, A (V f) = V (B f)) (s : ℝ) (f : F) : prop A s (V f) = V (prop B s f) :=
  evol_apply_of_intertwine h _ f

/-- A closed subspace that is invariant under `T` is invariant under `e^{isT}`. -/
theorem prop_mem {R : Submodule ℂ H} (hR : IsClosed (R : Set H)) {T : H →L[ℂ] H}
    (h : ∀ x ∈ R, T x ∈ R) (s : ℝ) {x : H} (hx : x ∈ R) : prop T s x ∈ R := by
  have : CompleteSpace R := hR.completeSpace_coe
  let TR : R →L[ℂ] R := (T.comp R.subtypeL).codRestrict R fun x => h x x.2
  have := prop_apply_of_intertwine (A := T) (B := TR) (V := R.subtypeL) (fun f => rfl) s ⟨x, hx⟩
  change prop T s x = _ at this
  rw [this]
  exact (prop TR _ _).2

/-- The integrand of Duhamel's formula is continuous. -/
theorem continuous_prop_comp (A B : H →L[ℂ] H) (s : ℝ) (u : H) :
    Continuous fun r => prop A (s - r) (B (prop A r u)) := by
  have h := continuous_prop A
  exact (h.comp (continuous_const.sub continuous_id)).clm_apply
    (B.continuous.comp (h.clm_apply continuous_const))

/-- **Commutators with the group.**  Let `R` be a closed subspace of `H × H` with
`(u,v) ∈ R → (Au, Av + Bu) ∈ R`.  Then for `(u,v) ∈ R` also
`(e^{isA}u, e^{isA}v + i∫_0^s e^{i(s-r)A}Be^{irA}u dr) ∈ R`. -/
theorem duhamel_mem {R : Submodule ℂ (H × H)} (hR : IsClosed (R : Set (H × H))) {A B : H →L[ℂ] H}
    (h : ∀ u v, (u, v) ∈ R → (A u, A v + B u) ∈ R) (s : ℝ) {u v : H} (huv : (u, v) ∈ R) :
    (prop A s u, prop A s v + I • ∫ r in (0 : ℝ)..s, prop A (s - r) (B (prop A r u))) ∈ R := by
  let T : H × H →L[ℂ] H × H := (A.comp (ContinuousLinearMap.fst ℂ H H)).prod
    (A.comp (ContinuousLinearMap.snd ℂ H H) + B.comp (ContinuousLinearMap.fst ℂ H H))
  have hc : Continuous fun r => prop A (-r) (B (prop A r u)) := by
    simpa using continuous_prop_comp A B 0 u
  let J : ℝ → H := fun s => ∫ r in (0 : ℝ)..s, prop A (-r) (B (prop A r u))
  have hJ : ∀ s, HasDerivAt J (prop A (-s) (B (prop A s u))) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  let ψ : ℝ → H × H := fun s => (prop A s u, prop A s v + I • prop A s (J s))
  have hψ : ∀ s, HasDerivAt ψ (I • T (ψ s)) s := by
    intro s
    have h2 := hasDerivAt_clm_apply (hasDerivAt_prop A s) (hJ s)
    have h4 := HasDerivAt.prodMk (hasDerivAt_prop_apply A u s)
      ((hasDerivAt_prop_apply A v s).fun_add (h2.fun_const_smul I))
    refine HasDerivAt.congr_deriv (f := ψ) h4 ?_
    simp only [T, ψ, prop_prop_neg]
    ext <;> simp [smul_add, add_assoc]
  have h0 : ψ 0 = (u, v) := by simp [ψ, J, prop_zero]
  have h1 := eq_prop_apply hψ s
  rw [h0] at h1
  have h2 : ψ s ∈ R := by
    rw [h1]
    exact prop_mem hR (fun x hx => h x.1 x.2 hx) s huv
  have h5 : ∫ r in (0 : ℝ)..s, prop A (s - r) (B (prop A r u)) = prop A s (J s) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [sub_eq_add_neg, prop_add]
    rfl
  rw [h5]
  exact h2

end Banach

/-! ## Self-adjoint generators -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H}

/-- `e^{isA}` preserves the norm. -/
theorem norm_prop_apply (hA : IsSelfAdjoint A) (s : ℝ) (u : H) : ‖prop A s u‖ = ‖u‖ :=
  norm_evol_apply hA _ u

theorem norm_prop_le_one (hA : IsSelfAdjoint A) (s : ℝ) : ‖prop A s‖ ≤ 1 := norm_evol_le_one hA _

/-- `⟨e^{isA}u, v⟩ = ⟨u, e^{-isA}v⟩`. -/
theorem inner_prop_left (hA : IsSelfAdjoint A) (s : ℝ) (u v : H) :
    ⟪prop A s u, v⟫_ℂ = ⟪u, prop A (-s) v⟫_ℂ := by
  rw [prop, inner_evol_left hA, prop]; congr 3; ring

/-- `⟨u, e^{isA}v⟩ = ⟨e^{-isA}u, v⟩`. -/
theorem inner_prop_right (hA : IsSelfAdjoint A) (s : ℝ) (u v : H) :
    ⟪u, prop A s v⟫_ℂ = ⟪prop A (-s) u, v⟫_ℂ := by rw [inner_prop_left hA, neg_neg]

/-- **Approximate solutions.**  If `ψ' = iAψ + r` with `‖r(σ)‖ ≤ M` for `|σ| ≤ |s|`, then
`‖e^{isA}ψ(0) - ψ(s)‖ ≤ |s| M`. -/
theorem duhamel_error (hA : IsSelfAdjoint A) {ψ r : ℝ → H}
    (hψ : ∀ s, HasDerivAt ψ (I • A (ψ s) + r s) s) {s M : ℝ} (hr : ∀ σ, |σ| ≤ |s| → ‖r σ‖ ≤ M) :
    ‖prop A s (ψ 0) - ψ s‖ ≤ |s| * M := by
  have hd : ∀ σ : ℝ, HasDerivAt (fun σ => prop A (s - σ) (ψ σ)) (prop A (s - σ) (r σ)) σ := by
    intro σ
    have h1 : HasDerivAt (fun σ : ℝ => s - σ) (-1) σ := (hasDerivAt_id' σ).const_sub s
    refine (hasDerivAt_clm_apply ((hasDerivAt_prop A (s - σ)).scomp σ h1) (hψ σ)).congr_deriv ?_
    have h2 := apply_prop_apply A (s - σ) (ψ σ)
    simp only [Function.comp_apply, neg_one_smul, neg_apply, smul_apply, mul_apply_eq_comp, h2,
      map_add, map_smul, neg_add_cancel_left]
  have h1 := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := M)
    (fun σ _ => (hd σ).hasDerivWithinAt) (fun σ hσ => by
      rw [norm_prop_apply hA]
      refine hr σ ?_
      have := abs_sub_left_of_mem_uIcc hσ
      simpa using this) left_mem_uIcc right_mem_uIcc
  simp only [sub_self, prop_zero, sub_zero, one_apply_eq_self, Real.norm_eq_abs] at h1
  rw [norm_sub_rev, mul_comm]
  exact h1

theorem isSelfAdjoint_sub {B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (A - B) := hA.sub hB

theorem isSelfAdjoint_real_smul (hA : IsSelfAdjoint A) (c : ℝ) : IsSelfAdjoint ((c : ℂ) • A) :=
  IsSelfAdjoint.smul (Complex.conj_ofReal _) hA

end Hilbert

/-! ## The Hamiltonians -/

section Ham

variable {d : ℕ}

theorem isSelfAdjoint_opX (F : Pos d → ℝ) : IsSelfAdjoint (opX F) := isSelfAdjoint_mulFn F

theorem isSelfAdjoint_opP (h : ℝ) (G : Pos d → ℝ) : IsSelfAdjoint (opP h G) :=
  isSelfAdjoint_fourierMul _

theorem isSelfAdjoint_ham (h : ℝ) (m U : Pos d → ℝ) : IsSelfAdjoint (ham h m U) :=
  isSelfAdjoint_sub (isSelfAdjoint_opP h m) (isSelfAdjoint_opX U)

theorem isSelfAdjoint_hamh (h : ℝ) (m U : Pos d → ℝ) : IsSelfAdjoint (hamh h m U) :=
  isSelfAdjoint_real_smul (isSelfAdjoint_ham h m U) _

/-- `e^{itH/h}` is `e^{isH}` at `s = t/h`. -/
theorem Ug_eq_prop (h : ℝ) (m U : Pos d → ℝ) (t : ℝ) : Ug h m U t = prop (ham h m U) (h⁻¹ * t) :=
  prop_smul _ _ _

@[simp] theorem Ug_zero (h : ℝ) (m U : Pos d → ℝ) : Ug h m U 0 = 1 := prop_zero _

theorem Ug_add_apply (h : ℝ) (m U : Pos d → ℝ) (s t : ℝ) (u : L2 d) :
    Ug h m U (s + t) u = Ug h m U s (Ug h m U t u) := prop_add_apply _ s t u

theorem norm_Ug_apply (h : ℝ) (m U : Pos d → ℝ) (t : ℝ) (u : L2 d) : ‖Ug h m U t u‖ = ‖u‖ :=
  norm_prop_apply (isSelfAdjoint_hamh h m U) t u

theorem inner_Ug_left (h : ℝ) (m U : Pos d → ℝ) (t : ℝ) (u v : L2 d) :
    ⟪Ug h m U t u, v⟫_ℂ = ⟪u, Ug h m U (-t) v⟫_ℂ := inner_prop_left (isSelfAdjoint_hamh h m U) t u v

theorem inner_Ug_right (h : ℝ) (m U : Pos d → ℝ) (t : ℝ) (u v : L2 d) :
    ⟪u, Ug h m U t v⟫_ℂ = ⟪Ug h m U (-t) u, v⟫_ℂ :=
  inner_prop_right (isSelfAdjoint_hamh h m U) t u v

theorem continuous_Ug (h : ℝ) (m U : Pos d → ℝ) : Continuous (Ug h m U) := continuous_prop _

theorem continuous_Ug_apply (h : ℝ) (m U : Pos d → ℝ) (u : L2 d) :
    Continuous fun t => Ug h m U t u := continuous_prop_apply _ u

/-- A constant potential: `m(hD) - c`. -/
theorem ham_const (h : ℝ) (m : Pos d → ℝ) (c : ℝ) :
    ham h m (fun _ => c) = opP h m + (-c : ℂ) • 1 := by
  rw [ham, opX, mulFn_const, sub_eq_add_neg]
  exact congrArg _ (neg_smul (c : ℂ) (1 : L2 d →L[ℂ] L2 d)).symm

/-- The free evolution is a Fourier multiplier. -/
theorem prop_opP {h : ℝ} {G : Pos d → ℝ}
    (hG : MemLp (fun ζ => (G ((2 * Real.pi * h) • ζ) : ℂ)) ∞ (volume : Measure (Pos d))) (s : ℝ) :
    prop (opP h G) s =
      fourierMul fun ζ => cexp (I * ((s * G ((2 * Real.pi * h) • ζ) : ℝ) : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [prop, opP, evol, exp_smul_fourierMul hG]
  congr 1 with ζ
  congr 1
  push_cast
  field_simp

end Ham

end NextOrder.Op
