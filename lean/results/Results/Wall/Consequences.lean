import Results.Wall.Main
import Results.Wall.HartreeFock
import D69N.Foundations.Dilation

/-! What `Results.Wall.target` says about energies and overlaps.

* `energyTarget`, `span_of_determinants`: every normalized state in the span of at most `exp(cN)`
  determinants has energy at least `inf H + cN`;
* `correlation_energy`: the Hartree-Fock energy is at least `inf H + κN`;
* `ground_state_overlap`, `overlap`: a ground state, if there is one, and every state composed of energies
  up to `inf H + bN` has overlap at most `exp(-dN)` with every determinant;
* `ci_fixed`, `ci_fraction`: truncated configuration interaction;
* `claim3_literal_false`: the overlap statement is false for states whose mean energy is close to `inf H`.

The first part: `lowEnergySpace` is the spectral subspace; on its complement the form of `A - e` is at
least `Λ`.  Only the bounded functional calculus of Mathlib is used.  Written by the third final reader
(`notes/A/FINAL-READ-3.md`). -/

set_option autoImplicit false

open D69N Results.Wall Results.Wall.LowBandAux

noncomputable section

namespace Results.Wall.Consequences

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The resolvent `(T - e + η)⁻¹` as a bounded operator, with its relation to the form. -/
theorem exists_res {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ} (h : IsClosedForm ι a) {e η : ℝ}
    (hη : 0 < η) (hlow : ∀ u, e * ‖ι u‖ ^ 2 ≤ (a u u).re) :
    ∃ (S : H →L[ℂ] V), ∀ g v,
      a (S g) v + ((η - e : ℝ) : ℂ) * inner ℂ (ι (S g)) (ι v) = inner ℂ g (ι v) := by
  obtain ⟨c, hc, s, hs⟩ := h.garding
  set q : ℝ := η + |e + s| with hq
  have hq0 : 0 < q := by positivity
  have hcoer : ∀ u, η / q * c * ‖u‖ ^ 2 ≤ (a u u).re + (η - e) * ‖ι u‖ ^ 2 := by
    intro u
    have h1 := hs u
    have h2 := hlow u
    have hn := sq_nonneg ‖ι u‖
    have hr0 : 0 < η / q := by positivity
    have hrq : η / q * q = η := div_mul_cancel₀ _ hq0.ne'
    have hr1 : η / q ≤ 1 := (div_le_one hq0).mpr (le_add_of_nonneg_right (abs_nonneg _))
    have h3 : η / q * (e + s) ≤ η := by
      calc η / q * (e + s) ≤ η / q * q := by
            gcongr
            exact (le_abs_self _).trans (le_add_of_nonneg_left hη.le)
        _ = η := hrq
    generalize η / q = r at *
    have h4 := mul_le_mul_of_nonneg_left h1 hr0.le
    have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hr1)
    have h6 := mul_le_mul_of_nonneg_right h3 hn
    linarith
  set B : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin a +
    ((η - e : ℝ) : ℂ) • (ContinuousLinearMap.adjoint ι ∘L ι) with hB
  have hBv : ∀ u v, inner ℂ (B u) v
      = a u v + ((η - e : ℝ) : ℂ) * inner ℂ (ι u) (ι v) := by
    intro u v
    rw [hB, add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, Complex.conj_ofReal,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
  have hunit : IsUnit B := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map B
      (c := ⟨η / q * c, by positivity⟩) (by exact_mod_cast (by positivity : 0 < η / q * c))
      fun u ↦ ?_
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hBv, inner_self_eq_norm_sq_to_K]
    simp only [Complex.add_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact (mul_comm _ _).trans_le (hcoer u)
  obtain ⟨B', hB'⟩ := hunit.exists_right_inv
  refine ⟨B' ∘L ContinuousLinearMap.adjoint ι, fun g v => ?_⟩
  rw [← hBv]
  have h1 : B (B' (ContinuousLinearMap.adjoint ι g)) = ContinuousLinearMap.adjoint ι g :=
    congrArg (fun X : V →L[ℂ] V => X (ContinuousLinearMap.adjoint ι g)) hB'
  rw [ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.adjoint_inner_left]

/-- **Spectral subspace.** For the operator `T` of a closed form with lower bound `e`:
`a(u,u) - e ‖u‖² ≥ Λ ‖u - P u‖²`, with `P` the projection onto the closure of
`lowEnergySpace T e Λ`. -/
theorem band_form {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ} (h : IsClosedForm ι a)
    {T : H →ₗ.[ℂ] H} (hT : IsFormOperator ι a T) {e Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlow : ∀ u, e * ‖ι u‖ ^ 2 ≤ (a u u).re) (u : V) (m : H)
    (hm : m ∈ (lowEnergySpace T e Λ).topologicalClosure)
    (hm' : ∀ w ∈ lowEnergySpace T e Λ, inner ℂ (ι u - m) w = 0) :
    Λ * ‖ι u - m‖ ^ 2 ≤ (a u u).re - e * ‖ι u‖ ^ 2 := by
  suffices H1 : ∀ η : ℝ, 0 < η →
      (η + Λ) * ‖ι u - m‖ ^ 2 ≤ (a u u).re + (η - e) * ‖ι u‖ ^ 2 by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := H1 (ε / (‖ι u‖ ^ 2 + 1)) (by positivity)
    have h2 : ε / (‖ι u‖ ^ 2 + 1) * ‖ι u‖ ^ 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖ι u‖]
    have h3 : 0 ≤ ε / (‖ι u‖ ^ 2 + 1) * ‖ι u - m‖ ^ 2 := by positivity
    nlinarith
  intro η hη
  obtain ⟨S, hS⟩ := exists_res h hη hlow
  have hηΛ : 0 < η + Λ := by linarith
  set σ : ℝ := (η + Λ)⁻¹ with hσ
  have hσ0 : 0 < σ := inv_pos.2 hηΛ
  -- the shifted form
  set as : V → V → ℂ := fun u v => a u v + ((η - e : ℝ) : ℂ) * inner ℂ (ι u) (ι v) with has
  have hherm : ∀ u v, as u v = starRingEnd ℂ (as v u) := fun u v => by
    simp only [has, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]
    rw [← h.hermitian]
  have hself : ∀ x : H, (inner ℂ x x : ℂ).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hre : ∀ u, (as u u).re = (a u u).re + (η - e) * ‖ι u‖ ^ 2 := fun u => by
    simp only [has, Complex.add_re, Complex.re_ofReal_mul, hself]
  have hge : ∀ u, η * ‖ι u‖ ^ 2 ≤ (as u u).re := fun u => by
    rw [hre]; linarith [hlow u]
  set R : H →L[ℂ] H := ι ∘L S with hR
  have hRS : ∀ g, R g = ι (S g) := fun g => rfl
  have hRsa : IsSelfAdjoint R := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro g g'
    change inner ℂ (R g) g' = inner ℂ g (R g')
    rw [hRS, hRS, ← hS g (S g'), ← inner_conj_symm, ← hS g' (S g)]
    exact (hherm _ _).symm
  have hRpos : ∀ g, (as (S g) (S g)).re = (inner ℂ g (R g) : ℂ).re := fun g => by
    rw [hRS, ← hS]
  have hRn : ‖R‖ ≤ η⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hη.le) fun g => ?_
    have h1 := hge (S g)
    rw [hRpos, ← hRS] at h1
    have h2 : (inner ℂ g (R g) : ℂ).re ≤ ‖g‖ * ‖R g‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [inv_mul_eq_div, le_div_iff₀ hη]
    rcases (norm_nonneg (R g)).lt_or_eq with h0 | h0
    · have h3 : ‖R g‖ * (‖R g‖ * η) ≤ ‖R g‖ * ‖g‖ := by nlinarith
      exact le_of_mul_le_mul_left h3 h0
    · rw [← h0]; simp
  have hspec : ∀ x ∈ spectrum ℝ R, x ≤ η⁻¹ := fun x hx =>
    (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hRn)
  -- the operator
  have hTR : ∀ g, ∃ hf : R g ∈ T.domain, T ⟨R g, hf⟩ = g - ((η - e : ℝ) : ℂ) • R g := fun g => by
    refine hT.exists_apply_eq (u := S g) fun v => ?_
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, ← hS g v, hRS]
    ring
  -- the functions
  set k : ℝ → ℝ := fun r => max (r - σ) 0 with hk
  set i : ℝ → ℝ := fun r => (max r σ)⁻¹ with hi
  have hkc : Continuous k := by fun_prop
  have hic : Continuous i := by
    refine Continuous.inv₀ (continuous_id.max continuous_const) fun r => ?_
    exact (lt_max_of_lt_right hσ0).ne'
  have hk0 : ∀ r, 0 ≤ k r := fun r => le_max_right _ _
  have hri : ∀ r, r * i r * k r = k r := fun r => by
    rcases le_or_gt r σ with h1 | h1
    · have : k r = 0 := by simp only [hk]; exact max_eq_right (by linarith)
      rw [this, mul_zero]
    · have : r * i r = 1 := by
        simp only [hi]
        rw [max_eq_left h1.le]
        exact mul_inv_cancel₀ (hσ0.trans h1).ne'
      rw [this, one_mul]
  set F : ℕ → ℝ → ℝ := fun n r => (i r - η) ^ n * k r with hF
  have hFc : ∀ n, Continuous (F n) := fun n => ((hic.sub continuous_const).pow n).mul hkc
  have hFb : ∀ n, ∀ x ∈ spectrum ℝ R, ‖F n x‖ ≤ η⁻¹ * Λ ^ n := by
    intro n x hx
    have hx1 := hspec x hx
    rcases le_or_gt x σ with h1 | h1
    · have : k x = 0 := by simp only [hk]; exact max_eq_right (by linarith)
      simp only [hF, this, mul_zero, norm_zero]
      positivity
    · have hx0 : 0 < x := hσ0.trans h1
      have e1 : i x = x⁻¹ := by simp only [hi]; rw [max_eq_left h1.le]
      have e2 : x⁻¹ ≤ η + Λ := by
        have := inv_anti₀ hσ0 h1.le
        rwa [hσ, inv_inv] at this
      have e3 : η ≤ x⁻¹ := by
        have := inv_anti₀ hx0 hx1
        rwa [inv_inv] at this
      have e4 : k x ≤ η⁻¹ := max_le (by linarith) (inv_nonneg.2 hη.le)
      simp only [hF, norm_mul, norm_pow, e1, Real.norm_eq_abs]
      rw [abs_of_nonneg (sub_nonneg.2 e3), abs_of_nonneg (hk0 x), mul_comm]
      exact mul_le_mul e4 (pow_le_pow_left₀ (sub_nonneg.2 e3) (by linarith) n)
        (pow_nonneg (sub_nonneg.2 e3) n) (inv_nonneg.2 hη.le)
  -- `k(R) g` is in the low-energy space
  have hmem : ∀ g, cfc k R g ∈ lowEnergySpace T e Λ := by
    intro g
    refine ⟨fun n => cfc (F n) R g, ⟨by simp [hF], fun n => ?_⟩, η⁻¹ * ‖g‖, fun n => ?_⟩
    · set w := cfc (fun r => i r * F n r) R g with hw
      have e1 : cfc (F n) R g = R w := by
        have : cfc (F n) R = R * cfc (fun r => i r * F n r) R := by
          conv_rhs => rw [← cfc_id' ℝ R]
          rw [cfc_id' ℝ R]
          nth_rewrite 2 [← cfc_id' ℝ R]
          rw [← cfc_mul (fun r : ℝ => r) (fun r => i r * F n r) R continuousOn_id
            (hic.mul (hFc n)).continuousOn]
          refine cfc_congr fun r _ => ?_
          simp only [hF]
          linear_combination -((i r - η) ^ n) * hri r
        rw [this]; rfl
      obtain ⟨hf, hTf⟩ := hTR w
      have e2 : cfc (F (n + 1)) R = cfc (fun r => i r * F n r) R - η • cfc (F n) R := by
        rw [← cfc_const_mul η (F n) R (hFc n).continuousOn,
          ← cfc_sub (fun r => i r * F n r) (fun r => η * F n r) R
            (hic.mul (hFc n)).continuousOn (continuous_const.mul (hFc n)).continuousOn]
        refine cfc_congr fun r _ => ?_
        simp only [hF]
        ring
      have hf' : cfc (F n) R g ∈ T.domain := by rw [e1]; exact hf
      refine ⟨hf', ?_⟩
      have e3 : T ⟨cfc (F n) R g, hf'⟩ = T ⟨R w, hf⟩ := congrArg T (Subtype.ext e1)
      rw [e3, hTf, e2, sub_apply, smul_apply, e1, ← hw]
      have e4 : (η • R w : H) = (η : ℂ) • R w := (Complex.coe_smul η (R w)).symm
      rw [e4, Complex.ofReal_sub, sub_smul]
      abel
    · have h1 := norm_cfc_le (a := R) (f := F n) (by positivity) (hFb n)
      calc ‖cfc (F n) R g‖ ≤ ‖cfc (F n) R‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (η⁻¹ * Λ ^ n) * ‖g‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by ring
  -- the resolvent is at most `σ` on the complement
  set m' : H := ι u - m with hm'def
  have hRm : (inner ℂ m' (R m') : ℂ).re ≤ σ * ‖m'‖ ^ 2 := by
    have h1 := re_inner_cfc_nonneg (M := R) (fun r => k r - (r - σ)) (by fun_prop)
      (fun x _ => sub_nonneg.2 (le_max_left _ _)) m'
    have h2 : cfc (fun r => k r - (r - σ)) R = cfc k R - (R - (σ : ℂ) • 1) := by
      rw [cfc_sub k (fun r => r - σ) R hkc.continuousOn (by fun_prop),
        cfc_sub (fun r => r) (fun _ => σ) R (by fun_prop) (by fun_prop), cfc_id' ℝ R,
        cfc_const σ R, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [h2, sub_apply, inner_sub_right, hm' _ (hmem m'), sub_apply, inner_sub_right, smul_apply,
      inner_smul_right, one_apply_eq_self] at h1
    simp only [Complex.sub_re, Complex.zero_re, Complex.re_ofReal_mul, hself] at h1
    linarith
  -- Cauchy–Schwarz in the form
  have horth : (inner ℂ m' m : ℂ) = 0 := by
    have hcl : IsClosed {w : H | (inner ℂ m' w : ℂ) = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    exact closure_minimal (fun w hw => hm' w hw) hcl hm
  have hcross : (as (S m') u).re = ‖m'‖ ^ 2 := by
    have : as (S m') u = inner ℂ m' (ι u) := hS m' u
    rw [this, show ι u = m' + m by rw [hm'def]; abel, inner_add_right, horth, add_zero, hself]
  have hcross' : (as u (S m')).re = ‖m'‖ ^ 2 := by
    rw [hherm, Complex.conj_re, hcross]
  have hpos := (mul_nonneg hη.le (sq_nonneg _)).trans (hge (u - (((η + Λ : ℝ)) : ℂ) • S m'))
  have hexp : (as (u - (((η + Λ : ℝ)) : ℂ) • S m') (u - (((η + Λ : ℝ)) : ℂ) • S m')).re
      = (as u u).re - 2 * (η + Λ) * ‖m'‖ ^ 2 + (η + Λ) ^ 2 * (as (S m') (S m')).re := by
    have : as (u - (((η + Λ : ℝ)) : ℂ) • S m') (u - (((η + Λ : ℝ)) : ℂ) • S m')
        = as u u - ((η + Λ : ℝ) : ℂ) * as u (S m') - ((η + Λ : ℝ) : ℂ) * as (S m') u
          + ((η + Λ : ℝ) : ℂ) * (((η + Λ : ℝ) : ℂ) * as (S m') (S m')) := by
      simp only [has, map_sub, map_smul, map_smulₛₗ, sub_apply, smul_apply, smul_eq_mul,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    rw [this]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, hcross, hcross']
    ring
  rw [hexp, hRpos] at hpos
  have h5 : (η + Λ) ^ 2 * (inner ℂ m' (R m') : ℂ).re ≤ (η + Λ) * ‖m'‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hRm (sq_nonneg (η + Λ))
    refine this.trans (le_of_eq ?_)
    rw [hσ]
    field_simp
  rw [← hre]
  linarith

end Results.Wall.Consequences

#print axioms Results.Wall.Consequences.band_form

/-! ## Part 2: molecules -/

namespace Results.Wall.Consequences

open MeasureTheory

/-- `inf H ≤` energy, homogeneous form. -/
theorem ground_le {N : ℕ} (mol : Molecule) (Φ : H1State N) :
    E_hartree N mol * Φ.normSq ≤ energy (1 / 2) 1 mol Φ := by
  have h := mul_norm_sq_le_form (a := energyForm (1 / 2) 1 N mol) (formIncl_injective N)
    (m := E_hartree N mol) (by
      rw [formValues_eq_energySet]
      exact fun x hx => csInf_le (S2_holds (1 / 2) 1 one_half_pos zero_le_one N mol) hx) Φ.toForm
  rwa [energyForm_self, Complex.ofReal_re, Φ.formIncl_toForm, Φ.norm_toL2_sq] at h

/-- The part of a state outside the band costs at least `Λ`. -/
theorem excess_ge {N : ℕ} (mol : Molecule) {Λ : ℝ} (hΛ : 0 ≤ Λ) (Φ : H1State N) :
    Λ * ‖Φ.toL2 - (lowBand N mol Λ).starProjection Φ.toL2‖ ^ 2
      ≤ energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq := by
  have h := band_form (isClosedForm_energyForm one_half_pos zero_le_one N mol)
    ((hamiltonian_spec N mol).isFormOperator one_half_pos zero_le_one) (e := E_hartree N mol) hΛ
    (fun u => by
      obtain ⟨Ψ, rfl⟩ := FormSpace.exists_state u
      rw [energyForm_self, Complex.ofReal_re, Ψ.formIncl_toForm, Ψ.norm_toL2_sq]
      exact ground_le mol Ψ) Φ.toForm ((lowBand N mol Λ).starProjection Φ.toL2)
    (Submodule.starProjection_apply_mem _ _) (fun w hw => by
      rw [Φ.formIncl_toForm]
      exact Submodule.inner_left_of_mem_orthogonal (K := lowBand N mol Λ)
        (Submodule.le_topologicalClosure _ hw) (Submodule.sub_starProjection_mem_orthogonal _))
  rwa [energyForm_self, Complex.ofReal_re, Φ.formIncl_toForm, Φ.norm_toL2_sq] at h

/-- Inside the band the energy is at most `inf H + Λ`. -/
theorem band_upper {N : ℕ} (mol : Molecule) {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : AntisymL2 N}
    (hf : f ∈ lowEnergySpace (hamiltonian N mol) (E_hartree N mol) Λ) :
    ∃ Φ : H1State N, Φ.toL2 = f ∧
      energy (1 / 2) 1 mol Φ ≤ (E_hartree N mol + Λ) * Φ.normSq := by
  obtain ⟨hd, h⟩ := norm_hamiltonian_sub_le hΛ hf
  obtain ⟨Φ, rfl⟩ := (hamiltonian_spec N mol).domain_le f hd
  refine ⟨Φ, rfl, ?_⟩
  have h1 := (hamiltonian_spec N mol).energyForm_eq_inner Φ hd Φ.toForm
  rw [energyForm_self, Φ.formIncl_toForm] at h1
  have h2 : (inner ℂ (hamiltonian N mol ⟨Φ.toL2, hd⟩ - (E_hartree N mol : ℂ) • Φ.toL2) Φ.toL2
      : ℂ).re = energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq := by
    rw [inner_sub_left, ← h1, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
      Complex.ofReal_re, Complex.re_ofReal_mul, ← Φ.norm_toL2_sq]
    exact congrArg (fun x => energy (1 / 2) 1 mol Φ - E_hartree N mol * x)
      (inner_self_eq_norm_sq (𝕜 := ℂ) Φ.toL2)
  have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ)
    (hamiltonian N mol ⟨Φ.toL2, hd⟩ - (E_hartree N mol : ℂ) • Φ.toL2) Φ.toL2)
  have h4 := mul_le_mul_of_nonneg_right h (norm_nonneg Φ.toL2)
  rw [h2] at h3
  have h5 : Λ * ‖Φ.toL2‖ * ‖Φ.toL2‖ = Λ * Φ.normSq := by rw [← Φ.norm_toL2_sq]; ring
  linarith

/-- The band is not zero for `Λ > 0`: the theorem does not speak about the zero projection. -/
theorem band_ne_bot (N : ℕ) (mol : Molecule) {Λ : ℝ} (hΛ : 0 < Λ) : lowBand N mol Λ ≠ ⊥ := by
  intro h
  obtain ⟨Φ₁, h1⟩ := S1_holds N
  have hne : (energySet (1 / 2) 1 N mol).Nonempty := ⟨_, Φ₁, h1, rfl⟩
  obtain ⟨_, ⟨Φ, h0, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hΛ
  change energy (1 / 2) 1 mol Φ < E_hartree N mol + Λ at hlt
  have h2 := excess_ge mol hΛ.le Φ
  have h3 : (lowBand N mol Λ).starProjection Φ.toL2 = 0 :=
    (Submodule.eq_bot_iff _).1 h _ (Submodule.starProjection_apply_mem (lowBand N mol Λ) Φ.toL2)
  rw [h3, sub_zero, Φ.norm_toL2_sq, h0] at h2
  linarith

/-- Pythagoras for the band. -/
theorem band_pyth {N : ℕ} (mol : Molecule) (Λ : ℝ) (f : AntisymL2 N) :
    ‖f‖ ^ 2 = ‖(lowBand N mol Λ).starProjection f‖ ^ 2
      + ‖f - (lowBand N mol Λ).starProjection f‖ ^ 2 := by
  have h : (inner ℂ ((lowBand N mol Λ).starProjection f)
      (f - (lowBand N mol Λ).starProjection f) : ℂ) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (Submodule.sub_starProjection_mem_orthogonal _)
  have h1 := norm_add_sq (𝕜 := ℂ) ((lowBand N mol Λ).starProjection f)
    (f - (lowBand N mol Λ).starProjection f)
  rw [add_sub_cancel, h] at h1
  simpa using h1

/-- **Claim 1 with constants.** A trial state in a list space has energy at least
`inf H + b N (1 - exp(-2 d N))`, with `b`, `c`, `d` of the theorem. -/
theorem energy_with_constants (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ b c d : ℝ, 0 < b ∧ 0 < c ∧ 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (u : Fin K → Fin N → Orbital) (r : Fin K → ℕ),
          (K : ℝ) ≤ Real.exp (c * N) → (∀ i, Orthonormal ℂ (u i)) → (∀ i, (r i : ℝ) ≤ c * N) →
            (∀ f ∈ lowBand N mol (b * N), ∀ g ∈ listSpace u r,
              ‖(inner ℂ f g : ℂ)‖ ≤ Real.exp (-(d * N)) * ‖f‖ * ‖g‖) ∧
            ∀ Φ : H1State N, Φ.toL2 ∈ listSpace u r →
              (E_hartree N mol + b * N * (1 - Real.exp (-(2 * d * N)))) * Φ.normSq
                ≤ energy (1 / 2) 1 mol Φ := by
  obtain ⟨b, c, d, hb, hc, hd, N₀, H⟩ := Results.Wall.target zmax Q δ L hδ
  refine ⟨b, c, d, hb, hc, hd, N₀, fun N hN mol hmol K u r hK hu hr => ?_⟩
  have h := H N hN mol hmol K u r hK hu hr
  refine ⟨(norm_starProjection_comp_le_iff (Real.exp_pos _).le).1 h, fun Φ hΦ => ?_⟩
  have h1 := excess_ge mol (Λ := b * N) (by positivity) Φ
  have h2 : ‖(lowBand N mol (b * N)).starProjection Φ.toL2‖ ≤ Real.exp (-(d * N)) * ‖Φ.toL2‖ := by
    have := ContinuousLinearMap.le_of_opNorm_le _ h Φ.toL2
    rwa [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hΦ] at this
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : Real.exp (-(d * N)) ^ 2 = Real.exp (-(2 * d * N)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [mul_pow, h4] at h3
  have h5 := band_pyth mol (b * N) Φ.toL2
  rw [← Φ.norm_toL2_sq] at h1 ⊢
  have h6 : (1 - Real.exp (-(2 * d * N))) * ‖Φ.toL2‖ ^ 2
      ≤ ‖Φ.toL2 - (lowBand N mol (b * N)).starProjection Φ.toL2‖ ^ 2 := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ b * N)
  linarith

/-- For large `N` the factor `1 - exp(-2dN)` is at least any `θ < 1`. -/
theorem exists_large {d θ : ℝ} (hd : 0 < d) (hθ : θ < 1) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → θ ≤ 1 - Real.exp (-(2 * d * N)) := by
  have h : Filter.Tendsto (fun N : ℕ => 1 - Real.exp (-(2 * d * N))) Filter.atTop (nhds (1 - 0)) := by
    refine tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  rw [sub_zero] at h
  exact Filter.eventually_atTop.1 (h.eventually_const_le hθ)

/-- **Claim 1**, the proposition `EnergyTarget` of `Statement.lean`: `Target` implies it. -/
theorem energyTarget : EnergyTarget := by
  intro zmax Q δ L hδ
  obtain ⟨b, c, d, hb, hc, hd, N₀, H⟩ := energy_with_constants zmax Q δ L hδ
  obtain ⟨N₁, h1⟩ := exists_large hd (θ := 1 / 2) (by norm_num)
  refine ⟨min c (b / 2), lt_min hc (half_pos hb), max N₀ N₁, ?_⟩
  intro N hN mol hmol K u r hK hu hr Φ hΦ
  have hc' : min c (b / 2) * N ≤ c * N :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have h2 := (H N ((le_max_left _ _).trans hN) mol hmol K u r
    (hK.trans (Real.exp_le_exp.2 hc')) hu (fun i => (hr i).trans hc')).2 Φ hΦ
  refine (mul_le_mul_of_nonneg_right ?_ Φ.normSq_nonneg).trans h2
  have h3 := h1 N ((le_max_right _ _).trans hN)
  have h4 : min c (b / 2) * N ≤ b / 2 * N :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ b * (N : ℝ))
  linarith

/-! ### Orbitals that are smooth and orthonormal; determinants of arbitrary orbitals -/

/-- A real function, once for each spin value, as a spinor. -/
def spinor (r : E3 → ℝ) (x : E3) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ => (r x : ℂ)

theorem memLp_spinor {r : E3 → ℝ} (hr : Continuous r) (hc : HasCompactSupport r) :
    MemLp (spinor r) 2 volume := by
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
    exact Complex.continuous_ofReal.comp hr
  · refine hc.mono fun x hx => ?_
    by_contra h0
    have : r x = 0 := by simpa using h0
    refine hx ?_
    simp only [spinor, this, Complex.ofReal_zero]
    rfl

theorem inner_spinor {r r' : E3 → ℝ} (hr : MemLp (spinor r) 2 volume)
    (hr' : MemLp (spinor r') 2 volume) :
    (inner ℂ (hr.toLp _) (hr'.toLp _) : ℂ) = ((2 * ∫ x, r x * r' x : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hr.coeFn_toLp, hr'.coeFn_toLp] with x h1 h2
  rw [h1, h2, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [spinor, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast
  ring

/-- Smooth real functions with `2 ∫ r_i r_j = δ_ij` give orthonormal orbitals and the state in `H¹`
that is their determinant. -/
theorem det_of_fun {N : ℕ} (r : Fin N → E3 → ℝ) (hrs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (r i))
    (hrc : ∀ i, HasCompactSupport (r i))
    (hor : ∀ i j, 2 * ∫ x, r i x * r j x = if i = j then 1 else 0) :
    ∃ φ : Fin N → Orbital, Orthonormal ℂ φ ∧ ∃ Φ : H1State N, Φ.toL2 = Results.Wall.slater φ ∧
      ∀ s x, Φ.ψ s x = (((Real.sqrt (N.factorial : ℝ))⁻¹ * D69N.slater r x : ℝ) : ℂ) := by
  have hL : ∀ i, MemLp (spinor (r i)) 2 volume := fun i =>
    memLp_spinor (hrs i).continuous (hrc i)
  set φ : Fin N → Orbital := fun i => (hL i).toLp _ with hφ
  have horth : Orthonormal ℂ φ := by
    rw [orthonormal_iff_ite]
    intro i j
    refine (inner_spinor (hL i) (hL j)).trans ?_
    rw [hor]
    split_ifs <;> simp
  refine ⟨φ, horth, ?_⟩
  set ψ : Wavefn N := fun _ x => (((Real.sqrt (N.factorial : ℝ))⁻¹ * D69N.slater r x : ℝ) : ℂ)
    with hψ
  have hψt : ∀ s, IsTestFunction (ψ s) := fun _ =>
    isTestFunction_ofReal (contDiff_const.mul (slater_contDiff r hrs))
      (slater_hasCompactSupport' r hrc).mul_left
  have hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x := fun π s x => by
    simp only [hψ, slater_comp_perm]
    push_cast
    ring
  refine ⟨H1State.ofTestFunction ψ hψt hanti, Subtype.ext (PiLp.ext fun s => Lp.ext ?_),
    fun _ _ => rfl⟩
  refine ((H1State.ofTestFunction ψ hψt hanti).coeFn_toL2 s).trans ?_
  refine Filter.EventuallyEq.trans ?_ (memLp_slaterFun φ s).coeFn_toLp.symm
  have hae : ∀ᵐ x : Pos N, ∀ i j : Fin N, φ i (x j) = spinor (r i) (x j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure E3)) j).ae
        (hL i).coeFn_toLp
  filter_upwards [hae] with x hx
  simp only [H1State.ofTestFunction_ψ, hψ, slaterFun, hx, spinor]
  rw [Complex.ofReal_mul, D69N.slater]
  congr 1
  rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
  rfl

/-- Such functions exist. -/
theorem exists_family (N : ℕ) : ∃ r : Fin N → E3 → ℝ, (∀ i, ContDiff ℝ (⊤ : ℕ∞) (r i)) ∧
    (∀ i, HasCompactSupport (r i)) ∧
      ∀ i j, 2 * ∫ x, r i x * r j x = if i = j then 1 else 0 := by
  set I : Fin N → ℝ := fun i => ∫ x, latticeBump i x * latticeBump i x with hI
  have hI0 : ∀ i, 0 < I i := fun i => by
    have hc : Continuous fun x => latticeBump i x * latticeBump i x :=
      (latticeBump i).continuous.mul (latticeBump i).continuous
    refine integral_pos_of_integrable_nonneg_ne_zero hc
      (hc.integrable_of_hasCompactSupport (latticeBump i).hasCompactSupport.mul_right)
      (fun x => mul_self_nonneg _) (x := latticePoint i) ?_
    rw [latticeBump_latticePoint, ite_eq_left rfl]
    norm_num
  set r : Fin N → E3 → ℝ := fun i x => (Real.sqrt (2 * I i))⁻¹ * latticeBump i x with hr
  refine ⟨r, fun i => contDiff_const.mul (latticeBump i).contDiff,
    fun i => (latticeBump i).hasCompactSupport.mul_left, fun i j => ?_⟩
  split_ifs with hij
  · subst hij
    have h := Real.mul_self_sqrt (by linarith [hI0 i] : 0 ≤ 2 * I i)
    have h' : (Real.sqrt (2 * I i))⁻¹ * (Real.sqrt (2 * I i))⁻¹ = (2 * I i)⁻¹ := by
      rw [← mul_inv, h]
    have e : ∀ x, r i x * r i x
        = (2 * I i)⁻¹ * (latticeBump i x * latticeBump i x) := fun x => by
      simp only [hr]
      rw [mul_mul_mul_comm, h']
    simp only [e]
    rw [integral_const_mul]
    have := (hI0 i).ne'
    change 2 * ((2 * I i)⁻¹ * I i) = 1
    field_simp
  · have e : ∀ x, r i x * r j x = 0 := fun x => by
      by_contra hne
      have h1 : latticeBump i x ≠ 0 := fun h => hne (by simp [hr, h])
      have h2 : latticeBump j x ≠ 0 := fun h => hne (by simp [hr, h])
      have h3 : dist x (latticePoint i) < 1 / 4 := by
        by_contra hge
        exact h1 ((latticeBump i).zero_of_le_dist (not_lt.1 hge))
      have h4 : dist x (latticePoint j) < 1 / 4 := by
        by_contra hge
        exact h2 ((latticeBump j).zero_of_le_dist (not_lt.1 hge))
      have h5 := one_le_dist_latticePoint hij
      have h6 := dist_triangle_left (latticePoint i) (latticePoint j) x
      linarith
    simp [e]

/-- `N` smooth orthonormal orbitals and the state in `H¹` that is their determinant. -/
theorem exists_smooth_det (N : ℕ) : ∃ φ : Fin N → Orbital, Orthonormal ℂ φ ∧
    ∃ Φ : H1State N, Φ.toL2 = Results.Wall.slater φ := by
  obtain ⟨r, h1, h2, h3⟩ := exists_family N
  obtain ⟨φ, hφ, Φ, hΦ, -⟩ := det_of_fun r h1 h2 h3
  exact ⟨φ, hφ, Φ, hΦ⟩

/-- For every molecule some determinant has energy at most `1 +` the nuclear repulsion (spread the
orbitals out by a dilation). -/
theorem exists_low_det (N : ℕ) (mol : Molecule) : ∃ φ : Fin N → Orbital, Orthonormal ℂ φ ∧
    ∃ Φ : H1State N, Φ.toL2 = Results.Wall.slater φ ∧
      energy (1 / 2) 1 mol Φ ≤ 1 + nuclearRepulsion mol := by
  obtain ⟨r, h1, h2, h3⟩ := exists_family N
  obtain ⟨φ, hφ, Φ, hΦ, hΦψ⟩ := det_of_fun r h1 h2 h3
  set T := Φ.kinetic with hT
  have hT0 : 0 ≤ T := Φ.kinetic_nonneg
  set W := ∑ j : Fin N, ∑ k : Fin N with j < k, Φ.repulsion j k with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    Φ.repulsion_nonneg j k
  set μ : ℝ := (1 + T + W)⁻¹ with hμd
  have hμ : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  set r' : Fin N → E3 → ℝ := fun i x => Real.sqrt μ ^ 3 * r i (μ • x) with hr'
  obtain ⟨φ', hφ', Φ', hΦ', hΦψ'⟩ := det_of_fun r'
    (fun i => contDiff_const.mul ((h1 i).comp (contDiff_const_smul μ)))
    (fun i => ((h2 i).comp_smul hμ.ne').mul_left)
    (fun i j => by
      have e : ∀ x, r' i x * r' j x = μ ^ 3 * (fun y => r i y * r j y) (μ • x) := fun x => by
        have : Real.sqrt μ ^ 3 * Real.sqrt μ ^ 3 = μ ^ 3 := by rw [← mul_pow, ← sq, hs2]
        simp only [hr']
        rw [mul_mul_mul_comm, this]
      simp only [e]
      have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure E3)
        (fun y => r i y * r j y) μ (hR := hμ.le)
      rw [integral_const_mul]
      refine (congrArg (fun X : ℝ => 2 * (μ ^ 3 * X)) hs).trans ?_
      rw [finrank_euclideanSpace_fin, smul_eq_mul, mul_inv_cancel_left₀ (by positivity), h3])
  refine ⟨φ', hφ', Φ', hΦ', ?_⟩
  have e : ∀ s x, Φ'.ψ s x = (Φ.dilate μ hμ).ψ s x := fun s x => by
    rw [H1State.dilate_ψ, hΦψ, hΦψ', ← Complex.ofReal_mul]
    congr 1
    have : D69N.slater r' x = Real.sqrt μ ^ (3 * N) * D69N.slater r (μ • x) := by
      have h := Matrix.det_smul (Matrix.of fun i j : Fin N => r i ((μ • x) j)) (Real.sqrt μ ^ 3)
      rw [Fintype.card_fin, ← pow_mul] at h
      rw [D69N.slater, D69N.slater, ← h]
      rfl
    rw [this]
    ring
  rw [energy_congr (1 / 2) 1 mol (Φ' := Φ.dilate μ hμ) fun s =>
    Filter.Eventually.of_forall (e s), energy_dilate, H1State.potential_eq,
    nuclearRepulsion_scale hμ]
  have hn : Φ.normSq = 1 := by rw [← Φ.norm_toL2_sq, hΦ, norm_slater hφ, one_pow]
  rw [hn, mul_one, ← hT, ← hW]
  have hA : 0 ≤ ∑ j : Fin N, ∑ m : Fin (mol.scale μ).M,
      ((mol.scale μ).charge m : ℝ) * Φ.attraction j ((mol.scale μ).pos m) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ =>
      mul_nonneg (Nat.cast_nonneg _) (Φ.attraction_nonneg _ _)
  set A := ∑ j : Fin N, ∑ m : Fin (mol.scale μ).M,
      ((mol.scale μ).charge m : ℝ) * Φ.attraction j ((mol.scale μ).pos m)
  have h5 : μ * (1 + T + W) = 1 := inv_mul_cancel₀ (by positivity)
  have h6 : μ * (μ⁻¹ * nuclearRepulsion mol) = nuclearRepulsion mol :=
    mul_inv_cancel_left₀ hμ.ne' _
  have h7 : μ ^ 2 * T ≤ μ * T := by
    have := mul_le_mul_of_nonneg_right hμ1 (mul_nonneg hμ.le hT0)
    nlinarith
  have h8 : 0 ≤ μ * A := mul_nonneg hμ.le hA
  have h9 : 0 ≤ μ * T := mul_nonneg hμ.le hT0
  nlinarith

/-- Every determinant, of any orbitals, is in the space with `r = 0` of orthonormal orbitals. -/
theorem slater_mem_excited {N : ℕ} (φ : Fin N → Orbital) :
    ∃ u : Fin N → Orbital, Orthonormal ℂ u ∧ Results.Wall.slater φ ∈ excitedSpace u 0 := by
  by_cases h : LinearIndependent ℂ φ
  · refine ⟨InnerProductSpace.gramSchmidtNormed ℂ φ,
      InnerProductSpace.gramSchmidtNormed_orthonormal h, Submodule.subset_span ⟨φ, ?_, rfl⟩⟩
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
    have e : {i | φ i ∉ Submodule.span ℂ (Set.range φ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi => hi (Submodule.subset_span ⟨i, rfl⟩)
    rw [e, Set.ncard_empty]
  · obtain ⟨u, hu, -⟩ := exists_smooth_det N
    refine ⟨u, hu, ?_⟩
    have h0 : Results.Wall.slater φ = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), inner_slater]
      obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨g, fun h => hi (congrFun h i), ?_⟩
      funext k
      have : (inner ℂ (φ k) (∑ i, g i • φ i) : ℂ) = 0 := by rw [hg, inner_zero_right]
      rw [inner_sum] at this
      simp only [inner_smul_right] at this
      rw [Pi.zero_apply, ← this]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]
    rw [h0]
    exact Submodule.zero_mem _

/-- **Claim 1 for spans of determinants**: at most `exp(cN)` determinants of arbitrary orbitals
(no orthogonality between or within them), and every state in their span. -/
theorem span_of_determinants (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (φ : Fin K → Fin N → Orbital), (K : ℝ) ≤ Real.exp (c * N) →
          ∀ Φ : H1State N, Φ.normSq = 1 →
            Φ.toL2 ∈ Submodule.span ℂ (Set.range fun k => Results.Wall.slater (φ k)) →
              E_hartree N mol + c * N ≤ energy (1 / 2) 1 mol Φ := by
  obtain ⟨c, hc, N₀, H⟩ := energyTarget zmax Q δ L hδ
  refine ⟨c, hc, N₀, fun N hN mol hmol K φ hK Φ h1 hΦ => ?_⟩
  choose u hu hmem using fun k => slater_mem_excited (φ k)
  have h := H N hN mol hmol K u (fun _ => 0) hK hu
    (fun _ => by simpa using (by positivity : 0 ≤ c * (N : ℝ))) Φ ?_
  · rwa [h1, mul_one] at h
  · refine Submodule.le_topologicalClosure _ ?_
    refine (Submodule.span_le.2 ?_ : _ ≤ _) hΦ
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem k (hmem k)

/-! ### Claim 2: the correlation energy -/

theorem hfSet_nonempty (N : ℕ) (mol : Molecule) : (hfSet N mol).Nonempty := by
  obtain ⟨φ, hφ, Φ, hΦ⟩ := exists_smooth_det N
  exact ⟨_, φ, Φ, hφ, hΦ, rfl⟩

/-- **Claim 2**: `E_HF - E ≥ κ N` for all molecules of the class with `N ≥ N₀` electrons; `κ` and
`N₀` depend only on the class. -/
theorem correlation_energy (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        κ * N ≤ hfEnergy N mol - E_hartree N mol := by
  obtain ⟨κ, hκ, N₀, H⟩ := energyTarget.oneDeterminant zmax Q δ L hδ
  refine ⟨κ, hκ, N₀, fun N hN mol hmol => ?_⟩
  have h : E_hartree N mol + κ * N ≤ hfEnergy N mol := by
    refine le_csInf (hfSet_nonempty N mol) ?_
    rintro _ ⟨φ, Φ, hφ, hΦ, rfl⟩
    exact H N hN mol hmol φ hφ Φ hΦ
  linarith

/-- Not vacuous: chains of `N` protons at distance `1`. -/
theorem correlation_energy_chain : ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    κ * N ≤ hfEnergy N (chain N) - E_hartree N (chain N) := by
  obtain ⟨κ, hκ, N₀, H⟩ := correlation_energy 1 0 1 1 one_pos
  exact ⟨κ, hκ, max N₀ 1, fun N hN => H N ((le_max_left _ _).trans hN) _
    (inClass_chain ((le_max_right _ _).trans hN))⟩

/-! ### Claim 3: overlaps -/

/-- **Claim 3, exact form.**  With `P` the projection onto the energies up to `inf H + bN`, every
state `Φ` and every determinant `D` (any orbitals): `|⟨Φ, D⟩| ≤ exp(-dN) ‖Φ‖ ‖D‖ + ‖(1-P)Φ‖ ‖D‖`,
and `‖(1-P)Φ‖² ≤ (energy excess) / (bN)`. -/
theorem overlap (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol → ∀ φ : Fin N → Orbital,
        (∀ f ∈ lowBand N mol (b * N), ‖(inner ℂ f (Results.Wall.slater φ) : ℂ)‖
          ≤ Real.exp (-(d * N)) * ‖f‖ * ‖Results.Wall.slater φ‖) ∧
        ∀ Φ : H1State N, ‖(inner ℂ Φ.toL2 (Results.Wall.slater φ) : ℂ)‖
          ≤ (Real.exp (-(d * N)) * ‖Φ.toL2‖
            + Real.sqrt ((energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq) / (b * N)))
              * ‖Results.Wall.slater φ‖ := by
  obtain ⟨b, c, d, hb, hc, hd, N₀, H⟩ := energy_with_constants zmax Q δ L hδ
  refine ⟨b, d, hb, hd, max N₀ 1, fun N hN mol hmol φ => ?_⟩
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (le_max_right _ _).trans hN
  obtain ⟨u, hu, hmem⟩ := slater_mem_excited φ
  have h := (H N ((le_max_left _ _).trans hN) mol hmol 1 (fun _ => u) (fun _ => 0)
    (by simpa using Real.one_le_exp (by positivity)) (fun _ => hu)
    (fun _ => by simpa using (by positivity : 0 ≤ c * (N : ℝ)))).1
  have hD : Results.Wall.slater φ ∈ listSpace (fun _ : Fin 1 => u) (fun _ => 0) :=
    Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 hmem)
  refine ⟨fun f hf => h f hf _ hD, fun Φ => ?_⟩
  set P := (lowBand N mol (b * N)).starProjection with hP
  have h1 := h (P Φ.toL2) (Submodule.starProjection_apply_mem _ _) _ hD
  have h2 : ‖P Φ.toL2‖ ≤ ‖Φ.toL2‖ := Submodule.norm_starProjection_apply_le _ _
  have h3 : ‖Φ.toL2 - P Φ.toL2‖
      ≤ Real.sqrt ((energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq) / (b * N)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact excess_ge mol (by positivity) Φ
  have e : (inner ℂ Φ.toL2 (Results.Wall.slater φ) : ℂ) = inner ℂ (P Φ.toL2) (Results.Wall.slater φ)
      + inner ℂ (Φ.toL2 - P Φ.toL2) (Results.Wall.slater φ) := by
    rw [← inner_add_left, add_sub_cancel]
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))

/-- **Claim 3, a correct form with the expectation value**: if the energy excess of a normalized
state is at most `b N exp(-2dN)`, its overlap with each normalized determinant is at most
`2 exp(-dN)`. -/
theorem overlap_of_tiny_excess (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol → ∀ Φ : H1State N, Φ.normSq = 1 →
        energy (1 / 2) 1 mol Φ ≤ E_hartree N mol + b * N * Real.exp (-(d * N)) ^ 2 →
          ∀ φ : Fin N → Orbital, Orthonormal ℂ φ →
            ‖(inner ℂ Φ.toL2 (Results.Wall.slater φ) : ℂ)‖ ≤ 2 * Real.exp (-(d * N)) := by
  obtain ⟨b, d, hb, hd, N₀, H⟩ := overlap zmax Q δ L hδ
  refine ⟨b, d, hb, hd, max N₀ 1, fun N hN mol hmol Φ h1 hE φ hφ => ?_⟩
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (le_max_right _ _).trans hN
  have h := (H N ((le_max_left _ _).trans hN) mol hmol φ).2 Φ
  have h2 : ‖Φ.toL2‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Φ.norm_toL2_sq, h1]
  rw [h1, h2, norm_slater hφ, mul_one, mul_one, mul_one] at h
  have h3 : Real.sqrt ((energy (1 / 2) 1 mol Φ - E_hartree N mol) / (b * N))
      ≤ Real.exp (-(d * N)) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Claim 3 for a ground state**, as an eigenvector of the Hamiltonian. -/
theorem ground_state_overlap (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (f : AntisymL2 N) (hf : f ∈ (hamiltonian N mol).domain),
          hamiltonian N mol ⟨f, hf⟩ = (E_hartree N mol : ℂ) • f → ‖f‖ = 1 →
            ∀ φ : Fin N → Orbital, Orthonormal ℂ φ →
              ‖(inner ℂ f (Results.Wall.slater φ) : ℂ)‖ ≤ Real.exp (-(d * N)) := by
  obtain ⟨b, d, hb, hd, N₀, H⟩ := overlap zmax Q δ L hδ
  refine ⟨d, hd, N₀, fun N hN mol hmol f hf hE h1 φ hφ => ?_⟩
  have h := (H N hN mol hmol φ).1 f (Submodule.le_topologicalClosure _
    (mem_lowEnergySpace_of_eigenvector hf hE (by simpa using (by positivity : 0 ≤ b * (N : ℝ)))))
  rwa [h1, norm_slater hφ, mul_one, mul_one] at h

/-- The same for a minimizer of the energy, and for the product with any norm-one determinant. -/
theorem minimizer_overlap (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ Φ : H1State N, Φ.normSq = 1 → energy (1 / 2) 1 mol Φ = E_hartree N mol →
          ∀ φ : Fin N → Orbital, ‖Results.Wall.slater φ‖ = 1 →
            ‖(inner ℂ Φ.toL2 (Results.Wall.slater φ) : ℂ)‖ ≤ Real.exp (-(d * N)) := by
  obtain ⟨b, d, hb, hd, N₀, H⟩ := overlap zmax Q δ L hδ
  refine ⟨d, hd, N₀, fun N hN mol hmol Φ h1 hE φ hφ => ?_⟩
  have h := (H N hN mol hmol φ).2 Φ
  have h2 : ‖Φ.toL2‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Φ.norm_toL2_sq, h1]
  rwa [hE, h1, mul_one, sub_self, zero_div, Real.sqrt_zero, add_zero, h2, hφ, mul_one, mul_one]
    at h

set_option maxHeartbeats 1000000 in
/-- **Claim 3 as worded is false for expectation values.**  For every normalized `D` in `H¹` (say a
determinant), `0 ≤ t ≤ 1` and `ε > 0` there is a normalized state with energy excess at most
`ε + 2 t² (energy D - inf H)` and overlap at least `t / 2` with `D`. -/
theorem superposition {N : ℕ} (mol : Molecule) (D : H1State N) (hD : D.normSq = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : H1State N, Φ.normSq = 1 ∧
      energy (1 / 2) 1 mol Φ - E_hartree N mol
        ≤ ε + 2 * t ^ 2 * (energy (1 / 2) 1 mol D - E_hartree N mol) ∧
      t / 2 ≤ ‖(inner ℂ D.toL2 Φ.toL2 : ℂ)‖ := by
  have hne : (energySet (1 / 2) 1 N mol).Nonempty := ⟨_, D, hD, rfl⟩
  obtain ⟨_, ⟨Φ₀, h0, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne (half_pos hε)
  change energy (1 / 2) 1 mol Φ₀ < E_hartree N mol + ε / 2 at hlt
  set a := energyForm (1 / 2) 1 N mol with ha
  set e := E_hartree N mol with he
  set q : FormSpace N → ℝ := fun u => (a u u).re - e * ‖formIncl N u‖ ^ 2 with hq
  have hq0 : ∀ u, 0 ≤ q u := fun u => by
    obtain ⟨Ψ, rfl⟩ := FormSpace.exists_state u
    simp only [hq, ha]
    rw [energyForm_self, Complex.ofReal_re, Ψ.formIncl_toForm, Ψ.norm_toL2_sq]
    exact sub_nonneg.2 (ground_le mol Ψ)
  have hqs : ∀ Ψ : H1State N, q Ψ.toForm = energy (1 / 2) 1 mol Ψ - e * Ψ.normSq := fun Ψ => by
    simp only [hq, ha]
    rw [energyForm_self, Complex.ofReal_re, Ψ.formIncl_toForm, Ψ.norm_toL2_sq]
  have hpar : ∀ u v, q (u + v) + q (u - v) = 2 * q u + 2 * q v := fun u v => by
    have h1 := parallelogram_law_with_norm ℂ (formIncl N u) (formIncl N v)
    simp only [hq, map_add, map_sub, add_apply, sub_apply, Complex.add_re, Complex.sub_re]
    linear_combination -e * h1
  have hqz : ∀ (z : ℂ) u, q (z • u) = ‖z‖ ^ 2 * q u := fun z u => by
    have h1 : a (z • u) (z • u) = ((‖z‖ ^ 2 : ℝ) : ℂ) * a u u := by
      rw [map_smul, map_smulₛₗ, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Complex.mul_conj', Complex.ofReal_pow]
    simp only [hq]
    rw [h1, Complex.re_ofReal_mul, map_smul, norm_smul]
    ring
  -- the phase
  set w : ℂ := inner ℂ D.toL2 Φ₀.toL2 with hw
  obtain ⟨p, hp, hpw⟩ : ∃ p : ℂ, ‖p‖ = 1 ∧ p * (‖w‖ : ℂ) = w := by
    by_cases h : w = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    · refine ⟨w / ‖w‖, ?_, div_mul_cancel₀ _ (by simpa using h)⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  set z : ℂ := (t : ℂ) * p with hz
  have hzn : ‖z‖ = t := by rw [hz, norm_mul, hp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ht0]
  set v := Φ₀.toForm + z • D.toForm with hv
  have hDn : ‖D.toL2‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, D.norm_toL2_sq, hD]
  have h0n : ‖Φ₀.toL2‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Φ₀.norm_toL2_sq, h0]
  have hiv : formIncl N v = Φ₀.toL2 + z • D.toL2 := by
    rw [hv, map_add, map_smul, Φ₀.formIncl_toForm, D.formIncl_toForm]
  have hov : ‖(inner ℂ D.toL2 (formIncl N v) : ℂ)‖ = ‖w‖ + t := by
    rw [hiv, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hDn, ← hw]
    have : w + z * ((1 : ℝ) : ℂ) ^ 2 = p * ((‖w‖ + t : ℝ) : ℂ) := by
      rw [hz, Complex.ofReal_add, mul_add, hpw]; push_cast; ring
    refine (congrArg norm this).trans ?_
    rw [norm_mul, hp, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnv : ‖formIncl N v‖ ^ 2 = 1 + 2 * (t * ‖w‖) + t ^ 2 := by
    rw [hiv, norm_add_sq (𝕜 := ℂ), h0n, norm_smul, hzn, hDn, inner_smul_right]
    have : z * (inner ℂ Φ₀.toL2 D.toL2 : ℂ) = ((t * ‖w‖ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, ← hw]
      nth_rewrite 1 [← hpw]
      rw [map_mul, Complex.conj_ofReal, hz]
      have h1 : p * starRingEnd ℂ p = 1 := by rw [Complex.mul_conj', hp]; simp
      push_cast
      linear_combination (t : ℂ) * (‖w‖ : ℂ) * h1
    rw [this]
    simp
  have hw1 : ‖w‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) D.toL2 Φ₀.toL2
    rwa [hDn, h0n, mul_one] at this
  have hn1 : 1 ≤ ‖formIncl N v‖ := by
    rw [← one_le_sq_iff₀ (norm_nonneg _), hnv]
    have : 0 ≤ t * ‖w‖ := by positivity
    nlinarith [sq_nonneg t]
  have hn2 : ‖formIncl N v‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), hnv]
    have : t * ‖w‖ ≤ 1 * 1 := mul_le_mul ht1 hw1 (norm_nonneg _) zero_le_one
    nlinarith
  have hqv : q v ≤ ε + 2 * t ^ 2 * (energy (1 / 2) 1 mol D - e) := by
    have h1 := hpar Φ₀.toForm (z • D.toForm)
    have h2 := hq0 (Φ₀.toForm - z • D.toForm)
    rw [hqz, hqs, hqs, hzn, h0, hD, mul_one] at h1
    linarith
  set n := ‖formIncl N v‖ with hn
  obtain ⟨Φ, hΦ⟩ := FormSpace.exists_state (((n⁻¹ : ℝ) : ℂ) • v)
  have hn0 : 0 < n := one_pos.trans_le hn1
  have hin : ‖(((n⁻¹ : ℝ) : ℂ))‖ = n⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn0.le)]
  have hΦL : Φ.toL2 = ((n⁻¹ : ℝ) : ℂ) • formIncl N v := by
    rw [← Φ.formIncl_toForm, hΦ, map_smul]
  have hΦ1 : Φ.normSq = 1 := by
    rw [← Φ.norm_toL2_sq, hΦL, norm_smul, hin, ← hn, inv_mul_cancel₀ hn0.ne', one_pow]
  refine ⟨Φ, hΦ1, ?_, ?_⟩
  · have h1 := hqs Φ
    rw [hΦ, hqz, hin, hΦ1, mul_one] at h1
    rw [← h1]
    refine le_trans ?_ hqv
    have : n⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hn0.le) (inv_le_one_of_one_le₀ hn1)
    nlinarith [hq0 v]
  · rw [hΦL, inner_smul_right, norm_mul, hin, hov, inv_mul_eq_div, le_div_iff₀ hn0]
    nlinarith [norm_nonneg w]

/-- The nuclear repulsion of the chain is at most `N²`. -/
theorem chain_repulsion (N : ℕ) : nuclearRepulsion (chain N) ≤ (N : ℝ) ^ 2 := by
  have hd : ∀ l m : Fin N, ‖(chain N).pos l - (chain N).pos m‖ = |((l : ℕ) : ℝ) - ((m : ℕ) : ℝ)| :=
    fun l m => by
      have e : (chain N).pos l - (chain N).pos m
          = EuclideanSpace.single 0 (((l : ℕ) : ℝ) - ((m : ℕ) : ℝ)) := by
        ext i
        by_cases hi : i = 0 <;> simp [chain, hi]
      rw [e, PiLp.norm_single, Real.norm_eq_abs]
  have h1 : ∀ l m : Fin N, l < m →
      (((chain N).charge l : ℝ) * ((chain N).charge m : ℝ)) / ‖(chain N).pos l - (chain N).pos m‖
        ≤ 1 := fun l m hlm => by
    rw [hd]
    have h : ((l : ℕ) : ℤ) - ((m : ℕ) : ℤ) ≠ 0 := by
      have : (l : ℕ) < m := hlm
      omega
    have h2 : (1 : ℝ) ≤ |((l : ℕ) : ℝ) - ((m : ℕ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    simp only [chain, Nat.cast_one, mul_one]
    exact (div_le_one (by linarith)).2 h2
  calc nuclearRepulsion (chain N) ≤ ∑ _l : Fin N, ∑ _m : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun l _ => ?_
        refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun m hm =>
          h1 l m (Finset.mem_filter.1 hm).2).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => zero_le_one
    _ = (N : ℝ) ^ 2 := by simp [sq]

/-- **The literal claim 3 is false** if "energy close to the ground energy" means the expectation
value: already for the chains of protons, no window `η > 0` of energies above `inf H` works, whatever
the rate `d`. -/
theorem claim3_literal_false : ¬ ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Φ : H1State N, Φ.normSq = 1 → energy (1 / 2) 1 (chain N) Φ ≤ E_hartree N (chain N) + η →
      ∀ φ : Fin N → Orbital, Orthonormal ℂ φ →
        ‖(inner ℂ Φ.toL2 (Results.Wall.slater φ) : ℂ)‖ ≤ Real.exp (-(d * N)) := by
  rintro ⟨η, d, hη, hd, N₀, H⟩
  have hlim : Filter.Tendsto (fun N : ℕ => 96 * ((N : ℝ) ^ 3 * Real.exp (-(d * N))))
      Filter.atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd)).const_mul (96 / d ^ 3)
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    simp only [Function.comp_apply]
    field_simp
  have hlim2 : Filter.Tendsto (fun N : ℕ => Real.exp (-(d * N))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  obtain ⟨N, hN⟩ := ((hlim.eventually_le_const (half_pos hη)).and
    ((hlim2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and
      (Filter.eventually_ge_atTop (max N₀ 1)))).exists
  obtain ⟨h1, h2, h3⟩ := hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans h3
  obtain ⟨φ, hφ, D, hDφ, hDe⟩ := exists_low_det N (chain N)
  have hDn : D.normSq = 1 := by rw [← D.norm_toL2_sq, hDφ, norm_slater hφ, one_pow]
  have hE : -((N : ℝ) ^ 3 / 2) ≤ E_hartree N (chain N) := by
    refine le_csInf ⟨_, D, hDn, rfl⟩ ?_
    rintro _ ⟨Ψ, hΨ, rfl⟩
    have h := energy_lower_bound (κ := 1 / 2) one_half_pos zero_le_one (chain N) Ψ
    have hc : (chain N).totalCharge = N := by
      change ∑ _ : Fin N, 1 = N
      simp
    rw [hΨ, hc] at h
    refine le_trans (le_of_eq ?_) h
    ring
  have hA : energy (1 / 2) 1 (chain N) D - E_hartree N (chain N) ≤ 3 * (N : ℝ) ^ 3 := by
    have h4 := chain_repulsion N
    have h5 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
    have h6 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    linarith
  set x := Real.exp (-(d * N)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  obtain ⟨Φ, hΦ, hΦe, hov⟩ := superposition (chain N) D hDn (t := 4 * x) (by positivity)
    (by linarith) (half_pos hη)
  have h7 := H N ((le_max_left _ _).trans h3) Φ hΦ (by
    have h8 : 2 * (4 * x) ^ 2 * (energy (1 / 2) 1 (chain N) D - E_hartree N (chain N))
        ≤ 2 * (4 * x) ^ 2 * (3 * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hA (by positivity)
    have h9 : 2 * (4 * x) ^ 2 * (3 * (N : ℝ) ^ 3) = x * (96 * ((N : ℝ) ^ 3 * x)) := by ring
    have h10 : x * (96 * ((N : ℝ) ^ 3 * x)) ≤ 1 * (96 * ((N : ℝ) ^ 3 * x)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith) φ hφ
  rw [← hDφ, ← norm_inner_symm] at h7
  linarith

/-! ### Claim 4: truncated configuration interaction -/

/-- In the usual definition the orbitals `o` are orthonormal, a reference occupies the places `occ`,
and a determinant with at most `r` excitations has at most `r` places outside `occ`. -/
theorem excited_determinant_mem {N : ℕ} {ι : Type*} (o : ι → Orbital) (occ σ : Fin N → ι) (r : ℕ)
    (h : {i | σ i ∉ Set.range occ}.ncard ≤ r) :
    Results.Wall.slater (o ∘ σ) ∈ excitedSpace (o ∘ occ) r := by
  refine Submodule.subset_span ⟨o ∘ σ, (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans h, rfl⟩
  rintro i hi ⟨j, hj⟩
  exact hi (Submodule.subset_span ⟨j, by simp [hj]⟩)

/-- **Claim 4, fixed number of excitations**: `κ` and `c` depend only on the class; `N₀` depends on
the class and on the number `r₀` of excitations. -/
theorem ci_fixed (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ r₀ : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (u : Fin K → Fin N → Orbital), (K : ℝ) ≤ Real.exp (κ * N) →
          (∀ i, Orthonormal ℂ (u i)) → ∀ Φ : H1State N, Φ.normSq = 1 →
            Φ.toL2 ∈ listSpace u (fun _ => r₀) →
              E_hartree N mol + κ * N ≤ energy (1 / 2) 1 mol Φ := by
  obtain ⟨c, hc, N₀, H⟩ := energyTarget zmax Q δ L hδ
  refine ⟨c, hc, fun r₀ => ?_⟩
  obtain ⟨N₁, h1⟩ := exists_nat_ge ((r₀ : ℝ) / c)
  refine ⟨max N₀ N₁, fun N hN mol hmol K u hK hu Φ hn hΦ => ?_⟩
  have h2 : (r₀ : ℝ) ≤ c * N := by
    rw [div_le_iff₀ hc] at h1
    have : (N₁ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    nlinarith
  have h := H N ((le_max_left _ _).trans hN) mol hmol K u (fun _ => r₀) hK hu (fun _ => h2) Φ hΦ
  rwa [hn, mul_one] at h

/-- **Claim 4, a fraction of excitations**: the fraction must be at most a constant `c` of the
class. -/
theorem ci_fraction (zmax : ℕ) (Q δ L : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ x : ℝ, x ≤ c → ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (u : Fin K → Fin N → Orbital) (r : ℕ), (K : ℝ) ≤ Real.exp (c * N) →
          (r : ℝ) ≤ x * N → (∀ i, Orthonormal ℂ (u i)) → ∀ Φ : H1State N, Φ.normSq = 1 →
            Φ.toL2 ∈ listSpace u (fun _ => r) →
              E_hartree N mol + c * N ≤ energy (1 / 2) 1 mol Φ := by
  obtain ⟨c, hc, N₀, H⟩ := energyTarget zmax Q δ L hδ
  refine ⟨c, hc, N₀, fun x hx N hN mol hmol K u r hK hr hu Φ hn hΦ => ?_⟩
  have h := H N hN mol hmol K u (fun _ => r) hK hu
    (fun _ => hr.trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))) Φ hΦ
  rwa [hn, mul_one] at h

end Results.Wall.Consequences

#print axioms Results.Wall.Consequences.excess_ge
#print axioms Results.Wall.Consequences.band_upper
#print axioms Results.Wall.Consequences.band_ne_bot
#print axioms Results.Wall.Consequences.energy_with_constants
#print axioms Results.Wall.Consequences.energyTarget
#print axioms Results.Wall.Consequences.span_of_determinants
#print axioms Results.Wall.Consequences.correlation_energy
#print axioms Results.Wall.Consequences.correlation_energy_chain
#print axioms Results.Wall.Consequences.overlap
#print axioms Results.Wall.Consequences.overlap_of_tiny_excess
#print axioms Results.Wall.Consequences.ground_state_overlap
#print axioms Results.Wall.Consequences.minimizer_overlap
#print axioms Results.Wall.Consequences.superposition
#print axioms Results.Wall.Consequences.exists_low_det
#print axioms Results.Wall.Consequences.claim3_literal_false
#print axioms Results.Wall.Consequences.excited_determinant_mem
#print axioms Results.Wall.Consequences.ci_fixed
#print axioms Results.Wall.Consequences.ci_fraction
#print axioms Results.Wall.target
