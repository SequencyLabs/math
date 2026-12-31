import Results.Exchange.GroundState.Exist

/-! Package B5: a nonnegative ground state (the rest of Lemma 2). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ScalarSpace D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.GS

variable {n : ℕ} {C : Fin n → E3} {a A : ℝ}

/-- Functions that agree a.e. give the same element of `H¹`. -/
theorem toS_congr {f g : H1Fun n} (h : f.ψ =ᵐ[volume] g.ψ) : f.toS = g.toS :=
  (toS_eq_iff f g).2 h

/-- The `L²` class of `f.toS` is `f`. -/
theorem toS_coe (f : H1Fun n) : (scalarIncl n f.toS : Pos n → ℂ) =ᵐ[volume] f.ψ := by
  rw [incl_toS]
  exact f.ψ_memLp.coeFn_toLp

/-- From `g.toS = c • f.toS` to the functions. -/
theorem ae_of_toS_eq {f g : H1Fun n} {c : ℂ} (h : g.toS = c • f.toS) :
    g.ψ =ᵐ[volume] fun x => c * f.ψ x := by
  have h1 := congrArg (scalarIncl n) h
  rw [map_smul] at h1
  have h2 := Lp.coeFn_smul c (scalarIncl n f.toS)
  rw [← h1] at h2
  filter_upwards [h2, toS_coe f, toS_coe g] with x hx hf hg
  rw [← hg, hx, Pi.smul_apply, hf, smul_eq_mul]

/-- A real function in the ground space, not zero. -/
theorem exists_real (h : Gapped C a A) : ∃ u₀ : ScalarSpace n, ‖scalarIncl n u₀‖ = 1 ∧
    IsGS C a u₀ ∧ (∀ u : ScalarSpace n,
      (h1Form C a u u).re = E1 C a * ‖scalarIncl n u‖ ^ 2 → ∃ z : ℂ, u = z • u₀) ∧
    ∃ w : H1Fun n, ∃ f : Pos n → ℝ, (∀ x, w.ψ x = f x) ∧ ∃ k : ℂ, k ≠ 0 ∧ w.toS = k • u₀ := by
  obtain ⟨u₀, h1, hu, hsimple⟩ := exists_min h
  refine ⟨u₀, h1, hu, hsimple, ?_⟩
  obtain ⟨f₀, hf₀⟩ := exists_h1Fun u₀
  have hq : (h1Form C a (conjH f₀).toS (conjH f₀).toS).re
      = E1 C a * ‖scalarIncl n (conjH f₀).toS‖ ^ 2 := by
    have e1 : (conjH f₀).nSq = f₀.nSq := by
      simp only [H1Fun.nSq, conjH, RCLike.norm_conj]
    rw [h1Form_self, F5.sform_conjH, norm_incl_sq, e1, ← norm_incl_sq, ← h1Form_self C a, hf₀]
    exact hu.form_self
  obtain ⟨z, hz⟩ := hsimple _ hq
  have comb : ∀ α β : ℂ, (H1Fun.comb α β f₀ (conjH f₀)).toS = (α + β * z) • u₀ := by
    intro α β
    rw [F5.comb_toS, hf₀, hz, smul_smul, ← add_smul]
  have hre : ∀ x, (H1Fun.comb (1 / 2) (1 / 2) f₀ (conjH f₀)).ψ x = ((f₀.ψ x).re : ℂ) := by
    intro x
    change 1 / 2 * f₀.ψ x + 1 / 2 * conj (f₀.ψ x) = _
    rw [Complex.re_eq_add_conj]
    ring
  have him : ∀ x, (H1Fun.comb (-Complex.I / 2) (Complex.I / 2) f₀ (conjH f₀)).ψ x
      = ((f₀.ψ x).im : ℂ) := by
    intro x
    change -Complex.I / 2 * f₀.ψ x + Complex.I / 2 * conj (f₀.ψ x) = _
    rw [Complex.im_eq_sub_conj]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  by_cases h0 : (1 / 2 + 1 / 2 * z : ℂ) = 0
  · refine ⟨_, _, him, _, ?_, comb _ _⟩
    intro h2
    have hz1 : z = -1 := by linear_combination 2 * h0
    rw [hz1] at h2
    exact Complex.I_ne_zero (by linear_combination -h2)
  · exact ⟨_, _, hre, _, h0, comb _ _⟩

/-- The form is additive on the positive and the negative part. -/
theorem sform_parts (C : Fin n → E3) (a : ℝ) {w v : H1Fun n} {f : Pos n → ℝ}
    (hw : ∀ x, w.ψ x = f x) (hv : ∀ x, v.ψ x = (max (f x) 0 : ℝ))
    (hg : ∀ j b, ∀ᵐ x, v.grad j b x = if 0 < f x then w.grad j b x else 0) :
    sform (pot1 C a) w
      = sform (pot1 C a) v + sform (pot1 C a) (H1Fun.comb 1 (-1) v w) := by
  set m := H1Fun.comb 1 (-1) v w with hm
  have hmψ : ∀ x, m.ψ x = v.ψ x - w.ψ x := fun x => by
    change 1 * v.ψ x + -1 * w.ψ x = _
    ring
  have hmg : ∀ j b x, m.grad j b x = v.grad j b x - w.grad j b x := fun j b x => by
    change 1 * v.grad j b x + -1 * w.grad j b x = _
    ring
  have hψ : ∀ x, ‖w.ψ x‖ ^ 2 = ‖v.ψ x‖ ^ 2 + ‖m.ψ x‖ ^ 2 := fun x => by
    rw [hmψ, hv, hw, ← Complex.ofReal_sub]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h]
      ring
    · rw [max_eq_left h]
      ring
  have hG : ∀ j b, ∫ x, ‖w.grad j b x‖ ^ 2
      = (∫ x, ‖v.grad j b x‖ ^ 2) + ∫ x, ‖m.grad j b x‖ ^ 2 := by
    intro j b
    have i1 := (memLp_two_iff_integrable_sq_norm (v.grad_memLp j b).aestronglyMeasurable).1
      (v.grad_memLp j b)
    have i2 := (memLp_two_iff_integrable_sq_norm (m.grad_memLp j b).aestronglyMeasurable).1
      (m.grad_memLp j b)
    rw [← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [hg j b] with x hx
    rw [hmg, hx]
    split_ifs <;> simp
  have hP : ∫ x, pot1 C a x * ‖w.ψ x‖ ^ 2
      = (∫ x, pot1 C a x * ‖v.ψ x‖ ^ 2) + ∫ x, pot1 C a x * ‖m.ψ x‖ ^ 2 := by
    rw [← integral_add (integrable_pot1 C a v) (integrable_pot1 C a m)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hψ, mul_add]
  simp only [sform, hG, hP, Finset.sum_add_distrib]
  ring

/-- The norm is additive on the positive and the negative part. -/
theorem nSq_parts {w v : H1Fun n} {f : Pos n → ℝ} (hw : ∀ x, w.ψ x = f x)
    (hv : ∀ x, v.ψ x = (max (f x) 0 : ℝ)) :
    w.nSq = v.nSq + (H1Fun.comb 1 (-1) v w).nSq := by
  rw [H1Fun.nSq, H1Fun.nSq, H1Fun.nSq,
    ← integral_add (integrable_norm_sq v) (integrable_norm_sq _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : (H1Fun.comb 1 (-1) v w).ψ x = v.ψ x - w.ψ x := by
    change 1 * v.ψ x + -1 * w.ψ x = _
    ring
  change ‖w.ψ x‖ ^ 2 = ‖v.ψ x‖ ^ 2 + ‖(H1Fun.comb 1 (-1) v w).ψ x‖ ^ 2
  rw [e, hv, hw, ← Complex.ofReal_sub]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

/-- A real function in the ground space has a constant sign. -/
theorem one_sign (h : Gapped C a A) {u₀ : ScalarSpace n} (hu : IsGS C a u₀)
    (hsimple : ∀ u : ScalarSpace n,
      (h1Form C a u u).re = E1 C a * ‖scalarIncl n u‖ ^ 2 → ∃ z : ℂ, u = z • u₀)
    {w : H1Fun n} {f : Pos n → ℝ} (hw : ∀ x, w.ψ x = f x) {k : ℂ} (hk : k ≠ 0)
    (hwu : w.toS = k • u₀) : (∀ᵐ x, f x ≤ 0) ∨ ∀ᵐ x, 0 ≤ f x := by
  obtain ⟨v, hv, hg⟩ := exists_posPart w f hw
  have low : ∀ g : H1Fun n, E1 C a * g.nSq ≤ sform (pot1 C a) g := fun g => by
    have := E1_le (C := C) h.one_le g.toS
    rwa [norm_incl_sq, h1Form_self] at this
  have hwm : sform (pot1 C a) w = E1 C a * w.nSq := by
    have := (hu.smul k).form_self
    rwa [← hwu, h1Form_self, norm_incl_sq] at this
  have h1 := sform_parts C a hw hv hg
  have h2 := nSq_parts hw hv
  have hvm : sform (pot1 C a) v = E1 C a * v.nSq := by
    refine le_antisymm ?_ (low v)
    have h3 := low (H1Fun.comb 1 (-1) v w)
    have h4 : E1 C a * w.nSq
        = E1 C a * v.nSq + E1 C a * (H1Fun.comb 1 (-1) v w).nSq := by
      rw [h2, mul_add]
    linarith
  obtain ⟨z, hz⟩ := hsimple v.toS (by rwa [h1Form_self, norm_incl_sq])
  have hvw : v.toS = (z / k) • w.toS := by
    rw [hz, hwu, smul_smul, div_mul_cancel₀ _ hk]
  have hae : ∀ᵐ x, max (f x) 0 = (z / k).re * f x := by
    filter_upwards [ae_of_toS_eq hvw] with x hx
    rw [hv, hw] at hx
    have := congrArg Complex.re hx
    rwa [Complex.ofReal_re, Complex.re_mul_ofReal] at this
  rcases eq_or_ne (z / k).re 0 with h0 | h0
  · refine .inl (hae.mono fun x hx => ?_)
    rw [h0, zero_mul] at hx
    exact (le_max_left _ _).trans_eq hx
  · refine .inr (hae.mono fun x hx => ?_)
    by_contra hneg
    rw [max_eq_right (not_le.1 hneg).le] at hx
    exact (mul_ne_zero h0 (not_le.1 hneg).ne) hx.symm

/-- A ground state that is nonnegative everywhere. -/
theorem nonempty_ground (h : Gapped C a A) : Nonempty (Ground C a) := by
  obtain ⟨u₀, h1, hu, hsimple, w, f, hw, k, hk, hwu⟩ := exists_real h
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ᵐ x, 0 ≤ ε * f x := by
    rcases one_sign h hu hsimple hw hk hwu with h0 | h0
    · exact ⟨-1, by simp, h0.mono fun x hx => by linarith⟩
    · exact ⟨1, by simp, h0.mono fun x hx => by linarith⟩
  have hk' : 0 < ‖k‖ := norm_pos_iff.2 hk
  set c : ℂ := ((ε / ‖k‖ : ℝ) : ℂ) with hc
  set w' := H1Fun.comb c 0 w w with hw'
  set g : Pos n → ℝ := fun x => ε / ‖k‖ * f x with hg
  have hw'ψ : ∀ x, w'.ψ x = (g x : ℂ) := fun x => by
    change c * w.ψ x + 0 * w.ψ x = _
    rw [hw, zero_mul, add_zero, hc, hg, ← Complex.ofReal_mul]
  have hw'u : w'.toS = (c * k) • u₀ := by
    rw [hw', F5.comb_toS, zero_smul, add_zero, hwu, smul_smul]
  have hck : ‖c * k‖ = 1 := by
    rw [norm_mul, hc, Complex.norm_real, Real.norm_eq_abs, abs_div, hε, abs_norm,
      one_div_mul_cancel hk'.ne']
  obtain ⟨v, hv, _⟩ := exists_posPart w' g hw'ψ
  have hvw : v.ψ =ᵐ[volume] w'.ψ := by
    filter_upwards [hpos] with x hx
    have : 0 ≤ g x := by
      have e : g x = (ε * f x) / ‖k‖ := by rw [hg]; ring
      rw [e]
      exact div_nonneg hx hk'.le
    rw [hv, hw'ψ, max_eq_left this]
  have hvu : v.toS = (c * k) • u₀ := by rw [toS_congr hvw, hw'u]
  have hre : ∀ j b, v.grad j b =ᵐ[volume] fun x => ((v.grad j b x).re : ℂ) := fun j b =>
    RealSob.grad_ae_re v (fun x => max (g x) 0) hv j b
  let u : H1Fun n :=
    { ψ := v.ψ
      grad := fun j b x => ((v.grad j b x).re : ℂ)
      ψ_memLp := v.ψ_memLp
      grad_memLp := fun j b => (v.grad_memLp j b).ae_eq (hre j b)
      weak := fun j b => (v.weak j b).congr_ae .rfl (hre j b) }
  have huu : u.toS = (c * k) • u₀ := by
    rw [← hvu]
    exact toS_congr .rfl
  have hn1 : ‖scalarIncl n u.toS‖ = 1 := by
    rw [huu, map_smul, norm_smul, hck, h1, mul_one]
  refine ⟨{ φ := fun x => max (g x) 0
            dφ := fun j b x => (v.grad j b x).re
            u := u
            u_eq := hv
            grad_eq := fun _ _ _ => rfl
            nonneg := fun x => le_max_right _ _
            unit := by rw [← norm_incl_sq, hn1, one_pow]
            eq := fun t => ?_ }⟩
  have hgs : IsGS C a u.toS := huu ▸ hu.smul (c * k)
  rw [← h1Form_toS, hgs t.toS, incl_toS, incl_toS, inner_toLp t.ψ_memLp u.ψ_memLp]
  rfl

end Results.Exchange.GS
