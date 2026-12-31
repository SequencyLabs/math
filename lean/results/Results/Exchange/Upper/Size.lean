import Results.Exchange.Upper.Term
import Results.Exchange.Repulsion

/-! The size of the main term where the cut-off does not vanish. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

variable {At K C5 a : ℝ} {C : Fin n → E3} {p q : Fin n}

/-- `Φ ≤ C G₀`, and `Φ ≤ C √(m/a) G₀` near the other nucleus. -/
theorem Phm_le (F : Fix At K C5 a C p q) {Af : ℝ} (hAf : 0 < Af)
    (hf : ∀ ξ : ℝ, 0 ≤ ξ → Af⁻¹ * √(1 + ξ) ≤ frep ξ ∧ frep ξ ≤ Af * √(1 + ξ))
    (hK1 : ∀ x ∈ Df C a K p q, |Kcor C5 C a p q x| ≤ 1)
    {x : Pos n} (hx : x ∈ Zs C a K p q) :
    Phm C5 C a p q x ≤ 2 * Af ^ 2 * Real.exp 1 * G0 C a p q x ∧
    ∀ i j : Fin n, (i = p ∧ j = q) ∨ (i = q ∧ j = p) → ‖x i - C j‖ ≤ mm a →
      Phm C5 C a p q x ≤ 2 * Af ^ 2 * √(mm a / a) * Real.exp 1 * G0 C a p q x := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  have Z := inZ F.B F.T (by linarith [F.K30]) hx
  -- the size of the main term
  set g := G0 C a p q x with hg
  have g00 : 0 < g := G0_pos C a p q x
  have hf0 : ∀ ξ, 0 ≤ ξ → 0 < frep ξ := fun ξ h => frep_pos h
  have he := norm_ax ha0 F.eq F.hpq
  have xi0 := xiS_nonneg he x
  have f2a := hf0 (2 * a) (by linarith)
  have fx := hf0 _ xi0
  have Φle : ∀ r : ℝ, 0 ≤ r → √(1 + xiS C a p q x) ≤ r * √(1 + 2 * a) →
      Phm C5 C a p q x ≤ Af ^ 2 * r * Real.exp 1 * g := by
    intro r r0 hr
    have ratio : frep (xiS C a p q x) / frep (2 * a) ≤ Af ^ 2 * r := by
      rw [div_le_iff₀ f2a]
      have u1 := (hf _ xi0).2
      have u2 := (hf (2 * a) (by linarith)).1
      have u3 := mul_le_mul_of_nonneg_left u2 (mul_nonneg (mul_nonneg hAf.le hAf.le) r0)
      have e : Af * Af * r * (Af⁻¹ * √(1 + 2 * a)) = Af * (r * √(1 + 2 * a)) := by
        field_simp
      rw [sq]
      exact u1.trans ((mul_le_mul_of_nonneg_left hr hAf.le).trans (e ▸ u3))
    have t0 : ∀ i, 0 ≤ ti C a i x := fun i =>
      (F.T (R0 a) ‖x i - C i‖ hR5 (norm_nonneg _)).1
    have F0 : Fpq a (ti C a p x) (ti C a q x) ≤ 0 := by
      have d := Z.dt
      have a1 : |ti C a p x - ti C a q x| ≤ ti C a p x + ti C a q x :=
        abs_le.2 ⟨by linarith [t0 p, t0 q], by linarith [t0 p, t0 q]⟩
      have a2 : 0 ≤ 1 - |ti C a p x - ti C a q x| / a := by
        rw [sub_nonneg, div_le_one ha0]; linarith
      have a3 : 1 - |ti C a p x - ti C a q x| / a ≤ 1 := by
        have := div_nonneg (abs_nonneg (ti C a p x - ti C a q x)) ha0.le
        linarith
      have a4 := Real.log_nonpos a2 a3
      have a5 : -(ti C a p x + ti C a q x) / (2 * a)
          + |ti C a p x - ti C a q x| / (2 * a) ≤ 0 := by
        rw [← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      unfold Fpq
      linarith
    have K1' : Kcor C5 C a p q x ≤ 1 := (abs_le.1 (hK1 x Z.df)).2
    have e : Phm C5 C a p q x = g * (frep (xiS C a p q x) / frep (2 * a))
        * Real.exp (Fpq a (ti C a p x) (ti C a q x) + Kcor C5 C a p q x) := by
      have e1 : hfun C a p q x = Real.log (frep (xiS C a p q x) / frep (2 * a))
          + (-Lx C a p q x - Lx C a q p x)
          + Fpq a (ti C a p x) (ti C a q x) := by
        unfold hfun Lx; ring
      simp only [Phm, hg, G0]
      rw [e1, add_assoc, add_assoc, Real.exp_add, Real.exp_add,
        Real.exp_log (div_pos fx f2a)]
      ring
    rw [e]
    have ex : Real.exp (Fpq a (ti C a p x) (ti C a q x) + Kcor C5 C a p q x)
        ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ratio g00.le) ex (Real.exp_pos _).le
      (mul_nonneg g00.le (mul_nonneg (sq_nonneg _) r0))).trans (le_of_eq (by ring))
  -- the size of `ξ*`
  have st : ∀ i, ‖stars C a x i - C i‖ ≤ ‖x i - C i‖ := by
    intro i
    unfold stars star
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sig_unit _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (sig_unit _).2
  have xi2 : ∀ i j : Fin n, xiS C a p q x ≤ 2 * ‖stars C a x q - stars C a x p‖ := by
    intro _ _
    unfold xiS slab
    have h := abs_real_inner_le_norm (stars C a x q - stars C a x p) (ax C a p q)
    rw [he, mul_one] at h
    linarith [(abs_le.1 h).2]
  have Φgen : Phm C5 C a p q x ≤ 2 * Af ^ 2 * Real.exp 1 * g := by
    have d : ‖stars C a x q - stars C a x p‖ ≤ 3 * a := by
      have t1 := norm_sub_le_norm_sub_add_norm_sub (stars C a x q) (C q) (stars C a x p)
      have t2 := norm_sub_le_norm_sub_add_norm_sub (C q) (C p) (stars C a x p)
      rw [norm_sub_rev (C p) (stars C a x p), hcqp] at t2
      linarith [st p, st q, Z.ra p, Z.ra q]
    have := Φle 2 zero_le_two (by
      rw [Real.sqrt_le_left (by positivity), mul_pow,
        Real.sq_sqrt (by linarith : 0 ≤ 1 + 2 * a)]
      linarith [xi2 p q])
    exact this.trans (le_of_eq (by ring))
  have Φnear : ∀ i j : Fin n, (i = p ∧ j = q) ∨ (i = q ∧ j = p) → ‖x i - C j‖ ≤ mm a →
      Phm C5 C a p q x ≤ 2 * Af ^ 2 * √(mm a / a) * Real.exp 1 * g := by
    intro i j hij hR
    have hc' : ‖C i - C j‖ = a := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hcpq, hcqp]
    have ri : a - mm a ≤ ‖x i - C i‖ := by
      have t := norm_sub_le_norm_sub_add_norm_sub (C i) (x i) (C j)
      rw [norm_sub_rev (C i) (x i), hc'] at t
      linarith
    have rj : ‖x j - C j‖ ≤ 2 * mm a := by
      have s := Z.sum
      have : 100 * K * Real.log a ≤ mm a := F.B.hK
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith [mul_nonneg
        (by linarith : (0 : ℝ) ≤ K) hl0]
    have si : stars C a x i = x i := by
      have : sig (‖x i - C i‖ / R0 a - 1) = 1 := by
        refine sig_high ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hR0]
        have h48 := F.B.hL
        have : R0 a = 3 * Real.log a := rfl
        linarith [Nm.Lm, Nm.ma, Nm.Lge]
      unfold stars star
      rw [this, one_smul, add_sub_cancel]
    have d : ‖stars C a x j - stars C a x i‖ ≤ 3 * mm a := by
      have t1 := norm_sub_le_norm_sub_add_norm_sub (stars C a x j) (C j) (stars C a x i)
      rw [si] at t1 ⊢
      rw [norm_sub_rev (C j) (x i)] at t1
      linarith [st j]
    have d' : ‖stars C a x q - stars C a x p‖ ≤ 3 * mm a := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact d
      · rw [norm_sub_rev]; exact d
    have := Φle (2 * √(mm a / a)) (by positivity) (by
      have w0 : 0 ≤ mm a / a := div_nonneg hm0.le ha0.le
      rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt w0,
        Real.sq_sqrt (by linarith : 0 ≤ 1 + 2 * a)]
      have e : mm a / a * (1 + 2 * a) = mm a / a + 2 * mm a := by field_simp
      have e' : (2 : ℝ) ^ 2 * (mm a / a) * (1 + 2 * a) = 4 * (mm a / a) + 8 * mm a := by
        linear_combination 4 * e
      rw [e']
      linarith [xi2 p q])
    exact this.trans (le_of_eq (by ring))
  exact ⟨Φgen, Φnear⟩

end Results.Exchange.Up
