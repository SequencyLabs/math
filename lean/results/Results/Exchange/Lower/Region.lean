import Results.Exchange.Lower.Large
import Results.Exchange.Residence

/-! Package B17, "Lower": the geometry of `Ω`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N

namespace Results.Exchange.Low

variable {n : ℕ}

/-- The size of `τ_R` with the constant `A`. -/
def TauOK (A : ℝ) : Prop := ∀ R r : ℝ, 5 ≤ R → 0 ≤ r →
  -cR R * max (r - R) 0 - A ≤ tau R r - max (r - R) 0 ∧
  tau R r - max (r - R) 0 ≤ A + Real.log (max 1 (r / R))

/-- Such a constant exists. -/
theorem exists_tauOK : ∃ A : ℝ, ∀ A', A ≤ A' → TauOK A' := by
  obtain ⟨A, h⟩ := tau_size
  refine ⟨A, fun A' hA R r hR hr => ?_⟩
  obtain ⟨_, h1, h2, _⟩ := h R r hR hr
  exact ⟨by linarith, by linarith⟩

/-- `c_{R_0} ≤ 8 a^(-3)`. -/
theorem cR_R0 {a A K : ℝ} (L : Lg a A K) : 0 ≤ cR (R0 a) ∧ cR (R0 a) ≤ 8 * a ^ (-(3 : ℝ)) := by
  obtain ⟨h0, h1⟩ := cR_bounds L.R0_ge
  refine ⟨h0.le, h1.trans_eq ?_⟩
  rw [Real.rpow_def_of_pos L.a0, R0]
  ring_nf

section
variable {a A K : ℝ} {C : Fin n → E3} {p q : Fin n} {x : Pos n}

/-- What a point of `Ω` satisfies, one electron at a time. -/
structure InOm (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : Prop where
  mp : mm a ≤ ‖x p - C q‖
  mq : mm a ≤ ‖x q - C p‖
  ep : exc (C p) (C q) a (x p) ≤ Lam a
  eq : exc (C q) (C p) a (x q) ≤ Lam a
  t : ti C a p x + ti C a q x ≤ a + 8 * K * Real.log a
  third : ∀ i, i ≠ p → i ≠ q → ti C a i x ≤ 8 * K * Real.log a

/-- The points of `Om`. -/
theorem inOm_of_mem (h : x ∈ Om C a K p q) : InOm C a K p q x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The moving electrons are within `a + Λ - m`. -/
theorem r_le (h : InOm C a K p q x) : ‖x p - C p‖ ≤ a + Lam a - mm a ∧
    ‖x q - C q‖ ≤ a + Lam a - mm a := by
  have h1 := h.ep
  have h2 := h.eq
  have h3 := h.mp
  have h4 := h.mq
  unfold exc at h1 h2
  exact ⟨by linarith, by linarith⟩

variable (L : Lg a A K) (T : TauOK A)
include L T

/-- `τ ≤ r + A + log a` for `r ≤ a`. -/
theorem tau_upper {r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) : tau (R0 a) r ≤ r + A + Real.log a := by
  have h := (T (R0 a) r L.R0_ge hr).2
  have hR := L.R0_ge
  have ha := L.ha
  have h1 : max (r - R0 a) 0 ≤ r := max_le (by linarith) hr
  have h2 : Real.log (max 1 (r / R0 a)) ≤ Real.log a := by
    refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by linarith) ?_)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The lower bound of `τ`. -/
theorem tau_lower {r : ℝ} (hr : 0 ≤ r) :
    (1 - cR (R0 a)) * max (r - R0 a) 0 ≤ tau (R0 a) r + A := by
  have h := (T (R0 a) r L.R0_ge hr).1
  linarith

omit T in
/-- `10 K log a ≤ a/100`. -/
theorem third_room : 10 * K * Real.log a ≤ a / 100 := by
  have := L.hKa
  linarith

omit T in
/-- `c_{R_0}` is negligible. -/
theorem cR_room : cR (R0 a) ≤ 1 / 2 ∧
    2 * cR (R0 a) * (a + 8 * K * Real.log a + 2 * A) ≤ 1 := by
  obtain ⟨h0, h1⟩ := cR_R0 L
  have hT := L.hT
  have hK := L.hK
  have hl := L.hlog
  have hA := L.hA
  have ha := L.ha
  have hX : 1000 ≤ a + 8 * K * Real.log a + 2 * A := by
    have : 0 ≤ 8 * K * Real.log a := mul_nonneg (by linarith) (by linarith)
    linarith
  have h2 : 2 * cR (R0 a) * (a + 8 * K * Real.log a + 2 * A) ≤ 1 := by
    refine le_trans ?_ hT
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ a + 8 * K * Real.log a + 2 * A)
    nlinarith
  refine ⟨?_, h2⟩
  have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 2 * cR (R0 a))
  linarith

omit T in
/-- `(1 - c) m ≤ t` with a small `c` gives `m ≤ t + 1`. -/
theorem undo_cR {m t : ℝ} (_ : 0 ≤ m) (hm : (1 - cR (R0 a)) * m ≤ t)
    (ht : t ≤ a + 8 * K * Real.log a + 2 * A) : m ≤ t + 1 := by
  obtain ⟨h1, h2⟩ := cR_room L
  have h0 := (cR_R0 L).1
  have h3 : 0 < 1 - cR (R0 a) := by linarith
  have h4 : t * (2 * cR (R0 a)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ 2 * cR (R0 a))
    linarith
  refine le_of_mul_le_mul_left (hm.trans ?_) h3
  nlinarith

/-- `r_p + r_q` on `Ω`. -/
theorem r_sum (h : InOm C a K p q x) :
    max (‖x p - C p‖ - R0 a) 0 + max (‖x q - C q‖ - R0 a) 0
      ≤ a + 8 * K * Real.log a + 2 * A + 1 ∧
    ‖x p - C p‖ + ‖x q - C q‖ ≤ a + 10 * K * Real.log a := by
  have h1 := tau_lower L T (norm_nonneg (x p - C p))
  have h2 := tau_lower L T (norm_nonneg (x q - C q))
  have h3 := h.t
  unfold ti at h3
  have h4 := undo_cR L (m := max (‖x p - C p‖ - R0 a) 0 + max (‖x q - C q‖ - R0 a) 0)
    (t := a + 8 * K * Real.log a + 2 * A)
    (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by linarith) le_rfl
  refine ⟨h4, ?_⟩
  have h5 := le_max_left (‖x p - C p‖ - R0 a) 0
  have h6 := le_max_left (‖x q - C q‖ - R0 a) 0
  have hK := L.hK
  have hl := L.hlog
  have hAl := L.hAl
  have h7 : 40000 * Real.log a ≤ K * Real.log a := mul_le_mul_of_nonneg_right hK (by linarith)
  unfold R0 at h4 h5 h6
  linarith

/-- The third electron stays at its nucleus. -/
theorem r_third (h : InOm C a K p q x) {i : Fin n} (hp : i ≠ p) (hq : i ≠ q) :
    ‖x i - C i‖ ≤ 10 * K * Real.log a := by
  have h1 := tau_lower L T (norm_nonneg (x i - C i))
  have h3 := h.third i hp hq
  unfold ti at h3
  have ha := L.ha
  have hA := L.hA
  have h4 := undo_cR L (m := max (‖x i - C i‖ - R0 a) 0) (t := 8 * K * Real.log a + A)
    (le_max_right _ _) (by linarith) (by linarith)
  have h5 := le_max_left (‖x i - C i‖ - R0 a) 0
  have hK := L.hK
  have hl := L.hlog
  have hAl := L.hAl
  have h7 : 40000 * Real.log a ≤ K * Real.log a := mul_le_mul_of_nonneg_right hK (by linarith)
  unfold R0 at h4 h5
  linarith

omit T in
/-- `τ_i ≥ 0`. -/
theorem ti_nonneg (i : Fin n) : 0 ≤ ti C a i x :=
  by
    have h := (tau_size).choose_spec (R0 a) ‖x i - C i‖ L.R0_ge (norm_nonneg _)
    exact h.1

/-- `τ_i < a` on `Ω`. -/
theorem ti_lt (h : InOm C a K p q x) (i : Fin n) : ti C a i x < a := by
  have ha := L.ha
  have hA := L.hA
  have hAl := L.hAl
  have hl := L.hlog
  have hm := L.hm
  have hLm := L.Lam_mm
  have hLg := L.Lam_ge
  have hL := L.hLam
  have key : ∀ r : ℝ, 0 ≤ r → r ≤ a + Lam a - mm a → tau (R0 a) r < a := fun r hr hra => by
    have := tau_upper L T hr (by linarith)
    linarith
  unfold ti
  by_cases hp : i = p
  · subst hp; exact key _ (norm_nonneg _) (r_le h).1
  by_cases hq : i = q
  · subst hq; exact key _ (norm_nonneg _) (r_le h).2
  have h1 := r_third L T h hp hq
  have h2 := third_room L
  exact key _ (norm_nonneg _) (by linarith)

/-- `|τ_p - τ_q| < a` on `Ω`. -/
theorem ti_diff (h : InOm C a K p q x) : |ti C a p x - ti C a q x| < a := by
  have h1 := ti_lt L T h p
  have h2 := ti_lt L T h q
  have h3 := ti_nonneg (C := C) (x := x) L p
  have h4 := ti_nonneg (C := C) (x := x) L q
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- `Ω` lies in `D_f`. -/
theorem mem_Df (h : InOm C a K p q x) : x ∈ Df C a K p q := by
  have hm := L.mm_ge
  have h1 := h.mp
  have h2 := h.mq
  exact ⟨(r_sum L T h).2, h.ep, h.eq, by linarith, by linarith,
    fun i hp hq => r_third L T h hp hq⟩

end

/-- A point near the segment of two nuclei is far from the third one. -/
theorem far_third {a lam : ℝ} {x cp cq ck : E3} (ha : 0 < a) (hlam : lam ≤ a / 100)
    (h1 : ‖cp - cq‖ = a) (h2 : ‖cp - ck‖ = a) (h3 : ‖cq - ck‖ = a)
    (hx : ‖x - cp‖ + ‖x - cq‖ ≤ a + lam) : a / 4 ≤ ‖x - ck‖ := by
  have huv : ‖(x - cp) - (x - cq)‖ = a := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev, h1]
  have hww : ‖(ck - cp) - (ck - cq)‖ = a := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev, h1]
  have P := parallelogram_law_with_norm ℝ (x - cp) (x - cq)
  have Q := parallelogram_law_with_norm ℝ (ck - cp) (ck - cq)
  rw [huv] at P
  rw [hww, norm_sub_rev ck cp, norm_sub_rev ck cq, h2, h3] at Q
  have s1 : ‖(x - cp) + (x - cq)‖ ≤ 11 / 10 * a := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have h4 : (‖x - cp‖ + ‖x - cq‖) ^ 2 ≤ (101 / 100 * a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_nonneg (norm_nonneg (x - cp)) (norm_nonneg (x - cq))]
  have s2 : 17 / 10 * a ≤ ‖(ck - cp) + (ck - cq)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith
  have e : (x - cp) + (x - cq) - ((ck - cp) + (ck - cq)) = (2 : ℝ) • (x - ck) := by
    rw [two_smul]; abel
  have s3 := norm_sub_norm_le ((ck - cp) + (ck - cq)) ((x - cp) + (x - cq))
  rw [norm_sub_rev, e, norm_smul, Real.norm_two] at s3
  linarith

section
variable {a A K : ℝ} {C : Fin n → E3} {p q : Fin n} {x : Pos n}
variable (L : Lg a A K) (T : TauOK A) (hC : Equi a C) (hpq : p ≠ q) (h : InOm C a K p q x)
include L T hC hpq h

omit T in
/-- The third nucleus is far. -/
theorem far_k {k : Fin n} (hp : k ≠ p) (hq : k ≠ q) :
    a / 4 ≤ ‖x p - C k‖ ∧ a / 4 ≤ ‖x q - C k‖ := by
  have hlam : Lam a ≤ a / 100 := by
    have := L.Lam_mm
    have := L.Lam_ge
    have := L.hm
    linarith
  have h1 := h.ep
  have h2 := h.eq
  unfold exc at h1 h2
  exact ⟨far_third L.a0 hlam (hC p q hpq) (hC p k hp.symm) (hC q k hq.symm) (by linarith),
    far_third L.a0 hlam (hC q p hpq.symm) (hC q k hq.symm) (hC p k hp.symm) (by linarith)⟩

/-- Every electron is at distance at least `m` from the other nuclei. -/
theorem cross_far (i l : Fin n) (hil : l ≠ i) : mm a ≤ ‖x i - C l‖ := by
  have hm := L.hm
  have ha := L.ha
  by_cases hp : i = p
  · subst hp
    by_cases hq : l = q
    · subst hq; exact h.mp
    · have := (far_k L hC hpq h hil hq).1
      linarith
  by_cases hq : i = q
  · subst hq
    by_cases hp' : l = p
    · subst hp'; exact h.mq
    · have := (far_k L hC hpq h hp' hil).2
      linarith
  have h1 := r_third L T h hp hq
  have h2 := third_room L
  have h3 := norm_sub_norm_le (C i - C l) (C i - x i)
  rw [hC i l hil.symm, sub_sub_sub_cancel_left, norm_sub_rev (C i) (x i)] at h3
  linarith

/-- No penalty on `Ω`. -/
theorem pen_zero : pen C a x = 0 := by
  unfold pen
  rw [ite_eq_right]
  rintro ⟨s, hs, hN⟩
  have ha := L.ha
  have moved : ∀ i, s i ≠ i → 7 * a / 8 ≤ ‖x i - C i‖ := fun i hi => by
    have h1 := hN i
    have h2 := norm_sub_norm_le (C i - C (s i)) (x i - C (s i))
    rw [hC i (s i) hi.symm, sub_sub_sub_cancel_right, norm_sub_rev (C i) (x i)] at h2
    linarith
  have h3 := third_room L
  have only : ∀ i, s i ≠ i → i = p ∨ i = q := fun i hi => by
    by_contra hc
    push Not at hc
    have h1 := r_third L T h hc.1 hc.2
    have h2 := moved i hi
    linarith
  have both : s p ≠ p ∧ s q ≠ q := by
    have go : ∀ u v : Fin n, u ≠ v → (u = p ∧ v = q) ∨ (u = q ∧ v = p) → s u ≠ u →
        s v ≠ v := by
      intro u v huv huvpq hu
      have hsu : s u = v := by
        by_contra hc
        have hfar : a / 4 ≤ ‖x u - C (s u)‖ := by
          rcases huvpq with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · subst e1; subst e2; exact (far_k L hC hpq h hu hc).1
          · subst e1; subst e2; exact (far_k L hC hpq h hc hu).2
        have := hN u
        linarith
      intro hv
      exact huv (s.injective (hsu.trans hv.symm))
    have : ∃ i, s i ≠ i := by
      by_contra hc
      push Not at hc
      exact hs (Equiv.ext hc)
    obtain ⟨i, hi⟩ := this
    rcases only i hi with e | e
    · subst e; exact ⟨hi, go i q hpq (Or.inl ⟨rfl, rfl⟩) hi⟩
    · subst e; exact ⟨go i p hpq.symm (Or.inr ⟨rfl, rfl⟩) hi, hi⟩
  have h1 := moved p both.1
  have h2 := moved q both.2
  have h4 := (r_sum L T h).2
  linarith

/-- `W ≥ -9/m` on `Ω`. -/
theorem W_ge (hn : n ≤ 3) : -(9 / mm a) ≤ Wpot C a x := by
  have hm : 0 < mm a := by have := L.mm_ge; linarith
  have hinj : Function.Injective C := fun i j hij => by
    by_contra hc
    have := hC i j hc
    rw [hij, sub_self, norm_zero] at this
    exact L.a0.ne this
  have e : Wpot C a x = -(∑ j, ∑ l ∈ Finset.univ.erase j, 1 / ‖x j - C l‖)
      + (∑ pr ∈ allPairs n, 1 / ‖x pr.1 - x pr.2‖) + n * (n - 1) / (2 * a) := by
    have h1 : ∀ j : Fin n, (∑ c ∈ Finset.univ.image C, 1 / ‖x j - c‖)
        = (∑ l ∈ Finset.univ.erase j, 1 / ‖x j - C l‖) + 1 / ‖x j - C j‖ := fun j => by
      rw [Finset.sum_image (fun u _ v _ huv => hinj huv),
        Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    unfold Wpot pot labPot
    simp only [h1, Finset.sum_add_distrib]
    ring
  have h2 : (∑ j, ∑ l ∈ Finset.univ.erase j, 1 / ‖x j - C l‖) ≤ 9 / mm a := by
    have h3 : ∀ j : Fin n, (∑ l ∈ Finset.univ.erase j, 1 / ‖x j - C l‖) ≤ 3 * (1 / mm a) := by
      intro j
      refine (Finset.sum_le_card_nsmul _ _ (1 / mm a) fun l hl => ?_).trans ?_
      · exact one_div_le_one_div_of_le hm
          (cross_far L T hC hpq h j l (Finset.ne_of_mem_erase hl))
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (Finset.univ.erase j).card ≤ 3 :=
          (Finset.card_erase_le).trans (by simpa using hn)
        exact_mod_cast this
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 3 * (1 / mm a))
    refine this.trans_eq (by ring)
  have h4 : 0 ≤ ∑ pr ∈ allPairs n, 1 / ‖x pr.1 - x pr.2‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h5 : (0 : ℝ) ≤ n * (n - 1) / (2 * a) := by
    have := L.a0
    have h6 : (1 : ℝ) ≤ n := by
      have : 0 < n := p.pos
      exact_mod_cast this
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [e]
  linarith

end

end Results.Exchange.Low
