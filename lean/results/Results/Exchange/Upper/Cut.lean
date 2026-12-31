import Results.Exchange.Upper.Region

/-! The cut-off `η`: where it lives, that it is Lipschitz, and the size of its derivatives. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

/-! ### The arguments of the factors -/

/-- Argument of the first cut-off layer. -/
def th1 (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  (‖x p - C q‖ - mm a / 2) / (mm a / 2)
/-- Argument of the third cut-off layer. -/
def th3 (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  (Lam a - exc (C p) (C q) a (x p)) / (Lam a / 2)
/-- Argument of the fifth cut-off layer. -/
def th5 (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  (a + 8 * K * Real.log a - ti C a p x - ti C a q x) / (4 * K * Real.log a)
/-- Argument of the sixth cut-off layer. -/
def th6 (C : Fin n → E3) (a K : ℝ) (i : Fin n) (x : Pos n) : ℝ :=
  (8 * K * Real.log a - ti C a i x) / (4 * K * Real.log a)

/-- The cut-off written with the named layer arguments. -/
theorem eta_eq (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) :
    eta C a K p q x = sig (th1 C a p q x) * sig (th1 C a q p x) * sig (th3 C a p q x)
      * sig (th3 C a q p x) * sig (th5 C a K p q x)
      * ∏ i ∈ (Finset.univ.erase p).erase q, sig (th6 C a K i x) := rfl

/-- The step function is nonnegative. -/
theorem sig_pos {t : ℝ} (h : sig t ≠ 0) : 0 < t := by
  by_contra c
  exact h (sig_low (not_lt.1 c))

/-- The cut-off takes values in the unit interval. -/
theorem eta_unit (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) :
    0 ≤ eta C a K p q x ∧ eta C a K p q x ≤ 1 := by
  rw [eta_eq]
  have m : ∀ u v : ℝ, 0 ≤ u ∧ u ≤ 1 → 0 ≤ v ∧ v ≤ 1 → 0 ≤ u * v ∧ u * v ≤ 1 :=
    fun u v hu hv => ⟨mul_nonneg hu.1 hv.1, by nlinarith [hu.1, hv.1, hu.2, hv.2]⟩
  have P : 0 ≤ (∏ i ∈ (Finset.univ.erase p).erase q, sig (th6 C a K i x))
      ∧ ∏ i ∈ (Finset.univ.erase p).erase q, sig (th6 C a K i x) ≤ 1 :=
    Finset.prod_induction (fun i => sig (th6 C a K i x)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) m
      ⟨zero_le_one, le_rfl⟩ fun _ _ => sig_unit _
  exact m _ _ (m _ _ (m _ _ (m _ _ (m _ _ (sig_unit _) (sig_unit _)) (sig_unit _))
    (sig_unit _)) (sig_unit _)) P

/-- Support of the cut-off. -/
theorem mem_of_eta_ne {C : Fin n → E3} {a K : ℝ} {p q : Fin n} {x : Pos n} (hm : 0 < mm a)
    (hL : 0 < Lam a) (hK : 0 < 4 * K * Real.log a) (h : eta C a K p q x ≠ 0) :
    x ∈ Zs C a K p q := by
  rw [eta_eq] at h
  obtain ⟨h, h6⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h, h5⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h, h4⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have hm2 : 0 < mm a / 2 := by linarith
  have hL2 : 0 < Lam a / 2 := by linarith
  have a1 := (div_pos_iff_of_pos_right hm2).1 (sig_pos h1)
  have a2 := (div_pos_iff_of_pos_right hm2).1 (sig_pos h2)
  have a3 := (div_pos_iff_of_pos_right hL2).1 (sig_pos h3)
  have a4 := (div_pos_iff_of_pos_right hL2).1 (sig_pos h4)
  have a5 := (div_pos_iff_of_pos_right hK).1 (sig_pos h5)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, fun i hip hiq => ?_⟩
  have hi : i ∈ (Finset.univ.erase p).erase q := by simp [hip, hiq]
  have a6 := (div_pos_iff_of_pos_right hK).1 (sig_pos (Finset.prod_ne_zero_iff.1 h6 i hi))
  linarith

/-! ### Lipschitz -/

/-- The distance to a point is locally Lipschitz. -/
theorem loc_dist (p : Fin n) (c : E3) (x : Pos n) : Loc (fun y : Pos n => ‖y p - c‖) x :=
  (lipAt_global (L := 1) (fun y z => (lip_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left ((lip_apply p y z).trans (one_mul _).le) zero_le_one)) x).loc
    zero_le_one

/-- The excess is locally Lipschitz. -/
theorem loc_exc (ci cj : E3) (a : ℝ) (p : Fin n) (x : Pos n) :
    Loc (fun y : Pos n => exc ci cj a (y p)) x := by
  have e : (fun y : Pos n => exc ci cj a (y p))
      = fun y => (‖y p - ci‖ + ‖y p - cj‖) + -a := by
    funext y; unfold exc; ring
  rw [e]
  exact ((loc_dist p ci x).add (loc_dist p cj x)).add (loc_const _ x)

/-- The travel coordinate is locally Lipschitz. -/
theorem loc_ti {a : ℝ} (hR : 5 ≤ R0 a) (C : Fin n → E3) (i : Fin n) (x : Pos n) :
    Loc (ti C a i) x := (lip_ti hR C i x).loc (by norm_num)

/-- The step of a Lipschitz function is Lipschitz. -/
theorem loc_sig {f : Pos n → ℝ} {x : Pos n} (h : Loc f x) : Loc (fun y => sig (f y)) x :=
  h.comp_c1 (contDiff_sg.of_le one_le_two)

/-- Division by a constant keeps local Lipschitz continuity. -/
theorem loc_div {f : Pos n → ℝ} {x : Pos n} (h : Loc f x) (c : ℝ) :
    Loc (fun y => f y / c) x := by
  simp only [div_eq_mul_inv]
  exact h.mul (loc_const _ x)

/-- The cut-off is locally Lipschitz. -/
theorem loc_eta {a K : ℝ} (hR : 5 ≤ R0 a) (C : Fin n → E3) (p q : Fin n) (x : Pos n) :
    Loc (eta C a K p q) x := by
  have l1 : ∀ p q : Fin n, Loc (th1 C a p q) x := fun p q =>
    loc_div ((loc_dist p (C q) x).add (loc_const (-(mm a / 2)) x)) _
  have l3 : ∀ p q : Fin n, Loc (th3 C a p q) x := fun p q => by
    have e : th3 C a p q = fun y => (Lam a + (-1) * exc (C p) (C q) a (y p)) / (Lam a / 2) := by
      funext y; unfold th3; ring
    rw [e]
    exact loc_div ((loc_const _ x).add ((loc_const _ x).mul (loc_exc _ _ _ p x))) _
  have l5 : Loc (th5 C a K p q) x := by
    have e : th5 C a K p q = fun y => (a + 8 * K * Real.log a
        + (-1) * (ti C a p y + ti C a q y)) / (4 * K * Real.log a) := by
      funext y; unfold th5; ring
    rw [e]
    exact loc_div ((loc_const _ x).add ((loc_const _ x).mul
      ((loc_ti hR C p x).add (loc_ti hR C q x)))) _
  have l6 : ∀ i : Fin n, Loc (th6 C a K i) x := fun i => by
    have e : th6 C a K i = fun y => (8 * K * Real.log a + (-1) * ti C a i y)
        / (4 * K * Real.log a) := by
      funext y; unfold th6; ring
    rw [e]
    exact loc_div ((loc_const _ x).add ((loc_const _ x).mul (loc_ti hR C i x))) _
  have e : eta C a K p q = fun y => sig (th1 C a p q y) * sig (th1 C a q p y)
      * sig (th3 C a p q y) * sig (th3 C a q p y) * sig (th5 C a K p q y)
      * ∏ i ∈ (Finset.univ.erase p).erase q, sig (th6 C a K i y) := rfl
  rw [e]
  exact (((((loc_sig (l1 p q)).mul (loc_sig (l1 q p))).mul (loc_sig (l3 p q))).mul
    (loc_sig (l3 q p))).mul (loc_sig l5)).mul
    (loc_prod _ fun i _ => loc_sig (l6 i))

/-! ### Derivatives -/

/-- Off the singular set no electron sits on a nucleus. -/
theorem not_sing_C {C : Fin n → E3} {x : Pos n} (hx : x ∉ sing C) (i j : Fin n) : x i ≠ C j :=
  fun h => hx (Or.inl ⟨i, j, h⟩)

/-- Factor bounds for the first layer. -/
theorem bp_th1 {C : Fin n → E3} {a : ℝ} {x : Pos n} (hx : x ∉ sing C) (hm : 1 ≤ mm a)
    (p q : Fin n) : Bp (fun y => sig (th1 C a p q y)) x
      (12 / mm a * chi (th1 C a p q x)) (556 / mm a * chi (th1 C a p q x)) := by
  have hm0 : 0 < mm a := by linarith
  have hd := jt_dist (x := x) (p := p) (c := C q) (not_sing_C hx p q)
  have J := (hd.const_mul (2 / mm a)).add (jt_const (-1) x)
  have e : th1 C a p q = fun y => 2 / mm a * ‖y p - C q‖ + -1 := by
    funext y; unfold th1; field_simp; ring
  have cd : ContDiffAt ℝ 2 (th1 C a p q) x := e ▸ J.cd
  have h := bp_sig (g := 6 / mm a) (l := 8 / mm a ^ 2) cd (fun hmem => by
    have hR : mm a / 2 ≤ ‖x p - C q‖ := by
      have := hmem.1
      unfold th1 at this
      have := (le_div_iff₀ (by linarith : 0 < mm a / 2)).1 this
      linarith
    have J' : Jt (th1 C a p q) x (|2 / mm a| * 3 + 0) (|2 / mm a| * (2 / ‖x p - C q‖) + 0) :=
      e ▸ J
    have hab : |2 / mm a| = 2 / mm a := abs_of_nonneg (by positivity)
    refine ⟨J'.n1.trans (le_of_eq (by rw [hab]; ring)), J'.lp.trans ?_⟩
    rw [hab, add_zero]
    have h4 : 2 / ‖x p - C q‖ ≤ 4 / mm a := by
      rw [div_le_div_iff₀ (by linarith) hm0]; linarith
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq (by ring)))
  have c0' := chi_nonneg (th1 C a p q x)
  refine ⟨h.toJt.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ?_ c0'), h.h0, h.h1⟩
  have h1 : 1 / mm a ^ 2 ≤ 1 / mm a :=
    one_div_le_one_div_of_le hm0 (le_self_pow₀ hm two_ne_zero)
  have h2 : 0 ≤ 1 / mm a := by positivity
  have e1 : 15 * (6 / mm a) ^ 2 + 2 * (8 / mm a ^ 2) = 556 * (1 / mm a ^ 2) := by ring
  rw [e1, div_eq_mul_one_div 556]
  linarith

/-- Factor bounds for the third layer. -/
theorem bp_th3 {C : Fin n → E3} {a : ℝ} {x : Pos n} (hx : x ∉ sing C) (hL : 4 ≤ Lam a)
    {p q : Fin n} (hc : ‖C p - C q‖ ≤ a) : Bp (fun y => sig (th3 C a p q y)) x
      (24 * chi (th3 C a p q x)) (2176 * chi (th3 C a p q x)) := by
  have hL0 : 0 < Lam a := by linarith
  have h1 := jt_dist (x := x) (p := p) (c := C p) (not_sing_C hx p p)
  have h2 := jt_dist (x := x) (p := p) (c := C q) (not_sing_C hx p q)
  have J := ((h1.add h2).const_mul (-(2 / Lam a))).add (jt_const (2 + 2 * a / Lam a) x)
  have e : th3 C a p q = fun y => -(2 / Lam a) * (‖y p - C p‖ + ‖y p - C q‖)
      + (2 + 2 * a / Lam a) := by
    funext y; unfold th3 exc; field_simp; ring
  have cd : ContDiffAt ℝ 2 (th3 C a p q) x := e ▸ J.cd
  have h := bp_sig (g := 12) (l := 8) cd (fun hmem => by
    have hE : exc (C p) (C q) a (x p) ≤ Lam a ∧ Lam a / 2 ≤ exc (C p) (C q) a (x p) := by
      obtain ⟨u, v⟩ := hmem
      unfold th3 at u v
      have u' := (le_div_iff₀ (by linarith : 0 < Lam a / 2)).1 u
      have v' := (div_le_one (by linarith : 0 < Lam a / 2)).1 v
      constructor <;> linarith
    have J' : Jt (th3 C a p q) x (|-(2 / Lam a)| * (3 + 3) + 0)
        (|-(2 / Lam a)| * (2 / ‖x p - C p‖ + 2 / ‖x p - C q‖) + 0) := e ▸ J
    have hab : |-(2 / Lam a)| = 2 / Lam a := by
      rw [abs_neg]; exact abs_of_nonneg (by positivity)
    have h2L : 2 / Lam a ≤ 1 / 2 := by
      rw [div_le_iff₀ hL0]; linarith
    have h2L0 : 0 ≤ 2 / Lam a := by positivity
    refine ⟨J'.n1.trans (by rw [hab]; linarith), J'.lp.trans ?_⟩
    rw [hab, add_zero]
    have b : ∀ r : ℝ, Lam a / 4 ≤ r → 2 / r ≤ 8 / Lam a := by
      intro r hr
      rw [div_le_div_iff₀ (by linarith) hL0]; linarith
    have hr : Lam a / 4 ≤ ‖x p - C p‖ ∧ Lam a / 4 ≤ ‖x p - C q‖ := by
      have t1 := norm_sub_le_norm_sub_add_norm_sub (x p) (C p) (C q)
      have t2 := norm_sub_le_norm_sub_add_norm_sub (x p) (C q) (C p)
      rw [norm_sub_rev (C q) (C p)] at t2
      have u := hE.2
      unfold exc at u
      constructor <;> linarith
    have s1 := b _ hr.1
    have s2 := b _ hr.2
    have s3 : 8 / Lam a ≤ 2 := by
      rw [div_le_iff₀ hL0]; linarith
    refine (mul_le_mul h2L (add_le_add (s1.trans s3) (s2.trans s3)) (by positivity)
      (by norm_num)).trans (by norm_num))
  have c0' := chi_nonneg (th3 C a p q x)
  exact ⟨h.toJt.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by norm_num) c0'),
    h.h0, h.h1⟩

/-- Factor bounds for the fifth layer. -/
theorem bp_th5 {C : Fin n → E3} {a K : ℝ} {x : Pos n} (hx : x ∉ sing C) (hR : 5 ≤ R0 a)
    (hK : 1 ≤ 4 * K * Real.log a) (p q : Fin n) :
    Bp (fun y => sig (th5 C a K p q y)) x
      (480 * chi (th5 C a K p q x)) (864400 * chi (th5 C a K p q x)) := by
  set c := 1 / (4 * K * Real.log a) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; exact div_nonneg zero_le_one (zero_le_one.trans hK)
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (lt_of_lt_of_le one_pos hK)]; exact hK
  have h1 := jt_tau hR (x := x) (p := p) (c := C p) (not_sing_C hx p p)
  have h2 := jt_tau hR (x := x) (p := q) (c := C q) (not_sing_C hx q q)
  have J := ((h1.add h2).const_mul (-c)).add (jt_const (c * (a + 8 * K * Real.log a)) x)
  have e : th5 C a K p q = fun y => -c * (tau (R0 a) ‖y p - C p‖ + tau (R0 a) ‖y q - C q‖)
      + c * (a + 8 * K * Real.log a) := by
    funext y; unfold th5 ti; rw [hc]; ring
  have cd : ContDiffAt ℝ 2 (th5 C a K p q) x := e ▸ J.cd
  have h := bp_sig (g := 240) (l := 200) cd (fun _ => by
    have J' : Jt (th5 C a K p q) x (|-c| * (120 + 120) + 0) (|-c| * (100 + 100) + 0) := e ▸ J
    rw [abs_neg, abs_of_nonneg hc0] at J'
    exact ⟨J'.n1.trans (by linarith), J'.lp.trans (by linarith)⟩)
  have c0' := chi_nonneg (th5 C a K p q x)
  exact ⟨h.toJt.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by norm_num) c0'),
    h.h0, h.h1⟩

/-- Factor bounds for the sixth layer. -/
theorem bp_th6 {C : Fin n → E3} {a K : ℝ} {x : Pos n} (hx : x ∉ sing C) (hR : 5 ≤ R0 a)
    (hK : 1 ≤ 4 * K * Real.log a) (i : Fin n) :
    Bp (fun y => sig (th6 C a K i y)) x
      (240 * chi (th6 C a K i x)) (216200 * chi (th6 C a K i x)) := by
  set c := 1 / (4 * K * Real.log a) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; exact div_nonneg zero_le_one (zero_le_one.trans hK)
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (lt_of_lt_of_le one_pos hK)]; exact hK
  have h1 := jt_tau hR (x := x) (p := i) (c := C i) (not_sing_C hx i i)
  have J := (h1.const_mul (-c)).add (jt_const (c * (8 * K * Real.log a)) x)
  have e : th6 C a K i = fun y => -c * tau (R0 a) ‖y i - C i‖ + c * (8 * K * Real.log a) := by
    funext y; unfold th6 ti; rw [hc]; ring
  have cd : ContDiffAt ℝ 2 (th6 C a K i) x := e ▸ J.cd
  have h := bp_sig (g := 120) (l := 100) cd (fun _ => by
    have J' : Jt (th6 C a K i) x (|-c| * 120 + 0) (|-c| * 100 + 0) := e ▸ J
    rw [abs_neg, abs_of_nonneg hc0] at J'
    exact ⟨J'.n1.trans (by linarith), J'.lp.trans (by linarith)⟩)
  have c0' := chi_nonneg (th6 C a K i x)
  exact ⟨h.toJt.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by norm_num) c0'),
    h.h0, h.h1⟩

/-- The sum of the indicators of the layers, with the weights in which the cost is paid. -/
def layers (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  chi (th1 C a p q x) / mm a + chi (th1 C a q p x) / mm a + chi (th3 C a p q x)
    + chi (th3 C a q p x) + chi (th5 C a K p q x)
    + ∑ i ∈ (Finset.univ.erase p).erase q, chi (th6 C a K i x)

/-- The cost of the cut-off is paid in the layers. -/
theorem eta_jet (hn : n = 2 ∨ n = 3) {C : Fin n → E3} {a K : ℝ} {p q : Fin n} (hpq : p ≠ q)
    (hc : ‖C p - C q‖ ≤ a) {x : Pos n} (hx : x ∉ sing C) (hm : 1 ≤ mm a) (hL : 4 ≤ Lam a) (hR : 5
        ≤ R0 a)
    (hK : 1 ≤ 4 * K * Real.log a) : ∃ G L : ℝ, Jt (eta C a K p q) x G L ∧
      500 * G + L / 2 ≤ 1000000 * layers C a K p q x := by
  have b1 := bp_th1 (C := C) hx hm p q
  have b2 := bp_th1 (C := C) hx hm q p
  have b3 := bp_th3 (C := C) hx hL hc
  have b4 := bp_th3 (C := C) hx hL (p := q) (q := p) (norm_sub_rev (C q) (C p) ▸ hc)
  have b5 := bp_th5 (C := C) hx hR hK p q
  have b6 := bp_prod (x := x) ((Finset.univ.erase p).erase q)
    (f := fun i y => sig (th6 C a K i y)) fun i _ => bp_th6 (C := C) hx hR hK i
  have B := ((((b1.mul b2).mul b3).mul b4).mul b5).mul b6
  have e : eta C a K p q = fun y => sig (th1 C a p q y) * sig (th1 C a q p y)
      * sig (th3 C a p q y) * sig (th3 C a q p y) * sig (th5 C a K p q y)
      * ∏ i ∈ (Finset.univ.erase p).erase q, sig (th6 C a K i y) := rfl
  refine ⟨_, _, e ▸ B.toJt, ?_⟩
  have le1 : ∀ t : ℝ, chi t ≤ 1 := fun t => by unfold chi; split_ifs <;> norm_num
  have c0' := fun t => chi_nonneg t
  have c1 := c0' (th1 C a p q x)
  have c2 := c0' (th1 C a q p x)
  have c3 := c0' (th3 C a p q x)
  have c4 := c0' (th3 C a q p x)
  have c5 := c0' (th5 C a K p q x)
  set S := ∑ i ∈ (Finset.univ.erase p).erase q, chi (th6 C a K i x) with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => chi_nonneg _
  have S1 : S ≤ 1 := by
    have hcard : ((Finset.univ.erase p).erase q).card ≤ 1 := by
      rw [Finset.card_erase_of_mem (by simp [Ne.symm hpq]),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    refine (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => le1 _).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have s1 : ∑ i ∈ (Finset.univ.erase p).erase q, 240 * chi (th6 C a K i x) = 240 * S := by
    rw [hS, Finset.mul_sum]
  have s2 : ∑ i ∈ (Finset.univ.erase p).erase q, 216200 * chi (th6 C a K i x)
      = 216200 * S := by
    rw [hS, Finset.mul_sum]
  have hm0 : 0 < mm a := by linarith
  have im : 1 / mm a ≤ 1 := (div_le_one hm0).2 hm
  have im0 : 0 ≤ 1 / mm a := by positivity
  have d1 : 0 ≤ chi (th1 C a p q x) / mm a := div_nonneg c1 hm0.le
  have d2 : 0 ≤ chi (th1 C a q p x) / mm a := div_nonneg c2 hm0.le
  have e1 : ∀ k t : ℝ, k / mm a * t = k * (t / mm a) := fun k t => by ring
  have u1 : chi (th1 C a p q x) / mm a ≤ 1 := (div_le_one hm0).2 ((le1 _).trans hm)
  have u2 : chi (th1 C a q p x) / mm a ≤ 1 := (div_le_one hm0).2 ((le1 _).trans hm)
  unfold layers
  rw [← hS, s1, s2]
  simp only [e1]
  set y1 := chi (th1 C a p q x) / mm a
  set y2 := chi (th1 C a q p x) / mm a
  set y3 := chi (th3 C a p q x)
  set y4 := chi (th3 C a q p x)
  set y5 := chi (th5 C a K p q x)
  have v3 : y3 ≤ 1 := le1 _
  have v4 : y4 ≤ 1 := le1 _
  have v5 : y5 ≤ 1 := le1 _
  set G := 12 * y1 + 12 * y2 + 24 * y3 + 24 * y4 + 480 * y5 + 240 * S with hG
  have G0 : 0 ≤ G := by positivity
  have G1 : G ≤ 792 := by linarith
  have G2 : G ^ 2 ≤ 792 * G := by
    rw [sq]; exact mul_le_mul_of_nonneg_right G1 G0
  have key : 556 * y1 + 556 * y2 + 2 * (12 * y1) * (12 * y2) + 2176 * y3
      + 2 * (12 * y1 + 12 * y2) * (24 * y3) + 2176 * y4
      + 2 * (12 * y1 + 12 * y2 + 24 * y3) * (24 * y4) + 864400 * y5
      + 2 * (12 * y1 + 12 * y2 + 24 * y3 + 24 * y4) * (480 * y5)
      + (216200 * S + (240 * S) ^ 2)
      + 2 * (12 * y1 + 12 * y2 + 24 * y3 + 24 * y4 + 480 * y5) * (240 * S)
      ≤ 556 * y1 + 556 * y2 + 2176 * y3 + 2176 * y4 + 864400 * y5 + 216200 * S + G ^ 2 := by
    rw [hG]
    nlinarith only [sq_nonneg (12 * y1), sq_nonneg (12 * y2), sq_nonneg (24 * y3),
      sq_nonneg (24 * y4), sq_nonneg (480 * y5)]
  have c1' := chi_nonneg (th1 C a p q x)
  linarith

end Results.Exchange.Up
