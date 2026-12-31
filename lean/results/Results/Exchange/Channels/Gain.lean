import Results.Exchange.Channels.Electron

/-! Lemma 12' (the gain of a good channel) of Proposition 10, part of package B14. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Chan

variable {n : ℕ}

/-- The channel `α` is good at `x`: every electron is good for it. -/
def GoodAt (C : Fin n → E3) (a : ℝ) (x : Pos n) (α : Fin n → Fin n) : Prop :=
  ∀ i, goodE C a x α i

open Classical in
/-- The gain `g_α` of a good channel. -/
def gain (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (x : Pos n)
    (α : Fin n → Fin n) : ℝ :=
  if ∃ i, R0 a ≤ ‖x i - C (α i)‖ then
    1 / 4 * ∑ i ∈ Finset.univ.filter (fun i => R0 a ≤ ‖x i - C (α i)‖), kslope c C a v x α i
  else if α ≠ id then 1 / (4 * R0 a) else A0 a / 2

/-- The ratio `(H₁ - E) Y_α / Y_α`. -/
def ratio (c : Ch) (C : Fin n → E3) (a δ : ℝ) (v : Fin n → Ver n) (x : Pos n)
    (α : Fin n → Fin n) : ℝ :=
  ∑ i, rho C (gex c C a v α i) (x i) + n * (n - 1) / (2 * a)
    + ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ + pen C a x - δ

/-- The repulsions against the attractions by the other nuclei, when all electrons sit. -/
theorem multipole {a R : ℝ} (hn : n = 2 ∨ n = 3) (ha : 0 < a) (hR : 0 ≤ R) (hRa : R ≤ a / 10)
    {C : Fin n → E3} (hC : Equi a C) {x : Pos n} (hx : ∀ i, ‖x i - C i‖ ≤ R) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, 1 / ‖x i - C j‖
      ≤ n * (n - 1) / (2 * a) + (∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖) + 24 * R / a ^ 2 := by
  have near : ∀ t h : ℝ, a - h ≤ t → t ≤ a + h → h ≤ a / 2 → 0 ≤ h →
      1 / a - 2 * h / a ^ 2 ≤ 1 / t ∧ 1 / t ≤ 1 / a + 2 * h / a ^ 2 := by
    intro t h h1 h2 h3 h4
    have t0 : 0 < t := by linarith
    have e : 1 / t - 1 / a = (a - t) / (t * a) := by field_simp
    have d : a ^ 2 / 2 ≤ t * a := by
      have := mul_le_mul_of_nonneg_right (show a / 2 ≤ t by linarith) ha.le
      nlinarith
    have b : |1 / t - 1 / a| ≤ 2 * h / a ^ 2 := by
      rw [e, abs_div, abs_of_pos (mul_pos t0 ha)]
      have u : |a - t| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
      have := div_le_div₀ h4 u (show 0 < a ^ 2 / 2 by positivity) d
      refine this.trans_eq ?_
      field_simp
    obtain ⟨b1, b2⟩ := abs_le.1 b
    constructor <;> linarith
  have other : ∀ i j, i ≠ j → 1 / ‖x i - C j‖ ≤ 1 / a + 2 * R / a ^ 2 := by
    intro i j hij
    have d := hC i j hij
    have u1 := norm_sub_le_norm_sub_add_norm_sub (C i) (x i) (C j)
    have u2 := norm_sub_le_norm_sub_add_norm_sub (x i) (C i) (C j)
    rw [norm_sub_rev (C i) (x i)] at u1
    have := hx i
    exact (near _ R (by linarith) (by linarith) (by linarith) hR).2
  have pair : ∀ i j, i ≠ j → 1 / a - 4 * R / a ^ 2 ≤ 1 / ‖x i - x j‖ := by
    intro i j hij
    have d := hC i j hij
    have e1 : x i - x j = (C i - C j) + ((x i - C i) - (x j - C j)) := by abel
    have u1 : ‖(x i - C i) - (x j - C j)‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith [hx i, hx j])
    have u2 := norm_add_le (C i - C j) ((x i - C i) - (x j - C j))
    have u3 := norm_le_add_norm_add (C i - C j) ((x i - C i) - (x j - C j))
    rw [← e1] at u2 u3
    have := (near ‖x i - x j‖ (2 * R) (by linarith) (by linarith) (by linarith) (by linarith)).1
    have e : 2 * (2 * R) / a ^ 2 = 4 * R / a ^ 2 := by ring
    linarith
  have two : ∀ i j, i ≠ j → 1 / ‖x i - C j‖ + 1 / ‖x j - C i‖
      ≤ 1 / a + 1 / ‖x i - x j‖ + 8 * (R / a ^ 2) := by
    intro i j hij
    have h1 := other i j hij
    have h2 := other j i (Ne.symm hij)
    have h3 := pair i j hij
    have e1 : 2 * R / a ^ 2 = 2 * (R / a ^ 2) := by ring
    have e2 : 4 * R / a ^ 2 = 4 * (R / a ^ 2) := by ring
    linarith
  have q0 : 0 ≤ R / a ^ 2 := by positivity
  have e24 : 24 * R / a ^ 2 = 24 * (R / a ^ 2) := by ring
  rw [e24]
  rcases hn with rfl | rfl
  · have s1 : ∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, 1 / ‖x i - C j‖
        = ∑ j, 1 / ‖x i - C j‖ - 1 / ‖x i - C i‖ := fun i =>
      Finset.sum_erase_eq_sub (Finset.mem_univ i)
    have s2 : allPairs 2 = {(0, 1)} := by decide
    have u := two 0 1 (by decide)
    simp only [s1, s2, Fin.sum_univ_two, Finset.sum_singleton]
    have e : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / (2 * a) = 1 / a := by push_cast; field_simp; ring
    rw [e]
    linarith
  · have s1 : ∀ i : Fin 3, ∑ j ∈ Finset.univ.erase i, 1 / ‖x i - C j‖
        = ∑ j, 1 / ‖x i - C j‖ - 1 / ‖x i - C i‖ := fun i =>
      Finset.sum_erase_eq_sub (Finset.mem_univ i)
    have s2 : allPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    have u1 := two 0 1 (by decide)
    have u2 := two 0 2 (by decide)
    have u3 := two 1 2 (by decide)
    have s3 : ∑ p ∈ allPairs 3, 1 / ‖x p.1 - x p.2‖
        = 1 / ‖x 0 - x 1‖ + 1 / ‖x 0 - x 2‖ + 1 / ‖x 1 - x 2‖ := by
      rw [s2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      ring
    simp only [s1, s3, Fin.sum_univ_three]
    have e : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / (2 * a) = 3 * (1 / a) := by
      push_cast; field_simp; ring
    rw [e]
    linarith

/-- The penalty is not negative. -/
theorem pen_nonneg (C : Fin n → E3) (a : ℝ) (x : Pos n) : 0 ≤ pen C a x := by
  unfold pen; split_ifs <;> norm_num

/-- `0 ≤ n(n-1)/(2a) + ∑ 1/|x_i - x_j|`. -/
theorem rep_nonneg {a : ℝ} (ha : 0 < a) (x : Pos n) (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) * (n - 1) / (2 * a) ∧ 0 ≤ ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ := by
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith),
    Finset.sum_nonneg fun p _ => by positivity⟩

/-- (6.10): every channel has `(H₁ - E) Y_α ≥ -C_n Y_α`. -/
theorem ratio_ge {c : Ch} {Cb K M a δ : ℝ} {C : Fin n → E3} (hn : n = 2 ∨ n = 3)
    (L : Local c Cb a C) (h : Big K a) (hl : Large M a) (h1c : 1 ≤ c.C1) (hC : Equi a C)
    (hδ : |δ| ≤ A0 a / 1000) {v : Fin n → Ver n} (hv : Vok v) {x : Pos n}
    (hx : ∀ i l, x i ≠ C l) (α : Fin n → Fin n) :
    -(3 * max Cb 1 + 1) ≤ ratio c C a δ v x α := by
  have a1 := hl.a_ge
  have ha0 : 0 < a := by linarith
  have hn3 : n ≤ 3 := by omega
  have nR : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have M1 : (1 : ℝ) ≤ max Cb 1 := le_max_right _ _
  have s : ∑ _i : Fin n, -max Cb 1 ≤ ∑ i, rho C (gex c C a v α i) (x i) :=
    Finset.sum_le_sum fun i _ => (electron hn3 L h hl h1c hC hv hx α i).1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have s' : (n : ℝ) * max Cb 1 ≤ 3 * max Cb 1 :=
    mul_le_mul_of_nonneg_right nR (by linarith)
  obtain ⟨r1, r2⟩ := rep_nonneg ha0 x (by omega : 1 ≤ n)
  have p := pen_nonneg C a x
  have A1 : A0 a ≤ 1 := hl.A0_le.trans ((div_le_one (by positivity)).2 (by linarith))
  have d := (abs_le.1 hδ).2
  unfold ratio
  linarith

/-- Lemma 12', some electron moves. -/
theorem gain_far {c : Ch} {Cb K M a δ : ℝ} {C : Fin n → E3} (hn : n = 2 ∨ n = 3)
    (L : Local c Cb a C) (h : Big K a) (hl : Large M a) (h1c : 200 ≤ c.C1)
    (hC : Equi a C) (hδ : |δ| ≤ A0 a / 1000) {v : Fin n → Ver n} (hv : Vok v) {x : Pos n}
    (hx : ∀ i l, x i ≠ C l) (α : Fin n → Fin n) (hg : GoodAt C a x α)
    (far : ∃ i, R0 a ≤ ‖x i - C (α i)‖) :
    let G := 1 / 4 * ∑ i ∈ Finset.univ.filter (fun i => R0 a ≤ ‖x i - C (α i)‖),
      kslope c C a v x α i
    A0 a / 2 ≤ G ∧ G ≤ 1 ∧ G ≤ ratio c C a δ v x α := by
  intro G
  have a1 := hl.a_ge
  have ha0 : 0 < a := by linarith
  have hn3 : n ≤ 3 := by omega
  have nR : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have h1c' : 1 ≤ c.C1 := by linarith
  have A0p := A0_pos ha0
  have A8 := hl.A0_le
  have qa : 0 ≤ 1 / a := by positivity
  have ea : 1 / (8 * a) = 1 / 8 * (1 / a) := by ring
  have d := abs_le.1 hδ
  obtain ⟨r1, r2⟩ := rep_nonneg ha0 x (by omega : 1 ≤ n)
  have p := pen_nonneg C a x
  have E := fun i => electron hn3 L h hl h1c' hC hv hx α i
  have e9 : 9 / a = 9 * (1 / a) := by ring
  have h9a : 0 ≤ 9 / a := by positivity
  set F := Finset.univ.filter (fun i => R0 a ≤ ‖x i - C (α i)‖) with hF
  set S := ∑ i ∈ F, kslope c C a v x α i with hS
  have eG : G = 1 / 4 * S := rfl
  obtain ⟨i0, hi0⟩ := far
  have i0F : i0 ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩
  have k0 : ∀ i, 0 ≤ kslope c C a v x α i := fun i =>
    le_trans (div_nonneg (by linarith) ha0.le) (kslope_bounds L v x α i).1
  have S1 : c.C1 / a ≤ S :=
    (kslope_bounds L v x α i0).1.trans (Finset.single_le_sum (fun i _ => k0 i) i0F)
  have S200 : 200 * (1 / a) ≤ S := by
    refine le_trans ?_ S1
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h1c ha0.le
  have S2 : S ≤ 3 * (1 / 6400) := by
    have := Finset.sum_le_card_nsmul F (fun i => kslope c C a v x α i) (1 / 6400)
      fun i _ => (kslope_bounds L v x α i).2
    rw [nsmul_eq_mul] at this
    have hc : (F.card : ℝ) ≤ 3 := le_trans (by
      exact_mod_cast le_trans (Finset.card_le_univ F) (by simp)) nR
    exact this.trans (mul_le_mul_of_nonneg_right hc (by norm_num))
  rw [eG]
  refine ⟨by linarith, by linarith, ?_⟩
  have each : ∀ i, (if i ∈ F then kslope c C a v x α i / 2 else 0) - 9 / a
      ≤ rho C (gex c C a v α i) (x i) := by
    intro i
    split_ifs with hi
    · exact (E i).2.1 (hg i) (Finset.mem_filter.1 hi).2
    · have : ‖x i - C (α i)‖ < R0 a :=
        not_le.1 fun t => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, t⟩)
      have := (E i).2.2.1 (hg i) this
      linarith
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← hS,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have s' : (n : ℝ) * (9 / a) ≤ 3 * (9 / a) := mul_le_mul_of_nonneg_right nR h9a
  unfold ratio
  linarith

/-- Two electrons at one nucleus repel, a permutation of the electrons is penalised. -/
theorem rep_pen {a R : ℝ} {C : Fin n → E3} {x : Pos n} (hR : 2 ≤ R) (hRa : 8 * R ≤ a)
    (hxx : ∀ i j, i ≠ j → x i ≠ x j) (α : Fin n → Fin n) (near : ∀ i, ‖x i - C (α i)‖ < R)
    (hid : α ≠ id) :
    1 / (2 * R) ≤ (∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖) + pen C a x := by
  have nn : ∀ q ∈ allPairs n, 0 ≤ 1 / ‖x q.1 - x q.2‖ := fun q _ =>
    one_div_nonneg.2 (norm_nonneg _)
  have p0 := pen_nonneg C a x
  by_cases inj : Function.Injective α
  · have bij : Function.Bijective α := Finite.injective_iff_bijective.1 inj
    set π := Equiv.ofBijective α bij with hπ
    have π1 : π ≠ 1 := by
      intro e
      apply hid
      funext i
      have := Equiv.congr_fun e i
      simpa [hπ] using this
    have inN : InN C a π x := by
      intro i
      have : π i = α i := rfl
      rw [this]
      exact lt_of_lt_of_le (near i) (by linarith)
    have e : pen C a x = 1 / 4 := by
      unfold pen
      rw [ite_eq_left ⟨π, π1, inN⟩]
    have : 1 / (2 * R) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have := Finset.sum_nonneg nn
    linarith
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, α i = α j ∧ i ≠ j := by
      simpa [Function.Injective] using inj
    have close : ‖x i - x j‖ ≤ 2 * R := by
      have t := norm_sub_le_norm_sub_add_norm_sub (x i) (C (α i)) (x j)
      rw [norm_sub_rev (C (α i)) (x j)] at t
      have u1 := near i
      have u2 := near j
      rw [← hij] at u2
      linarith
    have one : ∀ i j : Fin n, i < j → ‖x i - x j‖ ≤ 2 * R →
        1 / (2 * R) ≤ ∑ q ∈ allPairs n, 1 / ‖x q.1 - x q.2‖ := by
      intro i j lt close
      have pos : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hxx i j lt.ne))
      have mem : (i, j) ∈ allPairs n := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt⟩
      have s := Finset.single_le_sum (f := fun q : Fin n × Fin n => 1 / ‖x q.1 - x q.2‖) nn mem
      exact (one_div_le_one_div_of_le pos close).trans s
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact (one i j lt close).trans (le_add_of_nonneg_right p0)
    · rw [norm_sub_rev] at close
      exact (one j i gt close).trans (le_add_of_nonneg_right p0)

/-- Lemma 12', all electrons sit, not all at their own nucleus. -/
theorem gain_near {c : Ch} {Cb K M a δ : ℝ} {C : Fin n → E3} (hn : n = 2 ∨ n = 3)
    (L : Local c Cb a C) (h : Big K a) (hK : 0 ≤ K) (hl : Large M a) (h1c : 1 ≤ c.C1)
    (hC : Equi a C) (hδ : |δ| ≤ A0 a / 1000) {v : Fin n → Ver n} (hv : Vok v) {x : Pos n}
    (hx : ∀ i l, x i ≠ C l) (hxx : ∀ i j, i ≠ j → x i ≠ x j) (α : Fin n → Fin n)
    (hg : GoodAt C a x α) (near : ∀ i, ‖x i - C (α i)‖ < R0 a) (hid : α ≠ id) :
    A0 a / 2 ≤ 1 / (4 * R0 a) ∧ 1 / (4 * R0 a) ≤ 1 ∧ 1 / (4 * R0 a) ≤ ratio c C a δ v x α := by
  have a1 := hl.a_ge
  have ha0 : 0 < a := by linarith
  have hn3 : n ≤ 3 := by omega
  have nR : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have A0p := A0_pos ha0
  have A8 := hl.A0_le
  have qa : 0 ≤ 1 / a := by positivity
  have ea : 1 / (8 * a) = 1 / 8 * (1 / a) := by ring
  have d := abs_le.1 hδ
  obtain ⟨r1, r2⟩ := rep_nonneg ha0 x (by omega : 1 ≤ n)
  have E := fun i => electron hn3 L h hl h1c hC hv hx α i
  have e9 : 9 / a = 9 * (1 / a) := by ring
  have h9a : 0 ≤ 9 / a := by positivity
  obtain ⟨hR0, hRa⟩ := h.R0_bounds hK
  have R112 : 112 * R0 a ≤ a := by
    have e : R0 a = 3 * Real.log a := rfl
    have := h.log_a
    have := h.log_ge
    linarith
  have inv : 1 / (4 * R0 a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have big : 28 * (1 / a) ≤ 1 / (4 * R0 a) := by
    rw [mul_one_div, div_le_div_iff₀ ha0 (by linarith)]
    linarith
  refine ⟨by linarith, inv, ?_⟩
  have s : ∑ _i : Fin n, -(9 / a) ≤ ∑ i, rho C (gex c C a v α i) (x i) :=
    Finset.sum_le_sum fun i _ => (E i).2.2.1 (hg i) (near i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have s' : (n : ℝ) * (9 / a) ≤ 3 * (9 / a) := mul_le_mul_of_nonneg_right nR h9a
  have pp := rep_pen (C := C) (a := a) (R := R0 a) (by linarith) (by linarith) hxx α near hid
  have e2 : 1 / (2 * R0 a) = 2 * (1 / (4 * R0 a)) := by ring
  unfold ratio
  linarith

/-- Lemma 12', all electrons sit at their own nuclei. -/
theorem gain_id {c : Ch} {Cb K M a δ : ℝ} {C : Fin n → E3} (hn : n = 2 ∨ n = 3)
    (L : Local c Cb a C) (h : Big K a) (hK : 0 ≤ K) (hl : Large M a) (h1c : 1 ≤ c.C1)
    (hC : Equi a C) (hδ : |δ| ≤ A0 a / 1000) {v : Fin n → Ver n} (hv : Vok v) {x : Pos n}
    (hx : ∀ i l, x i ≠ C l) (hks : x ∉ Ks C a) (near : ∀ i, ‖x i - C i‖ < R0 a) :
    A0 a / 2 ≤ 1 ∧ A0 a / 2 ≤ ratio c C a δ v x id := by
  have a1 := hl.a_ge
  have ha0 : 0 < a := by linarith
  have hn3 : n ≤ 3 := by omega
  have nR : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have A0p := A0_pos ha0
  have A2 : A0 a / 2 ≤ 1 := by
    have : 1 / (8 * a) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have := hl.A0_le
    linarith
  refine ⟨A2, ?_⟩
  have d := abs_le.1 hδ
  have p := pen_nonneg C a x
  have E := fun i => electron hn3 L h hl h1c hC hv hx id i
  obtain ⟨hR0, hRa⟩ := h.R0_bounds hK
  have R10 : R0 a ≤ a / 10 := by
    have e : R0 a = 3 * Real.log a := rfl
    have := h.log_a
    have := h.log_ge
    linarith
  have s : ∑ i, (-(∑ j ∈ Finset.univ.erase i, 1 / ‖x i - C j‖) - (1 / a) ^ 3
      + A0 a * (7 / 10 * wR (Rs a) ‖x i - C i‖ - cR (Rs a)))
      ≤ ∑ i, rho C (gex c C a v id i) (x i) :=
    Finset.sum_le_sum fun i _ => (E i).2.2.2 rfl (near i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at s
  have w : 1 ≤ ∑ i, wR (Rs a) ‖x i - C i‖ := by
    obtain ⟨i, hi⟩ : ∃ i, 2 * Rs a < ‖x i - C i‖ := by
      simpa [Ks] using hks
    have Rs0 : 0 ≤ Rs a := by
      unfold Rs
      have := h.log_ge
      linarith
    have : wR (Rs a) ‖x i - C i‖ = 1 := by
      unfold wR
      exact min_eq_left (Real.one_le_exp (by linarith))
    rw [← this]
    exact Finset.single_le_sum (f := fun j => wR (Rs a) ‖x j - C j‖)
      (fun j _ => (wR_mem _ _).1) (Finset.mem_univ i)
  have cs := cR_Rs hl
  have cs0 := (cR_mem (Rs a)).1
  have m := multipole hn ha0 (by linarith : 0 ≤ R0 a) R10 hC (x := x) fun i => (near i).le
  have m24 : 24 * R0 a / a ^ 2 = 72 * Real.log a / a ^ 2 := by
    rw [show R0 a = 3 * Real.log a from rfl]; ring
  have mid := hl.mid
  have nc : (n : ℝ) * cR (Rs a) ≤ 3 * (1 / 300) := mul_le_mul nR cs cs0 (by norm_num)
  have A : A0 a * (69 / 100)
      ≤ A0 a * (7 / 10 * ∑ i, wR (Rs a) ‖x i - C i‖ - n * cR (Rs a)) :=
    mul_le_mul_of_nonneg_left (by linarith) A0p.le
  have cube : (n : ℝ) * (1 / a) ^ 3 ≤ 3 * (1 / a) ^ 3 :=
    mul_le_mul_of_nonneg_right nR (by positivity)
  unfold ratio
  linarith

/-- Lemma 12': `A_0/2 ≤ g_α ≤ 1` and `(H₁ - E) Y_α ≥ g_α Y_α` for a good channel. -/
theorem gain_bounds {c : Ch} {Cb K M a δ : ℝ} {C : Fin n → E3} (hn : n = 2 ∨ n = 3)
    (L : Local c Cb a C) (h : Big K a) (hK : 0 ≤ K) (hl : Large M a) (h1c : 200 ≤ c.C1)
    (hC : Equi a C) (hδ : |δ| ≤ A0 a / 1000) {v : Fin n → Ver n} (hv : Vok v) {x : Pos n}
    (hx : ∀ i l, x i ≠ C l) (hxx : ∀ i j, i ≠ j → x i ≠ x j) (hks : x ∉ Ks C a)
    (α : Fin n → Fin n) (hg : GoodAt C a x α) :
    A0 a / 2 ≤ gain c C a v x α ∧ gain c C a v x α ≤ 1 ∧
      gain c C a v x α ≤ ratio c C a δ v x α := by
  have h1 : 1 ≤ c.C1 := by linarith
  unfold gain
  by_cases far : ∃ i, R0 a ≤ ‖x i - C (α i)‖
  · rw [ite_eq_left far]
    exact gain_far hn L h hl h1c hC hδ hv hx α hg far
  · rw [ite_eq_right far]
    push Not at far
    by_cases hid : α = id
    · rw [ite_eq_right (not_not.2 hid)]
      subst hid
      have u := gain_id hn L h hK hl h1 hC hδ hv hx hks far
      exact ⟨le_rfl, u.1, u.2⟩
    · rw [ite_eq_left hid]
      exact gain_near hn L h hK hl h1 hC hδ hv hx hxx α hg far hid

end Chan
end Results.Exchange
