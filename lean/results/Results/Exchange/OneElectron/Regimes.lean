import Results.Exchange.OneElectron.Terms
import Results.Exchange.OneElectron.Near
import Results.Exchange.OneElectron.Radial

/-! Package B13, helpers: the three regimes of Lemma 11. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

variable {n : ℕ}

/-- What the proofs use about `a`. -/
structure Large (c : Ch) (a : ℝ) : Prop where
  big : Big a
  shift : ∀ r : ℝ, R0 a ≤ r → 0 ≤ tau (R0 a) r ∧
    |tau (R0 a) r + R0 a - r| ≤ (mm a + |r - a|) / 10 ∧
      tau (R0 a) r + R0 a - r ≤ r / R0 a + R0 a / 100
  hC1 : c.C1 / a ≤ 1 / 10 ^ 6
  hC3 : c.C3 / mm a ≤ 1 / 10 ^ 6

/-- All this holds for large `a`. -/
theorem eventually_large (c : Ch) : ∀ᶠ a : ℝ in atTop, Large c a := by
  have h1 : ∀ᶠ a : ℝ in atTop, c.C1 / a ≤ 1 / 10 ^ 6 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const (by norm_num)
  have h2 : ∀ᶠ a : ℝ in atTop, c.C3 / mm a ≤ 1 / 10 ^ 6 :=
    (tendsto_const_nhds.div_atTop tendsto_mm).eventually_le_const (by norm_num)
  filter_upwards [eventually_big, eventually_shift, h1, h2] with a a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- The lateral part of the exponent. -/
def Vt (C : Fin n → E3) (a : ℝ) (i : Fin n) : Ver n → E3 → ℝ
  | .lat j, z => c0 * exc (C i) (C j) a z * sig (‖z - C i‖ / R0 a - 1)
  | _, _ => 0

/-- `log O` split into its parts. -/
theorem logO_eq (c : Ch) (C : Fin n → E3) (a : ℝ) (k : ℕ) (i : Fin n) (v : Ver n) (z : E3) :
    logO c C a k i v z + ‖z - C i‖
      = ∑ j ∈ Finset.univ.erase i, fj (C i) (C j) a z
        + (kap c a k v (tau (R0 a) ‖z - C i‖) + A0 a * tau (Rs a) ‖z - C i‖) + Vt C a i v z := by
  have e : (∑ j ∈ Finset.univ.erase i,
      (-Real.log ((1 + xij (C i) (C j) a (star a (C i) z)) / (1 + 2 * a))
        + be a ‖z - C i‖ * ell a (xij (C i) (C j) a z) - cusp ‖z - C j‖))
      = ∑ j ∈ Finset.univ.erase i, fj (C i) (C j) a z := rfl
  cases v <;> simp only [logO, betaO, kap, ex, Vt] <;> rw [e] <;> ring

/-- The lower bound for the residual, from the jets of the parts. -/
theorem rho_lower (c : Ch) {C : Fin n → E3} {a : ℝ} {k : ℕ} {i : Fin n} {v : Ver n} {y : E3}
    (hy : ∀ l, y ≠ C l) (hn : n = 2 ∨ n = 3) (g : Fin n → E3) (l : Fin n → ℝ) (gK gV : E3)
    (lK lV : ℝ)
    (hf : ∀ j ∈ Finset.univ.erase i, Jet (fj (C i) (C j) a) y (g j) (l j))
    (hK : Jet (fun z => kap c a k v (tau (R0 a) ‖z - C i‖) + A0 a * tau (Rs a) ‖z - C i‖) y
      gK lK)
    (hV : Jet (Vt C a i v) y gV lV)
    (M b S : Fin n → ℝ) (P0 : ℝ) (hP : 0 ≤ P0) (hb : ∀ j ∈ Finset.univ.erase i, 0 ≤ b j)
    (hL : ∀ j ∈ Finset.univ.erase i,
      -M j + b j / 2 ≤ Lq (nv (C i) y) (g j) (l j) - 1 / ‖y - C j‖)
    (hpair : ∀ j ∈ Finset.univ.erase i, ∀ j' ∈ Finset.univ.erase i, j ≠ j' →
      ⟪g j, g j'⟫ ≤ P0 + (b j + b j') / 8)
    (hS : ∀ j ∈ Finset.univ.erase i, ⟪g j, gK⟫ ≤ S j + b j / 4) :
    Lq (nv (C i) y) gK lK - ∑ j ∈ Finset.univ.erase i, (M j + S j) - P0
      + (Lq (nv (C i) y) gV lV - ∑ j ∈ Finset.univ.erase i, ⟪g j, gV⟫ - ⟪gK, gV⟫)
      ≤ rho C (logO c C a k i v) y := by
  set J := Finset.univ.erase i with hJ
  have hcard : J.card ≤ 2 := by
    rw [hJ, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hyi := hy i
  have htot := ((jet_sum J hf).add hK).add hV
  have hG : Jet (logO c C a k i v) y
      (∑ j ∈ J, g j + gK + gV + (-1 : ℝ) • nv (C i) y)
      (∑ j ∈ J, l j + lK + lV + -1 * (2 / ‖y - C i‖)) := by
    refine (htot.add ((jet_dist hyi).const_mul (-1))).congr (Eventually.of_forall fun z => ?_)
    have := logO_eq c C a k i v z
    rw [← hJ] at this
    beta_reduce
    linarith
  set G := ∑ j ∈ J, g j + gK + gV with hGdef
  set L := ∑ j ∈ J, l j + lK + lV with hLdef
  have hrho : rho C (logO c C a k i v) y = Lq (nv (C i) y) G L - ∑ j ∈ J, 1 / ‖y - C j‖ := by
    have hsum : ∑ l, 1 / ‖y - C l‖ = 1 / ‖y - C i‖ + ∑ j ∈ J, 1 / ‖y - C j‖ :=
      (Finset.add_sum_erase Finset.univ (fun l => 1 / ‖y - C l‖) (Finset.mem_univ i)).symm
    unfold rho Lq
    rw [hG.gradient_eq, hG.lap, hsum, norm_add_sq_real, norm_smul, norm_nv hyi,
      real_inner_smul_right, real_inner_comm (nv (C i) y) G]
    norm_num
    ring
  have hsplit : Lq (nv (C i) y) G L
      = Lq (nv (C i) y) (∑ j ∈ J, g j + gK) (∑ j ∈ J, l j + lK)
        + (Lq (nv (C i) y) gV lV - ∑ j ∈ J, ⟪g j, gV⟫ - ⟪gK, gV⟫) := by
    rw [hGdef, hLdef, Lq_add, inner_add_left, sum_inner]; ring
  have has := assemble J hcard (nv (C i) y) gK g l (fun j => M j - 1 / ‖y - C j‖) b S lK P0 hP hb
    (fun j hj => by have := hL j hj; linarith) hpair hS
  have e : ∑ j ∈ J, (M j - 1 / ‖y - C j‖ + S j)
      = ∑ j ∈ J, (M j + S j) - ∑ j ∈ J, 1 / ‖y - C j‖ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at has
  rw [hrho, hsplit]; linarith

/-- The other nuclei: at most two of them. -/
theorem sum_le_two (hn : n = 2 ∨ n = 3) (i : Fin n) {f : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ∈ Finset.univ.erase i, f j ≤ B) : ∑ j ∈ Finset.univ.erase i, f j ≤ 2 * B := by
  have hcard : (Finset.univ.erase i).card ≤ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  refine (Finset.sum_le_card_nsmul _ _ B h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

/-- The radial part, with the facts about the slope. -/
theorem radial_part (c : Ch) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) {a : ℝ} (hL : Large c a)
    (hn : n = 2 ∨ n = 3) {k : ℕ} (hk : k ≤ n) (v : Ver n) {ci y : E3} (hy : y ≠ ci)
    (hr : R0 a ≤ ‖y - ci‖) :
    ∃ F l, Jet (fun z => kap c a k v (tau (R0 a) ‖z - ci‖) + A0 a * tau (Rs a) ‖z - ci‖) y
        (F • nv ci y) l ∧
      0 ≤ F ∧ F ≤ 2 * slO c a k v (tau (R0 a) ‖y - ci‖) + 2 * A0 a ∧
      (3 / 4 - 1 / 1000) * slO c a k v (tau (R0 a) ‖y - ci‖) ≤ Lq (nv ci y) (F • nv ci y) l ∧
      ke1 c a (tau (R0 a) ‖y - ci‖) + ex1 a v (tau (R0 a) ‖y - ci‖)
        ≤ slO c a k v (tau (R0 a) ‖y - ci‖) ∧
      0 ≤ ex1 a v (tau (R0 a) ‖y - ci‖) ∧ 0 ≤ slO c a k v (tau (R0 a) ‖y - ci‖) ∧
      slO c a k v (tau (R0 a) ‖y - ci‖) ≤ 1 / 6400 := by
  have hn1 : 1 ≤ n := by omega
  have hτ := (hL.shift _ hr).1
  obtain ⟨b1, b2, b3, b4, b5⟩ := kap_bounds c h1 h3 hL.big hL.hC1 hL.hC3 hn1 hk v hτ
  rw [slO_eq c hL.big hn1 k v (lt_of_lt_of_le neg_one_lt_zero hτ)]
  obtain ⟨F, l, j1, j2, j3, j4⟩ := jet_K c hL.big hn1 k v hy hr hτ b3 b4 b5
  refine ⟨F, l, j1, j2, j3, le_trans ?_ j4, b1, b2, b3, b4⟩
  have := (cR_small hL.big).1.2
  exact mul_le_mul_of_nonneg_right (by linarith) b3

/-- `A_0 ≤ 1/a`. -/
theorem A0_le {a : ℝ} (ha : 1 ≤ a) : A0 a ≤ 1 / a := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)

/-- A lower bound for `κ_l'`. -/
theorem kl1_lower {a r : ℝ} (hB : Big a) (hr : R0 a ≤ r) (hτ : 0 ≤ tau (R0 a) r)
    (hs : |tau (R0 a) r + R0 a - r| ≤ (mm a + |r - a|) / 10)
    (hu : tau (R0 a) r + R0 a - r ≤ r / R0 a + R0 a / 100) :
    500 * c0 * (1 / (2 * r) + 10 / (11 * (mm a + |r - a|))) ≤ kl1 a (tau (R0 a) r) ∧
      (r ≤ 2 * R0 a → 500 * c0 / (22 / 10 * R0 a) ≤ kl1 a (tau (R0 a) r)) := by
  have hm : 0 < mm a := lt_of_lt_of_le (by positivity) hB.m12
  have hR : (10 : ℝ) ^ 5 ≤ R0 a := hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hR
  have hr0 : 0 < r := by linarith
  have hc : (0 : ℝ) ≤ 500 * c0 := by norm_num [c0]
  have hw : r / R0 a ≤ r / 10 ^ 5 := div_le_div_of_nonneg_left hr0.le (by positivity) hR
  set τ := tau (R0 a) r with hτd
  have hw0 : 0 < τ + R0 a := by linarith
  have hk : kl1 a τ = 500 * c0 * (1 / (τ + R0 a)
      + 1 / √(mm a ^ 2 + (τ + R0 a - a) ^ 2)) := rfl
  have hS0 : 0 < √(mm a ^ 2 + (τ + R0 a - a) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [hk]
  constructor
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc
    · exact one_div_le_one_div_of_le hw0 (by linarith)
    have hden : 0 < mm a + |r - a| := by linarith [abs_nonneg (r - a)]
    have h1 : |τ + R0 a - a| ≤ 11 / 10 * |r - a| + mm a / 10 := by
      have : τ + R0 a - a = (r - a) + (τ + R0 a - r) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      linarith
    have h2 : √(mm a ^ 2 + (τ + R0 a - a) ^ 2) ≤ 11 / 10 * (mm a + |r - a|) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h3 : mm a + |τ + R0 a - a| ≤ 11 / 10 * (mm a + |r - a|) := by linarith
      have h4 := pow_le_pow_left₀ (add_nonneg hm.le (abs_nonneg _)) h3 2
      have h5 := mul_nonneg hm.le (abs_nonneg (τ + R0 a - a))
      nlinarith [sq_abs (τ + R0 a - a)]
    have e : (10 : ℝ) / (11 * (mm a + |r - a|)) = 1 / (11 / 10 * (mm a + |r - a|)) := by
      field_simp
    rw [e]
    exact one_div_le_one_div_of_le hS0 h2
  · intro h2
    have h1 : τ + R0 a ≤ 22 / 10 * R0 a := by
      have h3 : r / R0 a ≤ 2 := by rw [div_le_iff₀ hR0]; exact h2
      linarith
    have h4 : 1 / (22 / 10 * R0 a) ≤ 1 / (τ + R0 a) := one_div_le_one_div_of_le hw0 h1
    have h5 : 0 ≤ 1 / √(mm a ^ 2 + (τ + R0 a - a) ^ 2) := one_div_nonneg.2 hS0.le
    have := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg h4 h5) hc
    exact (le_of_eq (by ring)).trans this

/-- Lemma 11(d): `R_0 ≤ r ≤ 2 R_0`. -/
theorem good_near (c : Ch) (h1 : 1000 ≤ c.C1) (h3 : 0 ≤ c.C3) {a : ℝ} (hL : Large c a)
    (hn : n = 2 ∨ n = 3) {C : Fin n → E3} (hC : Equi a C) {k : ℕ} (hk : k ≤ n) {i : Fin n}
    {v : Ver n} (hv : v ≠ .lat i) {y : E3} (hy : ∀ l, y ≠ C l) (hr : R0 a ≤ ‖y - C i‖)
    (hr2 : ‖y - C i‖ ≤ 2 * R0 a) :
    1 / 2 * slO c a k v (tau (R0 a) ‖y - C i‖) ≤ rho C (logO c C a k i v) y := by
  have hB := hL.big
  have ha : (10 : ℝ) ^ 12 ≤ a := hB.a12
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR : (10 : ℝ) ^ 5 ≤ R0 a := hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hR
  have hRa := hB.r0a
  have hyi := hy i
  obtain ⟨F, lK, hK, F0, F1, FL, hke, hex, s0, s1⟩ :=
    radial_part c (le_trans (by norm_num) h1) h3 hL hn hk v hyi hr
  obtain ⟨hτ, hs, hu⟩ := hL.shift _ hr
  have hA := A0_le (a := a) (le_trans (by norm_num) ha)
  have hC1a : 1000 / a ≤ c.C1 / a := div_le_div_of_nonneg_right h1 ha0.le
  have hke1 : c.C1 / a ≤ ke1 c a (tau (R0 a) ‖y - C i‖) :=
    (ke_bounds c hB (le_trans (by norm_num) h1) h3 _).1
  set κ := slO c a k v (tau (R0 a) ‖y - C i‖) with hκ
  set τ := tau (R0 a) ‖y - C i‖ with hτd
  set J := Finset.univ.erase i with hJ
  have hjets : ∀ j : Fin n, ∃ g : E3, ∃ l : ℝ, j ∈ J →
      Jet (fj (C i) (C j) a) y g l ∧ ‖g‖ ≤ 17 / a ∧ |l| ≤ 21 / a := by
    intro j
    by_cases h : j ∈ J
    · have hji : i ≠ j := (Finset.ne_of_mem_erase h).symm
      obtain ⟨g, l, hh⟩ := jet_fj_near hB (hC i j hji) hyi (hy j) hr hr2
      exact ⟨g, l, fun _ => hh⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose g l hgl using hjets
  obtain ⟨gV, lV, hV, ngV, LV⟩ : ∃ gV : E3, ∃ lV : ℝ, Jet (Vt C a i v) y gV lV ∧
      ‖gV‖ ≤ 10 * c0 ∧ -(ex1 a v τ / 10) ≤ Lq (nv (C i) y) gV lV := by
    have zero : Jet (fun _ : E3 => (0 : ℝ)) y 0 0 ∧ ‖(0 : E3)‖ ≤ 10 * c0 ∧
        Lq (nv (C i) y) 0 0 = 0 :=
      ⟨jet_const 0 y, by norm_num [c0], by simp [Lq]⟩
    cases v with
    | plain =>
      refine ⟨0, 0, zero.1, zero.2.1, ?_⟩
      rw [zero.2.2]; linarith
    | front =>
      refine ⟨0, 0, zero.1, zero.2.1, ?_⟩
      rw [zero.2.2]; linarith
    | lat j =>
      have hji : i ≠ j := fun h => hv (by rw [h])
      obtain ⟨gV, lV, q1, q2, q3⟩ := jet_V_near hB (hC i j hji) hyi (hy j) hr hr2
      refine ⟨gV, lV, q1, q2, le_trans ?_ q3⟩
      have h4 := (kl1_lower hB hr hτ hs hu).2 hr2
      have h5 : 500 * c0 / (22 / 10 * R0 a) = 500 * (10 / 22) * (c0 / R0 a) := by
        field_simp
      have h6 : 22 * c0 / R0 a = 22 * (c0 / R0 a) := by ring
      have h7 : 0 ≤ c0 / R0 a := div_nonneg (by norm_num [c0]) hR0.le
      change -(kl1 a τ / 10) ≤ -(22 * c0 / R0 a)
      rw [← hτd] at h4
      linarith
  have hF4 : F ≤ 1 / 4 := by
    have := hB.a0
    linarith
  have hgn : ∀ j ∈ J, ‖g j‖ ≤ 17 / a := fun j hj => (hgl j hj).2.1
  have hmain := rho_lower c (k := k) (v := v) hy hn g l (F • nv (C i) y) gV lK lV
    (fun j hj => (hgl j hj).1) hK hV (fun _ => 32 / a) (fun _ => 0) (fun _ => F * (17 / a))
    (289 / a ^ 2) (by positivity) (fun _ _ => le_rfl)
    (fun j hj => by
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      obtain ⟨-, -, -, t1, -, -⟩ := geo (hC i j hji) hyi (hy j)
      have hRj : a / 2 ≤ ‖y - C j‖ := by linarith
      have h4 : 1 / ‖y - C j‖ ≤ 2 / a := by
        rw [div_le_div_iff₀ (by linarith) ha0]; linarith
      have h5 := hgn j hj
      have h6 := abs_le.1 (hgl j hj).2.2
      have h7 : -(17 / a) ≤ ⟪nv (C i) y, g j⟫ := by
        have := abs_real_inner_le_norm (nv (C i) y) (g j)
        rw [norm_nv hyi, one_mul] at this
        have := (abs_le.1 (this.trans h5)).1
        linarith
      have h8 : ‖g j‖ ^ 2 ≤ 2 * (1 / a) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
        rw [show (17 / a) ^ 2 = 289 / a / a by ring, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ ha0.le
        rw [div_le_iff₀ ha0]; linarith
      have e1 : (32 : ℝ) / a = 17 * (1 / a) + 15 * (1 / a) := by ring
      have e2 : (17 : ℝ) / a = 17 * (1 / a) := by ring
      have e3 : (21 : ℝ) / a = 21 * (1 / a) := by ring
      have e4 : (2 : ℝ) / a = 2 * (1 / a) := by ring
      have h9 : 0 ≤ 1 / a := one_div_nonneg.2 ha0.le
      unfold Lq
      linarith [h6.2])
    (fun j hj j' hj' _ => by
      have := (real_inner_le_norm (g j) (g j')).trans
        (mul_le_mul (hgn j hj) (hgn j' hj') (norm_nonneg _) (by positivity))
      refine this.trans (le_of_eq ?_)
      ring)
    (fun j hj => by
      rw [real_inner_smul_right, zero_div, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ F0
      have := real_inner_le_norm (g j) (nv (C i) y)
      rw [norm_nv hyi, mul_one] at this
      exact this.trans (hgn j hj))
  rw [← hJ] at hmain
  have q1 : ∑ j ∈ J, (32 / a + F * (17 / a)) ≤ 2 * (32 / a + F * (17 / a)) :=
    sum_le_two hn i (add_nonneg (by positivity) (mul_nonneg F0 (by positivity)))
      (fun _ _ => le_rfl)
  have q2 : ∑ j ∈ J, ⟪g j, gV⟫ ≤ 2 * (17 / a * (10 * c0)) :=
    sum_le_two hn i (by norm_num [c0]; positivity) fun j hj =>
      (real_inner_le_norm _ _).trans (mul_le_mul (hgn j hj) ngV (norm_nonneg _) (by positivity))
  have q3 : ⟪F • nv (C i) y, gV⟫ ≤ F * (10 * c0) := by
    rw [real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ F0
    have := real_inner_le_norm (nv (C i) y) gV
    rw [norm_nv hyi, one_mul] at this
    exact this.trans ngV
  have h9 : 0 ≤ 1 / a := one_div_nonneg.2 ha0.le
  have q4 : F * (17 / a) ≤ 5 * (1 / a) := by
    have := mul_le_mul_of_nonneg_right hF4 (by positivity : 0 ≤ 17 / a)
    have e : (1 : ℝ) / 4 * (17 / a) = 17 / 4 * (1 / a) := by ring
    linarith
  have q5 : 289 / a ^ 2 ≤ 1 / a := by
    rw [show 289 / a ^ 2 = 289 / a / a by ring]
    refine div_le_div_of_nonneg_right ?_ ha0.le
    rw [div_le_one ha0]; linarith
  have e1 : (32 : ℝ) / a = 32 * (1 / a) := by ring
  have e2 : 2 * (17 / a * (10 * c0)) = 340 * c0 * (1 / a) := by ring
  have e3 : (1000 : ℝ) / a = 1000 * (1 / a) := by ring
  have hc : c0 = 1 / 40000 := rfl
  rw [hc] at q2 q3 e2
  linarith

/-- The gradient and the residual of the lateral term, far from both nuclei. -/
theorem lq_lateral {n1 ν : E3} (hn : ‖n1‖ = 1) (hν : ‖ν‖ = 1) (r R : ℝ) :
    Lq n1 (c0 • (n1 + ν)) (c0 * (2 / r + 2 / R))
      = c0 * (1 - c0) * (2 - (1 - ⟪n1, ν⟫)) - c0 / r - c0 / R := by
  obtain ⟨-, -, u3, u4, -⟩ := unit_facts hn hν
  unfold Lq
  rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, u3, u4]
  ring

/-- Lemma 11(c): the electron is bad. -/
theorem bad_case (c : Ch) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) {a : ℝ} (hL : Large c a)
    (hn : n = 2 ∨ n = 3) {C : Fin n → E3} (hC : Equi a C) {k : ℕ} (hk : k ≤ n) {i : Fin n}
    {v : Ver n} (hv : v ≠ .lat i) {y : E3} (hy : ∀ l, y ≠ C l) (hr : a - 1000 ≤ ‖y - C i‖) :
    -200 ≤ rho C (logO c C a k i v) y := by
  have hB := hL.big
  have ha : (10 : ℝ) ^ 12 ≤ a := hB.a12
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR : (10 : ℝ) ^ 5 ≤ R0 a := hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hR
  have hRa := hB.r0a
  have hm : (10 : ℝ) ^ 12 ≤ mm a := hB.m12
  have hm0 : 0 < mm a := lt_of_lt_of_le (by positivity) hm
  have hyi := hy i
  have hfar : 2 * R0 a < ‖y - C i‖ := by linarith
  have hr' : R0 a ≤ ‖y - C i‖ := by linarith
  obtain ⟨F, lK, hK, F0, F1, FL, -, -, s0, s1⟩ := radial_part c h1 h3 hL hn hk v hyi hr'
  set κ := slO c a k v (tau (R0 a) ‖y - C i‖) with hκ
  set J := Finset.univ.erase i with hJ
  set r := ‖y - C i‖ with hrd
  set n1 := nv (C i) y with hn1d
  have hn1 : ‖n1‖ = 1 := norm_nv hyi
  have hs1 : 1 ≤ (r - a + 2 * mm a) / mm a := by
    rw [le_div_iff₀ hm0]; linarith
  have zc : clamp ((r - a + 2 * mm a) / mm a) = 1 := clamp_of_ge hs1
  let X : Fin n → ℝ := fun j => 1 / (1 + xij (C i) (C j) a y)
  let Y : Fin n → ℝ := fun j => 1 / (1 + xij (C i) (C j) a y + 8 * mm a)
  let lg : Fin n → ℝ := fun j => ell a (xij (C i) (C j) a y)
  let ν : Fin n → E3 := fun j => nv (C j) y
  let g1 : Fin n → E3 := fun j => gpsi (X j + 1 * (X j - Y j)) 0 (lg j) n1 (ν j)
  let g : Fin n → E3 := fun j => g1 j + (-cusp1 ‖y - C j‖) • ν j
  let l : Fin n → ℝ := fun j =>
    lpsi (X j) (Y j) 1 0 0 (lg j) (1 - ⟪n1, ν j⟫) ‖y - C j‖ r
      + -(cusp2 ‖y - C j‖ + 2 * cusp1 ‖y - C j‖ / ‖y - C j‖)
  have facts : ∀ j ∈ J, ‖ν j‖ = 1 ∧ 0 ≤ 1 - ⟪n1, ν j⟫ ∧ 1 - ⟪n1, ν j⟫ ≤ 2 ∧
      0 ≤ xij (C i) (C j) a y ∧ xij (C i) (C j) a y ≤ 2 * ‖y - C j‖ ∧ 0 < ‖y - C j‖ ∧
      0 ≤ Y j ∧ Y j ≤ 1 / 1000 ∧ Y j ≤ X j ∧ X j ≤ 1 ∧
      X j * (1 + xij (C i) (C j) a y) = 1 := by
    intro j hj
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨d0, d2, -, t1, t2, t3⟩ := geo (hC i j hji) hyi (hy j)
    have hx0 : 0 ≤ xij (C i) (C j) a y := by unfold xij; rw [← hrd] at t2 ⊢; linarith
    have hx2 : xij (C i) (C j) a y ≤ 2 * ‖y - C j‖ := by
      unfold xij; rw [← hrd] at t1 ⊢; linarith
    have hx1 : 0 < 1 + xij (C i) (C j) a y := by linarith
    refine ⟨norm_nv (hy j), d0, d2, hx0, hx2, norm_pos_iff.2 (sub_ne_zero.2 (hy j)),
      one_div_nonneg.2 (by linarith), ?_, ?_, ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · exact one_div_le_one_div_of_le hx1 (by linarith)
    · show 1 / (1 + xij (C i) (C j) a y) ≤ 1
      rw [div_le_one hx1]; linarith
    · exact one_div_mul_cancel hx1.ne'
  have hjet : ∀ j ∈ J, Jet (fj (C i) (C j) a) y (g j) (l j) := by
    intro j hj
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have := jet_fj_far (a := a) (X := X j) (Y := Y j) (b := 1) (b1 := 0) (b2 := 0) (lg := lg j)
      ha0 hm0 hR0 (hC i j hji) hyi (hy j) hfar rfl rfl (by rw [← hrd, sig_of_ge hs1])
      (by rw [← hrd]; simp [sig1, zc]) (by rw [← hrd]; simp [sig2, zc]) rfl
    refine this.of_eq ?_ ?_
    · show _ = g1 j + (-cusp1 ‖y - C j‖) • ν j
      rw [neg_smul, ← sub_eq_add_neg]
    · rfl
  have ng : ∀ j ∈ J, ‖g j‖ ≤ 6 ∧ -(25 - c0 / ‖y - C j‖)
      ≤ Lq n1 (g j) (l j) - 1 / ‖y - C j‖ := by
    intro j hj
    obtain ⟨hν, d0, d2, x0, x2, R0', y0, y1, yx, x1, xx⟩ := facts j hj
    have hX0 : 0 ≤ X j := y0.trans yx
    obtain ⟨c10, c11, c20, c21⟩ := cusp12_bounds (norm_nonneg (y - C j))
    obtain ⟨u1, -, -, -, -⟩ := unit_facts hn1 hν
    have hQ0 : 0 ≤ X j + 1 * (X j - Y j) := by linarith
    have hQ2 : X j + 1 * (X j - Y j) ≤ 2 := by linarith
    have hw : ‖ν j - n1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [hν, hn1]; norm_num
    have ng1 : ‖g1 j‖ ≤ 4 := by
      have e : g1 j = (-(X j + 1 * (X j - Y j))) • (ν j - n1) := by
        show gpsi _ 0 _ _ _ = _
        unfold gpsi
        rw [zero_mul, zero_smul, add_zero]
      rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hQ0]
      exact (mul_le_mul hQ2 hw (norm_nonneg _) zero_le_two).trans (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg c10]
      linarith
    have hpsi := Lq_psi hn1 hν (X j) (Y j) 1 0 0 (lg j) ‖y - C j‖ r
    have hsc := bad_scalar (lg j) xx x0 x2 y0 y1 yx d0 d2 R0' (by linarith : 2 ≤ r)
    have hθ : -3 ≤ Lq n1 ((-cusp1 ‖y - C j‖) • ν j)
        (-(cusp2 ‖y - C j‖ + 2 * cusp1 ‖y - C j‖ / ‖y - C j‖)) := by
      have i1 : ⟪n1, ν j⟫ ≤ 1 := by linarith
      have i2 : -1 ≤ ⟪n1, ν j⟫ := by linarith
      unfold Lq
      rw [real_inner_smul_right, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
      have h4 : -1 ≤ (-cusp1 ‖y - C j‖) * ⟪n1, ν j⟫ := by
        have h7 := mul_le_mul_of_nonneg_left i1 c10
        rw [neg_mul]; linarith
      have h5 : 0 ≤ 2 * cusp1 ‖y - C j‖ / ‖y - C j‖ :=
        div_nonneg (mul_nonneg zero_le_two c10) R0'.le
      have h6 : cusp1 ‖y - C j‖ ^ 2 ≤ 1 := pow_le_one₀ c10 c11
      rw [neg_sq]; linarith
    have hcross : ⟪g1 j, (-cusp1 ‖y - C j‖) • ν j⟫ ≤ 4 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg c10]
      exact (mul_le_mul ng1 c11 c10 (by norm_num)).trans (by norm_num)
    have e : Lq n1 (g j) (l j) = Lq n1 (g1 j) (lpsi (X j) (Y j) 1 0 0 (lg j)
          (1 - ⟪n1, ν j⟫) ‖y - C j‖ r)
        + Lq n1 ((-cusp1 ‖y - C j‖) • ν j)
          (-(cusp2 ‖y - C j‖ + 2 * cusp1 ‖y - C j‖ / ‖y - C j‖))
        - ⟪g1 j, (-cusp1 ‖y - C j‖) • ν j⟫ := Lq_add _ _ _ _ _
    change Lq n1 (g1 j) _ - 1 / ‖y - C j‖ = _ at hpsi
    linarith
  obtain ⟨gV, lV, hV, ngV, LV⟩ : ∃ gV : E3, ∃ lV : ℝ, Jet (Vt C a i v) y gV lV ∧
      ‖gV‖ ≤ 2 * c0 ∧ -c0 - ∑ j ∈ J, c0 / ‖y - C j‖ ≤ Lq n1 gV lV := by
    have hsum : 0 ≤ ∑ j ∈ J, c0 / ‖y - C j‖ :=
      Finset.sum_nonneg fun j _ => div_nonneg (by norm_num [c0]) (norm_nonneg _)
    have zero : Jet (fun _ : E3 => (0 : ℝ)) y 0 0 ∧ ‖(0 : E3)‖ ≤ 2 * c0 ∧ Lq n1 0 0 = 0 :=
      ⟨jet_const 0 y, by norm_num [c0], by simp [Lq]⟩
    have hc : c0 = 1 / 40000 := rfl
    cases v with
    | plain =>
      refine ⟨0, 0, zero.1, zero.2.1, ?_⟩
      rw [zero.2.2]; linarith
    | front =>
      refine ⟨0, 0, zero.1, zero.2.1, ?_⟩
      rw [zero.2.2]; linarith
    | lat j =>
      have hji : j ≠ i := fun h => hv (by rw [h])
      have hjJ : j ∈ J := Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩
      obtain ⟨hν, d0, d2, -, -, R0', -⟩ := facts j hjJ
      refine ⟨c0 • (n1 + ν j), c0 * (2 / r + 2 / ‖y - C j‖),
        jet_V_far hR0 hyi (hy j) hfar, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [hc]; norm_num), mul_comm 2 c0]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by rw [hc]; norm_num)
        rw [hn1, hν]; norm_num
      · rw [lq_lateral hn1 hν]
        have h4 : c0 / r ≤ c0 := div_le_self (by rw [hc]; norm_num) (by linarith)
        have h5 : 0 ≤ c0 * (1 - c0) * (2 - (1 - ⟪n1, ν j⟫)) :=
          mul_nonneg (by rw [hc]; norm_num) (by linarith)
        have h6 := Finset.single_le_sum (f := fun j => c0 / ‖y - C j‖)
          (fun j _ => div_nonneg (by rw [hc]; norm_num) (norm_nonneg _)) hjJ
        linarith
  have hF1 : F ≤ 1 := by
    have := hB.a0
    linarith
  have hmain := rho_lower c (k := k) (v := v) hy hn g l (F • n1) gV lK lV hjet hK hV
    (fun j => 25 - c0 / ‖y - C j‖) (fun _ => 0) (fun _ => 6) 36 (by norm_num) (fun _ _ => le_rfl)
    (fun j hj => by rw [zero_div, add_zero]; exact (ng j hj).2)
    (fun j hj j' hj' _ => by
      have := (real_inner_le_norm (g j) (g j')).trans
        (mul_le_mul (ng j hj).1 (ng j' hj').1 (norm_nonneg _) (by norm_num))
      linarith)
    (fun j hj => by
      rw [real_inner_smul_right, zero_div, add_zero]
      have h4 := real_inner_le_norm (g j) n1
      rw [hn1, mul_one] at h4
      have h5 := mul_le_mul_of_nonneg_left (h4.trans (ng j hj).1) F0
      linarith)
  rw [← hJ, ← hn1d] at hmain
  have q1 : ∑ j ∈ J, (25 - c0 / ‖y - C j‖ + 6) = ∑ j ∈ J, (31 : ℝ) - ∑ j ∈ J, c0 / ‖y - C j‖ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have q1' : ∑ j ∈ J, (31 : ℝ) ≤ 2 * 31 := sum_le_two hn i (by norm_num) fun _ _ => le_rfl
  have hc : c0 = 1 / 40000 := rfl
  have q2 : ∑ j ∈ J, ⟪g j, gV⟫ ≤ 2 * (6 * (2 * c0)) :=
    sum_le_two hn i (by rw [hc]; norm_num) fun j hj =>
      (real_inner_le_norm _ _).trans (mul_le_mul (ng j hj).1 ngV (norm_nonneg _) (by norm_num))
  have q3 : ⟪F • n1, gV⟫ ≤ 1 * (2 * c0) := by
    rw [real_inner_smul_left]
    have := real_inner_le_norm n1 gV
    rw [hn1, one_mul] at this
    exact (mul_le_mul_of_nonneg_left (this.trans ngV) F0).trans
      (mul_le_mul_of_nonneg_right hF1 (by rw [hc]; norm_num))
  have q4 : 0 ≤ Lq n1 (F • n1) lK := le_trans (mul_nonneg (by norm_num) s0) FL
  rw [hc] at q2 q3 LV q1 hmain
  linarith

end Results.Exchange.OneE
