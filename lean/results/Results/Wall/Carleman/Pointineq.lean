import Results.Wall.Carleman.Kinetic

/-! The pointwise inequalities on the support (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ} (G : Good ρ r₀ δ) (τ : ℝ) (W : Lab r n → H2Fun (n + 2))

/-- The error terms are absorbed by `𝗇`-weighted derivatives and by `q|w|²`. -/
theorem err_le {q s n6 N2 mw C κ e δ : ℝ} (hq : 0 < q) (hqd : q ≤ δ) (hd : δ ≤ 1)
    (hN : 0 ≤ N2) (hm : 0 ≤ mw) (hC : 0 ≤ C) (he : 0 < e)
    (h1 : (C + 4) * δ ≤ κ) (h2 : C * e + C * δ ≤ κ) :
    (C + 4) * q * s ^ 2 * N2 + C * (q + q * s * n6 + q ^ 2 * s ^ 2 * n6 ^ 2) * mw
        + 8 * C * q ^ 3 * mw
      ≤ κ * (s ^ 2 * N2 + s ^ 2 * n6 ^ 2 * mw) + C * (1 / (4 * e) + 9) * q * mw := by
  have hq1 : q ≤ 1 := hqd.trans hd
  have a1 : (C + 4) * q * s ^ 2 * N2 ≤ κ * (s ^ 2 * N2) := by
    have : (C + 4) * q ≤ κ := le_trans (by gcongr) h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg _) hN)
  have am : q * s * n6 ≤ e * (s ^ 2 * n6 ^ 2) + q ^ 2 / (4 * e) := by
    have h := sq_nonneg (2 * e * (s * n6) - q)
    have e1 : e * (s ^ 2 * n6 ^ 2) + q ^ 2 / (4 * e)
        = (4 * e ^ 2 * (s * n6) ^ 2 + q ^ 2) / (4 * e) := by field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    nlinarith
  have hq2 : q ^ 2 ≤ q := by nlinarith
  have a2 : q ^ 2 / (4 * e) ≤ q * (1 / (4 * e)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hq2 (by positivity)
  have a3 : q ^ 2 * s ^ 2 * n6 ^ 2 ≤ δ * (s ^ 2 * n6 ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq2.trans hqd) (by positivity)
  have a4 : q ^ 3 ≤ q := by nlinarith
  have hsn : 0 ≤ s ^ 2 * n6 ^ 2 * mw := mul_nonneg (by positivity) hm
  have b1 : C * (q + q * s * n6 + q ^ 2 * s ^ 2 * n6 ^ 2) * mw
      ≤ C * (q + (e * (s ^ 2 * n6 ^ 2) + q * (1 / (4 * e))) + δ * (s ^ 2 * n6 ^ 2)) * mw := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) hm
    exact add_le_add (add_le_add le_rfl (am.trans (add_le_add le_rfl a2))) a3
  have b2 : 8 * C * q ^ 3 * mw ≤ 8 * C * q * mw :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a4 (by positivity)) hm
  have b3 := mul_le_mul_of_nonneg_right h2 hsn
  have e2 : C * (q + (e * (s ^ 2 * n6 ^ 2) + q * (1 / (4 * e))) + δ * (s ^ 2 * n6 ^ 2)) * mw
        + 8 * C * q * mw
      = (C * e + C * δ) * (s ^ 2 * n6 ^ 2 * mw) + C * (1 / (4 * e) + 9) * q * mw := by ring
  have e3 : κ * (s ^ 2 * N2 + s ^ 2 * n6 ^ 2 * mw)
      = κ * (s ^ 2 * N2) + κ * (s ^ 2 * n6 ^ 2 * mw) := by ring
  rw [e3]
  linarith

include G in
/-- `v = h|x|w` in the directions of `c` and of the spectators. -/
theorem vE_d {z : Pos (n + 2)} (h : InU ρ r₀ δ z) (l : Lab r n) (j : Fin (n + 1)) (a : Fin 3) :
    (vE G τ W l).d j.succ a z = (‖z 0‖ : ℂ) * ((√(1 - qq ρ z) : ℝ) * (wE G τ W l).d j.succ a z
      + (pd (Fh ρ r₀ δ) j.succ a z : ℂ) * (wE G τ W l).u z) := by
  have h0 : pd (Fr ρ r₀) j.succ a z = 0 := by
    have hf : Differentiable ℝ (rr r₀) := (rr_smooth G).differentiable (by simp)
    exact pd_radial (g := fun x => √(fl (r₀ ^ 2 / 4) (‖x‖ ^ 2))) G hf (fun _ _ => rfl) j a z
  unfold vE famMul
  rw [prodH_d, prodH_d, prodH_u, h0, Fh_eq G h, Fr_eq G h]
  push_cast
  ring

variable {G τ W}

/-- The estimate of `|∇_z v|²` and of `r²|∇_near w|²` at a point of the support. -/
theorem kin_point {C : ℝ} {z : Pos (n + 2)} (hz : z ∈ Sset ρ r₀ δ n)
    (hgrad : ‖z 0‖ ^ 2 * gradZ (fun z => Real.sqrt (1 - qq ρ z)) z ≤ C * qq ρ z ^ 4)
    {R : ℝ} (hR : 6 * ρ ≤ R) (l : Lab r n) :
    kd (vE G τ W l).toH1Fun z
        ≤ (1 - qq ρ z) * ‖z 0‖ ^ 2
            * (∑ j : Fin (n + 1), wt j.succ * ∑ a, ‖(wE G τ W l).d j.succ a z‖ ^ 2)
          + qq ρ z * ‖z 0‖ ^ 2 * nearSq ρ z (fun j a => (wE G τ W l).d j a z)
          + 2 * C * qq ρ z ^ 3 * ‖(wE G τ W l).u z‖ ^ 2
      ∧ ‖z 0‖ ^ 2 * nearSq ρ z (fun j a => (wE G τ W l).d j a z)
          + ‖z 0‖ ^ 2 * nn (6 * ρ) z ^ 2 * ‖(wE G τ W l).u z‖ ^ 2
        ≤ 3 * nD R (vE G τ W l).toH1Fun z + 12 * C * qq ρ z ^ 3 * ‖(wE G τ W l).u z‖ ^ 2 := by
  have hU := InU.of_mem (S_sub_U G hz)
  have hr := hU.r G
  have hq0 := hU.q0 G
  have hq38 : qq ρ z ≤ 1 / 4 := by
    have := hU.qlt G
    have := G.δ1
    linarith
  have hq1 : 0 ≤ 1 - qq ρ z := by linarith
  set s := ‖z 0‖ with hs
  set q := qq ρ z with hq
  set w := wE G τ W l with hw
  set h := √(1 - q) with hh
  have hh2 : h ^ 2 = 1 - q := Real.sq_sqrt hq1
  set η : Fin (n + 1) → Fin 3 → ℝ := fun j a => pd (Fh ρ r₀ δ) j.succ a z with hη
  have hgz : gradZ (Fh ρ r₀ δ) z = gradZ (fun z => Real.sqrt (1 - qq ρ z)) z := by
    refine gradZ_congr ?_
    filter_upwards [U_nhds G hU] with y hy
    exact Fh_eq G (InU.of_mem hy)
  have hgs : ∑ j : Fin (n + 1), wt j.succ * ∑ a, η j a ^ 2 = gradZ (Fh ρ r₀ δ) z := rfl
  have hg : s ^ 2 * gradZ (Fh ρ r₀ δ) z ≤ C * q ^ 4 := by rw [hgz]; exact hgrad
  have hC : 0 ≤ C * q ^ 4 := le_trans (mul_nonneg (sq_nonneg _) (gradZ_nonneg _ _)) hg
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left hC (by positivity)
  have hv : ∀ j a, ‖(vE G τ W l).d j.succ a z‖ ^ 2
      = s ^ 2 * ‖(h : ℂ) * w.d j.succ a z + (η j a : ℂ) * w.u z‖ ^ 2 := by
    intro j a
    rw [vE_d G τ W hU, norm_mul, Complex.norm_real, mul_pow, Real.norm_of_nonneg (norm_nonneg _)]
  have hfar : ∀ j : Fin (n + 1), near (6 * ρ) z j = 0 → ∀ a, η j a = 0 := fun j hj a =>
    pd_Fh_far G hj a
  have hnear : ∀ j : Fin (n + 1), near (6 * ρ) z j = 0 ∨ near (6 * ρ) z j = 1 := by
    intro j
    refine Fin.cases (Or.inr rfl) (fun b => ?_) j
    change (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (spec z b) = 0
      ∨ (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (spec z b) = 1
    by_cases hb : spec z b ∈ Metric.ball (0 : E3) (6 * ρ)
    · exact Or.inr (Set.indicator_of_mem hb _)
    · exact Or.inl (Set.indicator_of_notMem hb _)
  have hNS : nearSq ρ z (fun j a => w.d j a z)
      = ∑ j : Fin (n + 1), near (6 * ρ) z j * ∑ a, ‖w.d j.succ a z‖ ^ 2 := nearSq_eq z _
  constructor
  · have key : ∀ j : Fin (n + 1), wt j.succ * ∑ a, ‖(vE G τ W l).d j.succ a z‖ ^ 2
        ≤ (1 - q) * s ^ 2 * (wt j.succ * ∑ a, ‖w.d j.succ a z‖ ^ 2)
          + q * s ^ 2 * (near (6 * ρ) z j * ∑ a, ‖w.d j.succ a z‖ ^ 2)
          + (1 + 1 / q) * s ^ 2 * (wt j.succ * ∑ a, η j a ^ 2) * ‖w.u z‖ ^ 2 := by
      intro j
      have pt : ∀ a, wt j.succ * ‖(h : ℂ) * w.d j.succ a z + (η j a : ℂ) * w.u z‖ ^ 2
          ≤ wt j.succ * ((1 - q) * ‖w.d j.succ a z‖ ^ 2)
            + q * (near (6 * ρ) z j * ‖w.d j.succ a z‖ ^ 2)
            + wt j.succ * ((1 + 1 / q) * η j a ^ 2 * ‖w.u z‖ ^ 2) := by
        intro a
        have w0 := (wt_pos j.succ).le
        rcases hnear j with h0 | h1
        · have he := hfar j h0 a
          rw [he, h0, Complex.ofReal_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
            mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), hh2]
          simp
        · have t := le_h h (η j a) q (w.d j.succ a z) (w.u z) hq0 (by rw [hh2]; linarith)
          rw [hh2] at t
          have t2 := mul_le_mul_of_nonneg_left t w0
          have t3 : wt j.succ * (q * ‖w.d j.succ a z‖ ^ 2) ≤ q * ‖w.d j.succ a z‖ ^ 2 :=
            mul_le_of_le_one_left (mul_nonneg hq0.le (sq_nonneg _)) (wt_le j).1
          rw [h1, one_mul]
          rw [mul_add, mul_add] at t2
          linarith
      have sm := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (pt a) (sq_nonneg s)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_add] at sm
      simp only [hv, ← Finset.mul_sum]
      linear_combination sm
    have sm := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at sm
    rw [hgs] at sm
    rw [hNS]
    refine sm.trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
    have e : (1 + 1 / q) * (C * q ^ 4) = C * q ^ 3 * (q + 1) := by field_simp
    rw [e]
    have : 0 ≤ C * q ^ 3 := mul_nonneg hC0 (by positivity)
    nlinarith
  · have pt : ∀ (j : Fin (n + 1)) a,
        s ^ 2 * (near (6 * ρ) z j * ‖w.d j.succ a z‖ ^ 2)
          ≤ 3 * (near R z j * ‖(vE G τ W l).d j.succ a z‖ ^ 2)
            + 3 * (s ^ 2 * η j a ^ 2 * ‖w.u z‖ ^ 2) := by
      intro j a
      have nR := near_nonneg R z j
      have mono := near_mono hR z j
      have rhs : 0 ≤ 3 * (near R z j * ‖(vE G τ W l).d j.succ a z‖ ^ 2)
          + 3 * (s ^ 2 * η j a ^ 2 * ‖w.u z‖ ^ 2) := by positivity
      rcases hnear j with h0 | h1
      · rw [h0, zero_mul, mul_zero]
        exact rhs
      · have t := ge_h h (η j a) (w.d j.succ a z) (w.u z) (by rw [hh2]; linarith)
        have t2 := mul_le_mul_of_nonneg_left t (sq_nonneg s)
        have hnR : near R z j = 1 := le_antisymm (near_le_one _ _ _) (h1 ▸ mono)
        rw [h1, one_mul, hnR, one_mul, hv]
        linear_combination t2
    have eta : ∑ j : Fin (n + 1), ∑ a, η j a ^ 2 ≤ 4 * gradZ (Fh ρ r₀ δ) z := by
      rw [← hgs, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
      have := (wt_le j).2
      linarith
    have sm := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => pt j a
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at sm
    rw [← hNS] at sm
    have e1 : s ^ 2 * (∑ j : Fin (n + 1), ∑ a, η j a ^ 2) * ‖w.u z‖ ^ 2
        ≤ 4 * C * q ^ 3 * ‖w.u z‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left eta (sq_nonneg s)
      have h2 : C * q ^ 4 ≤ C * q ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le (by linarith) (by norm_num)) hC0
      linarith
    have e2 : s ^ 2 * nn (6 * ρ) z ^ 2 * ‖w.u z‖ ^ 2
        ≤ 3 * (nn R z ^ 2 * ‖(vE G τ W l).u z‖ ^ 2) := by
      have hv2 := v_norm τ (W := W) G hz l
      rw [hv2, ← hq, ← hs, ← hw]
      have hn : nn (6 * ρ) z ^ 2 ≤ nn R z ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans (one_le_nn _ _)) (nn_mono hR z) 2
      have h1 : nn (6 * ρ) z ^ 2 ≤ 3 * (1 - q) * nn R z ^ 2 :=
        hn.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (sq_nonneg s) (sq_nonneg ‖w.u z‖))
      linear_combination h2
    have e3 : nD R (vE G τ W l).toH1Fun z
        = (∑ j : Fin (n + 1), near R z j * ∑ a, ‖(vE G τ W l).d j.succ a z‖ ^ 2)
          + nn R z ^ 2 * ‖(vE G τ W l).u z‖ ^ 2 := rfl
    rw [e3]
    linear_combination sm + 3 * e1 + e2

end Results.Wall.Carl
