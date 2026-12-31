import Results.Wall.Weights.One

/-! The function `ℓ`: its block structure and the bounds, uniform in the number of spectators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {n : ℕ} {ρ : ℝ}

/-- The cut-off of the block `i`: `χ₀` for `c`, `χ` for a spectator. -/
def cutf (ρ : ℝ) {n : ℕ} (i : Fin (n + 1)) : E3 → ℝ :=
  Fin.cases (motive := fun _ => E3 → ℝ) (chi0 ρ) (fun _ => chi ρ) i

/-- The weight of the block `i`. -/
def om {n : ℕ} (i : Fin (n + 1)) : ℝ := wt i.succ

/-- A sum of one-body functions of the blocks `c, y_1, …, y_n`. -/
def S {n : ℕ} (g : Fin (n + 1) → E3 → ℝ) (z : Pos (n + 2)) : ℝ := ∑ i, g i (z i.succ)

/-- `1` for `c` and for spectators in `B(0,6ρ)`, else `0`. -/
def ind (ρ : ℝ) {n : ℕ} (i : Fin (n + 1)) (z : Pos (n + 2)) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) 1
    (fun a => (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (spec z a)) i

/-- The weights are positive. -/
theorem om_pos (i : Fin (n + 1)) : 0 < om i := by
  unfold om wt
  rw [Fin.cases_succ]
  refine Fin.cases ?_ (fun _ => ?_) i <;> norm_num

/-- The weights are at most one. -/
theorem om_le (i : Fin (n + 1)) : om i ≤ 1 := by
  unfold om wt
  rw [Fin.cases_succ]
  refine Fin.cases ?_ (fun _ => ?_) i <;> norm_num

/-- `ℓ` in block form. -/
theorem ell_eq (z : Pos (n + 2)) : ell ρ z = 1 - S (cutf ρ) z := by
  unfold ell S cutf
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.succ_zero_eq_one, spec]
  ring

/-- `𝗇` in block form. -/
theorem nn_eq (z : Pos (n + 2)) : nn (6 * ρ) z = ∑ i, ind ρ i z := by
  unfold nn cnt ind
  rw [Fin.sum_univ_succ]
  simp

/-- The indicator of a block is `0` or `1`. -/
theorem ind_nonneg (i : Fin (n + 1)) (z : Pos (n + 2)) : 0 ≤ ind ρ i z := by
  unfold ind
  refine Fin.cases ?_ (fun a => ?_) i
  · simp
  · simp only [Fin.cases_succ]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- `𝗇 ≥ 1`. -/
theorem one_le_nn (z : Pos (n + 2)) : 1 ≤ nn (6 * ρ) z := by
  rw [nn_eq, Fin.sum_univ_succ]
  refine le_add_of_le_of_nonneg (le_of_eq ?_)
    (Finset.sum_nonneg fun i _ => ind_nonneg _ _)
  simp [ind]

/-- Each cut-off is a cut-off. -/
theorem cutf_cut (hρ : 0 < ρ) (i : Fin (n + 1)) : Cut (6 * ρ) (cutf ρ i) := by
  unfold cutf
  refine Fin.cases ?_ (fun _ => ?_) i
  · simpa using chi0_cut hρ
  · simpa using chi_cut hρ

/-- Bounds of the derivatives of the block `i`, with the indicator of the block. -/
theorem block_bounds (hρ : 0 < ρ) : ∃ B, 0 ≤ B ∧ ∀ (n : ℕ) (i : Fin (n + 1)) (z : Pos (n + 2)),
    (∀ a, |dd a (cutf ρ i) (z i.succ)| ≤ B * ind ρ i z)
      ∧ (∀ a b, |dd a (dd b (cutf ρ i)) (z i.succ)| ≤ B * ind ρ i z)
      ∧ |lapF (cutf ρ i) (z i.succ)| ≤ B * ind ρ i z
      ∧ (∀ a, |dd a (lapF (cutf ρ i)) (z i.succ)| ≤ B * ind ρ i z)
      ∧ |lapF (lapF (cutf ρ i)) (z i.succ)| ≤ B * ind ρ i z
      ∧ (∀ a, |dd a (sqF (cutf ρ i)) (z i.succ)| ≤ B * ind ρ i z)
      ∧ |lapF (sqF (cutf ρ i)) (z i.succ)| ≤ B * ind ρ i z := by
  have h6 : (0 : ℝ) < 6 * ρ := by positivity
  obtain ⟨B0, n0, b0⟩ := (chi0_cut hρ).bounds h6
  obtain ⟨B1, n1, b1⟩ := (chi_cut hρ).bounds h6
  refine ⟨B0 + B1, by positivity, fun n i z => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · have e : cutf ρ (0 : Fin (n + 1)) = chi0 ρ := rfl
    have e' : ind ρ (0 : Fin (n + 1)) z = 1 := rfl
    rw [e, e', mul_one]
    have hb : B0 ≤ B0 + B1 := by linarith
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := b0 (z (Fin.succ (0 : Fin (n + 1))))
    exact ⟨fun a => (p1 a).trans hb, fun a b => (p2 a b).trans hb, p3.trans hb,
      fun a => (p4 a).trans hb, p5.trans hb, fun a => (p6 a).trans hb, p7.trans hb⟩
  · have e : cutf ρ j.succ = chi ρ := rfl
    have e' : ind ρ j.succ z
        = (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (z j.succ.succ) := rfl
    rw [e, e']
    by_cases h : z j.succ.succ ∈ Metric.ball (0 : E3) (6 * ρ)
    · rw [Set.indicator_of_mem h, mul_one]
      have hb : B1 ≤ B0 + B1 := by linarith
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := b1 (z j.succ.succ)
      exact ⟨fun a => (p1 a).trans hb, fun a b => (p2 a b).trans hb, p3.trans hb,
        fun a => (p4 a).trans hb, p5.trans hb, fun a => (p6 a).trans hb, p7.trans hb⟩
    · have hy : 6 * ρ ≤ ‖z j.succ.succ‖ := by simpa using h
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := (chi_cut hρ).zeros h6 hy
      simp [Set.indicator_of_notMem h, p1, p2, p3, p4, p5, p6, p7]

/-! ### The global sums -/

/-- `Δ_ω ℓ`. -/
def lam (ρ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ := S fun i y => -(om i * lapF (cutf ρ i) y)

/-- `|∇ℓ|²_ω`. -/
def ll (ρ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ := S fun i y => om i * sqF (cutf ρ i) y

/-- A sum of nonnegative multiples of the indicators is at most a multiple of `𝗇`. -/
theorem abs_sum_le_nn {B : ℝ} {f : Fin (n + 1) → ℝ} {z : Pos (n + 2)}
    (h : ∀ i, |f i| ≤ B * ind ρ i z) : |∑ i, f i| ≤ B * nn (6 * ρ) z := by
  rw [nn_eq, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

/-- Multiplication by at most two weights does not increase the absolute value. -/
theorem abs_om_mul {a x b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (h : |x| ≤ b) : |a * x| ≤ b := by
  rw [abs_mul, abs_of_nonneg ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans h

/-- The bounds of the global sums, uniform in the number of spectators. -/
theorem sum_bounds (hρ : 0 < ρ) : ∃ B, 0 ≤ B ∧ ∀ (n : ℕ) (z : Pos (n + 2)), 0 < ell ρ z →
    (∑ i : Fin (n + 1), sqF (cutf ρ i) (z i.succ)) ≤ B
    ∧ 0 ≤ ll ρ z ∧ ll ρ z ≤ B
    ∧ |lam ρ z| ≤ B * nn (6 * ρ) z
    ∧ |∑ i : Fin (n + 1), om i * -(om i * lapF (lapF (cutf ρ i)) (z i.succ))| ≤ B * nn (6 * ρ) z
    ∧ |∑ i : Fin (n + 1), om i * (om i * lapF (sqF (cutf ρ i)) (z i.succ))| ≤ B * nn (6 * ρ) z
    ∧ |∑ i : Fin (n + 1), om i * ∑ a, -(om i * dd a (lapF (cutf ρ i)) (z i.succ))
        * -(dd a (cutf ρ i) (z i.succ))| ≤ B * nn (6 * ρ) z
    ∧ |∑ i : Fin (n + 1), om i * ∑ a, om i * dd a (sqF (cutf ρ i)) (z i.succ)
        * -(dd a (cutf ρ i) (z i.succ))| ≤ B := by
  obtain ⟨B, hB, b⟩ := block_bounds hρ
  set CS : ℝ := 6 * (B + 1) with hCS
  have hCS0 : 0 ≤ CS := by positivity
  refine ⟨B + CS + 3 * B * B + 6 * B * CS, by positivity, fun n z hl => ?_⟩
  have p1 : 0 ≤ 3 * B * B := by positivity
  have p2 : 0 ≤ 6 * B * CS := by positivity
  have hN : 1 ≤ nn (6 * ρ) z := one_le_nn z
  have hN0 : 0 ≤ nn (6 * ρ) z := zero_le_one.trans hN
  have hind : ∀ i : Fin (n + 1), ind ρ i z ≤ 1 := by
    intro i
    unfold ind
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    · simp only [Fin.cases_succ]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have hsq : ∀ i : Fin (n + 1), sqF (cutf ρ i) (z i.succ) ≤ CS * cutf ρ i (z i.succ) := by
    intro i
    have h := cutf_cut hρ i
    have e : ∀ a, dd a (cutf ρ i) (z i.succ) ^ 2 ≤ 2 * (B + 1) * cutf ρ i (z i.succ) := by
      intro a
      refine glaeser h.smooth h.nonneg (by positivity) a (fun y => ?_) _
      have := ((b n i (Function.update z i.succ y)).2.1 a a)
      rw [Function.update_self] at this
      refine (le_abs_self _).trans (this.trans ?_)
      have := mul_le_mul_of_nonneg_left (a := B)
        (show ind ρ i (Function.update z i.succ y) ≤ 1 by
          unfold ind
          refine Fin.cases ?_ (fun a => ?_) i
          · simp
          · simp only [Fin.cases_succ]
            exact Set.indicator_le_self' (fun _ _ => zero_le_one) _) hB
      linarith
    unfold sqF
    rw [Fin.sum_univ_three]
    have := e 0; have := e 1; have := e 2
    rw [hCS]; linarith
  have hsum : (∑ i : Fin (n + 1), sqF (cutf ρ i) (z i.succ)) ≤ CS := by
    refine (Finset.sum_le_sum fun i _ => hsq i).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right hCS0 ?_
    have h1 := ell_eq (ρ := ρ) z
    unfold S at h1
    linarith
  have sq0 : ∀ i : Fin (n + 1), 0 ≤ sqF (cutf ρ i) (z i.succ) := fun i =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have le1 : ∀ x : ℝ, |x| ≤ B * nn (6 * ρ) z →
      |x| ≤ (B + CS + 3 * B * B + 6 * B * CS) * nn (6 * ρ) z := fun x h =>
    h.trans (mul_le_mul_of_nonneg_right (by linarith) hN0)
  refine ⟨hsum.trans (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ll S
    exact Finset.sum_nonneg fun i _ => mul_nonneg (om_pos i).le (sq0 i)
  · unfold ll S
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hsum.trans (by linarith))
    exact mul_le_of_le_one_left (sq0 i) (om_le i)
  · refine le1 _ (abs_sum_le_nn fun i => ?_)
    rw [abs_neg]
    exact abs_om_mul (om_pos i).le (om_le i) (b n i z).2.2.1
  · refine le1 _ (abs_sum_le_nn fun i => ?_)
    refine abs_om_mul (om_pos i).le (om_le i) ?_
    rw [abs_neg]
    exact abs_om_mul (om_pos i).le (om_le i) (b n i z).2.2.2.2.1
  · refine le1 _ (abs_sum_le_nn fun i => ?_)
    exact abs_om_mul (om_pos i).le (om_le i)
      (abs_om_mul (om_pos i).le (om_le i) (b n i z).2.2.2.2.2.2)
  · have : |∑ i : Fin (n + 1), om i * ∑ a, -(om i * dd a (lapF (cutf ρ i)) (z i.succ))
        * -(dd a (cutf ρ i) (z i.succ))| ≤ 3 * B * B * nn (6 * ρ) z := by
      refine abs_sum_le_nn fun i => abs_om_mul (om_pos i).le (om_le i) ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have t : ∀ a, |-(om i * dd a (lapF (cutf ρ i)) (z i.succ)) * -(dd a (cutf ρ i) (z i.succ))|
          ≤ B * B * ind ρ i z := by
        intro a
        rw [abs_mul, abs_neg, abs_neg]
        have x1 := abs_om_mul (om_pos i).le (om_le i) ((b n i z).2.2.2.1 a)
        have x2 : |dd a (cutf ρ i) (z i.succ)| ≤ B :=
          ((b n i z).1 a).trans (mul_le_of_le_one_right hB (hind i))
        refine (mul_le_mul x1 x2 (abs_nonneg _) (mul_nonneg hB (ind_nonneg _ _))).trans_eq ?_
        ring
      rw [Fin.sum_univ_three]
      have := t 0; have := t 1; have := t 2
      linarith
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hN0)
  · have key : ∀ i : Fin (n + 1), |om i * ∑ a, om i * dd a (sqF (cutf ρ i)) (z i.succ)
        * -(dd a (cutf ρ i) (z i.succ))| ≤ 6 * B * sqF (cutf ρ i) (z i.succ) := by
      intro i
      refine abs_om_mul (om_pos i).le (om_le i) ?_
      set p : Fin 3 → ℝ := fun a => dd a (cutf ρ i) (z i.succ) with hp
      have hs : ∀ a, |dd a (sqF (cutf ρ i)) (z i.succ)| ≤ 2 * B * (|p 0| + |p 1| + |p 2|) := by
        intro a
        have d : dd a (sqF (cutf ρ i)) (z i.succ)
            = ∑ c, 2 * p c * dd a (dd c (cutf ρ i)) (z i.succ) := by
          have h := cutf_cut hρ i
          have hd := fun c : Fin 3 =>
            (((dd_smooth h.smooth c).differentiable (by simp) (z i.succ)).hasFDerivAt).pow 2
          have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ => hd c
          have e : sqF (cutf ρ i) = fun y => ∑ c, dd c (cutf ρ i) y ^ 2 := rfl
          conv_lhs => rw [dd, e, hs.fderiv]
          rw [sum_apply]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp [dd, hp]
        rw [d]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have t : ∀ c, |2 * p c * dd a (dd c (cutf ρ i)) (z i.succ)| ≤ 2 * B * |p c| := by
          intro c
          rw [abs_mul, abs_mul, abs_two]
          have x : |dd a (dd c (cutf ρ i)) (z i.succ)| ≤ B :=
            ((b n i z).2.1 a c).trans (mul_le_of_le_one_right hB (hind i))
          refine (mul_le_mul_of_nonneg_left x (by positivity)).trans_eq ?_
          ring
        rw [Fin.sum_univ_three]
        have := t 0; have := t 1; have := t 2
        linarith
      set P := |p 0| + |p 1| + |p 2| with hP
      have hP0 : 0 ≤ P := by positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have t : ∀ a, |om i * dd a (sqF (cutf ρ i)) (z i.succ) * -(dd a (cutf ρ i) (z i.succ))|
          ≤ 2 * B * P * |p a| := by
        intro a
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right (abs_om_mul (om_pos i).le (om_le i) (hs a)) (abs_nonneg _)
      have q : P * P ≤ 3 * sqF (cutf ρ i) (z i.succ) := by
        have e : sqF (cutf ρ i) (z i.succ) = |p 0| ^ 2 + |p 1| ^ 2 + |p 2| ^ 2 := by
          unfold sqF
          rw [Fin.sum_univ_three, sq_abs, sq_abs, sq_abs]
        rw [e, hP]
        nlinarith [sq_nonneg (|p 0| - |p 1|), sq_nonneg (|p 0| - |p 2|),
          sq_nonneg (|p 1| - |p 2|)]
      rw [Fin.sum_univ_three]
      have := t 0; have := t 1; have := t 2
      have := mul_le_mul_of_nonneg_left q (show (0 : ℝ) ≤ 2 * B by positivity)
      have e : 2 * B * P * |p 0| + 2 * B * P * |p 1| + 2 * B * P * |p 2| = 2 * B * (P * P) := by
        rw [hP]; ring
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => key i).trans ?_)
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 6 * B by positivity)
    linarith

/-! ### `ℓ` is smooth, symmetric and local -/

/-- A compactly supported smooth function of a linear map has bounded derivatives. -/
theorem clm_bound {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {m : ℕ}
    (L : Pos m →L[ℝ] E3) (k : ℕ) : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (fun z => g (L z)) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hg.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
    ).bounded_above_of_compact_support (hc.iteratedFDeriv k)
  refine ⟨C * ‖L‖ ^ k, fun z => ?_⟩
  have e : (fun z => g (L z)) = g ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hg z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

/-- `ℓ` is bounded with its derivatives. -/
theorem ell_sb (hρ : 0 < ρ) : SmoothBdd (ell ρ : Pos (n + 2) → ℝ) := by
  have h6 : (0 : ℝ) < 6 * ρ := by positivity
  set h : Fin (n + 1) → E3 → ℝ :=
    fun i => Fin.cases (motive := fun _ => E3 → ℝ) (fun c => chi0 ρ c - 1) (fun _ => chi
        ρ) i with hh
  have hloc : ∀ i, Loc (6 * ρ) (h i) := by
    intro i
    simp only [hh]
    refine Fin.cases ?_ (fun _ => ?_) i
    · refine ⟨(chi0_smooth ρ).sub contDiff_const, fun y hy => ?_⟩
      simp [chi0_one hρ (le_trans (by linarith) hy)]
    · exact ⟨chi_smooth ρ, fun y hy => chi_zero hρ hy⟩
  have hc : ∀ i, HasCompactSupport (h i) := by
    intro i
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (6 * ρ))
      fun y hy => ?_
    by_contra hn
    refine hy ((hloc i).2 y ?_)
    have : 6 * ρ < ‖y‖ := by simpa using hn
    exact this.le
  have e : (ell ρ : Pos (n + 2) → ℝ) = fun z => -∑ i, h i (z i.succ) := by
    funext z
    rw [ell_eq]
    unfold S
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [hh, cutf, Fin.cases_zero, Fin.cases_succ]
    ring
  have sm : ∀ i : Fin (n + 1), ContDiff ℝ ∞ fun z : Pos (n + 2) => h i (z i.succ) := fun i =>
    (hloc i).1.comp (contDiff_pi.1 contDiff_id i.succ)
  rw [e]
  refine ⟨(ContDiff.sum fun i _ => sm i).neg, fun k _ => ?_⟩
  have hb : ∀ i : Fin (n + 1), ∃ C : ℝ, ∀ z : Pos (n + 2),
      ‖iteratedFDeriv ℝ k (fun z : Pos (n + 2) => h i (z i.succ)) z‖ ≤ C := fun i =>
    clm_bound (hloc i).1 (hc i) (ContinuousLinearMap.proj i.succ) k
  choose C hC using hb
  refine ⟨∑ i, C i, fun z => ?_⟩
  have e2 : (fun z : Pos (n + 2) => -∑ i : Fin (n + 1), h i (z i.succ))
      = -fun z : Pos (n + 2) => ∑ i : Fin (n + 1), h i (z i.succ) := rfl
  rw [e2, iteratedFDeriv_neg_apply, norm_neg,
    iteratedFDeriv_sum (fun i _ => (sm i).of_le (by exact_mod_cast le_top)), Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i z)

/-- `ℓ` is symmetric in the spectators and sees only the near ones. -/
theorem ell_blind (hρ : 0 < ρ) : Blind ρ (ell ρ : Pos (n + 2) → ℝ) := by
  constructor
  · intro π z
    have h1 : (z ∘ liftP π) 1 = z 1 := rfl
    have h2 : ∀ a, spec (z ∘ liftP π) a = spec z (π a) := fun a => by
      simp [spec, liftP]
    unfold ell
    rw [h1]
    simp only [h2]
    rw [Equiv.sum_comp π fun a => chi ρ (spec z a)]
  · rintro z z' ⟨-, h1, h2⟩
    unfold ell
    rw [h1]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    by_cases h : ‖spec z a‖ < 6 * ρ ∨ ‖spec z' a‖ < 6 * ρ
    · rw [h2 a h]
    · push Not at h
      rw [chi_zero hρ h.1, chi_zero hρ h.2]

/-- Where `ℓ > 0`: `ℓ ≤ 1`, `|c| < 2ρ` and no spectator in `B(0,5ρ)`. -/
theorem ell_pos_facts (hρ : 0 < ρ) (z : Pos (n + 2)) (h : 0 < ell ρ z) :
    ell ρ z ≤ 1 ∧ ‖z 1‖ < 2 * ρ ∧ ∀ a, 5 * ρ < ‖spec z a‖ := by
  have h0 : 0 ≤ chi0 ρ (z 1) := Real.smoothTransition.nonneg _
  have h1 : ∀ a, 0 ≤ chi ρ (spec z a) := fun a => Real.smoothTransition.nonneg _
  have hs : 0 ≤ ∑ a, chi ρ (spec z a) := Finset.sum_nonneg fun a _ => h1 a
  unfold ell at h ⊢
  refine ⟨by linarith, ?_, fun a => ?_⟩
  · by_contra hn
    rw [chi0_one hρ (not_lt.1 hn)] at h
    linarith
  · by_contra hn
    have := Finset.single_le_sum (fun a _ => h1 a) (Finset.mem_univ a)
    rw [chi_one hρ (not_lt.1 hn)] at this
    linarith

end Results.Wall.Wts
