import Results.Wall.Weights.Calc

/-! The derivatives of `ℓ` and their bounds. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

variable {n : ℕ} {ρ : ℝ} {w : Pos (n + 2)}

/-- The set `ℓ > 0`. -/
def Upos (ρ : ℝ) (n : ℕ) : Set (Pos (n + 2)) := {z | 0 < ell ρ z}

/-- `ℓ` is smooth. -/
theorem ell_cd (hρ : 0 < ρ) : ContDiff ℝ ∞ (ell ρ : Pos (n + 2) → ℝ) := (ell_sb hρ).1

/-- `ℓ` is differentiable. -/
theorem ell_diff (hρ : 0 < ρ) (w : Pos (n + 2)) : DifferentiableAt ℝ (ell ρ) w :=
  (ell_cd hρ).differentiable (by simp) w

/-- The set `ℓ > 0` is open. -/
theorem Upos_open (hρ : 0 < ρ) : IsOpen (Upos ρ n) :=
  isOpen_lt continuous_const (ell_cd hρ).continuous

/-- The cut-offs of the blocks are smooth. -/
theorem cutf_cd (hρ : 0 < ρ) (i : Fin (n + 1)) : ContDiff ℝ ∞ (cutf ρ i) := (cutf_cut hρ i).smooth

/-- `ℓ = 1 - Σ` of the cut-offs, as functions. -/
theorem ell_fun : (ell ρ : Pos (n + 2) → ℝ) = fun z => 1 - S (cutf ρ) z :=
  funext fun z => ell_eq z

/-- `ℓ` does not depend on `x`. -/
theorem pd_ell_zero (hρ : 0 < ρ) (a : Fin 3) : pd (ell ρ) 0 a w = 0 := by
  have d : DifferentiableAt ℝ (S (cutf ρ)) w :=
    (S_smooth (cutf_cd hρ)).differentiable (by simp) w
  rw [ell_fun, pd_sub (differentiableAt_const _) d, pd_const, pd_S_zero (cutf_cd hρ), sub_zero]

/-- The derivative of `ℓ` in a block, as a function. -/
theorem pd_ell (hρ : 0 < ρ) (k : Fin (n + 1)) (a : Fin 3) :
    pd (ell ρ : Pos (n + 2) → ℝ) k.succ a = fun w => -dd a (cutf ρ k) (w k.succ) := by
  funext w
  have d : DifferentiableAt ℝ (S (cutf ρ)) w :=
    (S_smooth (cutf_cd hρ)).differentiable (by simp) w
  rw [ell_fun, pd_sub (differentiableAt_const _) d, pd_const, pd_S_succ (cutf_cd hρ), zero_sub]

/-- The Hessian of `ℓ` is block diagonal. -/
theorem pd2_ell (hρ : 0 < ρ) (k l : Fin (n + 1)) (a b : Fin 3) :
    pd (pd (ell ρ) k.succ b) l.succ a w
      = if l = k then -dd a (dd b (cutf ρ k)) (w k.succ) else 0 := by
  have e : pd (ell ρ : Pos (n + 2) → ℝ) k.succ b = fun w => -pd (S (cutf ρ)) k.succ b w := by
    funext w
    rw [pd_ell hρ, pd_S_succ (cutf_cd hρ)]
  rw [e, pd_neg, pd2_S (cutf_cd hρ)]
  split_ifs <;> simp

/-- `∂ℓ` in a block is bounded and sees the near blocks only; the same for the Hessian. -/
theorem ell_block_bounds (hρ : 0 < ρ) : ∃ B, 0 ≤ B ∧ ∀ (n : ℕ) (w : Pos (n + 2))
    (k : Fin (n + 1)),
    (∀ a, |pd (ell ρ) k.succ a w| ≤ B * ind ρ k w)
      ∧ (∀ a b, |dd a (dd b (cutf ρ k)) (w k.succ)| ≤ B * ind ρ k w) := by
  obtain ⟨B, hB, b⟩ := block_bounds hρ
  refine ⟨B, hB, fun n w k => ⟨fun a => ?_, (b n k w).2.1⟩⟩
  rw [pd_ell hρ]
  simpa using (b n k w).1 a

/-- A smooth function, negated and multiplied by a constant: its derivative. -/
theorem dd_neg_const_mul {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (a : Fin 3) :
    dd a (fun y => -(c * g y)) = fun y => -(c * dd a g y) := by
  funext y
  unfold dd
  rw [fderiv_fun_neg, fderiv_const_mul (hg.differentiable (by simp) y)]
  simp

/-- A constant multiple: its derivative. -/
theorem dd_const_mul {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (a : Fin 3) :
    dd a (fun y => c * g y) = fun y => c * dd a g y := by
  funext y
  unfold dd
  rw [fderiv_const_mul (hg.differentiable (by simp) y)]
  simp

/-- The Laplacian of `|∇f|²` and of `Δf` exist: smoothness. -/
theorem lapF_cd {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lapF g) :=
  ContDiff.sum fun a _ => dd_smooth (dd_smooth hg a) a

/-- `|∇g|²` is smooth. -/
theorem sqF_cd {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (sqF g) :=
  ContDiff.sum fun a _ => (dd_smooth hg a).pow 2

/-- The one-body summands of `lam` are smooth. -/
theorem lam_summand (hρ : 0 < ρ) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ fun y => -(om i * lapF (cutf ρ i) y) :=
  (contDiff_const.mul (lapF_cd (cutf_cd hρ i))).neg

/-- The one-body summands of `ll` are smooth. -/
theorem ll_summand (hρ : 0 < ρ) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ fun y => om i * sqF (cutf ρ i) y :=
  contDiff_const.mul (sqF_cd (cutf_cd hρ i))

/-- `Δ_ω ℓ = lam`. -/
theorem lapw_ell (hρ : 0 < ρ) : lapw (ell ρ : Pos (n + 2) → ℝ) = lam ρ := by
  funext w
  unfold lapw lam S
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pd2_ell hρ, ite_true, Finset.sum_neg_distrib, mul_neg, lapF]

/-- `|∇ℓ|²_ω = ll`. -/
theorem grw_ell (hρ : 0 < ρ) : grw (ell ρ : Pos (n + 2) → ℝ) (ell ρ) = ll ρ := by
  funext w
  unfold grw ll S
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pd_ell hρ, sqF]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The bounds of `Δ_ω ℓ`, `|∇ℓ|²_ω` and their derivatives, uniform in `n`. -/
theorem ell_bounds (hρ : 0 < ρ) : ∃ B, 0 ≤ B ∧ ∀ (n : ℕ) (w : Pos (n + 2)), 0 < ell ρ w →
    (∑ k : Fin (n + 1), ∑ a, pd (ell ρ) k.succ a w ^ 2) ≤ B
    ∧ 0 ≤ grw (ell ρ) (ell ρ) w ∧ grw (ell ρ) (ell ρ) w ≤ B
    ∧ |lapw (ell ρ) w| ≤ B * nn (6 * ρ) w
    ∧ |lapw (lapw (ell ρ)) w| ≤ B * nn (6 * ρ) w
    ∧ |lapw (grw (ell ρ) (ell ρ)) w| ≤ B * nn (6 * ρ) w
    ∧ |grw (lapw (ell ρ)) (ell ρ) w| ≤ B * nn (6 * ρ) w
    ∧ |grw (grw (ell ρ) (ell ρ)) (ell ρ) w| ≤ B := by
  obtain ⟨B, hB, b⟩ := sum_bounds hρ
  refine ⟨B, hB, fun n w hw => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := b n w hw
  rw [lapw_ell hρ, grw_ell hρ]
  refine ⟨?_, b2, b3, b4, ?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) b1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    rw [pd_ell hρ, neg_sq]
  · have e : lapw (lam ρ) w
        = ∑ i : Fin (n + 1), om i * -(om i * lapF (lapF (cutf ρ i)) (w i.succ)) := by
      unfold lam
      rw [lapw_S (lam_summand hρ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := lapF_cd (cutf_cd (n := n) hρ i)
      have t : ∀ a, dd a (dd a fun y => -(om i * lapF (cutf ρ i) y))
          = fun y => -(om i * dd a (dd a (lapF (cutf ρ i))) y) := fun a => by
        rw [dd_neg_const_mul h, dd_neg_const_mul (dd_smooth h a)]
      congr 1
      simp only [lapF.eq_def (fun y => -(om i * lapF (cutf ρ i) y)), t,
        lapF.eq_def (lapF (cutf ρ i)), Finset.sum_neg_distrib, Finset.mul_sum]
    rw [e]; exact b5
  · have e : lapw (ll ρ) w
        = ∑ i : Fin (n + 1), om i * (om i * lapF (sqF (cutf ρ i)) (w i.succ)) := by
      unfold ll
      rw [lapw_S (ll_summand hρ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := sqF_cd (cutf_cd (n := n) hρ i)
      have t : ∀ a, dd a (dd a fun y => om i * sqF (cutf ρ i) y)
          = fun y => om i * dd a (dd a (sqF (cutf ρ i))) y := fun a => by
        rw [dd_const_mul h, dd_const_mul (dd_smooth h a)]
      congr 1
      simp only [lapF.eq_def (fun y => om i * sqF (cutf ρ i) y), t,
        lapF.eq_def (sqF (cutf ρ i)), Finset.mul_sum]
    rw [e]; exact b6
  · have e : grw (lam ρ) (ell ρ) w = ∑ i : Fin (n + 1), om i
        * ∑ a, -(om i * dd a (lapF (cutf ρ i)) (w i.succ)) * -(dd a (cutf ρ i) (w i.succ)) := by
      unfold grw lam
      refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [pd_S_succ (lam_summand hρ), pd_ell hρ,
        dd_neg_const_mul (lapF_cd (cutf_cd (n := n) hρ i))]
    rw [e]; exact b7
  · have e : grw (ll ρ) (ell ρ) w = ∑ i : Fin (n + 1), om i
        * ∑ a, om i * dd a (sqF (cutf ρ i)) (w i.succ) * -(dd a (cutf ρ i) (w i.succ)) := by
      unfold grw ll
      refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [pd_S_succ (ll_summand hρ), pd_ell hρ,
        dd_const_mul (sqF_cd (cutf_cd (n := n) hρ i))]
    rw [e]; exact b8

/-- `Δ_ω ℓ` is smooth. -/
theorem lapw_ell_cd (hρ : 0 < ρ) : ContDiff ℝ ∞ (lapw (ell ρ : Pos (n + 2) → ℝ)) := by
  rw [lapw_ell hρ]; exact S_smooth (lam_summand hρ)

/-- `|∇ℓ|²_ω` is smooth. -/
theorem grw_ell_cd (hρ : 0 < ρ) : ContDiff ℝ ∞ (grw (ell ρ : Pos (n + 2) → ℝ) (ell ρ)) := by
  rw [grw_ell hρ]; exact S_smooth (ll_summand hρ)

/-- `Δ_ω ℓ` does not depend on `x`. -/
theorem pd_lapw_ell_zero (hρ : 0 < ρ) (a : Fin 3) : pd (lapw (ell ρ)) 0 a w = 0 := by
  rw [lapw_ell hρ]; exact pd_S_zero (lam_summand hρ) a

/-- `|∇ℓ|²_ω` does not depend on `x`. -/
theorem pd_grw_ell_zero (hρ : 0 < ρ) (a : Fin 3) : pd (grw (ell ρ) (ell ρ)) 0 a w = 0 := by
  rw [grw_ell hρ]; exact pd_S_zero (ll_summand hρ) a

end Results.Wall.Wts
