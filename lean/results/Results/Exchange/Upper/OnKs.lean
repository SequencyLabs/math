import Results.Exchange.Upper.Term

/-! On `K_s` the cut-off is one. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

variable {At K C5 a : ℝ} {C : Fin n → E3} {p q : Fin n}

/-- On `K_s` the cut-off is one. -/
theorem eta_Ks (F : Fix At K C5 a C p q) {x : Pos n} (hK : x ∈ Ks C a) :
    eta C a K p q x = 1 := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  have hK30 := F.K30
  have hr : ∀ i, ‖x i - C i‖ ≤ Real.log a / 30 := by
    intro i
    have := hK i
    unfold Rs at this
    linarith
  have h48 := F.B.hL
  have hLm := Nm.Lm
  have hma := Nm.ma
  have eR : ∀ i j : Fin n, ‖C i - C j‖ = a → mm a ≤ ‖x i - C j‖ := by
    intro i j h
    have t := norm_sub_le_norm_sub_add_norm_sub (C i) (x i) (C j)
    rw [norm_sub_rev (C i) (x i), h] at t
    linarith [hr i]
  have eE : ∀ i j : Fin n, ‖C i - C j‖ = a → exc (C i) (C j) a (x i) ≤ Lam a / 2 := by
    intro i j h
    have t := norm_sub_le_norm_sub_add_norm_sub (x i) (C i) (C j)
    rw [h] at t
    unfold exc
    linarith [hr i]
  have et : ∀ i, 0 ≤ ti C a i x ∧ ti C a i x ≤ 40 := by
    intro i
    have h := F.T (R0 a) ‖x i - C i‖ hR5 (norm_nonneg _)
    have rR : ‖x i - C i‖ ≤ R0 a := by
      refine (hr i).trans ?_
      unfold R0; linarith
    refine ⟨h.1, (h.2.2.2 rR).trans ?_⟩
    have : Real.exp (‖x i - C i‖ - R0 a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hKL' : 30000 * 300 ≤ K * Real.log a :=
    mul_le_mul hK30 hlog (by norm_num) (by linarith)
  have s1 : ∀ i j : Fin n, ‖C i - C j‖ = a → sig (th1 C a i j x) = 1 := by
    intro i j h
    refine sig_high ?_
    unfold th1
    rw [le_div_iff₀ (by linarith)]
    linarith [eR i j h]
  have s3 : ∀ i j : Fin n, ‖C i - C j‖ = a → sig (th3 C a i j x) = 1 := by
    intro i j h
    refine sig_high ?_
    unfold th3
    rw [le_div_iff₀ (by linarith)]
    linarith [eE i j h]
  have s5 : sig (th5 C a K p q x) = 1 := by
    refine sig_high ?_
    unfold th5
    rw [le_div_iff₀ (by linarith)]
    linarith [(et p).2, (et q).2]
  have s6 : ∀ i, sig (th6 C a K i x) = 1 := by
    intro i
    refine sig_high ?_
    unfold th6
    rw [le_div_iff₀ (by linarith)]
    linarith [(et i).2]
  rw [eta_eq, s1 p q hcpq, s1 q p hcqp, s3 p q hcpq, s3 q p hcqp, s5,
    Finset.prod_eq_one fun i _ => s6 i]
  ring

end Results.Exchange.Up
