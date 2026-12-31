import Results.Exchange.Upper.Oper
import Results.Exchange.MainResidual
import Results.Exchange.Corrector

/-! The main term `Φ η`: regularity, the operator on it, and its size. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

/-- The main function with the corrector. -/
def Phm (C5 : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (hfun C a p q x + Kcor C5 C a p q x)

/-- The main term with the cut-off. -/
def Mt (C5 : ℝ) (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Phm C5 C a p q x * eta C a K p q x

/-- `log Φ` up to a constant. -/
def ellf (C5 : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  (∑ i, -‖x i - C i‖) + hfun C a p q x + Kcor C5 C a p q x

/-- The data at one large `a` and one placement of the nuclei. -/
structure Fix (At K C5 a : ℝ) (C : Fin n → E3) (p q : Fin n) : Prop where
  B : Big At K C5 a
  T : TauOK At
  K30 : 30000 ≤ K
  eq : Equi a C
  hpq : p ≠ q
  h5 : 0 ≤ C5
  hn : n = 2 ∨ n = 3

variable {At K C5 a : ℝ} {C : Fin n → E3} {p q : Fin n}

/-- The plain consequences of `Fix`. -/
structure Facts (At K C5 a : ℝ) (C : Fin n → E3) (p q : Fin n) : Prop extends
    Fix At K C5 a C p q where
  Nm : Num a
  ha1 : 1 ≤ a
  ha0 : 0 < a
  hlog : 300 ≤ Real.log a
  hl0 : 0 ≤ Real.log a
  hm1 : 1 ≤ mm a
  hm0 : 0 < mm a
  hL4 : 4 ≤ Lam a
  hR5 : 5 ≤ R0 a
  hR0 : 0 < R0 a
  hKL : 1 ≤ 4 * K * Real.log a
  hSm : Sm C5 a
  hcpq : ‖C p - C q‖ = a
  hcqp : ‖C q - C p‖ = a
  hinj : Function.Injective C
  hn3 : n ≤ 3
  K1 : 1 ≤ K

/-- The derived facts follow from the fixed data. -/
theorem Fix.facts (F : Fix At K C5 a C p q) : Facts At K C5 a C p q := by
  have Nm := F.B.num
  have ha0 := F.B.pos
  have hlog : 300 ≤ Real.log a := Nm.lg
  have K1 : 1 ≤ K := by linarith [F.K30]
  have hR5 : 5 ≤ R0 a := by linarith [Nm.R0ge]
  refine ⟨F, Nm, F.B.one_le, ha0, hlog, by linarith, by linarith [Nm.Lge, Nm.Lm],
    by linarith [Nm.Lge, Nm.Lm], by linarith [Nm.Lge], hR5, by linarith, ?_,
    F.B.sm F.h5, F.eq p q F.hpq, F.eq q p (Ne.symm F.hpq), equi_inj ha0 F.eq,
    by have := F.hn; omega, K1⟩
  nlinarith [mul_le_mul K1 hlog (by norm_num) (by linarith : (0 : ℝ) ≤ K)]

/-- The main profile is nonnegative. -/
theorem Phm_nonneg (x : Pos n) : 0 ≤ Phm C5 C a p q x :=
  mul_nonneg (Uprod_pos C x).le (Real.exp_pos _).le

/-- The main profile as an exponential. -/
theorem Phm_eq : Phm C5 C a p q
    = fun x => (√Real.pi)⁻¹ ^ n * Real.exp (ellf C5 C a p q x) := by
  funext x
  have e : Uprod C x = (√Real.pi)⁻¹ ^ n * Real.exp (∑ i, -‖x i - C i‖) := by
    unfold Uprod hyd
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.exp_sum, inv_pow, div_eq_inv_mul]
  unfold Phm ellf
  rw [e, mul_assoc, ← Real.exp_add, add_assoc]

/-- The logarithm of the profile is Lipschitz. -/
theorem lip_ell (F : Fix At K C5 a C p q) : ∀ x ∈ Zs C a K p q, LipAt 500 (ellf C5 C a p q) x := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  intro x hx
  have Z := inZ F.B F.T (by linarith [F.K30]) hx
  have d : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      LipAt 1 (fun y : Pos n => -‖y i - C i‖) x := by
    intro i _
    exact (lipAt_global (fun y z => (lip_norm _ _ _).trans
      (mul_le_mul_of_nonneg_left ((lip_apply i y z).trans (one_mul _).le) zero_le_one))
      x).neg
  have h := ((LipAt.sum _ d).add (lip_h ha1 hR5 F.eq F.hpq Z.dt)).add
    (lip_K hn3 hSm ha0 hm0 (by linarith) hR5 Nm.Rsge F.eq F.hpq x)
  unfold ellf
  refine h.mono ?_
  have : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith
/-- The main term vanishes near points outside the region. -/
theorem Mt_zero (F : Fix At K C5 a C p q) : ∀ x, x ∉ Zs C a K p q →
    Mt C5 C a K p q =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  intro x hx
  filter_upwards [(isClosed_Zs hR5 C K p q).isOpen_compl.mem_nhds hx] with y hy
  have : eta C a K p q y = 0 := by
    by_contra h
    exact hy (mem_of_eta_ne hm0 (by linarith) (by linarith) h)
  simp only [Mt, this, mul_zero]
/-- Smoothness on the working region. -/
theorem smooth_Z (F : Fix At K C5 a C p q)
    (hsm : ∀ x ∈ Df C a K p q, x ∉ sing C →
      ContDiffAt ℝ 2 (hfun C a p q) x ∧ ContDiffAt ℝ 2 (Kcor C5 C a p q) x) :
    ∀ x ∈ Zs C a K p q, x ∉ sing C →
      ContDiffAt ℝ 2 (ellf C5 C a p q) x ∧ ContDiffAt ℝ 2 (Phm C5 C a p q) x
      ∧ ContDiffAt ℝ 2 (eta C a K p q) x ∧
      ContDiffAt ℝ 2 (fun y => hfun C a p q y + Kcor C5 C a p q y) x := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  intro x hx hs
  have Z := inZ F.B F.T (by linarith [F.K30]) hx
  obtain ⟨c1, c2⟩ := hsm x Z.df hs
  have cℓ : ContDiffAt ℝ 2 (ellf C5 C a p q) x := by
    unfold ellf
    refine (ContDiffAt.add ?_ c1).add c2
    refine ContDiffAt.sum fun i _ => ?_
    exact (cd_one (φ := fun z => ‖z - C i‖) (cd_norm (not_sing_C hs i i))).neg
  obtain ⟨_, _, J, _⟩ := eta_jet F.hn (K := K) F.hpq hcpq.le hs hm1 hL4 hR5 hKL
  refine ⟨cℓ, ?_, J.cd, c1.add c2⟩
  rw [Phm_eq]; exact contDiffAt_const.mul cℓ.exp
/-- The main term is good. -/
theorem good_Mt (F : Fix At K C5 a C p q)
    (hsm : ∀ x ∈ Df C a K p q, x ∉ sing C →
      ContDiffAt ℝ 2 (hfun C a p q) x ∧ ContDiffAt ℝ 2 (Kcor C5 C a p q) x) :
    Good C (Mt C5 C a K p q) := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  have lipℓ := lip_ell F
  have zero := Mt_zero F
  have smooth := smooth_Z F hsm
  refine good_compact (R := a + ∑ i, ‖C i‖) (fun x => ?_) (fun x hs => ?_) (fun x hx => ?_)
  · by_cases hx : x ∈ Zs C a K p q
    · have lΦ : Loc (Phm C5 C a p q) x := by
        rw [Phm_eq]
        exact (loc_const _ x).mul (((lipℓ x hx).loc (by norm_num)).comp_c1 Real.contDiff_exp)
      exact lΦ.mul (loc_eta hR5 C p q x)
    · obtain ⟨t, ht, h⟩ := (zero x hx).exists_mem
      refine LipAt.loc (L := 0) ⟨t, ht, fun y hy z hz => ?_⟩ le_rfl
      rw [h hy, h hz]; simp
  · by_cases hx : x ∈ Zs C a K p q
    · exact (smooth x hx hs).2.1.mul (smooth x hx hs).2.2.1
    · exact contDiffAt_const.congr_of_eventuallyEq (zero x hx)
  · have hZ : x ∉ Zs C a K p q := by
      intro h
      have Z := inZ F.B F.T (by linarith [F.K30]) h
      have : ‖x‖ ≤ a + ∑ i, ‖C i‖ := by
        refine (pi_norm_le_iff_of_nonneg (add_nonneg ha0.le
          (Finset.sum_nonneg fun _ _ => norm_nonneg _))).2 fun i => ?_
        have t := norm_le_norm_sub_add (x i) (C i)
        have s := Finset.single_le_sum (f := fun j => ‖C j‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
        linarith [Z.ra i]
      linarith
    exact (zero x hZ).eq_of_nhds
/-- The operator on the main term is bounded below by the cost of the cut-off. -/
theorem Qo_Mt (F : Fix At K C5 a C p q) {E : ℝ} (hδ : |E + n / 2| ≤ A0 a / 1000)
    (hsm : ∀ x ∈ Df C a K p q, x ∉ sing C →
      ContDiffAt ℝ 2 (hfun C a p q) x ∧ ContDiffAt ℝ 2 (Kcor C5 C a p q) x)
    (hmain : ∀ δ : ℝ, |δ| ≤ A0 a / 1000 → ∀ x ∈ Df C a K p q, x ∉ sing C → x ∉ Ks C a →
      A0 a / 4 ≤ Wpot C a x - δ + Lc C (fun x => hfun C a p q x + Kcor C5 C a p q x) x)
    {x : Pos n} (hx : x ∈ Zs C a K p q) (hs : x ∉ sing C) (hKs : x ∉ Ks C a) :
    -(Phm C5 C a p q x * (1000000 * layers C a K p q x))
      ≤ Qo (pot1 C a) E (Mt C5 C a K p q) x := by
  obtain ⟨_, Nm, ha1, ha0, hlog, hl0, hm1, hm0, hL4, hR5, hR0, hKL, hSm, hcpq, hcqp, hinj, hn3,
    K1⟩ := F.facts
  have lipℓ := lip_ell F
  have smooth := smooth_Z F hsm
  have A00 : 0 ≤ A0 a := Real.rpow_nonneg ha0.le _
  have Z := inZ F.B F.T (by linarith [F.K30]) hx
  obtain ⟨cℓ, cΦ, _, cG⟩ := smooth x hx hs
  obtain ⟨Gη, Lη, J, hcost⟩ := eta_jet F.hn (K := K) F.hpq hcpq.le hs hm1 hL4 hR5 hKL
  have QΦ : 0 ≤ Qo (pot1 C a) E (Phm C5 C a p q) x := by
    have h := hmain (E + n / 2) hδ x Z.df hs hKs
    have e := hcl_exp hinj a hs cG
    have pen0 : 0 ≤ pen C a x := by
      unfold pen; split_ifs <;> norm_num
    have eq : Qo (pot1 C a) E (Phm C5 C a p q) x = (Wpot C a x - (E + n / 2)
        + Lc C (fun y => hfun C a p q y + Kcor C5 C a p q y) x + pen C a x) * Phm C5 C a p q x := by
      have e' : -(1 / 2) * lapR (Phm C5 C a p q) x + pot C a x * Phm C5 C a p q x
          = (-(n / 2) + Wpot C a x
            + Lc C (fun y => hfun C a p q y + Kcor C5 C a p q y) x) * Phm C5 C a p q x := e
      have eV : pot1 C a x = pot C a x + pen C a x := rfl
      unfold Qo
      rw [eV]
      linear_combination e'
    rw [eq]
    refine mul_nonneg ?_ (Phm_nonneg x)
    have : 0 ≤ A0 a / 4 := by linarith
    linarith
  have key := Qo_cut (V := pot1 C a) (E := E) (L0 := 500) Phm_eq (by positivity) cℓ J
    (eta_unit C a K p q x).1 (by norm_num) ((lipℓ x hx).norm_fderiv_le (by norm_num)) QΦ
  refine le_trans (neg_le_neg ?_) key
  exact mul_le_mul_of_nonneg_left hcost (Phm_nonneg x)

end Results.Exchange.Up
