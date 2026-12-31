import Results.Wall.PairDeriv.Push
import Results.Wall.PairDeriv.Family

/-! The pull back of a `ZState` by a motion of `c` and of the near spectators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule HasWeakPartial)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ}

/-- The identity step. -/
def idStep : Step where
  g := id
  m := id
  g_smooth := contDiff_id
  m_smooth := contDiff_id
  gm _ := rfl
  mg _ := rfl
  J_smooth := by
    have e : jac (id : E3 → E3) = fun _ => (1 : ℝ) := by
      funext x
      have h : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
      rw [jac, fderiv_id, h, abs_one, Real.sqrt_one]
    rw [e]; exact contDiff_const
  J_lo x := by
    have h : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
    rw [jac, fderiv_id, h]; norm_num
  J_hi x := by
    have h : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
    rw [jac, fderiv_id, h]; norm_num
  dJ_bdd := by
    have e : jac (id : E3 → E3) = fun _ => (1 : ℝ) := by
      funext x
      have h : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
      rw [jac, fderiv_id, h, abs_one, Real.sqrt_one]
    refine ⟨0, fun x v _ => ?_⟩
    rw [e]; simp
  dg_bdd := ⟨1, fun x v hv => by simpa using hv⟩

/-- The Jacobian of the identity. -/
theorem jac_idStep (x : E3) : jac idStep.g x = 1 := by
  have h : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
  change jac id x = 1
  rw [jac, fderiv_id, h, abs_one, Real.sqrt_one]

/-- The steps: nothing for `x`, one for `c`, one for all spectators. -/
def fam (s0 s1 : Step) : Fin (n + 2) → Step :=
  Fin.cons idStep (Fin.cons s0 fun _ => s1)

variable (s0 s1 : Step)

/-- The step for `x`. -/
theorem fam_zero : fam (n := n) s0 s1 0 = idStep := rfl

/-- The step for `c`. -/
theorem fam_one : fam (n := n) s0 s1 1 = s0 := rfl

/-- The step for a spectator. -/
theorem fam_succ (a : Fin n) : fam s0 s1 a.succ.succ = s1 := rfl

/-- The steps do not see permutations of the spectators. -/
theorem fam_liftP (π : Equiv.Perm (Fin n)) (j : Fin (n + 2)) :
    fam s0 s1 (liftP π j) = fam s0 s1 j := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ a => rfl

/-- `liftP` is multiplicative. -/
theorem liftP_liftP (π π' : Equiv.Perm (Fin n)) (j : Fin (n + 2)) :
    liftP π (liftP π' j) = liftP (π * π') j := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ a => rfl

/-- `liftP` of the identity. -/
theorem liftP_one (j : Fin (n + 2)) : liftP (1 : Equiv.Perm (Fin n)) j = j := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ a => rfl

/-- `liftP` as a permutation. -/
def liftE (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) where
  toFun := liftP π
  invFun := liftP π⁻¹
  left_inv j := by rw [liftP_liftP, inv_mul_cancel, liftP_one]
  right_inv j := by rw [liftP_liftP, mul_inv_cancel, liftP_one]

/-- `G` commutes with permutations of the spectators. -/
theorem G_perm (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)) :
    Step.G (fam s0 s1) (z ∘ liftP π) = Step.G (fam s0 s1) z ∘ liftP π := by
  funext j
  simp only [Step.G, Function.comp_apply, fam_liftP]

/-- `J` is symmetric in the spectators. -/
theorem J_perm (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)) :
    Step.J (fam s0 s1) (z ∘ liftP π) = Step.J (fam s0 s1) z := by
  unfold Step.J
  refine Fintype.prod_equiv (liftE π) _ _ fun j => ?_
  change jac (fam s0 s1 j).g (z (liftP π j)) = jac (fam s0 s1 (liftP π j)).g (z (liftP π j))
  rw [fam_liftP]

/-- `G` is the map `zmove`. -/
theorem G_eq_zmove (z : Pos (n + 2)) : Step.G (fam s0 s1) z = zmove s0.g s1.g z := by
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ a => rfl

/-- A pull back preserves antisymmetry in the spectators. -/
theorem anti_comp {u : Lab r n → Pos (n + 2) → ℂ} (hu : TailAnti u) :
    TailAnti fun l z => u l (Step.G (fam s0 s1) z) := by
  intro π a s
  filter_upwards [(Step.qmp (fam s0 s1)).ae (hu π a s)] with z h
  simp only [G_perm]
  exact h

/-- The pull back preserves antisymmetry. -/
theorem anti_T {u : Lab r n → Pos (n + 2) → ℂ} (hu : TailAnti u) :
    TailAnti fun l => Step.T (fam s0 s1) (u l) := by
  intro π a s
  filter_upwards [anti_comp s0 s1 hu π a s] with z h
  simp only [Step.T, J_perm, h]
  ring

/-- The moved `ZState`. -/
def mv (w : ZState r n) : ZState r n where
  w l := Step.T (fam s0 s1) (w.w l)
  g j a l := Step.T (fam s0 s1)
    (Step.Vf (fam s0 s1) j.succ a (w.w l) fun b => w.g j b l)
  w_memLp l := Step.T_memLp _ (w.w_memLp l)
  g_memLp j a l := Step.T_memLp _ (Step.Vf_memLp _ _ _ (w.w_memLp l) fun b => w.g_memLp j b l)
  weak j a l := Step.weak_T _ j.succ a (w.w_memLp l) (fun b => w.g_memLp j b l)
    fun b => w.weak j b l
  anti := anti_T s0 s1 w.anti

/-- Integrals against the moved state. -/
theorem int_mv (w : ZState r n) (V : Pos (n + 2) → ℝ) (l : Lab r n) :
    ∫ z, V z * ‖(mv s0 s1 w).w l z‖ ^ 2
      = ∫ y, V (Step.M (fam s0 s1) y) * ‖w.w l y‖ ^ 2 := by
  have h := Step.integral_J (fam s0 s1) fun y => V (Step.M (fam s0 s1) y) * ‖w.w l y‖ ^ 2
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change V z * ‖Step.T (fam s0 s1) (w.w l) z‖ ^ 2 = _
  simp only [Step.norm_T_sq, Step.M_G]
  ring

/-! ### The remote operators -/

/-- A representative of `toZL`. -/
theorem toZL_ae (w : ZState r n) (l : Lab r n) :
    (w.toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] w.w l :=
  (w.w_memLp l).coeFn_toLp

/-- `toZL` is antisymmetric. -/
theorem anti_toZL (w : ZState r n) : TailAnti fun l => (w.toZL l : Pos (n + 2) → ℂ) := by
  intro π a s
  have hq : QuasiMeasurePreserving (fun z : Pos (n + 2) => z ∘ liftP π) volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 2) => E3)
      (liftE π)).symm _).quasiMeasurePreserving
  filter_upwards [w.anti π a s, toZL_ae w (a, s), hq.ae (toZL_ae w (a, s ∘ liftP π))]
    with z h1 h2 h3
  rw [h3, h2]
  exact h1

/-- The part of the form with the remote operators does not change. -/
theorem D_mv {ρ : ℝ} {𝔇 : ZL r n →L[ℂ] ZL r n} (h𝔇 : Remote ρ 𝔇) (w : ZState r n)
    (h0 : IsMotion Set.univ s0.g) (h1 : IsMotion (Metric.ball 0 (6 * ρ)) s1.g)
    (hJ : ∀ x, 6 * ρ ≤ ‖x‖ → jac s1.g x = 1) :
    inner ℂ (mv s0 s1 w).toZL (𝔇 (mv s0 s1 w).toZL) = inner ℂ w.toZL (𝔇 w.toZL) := by
  set S : Fin (n + 2) → Step := fam s0 s1 with hS
  have hbm : ∀ l, MemLp (fun z => w.w l (Step.G S z)) 2 volume := by
    intro l
    refine MemLp.of_le_mul (c := (2 : ℝ) ^ (n + 2)) (Step.T_memLp S (w.w_memLp l))
      ((w.w_memLp l).aestronglyMeasurable.comp_quasiMeasurePreserving (Step.qmp S))
      (ae_of_all _ fun z => ?_)
    have hJp := Step.J_pos S z
    have hlo : (1 : ℝ) ≤ 2 ^ (n + 2) * Step.J S z := by
      have h : ∏ _j : Fin (n + 2), (1 / 2 : ℝ) ≤ Step.J S z :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => (S j).J_lo _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow,
        div_le_iff₀ (by positivity), mul_comm] at h
      exact h
    rw [Step.T, norm_mul, Complex.norm_real, Real.norm_of_nonneg hJp.le, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hlo
  set b : ZL r n := WithLp.toLp 2 fun l => (hbm l).toLp _ with hb
  have hbae : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => w.w l (Step.G S z) :=
    fun l => (hbm l).coeFn_toLp
  have hba : TailAnti fun l => (b l : Pos (n + 2) → ℂ) := by
    intro π a s
    have hq : QuasiMeasurePreserving (fun z : Pos (n + 2) => z ∘ liftP π) volume volume :=
      ((volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 2) => E3)
        (liftE π)).symm _).quasiMeasurePreserving
    filter_upwards [anti_comp s0 s1 w.anti π a s, hbae (a, s),
      hq.ae (hbae (a, s ∘ liftP π))] with z h1 h2 h3
    rw [h3, h2]
    exact h1
  have hmove : ∀ l, (𝔇 b l : Pos (n + 2) → ℂ)
      =ᵐ[volume] fun z => 𝔇 w.toZL l (Step.G S z) := by
    have h := h𝔇.comm_move s0.g s1.g h0 h1 w.toZL b (anti_toZL w) fun l => by
      filter_upwards [hbae l, (Step.qmp S).ae (toZL_ae w l)] with z h2 h3
      rw [h2, hS, G_eq_zmove]
      rw [hS, G_eq_zmove] at h3
      exact h3.symm
    intro l
    filter_upwards [h l] with z hz
    rw [hz, hS, G_eq_zmove]
  have huae : ∀ l, ((mv s0 s1 w).toZL l : Pos (n + 2) → ℂ)
      =ᵐ[volume] fun z => (Step.J S z : ℂ) * b l z := by
    intro l
    filter_upwards [toZL_ae (mv s0 s1 w) l, hbae l] with z h1 h2
    rw [h1, h2]
    rfl
  have hDu : ∀ l, (𝔇 (mv s0 s1 w).toZL l : Pos (n + 2) → ℂ)
      =ᵐ[volume] fun z => (Step.J S z : ℂ) * 𝔇 b l z := by
    refine h𝔇.comm_mul (fun z => (Step.J S z : ℂ))
      (Complex.measurable_ofReal.comp (Step.smooth_J S).continuous.measurable)
      ⟨2 ^ (n + 2), fun z => ?_⟩ ⟨fun π z => ?_, fun z z' h => ?_⟩ b _ hba huae
    · rw [Complex.norm_real, Real.norm_of_nonneg (Step.J_pos S z).le]
      have h : Step.J S z ≤ ∏ _j : Fin (n + 2), (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun j _ => (le_trans (by norm_num) ((S j).J_lo _)))
          fun j _ => (S j).J_hi _
      simpa using h
    · simp only [hS, J_perm]
    · obtain ⟨_, e1, e2⟩ := h
      refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
      induction j using Fin.cases with
      | zero => rw [hS, fam_zero, jac_idStep, jac_idStep]
      | succ j =>
        induction j using Fin.cases with
        | zero => rw [Fin.succ_zero_eq_one, e1]
        | succ a =>
          rw [hS, fam_succ]
          by_cases hn : ‖spec z a‖ < 6 * ρ ∨ ‖spec z' a‖ < 6 * ρ
          · exact congrArg _ (e2 a hn)
          · push Not at hn
            change jac s1.g (spec z a) = jac s1.g (spec z' a)
            rw [hJ _ hn.1, hJ _ hn.2]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L2.inner_def, L2.inner_def]
  conv_rhs => rw [← Step.integral_J' S]
  refine integral_congr_ae ?_
  filter_upwards [huae l, hDu l, hbae l, hmove l, (Step.qmp S).ae (toZL_ae w l)]
    with z h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.real_smul,
    Complex.ofReal_pow]
  ring

end Results.Wall.PD
