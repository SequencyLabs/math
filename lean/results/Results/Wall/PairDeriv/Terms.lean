import Results.Wall.PairDeriv.Harmonic
import Results.Wall.Regularity

/-! The potential `zpot` as a sum of kernels, and the form `PairSys.q` under a change of it. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule coulomb nuclearRepulsion)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ}

/-- Labels of the kernels in `zpot`. -/
abbrev Tm (mol : Molecule) (n : ℕ) : Type :=
  (Fin n × Bool) ⊕ (Fin mol.M × Bool) ⊕ (Fin n × Fin mol.M) ⊕ {p : Fin n × Fin n // p.1 < p.2}

/-- The sign of the electron of the pair. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The coefficient of a kernel. -/
def kT (mol : Molecule) (n : ℕ) : Tm mol n → ℝ
  | .inl _ => 1
  | .inr (.inl p) => -(mol.charge p.1 : ℝ)
  | .inr (.inr (.inl p)) => -(mol.charge p.2 : ℝ)
  | .inr (.inr (.inr _)) => 1

/-- The linear part of the argument of a kernel, for any module of coordinates. -/
def lin {M : Type} [AddCommGroup M] [Module ℝ M] {mol : Molecule} (z : Fin (n + 2) → M) :
    Tm mol n → M
  | .inl p => z 1 + (sg p.2 / 2) • z 0 - z p.1.succ.succ
  | .inr (.inl p) => z 1 + (sg p.2 / 2) • z 0
  | .inr (.inr (.inl p)) => z p.1.succ.succ
  | .inr (.inr (.inr p)) => z p.1.1.succ.succ - z p.1.2.succ.succ

/-- The constant part of the argument of a kernel. -/
def off (mol : Molecule) (n : ℕ) : Tm mol n → E3
  | .inl _ => 0
  | .inr (.inl p) => -mol.pos p.1
  | .inr (.inr (.inl p)) => -mol.pos p.2
  | .inr (.inr (.inr _)) => 0

/-- The argument of a kernel. -/
def arg (mol : Molecule) (i : Tm mol n) (z : Pos (n + 2)) : E3 := lin z i + off mol n i

/-- The potential as a function of the whole configuration. -/
def zp (mol : Molecule) (E : ℝ) (z : Pos (n + 2)) : ℝ := zpot mol E (z 0) (z 1) (spec z)

/-- `zpot` is a constant plus a sum of kernels. -/
theorem zp_eq (mol : Molecule) (E : ℝ) (z : Pos (n + 2)) :
    zp mol E z = nuclearRepulsion mol - E + ∑ i : Tm mol n, kT mol n i * cou (arg mol i z) := by
  have h1 : (∑ i : Fin n × Bool, kT mol n (.inl i) * cou (arg mol (.inl i) z))
      = ∑ a, (cou (z 1 + (1 / 2 : ℝ) • z 0 - spec z a)
          + cou (z 1 - (1 / 2 : ℝ) • z 0 - spec z a)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [kT, arg, lin, off, sg, spec, sub_eq_add_neg, neg_div]
  have h2 : (∑ i : Fin mol.M × Bool, kT mol n (.inr (.inl i)) * cou (arg mol (.inr (.inl i)) z))
      = -npot cou mol (z 1 + (1 / 2 : ℝ) • z 0) - npot cou mol (z 1 - (1 / 2 : ℝ) • z 0) := by
    rw [Fintype.sum_prod_type, npot, npot, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [kT, arg, lin, off, sg, sub_eq_add_neg, neg_div]
    ring
  have h3 : (∑ i : Fin n × Fin mol.M,
        kT mol n (.inr (.inr (.inl i))) * cou (arg mol (.inr (.inr (.inl i))) z))
      = -∑ j : Fin n, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖spec z j - mol.pos m‖ := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [kT, arg, lin, off, spec, cou, sub_eq_add_neg, div_eq_mul_inv]
  have h4 : (∑ i : {p : Fin n × Fin n // p.1 < p.2},
        kT mol n (.inr (.inr (.inr i))) * cou (arg mol (.inr (.inr (.inr i))) z))
      = ∑ j : Fin n, ∑ k : Fin n with j < k, 1 / ‖spec z j - spec z k‖ := by
    have e : ∀ i : {p : Fin n × Fin n // p.1 < p.2},
        kT mol n (.inr (.inr (.inr i))) * cou (arg mol (.inr (.inr (.inr i))) z)
          = (fun p : Fin n × Fin n => 1 / ‖spec z p.1 - spec z p.2‖) i.1 := by
      intro i; simp [kT, arg, lin, off, spec, cou]
    rw [Fintype.sum_congr _ _ e]
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
      (fun p : Fin n × Fin n => 1 / ‖spec z p.1 - spec z p.2‖), Finset.sum_filter,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, h4]
  unfold zp zpot wpot coulomb
  ring

/-- The linear part is additive. -/
theorem lin_add {mol : Molecule} (z d : Pos (n + 2)) (i : Tm mol n) :
    lin (z + d) i = lin z i + lin d i := by
  rcases i with p | p | p | p <;> simp only [lin, Pi.add_apply, smul_add] <;> abel

/-- The linear part is homogeneous. -/
theorem lin_smul {mol : Molecule} (t : ℝ) (d : Pos (n + 2)) (i : Tm mol n) :
    lin (t • d) i = t • lin d i := by
  rcases i with p | p | p | p <;>
    simp only [lin, Pi.smul_apply, smul_add, smul_sub, smul_comm t]

/-- A shift of all coordinates along one vector. -/
theorem lin_shift {mol : Molecule} (β : Fin (n + 2) → ℝ) (τ : E3) (i : Tm mol n) :
    lin (fun j => β j • τ) i = (lin (mol := mol) β i) • τ := by
  rcases i with p | p | p | p <;>
    simp only [lin, sub_smul, add_smul, smul_eq_mul, mul_smul]

/-- A shift is the sum of its three coordinates. -/
theorem lin_coord {mol : Molecule} (u : Pos (n + 2)) (i : Tm mol n) :
    lin u i
      = ∑ c : Fin 3, (lin (mol := mol) (fun j => u j c) i) • EuclideanSpace.single c (1 : ℝ) := by
  have e : u = ∑ c : Fin 3, fun j => (u j c) • EuclideanSpace.single c (1 : ℝ) := by
    funext j
    rw [Finset.sum_apply]
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u j)
    simpa using this.symm
  have hs : ∀ s : Finset (Fin 3), lin (mol := mol)
      (∑ c ∈ s, fun j => (u j c) • EuclideanSpace.single c (1 : ℝ)) i
      = ∑ c ∈ s, lin (mol := mol) (fun j => (u j c) • EuclideanSpace.single c (1 : ℝ)) i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rcases i with p | p | p | p <;> simp [lin]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lin_add, ih]
  conv_lhs => rw [e, hs]
  exact Finset.sum_congr rfl fun c _ => lin_shift _ _ _

/-- The change of the potential under a shift along one vector. -/
theorem zp_shift (mol : Molecule) (E : ℝ) (z : Pos (n + 2)) (β : Fin (n + 2) → ℝ) (τ : E3) :
    zp mol E (z + fun j => β j • τ) = zp mol E z
      + Fc (kT mol n) (fun i (_ : Unit) => arg mol i z) (fun i _ => lin (mol := mol) β i) () τ := by
  have h : ∀ i : Tm mol n, arg mol i (z + fun j => β j • τ)
      = arg mol i z + (lin (mol := mol) β i) • τ := by
    intro i
    simp only [arg, lin_add, lin_shift]
    abel
  rw [zp_eq, zp_eq]
  simp only [Fc, h, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The derivative of the potential along a shift. -/
theorem zp_deriv (mol : Molecule) (E : ℝ) (z u : Pos (n + 2))
    (h : ∀ i : Tm mol n, lin u i ≠ 0 → arg mol i z ≠ 0) :
    HasDerivAt (fun t : ℝ => zp mol E (z + t • u))
      (∑ c : Fin 3, ∑ i : Tm mol n, kT mol n i
        * (lin (mol := mol) (fun j => u j c) i
          * dcou (arg mol i z) (EuclideanSpace.single c 1))) 0 := by
  have e : (fun t : ℝ => zp mol E (z + t • u)) = fun t : ℝ => nuclearRepulsion mol - E
      + ∑ i : Tm mol n, kT mol n i * cou (arg mol i z + t • lin u i) := by
    funext t
    rw [zp_eq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have : arg mol i (z + t • u) = arg mol i z + t • lin u i := by
      simp only [arg, lin_add, lin_smul]; abel
    rw [this]
  rw [e, Finset.sum_comm]
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun i _ => ?_)
  rw [← Finset.mul_sum]
  refine HasDerivAt.const_mul _ ?_
  by_cases h0 : lin u i = 0
  · have hz : ∑ c : Fin 3, lin (mol := mol) (fun j => u j c) i
        * dcou (arg mol i z) (EuclideanSpace.single c 1) = dcou (arg mol i z) (lin u i) := by
      conv_rhs => rw [lin_coord u i]
      simp only [dcou, inner_sum, inner_smul_right, neg_div, Finset.sum_neg_distrib,
        Finset.sum_div, mul_neg, mul_div_assoc]
    rw [hz, h0]
    simp only [smul_zero, add_zero, dcou, inner_zero_right, neg_zero, zero_div]
    exact hasDerivAt_const _ _
  · have hz : ∑ c : Fin 3, lin (mol := mol) (fun j => u j c) i
        * dcou (arg mol i z) (EuclideanSpace.single c 1) = dcou (arg mol i z) (lin u i) := by
      conv_rhs => rw [lin_coord u i]
      simp only [dcou, inner_sum, inner_smul_right, neg_div, Finset.sum_neg_distrib,
        Finset.sum_div, mul_neg, mul_div_assoc]
    rw [hz]
    exact hasDerivAt_cou (h i h0) _

/-- Measurability of the arguments. -/
theorem measurable_arg (mol : Molecule) (i : Tm mol n) : Measurable (arg mol i) := by
  unfold arg
  refine Measurable.add ?_ measurable_const
  rcases i with p | p | p | p <;> simp only [lin] <;> fun_prop

/-- `|w|²`, summed over the labels. -/
def wsq (w : ZState r n) (z : Pos (n + 2)) : ℝ := ∑ l, ‖w.w l z‖ ^ 2

/-- `|w_l|²` is integrable. -/
theorem int_wl (w : ZState r n) (l : Lab r n) : Integrable fun z => ‖w.w l z‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (w.w_memLp l).aestronglyMeasurable).1 (w.w_memLp l)

/-- `|w|²` is integrable. -/
theorem int_wsq (w : ZState r n) : Integrable (wsq w) :=
  integrable_finsetSum _ fun l _ => int_wl w l

/-- `0 ≤ |w|²`. -/
theorem wsq_nonneg (w : ZState r n) (z : Pos (n + 2)) : 0 ≤ wsq w z :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Where `|w|²` does not vanish, some component does not. -/
theorem of_wsq {w : ZState r n} {z : Pos (n + 2)} (h : wsq w z ≠ 0) : ∃ l, w.w l z ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by simp [wsq, hc])

/-- The sum of integrals against the components is the integral against `|w|²`. -/
theorem sum_int_wl (w : ZState r n) (f : Pos (n + 2) → ℝ)
    (hf : ∀ l, Integrable fun z => f z * ‖w.w l z‖ ^ 2) :
    ∑ l, ∫ z, f z * ‖w.w l z‖ ^ 2 = ∫ z, f z * wsq w z := by
  rw [← integral_finsetSum _ fun l _ => hf l]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [wsq, Finset.mul_sum]

/-- A function dominated by `|w|²` times an integrable majorant. -/
theorem int_wl_of {w : ZState r n} {f g : Pos (n + 2) → ℝ} (hf : AEStronglyMeasurable f)
    (hg : Integrable fun z => g z * wsq w z) (h : ∀ z, wsq w z ≠ 0 → |f z| ≤ g z)
    (l : Lab r n) : Integrable fun z => f z * ‖w.w l z‖ ^ 2 := by
  refine hg.abs.mono' (hf.mul (int_wl w l).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  have h1 : ‖w.w l z‖ ^ 2 ≤ wsq w z :=
    Finset.single_le_sum (f := fun l => ‖w.w l z‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ l)
  rcases eq_or_ne (wsq w z) 0 with h0 | h0
  · have : ‖w.w l z‖ ^ 2 = 0 := le_antisymm (h0 ▸ h1) (by positivity)
    simp [this, h0]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ‖w.w l z‖ ^ 2 by
    positivity), abs_of_nonneg (wsq_nonneg w z)]
  exact mul_le_mul ((h z h0).trans (le_abs_self _)) h1 (by positivity) (abs_nonneg _)

/-- A molecule without nuclei. -/
def mol0 : Molecule := ⟨0, fun i => i.elim0, fun i => i.elim0⟩

/-- The repulsion of two spectators is integrable against `|w_l|²`. -/
theorem int_rep (w : ZState r n) (j k : Fin n) (hjk : j < k) (l : Lab r n) :
    Integrable fun z => cou (z j.succ.succ - z k.succ.succ) * ‖w.w l z‖ ^ 2 := by
  have h := zpot_integrable mol0 0 (T := fun _ => (0 : E3)) measurable_const w l
  refine h.mono' ?_ (ae_of_all _ fun z => ?_)
  · have hm : Measurable fun z : Pos (n + 2) => cou (z j.succ.succ - z k.succ.succ) :=
      measurable_cou.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
    exact hm.aestronglyMeasurable.mul (int_wl w l).aestronglyMeasurable
  have h1 : cou (z j.succ.succ - z k.succ.succ) ≤ zpot mol0 0 0 (z 1) (spec z) := by
    have e : zpot mol0 0 0 (z 1) (spec z)
        = (∑ a, (cou (z 1 - spec z a) + cou (z 1 - spec z a)))
          + ∑ a : Fin n, ∑ b : Fin n with a < b, 1 / ‖spec z a - spec z b‖ := by
      have : IsEmpty (Fin mol0.M) := Fin.isEmpty
      simp only [zpot, wpot, coulomb, nuclearRepulsion, npot, Finset.univ_eq_empty,
        Finset.sum_empty, Finset.sum_const_zero, sub_zero, neg_zero, zero_add, add_zero,
        one_div, smul_zero, add_zero, sub_zero]
    rw [e]
    refine le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun a _ => add_nonneg (cou_nonneg _) (cou_nonneg _)) ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun a => ∑ b : Fin n with a < b, 1 / ‖spec z a - spec z b‖)
      (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun b => 1 / ‖spec z j - spec z b‖)
      (fun b _ => by positivity) (by simpa using hjk)
  rw [Real.norm_of_nonneg (mul_nonneg (cou_nonneg _) (by positivity))]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The repulsion of two spectators is integrable against `|w|²`. -/
theorem int_rep' (w : ZState r n) (j k : Fin n) (hjk : j < k) :
    Integrable fun z => cou (z j.succ.succ - z k.succ.succ) * wsq w z := by
  have e : (fun z => cou (z j.succ.succ - z k.succ.succ) * wsq w z)
      = fun z => ∑ l, cou (z j.succ.succ - z k.succ.succ) * ‖w.w l z‖ ^ 2 := by
    funext z; rw [wsq, Finset.mul_sum]
  rw [e]
  exact integrable_finsetSum _ fun l _ => int_rep w j k hjk l

/-- A kernel that is bounded where it matters is integrable. -/
theorem int_cou_bdd (w : ZState r n) {A : Pos (n + 2) → E3} {lam : Pos (n + 2) → ℝ}
    (hA : Measurable A) (hl : Measurable lam) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z, wsq w z ≠ 0 → lam z ≠ 0 → δ ≤ ‖A z‖) :
    Integrable fun z => (if lam z = 0 then 0 else cou (A z)) * wsq w z := by
  have hm : Measurable fun z => if lam z = 0 then (0 : ℝ) else cou (A z) :=
    Measurable.ite (hl (measurableSet_singleton 0)) measurable_const (measurable_cou.comp hA)
  refine ((int_wsq w).const_mul (1 / δ)).mono'
    (hm.aestronglyMeasurable.mul (int_wsq w).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rcases eq_or_ne (wsq w z) 0 with h0 | h0
  · simp [h0]
  have h1 : |if lam z = 0 then (0 : ℝ) else cou (A z)| ≤ 1 / δ := by
    split_ifs with h2
    · simp [hδ.le]
    · rw [abs_of_nonneg (cou_nonneg _)]
      exact one_div_le_one_div_of_le hδ (h z h0 h2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wsq_nonneg w z)]
  exact mul_le_mul_of_nonneg_right h1 (wsq_nonneg w z)

section Pair

variable {ρ R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ} (A : PairSys ρ R C₁ K₀ ε u)

/-- The potential part of the form is integrable. -/
theorem int_pot {T : E3 → E3} (hT : Measurable T) (w : ZState r n) (l : Lab r n) :
    Integrable fun z => (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 := by
  simp only [add_mul]
  exact (zpot_integrable A.mol A.E hT w l).add ((int_wl w l).const_mul C₁)

/-- A change of the potential adds its integral to the form. -/
theorem q_shift {T T' : E3 → E3} (hT : Measurable T) (w : ZState r n)
    (F : Pos (n + 2) → ℝ) (hF : ∀ l, Integrable fun z => F z * ‖w.w l z‖ ^ 2)
    (h : ∀ z, wsq w z ≠ 0 → zpot A.mol A.E (T' (z 0)) (z 1) (spec z)
      = zpot A.mol A.E (T (z 0)) (z 1) (spec z) + F z) :
    A.q T' w = A.q T w + ∫ z, F z * wsq w z := by
  have h1 : ∀ l, ∫ z, (zpot A.mol A.E (T' (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2
      = (∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2)
        + ∫ z, F z * ‖w.w l z‖ ^ 2 := by
    intro l
    rw [← integral_add (int_pot A hT w l) (hF l)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rcases eq_or_ne (w.w l z) 0 with h0 | h0
    · simp [h0]
    have hw : wsq w z ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le (show 0 < ‖w.w l z‖ ^ 2 by positivity) ?_)
      exact Finset.single_le_sum (f := fun l => ‖w.w l z‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ l)
    rw [h z hw]
    ring
  unfold PairSys.q ZState.q
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, sum_int_wl w F hF]
  ring

/-- `0 ≤ nrm`. -/
theorem nrm_nonneg (w : ZState r n) : 0 ≤ w.nrm R := by
  unfold ZState.nrm
  refine Finset.sum_nonneg fun l _ => add_nonneg (Finset.sum_nonneg fun a _ => add_nonneg
    (integral_nonneg fun _ => by positivity) (Finset.sum_nonneg fun j _ =>
      integral_nonneg fun z => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (by positivity))) (integral_nonneg fun _ => by positivity)

/-- The form is nonnegative, and controls `nrm`. -/
theorem q_nonneg (hK : 0 < K₀) {T : E3 → E3} (hT : Measurable T) (w : ZState r n)
    (h : ∀ l z, w.w l z ≠ 0 → ‖T (z 0)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ) : 0 ≤ A.q T w := by
  have h1 : w.nrm R ≤ K₀ * A.q T w := A.pos T hT w h
  have h2 := nrm_nonneg (R := R) w
  exact nonneg_of_mul_nonneg_right (h2.trans h1) hK

end Pair

end Results.Wall.PD
