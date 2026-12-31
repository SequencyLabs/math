import Results.Exchange.Localise.Pair
import D69N.Route.Localisation
import D69N.Route.ResponsePropsAux

/-! Package B4: the localisation formula for `f ∈ H¹`, and what is needed of the cut-offs. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Loc

variable {n : ℕ} {A₀ b : ℝ} {C : Fin n → E3} {χ : Option (Fin n) → E3 → ℝ}

/-- A partition of unity with nonnegative functions about the points `C i`. -/
structure Part (A₀ b : ℝ) (C : Fin n → E3) (χ : Option (Fin n) → E3 → ℝ) : Prop
    extends IsPartition A₀ b C χ where
  nonneg : ∀ o x, 0 ≤ χ o x

/-- The functions of the partition are at most `1`. -/
theorem Part.le_one (h : Part A₀ b C χ) (o : Option (Fin n)) (x : E3) : χ o x ≤ 1 := by
  have h1 : χ o x ^ 2 ≤ 1 := by
    rw [← h.sum_sq x]
    exact Finset.single_le_sum (f := fun o => χ o x ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ o)
  nlinarith [h.nonneg o x]

/-- The weights are nonnegative. -/
theorem wt_nonneg (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (x : Pos n) :
    0 ≤ A4.wt χ lab x := Finset.prod_nonneg fun _ _ => h.nonneg _ _

/-- The weights are at most `1`. -/
theorem wt_le_one (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (x : Pos n) :
    A4.wt χ lab x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => h.nonneg _ _) fun _ _ => h.le_one _ _

/-- The bound for the derivatives of the partition. -/
theorem abs_fderiv_le (h : Part A₀ b C χ) (o : Option (Fin n)) (x : E3) (a : Fin 3) :
    |fderiv ℝ (χ o) x (EuclideanSpace.single a 1)| ≤ Real.sqrt (A₀ / b ^ 2) := by
  have h1 : ‖fderiv ℝ (χ o) x‖ ^ 2 ≤ A₀ / b ^ 2 :=
    (Finset.single_le_sum (f := fun o => ‖fderiv ℝ (χ o) x‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ o)).trans (h.grad_le x)
  have h2 := (fderiv ℝ (χ o) x).le_opNorm (EuclideanSpace.single a (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h2
  exact h2.trans (Real.le_sqrt_of_sq_le h1)

/-- The derivative of a weight. -/
theorem rd_wt (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (j : Fin n) (a : Fin 3)
    (x : Pos n) : rd (A4.wt χ lab) j a x = A4.dwt χ lab j a x := by
  have h1 := D69N.ResponseProps.partialDeriv_ofReal
    ((A4.contDiff_wt h.smooth lab).differentiable (by simp)) j a x
  rw [A4.partialDeriv_wt h.smooth lab j a x] at h1
  exact_mod_cast h1.symm

/-- The weights are multipliers of `H¹`. -/
theorem isMult_wt (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) : IsMult (A4.wt χ lab) where
  smooth := A4.contDiff_wt h.smooth lab
  bdd := ⟨1, fun x => by
    rw [abs_of_nonneg (wt_nonneg h lab x)]
    exact wt_le_one h lab x⟩
  bdd' := by
    refine ⟨∏ _l : Fin n, max 1 (Real.sqrt (A₀ / b ^ 2)), fun j a x => ?_⟩
    rw [rd_wt h, A4.dwt, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
    split
    · exact (abs_fderiv_le h _ _ _).trans (le_max_right _ _)
    · rw [abs_of_nonneg (h.nonneg _ _)]
      exact (h.le_one _ _).trans (le_max_left _ _)

/-- The branch `f_lab = ∏_j χ_{lab j}(x_j) f`. -/
def br (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (f : H1Fun n) : H1Fun n :=
  mulR (isMult_wt h lab) f

/-- The values of a branch. -/
theorem br_psi (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (f : H1Fun n) (x : Pos n) :
    (br h lab f).ψ x = (A4.wt χ lab x : ℂ) * f.ψ x := rfl

/-- The gradient of a branch. -/
theorem br_grad (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (f : H1Fun n) (j : Fin n)
    (a : Fin 3) (x : Pos n) : (br h lab f).grad j a x
      = (A4.wt χ lab x : ℂ) * f.grad j a x + (A4.dwt χ lab j a x : ℂ) * f.ψ x := by
  rw [← rd_wt h]
  rfl

/-- The density of a branch. -/
theorem br_norm_sq (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (f : H1Fun n) (x : Pos n) :
    ‖(br h lab f).ψ x‖ ^ 2 = A4.wt χ lab x ^ 2 * ‖f.ψ x‖ ^ 2 := by
  rw [br_psi, norm_ofReal_mul_sq]

/-- `|f|²` is integrable. -/
theorem integrable_sq (f : H1Fun n) : Integrable fun x => ‖f.ψ x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp

/-- The squares of the derivatives are integrable. -/
theorem integrable_grad_sq (f : H1Fun n) (j : Fin n) (a : Fin 3) :
    Integrable fun x => ‖f.grad j a x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (f.grad_memLp j a).aestronglyMeasurable).1 (f.grad_memLp j a)

/-- `‖f‖² = ∑_lab ‖f_lab‖²`. -/
theorem nSq_br (h : Part A₀ b C χ) (f : H1Fun n) : f.nSq = ∑ lab, (br h lab f).nSq := by
  simp only [H1Fun.nSq]
  rw [← integral_finsetSum _ fun lab _ => integrable_sq (br h lab f)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [br_norm_sq, ← Finset.sum_mul, A4.sum_wt_sq h.toIsPartition, one_mul]

/-- The localisation formula as a lower bound. -/
theorem sform_br (h : Part A₀ b C χ) (V : Pos n → ℝ) (f : H1Fun n)
    (hV : ∀ g : H1Fun n, Integrable fun x => V x * ‖g.ψ x‖ ^ 2) :
    (∑ lab, sform V (br h lab f)) - n * A₀ / (2 * b ^ 2) * f.nSq ≤ sform V f := by
  have hpot : ∫ x, V x * ‖f.ψ x‖ ^ 2 = ∑ lab, ∫ x, V x * ‖(br h lab f).ψ x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun lab _ => hV (br h lab f)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [br_norm_sq, ← Finset.mul_sum, ← Finset.sum_mul, A4.sum_wt_sq h.toIsPartition,
      one_mul]
  have key : ∀ j : Fin n, ∑ a, ∑ lab, ∫ x, ‖(br h lab f).grad j a x‖ ^ 2
      ≤ (∑ a, ∫ x, ‖f.grad j a x‖ ^ 2) + A₀ / b ^ 2 * f.nSq := by
    intro j
    have h1 : ∀ a, ∑ lab, ∫ x, ‖(br h lab f).grad j a x‖ ^ 2
        = ∫ x, ∑ lab, ‖(br h lab f).grad j a x‖ ^ 2 := fun a =>
      (integral_finsetSum _ fun lab _ => integrable_grad_sq _ j a).symm
    have h2 : ∀ a, Integrable fun x => ∑ lab, ‖(br h lab f).grad j a x‖ ^ 2 := fun a =>
      integrable_finsetSum _ fun lab _ => integrable_grad_sq _ j a
    simp only [h1]
    rw [← integral_finsetSum _ fun a _ => h2 a, H1Fun.nSq, ← integral_const_mul,
      ← integral_finsetSum _ fun a _ => integrable_grad_sq f j a,
      ← integral_add (integrable_finsetSum _ fun a _ => integrable_grad_sq f j a)
        ((integrable_sq f).const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun a _ => h2 a)
      ((integrable_finsetSum _ fun a _ => integrable_grad_sq f j a).add
        ((integrable_sq f).const_mul _)) fun x => ?_
    have h3 : ∀ a, ∑ lab, ‖(br h lab f).grad j a x‖ ^ 2 = ‖f.grad j a x‖ ^ 2
        + (∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2) * ‖f.ψ x‖ ^ 2 := fun a => by
      simp only [br_grad]
      exact A4.sum_norm_sq_comb h.toIsPartition j a x _ _
    have h4 : ∑ a, ∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2 ≤ A₀ / b ^ 2 := by
      rw [A4.sum_sum_apply_sq, debit]
      have := h.grad_le (x j)
      linarith
    simp only [h3, Finset.sum_add_distrib, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖f.ψ x‖)
    linarith
  have hkin : ∑ lab, ∑ j, ∑ a, ∫ x, ‖(br h lab f).grad j a x‖ ^ 2
      ≤ (∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2) + n * (A₀ / b ^ 2 * f.nSq) := by
    have e : ∑ lab, ∑ j, ∑ a, ∫ x, ‖(br h lab f).grad j a x‖ ^ 2
        = ∑ j, ∑ a, ∑ lab, ∫ x, ‖(br h lab f).grad j a x‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [e]
    refine (Finset.sum_le_sum fun j _ => key j).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [sform, Finset.sum_add_distrib, ← Finset.mul_sum, ← hpot]
  have e : (n : ℝ) * A₀ / (2 * b ^ 2) * f.nSq = 1 / 2 * (n * (A₀ / b ^ 2 * f.nSq)) := by ring
  rw [e]
  linarith

/-! ## The supports of the branches -/

/-- On the support of a branch an assigned electron is near its nucleus. -/
theorem near_of_wt (h : Part A₀ b C χ) {lab : Fin n → Option (Fin n)} {x : Pos n}
    (hx : A4.wt χ lab x ≠ 0) {j i : Fin n} (hj : lab j = some i) : ‖x j - C i‖ < b := by
  by_contra hc
  refine hx (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [hj]
  exact h.supp i (x j) (not_lt.1 hc)

/-- On the support of a branch an exterior electron is far from all nuclei. -/
theorem far_of_wt (h : Part A₀ b C χ) {lab : Fin n → Option (Fin n)} {x : Pos n}
    (hx : A4.wt χ lab x ≠ 0) {j : Fin n} (hj : lab j = none) (i : Fin n) :
    b / 2 < ‖x j - C i‖ := by
  by_contra hc
  refine hx (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [hj]
  have h1 : χ (some i) (x j) = 1 := h.one i (x j) (not_lt.1 hc)
  have h2 := h.sum_sq (x j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (some i)), h1] at h2
  have h3 : ∑ o ∈ Finset.univ.erase (some i), χ o (x j) ^ 2 = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h3 none
    (Finset.mem_erase.2 ⟨by simp, Finset.mem_univ _⟩)
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

/-- The weight of a bijection is `1` near its configuration. -/
theorem one_sub_wt_sq (h : Part A₀ b C χ) (hb : 0 < b) (q : Fin n → Fin n) (x : Pos n) :
    (1 - A4.wt χ (fun j => some (q j)) x) ^ 2 ≤ ∑ j, 4 / b ^ 2 * ‖x j - C (q j)‖ ^ 2 := by
  have h0 := wt_nonneg h (fun j => some (q j)) x
  have h1 := wt_le_one h (fun j => some (q j)) x
  by_cases hc : ∀ j, ‖x j - C (q j)‖ ≤ b / 2
  · have h2 : A4.wt χ (fun j => some (q j)) x = 1 :=
      Finset.prod_eq_one fun j _ => h.one _ _ (hc j)
    rw [h2, sub_self, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun j _ => by positivity
  · obtain ⟨j, hj⟩ := not_forall.1 hc
    have h2 : (1 : ℝ) ≤ 4 / b ^ 2 * ‖x j - C (q j)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [not_le.1 hj]
    have h3 : (1 - A4.wt χ (fun j => some (q j)) x) ^ 2 ≤ 1 := by nlinarith
    exact h3.trans (h2.trans (Finset.single_le_sum
      (f := fun j => 4 / b ^ 2 * ‖x j - C (q j)‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)))

/-- `∫ U² |x_j - C j|² = 3`. -/
theorem Uprod_moment (C : Fin n → E3) (j : Fin n) :
    Integrable (fun x : Pos n => Uprod C x ^ 2 * ‖x j - C j‖ ^ 2) ∧
      ∫ x : Pos n, Uprod C x ^ 2 * ‖x j - C j‖ ^ 2 = 3 := by
  obtain ⟨m1, m2⟩ := moment_two
  have h3 : Integrable fun y : E3 => hyd y ^ 2 := integrable_of_integral_eq_one integral_hyd_sq
  let g : Fin n → E3 → ℝ := fun l y => if l = j then ‖y‖ ^ 2 * hyd y ^ 2 else hyd y ^ 2
  have hg : ∀ l, Integrable (g l) := fun l => by
    by_cases h : l = j
    · simpa only [g, ite_eq_left h] using m1
    · simpa only [g, ite_eq_right h] using h3
  have hgi : ∀ l, ∫ y, g l y = if l = j then 3 else 1 := fun l => by
    by_cases h : l = j
    · simp only [g, ite_eq_left h, m2]
    · simp only [g, ite_eq_right h, integral_hyd_sq]
  have e : (fun x : Pos n => Uprod C x ^ 2 * ‖x j - C j‖ ^ 2)
      = fun x => (fun y : Pos n => ∏ l, g l (y l)) (x - C) := by
    funext x
    have h1 : ∀ l, g l (x l - C l) = hyd (x l - C l) ^ 2
        * (if l = j then ‖x j - C j‖ ^ 2 else 1) := fun l => by
      by_cases h : l = j
      · subst h
        simp only [g, ite_true]
        ring
      · simp only [g, ite_eq_right h, mul_one]
    simp only [Pi.sub_apply, h1, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, Uprod, Finset.prod_pow]
  have hint : Integrable fun y : Pos n => ∏ l, g l (y l) :=
    Integrable.fintype_prod (μ := fun _ => volume) hg
  rw [e]
  refine ⟨hint.comp_sub_right C, ?_⟩
  rw [integral_sub_right_eq_self (fun y : Pos n => ∏ l, g l (y l)) C,
    integral_fintype_prod_volume_eq_prod]
  simp only [hgi, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- `U` is nonnegative. -/
theorem Uprod_nonneg (C : Fin n → E3) (x : Pos n) : 0 ≤ Uprod C x :=
  Finset.prod_nonneg fun i _ => by unfold hyd; positivity

/-- The overlap of a branch with `U` is nearly that of `f`. -/
theorem ovl_br (h : Part A₀ b C χ) (hb : 0 < b) (q : Equiv.Perm (Fin n)) (f u : H1Fun n)
    (hu : ∀ x, u.ψ x = (Uprod (C ∘ q) x : ℂ)) :
    ‖∫ x, (Uprod (C ∘ q) x : ℂ) * (br h (fun j => some (q j)) f).ψ x‖ ^ 2
      ≤ 2 * ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2 + 24 * n / b ^ 2 * f.nSq := by
  set lab : Fin n → Option (Fin n) := fun j => some (q j) with hlab
  set U : Pos n → ℝ := Uprod (C ∘ q) with hU
  set w : Pos n → ℝ := A4.wt χ lab with hw
  have hUc : Continuous U := by
    rw [hU]
    unfold Uprod hyd
    fun_prop
  have hwc : Continuous w := (A4.contDiff_wt h.smooth lab).continuous
  have hUm : MemLp (fun x => (U x : ℂ)) 2 volume := by
    have e : u.ψ = fun x => (U x : ℂ) := funext hu
    rw [← e]
    exact u.ψ_memLp
  have hUf : Integrable fun x => (U x : ℂ) * f.ψ x := hUm.integrable_mul f.ψ_memLp
  set g : Pos n → ℝ := fun x => (1 - w x) * U x with hg
  have hgm : MemLp (fun x => (g x : ℂ)) 2 volume := by
    refine hUm.of_le (Complex.continuous_ofReal.comp
      ((continuous_const.sub hwc).mul hUc)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Complex.norm_real, Complex.norm_real, hg]
    simp only [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have h0 : 0 ≤ w x := wt_nonneg h lab x
    have h1 : w x ≤ 1 := wt_le_one h lab x
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have hgf : Integrable fun x => (g x : ℂ) * f.ψ x := hgm.integrable_mul f.ψ_memLp
  have hsplit : ∫ x, (U x : ℂ) * (br h lab f).ψ x
      = (∫ x, (U x : ℂ) * f.ψ x) - ∫ x, (g x : ℂ) * f.ψ x := by
    rw [← integral_sub hUf hgf]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [br_psi, hg, hw]
    push_cast
    ring
  have hg2 : ∫ x, g x ^ 2 ≤ 12 * n / b ^ 2 := by
    have hm : ∀ j, Integrable fun x : Pos n => U x ^ 2 * ‖x j - C (q j)‖ ^ 2 :=
      fun j => (Uprod_moment (C ∘ q) j).1
    have hm' : ∀ j, ∫ x : Pos n, U x ^ 2 * ‖x j - C (q j)‖ ^ 2 = 3 :=
      fun j => (Uprod_moment (C ∘ q) j).2
    have hd : Integrable fun x : Pos n => ∑ j, 4 / b ^ 2 * (U x ^ 2 * ‖x j - C (q j)‖ ^ 2) :=
      integrable_finsetSum _ fun j _ => (hm j).const_mul _
    have h1 : ∫ x, g x ^ 2 ≤ ∫ x : Pos n, ∑ j, 4 / b ^ 2 * (U x ^ 2 * ‖x j - C (q j)‖ ^ 2) := by
      refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) hd (.of_forall fun x => ?_)
      have h2 := mul_le_mul_of_nonneg_right (one_sub_wt_sq h hb q x) (sq_nonneg (U x))
      simp only [hg, hw, mul_pow]
      refine h2.trans_eq ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine h1.trans_eq ?_
    rw [integral_finsetSum _ fun j _ => (hm j).const_mul _]
    simp only [integral_const_mul, hm', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hcs : ‖∫ x, (g x : ℂ) * f.ψ x‖ ^ 2 ≤ 12 * n / b ^ 2 * f.nSq := by
    have h1 : inner ℂ (hgm.toLp _) (f.ψ_memLp.toLp f.ψ) = ∫ x, (g x : ℂ) * f.ψ x := by
      rw [inner_toLp hgm f.ψ_memLp]
      simp only [Complex.conj_ofReal]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (hgm.toLp _) (f.ψ_memLp.toLp f.ψ)
    rw [h1] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, norm_toLp_sq, norm_toLp_sq] at h3
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hg2 (ScalarSpace.nSq_nonneg f))
  rw [hsplit]
  have h1 := norm_sub_le (∫ x, (U x : ℂ) * f.ψ x) (∫ x, (g x : ℂ) * f.ψ x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have e : 24 * (n : ℝ) / b ^ 2 * f.nSq = 2 * (12 * n / b ^ 2 * f.nSq) := by ring
  rw [e]
  nlinarith [sq_nonneg (‖∫ x, (U x : ℂ) * f.ψ x‖ - ‖∫ x, (g x : ℂ) * f.ψ x‖)]

/-- The partition with radius `b` about points at distance `≥ 4b`, with an absolute constant. -/
theorem exists_part : ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (n : ℕ) (C : Fin n → E3) (b : ℝ), 0 < b →
    (∀ i l, i ≠ l → 4 * b ≤ ‖C i - C l‖) → ∃ χ, Part A₀ b C χ := by
  obtain ⟨A₀, ζ, hA, h⟩ := A4.exists_partition
  refine ⟨A₀, hA, fun n C b hb hC => ?_⟩
  obtain ⟨χ, h1, -, h3⟩ := h n C b hb hC
  exact ⟨χ, h1, h3⟩

end Results.Exchange.Loc
