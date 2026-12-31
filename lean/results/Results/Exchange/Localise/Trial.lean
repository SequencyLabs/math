import Results.Exchange.Localise.Branch
import D69N.Route.DimerUnitAux

/-! Package B4: the two trial functions, `U` and its normalised cut-off. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Loc

variable {n : ℕ} {a b A₀ : ℝ} {C : Fin n → E3} {χ : Option (Fin n) → E3 → ℝ}

/-- The cut-off loses little of the norm of `U`. -/
theorem cut_norm (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hB : Big a b) (u : H1Fun n)
    (huψ : ∀ x, u.ψ x = (Uprod C x : ℂ)) (hun : u.nSq = 1) :
    1 - 12 * n / b ^ 2 ≤ (br h (fun j => some j) u).nSq ∧
      1 / 2 ≤ (br h (fun j => some j) u).nSq := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  set lab : Fin n → Option (Fin n) := fun j => some j with hlab
  set g := br h lab u with hg
  have husq : ∀ x, ‖u.ψ x‖ ^ 2 = Uprod C x ^ 2 := fun x => by
    rw [huψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hU : Integrable fun x => Uprod C x ^ 2 := by
    have h1 := integrable_sq u
    simpa only [husq] using h1
  have hU1 : ∫ x, Uprod C x ^ 2 = 1 := by
    simpa only [H1Fun.nSq, husq] using hun
  have hm : ∀ j, Integrable fun x : Pos n => Uprod C x ^ 2 * ‖x j - C j‖ ^ 2 :=
    fun j => (Uprod_moment C j).1
  have hd : Integrable fun x : Pos n => ∑ j, 4 / b ^ 2 * (Uprod C x ^ 2 * ‖x j - C j‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => (hm j).const_mul _
  have h1 : ∫ x : Pos n, (Uprod C x ^ 2
      - ∑ j, 4 / b ^ 2 * (Uprod C x ^ 2 * ‖x j - C j‖ ^ 2)) ≤ g.nSq := by
    refine integral_mono (hU.sub hd) (integrable_sq g) fun x => ?_
    change Uprod C x ^ 2 - ∑ j, 4 / b ^ 2 * (Uprod C x ^ 2 * ‖x j - C j‖ ^ 2) ≤ ‖g.ψ x‖ ^ 2
    rw [hg, br_norm_sq, husq]
    have h2 := one_sub_wt_sq h hb (fun j => j) x
    have h3 := wt_le_one h lab x
    have h4 := wt_nonneg h lab x
    have h5 : 1 - A4.wt χ lab x ^ 2 ≤ ∑ j, 4 / b ^ 2 * ‖x j - C j‖ ^ 2 := by
      by_cases hc : ∀ j, ‖x j - C j‖ ≤ b / 2
      · have h6 : A4.wt χ lab x = 1 := Finset.prod_eq_one fun j _ => h.one _ _ (hc j)
        rw [h6, one_pow, sub_self]
        exact Finset.sum_nonneg fun j _ => by positivity
      · obtain ⟨j, hj⟩ := not_forall.1 hc
        have h6 : (1 : ℝ) ≤ 4 / b ^ 2 * ‖x j - C j‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [not_le.1 hj]
        have h7 : 1 - A4.wt χ lab x ^ 2 ≤ 1 := by linarith [sq_nonneg (A4.wt χ lab x)]
        exact h7.trans (h6.trans (Finset.single_le_sum
          (f := fun j => 4 / b ^ 2 * ‖x j - C j‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ j)))
    have h8 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (Uprod C x))
    have e : ∑ j, 4 / b ^ 2 * (Uprod C x ^ 2 * ‖x j - C j‖ ^ 2)
        = (∑ j, 4 / b ^ 2 * ‖x j - C j‖ ^ 2) * Uprod C x ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith
  rw [integral_sub hU hd, integral_finsetSum _ fun j _ => (hm j).const_mul _, hU1] at h1
  simp only [integral_const_mul, (Uprod_moment C _).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  have e : (n : ℝ) * (4 / b ^ 2 * 3) = 12 * n / b ^ 2 := by ring
  have h9 : 12 * (n : ℝ) / b ^ 2 ≤ 1 / 2 := by
    have hbb : 200 * 200 ≤ b ^ 2 := by
      rw [sq]
      exact mul_le_mul hB.b_ge hB.b_ge (by norm_num) hb.le
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- The localisation error of a branch against the atoms. -/
def debitOf (χ : Option (Fin n) → E3 → ℝ) (lab : Fin n → Option (Fin n)) (u : H1Fun n) : ℝ :=
  1 / 2 * ∑ j, ∑ a, ∫ x, rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2

/-- The localisation error is nonnegative. -/
theorem debitOf_nonneg (lab : Fin n → Option (Fin n)) (u : H1Fun n) : 0 ≤ debitOf χ lab u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `form(χ_lab U) = debit` for the atoms. -/
theorem atoms_br (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (u : H1Fun n)
    (huw : WeakEq (atomsPot C) u fun _ => 0) :
    sform (atomsPot C) (br h lab u) = debitOf χ lab u := by
  have h1 := sform_mulR (C := fun i => {C i}) (R := ∅) (c := n / 2) (w := u) (G := fun _ => 0)
    (MemLp.zero' (p := 2)) huw (isMult_wt h lab)
  simp only [mul_zero, integral_zero, Complex.zero_re, zero_add] at h1
  exact h1

/-- The total localisation error. -/
theorem sum_debitOf (h : Part A₀ b C χ) (u : H1Fun n) (hun : u.nSq = 1) :
    ∑ lab, debitOf χ lab u ≤ n * A₀ / (2 * b ^ 2) := by
  have h2 : ∀ j, ∑ lab, ∑ a, ∫ x, rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2 ≤ A₀ / b ^ 2 := by
    intro j
    have hi : ∀ lab a, Integrable fun x => rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2 :=
      fun lab a => by
        have h3 := memLp_bdd_mul ((isMult_wt h lab).continuous_rd j a)
          ((isMult_wt h lab).bdd'.imp fun _ h => h j a) u.ψ_memLp
        have h4 := (memLp_two_iff_integrable_sq_norm h3.aestronglyMeasurable).1 h3
        simpa only [norm_ofReal_mul_sq] using h4
    have hi' : ∀ lab, Integrable fun x => ∑ a, rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2 :=
      fun lab => integrable_finsetSum _ fun a _ => hi lab a
    have e : ∑ lab, ∑ a, ∫ x, rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2
        = ∫ x, ∑ lab, ∑ a, rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2 := by
      rw [integral_finsetSum _ fun lab _ => hi' lab]
      exact Finset.sum_congr rfl fun lab _ => (integral_finsetSum _ fun a _ => hi lab a).symm
    have h5 : ∫ x, ∑ lab, ∑ a, rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2
        ≤ ∫ x, A₀ / b ^ 2 * ‖u.ψ x‖ ^ 2 := by
      refine integral_mono (integrable_finsetSum _ fun lab _ => hi' lab)
        ((integrable_sq u).const_mul _) fun x => ?_
      change ∑ lab, ∑ a, rd (A4.wt χ lab) j a x ^ 2 * ‖u.ψ x‖ ^ 2 ≤ A₀ / b ^ 2 * ‖u.ψ x‖ ^ 2
      simp only [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Finset.sum_comm]
      simp only [rd_wt h, A4.sum_dwt_sq h.toIsPartition]
      rw [A4.sum_sum_apply_sq, debit]
      have := h.grad_le (x j)
      linarith
    rw [e]
    rw [integral_const_mul] at h5
    have h7 : ∫ x, ‖u.ψ x‖ ^ 2 = 1 := hun
    rwa [h7, mul_one] at h5
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have e : (n : ℝ) * A₀ / (2 * b ^ 2) = 1 / 2 * (n * (A₀ / b ^ 2)) := by ring
  unfold debitOf
  rw [← Finset.mul_sum, Finset.sum_comm, e]
  linarith

/-! ## The trial function -/

/-- The cut-off product of hydrogen functions has energy at most `-n/2 + O(b⁻²)`. -/
theorem trial (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hA : 0 ≤ A₀) (hC : Equi a C)
    (hB : Big a b) : ∃ v : H1Fun n, v.nSq = 1 ∧
      sform (pot1 C a) v ≤ -(n / 2) + (45 + 3 * A₀) / b ^ 2 := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨u, huψ, hun, huw, -⟩ := atoms hn C
  set lab : Fin n → Option (Fin n) := fun j => some j with hlab
  set g := br h lab u with hg
  -- the energy of the atoms
  have hE : sform (atomsPot C) g ≤ n * A₀ / (2 * b ^ 2) := by
    rw [hg, atoms_br h lab u huw]
    exact (Finset.single_le_sum (f := fun lab => debitOf χ lab u)
      (fun lab _ => debitOf_nonneg lab u) (Finset.mem_univ lab)).trans (sum_debitOf h u hun)
  -- the norm
  have hnorm : 1 / 2 ≤ g.nSq := (cut_norm hn h hB u huψ hun).2
  -- the penalised form on the support
  have hmono := br_mono h lab u (atomsPot C) (pot1 C a) (n / 2 - 5 * (n : ℝ) ^ 2 * (b / a ^ 2))
    (integrable_atoms C _) (integrable_pot1 C a _) fun x hx => by
      have hx' : ∀ j, ‖x j - C j‖ < b := fun j => near_of_wt h hx rfl
      have h1 := pot_le_perm hC hb hB.ab 1 (x := x) hx'
      have h2 : pen C a x = 0 := by
        unfold pen
        refine ite_eq_right fun ⟨q, hq, hN⟩ => hq (Equiv.ext fun i => ?_)
        by_contra hne
        have h3 : ‖C (q i) - C i‖ = a := hC _ _ hne
        have h4 := norm_sub_le_norm_sub_add_norm_sub (C (q i)) (x i) (C i)
        rw [norm_sub_rev (C (q i)) (x i), h3] at h4
        linarith [hN i, hx' i, hB.ab]
      simp only [Equiv.Perm.one_apply] at h1
      simp only [pot1, h2, atomsPot_eq]
      linarith
  change sform (pot1 C a) g + _ * g.nSq ≤ sform (atomsPot C) g at hmono
  have hg0 : 0 < g.nSq := by linarith
  have hE5 : 5 * (n : ℝ) ^ 2 * (b / a ^ 2) ≤ 45 / b ^ 2 := by
    rw [hB.ba, mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hmain : sform (pot1 C a) g ≤ (-(n / 2) + (45 + 3 * A₀) / b ^ 2) * g.nSq := by
    have h1 := mul_le_mul_of_nonneg_right hE5 hg0.le
    have h2 : (n : ℝ) * A₀ / (2 * b ^ 2) ≤ 3 * A₀ / b ^ 2 * g.nSq := by
      have h3 : (n : ℝ) * A₀ / (2 * b ^ 2) ≤ 3 * A₀ / b ^ 2 * (1 / 2) := by
        have e : (n : ℝ) * A₀ / (2 * b ^ 2) = (n * A₀) / b ^ 2 * (1 / 2) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn3 hA) (sq_nonneg b))
          (by norm_num)
      exact h3.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    have e : (-((n : ℝ) / 2) + (45 + 3 * A₀) / b ^ 2) * g.nSq
        = -((n : ℝ) / 2) * g.nSq + 45 / b ^ 2 * g.nSq + 3 * A₀ / b ^ 2 * g.nSq := by ring
    rw [e]
    linarith
  set s : ℝ := (Real.sqrt g.nSq)⁻¹ with hs
  have hs2 : ‖(s : ℂ)‖ ^ 2 = g.nSq⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hs, inv_pow, Real.sq_sqrt hg0.le]
  refine ⟨C3.scale (s : ℂ) g, ?_, ?_⟩
  · rw [C3.nSq_scale, hs2, inv_mul_cancel₀ hg0.ne']
  · rw [C3.sform_scale, hs2, inv_mul_le_iff₀ hg0, mul_comm]
    exact hmain

/-- The error of the potential of `H₁` against the atoms. -/
def err (C : Fin n → E3) (a : ℝ) (x : Pos n) : ℝ := pot1 C a x - atomsPot C x + n / 2

/-- `err |g|²` is integrable. -/
theorem integrable_err (C : Fin n → E3) (a : ℝ) (g : H1Fun n) :
    Integrable fun x => err C a x * ‖g.ψ x‖ ^ 2 := by
  have h : (fun x => err C a x * ‖g.ψ x‖ ^ 2) = fun x => (pot1 C a x * ‖g.ψ x‖ ^ 2
      - atomsPot C x * ‖g.ψ x‖ ^ 2) + n / 2 * ‖g.ψ x‖ ^ 2 := by
    funext x
    unfold err
    ring
  rw [h]
  exact ((integrable_pot1 C a g).sub (integrable_atoms C g)).add ((integrable_sq g).const_mul _)

/-- Away from the nuclei the error is at most the repulsion of the electrons and `1`. -/
theorem err_le (ha : 0 < a) (hC : Equi a C) (ha6 : (n : ℝ) * (n - 1) / (2 * a) ≤ 3 / 4)
    (x : Pos n) : err C a x ≤ ScalarSpace.repul (allPairs n) x + 1 := by
  have h1 : ∑ j, 1 / ‖x j - C j‖ ≤ ∑ j, ∑ i, 1 / ‖x j - C i‖ :=
    Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun i => 1 / ‖x j - C i‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : pen C a x ≤ 1 / 4 := by
    unfold pen
    split_ifs <;> norm_num
  simp only [err, pot1, atomsPot_eq, pot_eq ha hC, ScalarSpace.repul]
  linarith

/-- The kinetic energy of a branch of `U`. -/
theorem kin_br (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (u : H1Fun n)
    (huw : WeakEq (atomsPot C) u fun _ => 0) :
    ScalarSpace.kin (br h lab u) ≤ 4 * debitOf χ lab u + 2 * n * (br h lab u).nSq := by
  have h1 := atoms_br h lab u huw
  set g := br h lab u
  have hA : ∀ j, Integrable fun x : Pos n => 1 / ‖x j - C j‖ * ‖g.ψ x‖ ^ 2 := fun j =>
    (ScalarSpace.isWeight_attraction j (C j)).integrable g
  have hS : Integrable fun x : Pos n => ∑ j, 1 / ‖x j - C j‖ * ‖g.ψ x‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => hA j
  have hN := integrable_sq g
  have hpot : ∫ x, atomsPot C x * ‖g.ψ x‖ ^ 2
      = -(∑ j, ∫ x : Pos n, 1 / ‖x j - C j‖ * ‖g.ψ x‖ ^ 2) + n / 2 * g.nSq := by
    have e : (fun x => atomsPot C x * ‖g.ψ x‖ ^ 2) = fun x =>
        -(∑ j, 1 / ‖x j - C j‖ * ‖g.ψ x‖ ^ 2) + n / 2 * ‖g.ψ x‖ ^ 2 := by
      funext x
      rw [atomsPot_eq, add_mul, neg_mul, Finset.sum_mul]
    have i3 : Integrable fun x : Pos n => -(∑ j, 1 / ‖x j - C j‖ * ‖g.ψ x‖ ^ 2) := hS.neg
    rw [e, integral_add i3 (hN.const_mul _), integral_neg, integral_const_mul,
      integral_finsetSum _ fun j _ => hA j]
    rfl
  have hj : ∀ j, ∫ x : Pos n, 1 / ‖x j - C j‖ * ‖g.ψ x‖ ^ 2
      ≤ ScalarSpace.kinOf g j / 4 + g.nSq := fun j => by
    refine (ScalarSpace.attraction_le g j (C j)).2.trans ?_
    have h2 := Real.sq_sqrt (ScalarSpace.nSq_nonneg g)
    have h3 := Real.sq_sqrt (ScalarSpace.kinOf_nonneg g j)
    nlinarith [sq_nonneg (Real.sqrt g.nSq - Real.sqrt (ScalarSpace.kinOf g j) / 2)]
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : sform (atomsPot C) g
      = 1 / 2 * ScalarSpace.kin g + ∫ x, atomsPot C x * ‖g.ψ x‖ ^ 2 := rfl
  have h6 : ∑ j, ScalarSpace.kinOf g j = ScalarSpace.kin g := rfl
  rw [h5, hpot] at h1
  rw [h6] at h4
  have h7 : 0 ≤ (n : ℝ) * g.nSq := mul_nonneg (Nat.cast_nonneg n) (ScalarSpace.nSq_nonneg g)
  linarith

/-- The product `U` of hydrogen functions, not cut off, has energy at most `-n/2 + O(b⁻²)`. -/
theorem U_energy (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hA : 0 ≤ A₀) (hC : Equi a C)
    (hB : Big a b) {K : ℝ} (hK : 0 ≤ K) (hrep : ∀ g : H1Fun n,
      ∫ x, ScalarSpace.repul (allPairs n) x * ‖g.ψ x‖ ^ 2 ≤ K * (g.nSq + ScalarSpace.kin g))
    (u : H1Fun n) (huψ : ∀ x, u.ψ x = (Uprod C x : ℂ)) (hun : u.nSq = 1)
    (huw : WeakEq (atomsPot C) u fun _ => 0) :
    sform (pot1 C a) u ≤ -(n / 2) + (81 + K * (252 + 6 * A₀)) / b ^ 2 := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have ha : 0 < a := by linarith [hB.ab]
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb2 : (0 : ℝ) < b ^ 2 := by positivity
  -- the atoms have energy zero
  have hzero : sform (atomsPot C) u = 0 := by
    have h1 : IsMult fun _ : Pos n => (1 : ℝ) :=
      ⟨contDiff_const, ⟨1, fun _ => by simp⟩, ⟨0, fun _ _ _ => by simp [rd]⟩⟩
    have h2 := sform_mulR (C := fun i => {C i}) (R := ∅) (c := n / 2) (w := u) (G := fun _ => 0)
      (MemLp.zero' (p := 2)) huw h1
    have h3 : sform (atomsPot C) (mulR h1 u) = sform (atomsPot C) u := by
      simp [sform, mulR, rd]
    rw [← h3]
    refine h2.trans ?_
    simp [rd]
  have hsplit : sform (pot1 C a) u = -(n / 2) + ∫ x, err C a x * ‖u.ψ x‖ ^ 2 := by
    have e : (fun x => err C a x * ‖u.ψ x‖ ^ 2) = fun x => (pot1 C a x * ‖u.ψ x‖ ^ 2
        - atomsPot C x * ‖u.ψ x‖ ^ 2) + n / 2 * ‖u.ψ x‖ ^ 2 := by
      funext x
      unfold err
      ring
    have i1 : Integrable fun x => pot1 C a x * ‖u.ψ x‖ ^ 2 - atomsPot C x * ‖u.ψ x‖ ^ 2 :=
      (integrable_pot1 C a u).sub (integrable_atoms C u)
    have h1 : ∫ x, ‖u.ψ x‖ ^ 2 = 1 := hun
    rw [e, integral_add i1 ((integrable_sq u).const_mul _),
      integral_sub (integrable_pot1 C a u) (integrable_atoms C u), integral_const_mul, h1]
    simp only [sform] at hzero ⊢
    linarith
  have hbr : ∫ x, err C a x * ‖u.ψ x‖ ^ 2
      = ∑ lab, ∫ x, err C a x * ‖(br h lab u).ψ x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun lab _ => integrable_err C a (br h lab u)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [br_norm_sq, ← Finset.mul_sum, ← Finset.sum_mul, A4.sum_wt_sq h.toIsPartition,
      one_mul]
  set lab0 : Fin n → Option (Fin n) := fun j => some j with hlab
  -- the branch near the nuclei
  have hnear : ∫ x, err C a x * ‖(br h lab0 u).ψ x‖ ^ 2 ≤ 45 / b ^ 2 * (br h lab0 u).nSq := by
    rw [H1Fun.nSq, ← integral_const_mul]
    refine integral_mono (integrable_err C a _) ((integrable_sq _).const_mul _) fun x => ?_
    change err C a x * _ ≤ 45 / b ^ 2 * _
    by_cases hx : A4.wt χ lab0 x = 0
    · simp [br_psi, hx]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hx' : ∀ j, ‖x j - C j‖ < b := fun j => near_of_wt h hx rfl
    have h1 := pot_le_perm hC hb hB.ab 1 (x := x) hx'
    have h2 : pen C a x = 0 := by
      unfold pen
      refine ite_eq_right fun ⟨q, hq, hN⟩ => hq (Equiv.ext fun i => ?_)
      by_contra hne
      have h3 : ‖C (q i) - C i‖ = a := hC _ _ hne
      have h4 := norm_sub_le_norm_sub_add_norm_sub (C (q i)) (x i) (C i)
      rw [norm_sub_rev (C (q i)) (x i), h3] at h4
      linarith [hN i, hx' i, hB.ab]
    have hE5 : 5 * (n : ℝ) ^ 2 * (b / a ^ 2) ≤ 45 / b ^ 2 := by
      rw [hB.ba, mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    simp only [Equiv.Perm.one_apply] at h1
    simp only [err, pot1, h2, atomsPot_eq]
    linarith
  -- the other branches
  have ha6 : (n : ℝ) * (n - 1) / (2 * a) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (n : ℝ) * (n - 1) ≤ 6 := by
      rcases hn with rfl | rfl <;> norm_num
    linarith [hB.ab, hB.b_ge]
  have hfar : ∀ lab, ∫ x, err C a x * ‖(br h lab u).ψ x‖ ^ 2
      ≤ K * ((br h lab u).nSq + ScalarSpace.kin (br h lab u)) + (br h lab u).nSq := by
    intro lab
    set g := br h lab u
    have hR := (ScalarSpace.isWeight_repul (allPairs n)).integrable g
    have h1 : ∫ x, err C a x * ‖g.ψ x‖ ^ 2
        ≤ ∫ x, (ScalarSpace.repul (allPairs n) x * ‖g.ψ x‖ ^ 2 + ‖g.ψ x‖ ^ 2) := by
      refine integral_mono (integrable_err C a g) (hR.add (integrable_sq g)) fun x => ?_
      change err C a x * _ ≤ ScalarSpace.repul (allPairs n) x * ‖g.ψ x‖ ^ 2 + ‖g.ψ x‖ ^ 2
      have h2 := mul_le_mul_of_nonneg_right (err_le ha hC ha6 x) (sq_nonneg ‖g.ψ x‖)
      linarith
    rw [integral_add hR (integrable_sq g)] at h1
    have h3 := hrep g
    change _ ≤ _ + g.nSq at h1
    linarith
  -- sum
  have hN : ∑ lab ∈ Finset.univ.erase lab0, (br h lab u).nSq ≤ 36 / b ^ 2 := by
    have h1 := nSq_br h u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lab0), hun] at h1
    have h2 := (cut_norm hn h hB u huψ hun).1
    have h3 : 12 * (n : ℝ) / b ^ 2 ≤ 36 / b ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hb2.le
    change 1 - _ ≤ (br h lab0 u).nSq at h2
    linarith
  have hKin : ∑ lab ∈ Finset.univ.erase lab0, ScalarSpace.kin (br h lab u)
      ≤ (6 * A₀ + 216) / b ^ 2 := by
    have h1 := Finset.sum_le_sum fun lab (_ : lab ∈ Finset.univ.erase lab0) =>
      kin_br h lab u huw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : ∑ lab ∈ Finset.univ.erase lab0, debitOf χ lab u ≤ n * A₀ / (2 * b ^ 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun lab _ _ =>
        debitOf_nonneg lab u).trans (sum_debitOf h u hun)
    have h3 : (n : ℝ) * A₀ / (2 * b ^ 2) ≤ 3 / 2 * A₀ / b ^ 2 := by
      have e : (n : ℝ) * A₀ / (2 * b ^ 2) = (n * A₀ / 2) / b ^ 2 := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by nlinarith) hb2.le
    have h4 : 2 * (n : ℝ) * ∑ lab ∈ Finset.univ.erase lab0, (br h lab u).nSq
        ≤ 6 * (36 / b ^ 2) :=
      mul_le_mul (by linarith) hN (Finset.sum_nonneg fun _ _ => ScalarSpace.nSq_nonneg _)
        (by norm_num)
    have e : (6 * A₀ + 216) / b ^ 2 = 4 * (3 / 2 * A₀ / b ^ 2) + 6 * (36 / b ^ 2) := by ring
    rw [e]
    linarith
  have hn1 : (br h lab0 u).nSq ≤ 1 := by
    have h1 := nSq_br h u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lab0), hun] at h1
    have h2 : 0 ≤ ∑ lab ∈ Finset.univ.erase lab0, (br h lab u).nSq :=
      Finset.sum_nonneg fun _ _ => ScalarSpace.nSq_nonneg _
    linarith
  have hsum := Finset.sum_le_sum fun lab (_ : lab ∈ Finset.univ.erase lab0) => hfar lab
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have h5 : K * (∑ lab ∈ Finset.univ.erase lab0, (br h lab u).nSq
        + ∑ lab ∈ Finset.univ.erase lab0, ScalarSpace.kin (br h lab u))
      ≤ K * (36 / b ^ 2 + (6 * A₀ + 216) / b ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hN hKin) hK
  have h6 : 45 / b ^ 2 * (br h lab0 u).nSq ≤ 45 / b ^ 2 :=
    mul_le_of_le_one_right (by positivity) hn1
  have e : (81 + K * (252 + 6 * A₀)) / b ^ 2
      = 45 / b ^ 2 + (K * (36 / b ^ 2 + (6 * A₀ + 216) / b ^ 2) + 36 / b ^ 2) := by ring
  rw [hsplit, hbr, ← Finset.add_sum_erase _ _ (Finset.mem_univ lab0), e]
  linarith

end Results.Exchange.Loc
