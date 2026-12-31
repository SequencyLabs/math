import Results.Exchange.Localise.Potential

/-! Package B4: the lower bounds branch by branch and for all of `f`; the parameters. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange

namespace Loc

variable {n : ℕ} {a b A₀ : ℝ} {C : Fin n → E3} {χ : Option (Fin n) → E3 → ℝ}

/-! ## The potentials in the forms -/

/-- The penalty is nonnegative. -/
theorem pen_nonneg (C : Fin n → E3) (a : ℝ) (x : Pos n) : 0 ≤ pen C a x := by
  unfold pen
  split_ifs <;> norm_num

/-- The penalty is measurable. -/
theorem measurable_pen (C : Fin n → E3) (a : ℝ) : Measurable (pen C a) := by
  unfold pen
  refine Measurable.ite (IsOpen.measurableSet ?_) measurable_const measurable_const
  have e : {x : Pos n | ∃ q : Equiv.Perm (Fin n), q ≠ 1 ∧ InN C a q x}
      = ⋃ (q : Equiv.Perm (Fin n)) (_ : q ≠ 1), ⋂ i, {x | ‖x i - C (q i)‖ < a / 8} := by
    ext x
    simp [InN]
  rw [e]
  refine isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i => ?_
  exact isOpen_lt (by fun_prop) continuous_const

/-- `pot |g|²` is integrable. -/
theorem integrable_pot (C : Fin n → E3) (a : ℝ) (g : H1Fun n) :
    Integrable fun x => pot C a x * ‖g.ψ x‖ ^ 2 :=
  integrable_labPot_sq (m := n) (n := n) _ _ _ id g

/-- `pen |g|²` is integrable. -/
theorem integrable_pen (C : Fin n → E3) (a : ℝ) (g : H1Fun n) :
    Integrable fun x => pen C a x * ‖g.ψ x‖ ^ 2 := by
  refine (integrable_sq g).bdd_mul (c := 1 / 4) (measurable_pen C a).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (pen_nonneg C a x)]
  unfold pen
  split_ifs <;> norm_num

/-- `pot1 |g|²` is integrable. -/
theorem integrable_pot1 (C : Fin n → E3) (a : ℝ) (g : H1Fun n) :
    Integrable fun x => pot1 C a x * ‖g.ψ x‖ ^ 2 := by
  simp only [pot1, add_mul]
  exact (integrable_pot C a g).add (integrable_pen C a g)

/-- `atomsPot |g|²` is integrable. -/
theorem integrable_atoms (C : Fin n → E3) (g : H1Fun n) :
    Integrable fun x => atomsPot C x * ‖g.ψ x‖ ^ 2 :=
  integrable_labPot_sq (m := n) (n := n) _ _ _ id g

/-- Comparison of the forms of a branch from a comparison of the potentials on its support. -/
theorem br_mono (h : Part A₀ b C χ) (lab : Fin n → Option (Fin n)) (f : H1Fun n)
    (V W : Pos n → ℝ) (c : ℝ)
    (hV : Integrable fun x => V x * ‖(br h lab f).ψ x‖ ^ 2)
    (hW : Integrable fun x => W x * ‖(br h lab f).ψ x‖ ^ 2)
    (hle : ∀ x, A4.wt χ lab x ≠ 0 → W x + c ≤ V x) :
    sform W (br h lab f) + c * (br h lab f).nSq ≤ sform V (br h lab f) := by
  have hN := integrable_sq (br h lab f)
  have key : ∫ x, (W x * ‖(br h lab f).ψ x‖ ^ 2 + c * ‖(br h lab f).ψ x‖ ^ 2)
      ≤ ∫ x, V x * ‖(br h lab f).ψ x‖ ^ 2 := by
    refine integral_mono (hW.add (hN.const_mul c)) hV fun x => ?_
    change W x * _ + c * _ ≤ V x * _
    by_cases hx : A4.wt χ lab x = 0
    · simp [br_psi, hx]
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hle x hx) (sq_nonneg _)
  rw [integral_add hW (hN.const_mul c), integral_const_mul] at key
  simp only [sform, H1Fun.nSq]
  linarith

/-- Cauchy-Schwarz for the overlap. -/
theorem ovl_le (u g : H1Fun n) : ‖u.ovl g‖ ^ 2 ≤ u.nSq * g.nSq := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (u.ψ_memLp.toLp u.ψ) (g.ψ_memLp.toLp g.ψ)
  rw [inner_toLp u.ψ_memLp g.ψ_memLp] at h
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, norm_toLp_sq, norm_toLp_sq] at h1

/-- The size of the parameters: `b` large, `8b < a`, `b / a² = 1 / b²`. -/
structure Big (a b : ℝ) : Prop where
  b_ge : 200 ≤ b
  ab : 8 * b < a
  ba : b / a ^ 2 = 1 / b ^ 2

/-! ## The three kinds of branches -/

/-- A bijection: the form of `H` above that of separate atoms. -/
theorem br_bij (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hC : Equi a C) (hB : Big a b)
    (q : Equiv.Perm (Fin n)) (f : H1Fun n) :
    let g := br h (fun j => some (q j)) f
    (-(n / 2) - 45 / b ^ 2) * g.nSq ≤ sform (pot C a) g ∧
      (-(n / 2) + 3 / 8 - 45 / b ^ 2) * g.nSq
        - 3 / 8 * ‖∫ x, (Uprod (C ∘ q) x : ℂ) * g.ψ x‖ ^ 2 ≤ sform (pot C a) g := by
  intro g
  have hb : 0 < b := by linarith [hB.b_ge]
  obtain ⟨u, huψ, hun, -, hgap⟩ := atoms hn (C ∘ q)
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmono := br_mono h (fun j => some (q j)) f (pot C a) (atomsPot (C ∘ q))
    (-(n / 2) - 5 * (n : ℝ) ^ 2 * (b / a ^ 2)) (integrable_pot C a _) (integrable_atoms _ _)
    fun x hx => by
      have h1 := pot_ge_perm hC hb hB.ab q (x := x) fun j => near_of_wt h hx rfl
      simp only [atomsPot_eq, Function.comp_apply]
      linarith
  have hE : 5 * (n : ℝ) ^ 2 * (b / a ^ 2) ≤ 45 / b ^ 2 := by
    rw [hB.ba, mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hg := hgap g
  have hov : u.ovl g = ∫ x, (Uprod (C ∘ q) x : ℂ) * g.ψ x := by
    simp only [H1Fun.ovl, huψ, Complex.conj_ofReal]
  have hle := ovl_le u g
  rw [hun, one_mul] at hle
  rw [hov] at hle
  have hg0 : 0 ≤ g.nSq := ScalarSpace.nSq_nonneg g
  have h1 := mul_le_mul_of_nonneg_right hE hg0
  change sform (atomsPot (C ∘ q)) g + _ * g.nSq ≤ sform (pot C a) g at hmono
  constructor <;> linarith

/-- Not a bijection: at least `1/3` above `-n/2`. -/
theorem br_other (h : Part A₀ b C χ) (hC : Equi a C) (hB : Big a b) (hn3 : (n : ℝ) ≤ 3)
    (lab : Fin n → Option (Fin n))
    (hl : ¬∃ q : Equiv.Perm (Fin n), lab = fun j => some (q j)) (f : H1Fun n) :
    (-(n / 2) + 1 / 3 - 36 / b) * (br h lab f).nSq ≤ sform (pot C a) (br h lab f) := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have ha : 0 < a := by linarith [hB.ab]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmono := br_mono h lab f (pot C a) (clV C lab) (-(4 * (n : ℝ) ^ 2 / b))
    (integrable_pot C a _) (clV_integrable C lab _).1 fun x hx => by
      have h1 := pot_ge_cluster ha hC hb hB.ab lab (x := x)
        (fun j i hj => near_of_wt h hx hj) (fun j hj i => far_of_wt h hx hj i)
      linarith
  have hcl := sform_clV C lab (br h lab f)
  have hg0 : 0 ≤ (br h lab f).nSq := ScalarSpace.nSq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (sum_beta_le lab hl) hg0
  have h2 : 4 * (n : ℝ) ^ 2 / b ≤ 36 / b :=
    div_le_div_of_nonneg_right (by nlinarith) hb.le
  have h3 := mul_le_mul_of_nonneg_right h2 hg0
  linarith

/-- The penalty only raises the form. -/
theorem sform_le_pot1 (g : H1Fun n) : sform (pot C a) g ≤ sform (pot1 C a) g := by
  have h : ∫ x, pot C a x * ‖g.ψ x‖ ^ 2 ≤ ∫ x, pot1 C a x * ‖g.ψ x‖ ^ 2 :=
    integral_mono (integrable_pot C a g) (integrable_pot1 C a g) fun x =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pen_nonneg C a x)) (sq_nonneg _)
  simp only [sform]
  linarith

/-- A bijection other than the identity pays the penalty. -/
theorem br_pen (h : Part A₀ b C χ) (hB : Big a b) (q : Equiv.Perm (Fin n)) (hq : q ≠ 1)
    (f : H1Fun n) :
    sform (pot C a) (br h (fun j => some (q j)) f)
        + 1 / 4 * (br h (fun j => some (q j)) f).nSq
      ≤ sform (pot1 C a) (br h (fun j => some (q j)) f) := by
  refine br_mono h _ f (pot1 C a) (pot C a) (1 / 4) (integrable_pot1 C a _)
    (integrable_pot C a _) fun x hx => ?_
  have h1 : pen C a x = 1 / 4 := by
    unfold pen
    refine ite_eq_left ⟨q, hq, fun i => ?_⟩
    have h2 : ‖x i - C (q i)‖ < b := near_of_wt h hx rfl
    linarith [hB.ab]
  rw [pot1, h1]

/-! ## The bounds for one branch -/

/-- Every branch has energy at least `-n/2` up to `O(b⁻²)`. -/
theorem br_low (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hC : Equi a C) (hB : Big a b)
    (lab : Fin n → Option (Fin n)) (f : H1Fun n) :
    (-(n / 2) - 45 / b ^ 2) * (br h lab f).nSq ≤ sform (pot1 C a) (br h lab f) := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have hg0 : 0 ≤ (br h lab f).nSq := ScalarSpace.nSq_nonneg _
  refine le_trans ?_ (sform_le_pot1 _)
  by_cases hl : ∃ q : Equiv.Perm (Fin n), lab = fun j => some (q j)
  · obtain ⟨q, rfl⟩ := hl
    exact (br_bij hn h hC hB q f).1
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hg0) (br_other h hC hB hn3 lab hl f)
    have h1 : 36 / b ≤ 1 / 3 := by
      rw [div_le_iff₀ hb]
      linarith [hB.b_ge]
    have h2 : (0 : ℝ) ≤ 45 / b ^ 2 := by positivity
    linarith

/-- What a branch of the bijection `q` can lose against the gap. -/
def loss (C : Fin n → E3) (b : ℝ) (f : H1Fun n) (q : Equiv.Perm (Fin n)) : ℝ :=
  3 / 4 * ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2 + 9 * n / b ^ 2 * f.nSq

/-- The gap for the branch of a bijection. -/
theorem br_bij_gap (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hC : Equi a C) (hB : Big a b)
    (q : Equiv.Perm (Fin n)) (f : H1Fun n) :
    (-(n / 2) + 1 / 4 - 45 / b) * (br h (fun j => some (q j)) f).nSq - loss C b f q
      ≤ sform (pot C a) (br h (fun j => some (q j)) f) := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hb1 : 1 ≤ b := by linarith [hB.b_ge]
  obtain ⟨u, huψ, -⟩ := atoms hn (C ∘ q)
  have h1 := (br_bij hn h hC hB q f).2
  have h2 := ovl_br h hb q f u huψ
  set g := br h (fun j => some (q j)) f
  have hg0 : 0 ≤ g.nSq := ScalarSpace.nSq_nonneg _
  have h3 : 45 / b ^ 2 ≤ 45 / b :=
    div_le_div_of_nonneg_left (by norm_num) hb (le_self_pow₀ hb1 two_ne_zero)
  have h4 := mul_le_mul_of_nonneg_right h3 hg0
  have e : 3 / 8 * (24 * (n : ℝ) / b ^ 2 * f.nSq) = 9 * n / b ^ 2 * f.nSq := by ring
  unfold loss
  linarith

/-- The gap of the form of `H` for one branch. -/
theorem br_gap (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hC : Equi a C) (hB : Big a b)
    (lab : Fin n → Option (Fin n)) (f : H1Fun n) :
    (-(n / 2) + 1 / 4 - 45 / b) * (br h lab f).nSq
        - ∑ q : Equiv.Perm (Fin n), (if lab = fun j => some (q j) then loss C b f q else 0)
      ≤ sform (pot C a) (br h lab f) := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have hg0 : 0 ≤ (br h lab f).nSq := ScalarSpace.nSq_nonneg _
  by_cases hl : ∃ q : Equiv.Perm (Fin n), lab = fun j => some (q j)
  · obtain ⟨q, rfl⟩ := hl
    have e : ∀ r : Equiv.Perm (Fin n),
        ((fun j => some (q j)) = fun j => some (r j)) ↔ q = r := fun r => by
      constructor
      · exact fun h => Equiv.ext fun j => Option.some.inj (congrFun h j)
      · rintro rfl; rfl
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact br_bij_gap hn h hC hB q f
  · have h0 : ∑ q : Equiv.Perm (Fin n), (if lab = fun j => some (q j) then loss C b f q else 0)
        = 0 := Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hl ⟨q, h⟩
    rw [h0, sub_zero]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hg0) (br_other h hC hB hn3 lab hl f)
    have h1 : 36 / b ≤ 45 / b := div_le_div_of_nonneg_right (by norm_num) hb.le
    linarith

/-- The gap of the form of `H₁` for one branch. -/
theorem br_gap1 (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hC : Equi a C) (hB : Big a b)
    (lab : Fin n → Option (Fin n)) (f : H1Fun n) :
    (-(n / 2) + 1 / 4 - 45 / b) * (br h lab f).nSq
        - (if lab = fun j => some j then loss C b f 1 else 0)
      ≤ sform (pot1 C a) (br h lab f) := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hb1 : 1 ≤ b := by linarith [hB.b_ge]
  have hg0 : 0 ≤ (br h lab f).nSq := ScalarSpace.nSq_nonneg _
  split_ifs with hl
  · subst hl
    exact (br_bij_gap hn h hC hB 1 f).trans (sform_le_pot1 _)
  · rw [sub_zero]
    by_cases hq : ∃ q : Equiv.Perm (Fin n), lab = fun j => some (q j)
    · obtain ⟨q, rfl⟩ := hq
      have hq1 : q ≠ 1 := by
        rintro rfl
        exact hl rfl
      have h1 := (br_bij hn h hC hB q f).1
      have h2 := br_pen (a := a) h hB q hq1 f
      have h3 : 45 / b ^ 2 ≤ 45 / b :=
        div_le_div_of_nonneg_left (by norm_num) hb (le_self_pow₀ hb1 two_ne_zero)
      have h4 := mul_le_mul_of_nonneg_right h3 hg0
      linarith
    · have h1 := br_gap hn h hC hB lab f
      have h0 : ∑ q : Equiv.Perm (Fin n), (if lab = fun j => some (q j) then loss C b f q else 0)
          = 0 := Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hq ⟨q, h⟩
      rw [h0, sub_zero] at h1
      exact h1.trans (sform_le_pot1 _)

/-! ## The bounds for all of `f` -/

/-- The lower bound for the form of `H₁`. -/
theorem form_low (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hA : 0 ≤ A₀) (hC : Equi a C)
    (hB : Big a b) (f : H1Fun n) :
    (-(n / 2) - (45 + 2 * A₀) / b ^ 2) * f.nSq ≤ sform (pot1 C a) f := by
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have h1 := Finset.sum_le_sum fun lab (_ : lab ∈ Finset.univ) => br_low hn h hC hB lab f
  rw [← Finset.mul_sum, ← nSq_br h f] at h1
  have h2 := sform_br h (pot1 C a) f (integrable_pot1 C a)
  have h3 : (n : ℝ) * A₀ / (2 * b ^ 2) ≤ 2 * A₀ / b ^ 2 := by
    have e : (n : ℝ) * A₀ / (2 * b ^ 2) = (n * A₀ / 2) / b ^ 2 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg b)
  have h4 := mul_le_mul_of_nonneg_right h3 (ScalarSpace.nSq_nonneg f)
  have e : (-((n : ℝ) / 2) - (45 + 2 * A₀) / b ^ 2) * f.nSq
      = (-((n : ℝ) / 2) - 45 / b ^ 2) * f.nSq - 2 * A₀ / b ^ 2 * f.nSq := by ring
  rw [e]
  linarith

/-- The gap of the form of `H₁`. -/
theorem form_gap1 (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hA : 0 ≤ A₀) (hC : Equi a C)
    (hB : Big a b) (f : H1Fun n) :
    (-(n / 2) + 1 / 4 - (72 + 2 * A₀) / b) * f.nSq - 3 / 4 * ‖∫ x, (Uprod C x : ℂ) * f.ψ x‖ ^ 2
      ≤ sform (pot1 C a) f := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hb1 : 1 ≤ b := by linarith [hB.b_ge]
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have hf0 := ScalarSpace.nSq_nonneg f
  have hbb : b ≤ b ^ 2 := le_self_pow₀ hb1 two_ne_zero
  have h1 := Finset.sum_le_sum fun lab (_ : lab ∈ Finset.univ) => br_gap1 hn h hC hB lab f
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← nSq_br h f, Finset.sum_ite_eq'] at h1
  simp only [Finset.mem_univ, ite_true] at h1
  have h2 := sform_br h (pot1 C a) f (integrable_pot1 C a)
  have h3 : (n : ℝ) * A₀ / (2 * b ^ 2) ≤ 2 * A₀ / b := by
    have e : (n : ℝ) * A₀ / (2 * b ^ 2) = (n * A₀ / 2) / b ^ 2 := by ring
    rw [e]
    exact (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg b)).trans
      (div_le_div_of_nonneg_left (by positivity) hb hbb)
  have h4 : 9 * (n : ℝ) / b ^ 2 ≤ 27 / b :=
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)).trans
      (div_le_div_of_nonneg_left (by norm_num) hb hbb)
  have h5 := mul_le_mul_of_nonneg_right h3 hf0
  have h6 := mul_le_mul_of_nonneg_right h4 hf0
  have h7 : loss C b f 1 = 3 / 4 * ‖∫ x, (Uprod C x : ℂ) * f.ψ x‖ ^ 2 + 9 * n / b ^ 2 * f.nSq :=
    rfl
  have e : (-((n : ℝ) / 2) + 1 / 4 - (72 + 2 * A₀) / b) * f.nSq
      = (-((n : ℝ) / 2) + 1 / 4 - 45 / b) * f.nSq - 27 / b * f.nSq - 2 * A₀ / b * f.nSq := by ring
  rw [e]
  linarith

/-- The gap of the form of `H`. -/
theorem form_gap0 (hn : n = 2 ∨ n = 3) (h : Part A₀ b C χ) (hA : 0 ≤ A₀) (hC : Equi a C)
    (hB : Big a b) (f : H1Fun n) :
    (-(n / 2) + 1 / 4 - (207 + 2 * A₀) / b) * f.nSq
        - 3 / 4 * ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2
      ≤ sform (pot C a) f := by
  have hb : 0 < b := by linarith [hB.b_ge]
  have hb1 : 1 ≤ b := by linarith [hB.b_ge]
  have hn3 : (n : ℝ) ≤ 3 := by
    rcases hn with rfl | rfl <;> norm_num
  have hf0 := ScalarSpace.nSq_nonneg f
  have hbb : b ≤ b ^ 2 := le_self_pow₀ hb1 two_ne_zero
  have h1 := Finset.sum_le_sum fun lab (_ : lab ∈ Finset.univ) => br_gap hn h hC hB lab f
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← nSq_br h f, Finset.sum_comm] at h1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  have h2 := sform_br h (pot C a) f (integrable_pot C a)
  have h3 : (n : ℝ) * A₀ / (2 * b ^ 2) ≤ 2 * A₀ / b := by
    have e : (n : ℝ) * A₀ / (2 * b ^ 2) = (n * A₀ / 2) / b ^ 2 := by ring
    rw [e]
    exact (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg b)).trans
      (div_le_div_of_nonneg_left (by positivity) hb hbb)
  have h4 : 9 * (n : ℝ) / b ^ 2 ≤ 27 / b :=
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)).trans
      (div_le_div_of_nonneg_left (by norm_num) hb hbb)
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 6 := by
    have : Fintype.card (Equiv.Perm (Fin n)) ≤ 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      rcases hn with rfl | rfl <;> decide
    exact_mod_cast this
  have h7 : ∑ q : Equiv.Perm (Fin n), loss C b f q
      ≤ 3 / 4 * (∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2)
        + 162 / b * f.nSq := by
    simp only [loss, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have h8 := mul_le_mul hcard (mul_le_mul_of_nonneg_right h4 hf0)
      (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
    have e : 6 * (27 / b * f.nSq) = 162 / b * f.nSq := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_right h3 hf0
  have e : (-((n : ℝ) / 2) + 1 / 4 - (207 + 2 * A₀) / b) * f.nSq
      = (-((n : ℝ) / 2) + 1 / 4 - 45 / b) * f.nSq - 162 / b * f.nSq - 2 * A₀ / b * f.nSq := by ring
  rw [e]
  linarith

/-! ## The parameters -/

/-- For large `a` the radius `b = a^(2/3)` satisfies all conditions. -/
theorem eventually_big (B : ℝ) : ∀ᶠ a : ℝ in atTop, ∃ b, Big a b ∧ B ≤ b ∧
    a ^ (-(4 / 3) : ℝ) = 1 / b ^ 2 := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop
    (max B 200)
  filter_upwards [h, eventually_gt_atTop 0] with a ha ha0
  set s : ℝ := a ^ (1 / 3 : ℝ) with hs
  have hsB : B ≤ s := (le_max_left _ _).trans ha
  have hs200 : 200 ≤ s := (le_max_right _ _).trans ha
  have hs0 : 0 < s := by linarith
  have ha3 : a = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    norm_num
  have hss : s ≤ s ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  refine ⟨s ^ 2, ⟨by linarith, ?_, ?_⟩, hsB.trans hss, ?_⟩
  · rw [ha3, pow_succ s 2, mul_comm (s ^ 2) s]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · rw [ha3]
    field_simp
  · have e : a ^ (-(4 / 3) : ℝ) = (s ^ 4)⁻¹ := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_neg ha0.le]
      norm_num
    rw [e, one_div, ← pow_mul]

end Loc

end Results.Exchange
