import Results.Wall.Insertion.Cre

/-! Package A26, part 3: what the operator part of the Hamiltonian costs on the trial state. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin HasWeakPartial IsTestFunction)

noncomputable section

namespace Results.Wall.Insertion

/-- A representative that vanishes means that the element vanishes. -/
theorem sec_eq_zero {m : ℕ} (a : Sec m) (h : ∀ s, ∀ᵐ x, wf a s x = 0) : a = 0 := by
  have h' : (inner ℂ a a : ℂ) = 0 := by
    rw [inner_sec a a (f := fun _ _ => 0) (g := fun _ _ => 0) h h]
    simp
  exact inner_self_eq_zero.1 h'

/-- `w` has no electron in `U`, so the field of `w` vanishes in `U`. -/
theorem fld_w_zero {m : ℕ} (d : Data (m + 1)) (σ : Fin 2) :
    ∀ᵐ x : E3, x ∈ d.U → fld (d.w.toL2 : Sec (m + 1)) x σ = 0 := by
  have h1 : ∀ᵐ x : E3, ∀ s : Spin m, ∀ᵐ y : Pos m,
      wf (fld (d.w.toL2 : Sec (m + 1)) x σ) s y = (Real.sqrt ((m : ℝ) + 1) : ℂ)
        * wf (d.w.toL2 : Sec (m + 1)) (Fin.cons σ s) (Fin.cons x y) :=
    eventually_all.2 fun s => fld_ae _ σ s
  have h2 : ∀ᵐ x : E3, ∀ s : Spin m, ∀ᵐ y : Pos m,
      wf (d.w.toL2 : Sec (m + 1)) (Fin.cons σ s) (Fin.cons x y)
        = d.w.ψ (Fin.cons σ s) (Fin.cons x y) := by
    refine eventually_all.2 fun s => ?_
    have h : ∀ᵐ x : Pos (m + 1), wf (d.w.toL2 : Sec (m + 1)) (Fin.cons σ s) x
        = d.w.ψ (Fin.cons σ s) x := d.w.coeFn_toL2 (Fin.cons σ s)
    exact Measure.ae_ae_of_ae_prod ((mp_cons m).quasiMeasurePreserving.ae h)
  filter_upwards [h1, h2] with x hx1 hx2 hx
  refine sec_eq_zero _ fun s => ?_
  filter_upwards [hx1 s, hx2 s] with y hy1 hy2
  rw [hy1, hy2, d.vanish _ _ ⟨0, by simpa using hx⟩, mul_zero]

/-- `b` cannot be annihilated in `w`. -/
theorem ann_w_zero {m : ℕ} (d : Data (m + 1)) :
    (ann d.orb (d.w.toL2 : Sec (m + 1)) : Sec m) = 0 := by
  rw [(isFld_fld (d.w.toL2 : Sec (m + 1))).ann_eq d.orb]
  refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
  filter_upwards [fld_w_zero d σ, orb_ae d] with x h1 h2
  by_cases hx : x ∈ d.U
  · rw [h1 hx, smul_zero]
    rfl
  · rw [h2, β_zero d hx, map_zero, zero_smul]
    rfl

/-- `a(b) a*(b) w = w`. -/
theorem ann_cre_w {n : ℕ} (d : Data n) (h1 : ∫ y, ‖d.b y‖ ^ 2 = 1) :
    (ann d.orb (cre d.orb (d.w.toL2 : Sec n) : Sec (n + 1)) : Sec n) = d.w.toL2 := by
  have hb : (inner ℂ d.orb d.orb : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_orb d h1]
    simp
  cases n with
  | zero =>
    have h := congrArg (fun A : Sec 0 →L[ℂ] Sec 0 => A d.w.toL2) (car_zero d.orb d.orb)
    simpa [hb, norm_orb d h1] using h
  | succ m =>
    have h := congrArg (fun A : Sec (m + 1) →L[ℂ] Sec (m + 1) => A d.w.toL2)
      (car d.orb d.orb m)
    have h0 : (cre d.orb (ann d.orb (d.w.toL2 : Sec (m + 1)) : Sec m) : Sec (m + 1)) = 0 := by
      rw [ann_w_zero d, map_zero]
    simpa [hb, h0, norm_orb d h1] using h

/-- `⟨a*(b) w, a*(b) x⟩ = ⟨w, x⟩`. -/
theorem inner_cre_w {n : ℕ} (d : Data n) (h1 : ∫ y, ‖d.b y‖ ^ 2 = 1) (x : Sec n) :
    (inner ℂ (cre d.orb (d.w.toL2 : Sec n) : Sec (n + 1)) (cre d.orb x) : ℂ)
      = inner ℂ (d.w.toL2 : Sec n) x := by
  conv_lhs => rw [cre]
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := ann_cre_w d h1
  unfold cre at h
  rw [h]

/-- The trial state has the norm of `w`. -/
theorem norm_cre_w {n : ℕ} (d : Data n) (h1 : ∫ y, ‖d.b y‖ ^ 2 = 1) :
    ‖(cre d.orb (d.w.toL2 : Sec n) : Sec (n + 1))‖ = ‖(d.w.toL2 : Sec n)‖ := by
  have h := inner_cre_w d h1 d.w.toL2
  have h' := congrArg Complex.re h
  change RCLike.re (inner ℂ _ _) = RCLike.re (inner ℂ _ _) at h'
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- The norm of the trial state. -/
theorem normSq_state {n : ℕ} (d : Data n) (h1 : ∫ y, ‖d.b y‖ ^ 2 = 1) :
    d.state.normSq = d.w.normSq := by
  rw [← d.state.norm_toL2_sq, ← d.w.norm_toL2_sq, ← cre_eq_state]
  exact congrArg (· ^ 2) (norm_cre_w d h1)

/-- A local operator whose region does not meet `U` has the same expectation. -/
theorem inner_local {n : ℕ} (d : Data n) (h1 : ∫ y, ‖d.b y‖ ^ 2 = 1) {V : Set E3} {M : Op}
    (hM : LocalIn V M) (hV : Disjoint V d.U) :
    (inner ℂ d.state.toL2 (M (n + 1) d.state.toL2) : ℂ)
      = inner ℂ d.w.toL2 (M n d.w.toL2) := by
  have hs : SuppIn Vᶜ d.orb := by
    filter_upwards [orb_ae d] with y hy hyV
    have hy' : y ∉ d.U := Set.disjoint_left.1 hV (by simpa using hyV)
    ext σ
    rw [hy, β_zero d hy']
    rfl
  have h := congrArg (fun A : Sec n →L[ℂ] Sec (n + 1) => A d.w.toL2) (hM n d.orb hs).2
  have h' : (M (n + 1) (cre d.orb (d.w.toL2 : Sec n) : Sec (n + 1)) : Sec (n + 1))
      = cre d.orb (M n d.w.toL2) := h
  rw [← cre_eq_state, h', inner_cre_w d h1]

/-- The expectation of an operator of norm at most one in a unit vector. -/
theorem abs_re_inner_le {m : ℕ} (A : Sec m →L[ℂ] Sec m) (hA : ‖A‖ ≤ 1) (x : Sec m)
    (hx : ‖x‖ = 1) : |(inner ℂ x (A x) : ℂ).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h := A.le_of_opNorm_le hA x
  rw [hx, mul_one] at h
  rw [hx, one_mul]
  exact h

/-- The operator part of the trial state, for windows of which at most `N` meet `U`. -/
theorem re_inner_tot_le {n : ℕ} (d : Data n) (h1 : ∫ y, ‖d.b y‖ ^ 2 = 1)
    (hw : d.w.normSq = 1) {ρ : ℝ} (W : Wins ρ) (N : ℕ)
    (hN : {j | ¬ Disjoint (win ρ (W.p j)) d.U}.ncard ≤ N) :
    (inner ℂ d.state.toL2 (W.tot (n + 1) d.state.toL2) : ℂ).re
      ≤ (inner ℂ d.w.toL2 (W.tot n d.w.toL2) : ℂ).re + 2 * N := by
  classical
  have hx : ‖(d.w.toL2 : Sec n)‖ = 1 := by
    have h := d.w.norm_toL2_sq
    rw [hw] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  have hy : ‖(d.state.toL2 : Sec (n + 1))‖ = 1 := by
    rw [← cre_eq_state, norm_cre_w d h1, hx]
  have key : ∀ j, (inner ℂ d.state.toL2 (W.M j (n + 1) d.state.toL2) : ℂ).re
      ≤ (inner ℂ d.w.toL2 (W.M j n d.w.toL2) : ℂ).re
        + if ¬ Disjoint (win ρ (W.p j)) d.U then 2 else 0 := by
    intro j
    split
    case isTrue h =>
      have a := abs_le.1 (abs_re_inner_le _ (W.norm j (n + 1)) _ hy)
      have b := abs_le.1 (abs_re_inner_le _ (W.norm j n) _ hx)
      linarith
    case isFalse h =>
      rw [inner_local d h1 (W.loc j) (not_not.1 h), add_zero]
  have hsum : ∀ (m : ℕ) (x : Sec m), (inner ℂ x (W.tot m x) : ℂ).re
      = ∑ j, (inner ℂ x (W.M j m x) : ℂ).re := by
    intro m x
    rw [Wins.tot, sum_apply, inner_sum, Complex.re_sum]
  rw [hsum, hsum]
  refine (Finset.sum_le_sum fun j _ => key j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun j => ¬ Disjoint (win ρ (W.p j)) d.U).card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  have : ((Finset.univ.filter fun j => ¬ Disjoint (win ρ (W.p j)) d.U).card : ℝ) ≤ N := by
    exact_mod_cast hc
  linarith

end Results.Wall.Insertion
