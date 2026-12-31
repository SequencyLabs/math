import Results.Wall.Locality.Inside

/-! Package A3: multiplication operators, their adjoints, fields and values inside `U`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.Loc

/-- Bounded measurable symmetric functions of the positions. -/
structure Sym {n : ℕ} (F : Pos n → ℂ) (C : ℝ) : Prop where
  meas : Measurable F
  bound : ∀ x, ‖F x‖ ≤ C
  symm : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x

/-- `mulOp F` multiplies by `F`. -/
theorem wf_mulOp {n : ℕ} {F : Pos n → ℂ} {C : ℝ} (h : Sym F C) (a : Sec n) (s : Spin n) :
    ∀ᵐ x, wf (mulOp F a) s x = F x * wf a s x :=
  (isMul_mulOp h.meas h.bound h.symm).1 a s

/-- Vectors are determined by their functions. -/
theorem sec_ext {n : ℕ} {a b : Sec n} (h : ∀ s, ∀ᵐ x, wf a s x = wf b s x) : a = b := by
  refine Subtype.ext (PiLp.ext fun s => ?_)
  exact Lp.ext (h s)

/-- The inner product of `Sec n` as integrals. -/
theorem inner_sec {n : ℕ} (a b : Sec n) :
    (inner ℂ a b : ℂ) = ∑ s, ∫ x, inner ℂ (wf a s x) (wf b s x) := by
  show (inner ℂ (a : L2Spin n) (b : L2Spin n) : ℂ) = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun s _ => L2.inner_def _ _

/-- The adjoint of multiplication by `F` is multiplication by `conj F`. -/
theorem inner_mulOp {n : ℕ} {F : Pos n → ℂ} {C : ℝ} (h : Sym F C) (a b : Sec n) :
    (inner ℂ (mulOp F a) b : ℂ) = inner ℂ a (mulOp (fun x => conj (F x)) b) := by
  have h' : Sym (fun x => conj (F x)) C :=
    ⟨Complex.continuous_conj.measurable.comp h.meas,
      fun x => by rw [RCLike.norm_conj]; exact h.bound x,
      fun π x => by rw [h.symm]⟩
  rw [inner_sec, inner_sec]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [wf_mulOp h a s, wf_mulOp h' b s] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  ring

/-- A determinant of functions in `U` vanishes outside `U`. -/
theorem slaterFun_eq_zero {U : Set E3} {n : ℕ} {χ : Fin n → Orbital} (hχ : ∀ i, SuppIn U (χ i))
    (s : Spin n) : ∀ᵐ x : Pos n, (∃ i, x i ∉ U) → slaterFun χ s x = 0 := by
  have h : ∀ᵐ x : Pos n, ∀ i j : Fin n, x j ∉ U → χ i (x j) = 0 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure E3)) j).ae
      (hχ i)
  filter_upwards [h] with x hx ⟨j, hj⟩
  rw [slaterFun, Matrix.det_eq_zero_of_column_eq_zero j, mul_zero]
  intro i
  rw [Matrix.of_apply, hx i j hj]
  rfl

/-- A function equal to `d` on `U^n` is the number `d` on the vectors inside `U`. -/
theorem mulOp_inside {U : Set E3} (hU : MeasurableSet U) {n : ℕ} {G : Pos n → ℂ} {C : ℝ}
    (h : Sym G C) {d : ℂ} (hd : ∀ x : Pos n, (∀ i, x i ∈ U) → G x = d) {η : Sec n}
    (hη : Inside U n η) : mulOp G η = d • η := by
  have key : (mulOp G - d • ContinuousLinearMap.id ℂ (Sec n)) η = 0 := by
    refine hη.clm_eq_zero hU _ fun χ hχ => ?_
    show mulOp G (slater χ) - d • slater χ = 0
    refine sub_eq_zero.2 (sec_ext fun s => ?_)
    have e1 : ∀ᵐ x, wf (slater χ) s x = slaterFun χ s x := (memLp_slaterFun χ s).coeFn_toLp
    have e2 : ∀ᵐ x, wf (d • slater χ) s x = d * wf (slater χ) s x :=
      Lp.coeFn_smul d (((slater χ : Sec n) : L2Spin n) s)
    filter_upwards [wf_mulOp h (slater χ) s, e1, e2, slaterFun_eq_zero hχ s] with x k1 k2 k3 k4
    rw [k1, k3, k2]
    by_cases hx : ∀ i, x i ∈ U
    · rw [hd x hx]
    · rw [k4 (not_forall.1 hx), mul_zero, mul_zero]
  exact sub_eq_zero.1 key

/-- The function `F(x, ·)`. -/
theorem Sym.cons {n : ℕ} {F : Pos (n + 1) → ℂ} {C : ℝ} (h : Sym F C) (x : E3) :
    Sym (fun y : Pos n => F (Fin.cons (α := fun _ => E3) x y)) C := by
  refine ⟨h.meas.comp ?_, fun y => h.bound _, fun π y => ?_⟩
  · refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact measurable_const
    · simp only [Fin.cons_succ]; exact measurable_pi_apply j
  · refine Eq.trans ?_
      (h.symm (Equiv.Perm.decomposeFin.symm (0, π)) (Fin.cons (α := fun _ => E3) x y))
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
    · simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- Null sets of configurations stay null for `(x, y) ↦ (x, y)` in one more variable. -/
theorem ae_ae_cons {n : ℕ} {p : Pos (n + 1) → Prop} (h : ∀ᵐ z, p z) :
    ∀ᵐ x : E3, ∀ᵐ y : Pos n, p (Fin.cons (α := fun _ => E3) x y) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm _
  have h1 := Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae h)
  filter_upwards [h1] with x hx
  filter_upwards [hx] with y hy
  have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm (x, y)
      = Fin.cons (α := fun _ => E3) x y :=
    Fin.insertNth_zero' (β := E3) x y
  rwa [e] at hy

/-- **The field of `F Ψ`** is `F(x, ·)` times the field of `Ψ`. -/
theorem fld_mulOp {n : ℕ} {F : Pos (n + 1) → ℂ} {C : ℝ} (h : Sym F C) (Ψ : Sec (n + 1))
    (σ : Fin 2) : ∀ᵐ x, fld (mulOp F Ψ) x σ
      = mulOp (fun y => F (Fin.cons (α := fun _ => E3) x y)) (fld Ψ x σ) := by
  have h1 : ∀ᵐ x : E3, ∀ s : Spin n, ∀ᵐ y : Pos n,
      wf (mulOp F Ψ) (Fin.cons σ s) (Fin.cons (α := fun _ => E3) x y)
        = F (Fin.cons (α := fun _ => E3) x y)
          * wf Ψ (Fin.cons σ s) (Fin.cons (α := fun _ => E3) x y) :=
    ae_all_iff.2 fun s => ae_ae_cons
      (p := fun z => wf (mulOp F Ψ) (Fin.cons σ s) z = F z * wf Ψ (Fin.cons σ s) z)
      (wf_mulOp h Ψ (Fin.cons σ s))
  filter_upwards [h1, ae_all_iff.2 fun s => fld_ae (mulOp F Ψ) σ s,
    ae_all_iff.2 fun s => fld_ae Ψ σ s] with x k1 k2 k3
  refine sec_ext fun s => ?_
  filter_upwards [k1 s, k2 s, k3 s, wf_mulOp (h.cons x) (fld Ψ x σ) s] with y e1 e2 e3 e4
  rw [e2, e4, e3, e1]
  ring

end Results.Wall.Loc
