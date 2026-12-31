import Results.Wall.Fields.Orbital

/-! Package A1: Slater determinants in the sector over a general one-particle space. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Results.Wall.FieldsAux

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-- Laplace expansion along the first row, with the columns moved by a transposition. -/
theorem det_expand (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    M.det = ∑ p : Fin (n + 1), sg (Equiv.swap 0 p) *
      (M 0 p * (Matrix.of fun i j : Fin n => M i.succ (Equiv.swap 0 p j.succ)).det) := by
  have key : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ),
      A.det = ∑ σ : Equiv.Perm (Fin m), sg σ * ∏ i, A i (σ i) := fun A => by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [key M, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [key, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have e2 : sg (Equiv.Perm.decomposeFin.symm (p, e)) = sg (Equiv.swap 0 p) * sg e := by
    rw [sg, Equiv.Perm.decomposeFin.symm_sign, sg, Equiv.Perm.sign_swap', sg]
    by_cases hp : p = 0
    · simp [hp]
    · simp [hp, Ne.symm hp]
  rw [e2, Fin.prod_univ_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Matrix.of_apply]
  ring

/-- `(n!)^{-1/2}`. -/
def fc (n : ℕ) : ℂ := (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ)

/-- `(n!)^{-1/2} det [g_i(z_j)]`. -/
def detF (g : Fin n → X → ℂ) (z : Fin n → X) : ℂ :=
  fc n * (Matrix.of fun i j : Fin n => g i (z j)).det

/-- A determinant is antisymmetric. -/
theorem anti_detF (g : Fin n → X → ℂ) : Anti (detF g) := fun π z => by
  have h := Matrix.det_permute' π (Matrix.of fun i j : Fin n => g i (z j))
  have e : (Matrix.of fun i j : Fin n => g i ((z ∘ π) j))
      = (Matrix.of fun i j : Fin n => g i (z j)).submatrix id π := rfl
  rw [detF, detF, e, h, sg]
  ring

/-- A product of `L²` functions of separate particles is in `L²`. -/
theorem memLp_prod_pw {f : Fin n → X → ℂ} (hf : ∀ j, MemLp (f j) 2 μ) :
    MemLp (fun z : Fin n → X => ∏ j, f j (z j)) 2 (pw μ n) := by
  have hm : AEStronglyMeasurable (fun z : Fin n → X => ∏ j, f j (z j)) (pw μ n) :=
    Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
      (hf j).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval _ j)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h := Integrable.fintype_prod (μ := fun _ : Fin n => μ)
    (f := fun j y => ‖f j y‖ ^ 2) fun j =>
      (memLp_two_iff_integrable_sq_norm (hf j).aestronglyMeasurable).1 (hf j)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [norm_prod, Finset.prod_pow]

/-- The determinant as a sum over permutations. -/
theorem detF_eq_sum (g : Fin n → X → ℂ) (z : Fin n → X) :
    detF g z = fc n * ∑ σ : Equiv.Perm (Fin n), sg σ * ∏ j, g (σ j) (z j) := by
  rw [detF, Matrix.det_apply']
  rfl

/-- The determinant is square integrable. -/
theorem memLp_detF {g : Fin n → X → ℂ} (hg : ∀ i, MemLp (g i) 2 μ) :
    MemLp (detF g) 2 (pw μ n) := by
  rw [show detF g = fun z => fc n * ∑ σ : Equiv.Perm (Fin n), sg σ * ∏ j, g (σ j) (z j) from
    funext (detF_eq_sum g)]
  have h : MemLp (fun z : Fin n → X => ∑ σ : Equiv.Perm (Fin n), sg σ * ∏ j, g (σ j) (z j)) 2
      (pw μ n) :=
    memLp_finsetSum _ fun σ _ =>
      (memLp_prod_pw (f := fun j => g (σ j)) fun j => hg (σ j)).const_mul _
  exact h.const_mul _

/-- The determinant of `g` as a vector of the sector. -/
def slD (g : Fin n → Lp ℂ 2 μ) : Ferm μ n :=
  mkF (detF fun i => ⇑(g i)) (memLp_detF fun i => Lp.memLp (g i)) (anti_detF _)

/-- `slD g` as a function. -/
theorem slD_ae (g : Fin n → Lp ℂ 2 μ) :
    ((slD g : Lp ℂ 2 (pw μ n)) : (Fin n → X) → ℂ) =ᵐ[pw μ n] detF fun i => ⇑(g i) :=
  coeFn_mkF _ _

/-- The explicit creator puts a row in front of a determinant. -/
theorem creFun_detF (g0 : X → ℂ) (g : Fin n → X → ℂ) :
    creFun g0 (detF g) = detF (Fin.cons g0 g : Fin (n + 1) → X → ℂ) := by
  have hc : (rt n)⁻¹ * fc n = fc (n + 1) := by
    rw [rt, fc, fc, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
    push_cast
    ring
  funext z
  have e : detF (Fin.cons g0 g : Fin (n + 1) → X → ℂ) z = fc (n + 1) * ∑ p : Fin (n + 1),
      sg (Equiv.swap 0 p) * (g0 (z p) * (Matrix.of fun i j : Fin n =>
        g i (z (Equiv.swap 0 p j.succ))).det) := by
    rw [detF, det_expand]
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
  rw [e, creFun, ← hc, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e3 : detF g (Fin.tail (z ∘ Equiv.swap 0 p))
      = fc n * (Matrix.of fun i j : Fin n => g i (z (Equiv.swap 0 p j.succ))).det := rfl
  rw [e3]
  ring

/-- `a*(g₀)` puts `g₀` in front of the determinant. -/
theorem fcre_slD (g0 : Lp ℂ 2 μ) (g : Fin n → Lp ℂ 2 μ) :
    fcre g0 (slD g) = slD (Fin.cons g0 g : Fin (n + 1) → Lp ℂ 2 μ) := by
  rw [slD, cre_mkF]
  refine Subtype.ext (Lp.ext ((coeFn_mkF _ _).trans (EventuallyEq.trans ?_ (slD_ae _).symm)))
  have e : (fun i => ⇑((Fin.cons g0 g : Fin (n + 1) → Lp ℂ 2 μ) i))
      = (Fin.cons ⇑g0 fun i => ⇑(g i) : Fin (n + 1) → X → ℂ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [e, creFun_detF]

/-- Permuting the orbitals multiplies by the sign. -/
theorem slD_perm (g : Fin n → Lp ℂ 2 μ) (σ : Equiv.Perm (Fin n)) :
    slD (g ∘ σ) = sg σ • slD g := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_smul]
  filter_upwards [slD_ae (g ∘ σ), ae_smul (c := sg σ) (slD_ae g)] with z h1 h2
  rw [h1, h2, detF, detF]
  have h := Matrix.det_permute σ (Matrix.of fun i j : Fin n => (g i : X → ℂ) (z j))
  have e : (Matrix.of fun i j : Fin n => ((g ∘ σ) i : X → ℂ) (z j))
      = (Matrix.of fun i j : Fin n => (g i : X → ℂ) (z j)).submatrix σ id := rfl
  rw [e, h, sg]
  ring

/-- The inner product of two determinants. -/
theorem inner_slD (g h : Fin n → Lp ℂ 2 μ) :
    (inner ℂ (slD g) (slD h) : ℂ) = (Matrix.of fun i j => (inner ℂ (g i) (h j) : ℂ)).det := by
  set P : (Fin n → X) → ℂ := fun z => ∏ i, g i (z i) with hP
  have hPm : MemLp P 2 (pw μ n) := memLp_prod_pw fun i => Lp.memLp (g i)
  set Ψ : (Fin n → X) → ℂ := detF fun i => ⇑(h i) with hΨ
  have hΨm : MemLp Ψ 2 (pw μ n) := memLp_detF fun i => Lp.memLp (h i)
  have hΨa : Anti Ψ := anti_detF _
  -- every term of the left determinant gives the same integral
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∫ z, conj (P (z ∘ σ)) * Ψ z ∂pw μ n = sg σ * ∫ z, conj (P z) * Ψ z ∂pw μ n := fun σ => by
    have hm : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) σ).symm
        (pw μ n) (pw μ n) := (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).symm
    have e : ∫ z, conj (P (z ∘ σ)) * Ψ (z ∘ σ) ∂pw μ n = ∫ z, conj (P z) * Ψ z ∂pw μ n :=
      hm.integral_comp' (fun z => conj (P z) * Ψ z)
    have e2 : ∀ z : Fin n → X, conj (P (z ∘ σ)) * Ψ z
        = sg σ * (conj (P (z ∘ σ)) * Ψ (z ∘ σ)) := fun z => by
      rw [hΨa σ z]
      linear_combination (-(conj (P (z ∘ σ)) * Ψ z)) * sg_mul_self σ
    rw [integral_congr_ae (Eventually.of_forall e2), integral_const_mul, e]
  have hint : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun z => conj (P (z ∘ σ)) * Ψ z) (pw μ n) := fun σ =>
    (hPm.comp_measurePreserving (mp_perm μ σ)).star.integrable_mul hΨm
  have hdet : ∀ z : Fin n → X, detF (fun i => ⇑(g i)) z
      = fc n * ∑ σ : Equiv.Perm (Fin n), sg σ * P (z ∘ σ) := fun z => by
    rw [detF, ← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have hA : (inner ℂ (slD g) (slD h) : ℂ)
      = fc n * ∑ _σ : Equiv.Perm (Fin n), ∫ z, conj (P z) * Ψ z ∂pw μ n := by
    have e1 : ∀ᵐ z ∂pw μ n,
        conj ((slD g : Lp ℂ 2 (pw μ n)) z) * (slD h : Lp ℂ 2 (pw μ n)) z
          = fc n * ∑ σ : Equiv.Perm (Fin n), sg σ * (conj (P (z ∘ σ)) * Ψ z) := by
      filter_upwards [slD_ae g, slD_ae h] with z h1 h2
      rw [h1, h2, hdet, map_mul, map_sum, show conj (fc n) = fc n from Complex.conj_ofReal _,
        mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => by rw [map_mul, star_sg, mul_assoc]
    rw [inner_ferm, integral_congr_ae e1, integral_const_mul,
      integral_finsetSum _ fun σ _ => (hint σ).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, hterm, ← mul_assoc, sg_mul_self, one_mul]
  have hB : ∫ z, conj (P z) * Ψ z ∂pw μ n
      = fc n * (Matrix.of fun i j => (inner ℂ (g i) (h j) : ℂ)).det := by
    have hi : ∀ σ : Equiv.Perm (Fin n),
        Integrable (fun z => conj (P z) * ∏ j, h (σ j) (z j)) (pw μ n) := fun σ =>
      hPm.star.integrable_mul (memLp_prod_pw (f := fun j => ⇑(h (σ j))) fun j => Lp.memLp _)
    have e1 : ∀ z, conj (P z) * Ψ z
        = fc n * ∑ σ : Equiv.Perm (Fin n), sg σ * (conj (P z) * ∏ j, h (σ j) (z j)) := fun z => by
      rw [hΨ, detF_eq_sum, mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [integral_congr_ae (Eventually.of_forall e1), integral_const_mul,
      integral_finsetSum _ fun σ _ => (hi σ).const_mul _, ← Matrix.det_transpose,
      Matrix.det_apply']
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]
    congr 1
    have e2 : ∀ z : Fin n → X, conj (P z) * ∏ j, h (σ j) (z j)
        = ∏ j, (conj (g j (z j)) * h (σ j) (z j)) := fun z => by
      rw [hP, Finset.prod_mul_distrib, map_prod]
    rw [integral_congr_ae (Eventually.of_forall e2),
      integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun j y => conj (g j y) * h (σ j) y)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply, Matrix.of_apply, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [RCLike.inner_apply, mul_comm])
  rw [hA, hB, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hc : fc n * (n.factorial : ℂ) * fc n = 1 := by
    have h0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have h1 : (Real.sqrt (n.factorial : ℝ))⁻¹ * (n.factorial : ℝ)
        * (Real.sqrt (n.factorial : ℝ))⁻¹ = 1 := by
      have h2 := Real.mul_self_sqrt h0.le
      have h3 : Real.sqrt (n.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
      field_simp
      linear_combination -h2
    have := congrArg (fun r : ℝ => (r : ℂ)) h1
    simpa [fc] using this
  linear_combination (Matrix.of fun i j => (inner ℂ (g i) (h j) : ℂ)).det * hc

end Results.Wall.FieldsAux
