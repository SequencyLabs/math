import Results.Wall.MovedKin.Deriv

/-! Package A34 "MovedKin": the kinetic form and the generator under a motion `y ↦ y + t w(y) e`.

* `MovedKin/Coef.lean`: the coefficients, holomorphic in `t`, and their bounds.
* `MovedKin/Form.lean`: the two forms on `H¹_a` and the estimates by `𝕋_U + ⟨n_U⟩`.
* `MovedKin/Chain.lean`: the gradient of `T_t⁻¹ u` in terms of these coefficients.
* `MovedKin/Deriv.lean`: the derivative of `t ↦ T_t Φ` in `L²`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)
open Results.Wall.MovedAux (ev pm pj integral_pm moved_ae)

noncomputable section

namespace Results.Wall

/-- The local quantity `𝕋_U[Φ] + ⟨n_U⟩_Φ`. -/
def loc (U : Set E3) {n : ℕ} (Φ : H1State n) : ℝ := kinOn U Φ + avg (cnt U) Φ.ψ

namespace MovedKinAux

variable {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} {n : ℕ} {t : ℝ}

/-- For real `t` the coefficients are real. -/
theorem conj_bK (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (j : Fin n) (a : Fin 3)
    (k : Option (Fin 3)) (x : Pos n) : conj (bK h (t : ℂ) j a k x) = bK h (t : ℂ) j a k x := by
  have ht' := norm_le_of_quarter ht
  cases k with
  | some b =>
    rw [bK_some h ht']
    simp only [map_sub, map_mul, map_inv₀, map_add, map_one, Complex.conj_ofReal]
    split_ifs <;> simp
  | none =>
    rw [bK_none h ht']
    simp only [map_sub, map_mul, map_neg, map_div₀, map_inv₀, map_add, map_one, map_ofNat,
      Complex.conj_ofReal]

/-- The form `formA` on moved states is the kinetic form of the original states. -/
theorem formA_moved (h : IsPush U mol w e) (hU : Bornology.IsBounded U) (ht : |t| ≤ 1 / 4)
    (Φ Ψ Φ' Ψ' : H1State n) (hΦ : Φ'.toL2 = moved (push w e t) Φ.toL2)
    (hΨ : Ψ'.toL2 = moved (push w e t) Ψ.toL2) :
    formA h n t Φ'.toForm Ψ'.toForm
      = (1 / 2 : ℂ) * ∑ s, ∑ j, ∑ a, ∫ x, conj (Φ.grad j a s x) * Ψ.grad j a s x := by
  have hm := motion h ht
  rw [formA_apply]
  refine congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) ?_
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  have hK : AEStronglyMeasurable (fun x => conj (Φ.grad j a s x) * Ψ.grad j a s x) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (Φ.grad_memLp j a s).aestronglyMeasurable).mul (Ψ.grad_memLp j a s).aestronglyMeasurable
  rw [← integral_pm hm _ hK]
  refine integral_congr_ae ?_
  filter_upwards [chain h hU ht Φ Φ' hΦ j a s, chain h hU ht Ψ Ψ' hΨ j a s] with x h1 h2
  have h3 : ∑ k, bK h (t : ℂ) j a k x * conj (qv Φ' j s k x) = conj (pg h (t : ℂ) Φ' j a s x) := by
    rw [pg, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, conj_bK h ht]
  rw [h3, ← h1, ← h2, map_mul, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- A linear functional at `e` in coordinates. -/
theorem sum_ev (L : E3 →L[ℝ] ℝ) (e : E3) : ∑ a, (e a : ℂ) * (L (ev a) : ℂ) = (L e : ℂ) := by
  have he : ∑ a, e a • ev a = e := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e]
    simp [ev]
  conv_rhs => rw [← he, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, Complex.ofReal_mul]

/-- The algebra of the generator: the pulled back `∂_e` plus the divergence term. -/
theorem gen_alg (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (Φ' : H1State n) (j : Fin n)
    (s : Spin n) (x : Pos n) :
    (w (x j) : ℂ) * (∑ a, (e a : ℂ) * pg h (t : ℂ) Φ' j a s x) + bD h t j x * Φ'.ψ s x
      = ∑ l, bH h (t : ℂ) j l x * qv Φ' j s l x := by
  have ht' := norm_le_of_quarter ht
  set I : ℂ := (1 + (t : ℂ) * (de w e (x j) : ℂ))⁻¹ with hI
  have hD : (1 + (t : ℂ) * (de w e (x j) : ℂ)) * I = 1 :=
    mul_inv_cancel₀ (den_ne h ht' _)
  have h1 : ∑ a, (e a : ℂ) * (dw w a (x j) : ℂ) = (de w e (x j) : ℂ) :=
    sum_ev (fderiv ℝ w (x j)) e
  have h2 : ∑ a, (e a : ℂ) * (dae w e a (x j) : ℂ) = (dee w e (x j) : ℂ) :=
    sum_ev (fderiv ℝ (de w e) (x j)) e
  have hsome : ∀ b, ∑ a, (e a : ℂ) * bK h (t : ℂ) j a (some b) x = (e b : ℂ) * I := by
    intro b
    have h3 : ∀ a, (e a : ℂ) * bK h (t : ℂ) j a (some b) x
        = (if a = b then (e a : ℂ) else 0)
          - (t : ℂ) * (e b : ℂ) * I * ((e a : ℂ) * (dw w a (x j) : ℂ)) := fun a => by
      rw [bK_some h ht', ← hI]
      split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq' Finset.univ b]
    simp only [Finset.mem_univ, ite_true]
    linear_combination (-(e b : ℂ)) * hD
  have hnone : ∑ a, (e a : ℂ) * bK h (t : ℂ) j a none x
      = -((t : ℂ) / 2) * ((dee w e (x j) : ℂ) * I * I) := by
    have h3 : ∀ a, (e a : ℂ) * bK h (t : ℂ) j a none x
        = -((t : ℂ) / 2) * I * ((e a : ℂ) * (dae w e a (x j) : ℂ))
          + (t : ℂ) / 2 * (t : ℂ) * (dee w e (x j) : ℂ) * I * I
            * ((e a : ℂ) * (dw w a (x j) : ℂ)) := fun a => by
      rw [bK_none h ht', ← hI]
      ring
    simp only [h3]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
    linear_combination ((t : ℂ) / 2 * (dee w e (x j) : ℂ) * I) * hD
  have hsum : ∑ a, (e a : ℂ) * pg h (t : ℂ) Φ' j a s x
      = ∑ k, (∑ a, (e a : ℂ) * bK h (t : ℂ) j a k x) * qv Φ' j s k x := by
    simp only [pg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  have h4 : ∀ b, bH h (t : ℂ) j (some b) x = (w (x j) : ℂ) * ((e b : ℂ) * I) := fun b => by
    rw [bH_some h ht', ← hI]; ring
  have h5 : bH h (t : ℂ) j none x = (w (x j) : ℂ) * (-((t : ℂ) / 2) * ((dee w e (x j) : ℂ) * I * I))
      + bD h t j x := by
    rw [bH_none h ht', bD_apply h ht, ← hI]; ring
  have h6 : qv Φ' j s none x = Φ'.ψ s x := rfl
  rw [hsum, Fintype.sum_option, Fintype.sum_option, hnone, h5, h6]
  simp only [hsome, h4]
  rw [mul_add, Finset.mul_sum]
  have h7 : ∑ b, (w (x j) : ℂ) * ((e b : ℂ) * I * qv Φ' j s (some b) x)
      = ∑ b, (w (x j) : ℂ) * ((e b : ℂ) * I) * qv Φ' j s (some b) x :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [h7]
  ring

/-- The derivative of `t ↦ T_t Φ` and its matrix elements. -/
theorem deriv_formG (h : IsPush U mol w e) (hU : Bornology.IsBounded U) (ht : |t| < 1 / 4)
    (Φ : H1State n) : ∃ d : Sec n,
      HasDerivAt (fun t : ℝ => moved (push w e t) Φ.toL2) d t ∧
        ∀ Φ' v : H1State n, Φ'.toL2 = moved (push w e t) Φ.toL2 →
          (inner ℂ v.toL2 d : ℂ) = formG h n t v.toForm Φ'.toForm := by
  set F : Spin n → L2 n := fun s => (Φ.ψ_memLp s).toLp (Φ.ψ s) with hF
  set DF : Spin n → Fin n → L2 n := fun s j => (memLp_dPhi (e := e) Φ j s).toLp _ with hDF
  set d0 : L2Spin n := WithLp.toLp 2 fun s => sS h t (F s) (DF s) with hd0
  set X : ℝ → L2Spin n := fun τ => WithLp.toLp 2 fun s => tT w e τ (F s) with hX
  have hXd : HasDerivAt X d0 t := by
    have h1 : HasDerivAt (fun τ => fun s => tT w e τ (F s)) (fun s => sS h t (F s) (DF s)) t :=
      hasDerivAt_pi.2 fun s => deriv_state h ht Φ s
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Spin n => L2 n).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t h1
  have heq : ∀ τ : ℝ, |τ| < 1 / 4 → (moved (push w e τ) Φ.toL2 : L2Spin n) = X τ := by
    intro τ hτ
    have hm := motion h hτ.le
    refine PiLp.ext fun s => Lp.ext ?_
    have h1 : ∀ᵐ x : Pos n, wf Φ.toL2 s (pm (push w e τ) x) = Φ.ψ s (pm (push w e τ) x) :=
      (MovedAux.qmp_pm hm).ae (Φ.coeFn_toL2 s)
    have h2 := coeFn_tT_toLp h hτ.le (Φ.ψ_memLp s)
    filter_upwards [moved_ae hm Φ.toL2 s, h1, h2] with x a1 a2 a3
    change wf (moved (push w e τ) Φ.toL2) s x = (tT w e τ (F s) : Pos n → ℂ) x
    change (tT w e τ (F s) : Pos n → ℂ) x = _ at a3
    rw [a1, a3, fm, ← pj_push h hτ.le, ← a2]
  set P := (AntisymL2 n).orthogonalProjectionOnto with hP
  refine ⟨P d0, ?_, fun Φ' v hΦ => ?_⟩
  · have h1 : HasDerivAt (fun τ => P (X τ)) (P d0) t :=
      (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hXd
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ τ in 𝓝 t, |τ| < 1 / 4 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds ht
    filter_upwards [h2] with τ hτ
    rw [← heq τ hτ]
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
  have h1 : (inner ℂ v.toL2 (P d0) : ℂ) = inner ℂ (v.toL2 : L2Spin n) d0 :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v.toL2 d0
  rw [h1, PiLp.inner_apply, formG_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hint : ∀ j : Fin n, Integrable
      (fun x => conj (v.ψ s x) * ∑ l, bH h (t : ℂ) j l x * qv Φ' j s l x) volume := by
    intro j
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun l _ => integrable_term j s none l _ v Φ'
  rw [← integral_finsetSum _ fun j _ => hint j, L2.inner_def]
  refine integral_congr_ae ?_
  have hm := motion h ht.le
  have hch : ∀ᵐ x : Pos n, ∀ j a, ((pj (push w e t) x : ℝ) : ℂ)
      * Φ.grad j a s (pm (push w e t) x) = pg h (t : ℂ) Φ' j a s x :=
    eventually_all.2 fun j => eventually_all.2 fun a => chain h hU ht.le Φ Φ' hΦ j a s
  have hD : ∀ᵐ x : Pos n, ∀ j, fm w e t (DF s j) x = fm w e t (dPhi e Φ j s) x :=
    eventually_all.2 fun j => fm_congr h ht.le (memLp_dPhi (e := e) Φ j s).coeFn_toLp
  filter_upwards [v.coeFn_toL2 s, coeFn_sS h ht.le (F s) (DF s), hch, hD,
    fm_congr h ht.le (Φ.ψ_memLp s).coeFn_toLp, moved_val h ht.le Φ Φ' hΦ s]
    with x a1 a2 a3 a4 a5 a6
  have h2 : (d0 s : Pos n → ℂ) x = ∑ j, ∑ l, bH h (t : ℂ) j l x * qv Φ' j s l x := by
    change (sS h t (F s) (DF s) : Pos n → ℂ) x = _
    rw [a2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : fm w e t (F s) x = Φ'.ψ s x := by
      rw [show fm w e t (F s) x = fm w e t (Φ.ψ s) x from a5, a6, fm, pj_push h ht.le]
    have h4 : fm w e t (DF s j) x = ∑ a, (e a : ℂ) * pg h (t : ℂ) Φ' j a s x := by
      rw [a4 j, fm, dPhi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← a3 j a, pj_push h ht.le]
      ring
    rw [h3, h4, gen_alg h ht.le]
  have h5 : ((v.toL2 : L2Spin n) s : Pos n → ℂ) x = v.ψ s x := a1
  rw [RCLike.inner_apply, h2, h5, mul_comm, Finset.mul_sum]

end MovedKinAux

/-- The kinetic form under a motion is holomorphic in `t`, with a local bound. -/
theorem moved_kin : ∃ C r₁ : ℝ, 0 ≤ C ∧ 0 < r₁ ∧ r₁ ≤ 1 / 2 ∧
    ∀ (U : Set E3), MeasurableSet U → Bornology.IsBounded U →
      ∀ (n : ℕ) (mol : Molecule) (w : E3 → ℝ) (e : E3), IsPush U mol w e →
        ∃ A : ℂ → FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ,
          DifferentiableOn ℂ A (Metric.ball 0 r₁) ∧
          (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ Φ Ψ : H1State n,
            ‖A t Φ.toForm Ψ.toForm - A 0 Φ.toForm Ψ.toForm‖
              ≤ C * ‖t‖ * Real.sqrt (loc U Φ) * Real.sqrt (loc U Ψ)) ∧
          ∀ t : ℝ, |t| < r₁ → ∀ Φ Ψ Φ' Ψ' : H1State n, Φ'.toL2 = moved (push w e t) Φ.toL2 →
            Ψ'.toL2 = moved (push w e t) Ψ.toL2 → A t Φ'.toForm Ψ'.toForm
              = (1 / 2 : ℂ) * ∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x :=
  by
  refine ⟨18, 1 / 4, by norm_num, by norm_num, by norm_num, fun U hUm hU n mol w e h => ?_⟩
  refine ⟨MovedKinAux.formA h n, MovedKinAux.diff_formA h, fun t ht Φ Ψ => ?_,
    fun t ht Φ Ψ Φ' Ψ' hΦ hΨ => MovedKinAux.formA_moved h hU ht.le Φ Ψ Φ' Ψ' hΦ hΨ⟩
  rw [mem_ball_zero_iff] at ht
  exact MovedKinAux.formA_bound h hUm ht.le Φ Ψ

/-- The generator of the motion is holomorphic in `t`, with a local bound. -/
theorem moved_deriv : ∃ C r₁ : ℝ, 0 ≤ C ∧ 0 < r₁ ∧ r₁ ≤ 1 / 2 ∧
    ∀ (U : Set E3), MeasurableSet U → Bornology.IsBounded U →
      ∀ (n : ℕ) (mol : Molecule) (w : E3 → ℝ) (e : E3), IsPush U mol w e →
        ∃ G : ℂ → FormSpace n →L⋆[ℂ] FormSpace n →L[ℂ] ℂ,
          DifferentiableOn ℂ G (Metric.ball 0 r₁) ∧
          (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ Φ Ψ : H1State n, ‖G t Φ.toForm Ψ.toForm‖
              ≤ C * Real.sqrt (loc U Φ) * Real.sqrt (loc U Ψ)) ∧
          ∀ (Φ : H1State n) (t : ℝ), |t| < r₁ → ∃ d : Sec n,
            HasDerivAt (fun t : ℝ => moved (push w e t) Φ.toL2) d t ∧
              ∀ Φ' v : H1State n, Φ'.toL2 = moved (push w e t) Φ.toL2 →
                (inner ℂ v.toL2 d : ℂ) = G t v.toForm Φ'.toForm := by
  refine ⟨4, 1 / 4, by norm_num, by norm_num, by norm_num, fun U hUm hU n mol w e h => ?_⟩
  refine ⟨MovedKinAux.formG h n, MovedKinAux.diff_formG h, fun t ht Φ Ψ => ?_,
    fun Φ t ht => MovedKinAux.deriv_formG h hU ht Φ⟩
  rw [mem_ball_zero_iff] at ht
  exact MovedKinAux.formG_bound h hUm ht.le Φ Ψ

end Results.Wall
