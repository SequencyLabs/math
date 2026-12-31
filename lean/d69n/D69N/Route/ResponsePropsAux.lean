/-
D69N formalization, the route to `WitnessHartree`: auxiliary facts for the parts (c), (d) of node Q1
(`D69N/Route/ResponseProps.lean`): solutions of `(-½Δ + V) w = G` multiplied by a bounded smooth
function, and moments of such solutions.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.ResponseGap

/-!
# Moments of the solutions of `(-½Δ + V) w = G`

`V = labPot C R c` is a labelled Coulomb potential, `w ∈ H¹((ℝ³)^N)`, `G ∈ L²`.

* `ResponseProps.IsMult ρ`: `ρ` is a real smooth function, bounded with bounded derivatives;
  `ResponseProps.mulR hρ w` is the product `ρ w` in `H¹`.
* `ResponseProps.labForm_eq_of_weakEq`: the weak equation holds against all functions in `H¹`.
* `ResponseProps.sform_mulR`: if `(-½Δ + V) w = G` weakly, then
  `form_V(ρ w) = Re ∫ ρ² conj(w) G + ½ ∑_{j,a} ∫ |∂_{ja}ρ|² |w|²`.
* `ResponseProps.weighted_bound`, `ResponseProps.memLp_of_mults`: consequences for functions with
  `form_V(ρ w) ≥ γ ‖ρ w‖²`, and the limit `ρ_n → r`, which gives `r w ∈ L²`.
* `ResponseProps.wt ε i`: the bounded smooth approximation `t/(1 + ε t)`, `t = √(|x_i|² + ε²)`, of
  `|x_i|`, with `|∇(wt ε i)| ≤ 1`.
* `ResponseProps.conjH`: the complex conjugate of a function in `H¹`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

namespace ResponseProps

variable {N : ℕ}

/-! ## Bounded smooth multipliers -/

/-- The derivative of a real function `ρ` in the coordinate `a` of electron `j`. -/
noncomputable def rd (ρ : Pos N → ℝ) (j : Fin N) (a : Fin 3) (x : Pos N) : ℝ :=
  fderiv ℝ ρ x (Pi.single j (EuclideanSpace.single a (1 : ℝ)))

theorem partialDeriv_ofReal {ρ : Pos N → ℝ} (h : Differentiable ℝ ρ) (j : Fin N) (a : Fin 3)
    (x : Pos N) : partialDeriv (fun x => (ρ x : ℂ)) j a x = (rd ρ j a x : ℂ) := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (h x).hasFDerivAt
  have e : (fun x => (ρ x : ℂ)) = Complex.ofRealCLM ∘ ρ := rfl
  rw [partialDeriv, e, h1.fderiv]
  rfl

/-- A real smooth function, bounded with bounded first derivatives. -/
structure IsMult (ρ : Pos N → ℝ) : Prop where
  /-- `ρ` is smooth. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- `ρ` is bounded. -/
  bdd : ∃ M, ∀ x, |ρ x| ≤ M
  /-- The derivatives of `ρ` are bounded. -/
  bdd' : ∃ M, ∀ j a x, |rd ρ j a x| ≤ M

theorem IsMult.continuous_rd {ρ : Pos N → ℝ} (h : IsMult ρ) (j : Fin N) (a : Fin 3) :
    Continuous (rd ρ j a) :=
  (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem rd_mul {ρ σ : Pos N → ℝ} (hρ : Differentiable ℝ ρ) (hσ : Differentiable ℝ σ) (j : Fin N)
    (a : Fin 3) (x : Pos N) :
    rd (fun x => ρ x * σ x) j a x = ρ x * rd σ j a x + σ x * rd ρ j a x := by
  rw [rd, fderiv_fun_mul (hρ x) (hσ x)]
  rfl

/-- The product of two multipliers is a multiplier. -/
theorem IsMult.mul {ρ σ : Pos N → ℝ} (hρ : IsMult ρ) (hσ : IsMult σ) :
    IsMult fun x => ρ x * σ x where
  smooth := hρ.smooth.mul hσ.smooth
  bdd := by
    obtain ⟨M, hM⟩ := hρ.bdd
    obtain ⟨K, hK⟩ := hσ.bdd
    refine ⟨M * K, fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hM x) (hK x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
  bdd' := by
    obtain ⟨M, hM⟩ := hρ.bdd
    obtain ⟨K, hK⟩ := hσ.bdd
    obtain ⟨M', hM'⟩ := hρ.bdd'
    obtain ⟨K', hK'⟩ := hσ.bdd'
    refine ⟨M * K' + K * M', fun j a x => ?_⟩
    rw [rd_mul (hρ.smooth.differentiable (by simp)) (hσ.smooth.differentiable (by simp))]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hM x) (hK' j a x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
    · rw [abs_mul]
      exact mul_le_mul (hK x) (hM' j a x) (abs_nonneg _) ((abs_nonneg _).trans (hK x))

/-- A bounded continuous function times an `L²` function is in `L²`. -/
theorem memLp_bdd_mul {m : Pos N → ℝ} (hm : Continuous m) (hb : ∃ M, ∀ x, |m x| ≤ M)
    {f : Pos N → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x => (m x : ℂ) * f x) 2 volume := by
  obtain ⟨M, hM⟩ := hb
  refine hf.of_le_mul (c := M)
    ((Complex.continuous_ofReal.comp hm).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- The product `ρ f` in `H¹`, with gradient `ρ ∇f + f ∇ρ`. -/
noncomputable def mulR {ρ : Pos N → ℝ} (hρ : IsMult ρ) (f : H1Fun N) : H1Fun N where
  ψ := fun x => (ρ x : ℂ) * f.ψ x
  grad := fun j a x => (ρ x : ℂ) * f.grad j a x + (rd ρ j a x : ℂ) * f.ψ x
  ψ_memLp := memLp_bdd_mul hρ.smooth.continuous hρ.bdd f.ψ_memLp
  grad_memLp := fun j a => (memLp_bdd_mul hρ.smooth.continuous hρ.bdd (f.grad_memLp j a)).add
    (memLp_bdd_mul (hρ.continuous_rd j a) (hρ.bdd'.imp fun _ h => h j a) f.ψ_memLp)
  weak := fun j a => by
    have h := (f.weak j a).smooth_mul _ (Complex.ofRealCLM.contDiff.comp hρ.smooth)
      (f.ψ_memLp.locallyIntegrable one_le_two) ((f.grad_memLp j a).locallyIntegrable one_le_two)
    have e : ∀ x, partialDeriv (Complex.ofRealCLM ∘ ρ) j a x = (rd ρ j a x : ℂ) :=
      partialDeriv_ofReal (hρ.smooth.differentiable (by simp)) j a
    simp only [e] at h
    exact h

theorem norm_ofReal_mul_sq (r : ℝ) (z : ℂ) : ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

theorem nSq_mulR {ρ : Pos N → ℝ} (hρ : IsMult ρ) (f : H1Fun N) :
    (mulR hρ f).nSq = ∫ x, ρ x ^ 2 * ‖f.ψ x‖ ^ 2 := by
  simp only [H1Fun.nSq, mulR, norm_ofReal_mul_sq]

/-! ## The weak equation against functions in `H¹` -/

/-- If `(-½Δ + V) w = G` weakly, `G ∈ L²`, then `a_V(f, w) = ∫ conj(f) G` for all `f ∈ H¹`. -/
theorem labForm_eq_of_weakEq {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c : ℝ}
    {w : H1Fun N} {G : Pos N → ℂ} (hG : MemLp G 2 volume) (h : WeakEq (labPot C R c) w G)
    (f : H1Fun N) : ScalarSpace.labForm C R c f.toS w.toS = ∫ x, conj (f.ψ x) * G x := by
  rw [ScalarSpace.labForm_hermitian, (weakEq_iff_labForm C R c w hG).1 h, inner_conj_symm,
    ScalarSpace.incl_toS, inner_toLp]

/-- `Re (conj(ρ² g + 2 ρ d w) g) = |ρ g + d w|² - d² |w|²` for real `ρ`, `d`. -/
theorem re_commutator (ρ d : ℝ) (g w : ℂ) :
    (conj (((ρ * ρ : ℝ) : ℂ) * g + ((ρ * d + ρ * d : ℝ) : ℂ) * w) * g).re
      = ‖(ρ : ℂ) * g + (d : ℂ) * w‖ ^ 2 - d ^ 2 * ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  ring

/-- **The commutator identity.**  If `(-½Δ + V) w = G` weakly, `V` a labelled Coulomb potential,
`G ∈ L²`, and `ρ` is real, smooth, bounded with bounded derivatives, then
`form_V(ρ w) = Re ∫ conj(ρ w) ρ G + ½ ∑_{j,a} ∫ (∂_{ja}ρ)² |w|²`. -/
theorem sform_mulR {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c : ℝ}
    {w : H1Fun N} {G : Pos N → ℂ} (hG : MemLp G 2 volume) (h : WeakEq (labPot C R c) w G)
    {ρ : Pos N → ℝ} (hρ : IsMult ρ) :
    sform (labPot C R c) (mulR hρ w)
      = (∫ x, conj ((ρ x : ℂ) * w.ψ x) * ((ρ x : ℂ) * G x)).re
        + 1 / 2 * ∑ j, ∑ a, ∫ x, rd ρ j a x ^ 2 * ‖w.ψ x‖ ^ 2 := by
  have hd := hρ.smooth.differentiable (n := ∞) (by simp)
  have h1 := labForm_eq_of_weakEq hG h (mulR (hρ.mul hρ) w)
  rw [ScalarSpace.labForm_toS] at h1
  have e1 : ∫ x, conj ((mulR (hρ.mul hρ) w).ψ x) * G x
      = ∫ x, conj ((ρ x : ℂ) * w.ψ x) * ((ρ x : ℂ) * G x) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [mulR, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have e2 : ∀ j a, (∫ x, conj ((mulR (hρ.mul hρ) w).grad j a x) * w.grad j a x).re
      = (∫ x, ‖(mulR hρ w).grad j a x‖ ^ 2) - ∫ x, rd ρ j a x ^ 2 * ‖w.ψ x‖ ^ 2 := fun j a => by
    have i1 := integrable_conj_mul ((mulR (hρ.mul hρ) w).grad_memLp j a) (w.grad_memLp j a)
    have i2 := ((memLp_two_iff _).1 ((mulR hρ w).grad_memLp j a)).2
    have i3 := ((memLp_two_iff _).1 (memLp_bdd_mul (hρ.continuous_rd j a)
      (hρ.bdd'.imp fun _ h => h j a) w.ψ_memLp)).2
    simp only [norm_ofReal_mul_sq] at i3
    rw [← integral_sub i2 i3]
    refine (integral_re i1).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    simp only [mulR, rd_mul hd hd]
    exact re_commutator _ _ _ _
  have e3 : ∫ x, (labPot C R c x : ℂ) * (conj ((mulR (hρ.mul hρ) w).ψ x) * w.ψ x)
      = ((∫ x, labPot C R c x * ‖(mulR hρ w).ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h2 := Complex.conj_mul' (w.ψ x)
    simp only [mulR, map_mul, Complex.conj_ofReal, norm_ofReal_mul_sq]
    push_cast
    rw [← h2]
    ring
  have h2 := congrArg Complex.re h1
  rw [e1, e3, Complex.add_re, Complex.ofReal_re] at h2
  have e4 : (1 / 2 * ∑ j, ∑ a, ∫ x, conj ((mulR (hρ.mul hρ) w).grad j a x) * w.grad j a x : ℂ).re
      = 1 / 2 * ∑ j, ∑ a, ((∫ x, ‖(mulR hρ w).grad j a x‖ ^ 2)
        - ∫ x, rd ρ j a x ^ 2 * ‖w.ψ x‖ ^ 2) := by
    simp only [← e2, ← Complex.re_sum]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  rw [e4] at h2
  simp only [Finset.sum_sub_distrib] at h2
  rw [sform, ← h2]
  ring

/-! ## Weighted bounds -/

/-- Cauchy–Schwarz: `Re ∫ conj(f) g ≤ ‖f‖ ‖g‖`. -/
theorem re_integral_conj_mul_le {f g : Pos N → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, conj (f x) * g x).re ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  rw [← inner_toLp hf hg, ← norm_toLp_sq hf, ← norm_toLp_sq hg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- **Weighted bound.**  If `(-½Δ + V) w = G` and `form_V(ρ w) ≥ γ ‖ρ w‖²`, then
`γ ‖ρ w‖² ≤ ‖ρ w‖ ‖ρ G‖ + ½ ∫ |∇ρ|² |w|²`. -/
theorem weighted_bound {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c γ : ℝ}
    {w : H1Fun N} {G : Pos N → ℂ} (hG : MemLp G 2 volume) (h : WeakEq (labPot C R c) w G)
    {ρ : Pos N → ℝ} (hρ : IsMult ρ)
    (hγ : γ * (mulR hρ w).nSq ≤ sform (labPot C R c) (mulR hρ w)) :
    γ * ∫ x, ρ x ^ 2 * ‖w.ψ x‖ ^ 2 ≤ Real.sqrt (∫ x, ρ x ^ 2 * ‖w.ψ x‖ ^ 2)
        * Real.sqrt (∫ x, ρ x ^ 2 * ‖G x‖ ^ 2)
      + 1 / 2 * ∑ j, ∑ a, ∫ x, rd ρ j a x ^ 2 * ‖w.ψ x‖ ^ 2 := by
  have h1 := re_integral_conj_mul_le (memLp_bdd_mul hρ.smooth.continuous hρ.bdd w.ψ_memLp)
    (memLp_bdd_mul hρ.smooth.continuous hρ.bdd hG)
  rw [nSq_mulR, sform_mulR hG h] at hγ
  simp only [norm_ofReal_mul_sq] at h1
  linarith

/-- `γ t ≤ √t A + B` with `γ > 0` implies `t ≤ A²/γ² + 2B/γ`. -/
theorem le_of_mul_le_sqrt {γ t A B : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (h : γ * t ≤ Real.sqrt t * A + B) : t ≤ A ^ 2 / γ ^ 2 + 2 * B / γ := by
  have h1 := Real.sq_sqrt ht
  have h2 : 2 * γ * (Real.sqrt t * A) ≤ γ ^ 2 * t + A ^ 2 := by
    nlinarith [sq_nonneg (γ * Real.sqrt t - A)]
  have h3 : γ ^ 2 * t ≤ A ^ 2 + 2 * γ * B := by nlinarith
  have e : A ^ 2 / γ ^ 2 + 2 * B / γ = (A ^ 2 + 2 * γ * B) / γ ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

theorem integral_sq_mul_mono {f : Pos N → ℂ} {ρ σ : Pos N → ℝ}
    (hσ : MemLp (fun x => (σ x : ℂ) * f x) 2 volume) (h : ∀ x, |ρ x| ≤ σ x) :
    ∫ x, ρ x ^ 2 * ‖f x‖ ^ 2 ≤ ∫ x, σ x ^ 2 * ‖f x‖ ^ 2 := by
  have i := ((memLp_two_iff _).1 hσ).2
  simp only [norm_ofReal_mul_sq] at i
  refine integral_mono_of_nonneg (.of_forall fun x => by positivity) i (.of_forall fun x => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

/-- The gradient term is at most `½ ∫ τ² |w|²` if `|∇ρ| ≤ τ`. -/
theorem sum_integral_rd_le {ρ τ : Pos N → ℝ} (hρ : IsMult ρ) {w : Pos N → ℂ}
    (hw : MemLp w 2 volume) (hτw : MemLp (fun x => (τ x : ℂ) * w x) 2 volume)
    (hτ : ∀ x, ∑ j, ∑ a, rd ρ j a x ^ 2 ≤ τ x ^ 2) :
    ∑ j, ∑ a, ∫ x, rd ρ j a x ^ 2 * ‖w x‖ ^ 2 ≤ ∫ x, τ x ^ 2 * ‖w x‖ ^ 2 := by
  have i : ∀ j a, Integrable fun x => rd ρ j a x ^ 2 * ‖w x‖ ^ 2 := fun j a => by
    have := ((memLp_two_iff _).1 (memLp_bdd_mul (hρ.continuous_rd j a)
      (hρ.bdd'.imp fun _ h => h j a) hw)).2
    simpa only [norm_ofReal_mul_sq] using this
  have i' := ((memLp_two_iff _).1 hτw).2
  simp only [norm_ofReal_mul_sq] at i'
  simp only [← integral_finsetSum _ fun a _ => i _ a]
  rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => i j a]
  refine integral_mono (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => i j a)
    i' fun x => ?_
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hτ x) (sq_nonneg _)

/-- **Moments of solutions.**  Let `(-½Δ + V) w = G`, and let `ρ_n` be bounded smooth functions with
`form_V(ρ_n w) ≥ γ ‖ρ_n w‖²`, `|ρ_n| ≤ σ`, `|∇ρ_n| ≤ τ`, `ρ_n → r` pointwise, where `σ G ∈ L²` and
`τ w ∈ L²`.  Then `r w ∈ L²`. -/
theorem memLp_of_mults {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c γ : ℝ}
    (hγ : 0 < γ) {w : H1Fun N} {G : Pos N → ℂ} (hG : MemLp G 2 volume)
    (h : WeakEq (labPot C R c) w G) {ρ : ℕ → Pos N → ℝ} (hρ : ∀ n, IsMult (ρ n))
    (hgap : ∀ n, γ * (mulR (hρ n) w).nSq ≤ sform (labPot C R c) (mulR (hρ n) w))
    {σ τ r : Pos N → ℝ} (hσ : ∀ n x, |ρ n x| ≤ σ x)
    (hτ : ∀ n x, ∑ j, ∑ a, rd (ρ n) j a x ^ 2 ≤ τ x ^ 2)
    (hσG : MemLp (fun x => (σ x : ℂ) * G x) 2 volume)
    (hτw : MemLp (fun x => (τ x : ℂ) * w.ψ x) 2 volume) (hr : Continuous r)
    (hlim : ∀ x, Filter.Tendsto (fun n => ρ n x) Filter.atTop (nhds (r x))) :
    MemLp (fun x => (r x : ℂ) * w.ψ x) 2 volume := by
  have i : ∀ n, Integrable fun x => ρ n x ^ 2 * ‖w.ψ x‖ ^ 2 := fun n => by
    have := ((memLp_two_iff _).1 (memLp_bdd_mul (hρ n).smooth.continuous (hρ n).bdd w.ψ_memLp)).2
    simpa only [norm_ofReal_mul_sq] using this
  set A := Real.sqrt (∫ x, σ x ^ 2 * ‖G x‖ ^ 2)
  set B := 1 / 2 * ∫ x, τ x ^ 2 * ‖w.ψ x‖ ^ 2
  have hb : ∀ n, ∫ x, ρ n x ^ 2 * ‖w.ψ x‖ ^ 2 ≤ A ^ 2 / γ ^ 2 + 2 * B / γ := fun n => by
    refine le_of_mul_le_sqrt hγ (integral_nonneg fun x => by positivity) ?_
    refine (weighted_bound hG h (hρ n) (hgap n)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_sq_mul_mono hσG (hσ n)))
        (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_left (sum_integral_rd_le (hρ n) w.ψ_memLp hτw (hτ n))
        (by norm_num)
  have hm : AEStronglyMeasurable (fun x => (r x : ℂ) * w.ψ x) volume :=
    (Complex.continuous_ofReal.comp hr).aestronglyMeasurable.mul w.ψ_memLp.aestronglyMeasurable
  refine (memLp_two_iff _).2 ⟨hm, ?_⟩
  refine (integrable_and_integral_le_of_ae_tendsto i (fun n => .of_forall fun x => by positivity)
    hb (hm.norm.pow 2) (.of_forall fun x => sq_nonneg _) (.of_forall fun x => .inr ?_)).1
  change Filter.Tendsto _ _ (nhds (‖(r x : ℂ) * w.ψ x‖ ^ 2))
  rw [norm_ofReal_mul_sq]
  exact ((hlim x).pow 2).mul_const _

/-- The limit of the weighted bounds: if in addition `r G`, `σ w ∈ L²`, then
`γ ‖r w‖² ≤ ‖r w‖ ‖r G‖ + ½ ∫ τ² |w|²`. -/
theorem weighted_bound_lim {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c γ : ℝ}
    {w : H1Fun N} {G : Pos N → ℂ} (hG : MemLp G 2 volume)
    (h : WeakEq (labPot C R c) w G) {ρ : ℕ → Pos N → ℝ} (hρ : ∀ n, IsMult (ρ n))
    (hgap : ∀ n, γ * (mulR (hρ n) w).nSq ≤ sform (labPot C R c) (mulR (hρ n) w))
    {σ τ r : Pos N → ℝ} (hσ : ∀ n x, |ρ n x| ≤ σ x)
    (hτ : ∀ n x, ∑ j, ∑ a, rd (ρ n) j a x ^ 2 ≤ τ x ^ 2)
    (hσG : MemLp (fun x => (σ x : ℂ) * G x) 2 volume)
    (hσw : MemLp (fun x => (σ x : ℂ) * w.ψ x) 2 volume)
    (hτw : MemLp (fun x => (τ x : ℂ) * w.ψ x) 2 volume)
    (hlim : ∀ x, Filter.Tendsto (fun n => ρ n x) Filter.atTop (nhds (r x))) :
    γ * ∫ x, r x ^ 2 * ‖w.ψ x‖ ^ 2 ≤ Real.sqrt (∫ x, r x ^ 2 * ‖w.ψ x‖ ^ 2)
        * Real.sqrt (∫ x, r x ^ 2 * ‖G x‖ ^ 2) + 1 / 2 * ∫ x, τ x ^ 2 * ‖w.ψ x‖ ^ 2 := by
  have key : ∀ {f : Pos N → ℂ}, MemLp f 2 volume → MemLp (fun x => (σ x : ℂ) * f x) 2 volume →
      Filter.Tendsto (fun n => ∫ x, ρ n x ^ 2 * ‖f x‖ ^ 2) Filter.atTop
        (nhds (∫ x, r x ^ 2 * ‖f x‖ ^ 2)) := by
    intro f hf hσf
    have i := ((memLp_two_iff _).1 hσf).2
    simp only [norm_ofReal_mul_sq] at i
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) i
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ((hlim x).pow 2).mul_const _)
    · exact ((hρ n).smooth.continuous.aestronglyMeasurable.pow 2).mul
        (hf.aestronglyMeasurable.norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hσ n x) 2
  have l1 := key w.ψ_memLp hσw
  have l2 := key hG hσG
  refine le_of_tendsto_of_tendsto' (l1.const_mul γ)
    ((l1.sqrt.mul l2.sqrt).add_const _) fun n => ?_
  exact (weighted_bound hG h (hρ n) (hgap n)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_integral_rd_le (hρ n) w.ψ_memLp hτw (hτ n)) (by norm_num)))

/-! ## The regularised length of the position of one electron -/

open CoulombSmooth

/-- `t/(1 + ε t)` with `t = √(|x_i|² + ε²)`: a bounded smooth approximation of `|x_i|`. -/
noncomputable def wt (ε : ℝ) (i : Fin N) (x : Pos N) : ℝ :=
  regNorm ε (x i) / (1 + ε * regNorm ε (x i))

theorem wt_den_pos {ε : ℝ} (hε : 0 < ε) (z : E3) : 0 < 1 + ε * regNorm ε z := by
  have := regNorm_pos hε z
  positivity

theorem wt_nonneg {ε : ℝ} (hε : 0 < ε) (i : Fin N) (x : Pos N) : 0 ≤ wt ε i x :=
  div_nonneg (regNorm_pos hε _).le (wt_den_pos hε _).le

/-- `0 ≤ wt ε i x ≤ |x_i| + 1` for `ε ≤ 1`. -/
theorem abs_wt_le {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (i : Fin N) (x : Pos N) :
    |wt ε i x| ≤ ‖x i‖ + 1 := by
  rw [abs_of_nonneg (wt_nonneg hε i x)]
  refine (div_le_self (regNorm_pos hε _).le ?_).trans (HydrogenGap.regNorm_le hε.le h1 _)
  have := regNorm_pos hε (x i)
  nlinarith

theorem hasFDerivAt_regNorm {ε : ℝ} (hε : 0 < ε) (z : E3) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (regNorm ε) D z ∧
      ∀ a, D (EuclideanSpace.single a 1) = regField ε a z := by
  have hs : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hq : Real.sqrt (‖z‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h1 : HasFDerivAt (fun w : E3 => ‖w‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const _
  refine ⟨_, h1.sqrt hs.ne', fun a => ?_⟩
  simp [regField, regNorm, EuclideanSpace.inner_single_right]
  field_simp

/-- The derivatives of `wt`. -/
theorem rd_wt {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (a : Fin 3) (x : Pos N) :
    rd (wt ε i) j a x
      = if j = i then regField ε a (x i) / (1 + ε * regNorm ε (x i)) ^ 2 else 0 := by
  obtain ⟨D, hD, hDa⟩ := hasFDerivAt_regNorm hε (x i)
  have h1 := hD.comp x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have hp := wt_den_pos hε (x i)
  have h2 : HasDerivAt (fun t : ℝ => t / (1 + ε * t)) (1 / (1 + ε * regNorm ε (x i)) ^ 2)
      (regNorm ε (x i)) := by
    have h3 := (hasDerivAt_id (regNorm ε (x i))).div
      (((hasDerivAt_id (regNorm ε (x i))).const_mul ε).const_add 1) hp.ne'
    refine h3.congr_deriv ?_
    simp only [id, one_mul, mul_one]
    congr 1
    ring
  have h3 := h2.comp_hasFDerivAt x h1
  have e : (fun t : ℝ => t / (1 + ε * t)) ∘ (regNorm ε ∘ fun x : Pos N => x i) = wt ε i := rfl
  rw [e] at h3
  rw [rd, h3.fderiv]
  by_cases hj : j = i
  · subst hj
    simp [hDa]
    ring
  · simp [hj]

/-- `wt ε i` is a bounded smooth function with bounded derivatives. -/
theorem isMult_wt {ε : ℝ} (hε : 0 < ε) (i : Fin N) : IsMult (wt (N := N) ε i) where
  smooth := by
    have h0 : ContDiff ℝ ∞ fun x : Pos N => regNorm ε (x i) :=
      (HydrogenGap.contDiff_regNorm hε).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i).contDiff
    exact h0.div (contDiff_const.add (contDiff_const.mul h0)) fun x => (wt_den_pos hε _).ne'
  bdd := ⟨1 / ε, fun x => by
    have := regNorm_pos hε (x i)
    rw [abs_of_nonneg (wt_nonneg hε i x), wt, div_le_div_iff₀ (wt_den_pos hε _) hε]
    linarith⟩
  bdd' := ⟨1, fun j a x => by
    rw [rd_wt hε]
    split_ifs with hj
    · have hq := regNorm_pos hε (x i)
      rw [abs_div, abs_of_nonneg (sq_nonneg (1 + ε * regNorm ε (x i)))]
      refine div_le_one_of_le₀ ((abs_regField_le_one hε a _).trans ?_) (sq_nonneg _)
      nlinarith [mul_pos hε hq]
    · simp⟩

/-- `|∇(wt ε i)| ≤ 1`. -/
theorem sum_rd_wt_le {ε : ℝ} (hε : 0 < ε) (i : Fin N) (x : Pos N) :
    ∑ j, ∑ a, rd (wt ε i) j a x ^ 2 ≤ 1 := by
  have hq := regNorm_pos hε (x i)
  have hp := wt_den_pos hε (x i)
  have h1 : ∀ j a, rd (wt ε i) j a x ^ 2 ≤ if j = i then regField ε a (x i) ^ 2 else 0 :=
    fun j a => by
      rw [rd_wt hε]
      split_ifs with hj
      · rw [div_pow]
        refine div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ ?_))
        nlinarith [mul_pos hε hq]
      · simp
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => h1 j a).trans ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simpa using sum_sq_regField_le_one hε (x i)

/-- The sequence `ε_n = 1/(n+1)`. -/
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_le_one (n : ℕ) : eps n ≤ 1 := by
  unfold eps
  exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])

/-- `wt ε_n i x → |x_i|`. -/
theorem tendsto_wt (i : Fin N) (x : Pos N) :
    Filter.Tendsto (fun n => wt (eps n) i x) Filter.atTop (nhds ‖x i‖) := by
  have hc : ContinuousAt (fun ε : ℝ => regNorm ε (x i) / (1 + ε * regNorm ε (x i))) 0 := by
    refine ContinuousAt.div ?_ ?_ (by simp) <;> (unfold regNorm; fun_prop)
  have h := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [regNorm_zero, zero_mul, add_zero, div_one] at h
  exact h

/-! ## Complex conjugation -/

theorem hasWeakPartial_conj {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h : HasWeakPartial f g j a) :
    HasWeakPartial (fun x => conj (f x)) (fun x => conj (g x)) j a := by
  intro φ hφ
  have h1 := congrArg (starRingEnd ℂ) (h _ hφ.conj)
  simpa only [partialDeriv_conj hφ, map_neg, ← integral_conj, map_mul, Complex.conj_conj] using h1

/-- The complex conjugate of a function in `H¹`. -/
noncomputable def conjH (f : H1Fun N) : H1Fun N where
  ψ := fun x => conj (f.ψ x)
  grad := fun j a x => conj (f.grad j a x)
  ψ_memLp := f.ψ_memLp.star
  grad_memLp := fun j a => (f.grad_memLp j a).star
  weak := fun j a => hasWeakPartial_conj (f.weak j a)

/-- If `(-½Δ + V) f = G`, `V` real, then `(-½Δ + V) conj(f) = conj(G)`. -/
theorem weakEq_conjH {V : Pos N → ℝ} {f : H1Fun N} {G : Pos N → ℂ} (h : WeakEq V f G) :
    WeakEq V (conjH f) fun x => conj (G x) := by
  intro φ hφ
  have h1 := congrArg (starRingEnd ℂ) (h _ hφ.conj)
  simp only [partialDeriv_conj hφ, map_add, map_sum, map_mul, ← integral_conj, Complex.conj_conj,
    Complex.conj_ofReal, map_div₀, map_one, map_ofNat] at h1
  exact h1

end ResponseProps

end D69N
