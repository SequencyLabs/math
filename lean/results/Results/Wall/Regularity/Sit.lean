import Results.Wall.Regularity.Laplace
import D69N.Route.OperatorCoreAuxHardy
import D69N.Spectrum.HamiltonianAux

/-! Package A37, helpers: the state of a situation solves its equation in `H²`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin coulomb nuclearRepulsion
  partialDeriv IsTestFunction HasWeakPartial)

noncomputable section

namespace Results.Wall.Reg

variable {N : ℕ}

/-! ### The Coulomb potential times the state -/

/-- Hardy: `ψ / |r|` is in `L²`. -/
theorem memLp_hardy {ψ : Pos N → ℂ} {grad : Fin 3 → Pos N → ℂ} {j : Fin N}
    (hψ : MemLp ψ 2 volume) (hg : ∀ a, MemLp (grad a) 2 volume)
    (hw : ∀ a, HasWeakPartial ψ (grad a) j a) {r : Pos N → E3} (hr : Differentiable ℝ r)
    (hrv : ∀ (x : Pos N) (a : Fin 3),
      fderiv ℝ r x (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    MemLp (fun x => ((1 / ‖r x‖ : ℝ) : ℂ) * ψ x) 2 volume := by
  have h := (D69N.integral_norm_sq_div_norm_sq_le_of_hasWeakPartial ψ grad j hψ hg hw hr hrv).1
  have m : AEStronglyMeasurable (fun x => ((1 / ‖r x‖ : ℝ) : ℂ) * ψ x) volume := by
    have h1 : Measurable fun x => ((1 / ‖r x‖ : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_const.div hr.continuous.norm.measurable)
    exact h1.aestronglyMeasurable.mul hψ.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm m).2 (h.congr (ae_of_all _ fun x => ?_))
  change _ = ‖((1 / ‖r x‖ : ℝ) : ℂ) * ψ x‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

/-- The Coulomb potential times a state is in `L²`. -/
theorem memLp_coulomb (mol : Molecule) (Φ : H1State N) (s : Spin N) :
    MemLp (fun x => (coulomb mol N x : ℂ) * Φ.ψ s x) 2 volume := by
  have nuc : ∀ (j : Fin N) (y : E3),
      MemLp (fun x : Pos N => ((1 / ‖x j - y‖ : ℝ) : ℂ) * Φ.ψ s x) 2 volume := by
    intro j y
    have hr : Differentiable ℝ fun x : Pos N => x j - y := by fun_prop
    refine memLp_hardy (j := j) (grad := fun a => Φ.grad j a s) (r := fun x => x j - y)
      (Φ.ψ_memLp s) (fun a => Φ.grad_memLp j a s) (fun a => Φ.weak j a s) hr fun x a => ?_
    rw [fderiv_sub_const, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp
  have pair : ∀ (j k : Fin N), j ≠ k →
      MemLp (fun x : Pos N => ((1 / ‖x j - x k‖ : ℝ) : ℂ) * Φ.ψ s x) 2 volume := by
    intro j k hjk
    have hr : Differentiable ℝ fun x : Pos N => x j - x k := by fun_prop
    refine memLp_hardy (j := j) (grad := fun a => Φ.grad j a s) (r := fun x => x j - x k)
      (Φ.ψ_memLp s) (fun a => Φ.grad_memLp j a s) (fun a => Φ.weak j a s) hr fun x a => ?_
    have h := (hasFDerivAt_apply (𝕜 := ℝ) j x).sub (hasFDerivAt_apply (𝕜 := ℝ) k x)
    have e : (fun x : Pos N => x j - x k) = (fun x : Pos N => x j) - fun x : Pos N => x k := rfl
    rw [e, h.fderiv]
    simp [Pi.single_eq_of_ne hjk.symm]
  have e : (fun x => (coulomb mol N x : ℂ) * Φ.ψ s x) = fun x =>
      (-(∑ j, ∑ m, (mol.charge m : ℂ) * (((1 / ‖x j - mol.pos m‖ : ℝ) : ℂ) * Φ.ψ s x))
        + ∑ j, ∑ k with j < k, ((1 / ‖x j - x k‖ : ℝ) : ℂ) * Φ.ψ s x)
        + (nuclearRepulsion mol : ℂ) * Φ.ψ s x := by
    funext x
    simp only [coulomb, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum, add_mul,
      neg_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg ?_) rfl) rfl
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [div_eq_mul_inv, Complex.ofReal_mul, one_mul, Complex.ofReal_natCast]
    ring
  rw [e]
  refine (MemLp.add (MemLp.neg ?_) ?_).add ((Φ.ψ_memLp s).const_mul _)
  · exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun m _ =>
      (nuc j (mol.pos m)).const_mul _
  · exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k hk =>
      pair j k (ne_of_lt (Finset.mem_filter.1 hk).2)

/-! ### Antisymmetrised test functions -/

/-- The antisymmetrisation of `φ` placed at the spin configuration `s₀`. -/
def alt (φ : Pos N → ℂ) (s₀ s : Spin N) (x : Pos N) : ℂ :=
  ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0

/-- Each term of `alt` is a test function. -/
theorem isTest_term {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (s₀ s : Spin N)
    (π : Equiv.Perm (Fin N)) : IsTestFunction fun x =>
      ((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0 := by
  by_cases h : s ∘ π = s₀
  · simp only [ite_eq_left h]
    have := D69N.IsTestFunction.comp_perm hφ π
    exact ⟨contDiff_const.mul this.1, this.2.mul_left⟩
  · simp only [ite_eq_right h, mul_zero]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩

/-- `alt φ` is a test function. -/
theorem isTest_alt {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (s₀ s : Spin N) :
    IsTestFunction (alt φ s₀ s) := by
  refine ⟨ContDiff.sum fun π _ => (isTest_term hφ s₀ s π).1, ?_⟩
  have h := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
    (f := fun π x => ((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0)
    fun π _ => (isTest_term hφ s₀ s π).2
  have e : alt φ s₀ s = ∑ π : Equiv.Perm (Fin N), fun x =>
      ((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0 := by
    funext x
    simp only [alt, Finset.sum_apply]
  rw [e]
  exact h

/-- `alt φ` is antisymmetric. -/
theorem alt_antisymm (φ : Pos N → ℂ) (s₀ : Spin N) (σ : Equiv.Perm (Fin N)) (s : Spin N)
    (x : Pos N) : alt φ s₀ (s ∘ σ) (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * alt φ s₀ s x := by
  unfold alt
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  have e1 : (s ∘ σ) ∘ π = s ∘ (σ * π : Equiv.Perm (Fin N)) := rfl
  have e2 : (x ∘ σ) ∘ π = x ∘ (σ * π : Equiv.Perm (Fin N)) := rfl
  rw [Equiv.coe_mulLeft, e1, e2, Equiv.Perm.sign_mul, ← mul_assoc]
  congr 1
  have h : Equiv.Perm.sign σ * (Equiv.Perm.sign σ * Equiv.Perm.sign π) = Equiv.Perm.sign π := by
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  rw [← Int.cast_mul, ← Units.val_mul, h]

/-- Complex conjugation of `alt`. -/
theorem conj_alt (φ : Pos N → ℂ) (s₀ s : Spin N) (x : Pos N) :
    conj (alt (fun y => conj (φ y)) s₀ s x) = alt φ s₀ s x := by
  unfold alt
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs <;> simp [map_intCast]

/-- Pairing with an antisymmetrised function picks out one spin configuration. -/
theorem sum_integral_alt {φ : Pos N → ℂ} (hφ : MemLp φ 2 volume) (s₀ : Spin N)
    {G : Spin N → Pos N → ℂ} (hG : ∀ s, MemLp (G s) 2 volume)
    (ha : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N), ∀ᵐ x,
      G (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * G s x) :
    ∑ s, ∫ x, alt φ s₀ s x * G s x = (N.factorial : ℂ) * ∫ x, φ x * G s₀ x := by
  have mφ : ∀ π : Equiv.Perm (Fin N), MemLp (fun x => φ (x ∘ π)) 2 volume := fun π =>
    hφ.comp_measurePreserving (D69N.measurePreserving_comp_perm π)
  have hi : ∀ (s : Spin N) (π : Equiv.Perm (Fin N)), Integrable fun x =>
      (((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0) * G s x := by
    intro s π
    have h : Integrable fun x => φ (x ∘ π) * G s x := (mφ π).integrable_mul (hG s)
    split_ifs
    · simp only [mul_assoc]
      exact h.const_mul _
    · simp
  have step : ∀ π : Equiv.Perm (Fin N), ∑ s, ∫ x,
        (((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0) * G s x
      = ∫ x, φ x * G s₀ x := by
    intro π
    have hu : ∀ s : Spin N, s ∘ π = s₀ ↔ s = s₀ ∘ π.symm := by
      intro s
      constructor
      · rintro rfl
        funext i
        simp
      · rintro rfl
        funext i
        simp
    rw [Finset.sum_eq_single (s₀ ∘ π.symm)]
    · set s := s₀ ∘ π.symm with hs
      have h1 : s ∘ π = s₀ := (hu s).2 rfl
      simp only [ite_eq_left h1]
      have sq : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      have e : ∫ x, (((Equiv.Perm.sign π : ℤ) : ℂ) * φ (x ∘ π)) * G s x
          = ∫ x, φ (x ∘ π) * G s₀ (x ∘ π) := by
        refine integral_congr_ae ?_
        filter_upwards [ha π s] with x hx
        rw [h1] at hx
        rw [hx]
        ring
      rw [e]
      exact D69N.integral_comp_perm π (fun x => φ x * G s₀ x)
    · intro s _ hs
      have : ¬ s ∘ π = s₀ := fun h => hs ((hu s).1 h)
      simp [this]
    · simp
  have e : ∀ s, ∫ x, alt φ s₀ s x * G s x = ∑ π : Equiv.Perm (Fin N), ∫ x,
      (((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0) * G s x := by
    intro s
    rw [← integral_finsetSum _ fun π _ => hi s π]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [alt, Finset.sum_mul])
  simp only [e]
  rw [Finset.sum_comm]
  simp only [step]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### The Laplacian and permutations -/

/-- The Laplacian commutes with permutations of the electrons. -/
theorem lapC_comp_perm {φ : Pos N → ℂ} (hφ : ContDiff ℝ ∞ φ) (π : Equiv.Perm (Fin N))
    (x : Pos N) : lapC (fun y => φ (y ∘ π)) x = lapC φ (x ∘ π) := by
  unfold lapC
  symm
  refine Fintype.sum_equiv π _ _ fun j => Finset.sum_congr rfl fun a _ => ?_
  have h1 : partialDeriv (fun y => φ (y ∘ π)) (π j) a = fun y => partialDeriv φ j a (y ∘ π) := by
    funext y
    exact D69N.partialDeriv_comp_perm π y ((hφ.differentiable (by simp)) _) j a
  rw [h1]
  exact (D69N.partialDeriv_comp_perm π x
    (((contDiff_partialDeriv hφ j a).differentiable (by simp)) _) j a).symm

/-- `partialDeriv` of a finite sum. -/
theorem partialDeriv_sum {ι : Type*} (t : Finset ι) {f : ι → Pos N → ℂ}
    (hf : ∀ i ∈ t, ContDiff ℝ ∞ (f i)) (j : Fin N) (a : Fin 3) :
    partialDeriv (fun y => ∑ i ∈ t, f i y) j a = fun y => ∑ i ∈ t, partialDeriv (f i) j a y := by
  funext y
  unfold partialDeriv
  rw [fderiv_fun_sum fun i hi => ((hf i hi).differentiable (by simp)) y]
  exact sum_apply _ _ _

/-- `partialDeriv` of a constant multiple. -/
theorem partialDeriv_const_mul {f : Pos N → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (j : Fin N)
    (a : Fin 3) : partialDeriv (fun y => c * f y) j a = fun y => c * partialDeriv f j a y := by
  funext y
  unfold partialDeriv
  rw [fderiv_const_mul ((hf.differentiable (by simp)) y)]
  rfl

/-- The Laplacian of a finite sum. -/
theorem lapC_sum {ι : Type*} (t : Finset ι) {f : ι → Pos N → ℂ}
    (hf : ∀ i ∈ t, ContDiff ℝ ∞ (f i)) (x : Pos N) :
    lapC (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, lapC (f i) x := by
  have h : ∀ (j : Fin N) (a : Fin 3),
      partialDeriv (partialDeriv (fun y => ∑ i ∈ t, f i y) j a) j a x
        = ∑ i ∈ t, partialDeriv (partialDeriv (f i) j a) j a x := by
    intro j a
    rw [partialDeriv_sum t hf, partialDeriv_sum t fun i hi => contDiff_partialDeriv (hf i hi) j a]
  unfold lapC
  simp only [h]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The Laplacian of a constant multiple. -/
theorem lapC_const_mul {f : Pos N → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (x : Pos N) :
    lapC (fun y => c * f y) x = c * lapC f x := by
  unfold lapC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv_const_mul hf, partialDeriv_const_mul (contDiff_partialDeriv hf j a)]

/-- The Laplacian commutes with antisymmetrisation. -/
theorem lapC_alt {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (s₀ s : Spin N) (x : Pos N) :
    lapC (alt φ s₀ s) x = alt (lapC φ) s₀ s x := by
  have e : alt φ s₀ s = fun x => ∑ π : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * if s ∘ π = s₀ then φ (x ∘ π) else 0 := rfl
  rw [e, lapC_sum _ fun π _ => (isTest_term hφ s₀ s π).1]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : s ∘ π = s₀
  · simp only [ite_eq_left h]
    have c := (D69N.IsTestFunction.comp_perm hφ π).1
    rw [lapC_const_mul c, lapC_comp_perm hφ.1]
  · simp only [ite_eq_right h, mul_zero]
    have z : ∀ (j : Fin N) (a : Fin 3), partialDeriv (fun _ : Pos N => (0 : ℂ)) j a = 0 := by
      intro j a
      funext y
      simp [partialDeriv]
    have z' : ∀ (j : Fin N) (a : Fin 3), partialDeriv (0 : Pos N → ℂ) j a = 0 := z
    simp [lapC, z, z']

/-- The Laplacian of a test function is in `L²`. -/
theorem isTest_lapC {φ : Pos N → ℂ} (hφ : IsTestFunction φ) : MemLp (lapC φ) 2 volume :=
  memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun a _ =>
    ((hφ.partialDeriv j a).partialDeriv j a).memLp_two

/-! ### The equation of the situation -/

/-- The kinetic term of the form, tested against a test function. -/
theorem kinetic_test (Φ : H1State N) {v : Pos N → ℂ} (hv : IsTestFunction v) (s : Spin N)
    (j : Fin N) (a : Fin 3) :
    ∫ x, conj (partialDeriv (fun y => conj (v y)) j a x) * Φ.grad j a s x
      = -∫ x, partialDeriv (partialDeriv v j a) j a x * Φ.ψ s x := by
  have e : ∀ x, conj (partialDeriv (fun y => conj (v y)) j a x) = partialDeriv v j a x := by
    intro x
    have h1 : HasFDerivAt (fun y => conj (v y))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ v x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
        ((hv.1.differentiable (by simp)) x).hasFDerivAt
    unfold partialDeriv
    rw [h1.fderiv]
    exact Complex.conj_conj _
  simp only [e]
  have w := Φ.weak j a s _ (hv.partialDeriv j a)
  have c1 : ∫ x, partialDeriv v j a x * Φ.grad j a s x
      = ∫ x, Φ.grad j a s x * partialDeriv v j a x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have c2 : ∫ x, partialDeriv (partialDeriv v j a) j a x * Φ.ψ s x
      = ∫ x, Φ.ψ s x * partialDeriv (partialDeriv v j a) j a x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [c1, c2, w, neg_neg]

/-- The pairing of the antisymmetrised state with an element of `L²_a`. -/
theorem inner_alt {φ : Pos N → ℂ} (hφ : MemLp φ 2 volume) (s₀ : Spin N) (V : H1State N)
    (hV : ∀ s x, conj (V.ψ s x) = alt φ s₀ s x) (b : Sec N) :
    inner ℂ V.toL2 b = (N.factorial : ℂ) * ∫ x, φ x * wf b s₀ x := by
  rw [← sum_integral_alt hφ s₀ (G := wf b) (fun s => Lp.memLp _) b.2]
  rw [Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [V.coeFn_toL2 s] with x hx
  rw [hx, RCLike.inner_apply, hV, mul_comm]
  rfl

/-- The weak form of the equation of a situation, for one spin configuration. -/
theorem sit_weak {P : Par} (S : Sit P) (i : Fin S.r) (s₀ : Spin (S.n + 2))
    {φ : Pos (S.n + 2) → ℂ} (hφ : IsTestFunction φ) :
    -(1 / 2 : ℂ) * (∫ x, lapC φ x * (S.ψ i).ψ s₀ x)
        + (∫ x, φ x * ((coulomb S.mol (S.n + 2) x : ℂ) * (S.ψ i).ψ s₀ x))
        + (S.γ : ℂ) * (∫ x, φ x * wf (S.W.tot (S.n + 2) (S.ψ i).toL2) s₀ x)
        - (S.E : ℂ) * (∫ x, φ x * (S.ψ i).ψ s₀ x)
      = ∫ x, φ x * (S.ζ i).ψ s₀ x := by
  set Φ := S.ψ i with hΦ
  have hφc : IsTestFunction (fun y => conj (φ y)) :=
    ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hφ.1, hφ.2.comp_left (map_zero _)⟩
  set v : H1State (S.n + 2) := H1State.ofTestFunction (alt (fun y => conj (φ y)) s₀)
    (fun s => isTest_alt hφc s₀ s) (fun π s x => alt_antisymm _ s₀ π s x) with hv
  have hvψ : ∀ s x, conj (v.ψ s x) = alt φ s₀ s x := fun s x => conj_alt φ s₀ s x
  have E := S.eq i v
  have hfac : ((S.n + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hE : ((molHam S.mol (S.n + 2) ((S.γ : ℂ) • S.W.tot (S.n + 2))).inf : ℂ) = (S.E : ℂ) := rfl
  -- the three pairings in `L²_a`
  have p1 : inner ℂ v.toL2 Φ.toL2 = ((S.n + 2).factorial : ℂ) * ∫ x, φ x * Φ.ψ s₀ x := by
    rw [inner_alt hφ.memLp_two s₀ v hvψ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Φ.coeFn_toL2 s₀] with x hx
    simp only [wf, hx]
  have p2 : inner ℂ v.toL2 (S.ζ i).toL2
      = ((S.n + 2).factorial : ℂ) * ∫ x, φ x * (S.ζ i).ψ s₀ x := by
    rw [inner_alt hφ.memLp_two s₀ v hvψ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(S.ζ i).coeFn_toL2 s₀] with x hx
    simp only [wf, hx]
  have p3 : inner ℂ v.toL2 (((S.γ : ℂ) • S.W.tot (S.n + 2)) Φ.toL2)
      = (S.γ : ℂ) * (((S.n + 2).factorial : ℂ)
        * ∫ x, φ x * wf (S.W.tot (S.n + 2) Φ.toL2) s₀ x) := by
    rw [smul_apply, inner_smul_right, inner_alt hφ.memLp_two s₀ v hvψ]
  -- the potential term
  have p4 : ∑ s, ∫ x, (coulomb S.mol (S.n + 2) x : ℂ) * (conj (v.ψ s x) * Φ.ψ s x)
      = ((S.n + 2).factorial : ℂ)
        * ∫ x, φ x * ((coulomb S.mol (S.n + 2) x : ℂ) * Φ.ψ s₀ x) := by
    rw [← sum_integral_alt hφ.memLp_two s₀
      (G := fun s x => (coulomb S.mol (S.n + 2) x : ℂ) * Φ.ψ s x)
      (fun s => memLp_coulomb S.mol Φ s)
      (fun π s => ae_of_all _ fun x => by
        simp only [D69N.coulomb_comp_perm, Φ.antisymm π s x]
        ring)]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hvψ]
    ring
  -- the kinetic term
  have p5 : ∑ s, ∑ j : Fin (S.n + 2), ∑ a, ∫ x, ((1 / 2 : ℝ) : ℂ)
        * (conj (v.grad j a s x) * Φ.grad j a s x)
      = -(1 / 2 : ℂ) * (((S.n + 2).factorial : ℂ) * ∫ x, lapC φ x * Φ.ψ s₀ x) := by
    rw [← sum_integral_alt (isTest_lapC hφ) s₀ (G := Φ.ψ) Φ.ψ_memLp
      (fun π s => ae_of_all _ fun x => Φ.antisymm π s x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := isTest_alt hφ s₀ s
    have hg : ∀ j a, v.grad j a s = partialDeriv (fun y => conj (alt φ s₀ s y)) j a := by
      intro j a
      have : v.ψ s = fun y => conj (alt φ s₀ s y) := by
        funext y
        rw [← hvψ, Complex.conj_conj]
      rw [← this]
      rfl
    have hsum : ∫ x, alt (lapC φ) s₀ s x * Φ.ψ s x
        = ∑ j : Fin (S.n + 2), ∑ a, ∫ x,
          partialDeriv (partialDeriv (alt φ s₀ s) j a) j a x * Φ.ψ s x := by
      have hi : ∀ (j : Fin (S.n + 2)) a, Integrable fun x =>
          partialDeriv (partialDeriv (alt φ s₀ s) j a) j a x * Φ.ψ s x := fun j a =>
        ((t.partialDeriv j a).partialDeriv j a).memLp_two.integrable_mul (Φ.ψ_memLp s)
      simp only [← lapC_alt hφ, lapC, Finset.sum_mul]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hi j a]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun a _ => hi j a
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, hg, kinetic_test Φ t]
    push_cast
    ring
  have hform : (molHam S.mol (S.n + 2) ((S.γ : ℂ) • S.W.tot (S.n + 2))).form v Φ
      = (∑ s, ∑ j : Fin (S.n + 2), ∑ a, ∫ x, ((1 / 2 : ℝ) : ℂ)
          * (conj (v.grad j a s x) * Φ.grad j a s x))
        + (∑ s, ∫ x, (coulomb S.mol (S.n + 2) x : ℂ) * (conj (v.ψ s x) * Φ.ψ s x))
        + inner ℂ v.toL2 (((S.γ : ℂ) • S.W.tot (S.n + 2)) Φ.toL2) := rfl
  rw [hform, p5, p4, p3, p1, p2, hE] at E
  refine mul_left_cancel₀ hfac ?_
  rw [← E]
  ring

/-- The state of the situation is in `H²` and solves `(H' - E')ψ = ζ` almost everywhere. -/
theorem sit_h2_aux {P : Par} (S : Sit P) (i : Fin S.r) (s : Spin (S.n + 2)) :
    ∃ H : H2Fun (S.n + 2), H.u = (S.ψ i).ψ s ∧ (∀ j b, H.d j b = (S.ψ i).grad j b s) ∧
      ∀ᵐ x, -(1 / 2 : ℂ) * (∑ j, ∑ b, H.dd j b j b x)
          + (coulomb S.mol (S.n + 2) x : ℂ) * (S.ψ i).ψ s x
          + (S.γ : ℂ) * wf (S.W.tot (S.n + 2) (S.ψ i).toL2) s x
        = (S.E : ℂ) * (S.ψ i).ψ s x + (S.ζ i).ψ s x := by
  set Φ := S.ψ i with hΦ
  set V : Pos (S.n + 2) → ℂ := fun x => (coulomb S.mol (S.n + 2) x : ℂ) * Φ.ψ s x with hVd
  set M : Pos (S.n + 2) → ℂ := wf (S.W.tot (S.n + 2) Φ.toL2) s with hMd
  set g : Pos (S.n + 2) → ℂ := fun x =>
    2 * (V x + (S.γ : ℂ) * M x - (S.E : ℂ) * Φ.ψ s x - (S.ζ i).ψ s x) with hgd
  have mV : MemLp V 2 volume := memLp_coulomb S.mol Φ s
  have mM : MemLp M 2 volume := Lp.memLp _
  have mu := Φ.ψ_memLp s
  have mz := (S.ζ i).ψ_memLp s
  have mg : MemLp g 2 volume :=
    (((mV.add (mM.const_mul _)).sub (mu.const_mul _)).sub mz).const_mul 2
  have weak : ∀ φ : Pos (S.n + 2) → ℂ, IsTestFunction φ →
      ∫ x, Φ.ψ s x * lapC φ x = ∫ x, g x * φ x := by
    intro φ hφ
    have h := sit_weak S i s hφ
    rw [← hΦ, ← hMd] at h
    have mφ := hφ.memLp_two
    have i1 : Integrable fun x => φ x * V x := mφ.integrable_mul mV
    have i2 : Integrable fun x => (S.γ : ℂ) * (φ x * M x) := (mφ.integrable_mul mM).const_mul _
    have i3 : Integrable fun x => (S.E : ℂ) * (φ x * Φ.ψ s x) :=
      (mφ.integrable_mul mu).const_mul _
    have i4 : Integrable fun x => φ x * (S.ζ i).ψ s x := mφ.integrable_mul mz
    have i12 : Integrable fun x => φ x * V x + (S.γ : ℂ) * (φ x * M x) := i1.add i2
    have i123 : Integrable fun x => φ x * V x + (S.γ : ℂ) * (φ x * M x)
        - (S.E : ℂ) * (φ x * Φ.ψ s x) := i12.sub i3
    have e : ∫ x, g x * φ x = 2 * ((∫ x, φ x * V x) + (S.γ : ℂ) * (∫ x, φ x * M x)
        - (S.E : ℂ) * (∫ x, φ x * Φ.ψ s x) - ∫ x, φ x * (S.ζ i).ψ s x) := by
      have e1 : (fun x => g x * φ x) = fun x => 2 * (φ x * V x + (S.γ : ℂ) * (φ x * M x)
          - (S.E : ℂ) * (φ x * Φ.ψ s x) - φ x * (S.ζ i).ψ s x) := by
        funext x
        simp only [hgd]
        ring
      rw [e1, integral_const_mul, integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2,
        integral_const_mul, integral_const_mul]
    have c : ∫ x, Φ.ψ s x * lapC φ x = ∫ x, lapC φ x * Φ.ψ s x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [e, c, ← h]
    simp only [V]
    ring
  obtain ⟨H, Hu, Heq⟩ := h2_of_lap mu mg weak
  have hd : ∀ j b, H.d j b =ᵐ[volume] Φ.grad j b s := by
    intro j b
    have w := H.weak j b
    rw [Hu] at w
    exact D69N.HasWeakPartial.ae_eq w (Φ.weak j b s)
      ((H.d_memLp j b).locallyIntegrable one_le_two)
      ((Φ.grad_memLp j b s).locallyIntegrable one_le_two)
  refine ⟨{ u := Φ.ψ s
            d := fun j b => Φ.grad j b s
            dd := H.dd
            u_memLp := mu
            d_memLp := fun j b => Φ.grad_memLp j b s
            weak := fun j b => Φ.weak j b s
            dd_memLp := H.dd_memLp
            weak2 := fun j b k c => (H.weak2 j b k c).congr_ae (hd j b) (ae_eq_refl _) },
    rfl, fun _ _ => rfl, ?_⟩
  filter_upwards [Heq] with x hx
  change -(1 / 2 : ℂ) * (∑ j, ∑ b, H.dd j b j b x) + V x + (S.γ : ℂ) * M x
    = (S.E : ℂ) * Φ.ψ s x + (S.ζ i).ψ s x
  rw [hx]
  simp only [hgd]
  ring

end Results.Wall.Reg
