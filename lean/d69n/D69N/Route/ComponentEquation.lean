/-
D69N formalization, the route to `WitnessHartree`: node A8, the equation of the components.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.CoreEnergy
public import D69N.Route.GroundSpace
public import D69N.Spectrum.Hamiltonian

/-!
# A8, the equation of the components

`A8_ComponentEquation_holds` proves `A8_ComponentEquation` (`D69N/Route/Statements.lean`): if a
state `Φ` attains the ground state energy `E = E_Y(N)`, then every spin component `Φ(·,s)` solves
`(-½Δ + V) f = E f` weakly, against all test functions.  No other node is used.

* **Euler–Lagrange** (`A8.sum_integral_eq_zero`).  The form `a - E` is nonnegative on `H¹_a` and
  vanishes at `Φ`, so `a(Φ, v) = E ⟨Φ, v⟩` for all `v ∈ H¹_a` (`F1.apply_eq_of_q_eq_zero`).  For
  antisymmetric `χ ∈ C_c^∞` this reads `∑_t ∫ conj((H - E) χ_t) Φ_t = 0`, with the differential
  expression `H` of `D69N/Spectrum/Hamiltonian.lean`.
* **Antisymmetrisation** (`A8.anti`).  For a scalar `φ ∈ C_c^∞` and a spin configuration `s` put
  `χ_t(x) = ∑_π (-1)^π [t ∘ π = s] φ(x ∘ π)`, the antisymmetrisation of `φ ⊗ δ_s`.
* **All terms are equal** (`A8.integral_perm`).  `(H - E)` commutes with permutations and `Φ` is
  antisymmetric, so each `π` contributes `∫ conj((H - E) φ) Φ_s`.  The sum is `N!` times this
  number, which therefore vanishes (`A8.integral_eq_zero`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {N : ℕ}

namespace A8

/-! ## The potential -/

/-- `coulOn Y univ` is the labelled Coulomb potential with all attractions and all repulsions. -/
theorem coulOn_univ_eq_labPot (Y : Finset E3) (x : Pos N) :
    coulOn Y Finset.univ x = labPot (fun _ => Y) (allPairs N) (nucRep Y) x := by
  simp only [coulOn, labPot, allPairs, Finset.sum_filter, Fintype.sum_prod_type]

/-! ## The operator `H - E` on test functions -/

/-- `(κ ∑_j (-Δ_j) + g I_N - E) φ`. -/
noncomputable def shifted (κ g E : ℝ) (mol : Molecule) (φ : Pos N → ℂ) (x : Pos N) : ℂ :=
  formalHamiltonian κ g mol φ x - (E : ℂ) * φ x

/-- `(H - E) φ ∈ L²` for a test function `φ`. -/
theorem memLp_shifted (κ g E : ℝ) (mol : Molecule) {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    MemLp (shifted κ g E mol φ) 2 volume :=
  (memLp_formalHamiltonian κ g mol hφ).sub (hφ.memLp_two.const_mul _)

/-- Finite linear combinations of test functions are test functions. -/
theorem isTestFunction_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) {φ : ι → Pos N → ℂ}
    (hφ : ∀ i, IsTestFunction (φ i)) : IsTestFunction fun x => ∑ i ∈ S, c i * φ i x := by
  refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (hφ i).1, ?_⟩
  have h : (fun x => ∑ i ∈ S, c i * φ i x) = ∑ i ∈ S, fun x => c i * φ i x := by
    ext x
    rw [Finset.sum_apply]
  rw [h]
  exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
    HasCompactSupport.zero fun i _ => (hφ i).2.mul_left

/-- `∂_{j,a}` is linear on test functions. -/
theorem partialDeriv_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) {φ : ι → Pos N → ℂ}
    (hφ : ∀ i, IsTestFunction (φ i)) (j : Fin N) (a : Fin 3) :
    partialDeriv (fun x => ∑ i ∈ S, c i * φ i x) j a
      = fun x => ∑ i ∈ S, c i * partialDeriv (φ i) j a x := by
  ext x
  have hd : ∀ i, DifferentiableAt ℝ (φ i) x := fun i => (hφ i).1.differentiable (by simp) x
  rw [partialDeriv, fderiv_fun_sum fun i _ => (hd i).const_mul (c i), sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul (hd i), smul_apply, smul_eq_mul, partialDeriv]

/-- `H - E` is linear on test functions. -/
theorem shifted_sum (κ g E : ℝ) (mol : Molecule) {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    {φ : ι → Pos N → ℂ} (hφ : ∀ i, IsTestFunction (φ i)) (x : Pos N) :
    shifted κ g E mol (fun x => ∑ i ∈ S, c i * φ i x) x
      = ∑ i ∈ S, c i * shifted κ g E mol (φ i) x := by
  have h : ∀ (j : Fin N) (a : Fin 3),
      partialDeriv (partialDeriv (fun x => ∑ i ∈ S, c i * φ i x) j a) j a x
        = ∑ i ∈ S, c i * partialDeriv (partialDeriv (φ i) j a) j a x := fun j a => by
    rw [partialDeriv_sum S c hφ, partialDeriv_sum S c fun i => (hφ i).partialDeriv j a]
  have h2 : ∑ j : Fin N, ∑ a : Fin 3, -∑ i ∈ S, c i * partialDeriv (partialDeriv (φ i) j a) j a x
      = ∑ i ∈ S, c i * ∑ j : Fin N, ∑ a : Fin 3, -partialDeriv (partialDeriv (φ i) j a) j a x := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, mul_neg]
    exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
  simp only [shifted, formalHamiltonian, h, h2]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `H - E` commutes with relabelling the electrons. -/
theorem shifted_comp_perm (κ g E : ℝ) (mol : Molecule) {φ : Pos N → ℂ} (hφ : IsTestFunction φ)
    (π : Equiv.Perm (Fin N)) (x : Pos N) :
    shifted κ g E mol (fun x => φ (x ∘ π)) x = shifted κ g E mol φ (x ∘ π) := by
  have h1 : ∀ (j : Fin N) (a : Fin 3), partialDeriv (fun x => φ (x ∘ π)) (π j) a
      = fun x => partialDeriv φ j a (x ∘ π) := fun j a => funext fun x =>
    partialDeriv_comp_perm π x (hφ.1.differentiable (by simp) _) j a
  have h2 : ∑ j : Fin N, ∑ a : Fin 3,
      -partialDeriv (partialDeriv (fun x => φ (x ∘ π)) j a) j a x
        = ∑ j : Fin N, ∑ a : Fin 3, -partialDeriv (partialDeriv φ j a) j a (x ∘ π) := by
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [h1, partialDeriv_comp_perm π x ((hφ.partialDeriv j a).1.differentiable (by simp) _) j a]
  rw [shifted, shifted, formalHamiltonian, formalHamiltonian, h2, coulomb_comp_perm]

/-! ## The Euler–Lagrange equation -/

/-- **Euler–Lagrange.**  If `Φ` attains the ground state energy `E`, then
`∑_t ∫ conj((H - E) χ_t) Φ_t = 0` for every antisymmetric `χ ∈ C_c^∞`. -/
theorem sum_integral_eq_zero {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (mol : Molecule) (Φ : H1State N)
    (hΦ : energy κ g mol Φ = groundEnergy κ g N mol * Φ.normSq) (χ : Wavefn N)
    (hχ : ∀ t, IsTestFunction (χ t))
    (ha : ∀ (π : Equiv.Perm (Fin N)) (t : Spin N) (x : Pos N),
      χ (t ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * χ t x) :
    ∑ t, ∫ x, conj (shifted κ g (groundEnergy κ g N mol) mol (χ t) x) * Φ.ψ t x = 0 := by
  set E := groundEnergy κ g N mol
  have hq : ∀ Ψ : H1State N, F1.q (V := FormSpace N) (formIncl N) (energyForm κ g N mol) E Ψ.toForm
      = energy κ g mol Ψ - E * Ψ.normSq := fun Ψ => by
    rw [F1.q, energyForm_self, Complex.ofReal_re, Ψ.formIncl_toForm, Ψ.norm_toL2_sq]
  have h1 := F1.apply_eq_of_q_eq_zero (V := FormSpace N) (ι := formIncl N)
    (a := energyForm κ g N mol) (E := E) (energyForm_hermitian κ g mol)
    (fun u => by
      obtain ⟨Ψ, rfl⟩ := FormSpace.exists_state u
      rw [hq]
      exact sub_nonneg.2 (groundEnergy_mul_normSq_le_energy hκ hg mol Ψ))
    (u := Φ.toForm) (by rw [hq, hΦ, sub_self]) (H1State.ofTestFunction χ hχ ha).toForm
  have h2 := congrArg conj h1
  rw [← energyForm_hermitian, map_mul, Complex.conj_ofReal, inner_conj_symm, energyForm_core,
    H1State.formIncl_toForm, H1State.formIncl_toForm, Submodule.coe_inner, Submodule.coe_inner,
    PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at h2
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h2
  have e1 : inner ℂ ((coreAction κ g mol χ hχ ha : L2Spin N) t) ((Φ.toL2 : L2Spin N) t)
      = ∫ x, conj (formalHamiltonian κ g mol (χ t) x) * Φ.ψ t x :=
    inner_toLp (memLp_formalHamiltonian κ g mol (hχ t)) (Φ.ψ_memLp t)
  have e2 : inner ℂ (((H1State.ofTestFunction χ hχ ha).toL2 : L2Spin N) t) ((Φ.toL2 : L2Spin N) t)
      = ∫ x, conj (χ t x) * Φ.ψ t x := inner_toLp (hχ t).memLp_two (Φ.ψ_memLp t)
  rw [e1, e2, ← integral_const_mul, ← integral_sub
    (integrable_conj_mul (memLp_formalHamiltonian κ g mol (hχ t)) (Φ.ψ_memLp t))
    ((integrable_conj_mul (hχ t).memLp_two (Φ.ψ_memLp t)).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [shifted, map_sub, map_mul, Complex.conj_ofReal]
  ring

/-! ## Antisymmetrisation of a scalar test function -/

/-- `(-1)^π (-1)^π = 1`. -/
theorem sign_mul_sign (π : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

/-- The coefficient `(-1)^π [t ∘ π = s]`. -/
noncomputable def coeff (s t : Spin N) (π : Equiv.Perm (Fin N)) : ℂ :=
  if t ∘ π = s then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0

/-- The antisymmetrisation of `φ ⊗ δ_s`: `χ_t(x) = ∑_π (-1)^π [t ∘ π = s] φ(x ∘ π)`. -/
noncomputable def anti (φ : Pos N → ℂ) (s : Spin N) : Wavefn N :=
  fun t x => ∑ π : Equiv.Perm (Fin N), coeff s t π * φ (x ∘ π)

/-- `anti φ s` is antisymmetric. -/
theorem anti_antisymm (φ : Pos N → ℂ) (s : Spin N) (σ : Equiv.Perm (Fin N)) (t : Spin N)
    (x : Pos N) :
    anti φ s (t ∘ σ) (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * anti φ s t x := by
  rw [anti, anti, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  have h1 : ∀ {α : Type} (f : Fin N → α), (f ∘ σ) ∘ π = f ∘ ⇑(σ * π) := fun _ => rfl
  simp only [Equiv.coe_mulLeft, coeff, h1, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  split_ifs
  · rw [← mul_assoc, ← mul_assoc, sign_mul_sign, one_mul]
  · simp

/-- The term of `π`: it does not depend on `π`, by the antisymmetry of `Φ`. -/
theorem integral_perm (κ g E : ℝ) (mol : Molecule) (Φ : H1State N) {φ : Pos N → ℂ}
    (hφ : IsTestFunction φ) (t : Spin N) (π : Equiv.Perm (Fin N)) :
    ∫ x, conj (shifted κ g E mol (fun x => φ (x ∘ π)) x) * Φ.ψ t x
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * ∫ x, conj (shifted κ g E mol φ x) * Φ.ψ (t ∘ π) x := by
  rw [← integral_comp_perm π fun x => conj (shifted κ g E mol φ x) * Φ.ψ (t ∘ π) x,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [shifted_comp_perm κ g E mol hφ, Φ.antisymm]
  linear_combination -(conj (shifted κ g E mol φ (x ∘ π)) * Φ.ψ t x) * sign_mul_sign π

/-- If `Φ` attains the ground state energy `E`, then `∫ conj((H - E) φ) Φ_s = 0` for *every*
`φ ∈ C_c^∞` and every spin configuration `s`. -/
theorem integral_eq_zero {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (mol : Molecule) (Φ : H1State N)
    (hΦ : energy κ g mol Φ = groundEnergy κ g N mol * Φ.normSq) (s : Spin N) {φ : Pos N → ℂ}
    (hφ : IsTestFunction φ) :
    ∫ x, conj (shifted κ g (groundEnergy κ g N mol) mol φ x) * Φ.ψ s x = 0 := by
  set E := groundEnergy κ g N mol
  set A : ℂ := ∫ x, conj (shifted κ g E mol φ x) * Φ.ψ s x
  have h0 : ∑ t, ∫ x, conj (shifted κ g E mol (anti φ s t) x) * Φ.ψ t x = 0 :=
    sum_integral_eq_zero hκ hg mol Φ hΦ (anti φ s)
    (fun t => isTestFunction_sum _ _ fun π => hφ.comp_perm π) (anti_antisymm φ s)
  have hterm : ∀ (t : Spin N) (π : Equiv.Perm (Fin N)),
      ∫ x, conj (coeff s t π * shifted κ g E mol (fun x => φ (x ∘ π)) x) * Φ.ψ t x
        = if t ∘ π = s then A else 0 := fun t π => by
    simp only [map_mul, mul_assoc, integral_const_mul]
    rw [integral_perm κ g E mol Φ hφ, coeff]
    split_ifs with h
    · rw [h, map_intCast, ← mul_assoc, sign_mul_sign, one_mul]
    · simp
  have h1 : ∀ t, ∫ x, conj (shifted κ g E mol (anti φ s t) x) * Φ.ψ t x
      = ∑ π : Equiv.Perm (Fin N), if t ∘ π = s then A else 0 := fun t => by
    have e : ∀ x, conj (shifted κ g E mol (anti φ s t) x) * Φ.ψ t x
        = ∑ π : Equiv.Perm (Fin N),
          conj (coeff s t π * shifted κ g E mol (fun x => φ (x ∘ π)) x) * Φ.ψ t x := fun x => by
      rw [← Finset.sum_mul, ← map_sum, ← shifted_sum κ g E mol _ _ fun π => hφ.comp_perm π]
      rfl
    simp only [e]
    rw [integral_finsetSum _ fun π _ => integrable_conj_mul
      ((memLp_shifted κ g E mol (hφ.comp_perm π)).const_mul _) (Φ.ψ_memLp t)]
    exact Finset.sum_congr rfl fun π _ => hterm t π
  have h2 : ∀ π : Equiv.Perm (Fin N), ∑ t : Spin N, (if t ∘ π = s then A else 0) = A := fun π => by
    have h : ∀ t : Spin N, t ∘ π = s ↔ t = s ∘ π.symm := fun t => by
      rw [Equiv.eq_comp_symm]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h1] at h0
  rw [Finset.sum_comm] at h0
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at h0
  exact h0

/-- A spin component of a state as a scalar `H¹` function, with the same gradient. -/
noncomputable def comp (Φ : H1State N) (s : Spin N) : H1Fun N where
  ψ := Φ.ψ s
  grad := fun j a => Φ.grad j a s
  ψ_memLp := Φ.ψ_memLp s
  grad_memLp := fun j a => Φ.grad_memLp j a s
  weak := fun j a => Φ.weak j a s

/-- The components of a ground state solve the scalar Schrödinger equation weakly. -/
theorem weakEq_comp (Y : Finset E3) (Φ : H1State N)
    (hΦ : energy (1 / 2) 1 (ofFinset Y) Φ = gsE N Y * Φ.normSq) (s : Spin N) :
    WeakEq (coulOn Y Finset.univ) (comp Φ s) fun x => (gsE N Y : ℂ) * (comp Φ s).ψ x := by
  intro φ hφ
  have h := integral_eq_zero one_half_pos zero_le_one (ofFinset Y) Φ hΦ s hφ
  have e : ∀ x, conj (shifted (1 / 2) 1 (gsE N Y) (ofFinset Y) φ x) * Φ.ψ s x
      = conj (formalHamiltonian (1 / 2) 1 (ofFinset Y) φ x) * Φ.ψ s x
        - conj (φ x) * ((gsE N Y : ℂ) * Φ.ψ s x) := fun x => by
    simp only [shifted, map_sub, map_mul, Complex.conj_ofReal]
    ring
  simp only [e] at h
  rw [integral_sub
    (integrable_conj_mul (memLp_formalHamiltonian (1 / 2) 1 (ofFinset Y) hφ) (Φ.ψ_memLp s))
    (integrable_conj_mul hφ.memLp_two ((Φ.ψ_memLp s).const_mul _)), sub_eq_zero,
    integral_conj_formalHamiltonian_mul (1 / 2) 1 (ofFinset Y) hφ] at h
  simp only [coulomb_ofFinset, Complex.ofReal_one, one_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat] at h
  exact h

end A8

/-- **Node A8, the equation of the components.**  `coulOn Y univ` is a labelled Coulomb potential;
and if a state `Φ` of `N` electrons attains the ground state energy `E_Y(N)`, that is
`⟨Φ, H Φ⟩ = E_Y(N) ‖Φ‖²`, then every spin component `f = Φ(·,s)` is a scalar `H¹` function, with the
same gradient, and `½ ∫ conj(∇φ)·∇f + ∫ V conj(φ) f = E_Y(N) ∫ conj(φ) f` for all `φ ∈ C_c^∞`,
antisymmetric or not. -/
theorem A8_ComponentEquation_holds : A8_ComponentEquation := fun _ Y =>
  ⟨A8.coulOn_univ_eq_labPot Y, fun Φ hΦ s =>
    ⟨A8.comp Φ s, rfl, fun _ _ => rfl, A8.weakEq_comp Y Φ hΦ s⟩⟩

end D69N
