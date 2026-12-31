/-
D69N formalization, foundations: operations on states and the splitting of the potential energy.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.StatementSanity0

/-!
# Operations on states and the splitting of the energy

Bookkeeping for the form domain `H1State N` of `D69N/Statement.lean`.

1. **Scalar multiples.**  `H1State.smul c Φ` is the state `c Φ`.  Every quadratic quantity is
   multiplied by `|c|²` (`H1State.normSq_smul`, `H1State.kinetic_smul`, `H1State.potential_smul`,
   `energy_smul`).  Hence the Rayleigh quotient `⟨Φ, H Φ⟩ / ⟨Φ, Φ⟩` of a state of positive norm
   belongs to `energySet` (`energy_div_normSq_mem_energySet`) and is an upper bound for the ground
   state energy (`groundEnergy_le_energy_div_normSq`), and a form bound `c ⟨Φ, Φ⟩ ≤ ⟨Φ, H Φ⟩`
   bounds `energySet` below (`bddBelow_energySet_of_forall`).
2. **Splitting.**  The kinetic energy is the sum of the kinetic energies of the electrons
   (`H1State.kinetic_eq_sum`), and the potential energy is minus the attractions, plus the
   repulsions, plus the constant nuclear repulsion (`H1State.potential_eq`).  All the integrals
   that occur are integrals of integrable functions.
3. **Sums.**  `H1State.add Φ Ψ` is the state `Φ + Ψ`, and the square roots of the norm, of the
   kinetic energy of one electron, of one attraction and of one repulsion satisfy the triangle
   inequality.  All four are instances of `StateOps.sqrt_sum_integral_add_le`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {N : ℕ}

/-! ## Linearity of the weak derivative -/

/-- Weak partial derivatives commute with multiplication by a constant: if
`g = ∂f/∂x_{j,a}` weakly then `c g = ∂(c f)/∂x_{j,a}` weakly. -/
theorem StateOps.hasWeakPartial_const_mul {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3} (c : ℂ)
    (h : HasWeakPartial f g j a) : HasWeakPartial (fun x => c * f x) (fun x => c * g x) j a := by
  intro φ hφ
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h φ hφ, mul_neg]

/-- A square integrable function times a continuous compactly supported function is
integrable. -/
theorem StateOps.integrable_mul_of_memLp_two {f φ : Pos N → ℂ} (hf : MemLp f 2 volume)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) : Integrable (fun x => f x * φ x) := by
  have := (hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hφ hφc
  simpa only [smul_eq_mul, mul_comm] using this

/-- Weak partial derivatives of square integrable functions are additive: if
`g₁ = ∂f₁/∂x_{j,a}` and `g₂ = ∂f₂/∂x_{j,a}` weakly then `g₁ + g₂ = ∂(f₁ + f₂)/∂x_{j,a}` weakly. -/
theorem StateOps.hasWeakPartial_add {f₁ g₁ f₂ g₂ : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (hf₁ : MemLp f₁ 2 volume) (hg₁ : MemLp g₁ 2 volume)
    (hf₂ : MemLp f₂ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (h₁ : HasWeakPartial f₁ g₁ j a) (h₂ : HasWeakPartial f₂ g₂ j a) :
    HasWeakPartial (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) j a := by
  intro φ hφ
  have hd : Continuous (partialDeriv φ j a) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (partialDeriv φ j a) := hφ.2.fderiv_apply ℝ _
  simp only [add_mul]
  rw [integral_add (integrable_mul_of_memLp_two hf₁ hd hdc)
      (integrable_mul_of_memLp_two hf₂ hd hdc),
    integral_add (integrable_mul_of_memLp_two hg₁ hφ.1.continuous hφ.2)
      (integrable_mul_of_memLp_two hg₂ hφ.1.continuous hφ.2), h₁ φ hφ, h₂ φ hφ, neg_add]

/-! ## A. Scalar multiples and the Rayleigh quotient -/

/-- `|c z|² = |c|² |z|²`. -/
theorem StateOps.norm_mul_sq (c z : ℂ) : ‖c * z‖ ^ 2 = ‖c‖ ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow]

/-- The state `c • Φ`: wavefunction and weak gradient multiplied by `c`. -/
noncomputable def H1State.smul (c : ℂ) (Φ : H1State N) : H1State N where
  ψ := fun s x => c * Φ.ψ s x
  grad := fun j a s x => c * Φ.grad j a s x
  ψ_memLp := fun s => (Φ.ψ_memLp s).const_mul c
  grad_memLp := fun j a s => (Φ.grad_memLp j a s).const_mul c
  weak := fun j a s => StateOps.hasWeakPartial_const_mul c (Φ.weak j a s)
  antisymm := fun π s x => by
    rw [Φ.antisymm π s x, mul_left_comm]
  coulomb_integrable := fun s => by
    simp only [StateOps.norm_mul_sq, mul_div_assoc]
    exact ⟨fun j y => ((Φ.coulomb_integrable s).1 j y).const_mul _,
      fun j k hjk => ((Φ.coulomb_integrable s).2 j k hjk).const_mul _⟩

/-- The wavefunction of `c • Φ` is `c Φ(s, x)`. -/
theorem H1State.smul_ψ (c : ℂ) (Φ : H1State N) (s : Spin N) (x : Pos N) :
    (Φ.smul c).ψ s x = c * Φ.ψ s x :=
  rfl

/-- The weak gradient of `c • Φ` is `c ∂Φ(·,s)/∂x_{j,a}`. -/
theorem H1State.smul_grad (c : ℂ) (Φ : H1State N) (j : Fin N) (a : Fin 3) (s : Spin N)
    (x : Pos N) : (Φ.smul c).grad j a s x = c * Φ.grad j a s x :=
  rfl

/-- `⟨cΦ, cΦ⟩ = |c|² ⟨Φ, Φ⟩`. -/
theorem H1State.normSq_smul (c : ℂ) (Φ : H1State N) :
    (Φ.smul c).normSq = ‖c‖ ^ 2 * Φ.normSq := by
  simp only [H1State.normSq, H1State.smul_ψ, StateOps.norm_mul_sq, integral_const_mul,
    Finset.mul_sum]

/-- `T(cΦ) = |c|² T(Φ)`. -/
theorem H1State.kinetic_smul (c : ℂ) (Φ : H1State N) :
    (Φ.smul c).kinetic = ‖c‖ ^ 2 * Φ.kinetic := by
  simp only [H1State.kinetic, H1State.smul_grad, StateOps.norm_mul_sq, integral_const_mul,
    Finset.mul_sum]

/-- `⟨cΦ, I_N(Y,Z) cΦ⟩ = |c|² ⟨Φ, I_N(Y,Z) Φ⟩`. -/
theorem H1State.potential_smul (mol : Molecule) (c : ℂ) (Φ : H1State N) :
    (Φ.smul c).potential mol = ‖c‖ ^ 2 * Φ.potential mol := by
  simp only [H1State.potential, H1State.smul_ψ, StateOps.norm_mul_sq, Finset.mul_sum,
    mul_left_comm _ (‖c‖ ^ 2), integral_const_mul]

/-- The energy is a quadratic form: `⟨cΦ, H cΦ⟩ = |c|² ⟨Φ, H Φ⟩`. -/
theorem energy_smul (κ g : ℝ) (mol : Molecule) (c : ℂ) (Φ : H1State N) :
    energy κ g mol (Φ.smul c) = ‖c‖ ^ 2 * energy κ g mol Φ := by
  rw [energy, energy, H1State.kinetic_smul, H1State.potential_smul]
  ring

/-- Normalization: for a state of positive norm the factor `c = ⟨Φ, Φ⟩^{-1/2}` satisfies
`|c|² = ⟨Φ, Φ⟩⁻¹`. -/
theorem StateOps.norm_inv_sqrt_sq {r : ℝ} (h : 0 < r) :
    ‖(((Real.sqrt r)⁻¹ : ℝ) : ℂ)‖ ^ 2 = r⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le]

/-- Every state of positive norm has a normalized multiple, whose energy is the Rayleigh
quotient `⟨Φ, H Φ⟩ / ⟨Φ, Φ⟩` for all `κ`, `g` and all nuclei. -/
theorem H1State.exists_smul_normSq_eq_one (Φ : H1State N) (h : 0 < Φ.normSq) :
    ∃ c : ℂ, (Φ.smul c).normSq = 1 ∧ ∀ (κ g : ℝ) (mol : Molecule),
      energy κ g mol (Φ.smul c) = energy κ g mol Φ / Φ.normSq := by
  refine ⟨(((Real.sqrt Φ.normSq)⁻¹ : ℝ) : ℂ), ?_, fun κ g mol => ?_⟩
  · rw [H1State.normSq_smul, StateOps.norm_inv_sqrt_sq h, inv_mul_cancel₀ h.ne']
  · rw [energy_smul, StateOps.norm_inv_sqrt_sq h, div_eq_inv_mul]

/-- Rayleigh quotient: a state of positive norm gives an element of the energy set. -/
theorem energy_div_normSq_mem_energySet (κ g : ℝ) (mol : Molecule) (Φ : H1State N)
    (h : 0 < Φ.normSq) : energy κ g mol Φ / Φ.normSq ∈ energySet κ g N mol := by
  obtain ⟨c, h1, he⟩ := Φ.exists_smul_normSq_eq_one h
  exact ⟨Φ.smul c, h1, he κ g mol⟩

/-- The variational principle for unnormalized states: `E_N(Y,Z) ≤ ⟨Φ, H Φ⟩ / ⟨Φ, Φ⟩` whenever
`⟨Φ, Φ⟩ > 0`, provided that the energies are bounded below. -/
theorem groundEnergy_le_energy_div_normSq {κ g : ℝ} {mol : Molecule}
    (hb : BddBelow (energySet κ g N mol)) (Φ : H1State N) (h : 0 < Φ.normSq) :
    groundEnergy κ g N mol ≤ energy κ g mol Φ / Φ.normSq :=
  csInf_le hb (energy_div_normSq_mem_energySet κ g mol Φ h)

/-- A bound `c * normSq ≤ energy` for all states bounds the energy set below by `c`. -/
theorem bddBelow_energySet_of_forall {κ g : ℝ} {mol : Molecule} {c : ℝ}
    (h : ∀ Φ : H1State N, c * Φ.normSq ≤ energy κ g mol Φ) :
    BddBelow (energySet κ g N mol) := by
  refine ⟨c, ?_⟩
  rintro _ ⟨Φ, hΦ, rfl⟩
  simpa only [hΦ, mul_one] using h Φ

/-! ## B. The splitting of the kinetic and potential energies -/

/-- Attraction integral of electron `j` to the point `y`, summed over spins. -/
noncomputable def H1State.attraction (Φ : H1State N) (j : Fin N) (y : E3) : ℝ :=
  ∑ s : Spin N, ∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x j - y‖

/-- Repulsion integral of electrons `j` and `k`, summed over spins. -/
noncomputable def H1State.repulsion (Φ : H1State N) (j k : Fin N) : ℝ :=
  ∑ s : Spin N, ∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x j - x k‖

/-- Kinetic energy of electron `j` (without the factor `κ`). -/
noncomputable def H1State.kineticOf (Φ : H1State N) (j : Fin N) : ℝ :=
  ∑ s : Spin N, ∑ a : Fin 3, ∫ x, ‖Φ.grad j a s x‖ ^ 2

/-- The attraction integrals are nonnegative. -/
theorem H1State.attraction_nonneg (Φ : H1State N) (j : Fin N) (y : E3) : 0 ≤ Φ.attraction j y :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- The repulsion integrals are nonnegative. -/
theorem H1State.repulsion_nonneg (Φ : H1State N) (j k : Fin N) : 0 ≤ Φ.repulsion j k :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- The kinetic energy of one electron is nonnegative. -/
theorem H1State.kineticOf_nonneg (Φ : H1State N) (j : Fin N) : 0 ≤ Φ.kineticOf j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- The kinetic energy is the sum of the kinetic energies of the electrons. -/
theorem H1State.kinetic_eq_sum (Φ : H1State N) : Φ.kinetic = ∑ j : Fin N, Φ.kineticOf j := by
  simp only [H1State.kinetic, H1State.kineticOf]
  exact Finset.sum_comm

/-- The nuclear repulsion is nonnegative, for every system of nuclei. -/
theorem nuclearRepulsion_nonneg (mol : Molecule) : 0 ≤ nuclearRepulsion mol :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The attraction integrals of `c • Φ`. -/
theorem H1State.attraction_smul (c : ℂ) (Φ : H1State N) (j : Fin N) (y : E3) :
    (Φ.smul c).attraction j y = ‖c‖ ^ 2 * Φ.attraction j y := by
  simp only [H1State.attraction, H1State.smul_ψ, StateOps.norm_mul_sq, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

/-- The repulsion integrals of `c • Φ`. -/
theorem H1State.repulsion_smul (c : ℂ) (Φ : H1State N) (j k : Fin N) :
    (Φ.smul c).repulsion j k = ‖c‖ ^ 2 * Φ.repulsion j k := by
  simp only [H1State.repulsion, H1State.smul_ψ, StateOps.norm_mul_sq, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

/-- The kinetic energy of electron `j` in the state `c • Φ`. -/
theorem H1State.kineticOf_smul (c : ℂ) (Φ : H1State N) (j : Fin N) :
    (Φ.smul c).kineticOf j = ‖c‖ ^ 2 * Φ.kineticOf j := by
  simp only [H1State.kineticOf, H1State.smul_grad, StateOps.norm_mul_sq, integral_const_mul,
    Finset.mul_sum]

/-- The repulsion integrands are integrable for all `j`, `k` (for `j = k` the integrand is `0`,
by Lean's `a / 0 = 0`). -/
theorem H1State.integrable_repulsion (Φ : H1State N) (s : Spin N) (j k : Fin N) :
    Integrable (fun x : Pos N => ‖Φ.ψ s x‖ ^ 2 / ‖x j - x k‖) := by
  by_cases hjk : j = k
  · simp [hjk]
  · exact (Φ.coulomb_integrable s).2 j k hjk

/-- The pointwise splitting of the integrand of the potential energy, for any density `r`. -/
theorem StateOps.coulomb_mul_eq (mol : Molecule) (x : Pos N) (r : ℝ) :
    coulomb mol N x * r =
      -(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) * (r / ‖x j - mol.pos m‖))
        + (∑ j : Fin N, ∑ k : Fin N with j < k, r / ‖x j - x k‖)
        + nuclearRepulsion mol * r := by
  simp only [coulomb, add_mul, neg_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_div_assoc,
    one_mul]

/-- The splitting of the potential energy of one spin component. -/
theorem StateOps.integral_coulomb_mul (mol : Molecule) (Φ : H1State N) (s : Spin N) :
    ∫ x, coulomb mol N x * ‖Φ.ψ s x‖ ^ 2 =
      -(∑ j : Fin N, ∑ m : Fin mol.M,
          (mol.charge m : ℝ) * ∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x j - mol.pos m‖)
        + (∑ j : Fin N, ∑ k : Fin N with j < k, ∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x j - x k‖)
        + nuclearRepulsion mol * ∫ x, ‖Φ.ψ s x‖ ^ 2 := by
  have h1 : ∀ (j : Fin N) (m : Fin mol.M),
      Integrable (fun x : Pos N => (mol.charge m : ℝ) * (‖Φ.ψ s x‖ ^ 2 / ‖x j - mol.pos m‖)) :=
    fun j m => ((Φ.coulomb_integrable s).1 j _).const_mul _
  have h2 := Φ.integrable_repulsion s
  have h1' : ∀ j : Fin N, Integrable (fun x : Pos N =>
      ∑ m : Fin mol.M, (mol.charge m : ℝ) * (‖Φ.ψ s x‖ ^ 2 / ‖x j - mol.pos m‖)) :=
    fun j => integrable_finsetSum _ fun m _ => h1 j m
  have h2' : ∀ j : Fin N, Integrable (fun x : Pos N =>
      ∑ k : Fin N with j < k, ‖Φ.ψ s x‖ ^ 2 / ‖x j - x k‖) :=
    fun j => integrable_finsetSum _ fun k _ => h2 j k
  have h1'' := integrable_finsetSum Finset.univ fun j _ => h1' j
  have h2'' := integrable_finsetSum Finset.univ fun j _ => h2' j
  have h3 : Integrable (fun x : Pos N => -∑ j : Fin N, ∑ m : Fin mol.M,
      (mol.charge m : ℝ) * (‖Φ.ψ s x‖ ^ 2 / ‖x j - mol.pos m‖)) := h1''.neg
  have h4 : Integrable (fun x : Pos N => -(∑ j : Fin N, ∑ m : Fin mol.M,
      (mol.charge m : ℝ) * (‖Φ.ψ s x‖ ^ 2 / ‖x j - mol.pos m‖))
        + ∑ j : Fin N, ∑ k : Fin N with j < k, ‖Φ.ψ s x‖ ^ 2 / ‖x j - x k‖) := h3.add h2''
  simp only [StateOps.coulomb_mul_eq]
  rw [integral_add h4 ((Φ.integrable_norm_sq s).const_mul _), integral_add h3 h2'',
    integral_neg, integral_finsetSum _ fun j _ => h1' j,
    integral_finsetSum _ fun j _ => h2' j, integral_const_mul]
  simp only [integral_finsetSum _ fun m _ => h1 _ m, integral_finsetSum _ fun k _ => h2 _ k,
    integral_const_mul]

/-- The potential energy is minus the attractions, plus the repulsions, plus the constant. -/
theorem H1State.potential_eq (mol : Molecule) (Φ : H1State N) :
    Φ.potential mol =
      -(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) * Φ.attraction j (mol.pos m))
        + (∑ j : Fin N, ∑ k : Fin N with j < k, Φ.repulsion j k)
        + nuclearRepulsion mol * Φ.normSq := by
  simp only [H1State.potential, H1State.attraction, H1State.repulsion, H1State.normSq,
    StateOps.integral_coulomb_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 2
  · congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- For `g ≥ 0` the two repulsions can be dropped in a lower bound. -/
theorem energy_ge_kinetic_sub_attraction {κ g : ℝ} (hg : 0 ≤ g) (mol : Molecule)
    (Φ : H1State N) :
    κ * Φ.kinetic
        - g * ∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) * Φ.attraction j (mol.pos m)
      ≤ energy κ g mol Φ := by
  have h1 : 0 ≤ ∑ j : Fin N, ∑ k : Fin N with j < k, Φ.repulsion j k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Φ.repulsion_nonneg j k
  have h2 : 0 ≤ nuclearRepulsion mol * Φ.normSq :=
    mul_nonneg (nuclearRepulsion_nonneg mol) Φ.normSq_nonneg
  rw [energy, H1State.potential_eq]
  linarith [mul_nonneg hg (add_nonneg h1 h2)]

/-! ## C. Sums -/

/-- `|z + w|² ≤ 2|z|² + 2|w|²`. -/
theorem StateOps.norm_add_sq_le (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by gcongr; exact norm_add_le z w
  linarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- If `|f|² / d` and `|g|² / d` are integrable, so is `|f + g|² / d` (`f`, `g` and `d`
measurable, `d ≥ 0`). -/
theorem StateOps.integrable_norm_add_sq_div {f g : Pos N → ℂ} {d : Pos N → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2 / d x)) (hgi : Integrable (fun x => ‖g x‖ ^ 2 / d x)) :
    Integrable (fun x => ‖f x + g x‖ ^ 2 / d x) := by
  refine ((hfi.const_mul 2).add (hgi.const_mul 2)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact (((hf.add hg).norm.aemeasurable.pow_const 2).div hd.aemeasurable).aestronglyMeasurable
  · intro x
    have h0 : 0 ≤ ‖f x + g x‖ ^ 2 / d x := div_nonneg (by positivity) (hd0 x)
    rw [Real.norm_of_nonneg h0, Pi.add_apply, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (StateOps.norm_add_sq_le _ _) (hd0 x)

/-- The sum of two states. -/
noncomputable def H1State.add (Φ Ψ : H1State N) : H1State N where
  ψ := fun s x => Φ.ψ s x + Ψ.ψ s x
  grad := fun j a s x => Φ.grad j a s x + Ψ.grad j a s x
  ψ_memLp := fun s => (Φ.ψ_memLp s).add (Ψ.ψ_memLp s)
  grad_memLp := fun j a s => (Φ.grad_memLp j a s).add (Ψ.grad_memLp j a s)
  weak := fun j a s => StateOps.hasWeakPartial_add (Φ.ψ_memLp s) (Φ.grad_memLp j a s)
    (Ψ.ψ_memLp s) (Ψ.grad_memLp j a s) (Φ.weak j a s) (Ψ.weak j a s)
  antisymm := fun π s x => by
    rw [Φ.antisymm π s x, Ψ.antisymm π s x, mul_add]
  coulomb_integrable := fun s =>
    ⟨fun j y => StateOps.integrable_norm_add_sq_div (Φ.ψ_memLp s).aestronglyMeasurable
        (Ψ.ψ_memLp s).aestronglyMeasurable (by fun_prop) (fun _ => norm_nonneg _)
        ((Φ.coulomb_integrable s).1 j y) ((Ψ.coulomb_integrable s).1 j y),
      fun j k hjk => StateOps.integrable_norm_add_sq_div (Φ.ψ_memLp s).aestronglyMeasurable
        (Ψ.ψ_memLp s).aestronglyMeasurable (by fun_prop) (fun _ => norm_nonneg _)
        ((Φ.coulomb_integrable s).2 j k hjk) ((Ψ.coulomb_integrable s).2 j k hjk)⟩

/-- The wavefunction of `Φ + Ψ`. -/
theorem H1State.add_ψ (Φ Ψ : H1State N) (s : Spin N) (x : Pos N) :
    (Φ.add Ψ).ψ s x = Φ.ψ s x + Ψ.ψ s x :=
  rfl

/-- The weak gradient of `Φ + Ψ`. -/
theorem H1State.add_grad (Φ Ψ : H1State N) (j : Fin N) (a : Fin 3) (s : Spin N) (x : Pos N) :
    (Φ.add Ψ).grad j a s x = Φ.grad j a s x + Ψ.grad j a s x :=
  rfl

/-- If `C ≤ (1 + t) A + (1 + 1/t) B` for every `t > 0`, with `A, B ≥ 0`, then
`√C ≤ √A + √B`: take `t = (√B + δ) / (√A + δ)` and let `δ → 0`. -/
theorem StateOps.sqrt_le_sqrt_add_sqrt {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → C ≤ (1 + t) * A + (1 + t⁻¹) * B) :
    Real.sqrt C ≤ Real.sqrt A + Real.sqrt B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt B := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg A
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg B
  have hA' : A ≤ (a + ε / 2) ^ 2 := by
    rw [← Real.sq_sqrt hA, ← ha]; gcongr; linarith
  have hB' : B ≤ (b + ε / 2) ^ 2 := by
    rw [← Real.sq_sqrt hB, ← hb]; gcongr; linarith
  have hp : 0 < a + ε / 2 := by positivity
  have hq : 0 < b + ε / 2 := by positivity
  have ht : 0 < (b + ε / 2) / (a + ε / 2) := by positivity
  rw [← ha, ← hb]
  refine Real.sqrt_le_iff.2 ⟨by positivity, (h _ ht).trans ?_⟩
  calc (1 + (b + ε / 2) / (a + ε / 2)) * A + (1 + ((b + ε / 2) / (a + ε / 2))⁻¹) * B
      ≤ (1 + (b + ε / 2) / (a + ε / 2)) * (a + ε / 2) ^ 2
        + (1 + ((b + ε / 2) / (a + ε / 2))⁻¹) * (b + ε / 2) ^ 2 := by gcongr
    _ = (a + b + ε) ^ 2 := by field_simp; ring

/-- `|z + w|² ≤ (1 + t) |z|² + (1 + 1/t) |w|²` for `t > 0`. -/
theorem StateOps.norm_add_sq_le_of_pos (z w : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖z + w‖ ^ 2 ≤ (1 + t) * ‖z‖ ^ 2 + (1 + t⁻¹) * ‖w‖ ^ 2 := by
  have h : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by gcongr; exact norm_add_le z w
  have h2 : 0 ≤ t⁻¹ * (t * ‖z‖ - ‖w‖) ^ 2 := by positivity
  have h3 : t⁻¹ * (t * ‖z‖ - ‖w‖) ^ 2 = t * ‖z‖ ^ 2 - 2 * ‖z‖ * ‖w‖ + t⁻¹ * ‖w‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- Minkowski's inequality for a finite sum of weighted `L²` norms: for a weight `1/d` with
`d ≥ 0` (and `1/0 = 0`),

`(∑ᵢ ∫ |uᵢ + vᵢ|²/d)^{1/2} ≤ (∑ᵢ ∫ |uᵢ|²/d)^{1/2} + (∑ᵢ ∫ |vᵢ|²/d)^{1/2}`

when all the integrals are finite. -/
theorem StateOps.sqrt_sum_integral_add_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {u v : ι → α → ℂ} {d : α → ℝ} (hd : ∀ x, 0 ≤ d x)
    (hu : ∀ i, Integrable (fun x => ‖u i x‖ ^ 2 / d x) μ)
    (hv : ∀ i, Integrable (fun x => ‖v i x‖ ^ 2 / d x) μ)
    (huv : ∀ i, Integrable (fun x => ‖u i x + v i x‖ ^ 2 / d x) μ) :
    Real.sqrt (∑ i, ∫ x, ‖u i x + v i x‖ ^ 2 / d x ∂μ)
      ≤ Real.sqrt (∑ i, ∫ x, ‖u i x‖ ^ 2 / d x ∂μ)
        + Real.sqrt (∑ i, ∫ x, ‖v i x‖ ^ 2 / d x ∂μ) := by
  have hnn : ∀ w : ι → α → ℂ, 0 ≤ ∑ i, ∫ x, ‖w i x‖ ^ 2 / d x ∂μ := fun w =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => div_nonneg (by positivity) (hd x)
  refine StateOps.sqrt_le_sqrt_add_sqrt (hnn u) (hnn v) fun t ht => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hu i).const_mul _) ((hv i).const_mul _)]
  refine integral_mono (huv i) (((hu i).const_mul _).add ((hv i).const_mul _)) fun x => ?_
  simp only [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (StateOps.norm_add_sq_le_of_pos _ _ ht) (hd x)

/-- Minkowski's inequality for the norm: `‖Φ + Ψ‖ ≤ ‖Φ‖ + ‖Ψ‖`. -/
theorem H1State.sqrt_normSq_add_le (Φ Ψ : H1State N) :
    Real.sqrt (Φ.add Ψ).normSq ≤ Real.sqrt Φ.normSq + Real.sqrt Ψ.normSq := by
  have h := StateOps.sqrt_sum_integral_add_le (μ := (volume : Measure (Pos N))) (u := Φ.ψ)
    (v := Ψ.ψ) (d := fun _ => 1) (fun _ => zero_le_one)
    (fun s => by simpa only [div_one] using Φ.integrable_norm_sq s)
    (fun s => by simpa only [div_one] using Ψ.integrable_norm_sq s)
    (fun s => by simpa only [div_one, H1State.add_ψ] using (Φ.add Ψ).integrable_norm_sq s)
  simpa only [div_one, H1State.normSq, H1State.add_ψ] using h

/-- Minkowski's inequality for the kinetic energy of electron `j`:
`T_j(Φ + Ψ)^{1/2} ≤ T_j(Φ)^{1/2} + T_j(Ψ)^{1/2}`. -/
theorem H1State.sqrt_kineticOf_add_le (Φ Ψ : H1State N) (j : Fin N) :
    Real.sqrt ((Φ.add Ψ).kineticOf j)
      ≤ Real.sqrt (Φ.kineticOf j) + Real.sqrt (Ψ.kineticOf j) := by
  have h := StateOps.sqrt_sum_integral_add_le (μ := (volume : Measure (Pos N)))
    (u := fun p : Spin N × Fin 3 => Φ.grad j p.2 p.1)
    (v := fun p : Spin N × Fin 3 => Ψ.grad j p.2 p.1) (d := fun _ => 1) (fun _ => zero_le_one)
    (fun p => by simpa only [div_one] using Φ.integrable_grad_norm_sq j p.2 p.1)
    (fun p => by simpa only [div_one] using Ψ.integrable_grad_norm_sq j p.2 p.1)
    (fun p => by
      simpa only [div_one, H1State.add_grad] using (Φ.add Ψ).integrable_grad_norm_sq j p.2 p.1)
  simpa only [div_one, Fintype.sum_prod_type, H1State.kineticOf, H1State.add_grad] using h

/-- Minkowski's inequality for the attraction of electron `j` to the point `y`. -/
theorem H1State.sqrt_attraction_add_le (Φ Ψ : H1State N) (j : Fin N) (y : E3) :
    Real.sqrt ((Φ.add Ψ).attraction j y)
      ≤ Real.sqrt (Φ.attraction j y) + Real.sqrt (Ψ.attraction j y) :=
  StateOps.sqrt_sum_integral_add_le (fun _ => norm_nonneg _)
    (fun s => (Φ.coulomb_integrable s).1 j y) (fun s => (Ψ.coulomb_integrable s).1 j y)
    (fun s => ((Φ.add Ψ).coulomb_integrable s).1 j y)

/-- Minkowski's inequality for the repulsion of the electrons `j` and `k` (for `j = k` both
sides are `0`, by Lean's `a / 0 = 0`). -/
theorem H1State.sqrt_repulsion_add_le (Φ Ψ : H1State N) (j k : Fin N) :
    Real.sqrt ((Φ.add Ψ).repulsion j k)
      ≤ Real.sqrt (Φ.repulsion j k) + Real.sqrt (Ψ.repulsion j k) :=
  StateOps.sqrt_sum_integral_add_le (fun _ => norm_nonneg _)
    (fun s => Φ.integrable_repulsion s j k) (fun s => Ψ.integrable_repulsion s j k)
    (fun s => (Φ.add Ψ).integrable_repulsion s j k)

end D69N
